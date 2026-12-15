import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import {
  compileGoInlineFileToGo,
  compileHooFileToGo,
  generateGoFromPrograms,
  generateHooDts,
  hoo,
  inspectHoo,
} from "../src/index.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";
import { extractOwlMeta } from "../src/module.mts";

function typecheckVirtualDtsBatch(
  cases: ReadonlyArray<{ readonly name: string; readonly dts: string; readonly consumer: string }>,
): void {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r1-ts7-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    fs.writeFileSync(
      path.join(tmpDir, "tsconfig.json"),
      JSON.stringify({
        extends: path.resolve("tsconfig.json"),
        compilerOptions: {
          typeRoots: [path.resolve("node_modules/@types")],
          paths: {
            "@owl-lang/owl": [path.resolve("src/index.mts")],
          },
        },
        include: ["./*.ts"],
      }),
    );
    for (const c of cases) {
      fs.writeFileSync(path.join(tmpDir, `${c.name}.hoo`), "");
      fs.writeFileSync(path.join(tmpDir, `${c.name}.d.hoo.ts`), c.dts);
      fs.writeFileSync(path.join(tmpDir, `${c.name}_consumer.ts`), c.consumer);
    }
    const tscBin = path.resolve("node_modules/.bin/tsc");
    const run = spawnSync(tscBin, ["-p", tmpDir, "--noEmit"], { encoding: "utf8" });
    assert.equal(run.status, 0, `TS 7 failed:\n${run.stdout}\n${run.stderr}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

test("Round 1 #1–#8: Proof soundness, runtime guards, Set/Map bijective equality, indexed tokens, record invariants", () => {
  // #1: Erased constructor fields cannot prove false propositions (direct or polymorphic)
  const M1 = hoo(`
    inductive E : Type(1) { Mk(A: Type) }
    fn bad(p: E.Mk(Nat) === E.Mk(Bool)) -> Nat { 1n }
    fn poly@{u}{T: Type(u)}(x: T, y: T, p: x === y) -> Nat { 1n }
  `);
  assert.throws(() => (M1.bad as unknown as { try: () => unknown }).try(), /not decidable/);
  assert.throws(() => (M1.bad as unknown as { check: () => unknown }).check(), /not decidable/);
  assert.throws(
    () => (M1.poly as unknown as { try: (x: unknown, y: unknown) => unknown }).try(M1.E.Mk, M1.E.Mk),
    /not decidable/,
  );
  const go1 = generateGoFromPrograms([inspectHoo(`
    inductive E : Type(1) { Mk(A: Type) }
    fn bad(p: E.Mk(Nat) === E.Mk(Bool)) -> Nat { 1n }
  `)]);
  assert.doesNotMatch(go1, /func CheckBad\(/);
  assert.match(go1, /func \(EMk\) _owlHasErasedType\(\) \{\}/);

  // #2: Public constructors with Prop fields are proof-gated in JS, d.ts, and Go
  const M2 = hoo(`
    inductive Void : Type { Bad(p: false) }
    inductive PosBox : Type { Mk(n: Nat, p: n > 0n) }
    fn explode(x: Void) -> Nat { match x { case Bad(p) => absurd(p) } }
    fn getPos(b: PosBox) -> Nat { match b { case Mk(n, _) => n } }
  `);
  assert.equal(typeof M2.Void.Bad, "function");
  assert.throws(() => (M2.Void.Bad as unknown as (p: unknown) => unknown)({}));
  assert.equal(M2.Void.Bad.try(), null);
  assert.equal(M2.PosBox.Mk.try(0n), null);
  const validPos = M2.PosBox.Mk.try(5n);
  assert.notEqual(validPos, null);
  assert.equal(M2.getPos(validPos!), 5n);
  const dts2 = generateHooDts(extractOwlMeta(M2)!, "m2.hoo");
  typecheckVirtualDtsBatch([
    { name: "m2", dts: dts2, consumer: `import { PosBox } from "./m2.hoo"; const v = PosBox.Mk.try(3n);` },
  ]);
  const go2 = generateGoFromPrograms([extractOwlMeta(M2)!.checked]);
  assert.match(go2, /func NewVoidBad\(prf VoidBadProof\) Void/);
  assert.match(go2, /func CheckNewPosBoxMk\(n uint64\) \(PosBoxMkProof, bool\)/);

  // #3: Go proof structs have unique per-function zero-sized brand fields
  const go3 = generateGoFromPrograms([inspectHoo(`
    fn good(p: true) -> Nat { 1n }
    fn bad(p: Nat === String) -> Nat { 2n }
  `)]);
  assert.match(go3, /type GoodProof struct \{\n\t_owlBrand_good \[0\]struct\{\}/);
  assert.match(go3, /type BadProof struct \{\n\t_owlBrand_bad \[0\]struct\{\}/);

  // #4: Runtime predicate rechecks fail closed on arbitrary exceptions
  const M4 = hoo(`
    fn gate(f: Nat -> Bool, p: f(1n)) -> Nat { 42n }
  `);
  let calls = 0;
  assert.throws(() =>
    M4.gate.try(() => {
      if (++calls === 1) throw new Error("boom");
      return true;
    }),
  );

  // #5: Negative bigints are rejected for Nat parameters
  const M5 = hoo(`
    fn spend(bal: Nat, amount: Nat, p: amount <= bal) -> Nat { bal - amount }
    fn doubleNat(n: Nat) -> Nat { n + n }
  `);
  assert.equal(M5.spend.try(10n, -1n), null);
  assert.throws(() => M5.doubleNat(-1n));

  // #6: Set and Map structural equality is bijective
  const M6 = hoo(`
    fn eq{A: Type}(x: A, y: A, p: x === y) -> Bool { true }
  `);
  assert.equal(
    (M6.eq as unknown as { try: (a: unknown, b: unknown) => unknown }).try(
      new Set([{ n: 1 }, { n: 1 }]),
      new Set([{ n: 1 }, { n: 2 }]),
    ),
    null,
  );
  assert.equal(
    (M6.eq as unknown as { try: (a: unknown, b: unknown) => unknown }).try(
      new Map([[{}, 1], [{}, 1]]),
      new Map([[{}, 1], [{}, 2]]),
    ),
    null,
  );
  assert.equal(
    (M6.eq as unknown as { try: (a: unknown, b: unknown) => unknown }).try(
      new Set([{ n: 1 }, { n: 2 }]),
      new Set([{ n: 2 }, { n: 1 }]),
    ),
    true,
  );

  // #7: Proof tokens distinguish runtime-significant OWL_TYPE_ARGS and OWL_IMPLICIT_FIELDS
  const M7 = hoo(`
    inductive Mark(n: Nat) : Type { At{k: Nat} : Mark(k) }
    fn one() -> Mark(1n) { Mark.At }
    fn two() -> Mark(2n) { Mark.At }
    fn get{n: Nat}(x: Mark(n), p: n > 0n) -> Nat { n }
  `);
  const tok1 = M7.get.check(M7.one());
  assert.equal(M7.get(M7.one(), tok1!), 1n);
  assert.throws(() => M7.get(M7.two(), tok1!));

  // #8: Dependent record proof invariants are validated at public JS and Go entrypoints
  const M8 = hoo(`
    type Pos = { n: Nat, p: n > 0n }
    fn need(n: Nat, p: n > 0n) -> Nat { n }
    fn unwrap(x: Pos) -> Nat { need(x.n, x.p) }
  `);
  assert.throws(() => M8.unwrap({ n: 0n }));
  assert.equal(M8.unwrap({ n: 7n }), 7n);
  const go8 = generateGoFromPrograms([extractOwlMeta(M8)!.checked]);
  assert.match(go8, /func Unwrap\(x Pos\) uint64 \{\n\tif !\(\(x\.N > uint64\(0\)\)\) \{\n\t\tpanic/);
});

test("Round 1 #9–#15: Indexed inductives, implicit promotion/recovery, type alias disambiguation, and index guards", () => {
  // #9 & #13: Explicitly bound implicit constructor fields & promoted constructor args (Fin.Z)
  const M9 = hoo(`
    inductive Fin(n: Nat) : Type {
      Z{k: Nat} : Fin(k + 1n)
    }
    fn pred{n: Nat}(x: Fin(n)) -> Nat {
      match x { case Z(k) => k }
    }
    fn size{n: Nat}(x: Fin(n)) -> Nat { n }
    fn sample() -> Nat {
      let a: Fin(4n) = Fin.Z;
      pred(a)
    }
    law good() : sample() === 3n { refl }
  `);
  assert.equal(M9.sample(), 3n);
  const z2 = (M9.Fin.Z as unknown as (k: bigint) => unknown)(2n);
  assert.equal((M9.pred as unknown as (x: unknown) => bigint)(z2), 2n);
  assert.equal((M9.size as unknown as (x: unknown) => bigint)(z2), 3n);
  const go9 = generateGoFromPrograms([extractOwlMeta(M9)!.checked]);
  assert.match(go9, /type FinZ struct \{\n\t_owlImpl_K uint64\n\}/);
  assert.match(go9, /func NewFinZ\(k uint64\) Fin \{ return FinZ\{_owlImpl_K: k\} \}/);

  // #10: Implicits used exclusively in EnumVal.typeArgs are retained
  const M10 = hoo(`
    inductive Ix(n: Nat) : Type { Mk(x: Nat) : Ix(x) }
    inductive Mark(n: Nat) : Type { At{k: Nat} : Mark(k) }
    fn make{n: Nat}(x: Ix(n)) -> Mark(n) { Mark.At }
    fn size{n: Nat}(x: Mark(n)) -> Nat { n }
  `);
  assert.equal(M10.size(M10.make(M10.Ix.Mk(3n))), 3n);
  const go10 = generateGoFromPrograms([extractOwlMeta(M10)!.checked]);
  assert.doesNotMatch(go10, /struct\{\}\{\}/);

  // #11: Promoting one implicit keeps other implicit extractors aligned with sorted data params
  const M11 = hoo(`
    inductive Ix(n: Nat) : Type { Mk(x: Nat) : Ix(x) }
    fn add{a: Nat}{n: Nat}(i: Ix(n)) -> Nat { a + n }
  `);
  assert.equal((M11.add as unknown as (a: bigint, i: unknown) => bigint)(3n, M11.Ix.Mk(4n)), 7n);

  // #12: Parameterized type aliases are not mistaken for indexed enums
  const M12 = hoo(`
    type Box(n: Nat) = { x: Nat }
    fn idx{n: Nat}(b: Box(n)) -> Nat { n }
  `);
  assert.equal((M12.idx as unknown as (n: bigint, b: { x: bigint }) => bigint)(9n, { x: 1n }), 9n);
  const dts12 = generateHooDts(extractOwlMeta(M12)!, "m12.hoo");
  assert.match(dts12, /export declare function idx\(n: bigint, b: Box\): bigint;/);

  // #14: Offset recovery rejects underflowing indices in both JS and Go
  const M14 = hoo(`
    inductive Ix(n: Nat) : Type { Mk(x: Nat) : Ix(x) }
    fn pred{n: Nat}(i: Ix(n + 1n)) -> Nat { n }
  `);
  assert.throws(() => M14.pred(M14.Ix.Mk(0n)));
  assert.equal(M14.pred(M14.Ix.Mk(4n)), 3n);
  const go14 = generateGoFromPrograms([extractOwlMeta(M14)!.checked]);
  assert.match(go14, /\(i\._owlTypeArg0\(\) >= uint64\(1\)\)/);

  // #15: Concrete enum index constraints reject statically impossible variants at entrypoint
  const M15 = hoo(`
    inductive E(n: Nat) : Type {
      A : E(0n),
      B : E(1n)
    }
    fn onlyA(x: E(0n)) -> Nat {
      match x { case A => 1n }
    }
  `);
  assert.throws(() => M15.onlyA(M15.E.B), /Owl Runtime Guard/);
  assert.equal(M15.onlyA(M15.E.A), 1n);
  const go15 = generateGoFromPrograms([extractOwlMeta(M15)!.checked]);
  assert.match(go15, /\(x\._owlTypeArg0\(\) == uint64\(0\)\)/);
});

test("Round 1 #16–#27: Go codegen multi-region/multi-file identity, De Bruijn shifts, universe calls, switches, callbacks, and literals", () => {
  // #16: Cross-region & cross-module functions with identical names are distinct
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r1-go-"));
  try {
    const goInlineFile = path.join(tmpDir, "multi.go");
    fs.writeFileSync(
      goInlineFile,
      [
        "package p",
        "",
        "var _ = hooInline(`fn f() -> Nat { 1n }`)",
        "",
        "var _ = hooInline(`",
        "  fn f() -> Nat { 2n }",
        "  fn g() -> Nat { f() }",
        "  law ok() : g() === 2n { refl }",
        "`)",
      ].join("\n"),
    );
    const inlineRes = compileGoInlineFileToGo(goInlineFile);
    assert.match(inlineRes.goCode, /func F\(\) uint64 \{\n\treturn uint64\(1\)\n\}/);
    assert.match(inlineRes.goCode, /func F_1\(\) uint64 \{\n\treturn uint64\(2\)\n\}/);
    assert.match(inlineRes.goCode, /func G\(\) uint64 \{\n\treturn F_1\(\)\n\}/);

    // #17: Multi-file peer compilation defines `Wallet` in escrow_core without spurious `_1`
    const escrowPeers = new Set([
      path.resolve("examples/escrow_audit.hoo"),
      path.resolve("examples/escrow_core.hoo"),
    ]);
    const auditGo = compileHooFileToGo(path.resolve("examples/escrow_audit.hoo"), {
      packageName: "escrowpkg",
      peerHooFiles: escrowPeers,
    });
    const coreGo = compileHooFileToGo(path.resolve("examples/escrow_core.hoo"), {
      packageName: "escrowpkg",
      peerHooFiles: escrowPeers,
      externalSamePkgNames: auditGo.emittedSymbols,
    });
    assert.match(coreGo.goCode, /type Wallet struct \{/);
    assert.doesNotMatch(coreGo.goCode, /type Wallet_1 struct/);
    assert.match(coreGo.goCode, /func Settle\(/);
    assert.doesNotMatch(coreGo.goCode, /func Settle_1\(/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  // #18: De Bruijn index shift under Let and Match preserves type parameters
  const go18 = generateGoFromPrograms([inspectHoo(`
    inductive Opt(T: Type) { None, Some(value: T) }
    fn lift{T: Type}(x: T) -> Opt(T) {
      let y: T = x;
      Opt.Some(y)
    }
  `)]);
  assert.match(go18, /return OptSome\[T\]\{Value: y\}/);
  assert.doesNotMatch(go18, /OptSome\[any\]/);

  // #19: Universe instantiation preserves declaration calling convention
  const go19 = generateGoFromPrograms([inspectHoo(`
    fn f@{u}{A: Type(u)}(x: A) -> Nat { 0n }
    fn g() -> Nat { f@{1}(Nat) }
  `)]);
  assert.match(go19, /func F\[A any\]\(x A\) uint64/);
  assert.match(go19, /return F\[_owlSort_owl_hoo\]\(_owlSort_owl_hoo\{\}\)/);

  // #20 & #21: Concrete enum match scrutinees and enum constructor `==` wrap in enum interface
  const go20 = generateGoFromPrograms([inspectHoo(`
    enum E { A, B }
    fn m1() -> Nat { match E.A { case A => 1n, case B => 2n } }
    fn m2() -> Nat { let x: E = E.A; match x { case A => 1n, case B => 2n } }
    fn eqE() -> Bool { E.A == E.B }
  `)]);
  assert.match(go20, /switch \(E\(EA\{\}\)\)\.\(type\)/);
  assert.match(go20, /var x E = EA\{\}/);
  assert.match(go20, /return \(E\(EA\{\}\) == E\(EB\{\}\)\)/);

  // #22: Direct record type aliases emit Go `=` type alias
  const go22 = generateGoFromPrograms([inspectHoo(`
    type A = { x: Nat }
    type B = A
    fn idAB(x: A) -> B { x }
  `)]);
  assert.match(go22, /type B = A/);

  // #23: Type-family record fields are erased in both struct declarations and literals
  const M23 = hoo(`
    type F = { mk: Nat -> Type, v: Nat }
    fn make() -> F { { mk: x => Nat, v: 2n } }
  `);
  assert.deepEqual(M23.make(), { v: 2n });
  const go23 = generateGoFromPrograms([extractOwlMeta(M23)!.checked]);
  assert.match(go23, /return F\{V: uint64\(2\)\}/);

  // #24, #25, #26: Callback-safe proof equality, fresh `prf`/`ok` locals in Try<Fn>, helper collision avoidance
  const go24 = generateGoFromPrograms([inspectHoo(`
    fn apply(f: Nat -> Nat, p: true) -> Nat { f(1n) }
    fn withOk(ok: Nat, prf: Nat, p: ok > 0n) -> Nat { ok + prf }
  `)], { fileSlug: "cb_test" });
  assert.match(go24, /!_owlEqual_cb_test\(prf\._arg0, f\)/);
  assert.match(go24, /prf_1, ok_1 := CheckWithOk\(ok, prf\)/);
  assert.throws(
    () => generateGoFromPrograms([inspectHoo(`
      fn checkPay() -> Nat { 1n }
      fn pay(n: Nat, p: n > 0n) -> Nat { n }
    `)], { fileSlug: "cb_test" }),
    /Go symbol collision.*CheckPay.*fn checkPay.*fn pay/,
  );

  // #27: Out-of-range uint64/int64 literals throw OwlError("Codegen", ...)
  assert.throws(
    () => generateGoFromPrograms([inspectHoo(`fn huge() -> Nat { 18446744073709551616n }`)]),
    /exceeds Go uint64 range/,
  );
});

test("Round 1 #28–#36: TypeScript 7 declarations, HooModule inference, ESM loader, and CLI/region extraction", () => {
  // #28: User fields named `tag` escape to `$tag` cleanly in JS, d.ts, and HooModule
  const M28 = hoo(`
    enum E { A(tag: Nat) }
    fn get(x: E) -> Nat { match x { case A(n) => n } }
  `);
  const aVal = M28.E.A(5n);
  assert.deepEqual(aVal, { tag: "A", $tag: 5n });
  assert.equal(M28.get(aVal), 5n);
  const dts28 = generateHooDts(extractOwlMeta(M28)!, "m28.hoo");

  // #29, #30, #31, #32: Nullary GADT phantom generics, parenthesized HOF `.try()`, fresh generic `T0`, recursive reserved enum
  const M29 = hoo(`
    inductive Refl(A: Type, B: Type) : Type { Same : Refl(A, A) }
    fn hof(a: Nat, p: a > 0n) -> (Nat -> Nat) { x => a + x }
    type T0 = Nat
    fn pick{A: Type}(x: A, y: T0) -> T0 { y }
    inductive class { Z, S(prev: class) }
  `);
  const dts29 = generateHooDts(extractOwlMeta(M29)!, "m29.hoo");
  typecheckVirtualDtsBatch([
    {
      name: "m28",
      dts: dts28,
      consumer: `import { E, get } from "./m28.hoo"; const n: bigint = get(E.A(5n)); void n;`,
    },
    {
      name: "m29",
      dts: dts29,
      consumer: [
        `import { Refl, hof, pick } from "./m29.hoo";`,
        `const r = Refl.Same; void r;`,
        `const fnOrNull: ((arg: bigint) => bigint) | null = hof.try(1n); void fnOrNull;`,
        `const p: bigint = pick(true, 10n); void p;`,
        `// @ts-expect-error y must be T0 (bigint), not boolean`,
        `pick(true, false);`,
      ].join("\n"),
    },
  ]);

  // #33 & #34: HooModule promotes unrecoverable implicits and detects bare Boolean propositions
  const M33 = hoo(`
    fn addImpl{n: Nat}(x: Nat) -> Nat { n + x }
    fn bareBool(b: Bool, p: b) -> Nat { 1n }
  `);
  const sum33: bigint = M33.addImpl(10n, 20n);
  assert.equal(sum33, 30n);
  const tok34 = M33.bareBool.check(true);
  assert.notEqual(tok34, null);
  assert.equal(M33.bareBool(true, tok34!), 1n);

  // #35: ESM loader handles `eval`, `arguments`, and `__owlLoadedMeta__`
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r1-esm-"));
  try {
    const hooPath = path.join(tmpDir, "tricky.hoo");
    fs.writeFileSync(
      hooPath,
      [
        "fn eval() -> Nat { 1n }",
        "fn arguments() -> Nat { 2n }",
        "fn __owlLoadedMeta__() -> Nat { 3n }",
      ].join("\n"),
    );
    const run = spawnSync(
      process.execPath,
      [
        "--import",
        path.resolve("src/register.mts"),
        "-e",
        `import * as M from ${JSON.stringify(hooPath)}; if (M.default.eval() !== 1n || M.default.arguments() !== 2n || M.__owlLoadedMeta__() !== 3n) process.exit(1);`,
      ],
      { encoding: "utf8" },
    );
    assert.equal(run.status, 0, run.stderr);

    // #36: Region extraction handles regex quotes & comments in deps, and CLI rejects unresolved inline deps
    const extracted = extractHooRegions(
      `const re = /["]/;\nconst A = hoo(\`fn one() -> Nat { 1n }\`);\nconst B = hoo({ /* ok */ A }, \`fn two() -> Nat { A.one() + 1n }\`);`,
    );
    assert.equal(extracted.length, 2);
    assert.deepEqual(extracted[1]!.deps, [{ alias: "A", sourceIdent: "A" }]);

    const badTs = path.join(tmpDir, "bad_inline.ts");
    fs.writeFileSync(
      badTs,
      [
        `import { hoo } from "owl";`,
        `const A = hoo(\`fn one() -> Nat { 1n }\`);`,
        `const B = A;`,
        `hoo({ B }, \`law bad() : 0n === 1n { refl }\`);`,
      ].join("\n"),
    );
    const cliCheck = spawnSync(process.execPath, [path.resolve("src/cli.mts"), "check", badTs], {
      encoding: "utf8",
    });
    assert.notEqual(cliCheck.status, 0);
    assert.match(cliCheck.stderr, /Owl Proof Error/);

    const unresolvedTs = path.join(tmpDir, "unresolved_inline.ts");
    fs.writeFileSync(
      unresolvedTs,
      [
        `import { hoo } from "owl";`,
        `const UnknownDep = globalThis.something;`,
        `hoo({ UnknownDep }, \`fn f() -> Nat { 1n }\`);`,
      ].join("\n"),
    );
    const cliUnresolved = spawnSync(process.execPath, [path.resolve("src/cli.mts"), "check", unresolvedTs], {
      encoding: "utf8",
    });
    assert.notEqual(cliUnresolved.status, 0);
    assert.match(cliUnresolved.stderr, /Unresolved dependency 'UnknownDep'/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
