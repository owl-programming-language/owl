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
  getHooGoOutPath,
  hoo,
  inspectHoo,
} from "../src/index.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";
import { extractOwlMeta } from "../src/module.mts";

function typecheckVirtualFiles(files: Record<string, string>): void {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r2-ts7-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    fs.writeFileSync(
      path.join(tmpDir, "tsconfig.json"),
      JSON.stringify({
        extends: path.resolve("tsconfig.json"),
        compilerOptions: {
          typeRoots: [path.resolve("node_modules/@types")],
          paths: { "@owl-lang/owl": [path.resolve("src/index.mts")] },
        },
        include: ["./*.ts"],
      }),
    );
    for (const [rel, content] of Object.entries(files)) {
      const abs = path.join(tmpDir, rel);
      fs.mkdirSync(path.dirname(abs), { recursive: true });
      fs.writeFileSync(abs, content);
    }
    const run = spawnSync(path.resolve("node_modules/.bin/tsc"), ["-p", tmpDir, "--noEmit"], {
      encoding: "utf8",
    });
    assert.equal(run.status, 0, `TS 7 failed:\n${run.stdout}\n${run.stderr}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

test("Round 2 #1–#19: Proof soundness, record/enum invariants, NBE quoting, GADT, callbacks, and __proto__", () => {
  // #1: Inferred record spreads cannot retain stale dependent proofs
  assert.throws(
    () =>
      hoo(`
        type Pos = { n: Nat, p: n > 0n }
        law boom() : false {
          let x: Pos = { n: 1n, p: refl };
          let y = { ...x, n: 0n };
          y.p
        }
      `),
    /Type mismatch/,
  );
  const SpreadOk = hoo(`
    type Pos = { n: Nat, p: n > 0n }
    fn upd(x: Pos) -> Pos { { ...x, n: 2n, p: refl } }
  `);
  assert.equal(SpreadOk.upd({ n: 1n }).n, 2n);

  // #2: Imported enum fields evaluate in their defining module environment
  const X2 = hoo(`
    type Amount = Nat
    enum Wrap { Mk(v: Amount) }
    fn one() -> Wrap { Wrap.Mk(1n) }
  `);
  assert.throws(
    () =>
      hoo(
        { X: X2 },
        `
          type Amount = false
          law boom() : false {
            match X.one() { case Mk(n) => n }
          }
        `,
      ),
    /Type mismatch/,
  );
  const M2 = hoo(
    { X: X2 },
    `
      use X.{ Wrap }
      fn unwrap(w: Wrap) -> Nat { match w { case Mk(v) => v } }
    `,
  );
  assert.equal(M2.unwrap(X2.one()), 1n);
  const dts2 = generateHooDts(extractOwlMeta(M2)!, "m2.hoo");
  typecheckVirtualFiles({
    "m2.hoo": "",
    "m2.d.hoo.ts": dts2,
    "m2_consumer.ts": `import { unwrap } from "./m2.hoo"; void unwrap;`,
  });

  // #3: Boolean equality on types / universe-polymorphic helpers is rejected
  assert.throws(() => hoo(`fn gate(p: Nat == Bool) -> Nat { 1n }`), /decidable runtime data type/);
  assert.throws(
    () => hoo(`fn typeEq@{u}{A: Type(u)}(x: A, y: A) -> Bool { x == y }`),
    /decidable runtime data type/,
  );

  // #4: Function equality contradicts definitional equality and is rejected
  assert.throws(
    () =>
      hoo(`
        fn id(x: Nat) -> Nat { x }
        fn same() -> Bool { id == id }
      `),
    /decidable runtime data type/,
  );

  // #5: Failed Set/Map comparisons do not contaminate subsequent matches
  const M5 = hoo(`fn eq{A: Type}(x: A, y: A, p: x === y) -> Bool { true }`);
  const x5 = { n: 1 };
  assert.equal(
    (M5.eq as unknown as { try: (a: unknown, b: unknown) => unknown }).try(
      new Set([{ x: x5 }, { x: x5 }]),
      new Set([{ x: { n: 2 } }, { x: { n: 1 } }]),
    ),
    null,
  );
  assert.equal(
    (M5.eq as unknown as { try: (a: unknown, b: unknown) => unknown }).try(
      new Map([[{}, x5], [{}, x5]]),
      new Map([[{}, { n: 2 }], [{}, { n: 1 }]]),
    ),
    null,
  );
  assert.equal(
    (M5.eq as unknown as { try: (a: unknown, b: unknown) => unknown }).try(
      new Set([{ n: 1 }, { n: 2 }]),
      new Set([{ n: 2 }, { n: 1 }]),
    ),
    true,
  );

  // #6: Non-enumerable record fields participate in equality after normalization
  const M6 = hoo(`type R = { n: Nat }\nfn eq(x: R, y: R, p: x === y) -> Bool { x.n == y.n }`);
  const nonEnumRec = (n: bigint): { readonly n: bigint } =>
    Object.defineProperty({}, "n", { value: n }) as { readonly n: bigint };
  assert.equal(M6.eq.try(nonEnumRec(1n), nonEnumRec(2n)), null);
  assert.equal(M6.eq.try(nonEnumRec(1n), nonEnumRec(1n)), true);

  // #7: Record getters are read once and consumed from the validated snapshot
  const M7 = hoo(`type Pos = { n: Nat, p: n > 0n }\nfn read(x: Pos) -> Nat { x.n }`);
  let calls7 = 0;
  assert.equal(
    M7.read({
      get n() {
        return ++calls7 === 1 ? 1n : 0n;
      },
    }),
    1n,
  );

  // #8: Parameterized record invariants bind to the actual caller runtime variable
  const M8 = hoo(`
    type R(n: Nat) = { x: Nat, p: x === n }
    fn test(a: Nat, b: Nat, r: R(b)) -> Nat { r.x }
  `);
  assert.throws(() => M8.test(1n, 2n, { x: 1n }), /refinement invariant/);
  assert.throws(() => M8.test(1n, 2n, { x: 3n }), /refinement invariant/);
  assert.equal(M8.test(1n, 2n, { x: 2n }), 2n);

  // #9: Implicits used only by record invariants are promoted consistently
  const M9 = hoo(`
    type B(n: Nat) = { x: Nat, p: x === n }
    fn get{n: Nat}(b: B(n)) -> Nat { b.x }
  `);
  assert.equal((M9.get as unknown as (n: bigint, b: { x: bigint }) => bigint)(3n, { x: 3n }), 3n);
  assert.throws(() => (M9.get as unknown as (n: bigint, b: { x: bigint }) => bigint)(2n, { x: 3n }), /refinement invariant/);

  // #10: NBE quotation preserves record proof-erasure metadata
  const M10 = hoo(`
    type Pos = { n: Nat, p: n > 0n }
    fn one() -> Pos { { n: 1n, p: refl } }
    fn f(x: Pos, p: x === one()) -> Nat { 5n }
    law ok() : f(one(), refl) === 5n { refl }
  `);
  assert.equal(M10.f.try(M10.one()), 5n);

  // #11: NBE quotation preserves indexed constructor type arguments
  const M11 = hoo(`
    inductive E(n: Nat) : Type { A : E(0n) }
    fn f(x: E(0n), p: x === E.A) -> Nat { 5n }
    law ok() : f(E.A, refl) === 5n { refl }
  `);
  assert.ok(M11.f.check(M11.E.A) !== null);
  assert.equal(M11.f.try(M11.E.A), 5n);

  // #12: Generic indexed values compare equal across internal and public construction paths
  const M12 = hoo(`
    inductive V(T: Type, n: Nat) : Type { Z : V(T, 0n) }
    fn zero() -> V(Nat, 0n) { V.Z }
    fn eq(x: V(Nat, 0n), y: V(Nat, 0n), p: x === y) -> Nat { 5n }
  `);
  assert.equal(M12.eq.try(M12.zero(), M12.zero()), 5n);
  assert.equal(M12.eq.try(M12.V.Z, M12.V.Z), 5n);
  assert.equal(M12.eq.try(M12.zero(), M12.V.Z), 5n);

  // #13: Indexed enum restrictions hold through aliases and nested records
  const M13 = hoo(`
    inductive E(n: Nat) : Type { A : E(0n), B : E(1n) }
    type Zero = E(0n)
    type R = { x: E(0n) }
    fn f(x: Zero, p: true) -> Nat { 5n }
    fn g(r: R, p: true) -> Nat { 7n }
  `);
  assert.equal(M13.f.try(M13.E.B), null);
  assert.equal(M13.g.try({ x: M13.E.B }), null);
  assert.equal(M13.f.try(M13.E.A), 5n);
  assert.equal(M13.g.try({ x: M13.E.A }), 7n);

  // #14: Frozen indexed constructors prevent stale metadata mutation
  const M14 = hoo(`
    inductive Ix(n: Nat) : Type { Mk(x: Nat) : Ix(x) }
    fn get(i: Ix(0n)) -> Nat { match i { case Mk(v) => v } }
  `);
  const i14 = M14.Ix.Mk(0n);
  assert.throws(() => {
    (i14 as unknown as { x: bigint }).x = 9n;
  }, /read only|Cannot assign/i);
  assert.equal(M14.get(i14), 0n);

  // #15: Constructor implicit recovery enforces shared index consistency across fields
  const M15 = hoo(`
    inductive Ix(n: Nat) : Type { Mk(x: Nat) : Ix(x) }
    inductive Pair : Type { Mk{n: Nat}(a: Ix(n), b: Ix(n)) }
  `);
  const pairMk = (M15.Pair as unknown as { Mk: (...args: unknown[]) => unknown }).Mk;
  assert.throws(() => pairMk(M15.Ix.Mk(1n), M15.Ix.Mk(2n)), /expected index/);
  assert.ok(pairMk(M15.Ix.Mk(2n), M15.Ix.Mk(2n)));

  // #16: Uniform enum value parameters are exposed on public constructors in JS, d.ts, and Go
  const M16 = hoo(`
    inductive Mark(n: Nat) : Type { Here }
    fn get{n: Nat}(x: Mark(n)) -> Nat { n }
  `);
  const hereVal = (M16.Mark.Here as unknown as (n: bigint) => unknown)(3n);
  assert.equal((M16.get as unknown as (x: unknown) => bigint)(hereVal), 3n);
  const dts16 = generateHooDts(extractOwlMeta(M16)!, "m16.hoo");
  assert.match(dts16, /readonly Here: \(n: bigint\) => \{ readonly tag: "Here" \};/);
  const go16 = generateGoFromPrograms([inspectHoo(`
    inductive Mark(n: Nat) : Type { Here }
    fn get{n: Nat}(x: Mark(n)) -> Nat { n }
  `)], { fileSlug: "m16", packageName: "p" });
  assert.match(go16, /func NewMarkHere\(n uint64\) Mark \{ return MarkHere\{_owlImpl_N: n\} \}/);
  assert.match(go16, /func Get\(x Mark\) uint64 \{\n\tif x == nil \{[\s\S]*?\tn := x\._owlTypeArg0\(\)/);

  // #17: GADT phantom indices reject impossible variants in JS, d.ts, HooModule, and Go
  const M17 = hoo(`
    inductive Expr(T: Type) : Type {
      N(n: Nat) : Expr(Nat),
      B(b: Bool) : Expr(Bool)
    }
    fn read{T: Type}(e: Expr(T)) -> T {
      match e { case N(n) => n, case B(b) => b }
    }
    fn get(e: Expr(Nat)) -> Nat { read(e) }
  `);
  assert.equal(M17.get(M17.Expr.N(5n)), 5n);
  assert.throws(
    () => (M17.get as unknown as (x: unknown) => bigint)({ tag: "B", b: true }),
    /incompatible with expected index/,
  );
  const dts17 = generateHooDts(extractOwlMeta(M17)!, "m17.hoo");
  typecheckVirtualFiles({
    "m17.hoo": "",
    "m17.d.hoo.ts": dts17,
    "m17_consumer.ts": [
      `import { Expr, get } from "./m17.hoo";`,
      `const ok: bigint = get(Expr.N(5n)); void ok;`,
      `// @ts-expect-error B is Expr(Bool), not Expr(Nat)`,
      `get({ tag: "B", b: true });`,
    ].join("\n"),
    "hm17.ts": [
      `import { hoo } from "@owl-lang/owl";`,
      `const M = hoo(${JSON.stringify(`
        inductive Expr(T: Type) : Type {
          N(n: Nat) : Expr(Nat),
          B(b: Bool) : Expr(Bool)
        }
        fn read{T: Type}(e: Expr(T)) -> T {
          match e { case N(n) => n, case B(b) => b }
        }
        fn get(e: Expr(Nat)) -> Nat { read(e) }
      `)});`,
      `const ok: bigint = M.get(M.Expr.N(5n)); void ok;`,
      `// @ts-expect-error B is Expr(Bool), not Expr(Nat)`,
      `M.get(M.Expr.B(true));`,
    ].join("\n"),
  });
  const go17 = generateGoFromPrograms([extractOwlMeta(M17)!.checked], { fileSlug: "m17", packageName: "p" });
  assert.match(go17, /func\(\) bool \{ switch any\(e\)\.\(type\) \{ case ExprN: return true; default: return false \} \}\(\)/);

  // #18: Higher-order callbacks validate returned domain invariants in JS and Go
  const M18 = hoo(`
    type R = { n: Nat, p: n > 0n }
    fn call(f: Nat -> R) -> Nat { let r = f(1n); r.n }
    fn demo(f: Nat -> Nat) -> Nat { f(1n) }
  `);
  assert.equal(M18.call(() => ({ n: 1n })), 1n);
  assert.throws(() => M18.call(() => ({ n: 0n })), /Callback return value failed domain invariant/);
  assert.equal(M18.demo(() => 2n), 2n);
  assert.throws(() => M18.demo(() => -1n), /Callback return value failed domain invariant/);
  const go18 = generateGoFromPrograms([extractOwlMeta(M18)!.checked], { fileSlug: "m18", packageName: "p" });
  assert.match(go18, /callback return invariant failed/);

  // #19: `__proto__` owl identifiers preserve values in JS, ESM exports, and Go
  const M19 = hoo(`
    type R = { __proto__: Nat }
    fn mk() -> R { { __proto__: 3n } }
    fn get() -> Nat { mk().__proto__ }
    fn __proto__() -> Nat { 1n }
    law ok() : get() === 3n { refl }
  `);
  const obj19 = M19.mk() as Record<string, unknown>;
  assert.equal(Object.prototype.hasOwnProperty.call(obj19, "__proto__"), true);
  assert.equal(obj19.__proto__, 3n);
  assert.equal(M19.get(), 3n);
  assert.equal((M19 as unknown as Record<string, () => bigint>).__proto__!(), 1n);
  const go19 = generateProgramsForProto();
  assert.match(go19, /Owl___proto__ uint64 `json:"__proto__"`/);

  function generateProgramsForProto(): string {
    return generateGoFromPrograms([inspectHoo(`type R = { __proto__: Nat }\nfn mk() -> R { { __proto__: 3n } }`)], {
      fileSlug: "proto",
      packageName: "p",
    });
  }
});

test("Round 2 #20–#34: Go codegen guarantees, generics, aliases, collisions, and multi-file/region resolution", () => {
  // #20: Proof-gated variant structs require kernel validation at entrypoints
  const go20 = generateGoFromPrograms(
    [
      inspectHoo(`
        inductive Void : Type { Bad(p: false) }
        fn explode(x: Void) -> Nat { match x { case Bad(p) => absurd(p) } }
      `),
    ],
    { fileSlug: "void", packageName: "p" },
  );
  assert.match(go20, /type VoidBad struct \{\n\t_owlValidated bool\n\}/);
  assert.match(go20, /func \(c VoidBad\) _owlValidatedCheck\(\) bool \{ return c\._owlValidated \}/);
  assert.match(go20, /func Explode\(x Void\) uint64 \{\n\tif !\(func\(\) bool \{ switch v := any\(x\)\.\(type\) \{ case VoidBad: _ = v; return v\._owlValidatedCheck\(\) && false; default: return false \} \}\(\)\) \{/);
  assert.match(go20, /return VoidBad\{_owlValidated: true\}/);

  // #21: Undecidable Go record invariants fail closed
  const go21 = generateGoFromPrograms(
    [
      inspectHoo(`
        type Bad = { n: Nat, p: Nat === Bool }
        fn f(x: Bad) -> Nat { x.n }
      `),
    ],
    { fileSlug: "badrec", packageName: "p" },
  );
  assert.match(go21, /func F\(x Bad\) uint64 \{\n\tif !\(false\) \{\n\t\tpanic/);

  // #22: Generic containers preserve erased-type distinctions via _owlSort and runtime decidability checks
  const go22 = generateGoFromPrograms(
    [
      inspectHoo(`
        inductive Box(T: Type(1)) : Type(1) { Mk(x: T) }
        fn a() -> Box(Type) { Box.Mk(Nat) }
        fn b() -> Box(Type) { Box.Mk(Bool) }
        fn gate{T: Type(1)}(x: Box(T), y: Box(T), p: x === y) -> Nat { 1n }
      `),
    ],
    { fileSlug: "b22", packageName: "p" },
  );
  assert.match(go22, /type _owlSort_b22 struct\{\}\nfunc \(_owlSort_b22\) _owlHasErasedType\(\) \{\}/);
  assert.match(go22, /func A\(\) Box\[_owlSort_b22\]/);
  assert.match(go22, /func CheckGate\[T any\]\(x Box\[T\], y Box\[T\]\) \(GateProof\[T\], bool\) \{[\s\S]*?_owlDecidableEq_b22\(x, y\)/);

  // #23: Go proof tokens snapshot non-comparable arguments so caller mutations cannot replay tokens
  const go23 = generateGoFromPrograms(
    [inspectHoo(`fn gate{A: Type}(x: A, p: true) -> A { x }`)],
    { fileSlug: "b23", packageName: "p" },
  );
  assert.match(go23, /func _owlClone_b23\[T any\]\(v T\) T/);
  assert.match(go23, /_arg0: _owlClone_b23\(x\)/);
  assert.match(go23, /!_owlEqual_b23\(prf\._arg0, x\)/);

  // #24: Structurally equivalent Owl records convert to target named Go types
  const go24 = generateGoFromPrograms(
    [
      inspectHoo(`
        type A = { x: Nat }
        type B = { x: Nat }
        fn f(a: A) -> B { a }
      `),
    ],
    { fileSlug: "b24", packageName: "p" },
  );
  assert.match(go24, /func F\(a A\) B \{\n\treturn B\{X: a\.X\}\n\}/);

  // #25: Generic call type arguments preserve named record identity inside enum type args
  const go25 = generateGoFromPrograms(
    [
      inspectHoo(`
        inductive O(T: Type) { Some(x: T), None }
        type R = { n: Nat }
        fn id{T: Type}(v: T) -> T { v }
        fn f(x: O(R)) -> O(R) { id(x) }
      `),
    ],
    { fileSlug: "b25", packageName: "p" },
  );
  assert.match(go25, /return Id\[O\[R\]\]\(x\)/);

  // #26: Higher-order return types match generated lambda signatures
  const go26 = generateGoFromPrograms(
    [
      inspectHoo(`
        type R = { n: Nat }
        fn make() -> (Nat -> R) { x => { n: x } }
      `),
    ],
    { fileSlug: "b26", packageName: "p" },
  );
  assert.match(go26, /func Make\(\) func\(uint64\) R \{\n\treturn func\(x uint64\) R \{/);
  assert.doesNotMatch(go26, /func\(uint64\) struct \{/);

  // #27: Dependent record projections assert concrete expected types at call sites
  const go27 = generateGoFromPrograms(
    [
      inspectHoo(`
        type R = { A: Type, x: A }
        fn get(r: R) -> r.A { r.x }
        fn demo() -> Nat { get({ A: Nat, x: 1n }) }
        fn viaLet() -> Nat { let v: Nat = get({ A: Nat, x: 2n }); v }
      `),
    ],
    { fileSlug: "b27", packageName: "p" },
  );
  assert.match(go27, /func Get\(r R\) any \{\n\treturn r\.X\n\}/);
  assert.match(go27, /return any\(Get\(R\{X: uint64\(1\)\}\)\)\.\(uint64\)/);
  assert.match(go27, /v := any\(Get\(R\{X: uint64\(2\)\}\)\)\.\(uint64\)/);

  // #28: Generic type aliases emit Go 1.18-compatible defined structs, not Go 1.24 generic aliases
  const go28 = generateGoFromPrograms(
    [
      inspectHoo(`
        type Box(A: Type) = { x: A }
        type B(A: Type) = Box(A)
      `),
    ],
    { fileSlug: "b28", packageName: "p" },
  );
  assert.match(go28, /type B\[A any\] struct \{\n\tX A `json:"x"`\n\}/);
  assert.doesNotMatch(go28, /type B\[A any\] = Box\[A\]/);

  // #29: Imported enums referenced only by enum indices are emitted
  const X29 = hoo(`enum Flag { Off, On }`);
  const M29 = hoo(
    { X: X29 },
    `
      use X.{ Flag }
      inductive K(f: Flag) : Type { Mk : K(Flag.On) }
    `,
  );
  const go29 = generateGoFromPrograms([extractOwlMeta(M29)!.checked], { fileSlug: "b29", packageName: "p" });
  assert.match(go29, /type FlagOn struct\{\}/);
  assert.match(go29, /func \(KMk\) _owlTypeArg0\(\) Flag \{\n\treturn FlagOn\{\}/);

  // #30: Go name allocation avoids variant and struct field collisions
  const go30a = generateGoFromPrograms(
    [inspectHoo(`type EA = Nat\nenum E { A }`)],
    { fileSlug: "b30a", packageName: "p" },
  );
  assert.match(go30a, /type EA = uint64/);
  assert.match(go30a, /type E_1 interface \{\n\tisE_1\(\)\n\}/);
  assert.throws(
    () =>
      generateGoFromPrograms(
        [
          inspectHoo(`
            type R = { x: Nat, X: Bool }
            fn mk() -> R { { x: 1n, X: true } }
            fn getX(r: R) -> Bool { r.X }
          `),
        ],
        { fileSlug: "b30b", packageName: "p" },
      ),
    /Go struct field collision in 'type R'.*'x' and 'X'.*Go field 'X'/,
  );

  // #31: Same-package peers resolve imported functions canonically and avoid duplicate Go declarations
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r2-go-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "a.hoo"), "fn f() -> Nat { 1n }\n");
    fs.writeFileSync(path.join(tmpDir, "other.hoo"), "fn f() -> Nat { 2n }\n");
    fs.writeFileSync(
      path.join(tmpDir, "b.hoo"),
      `import { f } from "./other.hoo"\nfn g() -> Nat { f() }\nlaw ok() : g() === 2n { refl }\n`,
    );
    const peers = new Set([path.join(tmpDir, "a.hoo"), path.join(tmpDir, "b.hoo")]);
    const aRes = compileHooFileToGo(path.join(tmpDir, "a.hoo"), { packageName: "p", peerHooFiles: peers });
    const bRes = compileHooFileToGo(path.join(tmpDir, "b.hoo"), {
      packageName: "p",
      peerHooFiles: peers,
      externalSamePkgNames: aRes.emittedSymbols,
    });
    assert.match(aRes.goCode, /func F\(\) uint64 \{\n\treturn uint64\(1\)\n\}/);
    assert.match(bRes.goCode, /func F_1\(\) uint64 \{\n\treturn uint64\(2\)\n\}/);
    assert.match(bRes.goCode, /func G\(\) uint64 \{\n\treturn F_1\(\)\n\}/);

    fs.writeFileSync(path.join(tmpDir, "a2.hoo"), "fn q() -> Nat { 1n }\n");
    fs.writeFileSync(path.join(tmpDir, "b2.hoo"), "fn q() -> Nat { 2n }\n");
    const peers2 = new Set([path.join(tmpDir, "a2.hoo"), path.join(tmpDir, "b2.hoo")]);
    const a2Res = compileHooFileToGo(path.join(tmpDir, "a2.hoo"), { packageName: "p2", peerHooFiles: peers2 });
    const b2Res = compileHooFileToGo(path.join(tmpDir, "b2.hoo"), {
      packageName: "p2",
      peerHooFiles: peers2,
      externalSamePkgNames: a2Res.emittedSymbols,
    });
    assert.match(a2Res.goCode, /func Q\(\) uint64 \{/);
    assert.doesNotMatch(a2Res.goCode, /func Q_1\(\) uint64 \{/);
    assert.match(b2Res.goCode, /func Q_1\(\) uint64 \{/);

    // #32: Repeated imports across Go regions share canonical Go symbol mappings
    const workGo = path.join(tmpDir, "work.go");
    const depHoo = path.join(tmpDir, "dep.hoo");
    const workSrc = [
      "package p",
      "var _ = hooInline(`fn f() -> Nat { 1n }`)",
      "var _ = hooInline(`",
      `  import { f } from "./dep.hoo"`,
      "  fn h() -> Nat { f() }",
      "`)",
      "var _ = hooInline(`",
      `  import { f } from "./dep.hoo"`,
      "  fn k() -> Nat { f() }",
      "  law ok() : k() === 2n { refl }",
      "`)",
      "",
    ].join("\n");
    const overrides = new Map([
      [workGo, workSrc],
      [depHoo, "fn f() -> Nat { 2n }\n"],
    ]);
    fs.writeFileSync(workGo, workSrc);
    fs.writeFileSync(depHoo, "fn f() -> Nat { 2n }\n");
    const res32 = compileGoInlineFileToGo(workGo, {
      packageName: "p",
      sourceOverrides: overrides,
      peerHooFiles: new Set(),
    });
    assert.match(res32.goCode, /func H\(\) uint64 \{\n\treturn F_1\(\)\n\}/);
    assert.match(res32.goCode, /func K\(\) uint64 \{\n\treturn F_1\(\)\n\}/);

    // #33: Go package names preserve identifier casing
    const pkgGo = path.join(tmpDir, "pkg.go");
    fs.writeFileSync(pkgGo, "package MyPkg\nvar _ = hooInline(`fn f() -> Nat { 1n }`)\n");
    const res33 = compileGoInlineFileToGo(pkgGo, { peerHooFiles: new Set() });
    assert.equal(res33.packageName, "MyPkg");
    assert.match(res33.goCode, /^package MyPkg$/m);

    // #34: Standalone `.hoo` and inline `.go` companion outputs cannot overwrite each other
    fs.writeFileSync(path.join(tmpDir, "worker.go"), "package p\nvar _ = hooInline(`fn f() -> Nat { 1n }`)\n");
    fs.writeFileSync(path.join(tmpDir, "worker_inline.hoo"), "fn g() -> Nat { 2n }\n");
    const goOut = getHooGoOutPath(path.join(tmpDir, "worker.go"));
    const hooOut = getHooGoOutPath(path.join(tmpDir, "worker_inline.hoo"));
    assert.notEqual(path.basename(goOut), path.basename(hooOut));
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 2 #35–#47: HooModule inference, declaration imports, CLI checks, and ESM loader edge cases", () => {
  // #35, #36, #37, #39: Inline HooModule promotions, parameterized record aliases, bare bool proof fields, arrow spacing
  typecheckVirtualFiles({
    "hm35.ts": [
      `import { hoo } from "@owl-lang/owl";`,
      `const M = hoo(${JSON.stringify(`
        fn f{n: Nat}(x: Nat) -> Nat { x }
        fn g{n: Nat}(x: Nat) -> Nat { n + x }
        type Box(n: Nat) = { x: Nat }
        fn idx{n: Nat}(b: Box(n)) -> Nat { n }
        type R = { b: Bool, p: b }
        fn useR(r: R) -> Nat { 2n }
        fn tight(x:Nat)->Nat { x }
        fn after() -> Nat { 3n }
      `)});`,
      `const a: bigint = M.f(7n); void a;`,
      `// @ts-expect-error unused implicit n is not promoted`,
      `M.f(1n, 2n);`,
      `const b: bigint = M.g(1n, 2n); void b;`,
      `const c: bigint = M.idx(3n, { x: 1n }); void c;`,
      `const d: bigint = M.useR({ b: true }); void d;`,
      `const e: bigint = M.tight(1n); const f: bigint = M.after(); void e; void f;`,
    ].join("\n"),
  });

  // #38: Declaration support type imports avoid legal user type names
  const M38 = hoo(`
    type OwlModuleMeta = Nat
    fn id(x: OwlModuleMeta) -> Nat { x }
    type OwlProof = Nat
    fn f(n: OwlProof, p: n > 0n) -> Nat { n }
  `);
  const dts38 = generateHooDts(extractOwlMeta(M38)!, "m38.hoo");
  typecheckVirtualFiles({
    "m38.hoo": "",
    "m38.d.hoo.ts": dts38,
    "m38_consumer.ts": [
      `import { id, f } from "./m38.hoo";`,
      `const a: bigint = id(1n); void a;`,
      `const prf = f.check(2n);`,
      `if (prf) { const b: bigint = f(2n, prf); void b; }`,
    ].join("\n"),
  });

  // #40–#43: CLI lexical scoping, consecutive aliases, and region extraction robustness
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r2-cli-"));
  try {
    const write = (f: string, s: string) => fs.writeFileSync(path.join(tmpDir, f), s);
    write(
      "shadow.ts",
      [
        `import { hoo } from "@owl-lang/owl";`,
        "const A = hoo(`fn f() -> Nat { 1n }`);",
        "{",
        "  const A = hoo(`fn f() -> Nat { 2n }`);",
        "}",
        "hoo({ A }, `law bad() : A.f() === 2n { refl }`);",
      ].join("\n"),
    );
    const shadow = spawnSync(process.execPath, [path.resolve("src/cli.mts"), "check", path.join(tmpDir, "shadow.ts")], {
      encoding: "utf8",
    });
    assert.notEqual(shadow.status, 0);
    assert.match(shadow.stderr, /Owl Proof Error/);

    write(
      "alias.ts",
      [
        `import { hoo } from "@owl-lang/owl";`,
        "const A = hoo(`fn f() -> Nat { 1n }`);",
        "const B = A; const C = B;",
        "hoo({ C }, `law ok() : C.f() === 1n { refl }`);",
      ].join("\n"),
    );
    const alias = spawnSync(process.execPath, [path.resolve("src/cli.mts"), "check", path.join(tmpDir, "alias.ts")], {
      encoding: "utf8",
    });
    assert.equal(alias.status, 0, alias.stderr);

    write(
      "unsupported.ts",
      [
        `import { hoo } from "@owl-lang/owl";`,
        "const A = hoo(`fn f() -> Nat { 1n }`);",
        "const deps = { A };",
        "hoo(deps, `law bad() : 0n === 1n { refl }`);",
      ].join("\n"),
    );
    const unsupported = spawnSync(
      process.execPath,
      [path.resolve("src/cli.mts"), "check", path.join(tmpDir, "unsupported.ts")],
      { encoding: "utf8" },
    );
    assert.notEqual(unsupported.status, 0);
    assert.match(unsupported.stderr, /Unsupported inline dependency expression/);

    // Region extraction handles regex after comments, comments in deps, quoted keys, and non-literal deps
    assert.equal(extractHooRegions(`const re = /* ok */ /["']/;\nhoo(\`fn f() -> Nat { 1n }\`);`).length, 1);
    assert.equal(extractHooRegions(`const A = hoo(\`fn f() -> Nat { 1n }\`);\nhoo({ /* } */ A }, \`law bad() : 0n === 1n { refl }\`);`).length, 2);
    const quotedDeps = extractHooRegions(`hoo({ "A": A }, \`fn f() -> Nat { 1n }\`);`);
    assert.deepEqual(quotedDeps[0]?.deps, [{ alias: "A", sourceIdent: "A" }]);
    const nonLitDeps = extractHooRegions(`const deps = { A };\nhoo(deps, \`fn f() -> Nat { 1n }\`);`);
    assert.equal(nonLitDeps[0]?.hasUnparsedDeps, true);

    // #44: Stale generated Go output is reported for explicit file and directory scans
    const goDir = path.join(tmpDir, "gopkg");
    fs.mkdirSync(goDir);
    write("gopkg/worker.go", "package p\n");
    write("gopkg/worker_inline_hoo.gen.go", "// Code generated by Owl (hoo -> go). DO NOT EDIT.\npackage p\n");
    const staleDir = spawnSync(
      process.execPath,
      [path.resolve("src/cli.mts"), "cast", "--go", "--check", goDir],
      { encoding: "utf8" },
    );
    assert.notEqual(staleDir.status, 0);
    assert.match(staleDir.stderr, /Out-of-date pellet/);
    const staleFile = spawnSync(
      process.execPath,
      [path.resolve("src/cli.mts"), "cast", "--go", "--check", path.join(goDir, "worker.go")],
      { encoding: "utf8" },
    );
    assert.notEqual(staleFile.status, 0);

    // #45, #46, #47, #19 (ESM loader): __owlMeta enum dependency, thenable `then` export, query string, __proto__ export
    write("loader_dep1.hoo", "enum __owlMeta { A }\nfn value() -> Nat { 1n }\n");
    write("loader_dep2.hoo", "fn then() -> Nat { 1n }\nfn ok() -> Nat { 2n }\n");
    write("loader_dep3.hoo", "fn hi() -> Nat { 7n }\n");
    write("proto.hoo", "fn __proto__() -> Nat { 1n }\n");
    const runEsm = (code: string) =>
      spawnSync(process.execPath, ["--import", path.resolve("src/register.mts"), "-e", code], {
        encoding: "utf8",
        cwd: tmpDir,
      });
    const r45 = runEsm(
      `import * as X from "./loader_dep1.hoo"; import { hoo } from ${JSON.stringify(path.resolve("src/index.mts"))}; const M = hoo({ X }, "fn f() -> Nat { X.value() }"); if (M.f() !== 1n) process.exit(1);`,
    );
    assert.equal(r45.status, 0, r45.stderr);
    const r46 = runEsm(
      `const M = await import("./loader_dep2.hoo"); if (M.default.ok() !== 2n || typeof M.default.then !== "function") process.exit(1);`,
    );
    assert.equal(r46.status, 0, r46.stderr);
    const r47 = runEsm(
      `const M = await import("./loader_dep3.hoo?v=1"); if (M.default.hi() !== 7n) process.exit(1);`,
    );
    assert.equal(r47.status, 0, r47.stderr);
    const r19 = runEsm(
      `import * as P from "./proto.hoo"; if (P.default.__proto__() !== 1n) process.exit(1);`,
    );
    assert.equal(r19.status, 0, r19.stderr);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
