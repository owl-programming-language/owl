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
import { extractGoPackageDecl } from "../src/go_gen.mts";

function typecheckVirtualFiles(files: Record<string, string>): void {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r3-ts7-"));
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

test("Round 3 #1–#21: Soundness, runtime guards, normalization, callbacks, and equality", () => {
  // #1 match-bound variables do not collide in equality normalization
  assert.throws(() =>
    hoo(`
      enum W { Mk(y: Nat) }
      fn f(n: Nat, x: W) -> Bool {
        (match x { case Mk(y) => y }) == (match x { case Mk(y) => n })
      }
      law lie(n: Nat, x: W) : f(n, x) === true { refl }
    `),
  );
  // #2 recursive functions from distinct modules have distinct identities
  const rec = (i: number) =>
    hoo(`fn f(n: Nat) -> Nat { match n { case Zero => ${i}n, case Succ(k) => f(k) } }`);
  assert.throws(() =>
    hoo({ A: rec(0), B: rec(1) }, `law lie(n: Nat) : A.f(n) === B.f(n) { refl }`),
  );
  // #3 symbolic universe differences are not treated as constructor disjointness
  assert.throws(() =>
    hoo(`
      inductive W@{u,v}(T: Type(max(u,v)+1)) : Type(max(u,v)+1) {
        Here : W@{u,v}(Type(u))
      }
      law f@{u,v}(x: W@{u,v}(Type(v))) : false { match x {} }
      law bad() : false { f@{0,0}(W.Here) }
    `),
  );
  // #4 quoted imported recursive call keeps its original declaration identity
  const X4 = rec(1);
  const M4 = hoo({ X: X4 }, `
    fn f(n: Nat) -> Nat { 0n }
    fn g(n: Nat, p: X.f(n) === 0n) -> Nat { 42n }
  `);
  assert.equal(M4.g.try(2n), null);
  // #5 explicit universe instantiation of imported aliases uses defining globals
  const X5 = hoo(`type Amount = Nat\ntype V@{u} = Amount`);
  assert.throws(() =>
    hoo({ X: X5 }, `type Amount = Bool\nfn f(x: X.V@{0}) -> Bool { x }`),
  );
  // #6 large symbolic Nat offsets do not overflow the compiler stack
  const M6 = hoo(`fn f(n: Nat, p: n + 10000n == 10000n) -> Nat { n }`);
  assert.equal(M6.f.try(0n), 0n);
  // #7 imported enum fields resolve in defining module
  const X7 = hoo(`type Amt = Nat\nenum W { Mk(v: Amt) }`);
  const M7 = hoo({ X: X7 }, `use X.{W}\nfn f(a: W, b: W, p: a === b) -> Nat { 1n }`);
  assert.equal(M7.f.try(X7.W.Mk(1n), X7.W.Mk(1n)), 1n);
  // #8 GADT return indices referencing uniform parameters are validated
  const M8 = hoo(`
    inductive Refl(A: Type, B: Type) : Type { Same : Refl(A, A) }
    fn f(x: Refl(Nat, Bool)) -> Nat { 1n }
  `);
  assert.throws(() => (M8.f as unknown as (x: unknown) => bigint)(M8.Refl.Same), /incompatible with expected index/);
  // #9 conflicting uniform value parameters after implicit recovery are rejected
  const M9 = hoo(`
    inductive Mark(n: Nat) : Type { Here }
    fn f{n: Nat}(a: Mark(n), b: Mark(n)) -> Nat { n }
  `);
  assert.throws(() => M9.f(M9.Mark.Here(7n), M9.Mark.Here(1n)), /does not match expected value/);
  // #10 pre-validation allows valid constructors whose proofs use recovered parameters
  const M10 = hoo(`
    inductive W(n: Nat) : Type { Mk(p: n > 0n) }
    fn mk() -> W(1n) { W.Mk(refl) }
    fn read{n: Nat}(x: W(n)) -> Nat { n }
  `);
  assert.equal(M10.read(M10.mk()), 1n);
  // #11 nested dependent record payloads are validated with caller-level environment
  const M11 = hoo(`
    type R(n: Nat) = { x: Nat, p: x === n }
    inductive Box(A: Type) { Mk(v: A) }
    fn get(i: Nat, k: Nat, b: Box(R(k))) -> Nat { match b { case Mk(v) => v.x } }
  `);
  assert.throws(() => M11.get(0n, 5n, M11.Box.Mk({ x: 0n })), /Record refinement invariant/);
  // #12 recursive implicit recovery validation scales linearly
  const M12 = hoo(`
    inductive V(n: Nat) : Type {
      Z : V(0n),
      S{k: Nat}(v: V(k)) : V(k + 1n)
    }
    fn f{n: Nat}(v: V(n)) -> Nat { n }
  `);
  let deep: { tag: string; v?: unknown } = { tag: "Z" };
  for (let i = 0; i < 14; i++) deep = { tag: "S", v: deep };
  let freezes = 0;
  const originalFreeze = Object.freeze;
  try {
    Object.freeze = ((obj: unknown) => {
      freezes += 1;
      return originalFreeze(obj);
    }) as typeof Object.freeze;
    assert.equal((M12.f as unknown as (v: unknown) => bigint)(deep), 14n);
  } finally {
    Object.freeze = originalFreeze;
  }
  assert.ok(freezes < 400, `expected linear validation freezes, got ${freezes}`);
  // #13 frozen constructors retain immutable hidden metadata
  const M13 = hoo(`
    inductive Mark(n: Nat) : Type { Here }
    fn get{n: Nat}(x: Mark(n)) -> Nat { n }
  `);
  const mark13 = M13.Mark.Here(7n) as Record<PropertyKey, unknown>;
  const sym13 = Object.getOwnPropertySymbols(mark13)[0]!;
  assert.throws(() => {
    (mark13[sym13] as unknown[])[0] = 42n;
  });
  assert.equal((M13.get as unknown as (x: unknown) => bigint)(mark13), 7n);
  // #14 value-dependent parameter domains are checked at runtime
  const M14 = hoo(`fn f(b: Bool, x: if b { Nat } else { Bool }) -> Nat { if b { x } else { 0n } }`);
  assert.throws(() => (M14.f as unknown as (b: boolean, x: unknown) => bigint)(true, "wrong"), /Nat argument/);
  // #15 returned lambdas validate argument invariants
  const M15 = hoo(`
    type Pos = { n: Nat, p: n > 0n }
    fn getter() -> (Pos -> Nat) { x => x.n }
  `);
  assert.throws(() => M15.getter()({ n: 0n }), /Record refinement invariant/);
  assert.equal(M15.getter()({ n: 2n }), 2n);
  // #16 partial application enforces remaining proof obligations
  const M16 = hoo(`
    fn spend(n: Nat, p: n > 0n) -> Nat { n }
    fn partial(n: Nat) -> (n > 0n) -> Nat { spend(n) }
  `);
  assert.throws(() => (M16.partial(0n) as unknown as (x: unknown) => bigint)(123), /proof parameter/);
  assert.equal((M16.partial(2n) as unknown as (x: unknown) => bigint)(123), 2n);
  // #17 unit-valued callbacks normalize observable non-Unit results
  const M17 = hoo(`fn f(g: Nat -> Unit) -> Bool { g(0n) == () }`);
  assert.equal(M17.f(() => 1n as unknown as void), true);
  // #18 record spread evaluates and validates its base exactly once
  const M18 = hoo(`
    type R = { x: Nat, y: Nat, p: x === y }
    fn cp(f: Nat -> R) -> R { { ...f(0n) } }
  `);
  let calls18 = 0n;
  const spread18 = M18.cp(() => {
    calls18 += 1n;
    return { x: calls18, y: calls18 };
  });
  assert.deepEqual(spread18, { x: 1n, y: 1n });
  // #19 stateful callbacks remain consistent across repeated proof checks
  const M19 = hoo(`
    fn gate(f: Nat -> Bool, p: f(0n)) -> Bool { f(0n) }
    law verified(f: Nat -> Bool, p: f(0n)) : gate(f, p) { p }
  `);
  let n19 = 0;
  assert.equal(M19.gate.try(() => ++n19 <= 2), true);
  // #20 failed cyclic Set comparisons roll back speculative seen pairs
  const M20 = hoo(`fn eq{T: Type}(x: T, y: T, p: x === y) -> Bool { true }`);
  const a20: Record<string, unknown> = {};
  const b20: Record<string, unknown> = {};
  const c20 = { back: a20 };
  const d20 = { back: b20 };
  a20.link = c20;
  a20.n = 1;
  b20.link = d20;
  b20.n = 2;
  const left20 = new Set([a20, c20, b20]);
  assert.equal(M20.eq.try(left20, new Set([b20, a20, d20])), null);
  assert.equal(M20.eq.try(left20, new Set([a20, b20, d20])), null);
  assert.equal(M20.eq.try(c20, d20), null);
  // #21 boxed primitives and errors compare by content
  assert.equal(M20.eq.try(new Number(3), new Number(4)), null);
  assert.equal(M20.eq.try(new Error("a"), new Error("b")), null);
  assert.equal(M20.eq.try(new Number(3), new Number(3)), true);
});

test("Round 3 #7–#42: Go codegen guards, indexed data, aliases, and package integration", () => {
  const go = (src: string, fileSlug = "r3", packageName = "p"): string =>
    generateGoFromPrograms([inspectHoo(src)], { fileSlug, packageName });

  // #8 Go static GADT rejection
  const go8 = go(`inductive Refl(A: Type, B: Type) : Type { Same : Refl(A, A) }\nfn f(x: Refl(Nat, Bool)) -> Nat { 1n }`, "g8");
  assert.match(go8, /func F\(x Refl\[uint64\]\) uint64 \{[\s\S]*&& false\) \{/);
  // #9 Go uniform parameter consistency
  const go9 = go(`inductive Mark(n: Nat) : Type { Here }\nfn f{n: Nat}(a: Mark(n), b: Mark(n)) -> Nat { n }`, "g9");
  assert.match(go9, /\(b\._owlTypeArg0\(\) == n\)/);
  // #15 Go returned lambda invariant guards
  const go15 = go(`type Pos = { n: Nat, p: n > 0n }\nfn getter() -> (Pos -> Nat) { x => x.n }`, "g15");
  assert.match(go15, /func\(x Pos\) uint64 \{\n\s*if !\(\(x\.N > uint64\(0\)\)\) \{\n\s*panic\("\[Owl Runtime Guard\] argument invariant failed for lambda"\)/);
  // #16 Go partial application checks remaining proof obligation
  const go16 = go(`fn spend(n: Nat, p: n > 0n) -> Nat { n }\nfn partial(n: Nat) -> (n > 0n) -> Nat { spend(n) }`, "g16");
  assert.match(go16, /func Partial\(n uint64\) uint64 \{[\s\S]*precondition failed for spend/);
  // #18 Go record spread evaluates base once
  const go18 = go(`type R = { x: Nat, y: Nat, p: x === y }\nfn cp(f: Nat -> R) -> R { { ...f(0n) } }`, "g18");
  assert.match(go18, /__owl_spread := func\(\) R \{ res := f\(uint64\(0\)\);/);
  assert.equal((go18.match(/f\(uint64\(0\)\)/g) ?? []).length, 1);
  // #19 Go rejects callback-dependent proof checks
  const go19 = go(`fn gate(f: Nat -> Bool, p: f(0n)) -> Bool { f(0n) }`, "g19");
  assert.match(go19, /func CheckGate\(f func\(uint64\) bool\) \(GateProof, bool\) \{\n\t_ = f\n\treturn GateProof\{\}, false\n\}/);
  // #22 mutated proof-gated variant fields are re-validated
  const go22 = go(`inductive Pos : Type { Mk(n: Nat, p: n > 0n) }\nfn get(x: Pos) -> Nat { match x { case Mk(n, _) => n } }`, "g22");
  assert.match(go22, /switch v := any\(x\)\.\(type\) \{ case PosMk: _ = v; return v\._owlValidatedCheck\(\) && \(v\.N > uint64\(0\)\);/);
  // #23 enum payload nested record invariants are checked
  const go23 = go(`type Pos = { n: Nat, p: n > 0n }\nenum W { Mk(x: Pos) }\nfn get(w: W) -> Nat { match w { case Mk(x) => x.n } }`, "g23");
  assert.match(go23, /case WMk: _ = v; return \(v\.X\.N > uint64\(0\)\);/);
  // #24 refinement helper validates nested record fields
  const go24 = go(`type Pos = { n: Nat, p: n > 0n }\ntype Outer = { v: Pos, p: true }`, "g24");
  assert.match(go24, /func CheckOuter\(v Pos\) \(Outer, bool\) \{\n\tif !\(\(v\.N > uint64\(0\)\) && true\)/);
  // #25 constructor recovers uniform parameters from child enums
  const go25 = go(`inductive Mark(n: Nat) : Type { Here }\ninductive Wrap(n: Nat) : Type { Mk(m: Mark(n)) }\nfn read{n: Nat}(x: Wrap(n)) -> Nat { n }`, "g25");
  assert.match(go25, /func \(c WrapMk\) _owlTypeArg0\(\) uint64 \{ return c\.M\._owlTypeArg0\(\) \}/);
  assert.doesNotMatch(go25, /if !\(false\)/);
  // #26 indexed aliases recover indices and compile matches
  const go26 = go(`inductive Ix(n: Nat) : Type { Mk(x: Nat) : Ix(x) }\ntype I(n: Nat) = Ix(n)\ninductive W : Type { Wrap{k: Nat}(x: I(k)) }\nfn read(w: W) -> Nat { match w { case Wrap(k, _) => k } }`, "g26");
  assert.match(go26, /k := sv\.X\._owlTypeArg0\(\)\n\s*return k/);
  assert.doesNotMatch(go26, /return _owlSort_g26\{\}/);
  // #27 implicit recovery through aliases in Go
  const go27 = go(`inductive Ix(n: Nat) : Type { Mk(x: Nat) : Ix(x) }\ntype I(n: Nat) = Ix(n)\nfn get{n: Nat}(x: I(n)) -> Nat { n }`, "g27");
  assert.match(go27, /func Get\(x I\) uint64/);
  // #28–#30 proof snapshots preserve cycles, map key identity, and private fields
  const go28 = go(`fn gate{A: Type}(x: A, p: true) -> A { x }`, "g28");
  assert.match(go28, /seen map\[_owlCloneKey_g28\]reflect\.Value/);
  assert.match(go28, /out\.SetMapIndex\(iter\.Key\(\), _owlCloneVal_g28\(iter\.Value\(\), seen\)\)/);
  assert.match(go28, /reflect\.NewAt\(out\.Field\(i\)\.Type\(\), unsafe\.Pointer\(out\.Field\(i\)\.UnsafeAddr\(\)\)\)/);
  // #31 pointer representations are rejected by enum guards
  const go31 = go(`enum W { A, B }\nfn gate(w: W, p: true) -> Nat { match w { case A => 1n, case B => 2n } }`, "g31");
  assert.match(go31, /switch v := any\(w\)\.\(type\) \{ case WA: _ = v; return true; case WB: _ = v; return true; default: return false \}/);
  // #32–#33 generic aliases are transparently expanded
  const go32 = go(`type Id(T: Type) = T\nfn f(x: Id(Nat)) -> Nat { x }`, "g32");
  assert.doesNotMatch(go32, /type Id\[/);
  assert.match(go32, /func F\(x uint64\) uint64 \{\n\treturn x\n\}/);
  const go33 = go(`type F(T: Type) = Nat\nfn f(x: F(Nat)) -> Nat { x }`, "g33");
  assert.doesNotMatch(go33, /type F\[/);
  assert.match(go33, /func F\(x uint64\) uint64 \{\n\treturn x\n\}/);
  // #34–#35 structural record conversions at call, equality, and nested return boundaries
  const go34 = go(`type A = { x: Nat }\ntype B = { x: Nat }\nfn get(x: A) -> Nat { x.x }\nfn f(b: B) -> Nat { get(b) }\nfn eq(a: A, b: B) -> Bool { a == b }`, "g34");
  assert.match(go34, /return Get\(A\{X: b\.X\}\)/);
  assert.match(go34, /\(a == A\{X: b\.X\}\)/);
  const go35 = go(`type A = { x: Nat }\ntype B = { x: Nat }\ntype X = { a: A }\ntype Y = { a: B }\nfn conv(x: X) -> Y { x }`, "g35");
  assert.match(go35, /return Y\{A: B\{X: x\.A\.X\}\}/);
  // #36 dependent return assertions inside arithmetic
  const go36 = go(`fn f(b: Bool) -> (if b { Nat } else { Bool }) { if b { 1n } else { false } }\nfn g() -> Nat { f(true) + 1n }`, "g36");
  assert.match(go36, /_owlNatAdd_g36\(any\(F\(true\)\)\.\(uint64\), uint64\(1\)\)/);
  // #37 type parameters avoid package-level function names
  const go37 = go(`fn f{T: Type}(x: T) -> T { x }\nfn g{F: Type}(x: F) -> F { f(x) }`, "g37");
  assert.match(go37, /func G\[F1 any\]\(x F1\) F1 \{\n\treturn F\[F1\]\(x\)\n\}/);
  // #38 case-folded variants get unique declarations
  const go38 = go(`enum E { a, A }`, "g38");
  assert.match(go38, /type EA struct\{\}/);
  assert.match(go38, /type EA_1 struct\{\}/);
  assert.match(go38, /func NewEA_1\(\) E \{ return EA_1\{\} \}/);
  // #42 package names preserve legal identifiers
  assert.match(go(`fn f() -> Nat { 1n }`, "g42a", "_foo"), /^package _foo$/m);
  assert.match(go(`fn f() -> Nat { 1n }`, "g42b", "世界"), /^package 世界$/m);
  assert.equal(extractGoPackageDecl("package 世界\n"), "世界");
  assert.equal(extractGoPackageDecl("package _foo\n"), "_foo");
  // #7 Go comparability of imported enum fields
  const X7g = hoo(`type Amt = Nat\nenum W { Mk(v: Amt) }`);
  const M7g = hoo({ X: X7g }, `use X.{W}\nfn f(a: W, b: W, p: a === b) -> Nat { 1n }`);
  const go7 = generateGoFromPrograms([extractOwlMeta(M7g)!.checked], { fileSlug: "g7", packageName: "p" });
  assert.match(go7, /func F\(a W, b W, prf FProof\) uint64/);

  // #39–#41 cross-file symbol identity, reservations, and collision-resistant slugs
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r3-go-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "a.hoo"), "fn f() -> Nat { 1n }\n");
    fs.writeFileSync(path.join(tmpDir, "b.hoo"), "fn f() -> Nat { 2n }\n");
    fs.writeFileSync(
      path.join(tmpDir, "consumer.go"),
      'package p\n\nvar _ = hooInline(`\n  import { f } from "./b.hoo"\n  fn g() -> Nat { f() }\n  law ok() : g() === 2n { refl }\n`)\n',
    );
    const peers = new Set([path.join(tmpDir, "a.hoo"), path.join(tmpDir, "b.hoo")]);
    const aRes = compileHooFileToGo(path.join(tmpDir, "a.hoo"), { packageName: "p", peerHooFiles: peers });
    const bRes = compileHooFileToGo(path.join(tmpDir, "b.hoo"), {
      packageName: "p",
      peerHooFiles: peers,
      externalSamePkgNames: aRes.emittedSymbols,
    });
    assert.match(bRes.goCode, /func F_1\(\) uint64/);
    const consumerRes = compileGoInlineFileToGo(path.join(tmpDir, "consumer.go"), {
      packageName: "p",
      peerHooFiles: peers,
      externalSamePkgNames: new Set([...(aRes.emittedSymbols ?? []), ...(bRes.emittedSymbols ?? [])]),
    });
    assert.match(consumerRes.goCode, /func G\(\) uint64 \{\n\treturn F_1\(\)\n\}/);

    fs.writeFileSync(path.join(tmpDir, "c.hoo"), "fn f() -> Nat { 3n }\n");
    const peers3 = new Set([path.join(tmpDir, "a.hoo"), path.join(tmpDir, "b.hoo"), path.join(tmpDir, "c.hoo")]);
    const c1 = compileHooFileToGo(path.join(tmpDir, "a.hoo"), { packageName: "q", peerHooFiles: peers3 });
    const c2 = compileHooFileToGo(path.join(tmpDir, "b.hoo"), {
      packageName: "q",
      peerHooFiles: peers3,
      externalSamePkgNames: c1.emittedSymbols,
    });
    const c3 = compileHooFileToGo(path.join(tmpDir, "c.hoo"), {
      packageName: "q",
      peerHooFiles: peers3,
      externalSamePkgNames: new Set([...(c1.emittedSymbols ?? []), ...(c2.emittedSymbols ?? [])]),
    });
    assert.match(c1.goCode, /func F\(\)/);
    assert.match(c2.goCode, /func F_1\(\)/);
    assert.match(c3.goCode, /func F_2\(\)/);

    fs.writeFileSync(path.join(tmpDir, "p1.hoo"), "fn f(n: Nat, p: true) -> Nat { n }\n");
    fs.writeFileSync(path.join(tmpDir, "p2.hoo"), "fn f(n: Nat, p: true) -> Nat { n }\n");
    const peersP = new Set([path.join(tmpDir, "p1.hoo"), path.join(tmpDir, "p2.hoo")]);
    const p1 = compileHooFileToGo(path.join(tmpDir, "p1.hoo"), { packageName: "r", peerHooFiles: peersP });
    const p2 = compileHooFileToGo(path.join(tmpDir, "p2.hoo"), {
      packageName: "r",
      peerHooFiles: peersP,
      externalSamePkgNames: p1.emittedSymbols,
    });
    assert.match(p1.goCode, /func _owl_f\(/);
    assert.match(p2.goCode, /func _owl_f_1\(/);

    fs.writeFileSync(path.join(tmpDir, "a-b.hoo"), "fn f() -> Nat { 1n }\n");
    fs.writeFileSync(path.join(tmpDir, "a_b.hoo"), "fn g() -> Nat { 2n }\n");
    const d1 = compileHooFileToGo(path.join(tmpDir, "a-b.hoo"), { packageName: "s" });
    const d2 = compileHooFileToGo(path.join(tmpDir, "a_b.hoo"), { packageName: "s" });
    const slug1 = /type (_owlSort_[A-Za-z0-9_]+) struct/.exec(d1.goCode)?.[1];
    const slug2 = /type (_owlSort_[A-Za-z0-9_]+) struct/.exec(d2.goCode)?.[1];
    assert.ok(slug1 && slug2);
    assert.notEqual(slug1, slug2);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 3 #8, #16, #27, #43–#52: TypeScript declarations and HooModule inference", () => {
  const X = hoo(`type Amount = Nat\nenum W { Mk(v: Amount) }`);
  const Mw = hoo({ X }, `type Amount = Bool\nfn get(x: X.W) -> Nat { match x { case Mk(v) => v } }`);
  const dts43 = generateHooDts(extractOwlMeta(Mw)!, "m43.hoo");
  const M44 = hoo(`type string = Nat\nfn f(x: string) -> Nat { x }`);
  const dts44 = generateHooDts(extractOwlMeta(M44)!, "m44.hoo");
  const M45 = hoo(`type Record(A: Type) = { x: A }\nfn f(x: Record(Nat)) -> Nat { x.x }`);
  const dts45 = generateHooDts(extractOwlMeta(M45)!, "m45.hoo");
  const M46 = hoo(`inductive Expr(T: Type) : Type { N(n: Nat) : Expr(Nat), B(b: Bool) : Expr(Bool) }`);
  const dts46 = generateHooDts(extractOwlMeta(M46)!, "m46.hoo");
  const Mref = hoo(`inductive Refl(A: Type, B: Type) : Type { Same : Refl(A, A) }\nfn f(x: Refl(Nat, Bool)) -> Nat { 1n }`);
  const dtsRef = generateHooDts(extractOwlMeta(Mref)!, "mref.hoo");
  const M16 = hoo(`fn spend(n: Nat, p: n > 0n) -> Nat { n }\nfn partial(n: Nat) -> (n > 0n) -> Nat { spend(n) }`);
  const dts16 = generateHooDts(extractOwlMeta(M16)!, "m16.hoo");

  typecheckVirtualFiles({
    "m43.hoo": "",
    "m43.d.hoo.ts": dts43,
    "m44.hoo": "",
    "m44.d.hoo.ts": dts44,
    "m45.hoo": "",
    "m45.d.hoo.ts": dts45,
    "m46.hoo": "",
    "m46.d.hoo.ts": dts46,
    "mref.hoo": "",
    "mref.d.hoo.ts": dtsRef,
    "m16.hoo": "",
    "m16.d.hoo.ts": dts16,
    "consumer.ts": [
      `import { get } from "./m43.hoo";`,
      `const v43: bigint = get({ tag: "Mk", v: 1n }); void v43;`,
      `// @ts-expect-error imported payload is bigint, not boolean`,
      `get({ tag: "Mk", v: true });`,
      `import { f as f44 } from "./m44.hoo";`,
      `const v44: bigint = f44(1n); void v44;`,
      `import { f as f45 } from "./m45.hoo";`,
      `const v45: bigint = f45({ x: 1n }); void v45;`,
      `import { Expr } from "./m46.hoo";`,
      `// @ts-expect-error phantom indices are not callable runtime members`,
      `Expr.N(1n).__owlTypeIdx0(2n);`,
      `import { f as fRef, Refl } from "./mref.hoo";`,
      `// @ts-expect-error Same requires equal indices`,
      `fRef(Refl.Same);`,
      `import { partial } from "./m16.hoo";`,
      `// @ts-expect-error remaining proof cannot be supplied by a number`,
      `partial(0n)(123);`,
    ].join("\n"),
  });

  const hmCases: Array<[string, string, string]> = [
    [
      "M47",
      `fn f() -> String { "}" }\nfn g() -> Nat { 1n }`,
      `M47.g();`,
    ],
    [
      "M48a",
      `type R = { n: Nat }\nfn f{n: Nat}(r: R) -> Nat { r.n }`,
      `M48a.f({ n: 1n });`,
    ],
    [
      "M48b",
      `type Box(n: Nat) = { x: Nat }\nfn f{n: Nat}(b: Box(n)) -> Nat { b.x }`,
      `M48b.f({ x: 1n });`,
    ],
    [
      "M49",
      `fn IsPos(x: Nat) -> Bool { x > 0n }\nfn g(x: Nat, p: IsPos(x)) -> Nat { x }`,
      `const v49: bigint | null = M49.g.try(1n); void v49;`,
    ],
    [
      "M50a",
      `type Box(T: Type) = { x: T }\nfn box(x: Nat) -> Box(Nat) { { x: x } }`,
      `const v50: bigint = M50a.box(1n).x; void v50;`,
    ],
    [
      "M50b",
      `type Alias(T: Type) = T\nfn f(x: Alias(Nat)) -> Nat { x }`,
      `M50b.f(1n);`,
    ],
    [
      "M51",
      `fn f{A: Type}{B: Type}{C: Type}(a: A, b: B, c: C, p: true) -> A { a }`,
      `const v51: bigint | null = M51.f.try(1n, true, 1n); void v51;`,
    ],
    [
      "M52",
      `inductive Wrap(n: Nat) : Type { Here }`,
      `// @ts-expect-error\nM52.Wrap.Missing(1n);\nM52.Wrap.Here(1n);`,
    ],
    [
      "MRef",
      `inductive Refl(A: Type, B: Type) : Type { Same : Refl(A, A) }\nfn f(x: Refl(Nat, Bool)) -> Nat { 1n }`,
      `// @ts-expect-error\nMRef.f(MRef.Refl.Same);`,
    ],
    [
      "M16",
      `fn spend(n: Nat, p: n > 0n) -> Nat { n }\nfn partial(n: Nat) -> (n > 0n) -> Nat { spend(n) }`,
      `// @ts-expect-error\nM16.partial(0n)(123);`,
    ],
    [
      "M46",
      `inductive Expr(T: Type) : Type { N(n: Nat) : Expr(Nat), B(b: Bool) : Expr(Bool) }`,
      `// @ts-expect-error\nM46.Expr.N(1n).__owlTypeIdx0(2n);`,
    ],
  ];
  const hmSource = [
    `import { hoo } from "@owl-lang/owl";`,
    ...hmCases.flatMap(([name, code]) => [`const ${name} = hoo(${JSON.stringify(code)});`]),
    ...hmCases.flatMap(([, , consumer]) => [consumer]),
  ].join("\n");
  typecheckVirtualFiles({ "hm.ts": hmSource });
});

test("Round 3 #53–#54: Loader, inline regions, CLI dependency analysis, and obsolete pellets", () => {
  // Region extraction edge cases
  assert.equal(extractHooRegions('hoo({...deps}, `law bad():false{refl}`);').length, 1);
  assert.equal(extractHooRegions('hoo({A: obj.mod}, `law bad():false{refl}`);')[0]?.hasUnparsedDeps, true);
  assert.equal(extractHooRegions('hoo(getDeps(), `law bad():false{refl}`);')[0]?.hasUnparsedDeps, true);
  assert.equal(extractHooRegions('hoo("law bad():false{refl}");').length, 1);
  assert.equal(extractHooRegions('const text = `${hoo(`law bad():false{refl}`)}`;').length, 1);
  assert.equal(extractHooRegions('if (true) /["]/.test("foo");\nhoo(`law bad():false{refl}`);').length, 1);
  assert.equal(
    extractHooRegions('const A = /* module */ hoo(`fn f()->Nat{1n}`);\nhoo({A}, `law t():A.f() === 1n{refl}`);').length,
    2,
  );

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r3-cli-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    fs.writeFileSync(path.join(tmpDir, "core.hoo"), "fn f() -> Nat { 1n }\n");
    fs.writeFileSync(path.join(tmpDir, "undefined_export.hoo"), "fn undefined() -> Nat { 1n }\n");
    const failingFiles: Record<string, string> = {
      "regex.ts": 'const re = /["]/;\nhoo(`law bad():false{refl}`);',
      "alias-skip.ts": 'const S = "abc";\nconst B = S;\nhoo(`law bad():false{refl}`);',
      "alias-shadow.ts": "const A = hoo(`fn f()->Nat{1n}`);\nconst B = A;\n{\n const A = hoo(`fn f()->Nat{2n}`);\n hoo({B}, `law t():B.f() === 2n{refl}`);\n}",
      "ordinary-shadow.ts": "const A = hoo(`fn f()->Nat{1n}`);\n{\n const A = {};\n hoo({A}, `law t():A.f() === 1n{refl}`);\n}",
      "reassign.ts": "const A = hoo(`fn f()->Nat{1n}`);\nconst B = hoo(`fn f()->Nat{2n}`);\nlet C = A;\nC = B;\nhoo({C}, `law t():C.f() === 1n{refl}`);",
      "unparsed1.ts": "hoo({...deps}, `law bad():false{refl}`);",
      "unparsed2.ts": "hoo({A: obj.mod}, `law bad():false{refl}`);",
      "unparsed3.ts": "hoo(getDeps(), `law bad():false{refl}`);",
      "quoted.ts": 'hoo("law bad():false{refl}");',
      "interp.ts": "const text = `${hoo(`law bad():false{refl}`)}`;",
      "control-regex.ts": 'if (true) /["]/.test("foo");\nhoo(`law bad():false{refl}`);',
    };
    for (const [name, content] of Object.entries(failingFiles)) {
      const abs = path.join(tmpDir, name);
      fs.writeFileSync(abs, content);
      const r = spawnSync("node", ["src/cli.mts", "check", abs], { encoding: "utf8" });
      assert.notEqual(r.status, 0, `${name} should fail checking`);
    }
    const okComment = path.join(tmpDir, "comment.ts");
    fs.writeFileSync(
      okComment,
      'const A = /* module */ hoo(`fn f()->Nat{1n}`);\nhoo({A}, `law t():A.f() === 1n{refl}`);',
    );
    assert.equal(spawnSync("node", ["src/cli.mts", "check", okComment], { encoding: "utf8" }).status, 0);
    const okQuery = path.join(tmpDir, "query.ts");
    fs.writeFileSync(okQuery, 'import * as X from "./core.hoo?v=1";\nhoo({X}, `fn t()->Nat{1n}`);');
    assert.equal(spawnSync("node", ["src/cli.mts", "check", okQuery], { encoding: "utf8" }).status, 0);

    // ESM export named `undefined` loads without TDZ failure
    fs.writeFileSync(
      path.join(tmpDir, "loader_main.mts"),
      [
        `import { registerHooLoader } from ${JSON.stringify(path.resolve("src/register.mts"))};`,
        `registerHooLoader();`,
        `const M = await import("./undefined_export.hoo");`,
        `console.log(typeof M.default.undefined, M.default.undefined());`,
      ].join("\n"),
    );
    const loaderRun = spawnSync("node", ["loader_main.mts"], { cwd: tmpDir, encoding: "utf8" });
    assert.equal(loaderRun.status, 0, loaderRun.stderr);
    assert.match(loaderRun.stdout, /function 1n/);

    // #54 removing the final Go region produces a valid, stable generated file
    const workerPath = path.join(tmpDir, "worker.go");
    fs.writeFileSync(workerPath, "package p\n\nvar _ = hooInline(`fn f() -> Nat { 1n }`)\n");
    const cast1 = spawnSync("node", ["src/cli.mts", "cast", "--go", workerPath], { encoding: "utf8" });
    assert.equal(cast1.status, 0, cast1.stderr);
    fs.writeFileSync(workerPath, "package p\n");
    const cast2 = spawnSync("node", ["src/cli.mts", "cast", "--go", workerPath], { encoding: "utf8" });
    assert.equal(cast2.status, 0, cast2.stderr);
    const outPath = path.join(tmpDir, "worker_inline_hoo.gen.go");
    const emptyGenerated = fs.readFileSync(outPath, "utf8");
    assert.match(emptyGenerated, /^package p$/m);
    const check2 = spawnSync("node", ["src/cli.mts", "cast", "--go", "--check", workerPath], {
      encoding: "utf8",
    });
    assert.equal(check2.status, 0, check2.stderr);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
