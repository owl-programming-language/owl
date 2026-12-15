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
  loadHooModule,
} from "../src/index.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";
import { extractOwlMeta } from "../src/module.mts";

function typecheckVirtualFiles(files: Record<string, string>): void {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r4-ts7-"));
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

test("Round 4 #1–#10: checker soundness, normalization, universes, and bounded index refinement", () => {
  // #1 match binder cannot escape into a later lambda
  assert.throws(() =>
    hoo(`
      enum W { Mk(t:Nat,b:Bool,h:b) }
      law all(w:W) : (b:Bool) -> b { let p = match w { case Mk(t,b,h) => h }; b => p }
      law boom() : false { all(W.Mk(0n,true,refl),false) }
    `),
  );
  // #2 projecting neutral conditional compares at correct binder depth
  assert.throws(() =>
    hoo(`
      enum W { Mk(k:Nat) }
      type R = {x:Nat}
      fn f(n:Nat,b:Bool,w:W) -> Nat {
        let r:R = if b { {x: match w {case Mk(k) => k}} } else { {x: match w {case Mk(k) => n}} };
        r.x
      }
      law lie(n:Nat,b:Bool,w:W) : f(n,b,w) === (match w {case Mk(k) => k}) { refl }
      law boom() : 0n === 1n { lie(0n,false,W.Mk(1n)) }
    `),
  );
  // #3 duplicate inferred record fields are rejected
  assert.throws(() => hoo(`fn bad() -> Nat { let r = {x:1n,x:true}; r.x }`));
  // #4/#5 quoting over imported modules preserves declaration identity and module globals
  const X4 = hoo(`
    fn f(n:Nat)->Nat { match n {case Zero=>1n, case Succ(k)=>f(k)} }
    fn alias(n:Nat)->Nat { f(n) }
  `);
  assert.throws(() =>
    hoo({ X: X4 }, `
      fn f(n:Nat)->Nat {0n}
      law lie(n:Nat): X.alias(n) === 0n { if true {refl} else {refl} }
      law boom(): 1n === 0n {lie(1n)}
    `),
  );
  const X5 = hoo(`enum W { Mk }\nfn f()->Nat {0n}`);
  assert.throws(() =>
    hoo({ X: X5 }, `
      use X.{W}
      fn f()->Nat {1n}
      law lie(w:W): (match w {case Mk=>f()}) === (match w {case Mk=>0n}) { if true {refl} else {refl} }
      law bad():1n === 0n {lie(W.Mk)}
    `),
  );
  // #6 distinct module revisions have distinct declaration identities
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r4-rev-"));
  try {
    const p = path.resolve(tmpDir, "a.hoo");
    const revision = (n: number) =>
      loadHooModule(p, {
        sourceOverrides: new Map([[p, `fn f(n:Nat)->Nat { match n {case Zero=>${n}n,case Succ(k)=>f(k)} }`]]),
      }).runtimeExports;
    const A = revision(0);
    const B = revision(1);
    assert.throws(() =>
      hoo({ A, B }, `law lie(n:Nat): A.f(n) === B.f(n) {refl}\nlaw boom():0n === 1n {lie(0n)}`),
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
  // #7 unsafe integer universe levels are rejected
  assert.throws(() => inspectHoo(`fn bad() -> Sort(9007199254740992) { Sort(9007199254740992) }`));
  // #8 large concrete GADT indices refine without stack overflow
  const M8 = hoo(`
    inductive I(n:Nat):Type { Mk:I(1000000000n) }
    fn f(x:I(1000000000n))->Nat { match x {case Mk=>1n} }
    fn g()->Nat{f(I.Mk)}
  `);
  assert.equal(M8.g(), 1n);
  // #9 expected-type checking of let preserves universe parameters
  const M9 = hoo(`fn f@{u}(A:Type(u)) -> Type(u) { let x = A; let B:Type(u) = x; B }\nfn g()->Type { f(Nat) }`);
  assert.equal(typeof M9.f, "function");
  // #10 singleton Prop elimination into data is rejected
  assert.throws(() =>
    hoo(`
      inductive W(n:Nat) : Prop { Mk{k:Nat} : W(k) }
      fn get(n:Nat,p:W(n))->Nat { match p {case Mk(k)=>k} }
      fn f()->Nat {get(2n,W.Mk)}
    `),
  );
});

test("Round 4 #11–#26: JavaScript runtime guards, callbacks, erasure, and equality", () => {
  // #11 callback memoization across forwarding
  const M11 = hoo(`
    fn apply(f:Nat->Bool)->Bool {f(0n)}
    fn gate(f:Nat->Bool,p:f(0n))->Bool {apply(f)}
    law valid(f:Nat->Bool,p:f(0n)):gate(f,p) {p}
  `);
  let i11 = 0;
  assert.equal(M11.gate.try(() => ++i11 <= 2), true);
  // #12 dependent record and constructor fields reject wrong runtime types
  const M12 = hoo(`
    type R={b:Bool,x:if b {Nat} else {Bool}}
    fn f(r:R)->R {r}
  `);
  assert.throws(() => M12.f({ b: true, x: -1n }));
  const M12e = hoo(`inductive W : Type { Mk(b:Bool,x:if b {Nat} else {Bool}) }\nfn read(w:W)->Nat { match w {case Mk(b,x)=>if b {x} else {0n}} }`);
  assert.throws(() => (M12e.read as unknown as (w: unknown) => bigint)({ tag: "Mk", b: true, x: "oops" }));
  // #13 returned lambdas validate captured dependent domains
  const M13 = hoo(`fn f(b:Bool) -> (if b {Nat} else {Bool}) -> Nat { x => if b {x} else {0n} }`);
  assert.throws(() => M13.f(true)("oops" as unknown as bigint));
  assert.equal(M13.f(true)(3n), 3n);
  // #14 dependent callback return narrowed/validated
  const M14 = hoo(`fn f(g:(b:Bool)->if b {Nat} else {Bool})->Nat { g(true) }`);
  assert.throws(() => M14.f(() => false as unknown as bigint));
  // #15 universe alias specialization validates payload
  const M15 = hoo(`type U=Type\ninductive Box(A:U) { Mk(x:A) }\nfn read(b:Box(Nat))->Nat { match b {case Mk(x)=>x} }`);
  assert.throws(() => (M15.read as unknown as (x: unknown) => bigint)({ tag: "Mk", x: false }));
  // #16 closed disjoint GADT index constructors fail guards
  const M16 = hoo(`inductive Refl(A:Type,B:Type):Type { Same:Refl(A,A) }\nfn f(x:Refl(Nat,Nat -> Nat))->Nat {1n}`);
  assert.throws(() => (M16.f as unknown as (x: unknown) => bigint)(M16.Refl.Same));
  // #17 implicit recovery rechecks prevalidated children
  const M17 = hoo(`
    inductive I(n:Nat,m:Nat):Type { Mk(i:Nat,j:Nat):I(i,j) }
    inductive W : Type { Wrap{k:Nat}(x:I(k,k)) }
    fn get(w:W)->Nat { match w {case Wrap(k,x)=>k} }
  `);
  const x17 = M17.I.Mk(1n, 2n);
  assert.throws(() => M17.get({ tag: "Wrap", x: x17 }));
  assert.throws(() => M17.W.Wrap(x17));
  // #18 expected index evaluation exceptions are not silently skipped
  const M18 = hoo(`inductive I(n:Nat):Type { Mk(k:Nat):I(k) }\nfn f(g:Nat->Nat,x:I(g(0n)))->Nat {1n}`);
  assert.throws(() => M18.f(() => { throw new Error("no"); }, M18.I.Mk(2n)), /no/);
  // #19 recoverable Unit index returns undefined
  const M19 = hoo(`inductive U(u:Unit):Type { Mk:U(()) }\nfn get{u:Unit}(x:U(u))->Unit {u}`);
  assert.equal(M19.get(M19.U.Mk), undefined);
  // #20 record getters read once
  const M20 = hoo(`type R={x:Nat}\nfn f(r:R,n:Nat)->Nat {r.x}`);
  let i20 = 0;
  assert.equal(M20.f({ get x() { return BigInt(++i20); } }, 0n), 1n);
  // #21 proof lambdas for uninhabited propositions reject invocation
  const M21 = hoo(`inductive No : Prop {}\nfn f() -> No -> Nat { p => 42n }\nfn g() -> (Nat -> false) -> Nat {p=>42n}`);
  assert.throws(() => (M21.f() as unknown as (x: unknown) => bigint)(undefined));
  assert.throws(() => (M21.g() as unknown as (x: unknown) => bigint)(() => ({})));
  // #22 statically verified internal proof arguments are accepted
  const M22 = hoo(`fn forType(A:Type,p:A === Nat)->Nat {1n}\nfn g()->Nat { forType(Nat,refl) }`);
  assert.equal(M22.g(), 1n);
  // #23–#26 equality and proof snapshot cloning
  const M23 = hoo(`fn id{A:Type}(x:A,p:true)->A {x}`);
  const e23 = new Error("x");
  assert.equal(M23.id.try(e23), e23);
  const e24 = new Error("cycle");
  e24.cause = e24;
  assert.notEqual(M23.id.check(e24), null);
  const M25 = hoo(`fn eq{A:Type}(x:A,y:A,p:x === y)->Bool {true}`);
  assert.equal(
    M25.eq.try(Object.assign(new Number(1), { v: 1 }), Object.assign(new Number(1), { v: 2 })),
    null,
  );
  const a26 = new SharedArrayBuffer(2);
  const b26 = new SharedArrayBuffer(2);
  new Uint8Array(b26)[0] = 2;
  assert.equal(M25.eq.try(a26, b26), null);
  assert.throws(() => M25.eq.try(Promise.resolve(1), Promise.resolve(2)));
});

test("Round 4 #27–#45: Go codegen forward imports, guards, structural conversions, and snapshots", () => {
  const go = (src: string, slug = "r4", packageName = "p"): string =>
    generateGoFromPrograms([inspectHoo(src)], { fileSlug: slug, packageName });

  // #28 proof lambda enforces remaining obligation
  const go28 = go(`type R={n:Nat,p:n>0n}\nfn f(n:Nat) -> (n>0n) -> R { p => {n:n,p:p} }`, "g28");
  assert.match(go28, /precondition failed for proof lambda/);
  // #29 staged partial applications evaluate guarded args once
  const go29 = go(`fn f(n:Nat,p:n>0n)->Nat {n}\nfn part(g:Nat->Nat)->(g(0n)>0n)->Nat { f(g(0n)) }`, "g29");
  assert.equal((go29.match(/g\(uint64\(0\)\)/g) ?? []).length, 1);
  assert.match(go29, /_owlArg := g\(uint64\(0\)\)/);
  // #30 callback-dependent record/enum validation rejects
  const go30 = go(`type R={f:Nat->Bool,p:f(0n)}\nfn f(r:R)->Bool {r.f(0n)}`, "g30");
  assert.match(go30, /func CheckR\(f func\(uint64\) bool\) \(R, bool\) \{\n\tif !\(false\)/);
  assert.match(go30, /argument invariant failed for F/);
  const go30e = go(`inductive W : Type { Mk(f:Nat->Bool,p:f(0n)) }\nfn get(w:W)->Bool { match w {case Mk(f,p)=>f(0n)} }`, "g30e");
  assert.match(go30e, /_owlValidatedCheck\(\) && false/);
  // #31 recursive enum validator recurses
  const go31 = go(`inductive Tree : Type { Leaf(n:Nat,p:n>0n), Branch(t:Tree) }\nfn f(t:Tree,p:true)->Nat {1n}`, "g31");
  assert.match(go31, /_owlRec = func\(_owlV Tree\) bool/);
  assert.match(go31, /_owlRec\(v\.T\)/);
  // #32 generic enum validation keeps concrete type arguments
  const go32 = go(`type Pos={n:Nat,p:n>0n}\ninductive Box(A:Type) { Mk(v:A) }\nfn f(b:Box(Pos))->Nat { match b {case Mk(v)=>v.n} }`, "g32");
  assert.match(go32, /case BoxMk\[Pos\]: _ = v; return \(v\.V\.N > uint64\(0\)\)/);
  const go32b = go(`inductive Wrap(A:Type) {Mk(x:A)}\ninductive Outer(A:Type) {O(w:Wrap(A))}\nfn f(o:Outer(Nat))->Nat {1n}`, "g32b");
  assert.match(go32b, /case WrapMk\[uint64\]:/);
  // #33 nil implicit recovery is guarded
  const go33 = go(`inductive Ix(n:Nat):Type { Mk(x:Nat):Ix(x) }\nfn f{n:Nat}(x:Ix(n),p:n>0n)->Nat {n}`, "g33");
  assert.match(go33, /func CheckF\(x Ix\) \(FProof, bool\) \{\n\tif x == nil \{\n\t\treturn FProof\{\}, false/);
  // #34 recovered locals avoid proof parameters and unused locals
  const go34 = go(`inductive I(n:Nat):Type { Mk(k:Nat):I(k) }\nfn gate{prf:Nat}(x:I(prf),p:prf>0n)->Nat {prf}`, "g34");
  assert.match(go34, /func Gate\(x I, prf_1 GateProof\) uint64/);
  const go34b = go(`inductive I(n:Nat):Type { Mk(k:Nat):I(k) }\nfn gate{n:Nat}(x:I(n),g:Nat->Bool,p:g(n))->Bool {true}`, "g34b");
  assert.match(go34b, /func CheckGate\(x I, g func\(uint64\) bool\) \(GateProof, bool\) \{\n\tif x == nil \{\n\t\treturn GateProof\{\}, false\n\t\}\n\t_ = x\n\t_ = g\n\treturn GateProof\{\}, false/);
  // #35 dependent any arguments validated
  const go35 = go(`fn gate(b:Bool,x:if b {Nat} else {Bool},p:true)->Nat { if b {x} else {0n} }`, "g35");
  assert.match(go35, /_owlDyn, _owlDynOk := any\(x\)\.\(uint64\)/);
  assert.match(go35, /_owlDyn, _owlDynOk := any\(x\)\.\(bool\)/);
  // #36 empty inductive guard syntax
  const go36 = go(`inductive Void : Type {}\nfn f(x:Void)->Nat { match x {} }`, "g36");
  assert.match(go36, /if !\(false\)/);
  assert.doesNotMatch(go36, /switch v := any\(x\)\.\(type\) \{ ;/);
  // #37 structural conversions at all boundaries
  const common = `type A={x:Nat}\ntype B={x:Nat}\n`;
  const go37 = go(
    common +
      `enum T{Mk(v:A)}\nfn f(b:B)->T{T.Mk(b)}\nfn take(a:A)->Nat{a.x}\nfn g(b:B)->Nat{let a:A=b;take(a)}`,
    "g37",
  );
  assert.match(go37, /TMk\{V: A\{X: b\.X\}\}/);
  assert.match(go37, /a := A\{X: b\.X\}/);
  // #38 conversion source evaluated once
  const go38 = go(`type A={x:Nat,y:Nat}\ntype B={x:Nat,y:Nat}\nfn get(a:A)->Nat {a.x}\nfn f(g:Nat->B)->Nat {get(g(0n))}`, "g38");
  assert.equal((go38.match(/g\(uint64\(0\)\)/g) ?? []).length, 1);
  assert.match(go38, /_owlSrc := g\(uint64\(0\)\)/);
  // #39 dependent return narrowing in consumers
  const go39 = go(`fn f(b:Bool)->if b {Nat} else {Bool} { if b {1n} else {true} }\nfn g()->Nat { if f(false) {1n} else {0n} }\nfn h()->Nat { match f(true) {case Zero=>0n,case Succ(k)=>k} }`, "g39");
  assert.match(go39, /if any\(F\(false\)\)\.\(bool\)/);
  assert.match(go39, /nScrut := any\(F\(true\)\)\.\(uint64\)/);
  // #40 dependent record producer keeps named record for assertion
  const go40 = go(`type R={x:Nat}\nfn f(b:Bool)->if b {R} else {Bool} { if b {{x:1n}} else {true} }\nfn g()->R {f(true)}`, "g40");
  assert.match(go40, /return R\{X: uint64\(1\)\}/);
  // #41 variant allocation avoids proof helpers and suffixes
  const go41a = go(`inductive E : Type { A(n:Nat,p:n>0n), AProof }`, "g41a");
  assert.match(go41a, /type EAProof struct \{[\s\S]*type EAProof_1 struct/);
  const go41b = go(`type EA_1={x:Nat}\nenum E {a,A}`, "g41b");
  assert.match(go41b, /type EA_2 struct\{\}/);
  // #42 case-folded uniform hidden fields are distinct
  const go42 = go(`inductive Mark(n:Nat,N:Nat):Type { Here }\nfn f(m:Mark(1n,2n))->Nat {1n}`, "g42");
  assert.match(go42, /_owlImpl_N uint64\n\t_owlImpl_N_1 uint64/);
  // #43/#44 proof snapshot pointer/private cloning
  const go43 = go(`fn gate{T:Type}(x:T,p:true)->T {x}`, "g43");
  assert.match(go43, /base := reflect\.New\(v\.Type\(\)\.Elem\(\)\)/);
  assert.match(go43, /out := base\.Convert\(v\.Type\(\)\)/);
  assert.match(go43, /return reflect\.Zero\(v\.Type\(\)\)/);
  // #45 undecidable scan distinguishes overlapping slice lengths
  const go45 = go(`fn eq{A:Type}(x:A,y:A,p:x === y)->Bool {true}`, "g45");
  assert.match(go45, /type _owlUndecidableKey_g45 struct \{\n\tptr uintptr\n\tlen int\n\ttyp reflect\.Type\n\}/);
  assert.match(go45, /len: v\.Len\(\), typ: v\.Type\(\)/);

  // #27 package-wide forward same-package imports
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r4-go-"));
  try {
    fs.writeFileSync(
      path.join(tmpDir, "a.hoo"),
      'import { f as z } from "./b.hoo"\nfn f()->Nat {1n}\nfn g()->Nat {z()}\nlaw ok():g() === 2n {refl}\n',
    );
    fs.writeFileSync(path.join(tmpDir, "b.hoo"), "fn f()->Nat {2n}\n");
    const cast = spawnSync("node", [path.resolve("src/cli.mts"), "cast", "--go", "a.hoo", "b.hoo"], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(cast.status, 0, cast.stderr + cast.stdout);
    const aGo = fs.readFileSync(path.join(tmpDir, "a_hoo.gen.go"), "utf8");
    const bGo = fs.readFileSync(path.join(tmpDir, "b_hoo.gen.go"), "utf8");
    assert.match(bGo, /func F_1\(\) uint64/);
    assert.match(aGo, /return F_1\(\)/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 4 #46–#55: TypeScript declarations and HooModule consistency", () => {
  const src46 = `inductive Refl(A:Type,B:Type):Type { Same:Refl(A,A) }\nfn f(x:Refl(Nat,Nat))->Nat {1n}\nfn bad(x:Refl(Nat,Bool))->Nat {1n}`;
  const src47 = `inductive Expr(T:Type):Type { N(n:Nat):Expr(Nat), B(b:Bool):Expr(Bool) }\nfn f(x:Expr(Nat))->Nat { match x {case N(n)=>n} }`;
  const src48 = `type __owlMeta=Nat\nfn f(x:__owlMeta)->Nat {x}`;
  const dts46 = generateHooDts(extractOwlMeta(hoo(src46))!, "m46.hoo");
  const dts47 = generateHooDts(extractOwlMeta(hoo(src47))!, "m47.hoo");
  const dts48 = generateHooDts(extractOwlMeta(hoo(src48))!, "m48.hoo");
  typecheckVirtualFiles({
    "m46.hoo": "",
    "m46.d.hoo.ts": dts46,
    "m47.hoo": "",
    "m47.d.hoo.ts": dts47,
    "m48.hoo": "",
    "m48.d.hoo.ts": dts48,
    "consumer.ts": [
      `import { hoo, type InferTypes } from "@owl-lang/owl";`,
      `import D46 from "./m46.hoo";`,
      `import D47 from "./m47.hoo";`,
      `import D48 from "./m48.hoo";`,
      `const M46 = hoo(${JSON.stringify(src46)});`,
      `M46.f(M46.Refl.Same); D46.f(D46.Refl.Same);`,
      `// @ts-expect-error Refl(Nat,Bool) is impossible for Same`,
      `M46.bad(M46.Refl.Same);`,
      `// @ts-expect-error Refl(Nat,Bool) is impossible for Same`,
      `D46.bad(D46.Refl.Same);`,
      `const M47 = hoo(${JSON.stringify(src47)});`,
      `const n47: bigint = D47.f(M47.Expr.N(1n)); void n47;`,
      `const m47: bigint = M47.f(D47.Expr.N(1n)); void m47;`,
      `const v48: bigint = D48.f(1n); void v48;`,
      // #49 proof-only constructor dependency remains a runtime argument
      `const M49 = hoo(${JSON.stringify(`inductive W(n:Nat):Type { Mk(p:n>0n) }`)});`,
      `M49.W.Mk.try(2n);`,
      `// @ts-expect-error n is a required runtime constructor argument`,
      `M49.W.Mk.try();`,
      // #50 generic inductive specialization keeps payload types and discriminants
      `const M50 = hoo(${JSON.stringify(`inductive Box(A:Type) { Mk(x:A) }\nfn f(b:Box(Nat))->Nat { match b {case Mk(x)=>x} }`)});`,
      `// @ts-expect-error wrong payload and tag`,
      `M50.f({tag:"bad",x:false});`,
      `const v50: bigint = M50.Box.Mk(1n).x; void v50;`,
      // #51 shadowed implicit data parameter is not promoted
      `const M51 = hoo(${JSON.stringify(`fn f{n:Nat}(x:Nat)->Nat { let n=1n; n }`)});`,
      `M51.f(1n);`,
      // #52 function accepting a proof stays a runtime function parameter
      `const M52 = hoo(${JSON.stringify(`fn f(n:Nat,g:(n>0n)->Nat)->Nat {1n}`)});`,
      `M52.f(1n,()=>2n);`,
      // #53 arrow result ending in parameterized type is callable
      `const M53 = hoo(${JSON.stringify(`type Box(T:Type)={x:T}\nfn f()->Nat->Box(Nat) { x=>{x:x} }`)});`,
      `const v53: bigint = M53.f()(1n).x; void v53;`,
      // #54 four generic parameters infer return through first argument
      `const M54 = hoo(${JSON.stringify(`fn f{A:Type}{B:Type}{C:Type}{D:Type}(a:A,b:B,c:C,d:D,p:true)->A {a}`)});`,
      `const v54: bigint|null = M54.f.try(1n,1n,1n,1n); void v54;`,
      // #55 $types is not claimed as runtime data, but type extraction remains
      `const M55 = hoo(${JSON.stringify(`type R={x:Nat}`)});`,
      `// @ts-expect-error $types is not accessible runtime data`,
      `const v55a: bigint = M55.$types.R.x; void v55a;`,
      `// @ts-expect-error $types is not accessible runtime data`,
      `const v55b: bigint = D48.$types.R.x; void v55b;`,
      `type R55 = InferTypes<typeof M55>["R"];`,
      `const v55c: R55 = { x: 1n }; void v55c;`,
    ].join("\n"),
  });
});

test("Round 4 #56–#66: CLI dependency flow, region extraction, and Go pellet management", () => {
  assert.equal(extractHooRegions("hoo((`law bad():false{refl}`));").length, 1);
  assert.equal(extractHooRegions("hoo?.(`law bad():false{refl}`);").length, 1);
  assert.equal(extractHooRegions("const o={hoo(){}};\no . hoo(`law bad():false{refl}`);").length, 0);
  assert.equal(extractHooRegions('package p\nvar _ = hooInline("law boom():false{refl}")', { language: "go" })[0]?.cookedCode, "law boom():false{refl}");

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r4-cli-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    const cli = path.resolve("src/cli.mts");
    const runCheck = (name: string, content: string) => {
      const f = path.join(tmpDir, name);
      fs.writeFileSync(f, content);
      return spawnSync("node", [cli, "check", f], { encoding: "utf8" });
    };
    const failFiles: Record<string, string> = {
      // #56 function parameter and destructuring shadowing
      "fn-param.ts": 'const A = hoo("fn f()->Nat{1n}");\nfunction g(A) { hoo({A},"law t():A.f() === 1n{refl}"); }\ng(hoo("fn f()->Nat{2n}"));',
      "destructure.ts": 'const A = hoo("fn f()->Nat{1n}");\n{ const {A} = {A:hoo("fn f()->Nat{2n}")}; hoo({A},"law t():A.f() === 1n{refl}"); }',
      // #57 control flow and destructuring assignments
      "if-assign.ts": 'const A=hoo("fn f()->Nat{1n}");\nconst B=hoo("fn f()->Nat{2n}");\nlet C=A;\nif(false){ C=B; }\nhoo({C},"law t():C.f() === 2n{refl}");',
      "destruct-assign.ts": 'const A=hoo("fn f()->Nat{1n}");\nconst B=hoo("fn f()->Nat{2n}");\nlet C=A;\n[C]=[B];\nhoo({C},"law t():C.f() === 1n{refl}");',
      // #59 regex scanning with quoted parens/line comment
      "regex1.ts": 'if (\')\') /["]/.test(\'\');\nhoo(`law bad():false{refl}`);',
      "regex2.ts": 'const r = // comment\n /["]/;\nhoo(`law bad():false{refl}`);',
      // #60 parenthesized and optional calls
      "paren-call.ts": "hoo((`law bad():false{refl}`));",
      "optional-call.ts": "hoo?.(`law bad():false{refl}`);",
      // #62 Go interpreted hooInline string
      "go-interpreted.go": 'package p\nvar _ = hooInline("law boom():false{refl}")',
    };
    for (const [name, content] of Object.entries(failFiles)) {
      const res = runCheck(name, content);
      assert.notEqual(res.status, 0, `${name} should fail verification/checking`);
    }
    // #58 semicolonless alias resolves
    assert.equal(
      runCheck("semi.ts", 'const A=hoo("fn f()->Nat{1n}")\nconst B=A\nhoo({B},"law t():B.f() === 1n{refl}")').status,
      0,
    );
    // #61 member whitespace is not a call
    assert.equal(runCheck("member.ts", 'const o={hoo(){}};\no . hoo(`law bad():false{refl}`);').status, 0);

    // #63 fake declaration string does not suppress stub
    const go1 = path.join(tmpDir, "fake.go");
    fs.writeFileSync(go1, 'package p\nvar _ = hooInline(`fn x()->Nat{1n}`)\nvar _ = "func hooInline("\n');
    assert.equal(
      spawnSync("node", [cli, "cast", "--go", go1], { cwd: tmpDir, encoding: "utf8" }).status,
      0,
    );
    assert.ok(fs.existsSync(path.join(tmpDir, "hoo_inline.gen.go")));
    // #64 adding custom hooInline retires generated stub
    fs.writeFileSync(
      go1,
      'package p\nvar _ = hooInline(`fn x()->Nat{1n}`)\nfunc hooInline(s string) string { return s }\n',
    );
    assert.equal(
      spawnSync("node", [cli, "cast", "--go", go1], { cwd: tmpDir, encoding: "utf8" }).status,
      0,
    );
    assert.equal(fs.existsSync(path.join(tmpDir, "hoo_inline.gen.go")), false);

    // #65 external Go test package classification and per-package helpers
    const testDir = path.join(tmpDir, "pkgtest");
    fs.mkdirSync(testDir, { recursive: true });
    fs.writeFileSync(path.join(testDir, "w.go"), 'package p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n');
    fs.writeFileSync(path.join(testDir, "w_test.go"), 'package p_test\nvar _ = hooInline(`fn g()->Nat{2n}`)\n');
    const cast65 = spawnSync("node", [cli, "cast", "--go", "w.go", "w_test.go"], { cwd: testDir, encoding: "utf8" });
    assert.equal(cast65.status, 0, cast65.stderr + cast65.stdout);
    const prodTestPellet = path.join(testDir, "w_inline_hoo.gen_test.go");
    assert.ok(fs.existsSync(prodTestPellet));
    assert.match(fs.readFileSync(prodTestPellet, "utf8"), /^package p_test$/m);
    assert.match(fs.readFileSync(path.join(testDir, "hoo_inline.gen.go"), "utf8"), /^package p$/m);
    assert.match(fs.readFileSync(path.join(testDir, "hoo_inline_p_test.gen_test.go"), "utf8"), /^package p_test$/m);

    // #66 refuses to overwrite hand-written Go pellet and reserves user declarations
    const ownDir = path.join(tmpDir, "own");
    fs.mkdirSync(ownDir, { recursive: true });
    fs.writeFileSync(path.join(ownDir, "w.go"), "package p\n");
    const handwritten = "package p\n\nfunc NotGenerated() {}\n";
    fs.writeFileSync(path.join(ownDir, "w_inline_hoo.gen.go"), handwritten);
    const castOwn = spawnSync("node", [cli, "cast", "--go", "w.go"], { cwd: ownDir, encoding: "utf8" });
    assert.notEqual(castOwn.status, 0);
    assert.equal(fs.readFileSync(path.join(ownDir, "w_inline_hoo.gen.go"), "utf8"), handwritten);

    const collDir = path.join(tmpDir, "coll");
    fs.mkdirSync(collDir, { recursive: true });
    fs.writeFileSync(
      path.join(collDir, "w.go"),
      'package p\nvar _ = hooInline(`fn x()->Nat{1n}`)\nfunc X() uint64 { return 2 }\n',
    );
    assert.equal(
      spawnSync("node", [cli, "cast", "--go", "w.go"], { cwd: collDir, encoding: "utf8" }).status,
      0,
    );
    assert.match(fs.readFileSync(path.join(collDir, "w_inline_hoo.gen.go"), "utf8"), /func X_1\(\) uint64/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
