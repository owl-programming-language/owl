import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import {
  compileGoInlineFileToGo,
  generateGoFromPrograms,
  generateHooDts,
  hoo,
  inspectHoo,
  type InferTypes,
} from "../src/index.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";
import { extractOwlMeta } from "../src/module.mts";

void (0 as unknown as InferTypes<unknown>);

function typecheckVirtualFiles(files: Record<string, string>): void {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r7-ts7-"));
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

test("Round 7 #1–#4, #22–#25: kernel soundness, rewrites, GADTs, and proof irrelevance", () => {
  // #1 mutual function placeholders cannot produce a closed proof of false
  assert.throws(() =>
    hoo(`
      mutual {
        fn z()->Nat{0n}
        fn o()->Nat{1n}
        fn same()->z===o{refl}
      }
      law bad():false{absurd(same())}
    `),
  );
  // #2 GADT exhaustiveness does not eliminate a reachable constructor
  assert.throws(() =>
    hoo(`
      type R@{u}(A:Sort(u))={n:Nat,p:A}
      inductive W(T:Type):Type{
        Mk:W(R@{0}(true)),
        Bad(h:false):W(Nat)
      }
      law bad(P:Prop,w:W(R@{0}(P))):false{
        match w{case Bad(h)=>h}
      }
      law boom():false{bad(true,W.Mk)}
    `),
  );
  // #3 rewriting preserves universe arguments
  assert.throws(() =>
    hoo(`
      inductive E@{u}(A:Type):Type{Mk(x:A)}
      law bad(h:true):E@{1}(Nat) === E@{2}(Nat){
        rewrite h in refl
      }
    `),
  );
  // #4 constructor result validation checks nominal identity and universe levels
  const A = hoo("enum E{X}");
  assert.throws(() => hoo({ A }, "enum E{Y:A.E} fn f()->E{E.Y}"));
  assert.throws(() =>
    hoo(`
      inductive E@{u}(A:Type):Type{Mk(x:A):E@{1}(A)}
      fn bad()->E@{2}(Nat){E.Mk(0n)}
    `),
  );
  // #22 qualified empty calls respect local shadowing
  const A22 = hoo("fn f()->Nat{1n}");
  assert.throws(() => hoo({ A: A22 }, "type R={f:Nat} fn g(A:R)->Nat{A.f()}").g({ f: 3n }));
  // #23 polymorphic nullary calls distinguish () from explicit (unit)
  const M23 = hoo(`
    fn z@{u}()->Nat->Nat{x=>x}
    fn g()->Nat{z@{1}()(1n)}
  `);
  assert.equal(M23.g(), 1n);
  assert.throws(() =>
    hoo(`
      fn z@{u}()->Nat->Nat{x=>x}
      fn bad()->Nat{z@{1}(unit)(1n)}
    `),
  );
  // #24 empty GADT matches eliminate definitely impossible constructors for Prop targets
  hoo(`
    inductive W(T:Type):Type{Mk:W(Bool)}
    law none(w:W(Nat)):false{match w{}}
  `);
  assert.throws(() =>
    hoo(`
      inductive W(T:Type):Type{Mk:W(Bool)}
      fn bad(w:W(Nat))->Nat{match w{}}
    `),
  );
  // #25 proof irrelevance holds for abstract propositions
  hoo(`law irr(P:Prop,p:P,q:P):p===q{refl}`);
});

test("Round 7 #5–#8, #26, #27: JavaScript proof tokens, equality, callbacks, and erasure", () => {
  // #5 public proof results do not satisfy unrelated impossible propositions
  const M5 = hoo(`
    inductive Never:Prop{}
    fn ok()->true{refl}
    fn impossible()->Never->Nat{p=>42n}
  `);
  assert.throws(
    () => (M5.impossible() as unknown as (p: unknown) => bigint)(M5.ok()),
    /proof argument rejected/,
  );
  // #6 symbol-keyed and collection-extra function properties make equality undecidable
  const M6 = hoo("fn eq{A:Type}(x:A,y:A,p:x===y)->Nat{1n}");
  const key = Symbol();
  const fn = () => 1;
  assert.throws(() => M6.eq.try({ [key]: fn }, { [key]: fn }), /not decidable/);
  const arr: Array<number> & { f?: () => number } = [1];
  arr.f = fn;
  assert.throws(() => M6.eq.try(arr, arr), /not decidable/);
  // #7 callback memoization observes mutation of generic arguments
  const M7 = hoo("fn f{A:Type}(g:A->Nat)->A->Nat{g}");
  const get = M7.f((obj: { n: bigint }) => obj.n);
  const obj = { n: 1n };
  assert.equal(get(obj), 1n);
  obj.n = 9n;
  assert.equal(get(obj), 9n);
  const getNested = M7.f((outer: { inner: { n: bigint } }) => outer.inner.n);
  const holder = { inner: { n: 1n } };
  assert.equal(getNested(holder), 1n);
  holder.inner.n = 8n;
  assert.equal(getNested(holder), 8n);
  // #8 opaque objects are distinguished by proof tokens and callback memoization
  const M8 = hoo("fn keep{A:Type}(x:A,p:true)->A{x}");
  const a = new URL("https://one.example/");
  const b = new URL("https://two.example/");
  const tokenA = M8.keep.check(a);
  assert.equal(M8.keep(a, tokenA!), a);
  assert.throws(() => M8.keep(b, tokenA!), /proof token/);
  const p1 = Promise.resolve(1);
  const p2 = Promise.resolve(2);
  const tokenP1 = M8.keep.check(p1);
  assert.throws(() => M8.keep(p2, tokenP1!), /proof token/);
  // #26 erased record proof fields recover internal evidence
  const M26 = hoo(`
    inductive Yes:Prop{Y}
    type R={n:Nat,p:Yes}
    fn f(h:Yes)->Nat{2n}
    fn g()->Nat{
      let r:R={n:1n,p:Yes.Y};
      f(r.p)
    }
  `);
  assert.equal(M26.g(), 2n);
  // #27 proof-token cloning preserves subclasses of built-in objects
  class D extends Date {}
  const d = new D(0);
  assert.equal(M8.keep.try(d), d);
});

test("Round 7 #9–#12, #28–#30, #42: Go codegen, inline stubs, and lexical handling", () => {
  // #9 Unit result optimization preserves proof guards and callback calls
  const go9a = generateGoFromPrograms([inspectHoo(`fn f()->false->Unit{p=>unit}`)], {
    packageName: "p",
    fileSlug: "f9a",
  });
  assert.match(go9a, /precondition failed/);
  assert.match(go9a, /panic/);
  const go9b = generateGoFromPrograms([inspectHoo(`fn f(g:Nat->Unit)->Unit{g(1n)}`)], {
    packageName: "p",
    fileSlug: "f9b",
  });
  assert.match(go9b, /return g\(uint64\(1\)\)/);
  // #10 import-alias rewriting is token-aware
  const go10a = generateGoFromPrograms(
    [inspectHoo(`fn f(n:Nat)->Nat{n+1n}\nfn msg()->String{"bits.Add64"}`)],
    { packageName: "bits", fileSlug: "f10a" },
  );
  assert.match(go10a, /return "bits\.Add64"/);
  assert.doesNotMatch(go10a, /bits_owl/);
  const go10b = generateGoFromPrograms(
    [inspectHoo(`type R={x:Nat}\nfn f(bits:R)->Nat{bits.x+1n}`)],
    { packageName: "bits", fileSlug: "f10b" },
  );
  assert.match(go10b, /func F\(bits R\) uint64/);
  assert.match(go10b, /bits\.X/);
  assert.doesNotMatch(go10b, /bits_owl\.X/);
  // #11 dependent branch refinement casts record selectors and function calls
  const go11a = generateGoFromPrograms(
    [inspectHoo(`type R={x:Nat}\nfn f(b:Bool,x:if b{R}else{Bool})->Nat{\n  if b{x.x}else{0n}\n}`)],
    { packageName: "p", fileSlug: "f11a" },
  );
  assert.match(go11a, /return any\(x\)\.\(R\)\.X/);
  assert.doesNotMatch(go11a, /return x\.X/);
  const go11b = generateGoFromPrograms(
    [inspectHoo(`fn f(b:Bool,x:if b{Nat->Nat}else{Bool})->Nat{\n  if b{x(0n)}else{0n}\n}`)],
    { packageName: "p", fileSlug: "f11b" },
  );
  assert.match(go11b, /return any\(x\)\.\(func\(uint64\) uint64\)\(uint64\(0\)\)/);
  // #12 record literal matches erased specialized return struct
  const go12 = generateGoFromPrograms(
    [inspectHoo(`type R@{u}(A:Sort(u))={n:Nat,p:A}\nfn mk()->R@{0}(0n===0n){{n:1n,p:refl}}`)],
    { packageName: "p", fileSlug: "f12" },
  );
  assert.match(
    go12,
    /func Mk\(\) struct \{ N uint64 `json:"n"` \} \{\n\treturn struct \{ N uint64 `json:"n"` \}\{N: uint64\(1\)\}/,
  );
  assert.doesNotMatch(go12, /P:/);
  // #42 block comment in package clause preserves token separation
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r7-go-"));
  try {
    const commentGo = path.join(tmpDir, "comment.go");
    fs.writeFileSync(commentGo, 'package/* separator */p\nvar _ = hooInline(`fn s()->String{"abc"}`)\n');
    const commentRes = compileGoInlineFileToGo(commentGo);
    assert.equal(commentRes.packageName, "p");
    assert.match(commentRes.goCode, /\npackage p\n/);
    assert.match(commentRes.goCode, /return "abc"/);
    // #28 user-defined build tags still require an inline stub
    const dir28 = path.join(tmpDir, "d28");
    fs.mkdirSync(dir28);
    const tagGo = path.join(dir28, "tag.go");
    fs.writeFileSync(tagGo, "//go:build feature\n\npackage p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n");
    const res28 = compileGoInlineFileToGo(tagGo);
    assert.equal(res28.needsInlineStub, true);
    assert.match(res28.inlineStubCode ?? "", /func hooInline\(string\) struct\{\}/);
    // #29 legacy +build constraints serialize to valid modern syntax
    const dir29 = path.join(tmpDir, "d29");
    fs.mkdirSync(dir29);
    const caller29 = path.join(dir29, "caller.go");
    fs.writeFileSync(caller29, "package p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n");
    fs.writeFileSync(
      path.join(dir29, "legacy.go"),
      "// +build linux darwin\n\npackage p\nfunc hooInline(s string) struct{} { return struct{}{} }\n",
    );
    const res29 = compileGoInlineFileToGo(caller29);
    assert.equal(res29.needsInlineStub, true);
    assert.match(res29.inlineStubCode ?? "", /\/\/go:build !\(linux \|\| darwin\)/);
    assert.doesNotMatch(res29.inlineStubCode ?? "", /\(\(linux darwin\)\)/);
    // #30 a function-valued variable is recognized as a custom implementation
    const dir30 = path.join(tmpDir, "d30");
    fs.mkdirSync(dir30);
    const funcVarGo = path.join(dir30, "a.go");
    fs.writeFileSync(
      funcVarGo,
      "package p\nvar hooInline = func(s string) struct{} { return struct{}{} }\nvar _ = hooInline(`fn f()->Nat{1n}`)\n",
    );
    const res30 = compileGoInlineFileToGo(funcVarGo);
    assert.equal(res30.needsInlineStub, false);
    assert.equal(res30.inlineStubCode, undefined);
    // #43 Go raw inline strings discard carriage returns
    const crRaw = 'package p\nvar _ = hooInline(`fn s()->String{"a\rb"}`)\n';
    assert.equal(extractHooRegions(crRaw, { language: "go" })[0]?.cookedCode, 'fn s()->String{"ab"}');
    const crGo = path.join(tmpDir, "cr.go");
    fs.writeFileSync(crGo, crRaw);
    const crRes = compileGoInlineFileToGo(crGo);
    assert.match(crRes.goCode, /return "ab"/);
    assert.doesNotMatch(crRes.goCode, /a\\rb/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 7 #13, #31–#37, #41: TypeScript declarations and inline inference", () => {
  const src13 = `inductive W(T:Type):Type(1){Mk{A:Type}:W(A)}\nfn take(w:W(Nat))->Nat{1n}`;
  const src32 = `inductive W(T:Type):Type{N:W(Nat),B:W(Bool)}\nfn take(w:W(Nat))->Nat{1n}`;
  const src33 = `type R@{u}(A:Sort(u))={n:Nat,p:A}\nfn mk()->R@{0}(0n===0n){{n:1n,p:refl}}`;
  const src34a = `fn f(n:Nat,x:if n==0n{Nat}else{Bool})->Nat{n}`;
  const src34b = `fn f(b:Bool,p:if b{true}else{false})->Nat{1n}`;
  const src35 = `type P(b:Bool)=b\nfn f(b:Bool,p:P(b))->Nat{1n}`;
  const src36 = `enum Pair(A:Type,B:Type,C:Type){Mk(a:A,b:B,c:C)}\nfn f(p:Pair(Nat,Bool,String))->String{match p{case Mk(a,b,c)=>c}}`;
  const src37 = `fn f()->Nat->true{n=>refl}`;
  const src41 = `fn  id{T:Type}(x:T)->T{x}`;

  const dts13 = generateHooDts(extractOwlMeta(hoo(src13))!, "m13.hoo");
  const dts32 = generateHooDts(extractOwlMeta(hoo(src32))!, "m32.hoo");
  const dts33 = generateHooDts(extractOwlMeta(hoo(src33))!, "m33.hoo");
  const dts37 = generateHooDts(extractOwlMeta(hoo(src37))!, "m37.hoo");
  assert.doesNotMatch(dts13, /OwlPhantom<\[A\]>/);
  assert.match(dts37, /export declare function f\(\): \(arg: bigint\) => unknown;/);

  typecheckVirtualFiles({
    "m13.hoo": src13,
    "m13.d.hoo.ts": dts13,
    "m32.hoo": src32,
    "m32.d.hoo.ts": dts32,
    "m33.hoo": src33,
    "m33.d.hoo.ts": dts33,
    "m37.hoo": src37,
    "m37.d.hoo.ts": dts37,
    "consumer.ts": [
      `import { hoo, type InferTypes } from "@owl-lang/owl";`,
      `import D13 from "./m13.hoo";`,
      `import D32 from "./m32.hoo";`,
      `import D33 from "./m33.hoo";`,
      `import D37 from "./m37.hoo";`,
      // #13 and #31: erased nullary GADT constructor is a singleton value
      `const M13 = hoo(${JSON.stringify(src13)});`,
      `const c13: bigint = M13.take(M13.W.Mk); void c13;`,
      `type W13 = InferTypes<typeof D13>["W"];`,
      `const d13: W13 = D13.W.Mk; void d13;`,
      // #32: GADT type-map projections are usable in declarations and inline inference
      `type W32 = InferTypes<typeof D32>["W"];`,
      `const w32a: W32 = D32.W.N; void w32a;`,
      `const w32b: W32 = D32.W.B; void w32b;`,
      `const M32 = hoo(${JSON.stringify(src32)});`,
      `type W32i = InferTypes<typeof M32>["W"];`,
      `const w32c: W32i = M32.W.N; void w32c;`,
      `const w32d: W32i = M32.W.B; void w32d;`,
      // #33: specialized record return types omit erased proof fields
      `const M33 = hoo(${JSON.stringify(src33)});`,
      `const v33a: ReturnType<typeof M33.mk> = { n: 1n }; void v33a;`,
      `const v33b: ReturnType<typeof D33.mk> = { n: 1n }; void v33b;`,
      // #34: conditional types are classified by result branches
      `const M34a = hoo(${JSON.stringify(src34a)});`,
      `M34a.f(0n, 1n);`,
      `const M34b = hoo(${JSON.stringify(src34b)});`,
      `const v34b: bigint | null = M34b.f.try(true); void v34b;`,
      // #35: parameterized proposition aliases keep proof helpers
      `const M35 = hoo(${JSON.stringify(src35)});`,
      `const v35: bigint | null = M35.f.try(true); void v35;`,
      // #36: three-parameter generic enum constructors infer all payloads
      `const M36 = hoo(${JSON.stringify(src36)});`,
      `const v36: string = M36.f(M36.Pair.Mk(1n, true, "s")); void v36;`,
      `// @ts-expect-error first payload must be bigint`,
      `M36.f(M36.Pair.Mk(true, true, "s"));`,
      // #37: proof-returning arrows are not bottom types
      `// @ts-expect-error erased proof result is not never`,
      `const v37: never = D37.f()(2n); void v37;`,
      `const v37u: unknown = D37.f()(2n); void v37u;`,
      // #41: extra whitespace after fn keeps generic function inference
      `const M41 = hoo(${JSON.stringify(src41)});`,
      `const v41: bigint = M41.id(1n); void v41;`,
    ].join("\n"),
  });
});

test("Round 7 #14–#21, #38–#40, #44, #45: CLI verification, regions, and imports", () => {
  assert.equal(extractHooRegions('hoo<string>("law bad():false{refl}")').length, 1);
  assert.equal(extractHooRegions('hoo!("law bad():false{refl}")').length, 1);
  assert.equal(extractHooRegions('hoo("law bad():false{refl}" as const)').length, 1);
  assert.equal(extractHooRegions("console.log((hoo)(`law bad():false{refl}`))").length, 1);
  assert.equal(extractHooRegions('const gohoo = source => source;\ngohoo("law bad():false{refl}");').length, 0);
  assert.equal(extractHooRegions('// comment\rhoo("law bad():false{refl}")').length, 1);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r7-cli-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    fs.writeFileSync(path.join(tmpDir, "m.hoo"), "fn f()->Nat{1n}\n");
    const cli = path.resolve("src/cli.mts");
    const register = path.resolve("src/register.mts");
    const runCheck = (name: string, content: string) => {
      const f = path.join(tmpDir, name);
      fs.writeFileSync(f, content);
      return spawnSync(process.execPath, [cli, "check", f], { cwd: tmpDir, encoding: "utf8" });
    };
    const Q = `hoo({A}, "law t():A.f() === 1n{refl}")`;
    const pre = `let A = hoo("fn f()->Nat{1n}")\nconst B = hoo("fn f()->Nat{2n}")\n`;
    // #14 mutable inline module captures
    assert.notEqual(
      runCheck("mutable-capture.ts", `${pre}function run() { ${Q} }\nA = B;\nrun();`).status,
      0,
    );
    // #15 logical and parenthesized assignments invalidate bindings
    assert.notEqual(runCheck("logical-assign.ts", `${pre}A &&= B;\n${Q}`).status, 0);
    assert.notEqual(runCheck("paren-assign.ts", `${pre}(A) = B;\n${Q}`).status, 0);
    // #16 for-of assignment updates the existing binding
    assert.notEqual(runCheck("for-of-assign.ts", `${pre}for (A of [B]) {}\n${Q}`).status, 0);
    // #17 function-scoped var is hoisted to the function scope
    assert.notEqual(
      runCheck("var-function-scope.ts", `${pre}function run() { { var A = B; } ${Q} }\nrun();`).status,
      0,
    );
    assert.equal(
      runCheck(
        "var-visible-after-block.ts",
        `${pre}{ var C = B; }\nhoo({C}, "law t():C.f() === 2n{refl}")`,
      ).status,
      0,
    );
    // #18 compound initializer does not claim the first call's module
    assert.notEqual(
      runCheck("compound-init.ts", `${pre}const C = hoo("fn f()->Nat{1n}") &&\n          hoo("fn f()->Nat{2n}");\nhoo({C}, "law t():C.f() === 2n{refl}")`).status,
      0,
    );
    // #19 named and type-only imports are not whole runtime modules
    assert.notEqual(runCheck("named-fn-import.ts", `import {f as A} from "./m.hoo";\n${Q}`).status, 0);
    assert.notEqual(runCheck("type-only-import.ts", `import type A from "./m.hoo";\n${Q}`).status, 0);
    // #20 nested parenthesized callee is still extracted
    assert.notEqual(
      runCheck("nested-paren-callee.ts", 'console.log((hoo)("law bad():false{refl}"))').status,
      0,
    );
    // #21 generic, non-null, and assertion wrappers are recognized
    assert.notEqual(runCheck("generic-call.ts", 'hoo<string>("law bad():false{refl}")').status, 0);
    assert.notEqual(runCheck("nonnull-call.ts", 'hoo!("law bad():false{refl}")').status, 0);
    assert.notEqual(runCheck("as-const-call.ts", 'hoo("law bad():false{refl}" as const)').status, 0);
    // #38 side-effect import does not swallow the next import
    assert.equal(
      runCheck("side-effect-import.ts", `import "./m.hoo";\nimport A from "./m.hoo";\n${Q}`).status,
      0,
    );
    // #39 mixed default and namespace import
    assert.equal(
      runCheck("mixed-import.ts", `import A, * as M from "./m.hoo";\n${Q}`).status,
      0,
    );
    // #40 percent-encoded Owl extension works in CLI and both Node loader modes
    const encodedFixture = path.join(tmpDir, "encoded.mts");
    fs.writeFileSync(
      encodedFixture,
      'import A from "./m%2Ehoo";\nconsole.log(A.f());\n',
    );
    const encodedCheck = path.join(tmpDir, "encoded-check.ts");
    fs.writeFileSync(encodedCheck, 'import A from "./m%2Ehoo";\nhoo({A}, "law t():A.f() === 1n{refl}")\n');
    assert.equal(
      spawnSync(process.execPath, [cli, "check", encodedCheck], { cwd: tmpDir, encoding: "utf8" }).status,
      0,
    );
    for (const args of [
      ["--import", register, encodedFixture],
      ["--preserve-symlinks", "--import", register, encodedFixture],
    ]) {
      const run = spawnSync(process.execPath, args, { cwd: tmpDir, encoding: "utf8" });
      assert.equal(run.status, 0, run.stderr);
      assert.equal(run.stdout.trim(), "1n");
    }
    // #44 carriage-return-only line ending ends a line comment
    const crFixture = path.join(tmpDir, "cr-comment.ts");
    fs.writeFileSync(crFixture, '// comment\rhoo("law bad():false{refl}")');
    assert.notEqual(spawnSync(process.execPath, [cli, "check", crFixture], { cwd: tmpDir, encoding: "utf8" }).status, 0);
    // #45 unrelated identifiers ending in hoo are ignored
    assert.equal(
      runCheck("gohoo.ts", 'const gohoo = source => source;\ngohoo("law bad():false{refl}");').status,
      0,
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
