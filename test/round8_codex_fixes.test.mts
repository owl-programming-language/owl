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
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r8-ts7-"));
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

test("Round 8 #1–#6, #27–#32: kernel soundness, parsing, normalization, and proof irrelevance", () => {
  // #1 unresolved implicit metavariables cannot hide an invalid earlier argument
  assert.throws(() =>
    hoo(`
      law take{A:Type}(r:{p:false,x:A},v:A):false{r.p}
      law boom():false{take(true,true)}
    `),
  );
  // #2 lambda inference checks concrete result fields against the resulting codomain
  assert.throws(() =>
    hoo(`
      law ok():true{refl}
      law take{A:Type}(f:Nat->{x:A,p:false}):false{f(0n).p}
      law boom():false{take(n=>{x:n,p:ok})}
    `),
  );
  // #3 absurd does not treat unresolved-universe proof constructors as disjoint
  assert.throws(() =>
    hoo(`
      inductive E@{u}:Sort(u){A,B}
      law bad@{u}(h:E.A@{u}===E.B@{u}):false{absurd(h)}
      law boom():false{bad@{0}(refl)}
    `),
  );
  // #4 exhaustiveness keeps constructors reachable at universe zero
  assert.throws(() =>
    hoo(`
      inductive E@{u}:Sort(u){A,B}
      inductive W@{u}(x:E@{u}):Type{
        Mk:W@{u}(E.A@{u})
      }
      law empty@{u}(w:W@{u}(E.B@{u})):false{match w{}}
      law boom():false{empty@{0}(W.Mk@{0})}
    `),
  );
  // #5 equality of unresolved-universe constructors is not reduced to false
  assert.throws(() =>
    hoo(`
      inductive E@{u}:Sort(u){A,B}
      law diff@{u}():(E.A@{u}==E.B@{u})===false{refl}
      law boom():false{absurd(diff@{0}())}
    `),
  );
  // #6 imported polymorphic declarations resolve their own module globals
  const A6 = hoo("type Count=Nat type T@{u}(n:Count)={x:Nat}");
  hoo({ A: A6 }, "type R=A.T@{1}(1n)");
  assert.throws(() => hoo({ A: A6 }, "type Count=Bool type R=A.T@{1}(true)"));
  const A6e = hoo("type Count=Nat enum T@{u}(n:Count){A}");
  hoo({ A: A6e }, "type R=A.T@{1}(1n)");
  assert.throws(() => hoo({ A: A6e }, "type Count=Bool type R=A.T@{1}(true)"));
  // #27 surplus polymorphic enum arguments are rejected
  assert.throws(() =>
    hoo(`
      enum E@{u}(T:Type){A}
      type R=E@{1}(Nat,Missing)
    `),
  );
  // #28 dependent GADT indices evaluate with preceding indices in scope
  hoo(`
    inductive W(T:Type,x:T):Type{Mk:W(Nat,2n)}
    fn t(n:Nat,w:W(Nat,n+n))->Nat{
      match w{case Mk=>1n}
    }
  `);
  // #29 explicit Eq<T> syntax stops its type argument before the closing angle
  hoo(`law t():Eq<Nat>(0n,0n){refl}`);
  // #30 proof irrelevance includes a defined proof function
  hoo(`
    fn t(x:Nat)->true{refl}
    law irr(p:Nat->true):t===p{refl}
  `);
  // #31 conditional proposition types remain proof-irrelevant when stuck
  hoo(`
    law x(b:Bool,
      p:if b{0n===0n}else{1n===1n},
      q:if b{0n===0n}else{1n===1n}
    ):p===q{refl}
  `);
  // #32 nullary law applications are accepted
  hoo(`
    law t():true{refl}
    law g():true{t()}
  `);
});

test("Round 8 #7–#11: JavaScript proof boundaries and TypeScript proof results", () => {
  // #7 returned proof-producing lambdas expose public proof wrappers, not internal evidence
  const M7 = hoo(`
    inductive Never:Prop{}
    fn ok()->Nat->true{n=>refl}
    fn impossible()->Never->Nat{p=>42n}
  `);
  assert.throws(
    () => (M7.impossible() as unknown as (x: unknown) => bigint)(M7.ok()(0n)),
    /proof argument rejected|proof token/,
  );
  // #8 type specialization keeps runtime argument validation
  const M8 = hoo(`
    fn k(A:Type)->A->A{x=>x}
    fn n()->Nat->Nat{k(Nat)}
  `);
  assert.throws(() => M8.n()(-1n), /Nat argument/);
  assert.throws(() => (M8.n() as unknown as (x: unknown) => unknown)(false), /Nat argument/);
  const M8p = hoo(`
    fn k(P:Prop)->P->Nat{p=>1n}
    fn n()->false->Nat{k(false)}
  `);
  assert.throws(() => (M8p.n() as unknown as (x: unknown) => unknown)({}));
  // #9 internally checked proof lambdas satisfy internal proof parameters
  const M9 = hoo(`
    fn f(g:Nat->true)->Nat{2n}
    fn run()->Nat{f(x=>refl)}
  `);
  assert.equal(M9.run(), 2n);
  // #10 internally constructed records preserve erased proof evidence
  const M10 = hoo(`
    inductive Yes:Prop{Y}
    type R={x:Nat,p:Yes}
    fn get(r:R)->Nat{r.x}
    fn run()->Nat{get({x:7n,p:Yes.Y})}
    law ok():run()===7n{refl}
  `);
  assert.equal(M10.run(), 7n);
  // #11 inhabited inductive proof results are unknown, not never
  const src11 = `inductive Yes:Prop{Y}\nfn make()->Yes{Yes.Y}`;
  const dts11 = generateHooDts(extractOwlMeta(hoo(src11))!, "m11.hoo");
  assert.match(dts11, /export declare function make\(\): unknown;/);
  typecheckVirtualFiles({
    "m11.hoo": src11,
    "m11.d.hoo.ts": dts11,
    "consumer.ts": [
      `import { hoo } from "@owl-lang/owl";`,
      `import D11 from "./m11.hoo";`,
      `// @ts-expect-error inhabited proof result is not never`,
      `const d11: never = D11.make(); void d11;`,
      `const M11 = hoo(${JSON.stringify(src11)});`,
      `// @ts-expect-error inhabited proof result is not never`,
      `const m11: never = M11.make(); void m11;`,
    ].join("\n"),
  });
});

test("Round 8 #12–#17, #42–#50: Go codegen, build constraints, and inline files", () => {
  // #12 dependent any function result is narrowed before an extra call
  const go12 = generateGoFromPrograms(
    [inspectHoo(`
      fn f(b:Bool)->if b{Nat->Nat}else{Bool}{
        if b{n=>n}else{false}
      }
      fn run()->Nat{f(true)(3n)}
    `)],
    { packageName: "p", fileSlug: "g12" },
  );
  assert.match(go12, /any\(F\(true\)\)\.\(func\(uint64\) uint64\)\(uint64\(3\)\)/);
  // #13 dependent record fields are asserted before arithmetic
  const go13 = generateGoFromPrograms(
    [inspectHoo(`type R={b:Bool,x:if b{Nat}else{Bool}}\nfn f()->Nat{let r:R={b:true,x:1n};r.x+1n}`)],
    { packageName: "p", fileSlug: "g13" },
  );
  assert.match(go13, /_owlNatAdd_g13\(any\(r\.X\)\.\(uint64\), uint64\(1\)\)/);
  // #14 generated function adapters assert dependent argument types per branch
  const go14 = generateGoFromPrograms(
    [inspectHoo(`fn mk(b:Bool)->(if b{Nat}else{Bool})->Nat{\n  if b{x=>x}else{x=>0n}\n}`)],
    { packageName: "p", fileSlug: "g14" },
  );
  assert.match(go14, /any\(_owlArg\)\.\(uint64\)/);
  assert.match(go14, /any\(_owlArg\)\.\(bool\)/);
  // #15 generic proposition erasure produces compatible signatures
  const go15 = generateGoFromPrograms(
    [inspectHoo(`fn k(P:Prop)->P->Nat{p=>1n}\nfn bad()->false->Nat{k(false)}`)],
    { packageName: "p", fileSlug: "g15" },
  );
  assert.match(go15, /func K\[P any\]\(\) uint64/);
  assert.match(go15, /func Bad\(\) uint64 \{\n\treturn K\[_owlSort_g15\]\(\)/);
  assert.doesNotMatch(go15, /func\(P\)/);
  // #16 anonymous record conversion converts incompatible nested named types
  const go16 = generateGoFromPrograms(
    [inspectHoo(`type A={x:Nat}\ntype B={x:Nat}\nfn f(r:{a:A})->{a:B}{r}`)],
    { packageName: "p", fileSlug: "g16" },
  );
  assert.match(go16, /return struct \{ A B `json:"a"` \}\{A: B\{X: r\.A\.X\}\}/);
  // #17 empty-record conversion avoids an unused local while preserving evaluation
  const go17 = generateGoFromPrograms(
    [inspectHoo(`type A={}\ntype B={}\nfn a()->A{{}}\nfn b()->B{a()}`)],
    { packageName: "p", fileSlug: "g17" },
  );
  assert.match(go17, /func B_1\(\) B \{\n\treturn func\(\) B \{ _ = A_1\(\); return B\{\} \}\(\)\n\}/);
  assert.doesNotMatch(go17, /_owlSrc/);
  // #42 partial application evaluates supplied arguments once
  const go42 = generateGoFromPrograms(
    [inspectHoo(`fn f(x:Nat,y:Nat)->Nat{x+y}\nfn p(g:Unit->Nat)->Nat->Nat{f(g(unit))}`)],
    { packageName: "p", fileSlug: "g42" },
  );
  assert.match(go42, /_owlArg := g\(struct\{\}\{\}\)/);
  assert.match(go42, /return F\(_owlArg, y\)/);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r8-go-"));
  try {
    const baseline = "package p\n\nvar _ = hooInline(`fn f()->Nat{1n}`)\n";
    const compile = (dir: string, main = "a.go") => compileGoInlineFileToGo(path.join(dir, main));
    const mkDir = (name: string, files: Record<string, string>): string => {
      const dir = path.join(tmpDir, name);
      fs.mkdirSync(dir);
      for (const [fn, content] of Object.entries(files)) {
        fs.writeFileSync(path.join(dir, fn), content);
      }
      return dir;
    };
    // #43 cgo and release-tag configurations still require stubs
    const res43a = compile(mkDir("d43a", { "a.go": "//go:build cgo\n\n" + baseline }));
    assert.equal(res43a.needsInlineStub, true);
    const res43b = compile(mkDir("d43b", { "a.go": "//go:build !go1.22\n\n" + baseline }));
    assert.equal(res43b.needsInlineStub, true);
    // #44 underscore-prefixed Go files are ignored by the Go tool
    const res44 = compile(
      mkDir("d44", {
        "a.go": baseline,
        "_impl.go": "package p\nfunc hooInline(string) struct{} { return struct{}{} }\n",
      }),
    );
    assert.equal(res44.needsInlineStub, true);
    // #45 custom stub detection distinguishes local and package bindings
    const res45a = compile(
      mkDir("d45a", {
        "a.go": baseline +
          "func other() {\n  var hooInline = func(string) struct{} { return struct{}{} }\n  _ = hooInline\n}\n",
      }),
    );
    assert.equal(res45a.needsInlineStub, true);
    const res45b = compile(
      mkDir("d45b", {
        "a.go": "package p\nfunc parse(string) struct{} { return struct{}{} }\nvar hooInline = parse\nvar _ = hooInline(`fn f()->Nat{1n}`)\n",
      }),
    );
    assert.equal(res45b.needsInlineStub, false);
    // #46 test-only hooInline definitions conflict with a required production stub
    assert.throws(
      () =>
        compile(
          mkDir("d46", {
            "a.go": baseline,
            "a_test.go": "package p\nfunc hooInline(string) struct{} { return struct{}{} }\n",
          }),
        ),
      /test files define hooInline/,
    );
    // #47 an ordinary package ending in _test receives a production-visible stub
    const res47 = compile(
      mkDir("d47", { "a.go": baseline.replace("package p", "package data_test") }),
    );
    assert.equal(res47.needsInlineStub, true);
    assert.equal(path.basename(res47.inlineStubPath ?? ""), "hoo_inline.gen.go");
    // #48 import aliases reserve generated Go declaration names
    const res48 = compile(
      mkDir("d48", {
        "a.go": 'package p\nimport F "fmt"\nvar _ = F.Println\nvar _ = hooInline(`fn f()->Nat{1n}`)\n',
      }),
    );
    assert.match(res48.goCode, /func F_1\(\) uint64/);
    assert.doesNotMatch(res48.goCode, /func F\(\) uint64/);
    // #49 build directives inside block comments are inactive
    const commented = "/*\n//go:build linux\n*/\n" + baseline;
    const res49 = compile(mkDir("d49", { "a.go": commented }));
    assert.doesNotMatch(res49.goCode, /\/\/go:build/);
    assert.doesNotMatch(res49.inlineStubCode ?? "", /\/\/go:build/);
    // #50 parenthesized Go inline calls are recognized
    const src50 = "package p\nvar _ = (hooInline)(`fn f()->Nat{1n}`)\n";
    assert.equal(extractHooRegions(src50, { language: "go" }).length, 1);
    const res50 = compile(mkDir("d50", { "a.go": src50 }));
    assert.equal(res50.regionCount, 1);
    assert.equal(res50.needsInlineStub, true);
    assert.match(res50.goCode, /func F\(\) uint64/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 8 #33–#41: JavaScript runtime and TypeScript inference", () => {
  // #33 curried callback with an optional parameter is not treated as uncurried
  const M33 = hoo(`fn f(g:Nat->Nat->Nat)->Nat{g(1n,2n)}`);
  assert.equal(
    (M33.f as unknown as (g: (a: bigint, unused?: bigint) => (b: bigint) => bigint) => bigint)(
      (a, _unused) => (b) => a + b,
    ),
    3n,
  );
  assert.equal(
    (M33.f as unknown as (g: (a: bigint, b: bigint) => bigint) => bigint)((a, b) => a + b),
    3n,
  );
  // #34 RegExp lastIndex participates in equality and memoization
  const M34 = hoo(`
    fn f{A:Type}(g:A->Nat)->A->Nat{g}
    fn eq{A:Type}(x:A,y:A,p:x===y)->Nat{1n}
  `);
  const getRegexIndex = (M34.f as unknown as (g: (r: RegExp) => bigint) => (r: RegExp) => bigint)(
    (r) => BigInt(r.lastIndex),
  );
  const re = /a/g;
  assert.equal(getRegexIndex(re), 0n);
  re.test("a");
  assert.equal(getRegexIndex(re), 1n);
  const re1 = /a/g;
  const re2 = /a/g;
  re2.lastIndex = 1;
  assert.equal((M34.eq as unknown as { try: (a: unknown, b: unknown) => unknown }).try(re1, re2), null);
  // #35 opaque URLSearchParams objects keep distinct state for tokens and memoization
  const getParam = (M34.f as unknown as (g: (x: URLSearchParams) => bigint) => (x: URLSearchParams) => bigint)(
    (x) => BigInt(Number(x.get("n"))),
  );
  assert.equal(getParam(new URLSearchParams("n=1")), 1n);
  assert.equal(getParam(new URLSearchParams("n=2")), 2n);
  const M35 = hoo("fn keep{A:Type}(x:A,p:true)->A{x}");
  const keep35 = M35.keep as unknown as {
    (x: unknown, p: unknown): unknown;
    check: (x: unknown) => unknown;
  };
  const a35 = new URLSearchParams("n=1");
  const b35 = new URLSearchParams("n=2");
  const c35 = new URLSearchParams("n=1");
  const tok35 = keep35.check(a35);
  assert.throws(() => keep35(b35, tok35), /proof token/);
  assert.equal(keep35(c35, tok35), c35);
  // #36 memoization observes Set order and TypedArray view offsets
  const firstSet = (M34.f as unknown as (g: (x: Set<number>) => bigint) => (x: Set<number>) => bigint)(
    (x) => BigInt([...x][0]!),
  );
  assert.equal(firstSet(new Set([1, 2])), 1n);
  assert.equal(firstSet(new Set([2, 1])), 2n);
  const firstOffset = (M34.f as unknown as (g: (x: Uint8Array) => bigint) => (x: Uint8Array) => bigint)(
    (x) => BigInt(x.byteOffset),
  );
  assert.equal(firstOffset(new Uint8Array([1, 2]).subarray(1)), 1n);
  assert.equal(firstOffset(new Uint8Array([2])), 0n);
  // #37 Error collections and function-valued causes are inspected
  const eq37 = M34.eq as unknown as { try: (a: unknown, b: unknown) => unknown };
  assert.equal(eq37.try(new AggregateError([1]), new AggregateError([2])), null);
  const fn37 = () => 1;
  assert.throws(
    () => eq37.try(new Error("x", { cause: fn37 }), new Error("x", { cause: fn37 })),
    /not decidable|equality involving functions/,
  );
  // #38 empty records reject primitive values in both projections
  const src38 = `type R={}\nfn f(r:R)->Nat{1n}`;
  const dts38 = generateHooDts(extractOwlMeta(hoo(src38))!, "m38.hoo");
  assert.match(dts38, /export type R = object;/);
  assert.match(dts38, /export declare function f\(r: R\): bigint;/);
  // #39 four-parameter generic enum constructors infer all payloads
  const src39 = `enum Quad(A:Type,B:Type,C:Type,D:Type){Mk(a:A,b:B,c:C,d:D)}`;
  // #40 single-quoted and double-quoted string masking are mutually aware
  const src40 = `fn msg()->String{'a"b'}\nfn g()->Nat{1n}`;
  // #41 whitespace/newlines in mutual blocks still parse
  const src41 = `mutual\n  {\n    fn foo(x:Nat)->Nat{x}\n    fn bar()->Nat{1n}\n  }`;
  typecheckVirtualFiles({
    "m38.hoo": src38,
    "m38.d.hoo.ts": dts38,
    "consumer.ts": [
      `import { hoo } from "@owl-lang/owl";`,
      `import D38 from "./m38.hoo";`,
      `const M38 = hoo(${JSON.stringify(src38)});`,
      `M38.f({});`,
      `// @ts-expect-error primitive is not an empty record`,
      `M38.f(123);`,
      `// @ts-expect-error primitive is not an empty record`,
      `D38.f(123);`,
      `const M39 = hoo(${JSON.stringify(src39)});`,
      `const q39: bigint = M39.Quad.Mk(1n,true,"s",2n).a; void q39;`,
      `const M40 = hoo(${JSON.stringify(src40)});`,
      `const g40: bigint = M40.g(); void g40;`,
      `const M41 = hoo(${JSON.stringify(src41)});`,
      `const b41: bigint = M41.bar(); void b41;`,
    ].join("\n"),
  });
});

test("Round 8 #18–#26, #51–#54: CLI dependencies, regions, loader cache, and import attributes", () => {
  assert.equal(extractHooRegions('import { hoo as owl } from "@owl-lang/owl"\nowl("law bad():false{refl}")').length, 1);
  assert.equal(extractHooRegions('hoo?.<string>("law bad():false{refl}")').length, 1);
  assert.equal(extractHooRegions('(hoo as typeof hoo)("law bad():false{refl}")').length, 1);
  assert.equal(extractHooRegions('// comment\u2028hoo("law bad():false{refl}")').length, 1);
  assert.equal(extractHooRegions('hoo\u00a0("law bad():false{refl}")').length, 1);
  assert.equal(
    extractHooRegions('const some = { hoo:(s:string)=>s }\nsome./* tag */hoo("law bad():false{refl}")').length,
    0,
  );
  const commaInitRegions = extractHooRegions(`
    const A = (
      hoo("fn f()->Nat{1n}"),
      hoo("fn f()->Nat{2n}")
    )
    hoo({A}, "law t():A.f() === 1n{refl}")
  `);
  assert.equal(commaInitRegions[0]?.bindingName, undefined);
  assert.equal(commaInitRegions[1]?.bindingName, undefined);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r8-cli-"));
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
    const Q1 = `hoo({A}, "law t():A.f() === 1n{refl}")`;
    const Q2 = `hoo({A}, "law t():A.f() === 2n{refl}")`;
    const pre = `let A = hoo("fn f()->Nat{1n}")\nconst B = hoo("fn f()->Nat{2n}")\n`;
    // #18 comment before dependency assignment
    assert.notEqual(runCheck("comment-assign.ts", `${pre}A /* new */ = B\n${Q1}`).status, 0);
    // #19 skipped ternary branch conservatively invalidates assignment
    assert.notEqual(runCheck("ternary-assign.ts", `${pre}true ? null : (A = B)\n${Q2}`).status, 0);
    // #20 conditional var redeclaration does not overwrite the known binding
    assert.notEqual(
      runCheck("conditional-var.ts", `${pre.replace("let A", "var A")}if (false) { var A = B }\n${Q2}`).status,
      0,
    );
    // #21 generic functions and method modifiers retain parameter shadowing
    assert.notEqual(
      runCheck(
        "generic-fn-param.ts",
        `const A = hoo("fn f()->Nat{1n}")\nconst B = hoo("fn f()->Nat{2n}")\nfunction run<T extends typeof B>(A:T) { ${Q1} }\nrun(B)`,
      ).status,
      0,
    );
    assert.notEqual(
      runCheck(
        "static-method-param.ts",
        `const A = hoo("fn f()->Nat{1n}")\nconst B = hoo("fn f()->Nat{2n}")\nclass C {\n  static run(A:typeof B) { ${Q1} }\n}\nC.run(B)`,
      ).status,
      0,
    );
    // #22 hoisted function declarations shadow throughout their function scope
    assert.notEqual(
      runCheck(
        "hoisted-fn.ts",
        `const A = hoo("fn f()->Nat{1n}")\nfunction run() {\n  ${Q1}\n  function A() {}\n}\nrun()`,
      ).status,
      0,
    );
    // #23 comma expression initializer does not bind the first module
    assert.notEqual(
      runCheck(
        "comma-init.ts",
        `const A = (\n  hoo("fn f()->Nat{1n}"),\n  hoo("fn f()->Nat{2n}")\n)\n${Q1}`,
      ).status,
      0,
    );
    // #24 renamed hoo import is recognized
    assert.notEqual(
      runCheck("renamed-import.ts", `import { hoo as owl } from "@owl-lang/owl"\nowl("law bad():false{refl}")`).status,
      0,
    );
    // #25 optional generic call and parenthesized assertion wrapper
    assert.notEqual(runCheck("optional-generic.ts", 'hoo?.<string>("law bad():false{refl}")').status, 0);
    assert.notEqual(
      runCheck("assert-paren-call.ts", '(hoo as typeof hoo)("law bad():false{refl}")').status,
      0,
    );
    // #26 Unicode line separators and non-breaking whitespace
    assert.notEqual(runCheck("u2028-comment.ts", '// comment\u2028hoo("law bad():false{refl}")').status, 0);
    assert.notEqual(runCheck("nbsp-call.ts", 'hoo\u00a0("law bad():false{refl}")').status, 0);
    // #51 parenthesized alias and comma-separated declarators
    assert.equal(
      runCheck(
        "paren-alias.ts",
        `const A = hoo("fn f()->Nat{1n}")\nconst C = (A)\nhoo({A:C}, "law t():A.f() === 1n{refl}")`,
      ).status,
      0,
    );
    assert.equal(
      runCheck(
        "comma-declarator.ts",
        `const A = hoo("fn f()->Nat{1n}"), C = A\nhoo({A:C}, "law t():A.f() === 1n{refl}")`,
      ).status,
      0,
    );
    // #52 comment after member access is not a compiler call
    assert.equal(
      runCheck(
        "comment-member.ts",
        'const some = { hoo:(s:string)=>s }\nsome./* tag */hoo("law bad():false{refl}")',
      ).status,
      0,
    );
    // #53 loader cache detects content changes even when timestamps are preserved
    fs.writeFileSync(path.join(tmpDir, "r.hoo"), "fn f()->Nat{1n}\n");
    fs.writeFileSync(
      path.join(tmpDir, "stale.mjs"),
      [
        'import fs from "node:fs";',
        "for (const n of [1,2]) {",
        "  fs.writeFileSync('r.hoo', `fn f()->Nat{${n}n}`);",
        "  fs.utimesSync('r.hoo', 1000, 1000);",
        "  console.log((await import(`./r.hoo?v=${n}`)).f());",
        "}",
      ].join("\n"),
    );
    const staleRun = spawnSync(process.execPath, ["--import", register, path.join(tmpDir, "stale.mjs")], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(staleRun.status, 0, staleRun.stderr);
    assert.equal(staleRun.stdout.trim(), "1n\n2n");
    // #54 incompatible JSON import attributes are rejected
    fs.writeFileSync(path.join(tmpDir, "attr.mjs"), 'import { f } from "./m.hoo" with { type:"json" }\nconsole.log(f())\n');
    const attrRun = spawnSync(process.execPath, ["--import", register, path.join(tmpDir, "attr.mjs")], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.notEqual(attrRun.status, 0);
    assert.match(attrRun.stderr, /import attribute type|ERR_IMPORT_ATTRIBUTE_TYPE_INCOMPATIBLE/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
