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
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r9-ts7-"));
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

test("Round 9 #1–#4, #22–#26: kernel soundness, parsing, aliases, and normalization", () => {
  // #1 repeated implicit arguments in lambda results
  assert.throws(() =>
    hoo(`
      law z():0n===0n{refl}
      law o():1n===1n{refl}
      law get{n:Nat}(f:Nat->{x:n===0n,y:n===1n}):n===1n{f(0n).y}
      law bad():false{absurd(get(k=>{x:z,y:o}))}
    `),
  );
  // #2 earlier argument is revalidated after later arguments solve implicit parameters
  assert.throws(() =>
    hoo(`
      law z():0n===0n{refl}
      law get{n:Nat}(p:n>0n,q:n===0n):false{by linear}
      law bad(m:Nat,p:m>0n):false{get(p,z)}
      law boom():false{bad(1n,refl)}
    `),
  );
  // #3 mutual declarations refresh placeholder parameter types during final checking
  assert.throws(() =>
    hoo(`
      mutual {
        fn z()->Nat{0n}
        fn o()->Nat{1n}
        fn bad(k:(z()===o())->false)->false{k(refl)}
      }
      law boom():false{bad(p=>absurd(p))}
    `),
  );
  // #4 stuck conditional types still report universe mismatches
  assert.throws(() =>
    hoo(`
      fn id{A:Type}(x:A)->A{x}
      fn f(b:Bool,x:if b{Type}else{Type})->Nat{let y=id(x);1n}
    `),
  );
  // #22 comparisons inside conditional equality type arguments
  hoo(`law t():Eq<if 2n > (1n){Nat}else{Bool}>(0n,0n){refl}`);
  // #23 proof irrelevance for computed conditional proofs
  hoo(`
    fn f(b:Bool,p:true,q:true)->true{if b{p}else{q}}
    law irr(b:Bool,p:true,q:true):f(b,p,q)===p{refl}
  `);
  // #24 a shadowing local declaration prevents module empty-call shortcut
  const A24 = hoo("fn f()->Nat{1n}");
  assert.throws(() => hoo({ A: A24 }, "fn A()->{f:Nat}{{f:2n}} fn g()->Nat{A.f()}"));
  // #25 qualified match patterns compare enum identities, not spelling
  const A25 = hoo("enum E{X,Y}");
  hoo({ A: A25 }, `
    use A.{E as F}
    fn f(e:F)->Nat{match e{case F.X=>1n case F.Y=>2n}}
  `);
  assert.throws(() =>
    hoo({ A: A25 }, `
      use A.{E as F}
      enum E{Z}
      fn f(e:F)->Nat{match e{case E.X=>1n case E.Y=>2n}}
    `),
  );
  // #26 qualified polymorphic aliases require universe arguments
  const A26 = hoo("type T@{u}=Sort(u)");
  assert.throws(() => hoo({ A: A26 }, "type B=A.T"));
  hoo({ A: A26 }, "type B=A.T@{0}");
});

test("Round 9 #5–#10, #27: JavaScript runtime proof boundaries and memoization", () => {
  // #5 record proof evidence is tied to its predicate
  const M5a = hoo("fn make()->{x:Nat,p:true}{{x:0n,p:refl}}");
  const M5b = hoo("fn take(r:{x:Nat,p:x>0n})->Nat{r.x}");
  assert.throws(() => M5b.take(M5a.make()), /Record refinement invariant 'p' failed/);
  // #6 nested functions in returned records cannot forge proof evidence
  const M6 = hoo(`
    inductive Never:Prop{}
    fn box()->{f:Nat->Nat}{{f:x=>x}}
    fn no()->Never->Nat{p=>42n}
  `);
  assert.throws(
    () => (M6.no() as unknown as (x: unknown) => bigint)(M6.box().f),
    /proof argument rejected/,
  );
  // #7 let-bound proposition specialization retains its runtime guard
  const M7 = hoo(`
    fn k(P:Prop)->P->Nat{p=>1n}
    fn bad()->false->Nat{let Q:Prop=false;k(Q)}
  `);
  assert.throws(
    () => (M7.bad() as unknown as (x: unknown) => bigint)({}),
    /proof parameter failed dynamic precondition check/,
  );
  // #8 curried callbacks receive only the declared number of arguments
  const M8 = hoo("fn f(g:Nat->Nat->Bool,p:g(1n,2n))->Nat{1n}");
  assert.equal(
    (M8.f as unknown as { try: (g: unknown) => unknown }).try(
      (a: bigint, b?: bigint) => (c: bigint) => b !== undefined,
    ),
    null,
  );
  assert.equal(
    (M8.f as unknown as { try: (g: unknown) => unknown }).try(
      (a: bigint) => (c: bigint) => c === 2n,
    ),
    1n,
  );
  // #9 callback memoization observes object key order and backing buffer contents
  const M9 = hoo("fn f{A:Type}(x:A,y:A,g:A->Bool,p:g(x)&&g(y))->A{y}");
  assert.equal(
    (M9.f as unknown as { try: (x: unknown, y: unknown, g: (v: unknown) => boolean) => unknown }).try(
      { a: 1, b: 2 },
      { b: 2, a: 1 },
      (x) => Object.values(x as object)[0] === 1,
    ),
    null,
  );
  assert.equal(
    (
      M9.f as unknown as {
        try: (x: Uint8Array, y: Uint8Array, g: (v: Uint8Array) => boolean) => unknown;
      }
    ).try(
      new Uint8Array([1, 2]).subarray(1),
      new Uint8Array([3, 2]).subarray(1),
      (x) => new Uint8Array(x.buffer)[0] === 1,
    ),
    null,
  );
  // #10 universe-zero inductives execute as propositions in JavaScript
  const M10 = hoo(`
    inductive E@{u}:Sort(u){A}
    fn pick(p:E@{0})->Nat{match p{case A=>1n}}
    fn run()->Nat{pick(E.A@{0})}
    law ok():run()===1n{refl}
  `);
  assert.equal(M10.run(), 1n);
  // #27 `.try()` preserves erased record proof evidence across validations
  const M27 = hoo(`
    inductive Yes:Prop{Y}
    type R={x:Nat,p:Yes}
    fn mk()->R{{x:2n,p:Yes.Y}}
    fn get(r:R,p:true)->Nat{r.x}
  `);
  assert.equal(M27.get.try(M27.mk()), 2n);
});

test("Round 9 #10–#13, #28–#33: Go codegen and inline file analysis", () => {
  // #10 Go universe-zero inductive match erases as a proposition
  const go10 = generateGoFromPrograms(
    [inspectHoo(`
      inductive E@{u}:Sort(u){A}
      fn pick(p:E@{0})->Nat{match p{case A=>1n}}
      fn run()->Nat{pick(E.A@{0})}
    `)],
    { packageName: "p", fileSlug: "g10" },
  );
  assert.doesNotMatch(go10, /switch \(_owlSort_g10\{\}\)\.\(type\)/);
  assert.match(go10, /func _owl_pick\(\) uint64 \{\n\treturn uint64\(1\)\n\}/);
  // #11 Go proof lambda for an erased proposition keeps a failing guard
  const go11 = generateGoFromPrograms(
    [inspectHoo(`fn k(P:Prop)->P->Nat{p=>1n}\nfn bad()->false->Nat{k(false)}`)],
    { packageName: "p", fileSlug: "g11" },
  );
  assert.match(go11, /precondition failed for proof lambda/);
  assert.match(go11, /func Bad\(\) uint64 \{\n\treturn K\[_owlSort_g11\]\(\)/);
  // #12 Go partial application specializes dependent remaining parameter types
  const go12 = generateGoFromPrograms(
    [inspectHoo(`fn f(b:Bool,x:if b{Nat}else{Bool})->Nat{if b{x}else{0n}}\nfn g()->Nat->Nat{f(true)}`)],
    { packageName: "p", fileSlug: "g12" },
  );
  assert.match(go12, /func G\(\) func\(uint64\) uint64 \{\n\treturn func\(x uint64\) uint64 \{ return F\(true, x\) \}/);
  // #13 Go dependent record argument keeps its named record type
  const go13 = generateGoFromPrograms(
    [inspectHoo(`type R={v:Nat}\nfn f(b:Bool,x:if b{R}else{Bool})->Nat{if b{x.v}else{0n}}\nfn g()->Nat{f(true,{v:2n})}`)],
    { packageName: "p", fileSlug: "g13" },
  );
  assert.match(go13, /return F\(true, R\{V: uint64\(2\)\}\)/);
  // #28 Go Check/Try rejects nil function arguments
  const go28 = generateGoFromPrograms(
    [inspectHoo(`fn f(g:Nat->Nat,x:Nat,p:x>0n)->Nat{g(x)}`)],
    { packageName: "p", fileSlug: "g28" },
  );
  assert.match(go28, /g != nil/);
  // #29 Go proof snapshot cloning handles unexported function fields without panic
  const go29 = generateGoFromPrograms(
    [inspectHoo(`fn keep{A:Type}(x:A,p:true)->A{x}`)],
    { packageName: "p", fileSlug: "g29" },
  );
  assert.match(go29, /case reflect\.Func, reflect\.Chan, reflect\.UnsafePointer:/);
  assert.match(go29, /rv0 := reflect\.ValueOf\(v\)/);
  assert.match(go29, /reflect\.NewAt\(v\.Type\(\), unsafe\.Pointer\(v\.UnsafeAddr\(\)\)\)\.Elem\(\)/);
  // #30 Go decidable match propositions emit Check/Try helpers
  const go30 = generateGoFromPrograms(
    [inspectHoo(`
      fn f(n:Nat,p:match n{
        case Zero=>0n===0n
        case Succ(k)=>0n===1n
      })->Nat{n}
    `)],
    { packageName: "p", fileSlug: "g30" },
  );
  assert.match(go30, /func CheckF\(n uint64\) \(FProof, bool\)/);
  assert.match(go30, /func TryF\(n uint64\) \(uint64, bool\)/);
  assert.match(go30, /_owlMatchScrut := n/);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r9-go-"));
  try {
    // #31 single-line grouped declarations reserve generated names and detect custom stubs
    const dir31 = path.join(tmpDir, "d31");
    fs.mkdirSync(dir31);
    const file31 = path.join(dir31, "a.go");
    fs.writeFileSync(file31, "package p\nvar (F = 7)\nvar _ = hooInline(`fn f()->Nat{1n}`)\n");
    const res31 = compileGoInlineFileToGo(file31);
    assert.match(res31.goCode, /func F_1\(\) uint64/);
    assert.doesNotMatch(res31.goCode, /func F\(\) uint64/);
    const dir31b = path.join(tmpDir, "d31b");
    fs.mkdirSync(dir31b);
    const file31b = path.join(dir31b, "a.go");
    fs.writeFileSync(
      file31b,
      "package p\nvar (hooInline = func(string) struct{} { return struct{}{} })\nvar _ = hooInline(`fn f()->Nat{1n}`)\n",
    );
    assert.equal(compileGoInlineFileToGo(file31b).needsInlineStub, false);
    // #32 generated helper names avoid collisions with existing declarations
    const dir32 = path.join(tmpDir, "d32");
    fs.mkdirSync(dir32);
    const file32 = path.join(dir32, "a.go");
    fs.writeFileSync(file32, "package p\nvar _owlSort_a_inline int\nvar _ = hooInline(`fn f()->Nat{1n}`)\n");
    const res32 = compileGoInlineFileToGo(file32);
    assert.match(res32.goCode, /type _owlSort_a_inline_1 struct\{\}/);
    assert.doesNotMatch(res32.goCode, /type _owlSort_a_inline struct\{\}/);
    // #33 platform-specific test custom stubs constrain production stub generation
    const dir33 = path.join(tmpDir, "d33");
    fs.mkdirSync(dir33);
    const file33 = path.join(dir33, "a_linux.go");
    fs.writeFileSync(file33, "package p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n");
    fs.writeFileSync(
      path.join(dir33, "custom_windows_test.go"),
      "package p\nfunc hooInline(string) struct{} { return struct{}{} }\n",
    );
    const res33 = compileGoInlineFileToGo(file33);
    assert.equal(res33.needsInlineStub, true);
    assert.match(res33.inlineStubCode ?? "", /\/\/go:build !windows/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 9 #14, #34–#38: TypeScript declarations and inline inference", () => {
  const src14 = `inductive W(A:Type,T:Type):Type{Mk:W(A,A)}`;
  const src34 = `type Pick(b:Bool)=if b{Nat}else{String}\nfn f(x:Pick(true))->Pick(false){"s"}`;
  const src35 = `fn f(P:Prop,p:P)->Nat{1n}`;
  const src36 = `type P={p:true}\nfn f(h:P)->Nat{1n}`;
  const src37 = `fn bad()->false->Nat{p=>1n}`;
  const src38 = `inductive E@{u}:Sort(u){A}\nfn mk()->E@{0}{E.A@{0}}`;

  const dts14 = generateHooDts(extractOwlMeta(hoo(src14))!, "m14.hoo");
  const dts34 = generateHooDts(extractOwlMeta(hoo(src34))!, "m34.hoo");
  const dts38 = generateHooDts(extractOwlMeta(hoo(src38))!, "m38.hoo");
  // #14 all referenced type parameters of a constant GADT constructor are in scope
  assert.match(dts14, /readonly Mk: \(\{ readonly tag: "Mk" \}\) & OwlPhantom<\[any\]>;/);
  // #34 conditional value alias specializations render concrete types
  assert.match(dts34, /export type Pick = bigint \| string;/);
  assert.match(dts34, /export declare function f\(x: bigint\): string;/);
  // #38 universe-zero proof result is opaque, not tagged data
  assert.match(dts38, /export declare function mk\(\): unknown;/);

  typecheckVirtualFiles({
    "m14.hoo": src14,
    "m14.d.hoo.ts": dts14,
    "m34.hoo": src34,
    "m34.d.hoo.ts": dts34,
    "m38.hoo": src38,
    "m38.d.hoo.ts": dts38,
    "consumer.ts": [
      `import { hoo } from "@owl-lang/owl";`,
      `import D14 from "./m14.hoo";`,
      `import D34 from "./m34.hoo";`,
      `import D38 from "./m38.hoo";`,
      `const w14 = D14.W.Mk; void w14;`,
      `const M34 = hoo(${JSON.stringify(src34)});`,
      `const v34a: string = M34.f(1n); void v34a;`,
      `const v34b: string = D34.f(1n); void v34b;`,
      `// @ts-expect-error conditional alias rejects boolean input`,
      `M34.f(false);`,
      `// @ts-expect-error conditional alias rejects boolean input`,
      `D34.f(false);`,
      // #35 proposition type parameter and proof parameter
      `const M35 = hoo(${JSON.stringify(src35)});`,
      `// @ts-expect-error proof parameter requires a proof token`,
      `M35.f(1n);`,
      `M35.f.check();`,
      // #36 proof-only record parameter
      `const M36 = hoo(${JSON.stringify(src36)});`,
      `M36.f.check();`,
      // #37 impossible proof-domain arrow parameter is never
      `const M37 = hoo(${JSON.stringify(src37)});`,
      `// @ts-expect-error impossible proof argument is rejected`,
      `M37.bad()({});`,
      // #38 opaque proposition result has no data tag
      `const M38 = hoo(${JSON.stringify(src38)});`,
      `// @ts-expect-error proof result has no tag`,
      `const t38a = M38.mk().tag; void t38a;`,
      `// @ts-expect-error proof result has no tag`,
      `const t38b = D38.mk().tag; void t38b;`,
    ].join("\n"),
  });
});

test("Round 9 #15–#21, #39–#41: CLI dependencies, regions, loader cache, and attributes", () => {
  assert.equal(
    extractHooRegions('import {hoo as owl} from "@owl-lang/owl"\nconst s = `v=${owl("law bad():false{refl}")}`').length,
    1,
  );
  assert.equal(
    extractHooRegions('import * as owl from "@owl-lang/owl"\nowl.hoo("law bad():false{refl}")').length,
    1,
  );
  assert.equal(
    extractHooRegions('import {hoo as fmt} from "./util.js"\nfmt("hello")').length,
    0,
  );
  const templateCrRegions = extractHooRegions('hoo(`// comment\rlaw bad():false{refl}`)');
  assert.equal(templateCrRegions.length, 1);
  assert.match(templateCrRegions[0]?.cookedCode ?? "", /\/\/ comment\nlaw bad\(\):false\{refl\}/);
  const goBom = 'package p\nvar _ = hooInline("law bad():\\x27a\\xef\\xbb\\xbfb\\x27===\\x27ab\\x27{refl}")\n';
  assert.equal(
    (extractHooRegions(goBom, { language: "go" })[0]?.cookedCode ?? "").includes("\uFEFF"),
    true,
  );
  assert.equal(
    extractHooRegions('const A = 1, B = hoo("fn f()->Nat{2n}")')[0]?.bindingName,
    "B",
  );

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r9-cli-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    fs.writeFileSync(path.join(tmpDir, "m.hoo"), "fn f()->Nat{1n}\n");
    fs.writeFileSync(path.join(tmpDir, "util.js"), "export const hoo = (s) => s;\n");
    fs.writeFileSync(path.join(tmpDir, "child.hoo"), "fn f()->Nat{1n}\n");
    fs.writeFileSync(
      path.join(tmpDir, "parent.hoo"),
      'import {f} from "./child.hoo"\nfn g()->Nat{f()}\n',
    );
    const cli = path.resolve("src/cli.mts");
    const register = path.resolve("src/register.mts");
    const runCheck = (name: string, content: string) => {
      const f = path.join(tmpDir, name);
      fs.writeFileSync(f, content);
      return spawnSync(process.execPath, [cli, "check", f], { cwd: tmpDir, encoding: "utf8" });
    };
    const pre = `const A = hoo("fn f()->Nat{1n}")\nconst B = hoo("fn f()->Nat{2n}")\n`;
    // #15 conditional module redeclaration does not overwrite the outer binding
    assert.notEqual(
      runCheck(
        "conditional-module.ts",
        `var A = hoo("fn f()->Nat{1n}")\nif (false) { var A = hoo("fn f()->Nat{2n}") }\nhoo({A}, "law t():A.f()===2n{refl}")`,
      ).status,
      0,
    );
    // #16 generator parameters and commented catch bindings shadow dependencies
    assert.notEqual(
      runCheck(
        "generator-param.ts",
        `${pre}function* run(A) {\n  hoo({A}, "law t():A.f()===1n{refl}")\n}\nrun(B).next()`,
      ).status,
      0,
    );
    assert.notEqual(
      runCheck(
        "catch-comment.ts",
        `${pre}try{}catch /* comment */ (A) {\n  hoo({A}, "law t():A.f()===1n{refl}")\n}`,
      ).status,
      0,
    );
    // #17 aliased owl call inside template interpolation
    assert.notEqual(
      runCheck(
        "alias-template.ts",
        'import {hoo as owl} from "@owl-lang/owl"\nconst s = `v=${owl("law bad():false{refl}")}`',
      ).status,
      0,
    );
    // #18 namespace-imported owl call
    assert.notEqual(
      runCheck(
        "namespace-call.ts",
        'import * as owl from "@owl-lang/owl"\nowl.hoo("law bad():false{refl}")',
      ).status,
      0,
    );
    // #19 template literal carriage return normalized before cooking
    assert.notEqual(runCheck("template-cr.ts", "hoo(`// comment\rlaw bad():false{refl}`)").status, 0);
    // #20 Go string decoding preserves embedded BOM
    const goBomFile = path.join(tmpDir, "bom.go");
    fs.writeFileSync(
      goBomFile,
      'package p\nvar _ = hooInline("law bad():\\x27a\\xef\\xbb\\xbfb\\x27===\\x27ab\\x27{refl}")\n',
    );
    assert.notEqual(
      spawnSync(process.execPath, [cli, "check", goBomFile], { cwd: tmpDir, encoding: "utf8" }).status,
      0,
    );
    // #21 loader cache invalidates stale transitive dependencies despite preserved timestamps
    fs.writeFileSync(
      path.join(tmpDir, "stale-transitive.mjs"),
      [
        'import fs from "node:fs";',
        'const p1 = (await import("./parent.hoo?1")).g();',
        'fs.writeFileSync("child.hoo", "fn f()->Nat{2n}\\n");',
        'fs.utimesSync("child.hoo", 1000, 1000);',
        'const p2 = (await import("./parent.hoo?2")).g();',
        'const c2 = (await import("./child.hoo?2")).f();',
        "console.log(p1, p2, c2);",
      ].join("\n"),
    );
    const staleRun = spawnSync(
      process.execPath,
      ["--import", register, path.join(tmpDir, "stale-transitive.mjs")],
      { cwd: tmpDir, encoding: "utf8" },
    );
    assert.equal(staleRun.status, 0, staleRun.stderr);
    assert.equal(staleRun.stdout.trim(), "1n 2n 2n");
    // #39 later declarator initialized with hoo() resolves its binding
    assert.equal(
      runCheck(
        "later-declarator.ts",
        'const A = 1, B = hoo("fn f()->Nat{2n}")\nhoo({A:B}, "law t():A.f()===2n{refl}")',
      ).status,
      0,
    );
    // #40 unrelated import named hoo is not treated as an Owl compiler call
    assert.equal(
      runCheck(
        "unrelated-hoo-import.ts",
        'import {hoo as fmt} from "./util.js"\nfmt("hello")',
      ).status,
      0,
    );
    // #41 unsupported import attributes match Node's JS module loader behavior
    fs.writeFileSync(
      path.join(tmpDir, "attrs.mjs"),
      [
        'for (const [attrs, label] of [[{extra:"x"},"extra"],[{type:"javascript"},"js"],[{type:"json"},"json"]]) {',
        '  try { await import("./m.hoo", { with: attrs }); console.log("ok", label); }',
        "  catch (e) { console.log(e.code, label); }",
        "}",
      ].join("\n"),
    );
    const attrRun = spawnSync(process.execPath, ["--import", register, path.join(tmpDir, "attrs.mjs")], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(attrRun.status, 0, attrRun.stderr);
    assert.equal(
      attrRun.stdout.trim(),
      [
        "ERR_IMPORT_ATTRIBUTE_UNSUPPORTED extra",
        "ERR_IMPORT_ATTRIBUTE_UNSUPPORTED js",
        "ERR_IMPORT_ATTRIBUTE_TYPE_INCOMPATIBLE json",
      ].join("\n"),
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
