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
} from "../src/index.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";
import { extractOwlMeta } from "../src/module.mts";

function typecheckVirtualFiles(files: Record<string, string>): void {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r10-ts7-"));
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

test("Round 10 #1–#4, #20–#24: kernel soundness, branching, parsing, and qualified constructors", () => {
  // #1 distinct neutral propositions are not definitionally equal
  assert.throws(() =>
    hoo(`
      law bad(P:Prop,Q:Prop,p:P):Q{p}
      law boom():false{bad(true,false,refl)}
    `),
  );
  // #2 match-dependent types undergo implicit universe checking
  assert.throws(() =>
    hoo(`
      fn id{A:Type}(x:A)->A{x}
      fn f(n:Nat,x:match n{
        case Zero=>Type
        case Succ(k)=>Type
      })->Nat{let y=id(x);1n}
      fn g()->Nat{f(0n,Nat)}
    `),
  );
  // #20 branch refinement preserves let-bound definitional equality
  hoo(`
    fn f(b:Bool,n:Nat)->Nat{
      let m=n;
      if b{let p:m===n=refl;m}else{n}
    }
  `);
  // #21 singleton proposition elimination handles law-produced proofs
  const M21 = hoo(`
    inductive P:Prop{Y}
    law yes():P{P.Y}
    fn run()->Nat{match yes{case Y=>1n}}
  `);
  assert.equal(M21.run(), 1n);
  // #22 proof-only record projection handles law-produced proofs
  hoo(`
    law y():{p:true}{{p:refl}}
    law t():true{y.p}
  `);
  // #23 comparison inside Eq type argument call
  hoo(`
    type T(b:Bool)=if b{Nat}else{String}
    law t():Eq<T(2n>1n)>(0n,0n){refl}
  `);
  // #24 qualified generic constructor infers enum parameters
  const A24 = hoo("enum E(T:Type){X(x:T),Y}");
  const M24 = hoo({ A: A24 }, "fn g()->A.E(Nat){A.E.X(1n)}");
  assert.equal((M24.g() as { readonly x?: bigint }).x, 1n);
});

test("Round 10 #3–#6, #25–#27: JavaScript proof evidence, equality, and memoization", () => {
  // #3 erased evidence does not satisfy an unrelated impossible equality
  const M3 = hoo(`
    fn mk()->{x:Nat,p:true}{{x:1n,p:refl}}
    fn get(r:{x:Nat,p:Nat===Bool})->Nat{42n}
  `);
  assert.throws(() => M3.get(M3.mk()), /Record refinement invariant 'p' failed/);
  // #4 indexed proposition evidence checks its index
  const M4 = hoo(`
    inductive P(n:Nat):Prop{Z:P(0n)}
    fn mk()->{x:Nat,p:P(0n)}{{x:3n,p:P.Z}}
    fn get(r:{x:Nat,p:P(1n)})->Nat{42n}
  `);
  assert.throws(() => M4.get(M4.mk()), /Record refinement invariant 'p' failed/);
  // #5 callback memoization distinguishes shared and independent references
  const M5 = hoo("fn f{A:Type}(x:A,y:A,g:A->Bool,p:g(x)&&g(y))->Nat{1n}");
  const z = {};
  assert.equal(
    (
      M5.f as unknown as {
        try: (x: unknown, y: unknown, g: (v: { a: unknown; b: unknown }) => boolean) => unknown;
      }
    ).try({ a: z, b: z }, { a: {}, b: {} }, (v) => v.a === v.b),
    null,
  );
  // #6 callback memoization observes non-enumerable state
  const a6 = Object.defineProperty({}, "ok", { value: true });
  const b6 = Object.defineProperty({}, "ok", { value: false });
  assert.equal(
    (
      M5.f as unknown as {
        try: (x: unknown, y: unknown, g: (v: { ok?: boolean }) => boolean) => unknown;
      }
    ).try(a6, b6, (v) => Boolean(v.ok)),
    null,
  );
  // #25 law-produced erased record evidence remains valid
  const M25 = hoo(`
    inductive P:Prop{Z}
    law yes():P{P.Z}
    fn mk()->{v:Nat,p:P}{{v:0n,p:yes}}
    fn f(x:{v:Nat,p:P})->Nat{x.v}
  `);
  assert.equal(M25.f(M25.mk()), 0n);
  // #26 cyclic generic identity preserves the original object without stack overflow
  const M26 = hoo("fn id{A:Type}(x:A)->A{x}");
  const cyclic: { self?: unknown } = {};
  cyclic.self = cyclic;
  assert.equal(M26.id(cyclic), cyclic);
  // #27 proof-only record helpers check trivial propositions
  const M27 = hoo("fn f(h:{p:true})->Nat{1n}");
  assert.notEqual(M27.f.check(), null);
  assert.equal(M27.f.try(), 1n);
});

test("Round 10 #7–#10, #28–#36: Go codegen and inline package analysis", () => {
  const go = (src: string, slug: string): string =>
    generateGoFromPrograms([inspectHoo(src)], { packageName: "p", fileSlug: slug });
  // #7 partial application narrows an any return value
  const go7 = go(
    "fn f(b:Bool,x:Nat)->if b{Nat}else{Bool}{if b{x}else{false}}\nfn g()->Nat->Nat{f(true)}",
    "r10g7",
  );
  assert.match(go7, /any\(F\(true, x\)\)\.\(uint64\)/);
  // #8 dependent function result is asserted before an extra call
  const go8 = go(
    "fn f(b:Bool)->if b{Nat->Nat}else{Bool->Bool}{if b{x=>x}else{x=>x}}\nfn g(b:Bool)->Nat{if b{f(b,1n)}else{0n}}",
    "r10g8",
  );
  assert.match(go8, /any\(F\(b\)\)\.\(func\(uint64\) uint64\)/);
  // #9 dynamic domain checks cover match-dependent argument types
  const go9 = go(
    "fn f(n:Nat,x:match n{case Zero=>Nat case Succ(k)=>Bool},p:true)->Nat{match n{case Zero=>x case Succ(k)=>0n}}",
    "r10g9",
  );
  assert.match(go9, /func CheckF\(n uint64, x any\) \(FProof, bool\)/);
  assert.match(go9, /func TryF\(n uint64, x any\) \(uint64, bool\)/);
  assert.match(go9, /any\(x\)\.\(uint64\)/);
  assert.match(go9, /any\(x\)\.\(bool\)/);
  // #10 callback-dependent proofs through record fields reject helpers
  const go10 = go(
    "type R={g:Nat->Bool}\nfn f(r:R,p:r.g(0n))->Bool{r.g(0n)}",
    "r10g10",
  );
  assert.match(go10, /func CheckF\(r R\) \(FProof, bool\) \{\n\t_ = r\n\treturn FProof\{\}, false\n\}/);
  // #28 record callback fields must be non-nil
  const go28 = go("type R={g:Nat->Nat}\nfn f(r:R,p:true)->Nat{r.g(0n)}", "r10g28");
  assert.match(go28, /r\.G != nil/);
  // #29 NaN snapshots match unchanged NaN arguments
  const go29 = go("fn f{A:Type}(x:A,p:true)->A{x}", "r10g29");
  assert.match(go29, /va\.Float\(\) == vb\.Float\(\) \|\| \(va\.Float\(\) != va\.Float\(\) && vb\.Float\(\) != vb\.Float\(\)\)/);
  // #30 enum match predicates emit Check/Try helpers
  const go30 = go(
    "enum E{A,B}\nfn f(e:E,p:match e{case A=>0n===0n case B=>0n===1n})->Nat{1n}",
    "r10g30",
  );
  assert.match(go30, /func CheckF\(e E\) \(FProof, bool\)/);
  assert.match(go30, /func TryF\(e E\) \(uint64, bool\)/);
  assert.match(go30, /case EA: _ = _owlPScrut; return \(uint64\(0\) == uint64\(0\)\)/);
  assert.match(go30, /case EB: _ = _owlPScrut; return \(uint64\(0\) == uint64\(1\)\)/);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r10-go-"));
  try {
    const base = "package p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n";
    // #31 grouped declarations with nested parentheses reserve all names
    const dir31 = path.join(tmpDir, "d31");
    fs.mkdirSync(dir31);
    const file31 = path.join(dir31, "a.go");
    fs.writeFileSync(
      file31,
      "package p\nvar (\n A = len(\"x\")\n F = 2\n)\nvar _ = hooInline(`fn f()->Nat{1n}`)\n",
    );
    const res31 = compileGoInlineFileToGo(file31);
    assert.match(res31.goCode, /func F_1\(\) uint64/);
    assert.doesNotMatch(res31.goCode, /func F\(\) uint64/);
    // #32 semicolon-separated declarations reserve both names
    const dir32 = path.join(tmpDir, "d32");
    fs.mkdirSync(dir32);
    const file32 = path.join(dir32, "a.go");
    fs.writeFileSync(file32, "package p\nvar A=1; var F=2\nvar _=hooInline(`fn f()->Nat{1n}`)\n");
    const res32 = compileGoInlineFileToGo(file32);
    assert.match(res32.goCode, /func F_1\(\) uint64/);
    assert.doesNotMatch(res32.goCode, /func F\(\) uint64/);
    // #33 source overrides participate in package scanning
    const dir33 = path.join(tmpDir, "d33");
    fs.mkdirSync(dir33);
    const file33 = path.join(dir33, "a.go");
    fs.writeFileSync(file33, base);
    const res33 = compileGoInlineFileToGo(file33, {
      sourceOverrides: new Map([
        [file33, "package p\nvar F=2\nvar _=hooInline(`fn f()->Nat{1n}`)\n"],
      ]),
    });
    assert.match(res33.goCode, /func F_1\(\) uint64/);
    assert.doesNotMatch(res33.goCode, /func F\(\) uint64/);
    assert.equal(res33.needsInlineStub, true);
    // #34 legacy +build conjunction preserves grouping
    const dir34 = path.join(tmpDir, "d34");
    fs.mkdirSync(dir34);
    const file34 = path.join(dir34, "a.go");
    fs.writeFileSync(file34, base);
    fs.writeFileSync(
      path.join(dir34, "custom.go"),
      "// +build foo bar\n// +build baz\n\npackage p\nfunc hooInline(x string) int { return 0 }\n",
    );
    const res34 = compileGoInlineFileToGo(file34);
    assert.match(res34.inlineStubCode ?? "", /\/\/go:build !\(\(foo \|\| bar\) && baz\)/);
    // #35 Android implicitly satisfies the linux build tag
    const dir35 = path.join(tmpDir, "d35");
    fs.mkdirSync(dir35);
    const file35 = path.join(dir35, "a.go");
    fs.writeFileSync(file35, base);
    fs.writeFileSync(
      path.join(dir35, "custom.go"),
      "//go:build android && linux\n\npackage p\nfunc hooInline(string) struct{} { return struct{}{} }\n",
    );
    const res35 = compileGoInlineFileToGo(file35);
    assert.equal(res35.needsInlineStub, true);
    // #36 shadowing predeclared any is diagnosed
    const dir36 = path.join(tmpDir, "d36");
    fs.mkdirSync(dir36);
    const file36 = path.join(dir36, "a.go");
    fs.writeFileSync(
      file36,
      "package p\ntype any = int\nvar _=hooInline(`fn f(b:Bool)->if b{Nat}else{Bool}{if b{1n}else{false}}`)\n",
    );
    assert.throws(() => compileGoInlineFileToGo(file36), /declaration 'any' shadows/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 10 #37–#40: TypeScript declarations and inline inference", () => {
  const src37 = "fn f(x:if true{Nat}else{Bool})->if true{Nat}else{Bool}{x}";
  const src38 = "inductive E:Type(1){\n  Mk{OwlProof:Type}(x:OwlProof,p:true)\n}";
  const src39 = "fn f(x:Nat,y:match x{\ncase Zero=>Nat\ncase Succ(k)=>Bool\n})->Nat{1n}";
  const src40 = "fn f(x:{a:{b:Bool}},p:x.a.b)->Nat{1n}";
  const dts37 = generateHooDts(extractOwlMeta(hoo(src37))!, "m37.hoo");
  const dts38 = generateHooDts(extractOwlMeta(hoo(src38))!, "m38.hoo");
  assert.match(dts37, /export declare function f\(x: bigint\): bigint;/);
  assert.match(dts38, /readonly Mk: \(<OwlProof_1>\(x: OwlProof_1, prf: OwlProof<"E\.Mk">\)/);
  typecheckVirtualFiles({
    "m37.hoo": src37,
    "m37.d.hoo.ts": dts37,
    "m38.hoo": src38,
    "m38.d.hoo.ts": dts38,
    "consumer.ts": [
      `import { hoo } from "@owl-lang/owl";`,
      `import D37 from "./m37.hoo";`,
      `import D38 from "./m38.hoo";`,
      `const v37: bigint = D37.f(1n); void v37;`,
      `// @ts-expect-error constant conditional rejects false`,
      `D37.f(false);`,
      `D38.E.Mk;`,
      `const M39 = hoo(${JSON.stringify(src39)});`,
      `M39.f(0n, 1n);`,
      `// @ts-expect-error match-dependent data has no proof helper`,
      `M39.f.try(0n, 1n);`,
      `const M40 = hoo(${JSON.stringify(src40)});`,
      `const r40 = M40.f.try({a:{b:true}}); void r40;`,
    ].join("\n"),
  });
});

test("Round 10 #11–#19, #41–#42: CLI dependency analysis and source regions", () => {
  const pre = `const A = hoo("fn f()->Nat{1n}");\nconst B = hoo("fn f()->Nat{2n}");\n`;
  const C = `hoo({A}, "law t():A.f()===1n{refl}")`;
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r10-cli-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    const cli = path.resolve("src/cli.mts");
    const runCheck = (name: string, content: string) => {
      const f = path.join(tmpDir, name);
      fs.writeFileSync(f, content);
      return spawnSync(process.execPath, [cli, "check", f], { cwd: tmpDir, encoding: "utf8" });
    };
    // #11 object return annotation does not hide parameter shadowing
    assert.notEqual(
      runCheck(
        "return-annot.ts",
        `${pre}function run(A:typeof B):{a:number}{\n  ${C}\n  return {a:1}\n}\nrun(B)`,
      ).status,
      0,
    );
    // #12 generator method parameters shadow dependencies
    assert.notEqual(
      runCheck(
        "gen-method.ts",
        `${pre}const o = {\n  *run(A:typeof B){ ${C} }\n};\no.run(B).next()`,
      ).status,
      0,
    );
    // #13 block lexical declarations shadow throughout the block
    assert.notEqual(
      runCheck(
        "block-lexical.ts",
        `${pre}{\n  function test(){ ${C} }\n  const A = B;\n  test()\n}`,
      ).status,
      0,
    );
    // #14 whitespace in destructuring reassignment
    assert.notEqual(
      runCheck(
        "destructure-space.ts",
        `${pre}let X = A;\n( {v:X} = {v:B} );\nhoo({A:X}, "law u():A.f()===1n{refl}")`,
      ).status,
      0,
    );
    // #15 non-null assertion assignment
    assert.notEqual(
      runCheck(
        "nonnull-assign.ts",
        `${pre}let X = A;\nX! = B;\nhoo({A:X}, "law u():A.f()===1n{refl}")`,
      ).status,
      0,
    );
    // #41 nested function var declarations do not shadow outer dependencies
    assert.equal(
      runCheck(
        "nested-var.ts",
        `${pre}function run(){\n  function inner(){ var A = 1 }\n  ${C}\n}\nrun()`,
      ).status,
      0,
    );
    // #16–#19, #42 source region extraction
    assert.equal(extractHooRegions(`hoo({} as const, "law t():false{refl}")`).length, 1);
    assert.equal(
      extractHooRegions('import * as owl from "@owl-lang/owl";\nowl?.hoo("law t():false{refl}")').length,
      1,
    );
    assert.equal(
      extractHooRegions(
        'import {hoo} from "@owl-lang/owl";\nconst x = <div>Here\'s text</div>;\nhoo("law t():false{refl}")',
      ).length,
      1,
    );
    assert.equal(
      extractHooRegions('import {hoo as 鸮} from "@owl-lang/owl";\n鸮("law t():false{refl}")').length,
      1,
    );
    assert.equal(
      extractHooRegions(
        'import {hoo as ow} from "@owl-lang/owl";\nfunction f(ow:(s:string)=>string){\n  return ow("hello")\n}',
      ).length,
      0,
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 10 #43: the ESM loader keeps linking and evaluation on one module revision", () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r10-loader-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    fs.writeFileSync(path.join(tmpDir, "m.hoo"), "fn f()->Nat{1n}\n");
    fs.writeFileSync(
      path.join(tmpDir, "update.mjs"),
      'import fs from "node:fs";\nfs.writeFileSync(new URL("./m.hoo", import.meta.url), "fn g()->Nat{2n}");\n',
    );
    fs.writeFileSync(
      path.join(tmpDir, "entry.mjs"),
      'import "./update.mjs";\nimport D, {f} from "./m.hoo";\nconsole.log(typeof f, Object.keys(D).join(","));\n',
    );
    const run = spawnSync(
      process.execPath,
      ["--import", path.resolve("src/register.mts"), path.join(tmpDir, "entry.mjs")],
      { cwd: tmpDir, encoding: "utf8" },
    );
    assert.equal(run.status, 0, run.stderr);
    assert.equal(run.stdout.trim(), "function f");
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
