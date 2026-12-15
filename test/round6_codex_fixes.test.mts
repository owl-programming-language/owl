import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import {
  OWL_TYPE_MAP,
  compileGoInlineFileToGo,
  generateGoFromPrograms,
  generateHooDts,
  getHooGoOutPath,
  hoo,
  inspectHoo,
  loadHooModule,
  type InferTypes,
} from "../src/index.mts";
import { isHooInlineStubNeeded } from "../src/go_gen.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";
import { extractOwlMeta } from "../src/module.mts";

function typecheckVirtualFiles(files: Record<string, string>): void {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r6-ts7-"));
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

test("Round 6 #1–#3, #21–#26: checker soundness, parser, and JS runtime guards", () => {
  // #1 branch-local record type escaping
  assert.throws(() =>
    hoo(`
      type R(b:Bool)={p:b}
      fn pack(b:Bool,h:b)->R(b){{p:h}}
      enum W{Mk(n:Nat,b:Bool,h:b)}
      law all(w:W):(b:Bool)->b {
        let r=match w{case Mk(n,b,h)=>pack(b,h)};
        b=>r.p
      }
      law boom():false{all(W.Mk(0n,true,refl),false)}
    `),
  );
  // #2 equivalent record types are not disjoint for GADT empty match
  assert.throws(() =>
    hoo(`
      type R@{u}(A:Sort(u))={n:Nat,p:A}
      type S={n:Nat,p:Nat->(0n === 0n)}
      inductive W(T:Type):Type{Mk:W(S)}
      law bad(w:W(R@{0}(Nat->(0n === 0n)))):false { match w{} }
      law boom():false{bad(W.Mk)}
    `),
  );
  // #3 dependency revision changes parent identity
  const revDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r6-rev-"));
  try {
    const mPath = path.join(revDir, "m.hoo");
    const cPath = path.join(revDir, "c.hoo");
    fs.writeFileSync(
      mPath,
      'import { c } from "./c.hoo"\nfn f(n:Nat)->Nat{ match n{case Zero=>c(),case Succ(k)=>f(k)} }',
    );
    const load = (v: string) => {
      const overrides = new Map([
        [cPath, `fn c()->Nat{${v}}`],
        [mPath, fs.readFileSync(mPath, "utf8")],
      ]);
      return loadHooModule(mPath, { sourceOverrides: overrides }).runtimeExports;
    };
    const A = load("0n") as any;
    const B = load("1n") as any;
    assert.equal(A.f(0n), 0n);
    assert.equal(B.f(0n), 1n);
    assert.throws(() =>
      hoo({ A, B }, `law lie(n:Nat):A.f(n) === B.f(n){refl}\nlaw boom():0n === 1n{lie(0n)}`),
    );
  } finally {
    fs.rmSync(revDir, { recursive: true, force: true });
  }
  // #5 public proof results do not bypass returned-lambda preconditions
  const M5 = hoo(`fn t()->0n===0n{refl}\nfn g()->false->Nat{p=>1n}`);
  assert.throws(() => (M5.g() as unknown as (x: unknown) => bigint)(M5.t()));
  // #6 erased constructor type indices constrain payloads
  const M6 = hoo(`
    inductive Pack(T:Type):Type(1){ Box{A:Type}(v:A):Pack(A) }
    fn get(x:Pack(Nat),p:true)->Nat{ match x{case Box(a,v)=>v} }
  `);
  assert.equal(M6.get.try((M6.Pack.Box as unknown as (v: unknown) => unknown)(false) as never), null);
  assert.equal(M6.get.try(M6.Pack.Box(-1n)), null);
  assert.equal(M6.get.try(M6.Pack.Box(3n)), 3n);
  // #7 callback-dependent argument types fail closed
  const M7 = hoo(`
    fn f(g:Nat->Bool,x:if g(0n){Nat}else{Bool},p:true)
      ->if g(0n){Nat}else{Bool}{x}
  `);
  assert.equal(M7.f.try(() => true, false), null);
  assert.equal(M7.f.try(() => true, 1n), 1n);
  // #8 dependent records keep discriminator during validation
  const M8 = hoo(`
    type R={b:Bool,x:if b{Nat}else{Bool}}
    fn f(r:R,y:if r.b{Nat}else{Bool})->if r.b{Nat}else{Bool}{y}
  `);
  assert.throws(() => M8.f({ b: true, x: 1n }, false as unknown as bigint));
  assert.equal(M8.f({ b: true, x: 1n }, 2n), 2n);
  // #9 callback memoization revalidates mutated arguments
  const M9 = hoo(`type R={x:Nat} fn f(g:R->Nat)->R->Nat{g}`);
  const get9 = M9.f((r) => r.x);
  const r9 = { x: 1n };
  assert.equal(get9(r9), 1n);
  r9.x = 4n;
  assert.equal(get9(r9), 4n);
  r9.x = -1n;
  assert.throws(() => get9(r9));
  // #24 generic equality compares symbols and extra built-in properties
  const M24 = hoo(`fn f{A:Type}(x:A,y:A,p:x === y)->Nat{1n}`);
  const sym = Symbol("k");
  assert.equal(M24.f.try({ [sym]: 1 }, { [sym]: 2 }), null);
  assert.equal(M24.f.try({ [sym]: 1 }, { [sym]: 1 }), 1n);
  const d1 = Object.assign(new Date(0), { a: 1 });
  const d2 = Object.assign(new Date(0), { a: 2 });
  assert.equal(M24.f.try(d1, d2), null);
  // #25 implicit Unit constructor fields are present with value undefined
  const M25 = hoo(`
    inductive I:Type{Mk{u:Unit}}
    fn f(x:I)->Unit{match x{case Mk(u)=>u}}
  `);
  assert.equal(M25.f((M25.I.Mk as unknown as (u: unknown) => unknown)(undefined) as never), undefined);
  // #26 match-based equality predicates are decidable
  const M26 = hoo(`
    fn f(x:Nat,p:match x{
      case Zero=>0n === 0n,
      case Succ(k)=>1n === 0n
    })->Nat{x}
  `);
  assert.equal(M26.f.try(0n), 0n);
  assert.equal(M26.f.try(1n), null);
  // #21 shadowed nullary global does not make local calls valid
  assert.throws(() => hoo(`fn f()->Nat{1n}\nfn g(f:Nat)->Nat{f()}`));
  // #22 Type(...) validates universe parameter names before normalizing
  assert.throws(() => hoo(`type F=Type(imax(oops,0))`), /Unbound universe level parameter 'oops'/);
  // #23 Prop elimination respects shadowing and proof-producing branches
  hoo(`
    inductive W(A:Type)(x:A):Prop{Mk{k:A}:W(A,k)}
    law t(w:W(Nat,2n)):true { match w{case Mk(k)=>let k=1n;let y=k;refl} }
  `);
  assert.throws(() =>
    hoo(`
      inductive W(A:Type)(x:A):Prop{Mk{k:A}:W(A,k)}
      fn f()->Nat{ let p:W(Nat,2n)=W.Mk; match p{case Mk(k)=>k} }
    `),
  );
});

test("Round 6 #4, #6, #10, #11, #27, #29–#33: Go codegen and package integration", () => {
  // #4 imported proofs resolve declaration identity, not shadowing local name
  const A4 = hoo(`fn ok(n:Nat)->Bool{ match n{case Zero=>false,case Succ(k)=>ok(k)} }\ntype Allowed(n:Nat)=ok(n)`);
  const M4 = hoo({ A: A4 }, `fn ok(n:Nat)->Bool{true}\nfn f(n:Nat,p:A.Allowed(n))->Nat{n}`);
  assert.equal((M4.f as unknown as { readonly try: (n: bigint) => bigint | null }).try(1n), null);
  const go4 = generateGoFromPrograms([extractOwlMeta(M4)!.checked], { packageName: "p", fileSlug: "m4" });
  assert.match(go4, /func F\([\s\S]*Ok_1\(n\)/);
  assert.match(go4, /func CheckF\([\s\S]*Ok_1\(n\)/);
  // #6 Go guard rejects wrong payload type instead of panicking in match
  const M6 = hoo(`
    inductive Pack(T:Type):Type(1){ Box{A:Type}(v:A):Pack(A) }
    fn get(x:Pack(Nat),p:true)->Nat{ match x{case Box(a,v)=>v} }
  `);
  const go6 = generateGoFromPrograms([extractOwlMeta(M6)!.checked], { packageName: "p", fileSlug: "m6" });
  assert.match(go6, /func CheckGet[\s\S]*any\(v\.V\)\.\(uint64\)/);
  // #10 dependent arithmetic narrows any before uint64 helper
  const M10 = hoo(`fn f(b:Bool,x:if b{Nat}else{Bool})->Nat{ if b{x+1n}else{0n} }`);
  const go10 = generateGoFromPrograms([extractOwlMeta(M10)!.checked], { packageName: "p", fileSlug: "m10" });
  assert.match(go10, /_owlNatAdd_m10\(any\(x\)\.\(uint64\), uint64\(1\)\)/);
  // #27 conditional equality proposition gets Check/Try helpers
  const M27 = hoo(`fn f(b:Bool,p:if b{0n === 0n}else{1n === 0n})->Nat{1n}`);
  const go27 = generateGoFromPrograms([extractOwlMeta(M27)!.checked], { packageName: "p", fileSlug: "m27" });
  assert.match(go27, /func CheckF/);
  assert.match(go27, /func TryF/);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r6-go-"));
  try {
    // #11 platform-specific inline output keeps Go's platform suffix before .gen.go
    const linuxGo = path.join(tmpDir, "tags_linux.go");
    fs.writeFileSync(linuxGo, 'package p\nvar _ = hooInline(`fn linux()->Nat{1n}`)\n');
    assert.equal(path.basename(getHooGoOutPath(linuxGo)), "tags_inline_hoo_linux.gen.go");

    // #33 legal predeclared Go package names are preserved
    const minGo = path.join(tmpDir, "min.go");
    fs.writeFileSync(minGo, 'package min\nvar _ = hooInline(`fn f()->Nat{1n}`)\n');
    const minRes = compileGoInlineFileToGo(minGo);
    assert.equal(minRes.packageName, "min");
    assert.match(minRes.goCode, /^package min$/m);

    // #29 platform-specific custom implementation does not suppress shared-platform stub
    const dir29 = path.join(tmpDir, "d29");
    fs.mkdirSync(dir29);
    fs.writeFileSync(path.join(dir29, "common.go"), 'package p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n');
    fs.writeFileSync(path.join(dir29, "impl_linux.go"), "package p\nfunc hooInline(s string) struct{} { return struct{}{} }\n");
    const res29 = compileGoInlineFileToGo(path.join(dir29, "common.go"));
    assert.equal(res29.needsInlineStub, true);
    assert.match(res29.inlineStubCode ?? "", /\/\/go:build !linux/);

    // #30 production stub needed by same-package test is retained by partial casts
    const dir30 = path.join(tmpDir, "d30");
    fs.mkdirSync(dir30);
    fs.writeFileSync(path.join(dir30, "main.go"), "package p\n");
    fs.writeFileSync(path.join(dir30, "example_test.go"), 'package p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n');
    assert.equal(isHooInlineStubNeeded(dir30, "p"), true);
    fs.writeFileSync(
      path.join(dir30, "hoo_inline.gen.go"),
      "// Code generated by Owl (hoo -> go). DO NOT EDIT.\n\npackage p\n\nfunc hooInline(string) struct{} { return struct{}{} }\n",
    );
    const cli30 = spawnSync(process.execPath, [path.resolve("src/cli.mts"), "cast", "--go", "--check", "main.go"], {
      cwd: dir30,
      encoding: "utf8",
    });
    assert.equal(cli30.status, 0, cli30.stderr + cli30.stdout);

    // #31 package-level multi-name and grouped type declarations are reserved
    const dir31 = path.join(tmpDir, "d31");
    fs.mkdirSync(dir31);
    fs.writeFileSync(
      path.join(dir31, "a.go"),
      'package p\nvar First, F int\ntype (\n G int\n H int\n)\nvar _ = hooInline(`fn f()->Nat{1n}`)\n',
    );
    const res31 = compileGoInlineFileToGo(path.join(dir31, "a.go"));
    assert.match(res31.goCode, /func F_1\(\) uint64/);

    // #32 generated imports avoid existing package declarations
    const dir32 = path.join(tmpDir, "d32");
    fs.mkdirSync(dir32);
    fs.writeFileSync(
      path.join(dir32, "a.go"),
      'package p\nvar bits = 0\nvar _ = hooInline(`fn f(n:Nat)->Nat{n+1n}`)\n',
    );
    const res32 = compileGoInlineFileToGo(path.join(dir32, "a.go"));
    assert.match(res32.goCode, /import bits_owl "math\/bits"/);
    assert.match(res32.goCode, /bits_owl\.Add64/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 6 #12, #34–#37: TypeScript declarations and inline inference", () => {
  const src12 = `fn f{n:Nat}(x:Nat)->Nat{\n  match x{case Zero=>0n,case Succ(n)=>n}\n}`;
  const src34 = `inductive W(A:Type):Type{N:W(Nat),B:W(Bool)}\nfn f{A:Type}(w:W(A))->W(A){w}`;
  const src35 = `inductive Pack(T:Type):Type(1){Box{A:Type}(v:A):Pack(A)}\nfn get(p:Pack(Nat))->Nat{1n}`;
  const src36 = `type __owlMeta=Nat\nfn f(x:__owlMeta)->Nat{x}`;
  const M34 = hoo(src34);
  const M35 = hoo(src35);
  const M36 = hoo(src36);
  const dts34 = generateHooDts(extractOwlMeta(M34)!, "m34.hoo");
  const dts35 = generateHooDts(extractOwlMeta(M35)!, "m35.hoo");
  const dts36 = generateHooDts(extractOwlMeta(M36)!, "m36.hoo");
  typecheckVirtualFiles({
    "m34.hoo": src34,
    "m34.d.hoo.ts": dts34,
    "m35.hoo": src35,
    "m35.d.hoo.ts": dts35,
    "m36.hoo": src36,
    "m36.d.hoo.ts": dts36,
    "consumer.ts": [
      `import { hoo, OWL_TYPE_MAP, type InferTypes } from "@owl-lang/owl";`,
      `import D34 from "./m34.hoo";`,
      `import D35 from "./m35.hoo";`,
      `import D36 from "./m36.hoo";`,
      `const M12 = hoo(${JSON.stringify(src12)});`,
      `M12.f(1n);`,
      `// @ts-expect-error shadowed implicit parameter is not promoted`,
      `M12.f(9n, 3n);`,
      `const M34 = hoo(${JSON.stringify(src34)});`,
      `M34.f(M34.W.N); M34.f(M34.W.B); D34.f(D34.W.N); D34.f(D34.W.B);`,
      `const M35 = hoo(${JSON.stringify(src35)});`,
      `const x35: bigint = M35.get(M35.Pack.Box(2n)); void x35;`,
      `const y35: bigint = D35.get(D35.Pack.Box(2n)); void y35;`,
      `// @ts-expect-error wrong payload type`,
      `M35.get(M35.Pack.Box(true));`,
      `// @ts-expect-error wrong payload type`,
      `D35.get(D35.Pack.Box(true));`,
      `const v36: bigint = D36.f(1n); void v36;`,
      `const M37 = hoo(${JSON.stringify(`type R={x:Nat}\nfn get(r:R)->Nat{r.x}`)});`,
      `// @ts-expect-error phantom type map is not accessible runtime data`,
      `const badInline = M37[OWL_TYPE_MAP].R.x; void badInline;`,
      `// @ts-expect-error phantom type map is not accessible runtime data`,
      `const badDts = D36[OWL_TYPE_MAP].__owlMeta; void badDts;`,
      `type R37 = InferTypes<typeof M37>["R"];`,
      `const ok37: R37 = { x: 1n }; void ok37;`,
    ].join("\n"),
  });
});

test("Round 6 #13–#20, #28, #38–#39: CLI verification regions and imports", () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r6-cli-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    fs.writeFileSync(path.join(tmpDir, "meta.hoo"), "fn f(x:Nat)->Nat{x}\n");
    const cli = path.resolve("src/cli.mts");
    const runCheck = (name: string, content: string) => {
      const f = path.join(tmpDir, name);
      fs.writeFileSync(f, content);
      return spawnSync(process.execPath, [cli, "check", f], { cwd: tmpDir, encoding: "utf8" });
    };
    const pre = `const A=hoo("fn f()->Nat{1n}")\nconst B=hoo("fn f()->Nat{2n}")\n`;
    const failing: Record<string, string> = {
      "typed-arrow.ts": `${pre}const test=(A:typeof B):void=>{ hoo({A},"law t():A.f() === 1n{refl}") }\ntest(B)`,
      "method.ts": `${pre}const o={test(A){ hoo({A},"law t():A.f() === 1n{refl}") }};o.test(B)`,
      "loop.ts": `${pre}for(const A of [B]){ hoo({A},"law t():A.f() === 1n{refl}") }`,
      "default-param.ts": `${pre}function test(A,x=hoo({A},"law t():A.f() === 1n{refl}")){}\ntest(B)`,
      "closure.ts": `${pre}let C=A\nfunction test(){ hoo({C},"law t():C.f() === 1n{refl}") }\nC=B\ntest()`,
      "short-circuit.ts": `${pre}let C=B\nfalse && (C=A)\nhoo({C},"law t():C.f() === 1n{refl}")`,
      "property-assign.ts": `${pre}let C=B\nconst o={C:B}\no . C=A\nhoo({C},"law t():C.f() === 1n{refl}")`,
      "asi.ts": `const flag=true\nhoo("law t():false{refl}")`,
      "paren-arg-comma.ts": `hoo(("law t():false{refl}"),)`,
      "paren-callee.ts": `(hoo)("law t():false{refl}")`,
    };
    for (const [name, content] of Object.entries(failing)) {
      const res = runCheck(name, content);
      assert.notEqual(res.status, 0, `${name} should fail verification/checking`);
    }
    // #18 Go defer prefix is recognized
    assert.equal(
      extractHooRegions("package p\ndefer hooInline(`fn f()->Nat{1n}`)", { language: "go" }).length,
      1,
    );
    assert.equal(
      runCheck("default-import-after.ts", `hoo({A},"law t():A.f(2n) === 2n{refl}")\nimport A from "./meta.hoo"\n`).status,
      0,
    );
    assert.equal(
      runCheck("named-default-import.ts", `import { default as A } from "./meta.hoo"\nhoo({A},"law t():A.f(2n) === 2n{refl}")`).status,
      0,
    );
    assert.equal(
      runCheck("paren-binding.ts", `const A=(hoo("fn f()->Nat{1n}"))\nhoo({A},"law t():A.f() === 1n{refl}")`).status,
      0,
    );
    // #28 Go interpreted hexadecimal/octal escapes decode UTF-8 bytes
    const utfGo = path.join(tmpDir, "utf8.go");
    fs.writeFileSync(utfGo, 'package p\nvar _ = hooInline("fn s()->String{\\"\\xc3\\xa9\\"}")\n');
    const utfRes = compileGoInlineFileToGo(utfGo);
    assert.match(utfRes.goCode, /"é"/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
