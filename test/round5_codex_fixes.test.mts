import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import {
  generateGoFromPrograms,
  generateHooDts,
  hoo,
  inspectHoo,
  loadHooModule,
} from "../src/index.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";
import { extractOwlMeta } from "../src/module.mts";

function typecheckVirtualFiles(files: Record<string, string>): void {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r5-ts7-"));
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

test("Round 5 #1–#4, #29–#33, #41: checker soundness, refinement, and parser fixes", () => {
  // #1 specialized record fields are not disjoint from equivalent record types
  assert.throws(() =>
    hoo(`
      type R@{u}(A:Sort(u))={n:Nat,p:A}
      type S={n:Nat,p:0n === 0n}
      inductive W(T:Type):Type{Mk:W(S)}
      law bad(w:W(R@{0}(0n === 0n))):false {match w{}}
      law boom():false{bad(W.Mk)}
    `),
  );
  // #2 cached module reloads get a new revision identity
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r5-rev-"));
  try {
    const p = path.join(tmpDir, "m.hoo");
    fs.writeFileSync(p, "fn f(n:Nat)->Nat{match n{case Zero=>0n,case Succ(k)=>f(k)}}");
    const A = loadHooModule(p).runtimeExports;
    fs.writeFileSync(p, "fn f(n:Nat)->Nat{match n{case Zero=>1n,case Succ(k)=>f(k)}}");
    fs.utimesSync(p, new Date(), new Date(Date.now() + 2000));
    const B = loadHooModule(p).runtimeExports;
    assert.throws(() =>
      hoo({ A, B }, `law lie(n:Nat):A.f(n) === B.f(n){refl}\nlaw boom():0n === 1n{lie(0n)}`),
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
  // #3 generic singleton Prop cannot leak erased implicit runtime data into a data result
  assert.throws(() =>
    hoo(`
      inductive W(A:Type)(x:A):Prop{Mk{k:A}:W(A,k)}
      fn f()->Nat{ let p:W(Nat,2n)=W.Mk; match p{case Mk(k)=>k} }
      law ok():f() === 2n{refl}
    `),
  );
  // #4 nested generic enum payloads are checked for decidable equality
  assert.throws(() =>
    hoo(`
      inductive Box(A:Type){Mk(x:A)}
      fn f(a:Box(Box(Nat->Nat)))->Bool{a == a}
      law ok(a:Box(Box(Nat->Nat))):f(a){refl}
    `),
  );
  // #29 qualified imported functions are not local recursive calls
  const A29 = hoo(`fn f(x:Nat)->Nat{x}`);
  const M29 = hoo({ A: A29 }, `fn f(x:Nat)->Nat{A.f(x)}`);
  assert.equal(M29.f(3n), 3n);
  // #30 closed record result types infer regardless of branch order
  const M30 = hoo(`
    enum E{A,B(n:Nat)}
    fn f(e:E)->Nat{ let r=match e{ case B(n)=>({x:n}), case A=>({x:0n}) }; r.x }
  `);
  assert.equal(M30.f(M30.E.B(4n)), 4n);
  assert.equal(M30.f(M30.E.A), 0n);
  // #31 escaping Nat match result type reports a source-level type error
  assert.throws(
    () =>
      inspectHoo(`
        law f(n:Nat):n === n{refl}
        law g(n:Nat):true{
          let p=match n{ case Succ(k)=>f(k), case Zero=>f(0n) };
          refl
        }
      `),
    /escapes a branch-local binder/,
  );
  // #32 index refinement does not depend on unrelated parameter count
  const M32 = hoo(`
    inductive I(n:Nat):Type{Mk(k:Nat):I(k+3n)}
    law t(n:Nat,i:I(n+3n)): (match i{case Mk(k)=>k}) === n { match i{case Mk(k)=>refl} }
  `);
  assert.equal(typeof M32, "object");
  // #33 nullary functions returning functions apply correctly; repeated empty call errors
  const M33 = hoo(`fn id()->Nat->Nat{x=>x}\nfn g()->Nat{id()(1n)}`);
  assert.equal(M33.g(), 1n);
  assert.throws(() => hoo(`fn f()->Nat{1n}\nfn g()->Nat{f()()}`));
  // #41 universe normalization preserves undeclared parameter names for validation
  assert.throws(() => inspectHoo(`type F=Sort(imax(oops,0))`), /Unbound universe level parameter/);
});

test("Round 5 #5–#10, #21–#27: Go codegen recursion, conversions, and package handling", () => {
  const go = (src: string, slug = "r5", pkg = "p"): string =>
    generateGoFromPrograms([inspectHoo(src)], { fileSlug: slug, packageName: pkg });

  // #6 nested generic enum record invariants are validated
  const go6 = go(
    `type Pos={n:Nat,p:n>0n}\ninductive Box(A:Type){Mk(x:A)}\nfn f(a:Box(Box(Pos)))->Nat{ match a{case Mk(b)=>match b{case Mk(v)=>v.n}} }`,
    "g6",
  );
  assert.match(go6, /case BoxMk\[Pos\]: _ = v; return \(v\.X\.N > uint64\(0\)\)/);
  // #7 recursive validator passes child index expectation separately
  const go7 = go(
    `inductive I(n:Nat):Type{ Z:I(0n), S{k:Nat}(x:I(k)):I(k+1n) }\nfn f(i:I(1n))->Nat{1n}\nfn g()->Nat{f(I.S(I.Z))}`,
    "g7",
  );
  assert.match(go7, /var _owlRec func\(I, _owlIdx0 uint64\) bool/);
  assert.match(go7, /_owlRec\(v\.X, v\.X\._owlTypeArg0\(\)\)/);
  assert.match(go7, /return _owlRec\(i, uint64\(1\)\)/);
  // #8 type alias dependent argument domains are unfolded and validated
  const go8 = go(
    `type Arg(b:Bool)=if b {Nat} else {Bool}\nfn f(b:Bool,x:Arg(b),p:true)->Nat{ if b{x}else{0n} }`,
    "g8",
  );
  assert.match(go8, /func CheckF\(b bool, x Arg\) \(FProof, bool\) \{\n\tif !\(func\(\) bool \{\nif b \{\n_owlDyn, _owlDynOk := any\(x\)\.\(uint64\)/);
  // #9 dependent constructor and record fields validate runtime payloads
  const go9 = go(
    `inductive W:Type{ Mk(b:Bool,x:if b {Nat} else {Bool}) }\nfn get(w:W)->Nat{ match w{case Mk(b,x)=>if b{x}else{0n}} }`,
    "g9",
  );
  assert.match(go9, /func NewWMk\(b bool, x any\) W \{[\s\S]*any\(x\)\.\(uint64\)[\s\S]*any\(x\)\.\(bool\)/);
  // #10 platform suffixes and build constraints are preserved on inline Go pellets
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r5-go-"));
  try {
    const cli = path.resolve("src/cli.mts");
    fs.writeFileSync(
      path.join(tmpDir, "a_linux.go"),
      '//go:build linux\n\npackage p\nvar _ = hooInline(`fn f()->Nat{2n}`)\n',
    );
    fs.writeFileSync(
      path.join(tmpDir, "a_windows.go"),
      '//go:build windows\n\npackage p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n',
    );
    const cast10 = spawnSync("node", [cli, "cast", "--go", "a_linux.go", "a_windows.go"], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(cast10.status, 0, cast10.stderr + cast10.stdout);
    const linuxOut = fs.readFileSync(path.join(tmpDir, "a_inline_hoo_linux.gen.go"), "utf8");
    const winOut = fs.readFileSync(path.join(tmpDir, "a_inline_hoo_windows.gen.go"), "utf8");
    assert.match(linuxOut, /\/\/go:build linux/);
    assert.match(winOut, /\/\/go:build windows/);

    // #21 nested recursive enums use separate typed validators
    const go21 = go(
      `inductive L(A:Type){Nil,Cons(x:A,xs:L(A))}\ninductive T:Type{Leaf,Node(xs:L(Nat),t:T)}\nfn f(t:T)->Nat{1n}`,
      "g21",
    );
    assert.match(go21, /var _owlRec func\(T\) bool/);
    assert.match(go21, /var _owlRec func\(L\[uint64\]\) bool/);

    // #22 casting a file without regions retains a stub needed by another file
    const dir22 = path.join(tmpDir, "d22");
    fs.mkdirSync(dir22, { recursive: true });
    fs.writeFileSync(path.join(dir22, "a.go"), 'package p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n');
    fs.writeFileSync(path.join(dir22, "b.go"), "package p\n");
    assert.equal(
      spawnSync("node", [cli, "cast", "--go", "a.go", "b.go"], { cwd: dir22, encoding: "utf8" }).status,
      0,
    );
    assert.ok(fs.existsSync(path.join(dir22, "hoo_inline.gen.go")));
    assert.equal(
      spawnSync("node", [cli, "cast", "--go", "b.go"], { cwd: dir22, encoding: "utf8" }).status,
      0,
    );
    assert.ok(fs.existsSync(path.join(dir22, "hoo_inline.gen.go")));

    // #23 test-only custom declaration conflicts with production stub and is diagnosed
    const dir23 = path.join(tmpDir, "d23");
    fs.mkdirSync(dir23, { recursive: true });
    fs.writeFileSync(path.join(dir23, "a.go"), 'package p\nvar _ = hooInline(`fn f()->Nat{1n}`)\n');
    fs.writeFileSync(path.join(dir23, "a_test.go"), "package p\nfunc hooInline(s string) string { return s }\n");
    const conflict23 = spawnSync("node", [cli, "cast", "--go", "a.go"], { cwd: dir23, encoding: "utf8" });
    assert.notEqual(conflict23.status, 0);
    assert.match(conflict23.stderr, /test files define hooInline/);
    assert.equal(fs.existsSync(path.join(dir23, "hoo_inline.gen.go")), false);

    // #24 generic and grouped Go declarations reserve generated names
    const dir24 = path.join(tmpDir, "d24");
    fs.mkdirSync(dir24, { recursive: true });
    fs.writeFileSync(
      path.join(dir24, "w.go"),
      'package p\nvar _ = hooInline(`fn x()->Nat{1n}`)\nfunc X[T any](t T) T { return t }\nvar ( Y = 1 )\n',
    );
    assert.equal(
      spawnSync("node", [cli, "cast", "--go", "w.go"], { cwd: dir24, encoding: "utf8" }).status,
      0,
    );
    assert.match(fs.readFileSync(path.join(dir24, "w_inline_hoo.gen.go"), "utf8"), /func X_1\(\) uint64/);

    // #28 Go interpreted strings are analyzed after escape decoding
    const dir28 = path.join(tmpDir, "d28");
    fs.mkdirSync(dir28, { recursive: true });
    fs.writeFileSync(
      path.join(dir28, "w.go"),
      'package p\nvar _ = hooInline("fn f()->Nat{1n}\\nfn g()->Nat{2n}")\n',
    );
    assert.equal(
      spawnSync("node", [cli, "cast", "--go", "w.go"], { cwd: dir28, encoding: "utf8" }).status,
      0,
    );
    const w28 = fs.readFileSync(path.join(dir28, "w_inline_hoo.gen.go"), "utf8");
    assert.match(w28, /func F\(\) uint64/);
    assert.match(w28, /func G\(\) uint64/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  // #25 composite literal conditions are parenthesized
  const go25 = go(`type R={b:Bool}\nfn f(b:Bool)->Nat{if {b:b}.b {1n}else{0n}}`, "g25");
  assert.match(go25, /if \(R\{B: b\}\.B\) \{/);
  // #26 generated arithmetic helper names are reserved from parameters
  const go26 = go(`fn f(_owlNatAdd_m:Nat)->Nat{_owlNatAdd_m+1n}`, "m");
  assert.match(go26, /func F\(v__owlNatAdd_m uint64\) uint64 \{\n\treturn _owlNatAdd_m\(v__owlNatAdd_m, uint64\(1\)\)/);
  // #27 dependent Unit branch validates struct{} successfully
  const go27 = go(
    `fn f(b:Bool,x:if b {Unit} else {Nat})->Nat{ if b{0n}else{x} }\nfn g()->Nat{f(true,())}`,
    "g27",
  );
  assert.match(go27, /any\(x\)\.\(struct\{\}\)/);
  assert.match(go27, /return F\(true, struct\{\}\{}\)/);
});

test("Round 5 #11–#13, #34, #35, #42: JavaScript runtime behavior", () => {
  // #11 returned lambdas resolve captured record and Int values
  const M11 = hoo(`type R={b:Bool}\nfn f(r:R)->(if r.b {Nat} else {Bool})-> if r.b {Nat} else {Bool}{x=>x}`);
  assert.throws(() => M11.f({ b: true })(false as unknown as bigint));
  assert.equal(M11.f({ b: true })(3n), 3n);
  const M11i = hoo(`fn f(x:Int)->(if x > 0 {Nat} else {Bool})-> if x > 0 {Nat} else {Bool}{y=>y}`);
  const f11i = M11i.f as unknown as (x: bigint) => (y: unknown) => unknown;
  assert.throws(() => f11i(5n)(false));
  assert.equal(f11i(5n)(2n), 2n);
  assert.equal(f11i(-5n)(true), true);
  // #12 host callback input domains are validated
  const M12 = hoo(`fn f(g:Nat->Nat)->Nat->Nat{g}`);
  assert.throws(() => M12.f((n) => n + 1n)(-1n as unknown as bigint));
  assert.equal(M12.f((n) => n + 1n)(2n), 3n);
  // #13 arrays compare and clone named enumerable properties
  const M13 = hoo(`fn f{A:Type}(x:A,y:A,p:x === y)->Nat{1n}`);
  const a13 = Object.assign([1], { x: 1 });
  const b13 = Object.assign([1], { x: 2 });
  assert.equal(M13.f.try(a13, b13), null);
  assert.equal(M13.f.try(a13, Object.assign([1], { x: 1 })), 1n);
  // #34 .try helpers ignore extra host callback arguments
  const M34 = hoo(`fn f(n:Nat,p:n>0n)->Nat{n}`);
  assert.deepEqual([1n].map(M34.f.try), [1n]);
  const M34g = hoo(`inductive W(n:Nat){Mk(p:n>0n)}`);
  assert.deepEqual([1n].map(M34g.W.Mk.try), [{ tag: "Mk" }]);
  // #35 conditional equality propositions are decidable at runtime
  const M35 = hoo(`fn f(b:Bool,p:if b {0n === 0n} else {1n === 0n})->Nat{1n}`);
  assert.equal(M35.f.try(true), 1n);
  assert.equal(M35.f.try(false), null);
  // #42 boxed strings clone without redefining indexed properties
  const M42 = hoo(`fn id{A:Type}(x:A,p:true)->A{x}`);
  const boxed = M42.id.try(new String("x")) as unknown as String;
  assert.equal(boxed.valueOf(), "x");
});

test("Round 5 #14–#18, #22–#24, #40: CLI dependency flow and source regions", () => {
  assert.equal(extractHooRegions("function f(){return hoo(`law t():false{refl}`)}").length, 1);
  assert.equal(extractHooRegions('hoo({}, ("law t():false{refl}"))').length, 1);
  assert.equal(extractHooRegions("hoo((`law t():false{refl}`));").length, 1);
  assert.equal(extractHooRegions("hoo?.(`law t():false{refl}`);").length, 1);
  assert.equal(extractHooRegions("const o={hoo(){}};\no . hoo(`law t():false{refl}`);").length, 0);
  assert.equal(
    extractHooRegions('package p\nvar _ = hooInline("fn f()->Nat{1n}\\nfn g()->Nat{2n}")', { language: "go" })[0]?.cookedCode,
    "fn f()->Nat{1n}\nfn g()->Nat{2n}",
  );
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-r5-cli-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "package.json"), JSON.stringify({ type: "module" }));
    const cli = path.resolve("src/cli.mts");
    const checkFile = (name: string, content: string) => {
      const f = path.join(tmpDir, name);
      fs.writeFileSync(f, content);
      return spawnSync("node", [cli, "check", f], { encoding: "utf8" });
    };
    const failing: Record<string, string> = {
      "return.ts": 'function f(){return hoo("law t():false{refl}")}\nf()',
      "paren-arg.ts": 'hoo({}, ("law t():false{refl}"))',
      "default-param.ts": 'function f(x=hoo("law t():false{refl}")){}\nf()',
      "default-destructure.ts": 'const {x=hoo("law t():false{refl}")}={}',
      "arrow-shadow.ts": 'const A=hoo("fn f()->Nat{1n}")\nconst B=hoo("fn f()->Nat{2n}")\nconst g=(A)=>hoo({A},"law t():A.f() === 1n{refl}")\ng(B)',
      "catch-shadow.ts": 'const A=hoo("fn f()->Nat{1n}")\nconst B=hoo("fn f()->Nat{2n}")\ntry{}catch(A){hoo({A},"law t():A.f() === 1n{refl}")}',
      "unbraced-if.ts": 'const A=hoo("fn f()->Nat{1n}")\nconst B=hoo("fn f()->Nat{2n}")\nlet C=A\nif(false) C=B;\nhoo({C},"law t():C.f() === 2n{refl}")',
      "function-assign.ts": 'const A=hoo("fn f()->Nat{1n}")\nconst B=hoo("fn f()->Nat{2n}")\nlet C=A\nfunction g(){C=B}\nhoo({C},"law t():C.f() === 2n{refl}")',
    };
    for (const [name, content] of Object.entries(failing)) {
      assert.notEqual(checkFile(name, content).status, 0, `${name} should be rejected`);
    }
    // #40 percent-decoded relative .hoo import resolves like ESM
    fs.writeFileSync(path.join(tmpDir, "a b.hoo"), "fn f()->Nat{1n}\n");
    assert.equal(
      checkFile("pct.ts", 'import X from "./a%20b.hoo"\nhoo({X},"law t():X.f() === 1n{refl}")').status,
      0,
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Round 5 #19, #20, #36–#39, #43: TypeScript declarations and inline inference", () => {
  const src19 = `inductive P(A:Type,B:Type):Type{K:P(Nat,Bool)}\nfn f(p:P(Nat,Nat))->Nat{1n}`;
  const src36 = `fn OWL_TYPE_MAP()->Nat{1n}`;
  const dts19 = generateHooDts(extractOwlMeta(hoo(src19))!, "m19.hoo");
  const dts36 = generateHooDts(extractOwlMeta(hoo(src36))!, "m36.hoo");
  typecheckVirtualFiles({
    "m19.hoo": "",
    "m19.d.hoo.ts": dts19,
    "m36.hoo": "",
    "m36.d.hoo.ts": dts36,
    "consumer.ts": [
      `import { hoo } from "@owl-lang/owl";`,
      `import D19 from "./m19.hoo";`,
      `import D36 from "./m36.hoo";`,
      `// @ts-expect-error second GADT index Bool does not match Nat`,
      `D19.f(D19.P.K);`,
      `const v36: bigint = D36.OWL_TYPE_MAP(); void v36;`,
      // #20 recursive enum payload types in inline inference
      `const M20 = hoo(${JSON.stringify(`inductive L(A:Type){Nil,Cons(x:A,xs:L(A))}\nfn f(a:L(Nat))->Nat{1n}`)});`,
      `const xs20 = M20.L.Cons(1n, M20.L.Cons(2n, M20.L.Nil));`,
      `M20.f(xs20);`,
      `// @ts-expect-error mixed list element type`,
      `M20.f(M20.L.Cons(1n, M20.L.Cons(true, M20.L.Nil)));`,
      // #37 boolean record-field preconditions
      `const M37 = hoo(${JSON.stringify(`type R={b:Bool}\nfn f(r:R,p:r.b)->Nat{1n}`)});`,
      `const v37: bigint | null = M37.f.try({ b: true }); void v37;`,
      `// @ts-expect-error boolean is not an opaque proof token`,
      `M37.f({ b: true }, false);`,
      // #38 shadowing let initializer still uses the implicit parameter
      `const M38 = hoo(${JSON.stringify(`fn f{n:Nat}(x:Nat)->Nat{let n=n+x;n}`)});`,
      `const v38: bigint = M38.f(2n, 3n); void v38;`,
      // #39 apostrophe in comment does not hide declarations
      `const M39 = hoo(${JSON.stringify("// don't forget\nfn f()->Nat{1n}")});`,
      `const v39: bigint = M39.f(); void v39;`,
      // #43 more than four generic parameters
      `const M43 = hoo(${JSON.stringify(`fn f{A:Type,B:Type,C:Type,D:Type,E:Type}(a:A,b:B,c:C,d:D,e:E)->C{c}`)});`,
      `const v43: bigint = M43.f(1n, 1n, 1n, 1n, 1n); void v43;`,
    ].join("\n"),
  });
});
