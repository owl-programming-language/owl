import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import {
  OwlError,
  compileGoInlineFileToGo,
  compileHooFileToGo,
  generateGoFromPrograms,
  generateHooDts,
  hoo,
  inspectHoo,
  loadHooModule,
} from "../src/index.mts";

function assertOwlFails(label: string, fn: () => unknown): void {
  assert.throws(fn, (err: unknown) => err instanceof OwlError, `Expected OwlError for: ${label}`);
}

test("Issue #1 P0-1: match explicit return motive must be compatible with outer expected type", () => {
  assertOwlFails("fn match return Bool against expected Nat", () =>
    inspectHoo(`
      inductive Switch { On, Off }
      fn count(s: Switch) -> Nat {
        match s as x return Bool {
          case On => true,
          case Off => false,
        }
      }
    `),
  );

  assertOwlFails("law match return 0n===0n against goal 1n===2n", () =>
    inspectHoo(`
      inductive Switch { On, Off }
      law bad(s: Switch) : 1n === 2n {
        match s as x return 0n === 0n {
          case On => refl,
          case Off => refl,
        }
      }
    `),
  );

  assert.doesNotThrow(() =>
    inspectHoo(`
      inductive Flag { T, F }
      fn chooseTy(f: Flag) -> Type {
        match f {
          case T => Nat,
          case F => Bool,
        }
      }
      fn mkVal(f: Flag) -> chooseTy(f) {
        match f as x return chooseTy(x) {
          case T => 42n,
          case F => true,
        }
      }
    `),
  );
});

test("Issue #1 P0-2 & Extra P0: absurd, injection, Prop-indexed GADT, and rewrite respect proof irrelevance", () => {
  assertOwlFails("absurd on 2-variant Prop equality", () =>
    inspectHoo(`
      inductive TwoP : Prop { P1, P2 }
      law eqP() : TwoP.P1 === TwoP.P2 { refl }
      law bad() : 0n === 1n { absurd(eqP()) }
    `),
  );

  assertOwlFails("injection on Nat-carrying Prop equality", () =>
    inspectHoo(`
      inductive HideNat : Prop { Mk(n: Nat) }
      law eqH() : HideNat.Mk(0n) === HideNat.Mk(1n) { refl }
      law bad() : 0n === 1n { injection(eqH(), 0) }
    `),
  );

  assertOwlFails("Prop-indexed GADT impossible empty match", () =>
    inspectHoo(`
      inductive TwoProp : Prop { P1, P2 }
      inductive G(p: TwoProp) : Type { MkG : G(TwoProp.P1) }
      fn boom(g: G(TwoProp.P2)) -> Nat { match g {} }
    `),
  );

  assertOwlFails("dependent injection when preceding fields are not convertible", () =>
    inspectHoo(`
      fn depTy(b: Bool) -> Type { if b { Nat } else { Bool } }
      inductive SigmaBool { Mk(b: Bool, val: depTy(b)) }
      law bad(h: SigmaBool.Mk(true, 0n) === SigmaBool.Mk(false, false)) : 0n === 0n {
        let h1 = injection(h, 1);
        refl
      }
    `),
  );

  assertOwlFails("rewrite into non-Prop Nat type leaking VProof", () =>
    inspectHoo(`
      fn sneakZero(h: 0n === 0n) -> Nat { rewrite h in 0n }
      fn sneakOne(h: 0n === 0n) -> Nat { rewrite h in 1n }
      law boom() : sneakZero(refl) === sneakOne(refl) { refl }
    `),
  );
});

test("Issue #1 P0-3 & Critical Soundness Bugs: mutual law termination, implicit universes, Hurkens, positivity", () => {
  assertOwlFails("mutual law swapping recursive parameters", () =>
    inspectHoo(`
      mutual {
        law bad(a: Nat, b: Nat) : a === 0n {
          match a {
            case 0n => refl,
            case Succ(k) => bad(a, k),
          }
        }
      }
    `),
  );

  assertOwlFails("implicit universe smuggling Type : Type", () =>
    inspectHoo(`
      fn idSmall{T: Type}(x: T) -> T { x }
      fn leak() -> Type { idSmall(Nat) }
    `),
  );

  assertOwlFails("guard bypass via let alias", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      fn bad(n: Nat) -> FalseP {
        let g = bad;
        g(n)
      }
    `),
  );

  assertOwlFails("Hurkens Type-in-Prop encoding attempt", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      type PSet(X: Type) = X -> Prop
      inductive U : Prop { MkU(f: (X: Prop) -> (PSet(PSet(X)) -> X) -> PSet(PSet(X))) }
    `),
  );

  assertOwlFails("positivity bypass via TypeAlias", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      type Neg(X: Type) = X -> FalseP
      inductive BadPos { Mk(f: Neg(BadPos)) }
    `),
  );

  assertOwlFails("singleton elimination carrying Nat data", () =>
    inspectHoo(`
      inductive SecretNat : Prop { Hide(n: Nat) }
      fn leak(s: SecretNat) -> Nat { match s { case Hide(n) => n } }
    `),
  );
});

test("Issue #1 P1-1..P1-6: checked math, cross-module enums, proof tamper, implicit indices, Prop erasure, Go generics", () => {
  // P1-1: Go checked arithmetic emits math/bits overflow panics
  const arithProg = inspectHoo(`
    fn addMul(a: Nat, b: Nat, c: Int, d: Int) -> Nat {
      let x = a * b + 1n;
      let y = (-c) + (c - d * 2);
      if y >= 0 { x } else { x }
    }
  `);
  const arithGo = generateGoFromPrograms([arithProg], { packageName: "arith", fileSlug: "arith_test" });
  assert.match(arithGo, /"math\/bits"/);
  assert.match(arithGo, /func _owlNatAdd_arith_test/);
  assert.match(arithGo, /func _owlNatMul_arith_test/);
  assert.match(arithGo, /func _owlIntAdd_arith_test/);
  assert.match(arithGo, /func _owlIntSub_arith_test/);
  assert.match(arithGo, /func _owlIntMul_arith_test/);
  assert.match(arithGo, /func _owlIntNeg_arith_test/);

  // P1-2: Cross-module same-named enums have distinct identities
  const ModA = hoo("enum Status { Open }");
  const ModB = hoo("enum Status { Closed }");
  assertOwlFails("cross-module Status mismatch", () =>
    hoo(
      { ModA, ModB },
      `
        fn acceptB(s: ModB.Status) -> Nat {
          match s { case Closed => 1n }
        }
        fn badCall() -> Nat { acceptB(ModA.Status.Open) }
      `,
    ),
  );

  // P1-3: Mutable input tamper after .check() fails in JS runtime guard
  const GuardMod = hoo(`
    type Box = { n: Nat }
    fn requirePos(b: Box, prf: b.n >= 1n) -> Nat { b.n }
  `);
  const payload = { n: 5n };
  const tok = GuardMod.requirePos.check(payload);
  assert.ok(tok !== null);
  payload.n = 0n;
  assert.throws(() => GuardMod.requirePos(payload, tok!), /Owl Runtime Guard/);

  // P1-4: Runtime-used implicit index preserved in JS and Go
  const VecLenMod = hoo(`
    inductive Vec(T: Type, n: Nat) : Type {
      VNil : Vec(T, 0n),
      VCons{m: Nat}(head: T, tail: Vec(T, m)) : Vec(T, m + 1n),
    }
    fn getLen{T: Type, n: Nat}(xs: Vec(T, n)) -> Nat { n }
  `);
  const xs = VecLenMod.Vec.VCons(10n, VecLenMod.Vec.VCons(20n, VecLenMod.Vec.VNil));
  assert.equal(VecLenMod.getLen(xs), 2n);

  const vecProg = inspectHoo(`
    inductive Vec(T: Type, n: Nat) : Type {
      VNil : Vec(T, 0n),
      VCons{m: Nat}(head: T, tail: Vec(T, m)) : Vec(T, m + 1n),
    }
    fn getLen{T: Type, n: Nat}(xs: Vec(T, n)) -> Nat { n }
  `);
  const vecGo = generateGoFromPrograms([vecProg], { packageName: "vecpkg", fileSlug: "vec_idx" });
  assert.match(vecGo, /_owlTypeArg0\(\) uint64/);
  assert.match(vecGo, /n := xs\._owlTypeArg0\(\)/);

  // P1-5: Passing law proof application as argument erases cleanly in JS and Go
  const LawArgMod = hoo(`
    fn idChecked(n: Nat, prf: n >= 0n) -> Nat { n }
    law natOk(n: Nat) : n >= 0n { by linear }
    fn callWithLaw(n: Nat) -> Nat { idChecked(n, natOk(n)) }
  `);
  assert.equal(LawArgMod.callWithLaw(9n), 9n);

  const lawArgProg = inspectHoo(`
    fn idChecked(n: Nat, prf: n >= 0n) -> Nat { n }
    law natOk(n: Nat) : n >= 0n { by linear }
    fn callWithLaw(n: Nat) -> Nat { idChecked(n, natOk(n)) }
  `);
  const lawArgGo = generateGoFromPrograms([lawArgProg], { packageName: "lawarg", fileSlug: "law_arg" });
  assert.match(lawArgGo, /func CallWithLaw\(n uint64\) uint64 \{\n\treturn _owl_idChecked\(n\)\n\}/);
});

test("Issue #1 P2-1..P2-4: zero-arg calls, .hoo/.go filename split, List .d.hoo.ts, and dependency cache invalidation", () => {
  // P2-1: Zero-arg function references compile as Go calls
  const zeroArgProg = inspectHoo(`
    fn one() -> Nat { 1n }
    fn two() -> Nat { one() + one() }
  `);
  const zeroArgGo = generateGoFromPrograms([zeroArgProg], { packageName: "zpkg", fileSlug: "zero_arg" });
  assert.match(zeroArgGo, /return _owlNatAdd_zero_arg\(One\(\), One\(\)\)/);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-audit-"));
  try {
    // P2-2: Coexisting rules.hoo and rules.go do not overwrite each other
    const rulesHoo = path.join(tmpDir, "rules.hoo");
    const rulesGo = path.join(tmpDir, "rules.go");
    fs.writeFileSync(rulesHoo, "//go:package rulespkg\nfn rulesOnly() -> Nat { 1n }\n", "utf8");
    fs.writeFileSync(rulesGo, 'package rulespkg\n\nvar _ = hooInline(`\nfn inlineOnly() -> Nat { 2n }\n`)\n', "utf8");
    const hRes = compileHooFileToGo(rulesHoo);
    const gRes = compileGoInlineFileToGo(rulesGo);
    assert.notEqual(hRes.outPath, gRes.outPath);
    assert.ok(hRes.outPath.endsWith("rules_hoo.gen.go"));
    assert.ok(gRes.outPath.endsWith("rules_inline_hoo.gen.go"));
    assert.match(hRes.goCode, /func RulesOnly\(\) uint64/);
    assert.match(gRes.goCode, /func InlineOnly\(\) uint64/);

    // P2-3: Cross-module List(Nat) -> List(Nat) generates valid .d.hoo.ts without unbound index
    const stdListRel = path.relative(tmpDir, path.resolve("std/list.hoo")).split(path.sep).join("/");
    const listConsumer = path.join(tmpDir, "use_list.hoo");
    fs.writeFileSync(
      listConsumer,
      `import { List } from "${stdListRel}";\nfn idList(xs: List(Nat)) -> List(Nat) { xs }\n`,
      "utf8",
    );
    const consumerMeta = loadHooModule(listConsumer);
    const dts = generateHooDts(consumerMeta, listConsumer);
    assert.match(dts, /type _OwlList<T0> = /);
    assert.match(dts, /export declare function idList\(xs: _OwlList<bigint>\): _OwlList<bigint>;/);

    // P2-4: Modifying child module invalidates cached parent module
    const childPath = path.join(tmpDir, "dep_val.hoo");
    const parentPath = path.join(tmpDir, "parent_val.hoo");
    fs.writeFileSync(childPath, "fn baseVal() -> Nat { 6n }\n", "utf8");
    fs.writeFileSync(parentPath, 'import { baseVal } from "./dep_val.hoo";\nfn readVal() -> Nat { baseVal() }\n', "utf8");

    const p1 = loadHooModule(parentPath);
    assert.equal((p1.runtimeExports.readVal as () => bigint)(), 6n);

    // Ensure distinct mtime on fast filesystems
    const nextTime = (fs.statSync(childPath).mtimeMs + 2000) / 1000;
    fs.writeFileSync(childPath, "fn baseVal() -> Nat { 7n }\n", "utf8");
    fs.utimesSync(childPath, nextTime, nextTime);

    const p2 = loadHooModule(parentPath);
    assert.equal((p2.runtimeExports.readVal as () => bigint)(), 7n);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
