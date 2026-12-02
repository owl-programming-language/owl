import assert from "node:assert/strict";
import test from "node:test";
import { hoo, inspectHoo, OwlError } from "../src/index.mts";

test("Step B: length-indexed Vec(T, n) with impossible VNil elimination and vappend", () => {
  const VecMod = hoo(`
    inductive Vec(T: Type, n: Nat) : Type {
      VNil : Vec(T, 0n),
      VCons{m: Nat}(head: T, tail: Vec(T, m)) : Vec(T, m + 1n),
    }

    fn addNat(a: Nat, b: Nat) -> Nat {
      match a {
        case 0n => b,
        case Succ(k) => addNat(k, b) + 1n,
      }
    }

    // VNil is automatically impossible when scrutinee has index (n + 1n)
    fn vhead{T: Type, n: Nat}(xs: Vec(T, n + 1n)) -> T {
      match xs {
        case VCons(h, _t) => h,
      }
    }

    fn vtail{T: Type, n: Nat}(xs: Vec(T, n + 1n)) -> Vec(T, n) {
      match xs {
        case VCons(_h, t) => t,
      }
    }

    fn vappend{T: Type, n: Nat, m: Nat}(xs: Vec(T, n), ys: Vec(T, m)) -> Vec(T, addNat(n, m)) {
      match xs {
        case VNil => ys,
        case VCons(h, t) => Vec.VCons(h, vappend(t, ys)),
      }
    }

    fn sampleHead() -> Nat {
      let xs = Vec.VCons(42n, Vec.VCons(99n, Vec.VNil));
      vhead(xs)
    }

    law sample_head_is_42() : sampleHead() === 42n {
      refl
    }

    law vhead_vcons{T: Type, n: Nat}(h: T, t: Vec(T, n)) : vhead(Vec.VCons(h, t)) === h {
      refl
    }
  `);

  assert.equal(VecMod.sampleHead(), 42n);
  const v1 = VecMod.Vec.VCons(10n, VecMod.Vec.VNil);
  const v2 = VecMod.Vec.VCons(20n, VecMod.Vec.VCons(30n, VecMod.Vec.VNil));
  assert.equal(VecMod.vhead(VecMod.vappend(v1, v2)), 10n);
});

test("Step B: GADT Expr(T) tagless typed evaluator with index refinement", () => {
  const ExprMod = hoo(`
    inductive Expr(T: Type) : Type {
      LitNat(n: Nat) : Expr(Nat),
      LitBool(b: Bool) : Expr(Bool),
      Add(left: Expr(Nat), right: Expr(Nat)) : Expr(Nat),
      IsZero(inner: Expr(Nat)) : Expr(Bool),
    }

    fn evalExpr{T: Type}(e: Expr(T)) -> T {
      match e {
        case LitNat(n) => n,
        case LitBool(b) => b,
        case Add(l, r) => evalExpr(l) + evalExpr(r),
        case IsZero(x) => evalExpr(x) == 0n,
      }
    }

    fn testAdd() -> Nat {
      evalExpr(Expr.Add(Expr.LitNat(15n), Expr.LitNat(27n)))
    }

    fn testEq() -> Bool {
      evalExpr(Expr.IsZero(Expr.LitNat(0n)))
    }

    law test_add_42() : testAdd() === 42n {
      refl
    }

    law test_eq_true() : testEq() === true {
      refl
    }
  `);

  assert.equal(ExprMod.testAdd(), 42n);
  assert.equal(ExprMod.testEq(), true);
});

test("Step B: inductive Prop, impossible Prop elimination, and soundness rejections (Large Elim & Predicativity)", () => {
  assert.doesNotThrow(() =>
    inspectHoo(`
      inductive Even(n: Nat) : Prop {
        EvenZero : Even(0n),
        EvenSucc{k: Nat}(prev: Even(k)) : Even(k + 2n),
      }

      law two_is_even() : Even(2n) {
        Even.EvenSucc(Even.EvenZero)
      }

      law one_not_even(p: Even(1n)) : false {
        match p {}
      }

      law proof_irrelevance_even(p: Even(2n), q: Even(2n)) : p === q {
        refl
      }
    `),
  );

  // Soundness 1: Large Elimination of non-singleton Prop `Or` into `Bool` must be rejected!
  assert.throws(
    () =>
      inspectHoo(`
        inductive Or(A: Prop, B: Prop) : Prop {
          Inl(a: A) : Or(A, B),
          Inr(b: B) : Or(A, B),
        }
        fn extractTag{A: Prop, B: Prop}(p: Or(A, B)) -> Bool {
          match p {
            case Inl(_) => true,
            case Inr(_) => false,
          }
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type" && err.message.includes("Prop"),
  );

  // Soundness 2: Predicativity forbids storing `Type` (sort Type(1)) inside an inductive at `Type` (sort 1)
  assert.throws(
    () =>
      inspectHoo(`
        inductive LargeBox : Type {
          Mk(A: Type),
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type" && err.message.includes("predicativity"),
  );
});

test("Step B: well-founded recursion via singleton-Prop Acc & compound dependent match", () => {
  const WfMod = hoo(`
    inductive Acc{A: Type}(R: A -> A -> Prop)(x: A) : Prop {
      AccIntro{x: A}(inv: (y: A, h: R(y, x)) -> Acc(R, y)) : Acc(R, x),
    }

    fn ltNat(a: Nat, b: Nat) -> Prop {
      a + 1n <= b
    }

    fn countDownWf(n: Nat, step: Nat, stepPos: step > 0n, acc: Acc(ltNat, n)) -> Nat {
      match acc {
        case AccIntro(inv) =>
          if n < step {
            n
          } else {
            countDownWf(n - step, step, stepPos, inv(n - step, by linear))
          }
      }
    }

    // Compound dependent match: matching a function call injects _scrut_eq and supports 'as x return ...'
    inductive MaybeNat { Nothing, Just(v: Nat) }

    fn predSafe(n: Nat) -> MaybeNat {
      match n {
        case 0n => MaybeNat.Nothing,
        case Succ(k) => MaybeNat.Just(k),
      }
    }

    fn safeUnwrapPred(n: Nat) -> Nat {
      match predSafe(n) {
        case Nothing => 0n,
        case Just(k) => k + 1n,
      }
    }

    law compound_match_return(n: Nat) : (match predSafe(n) as m return Nat {
      case Nothing => 0n,
      case Just(k) => k + 1n,
    }) === n {
      match n {
        case 0n => refl,
        case Succ(k) => refl,
      }
    }

    law wf_smoke(x: Nat) : (if x == 0n { 0n } else { x }) >= 0n {
      by linear
    }
  `);

  assert.equal(WfMod.safeUnwrapPred(0n), 0n);
  assert.equal(WfMod.safeUnwrapPred(5n), 5n);
});
