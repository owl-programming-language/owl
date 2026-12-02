import assert from "node:assert/strict";
import test from "node:test";
import { hoo, inspectHoo, OwlError } from "../src/index.mts";

test("CIC Step C: universe polymorphism PList@{u} works across Nat (u=0) and Type (u=1) with pure JSON CoreTerm", () => {
  const code = `
    inductive PList@{u}(T: Type(u)) : Type(u) {
      Nil,
      Cons(head: T, tail: PList(T)),
    }

    fn pid@{u}{A: Type(u)}(x: A) -> A {
      x
    }

    fn plen@{u}{T: Type(u)}(xs: PList(T)) -> Nat {
      match xs {
        case Nil => 0n
        case Cons(_h, t) => 1n + plen(t)
      }
    }

    fn liftType1() -> Type(1) {
      Nat
    }

    fn polyLift@{u}(A: Type(u)) -> Type(u + 1) {
      A
    }

    fn typeList() -> PList@{1}(Type) {
      PList.Cons(Nat, PList.Cons(Bool, PList.Nil))
    }

    law plen_nat_law() : plen(PList.Cons(10n, PList.Cons(20n, PList.Nil))) === 2n {
      refl
    }

    law plen_type_law() : plen(PList.Cons(Nat, PList.Cons(Bool, PList.Nil))) === 2n {
      refl
    }

    law pid_explicit_law() : pid@{0}(42n) === 42n {
      refl
    }

    law lift_eq_law() : liftType1() === Nat {
      refl
    }
  `;

  const checked = inspectHoo(code);
  assert.equal(checked.laws.length, 4);

  // Verify CoreTerm remains 100% pure JSON-serializable data
  const plenDef = checked.globals.get("plen");
  assert.ok(plenDef && plenDef.tag === "Fn");
  const jsonReplacer = (_k: string, v: unknown): unknown => {
    if (typeof v === "function") {
      throw new Error("Closure found inside CoreTerm");
    }
    return typeof v === "bigint" ? `${v}n` : v;
  };
  assert.doesNotThrow(() => JSON.stringify(plenDef.body, jsonReplacer));
  assert.doesNotThrow(() => JSON.stringify(plenDef.fullType, jsonReplacer));

  const Mod = hoo(`
    inductive PList@{u}(T: Type(u)) : Type(u) {
      Nil,
      Cons(head: T, tail: PList(T)),
    }

    fn pid@{u}{A: Type(u)}(x: A) -> A {
      x
    }

    fn plen@{u}{T: Type(u)}(xs: PList(T)) -> Nat {
      match xs {
        case Nil => 0n
        case Cons(_h, t) => 1n + plen(t)
      }
    }
  `);

  const xs = Mod.PList.Cons(10n, Mod.PList.Cons(20n, Mod.PList.Nil));
  assert.equal(Mod.plen(xs), 2n);
  assert.equal(Mod.pid(99n), 99n);
});

test("CIC Step C: multi-universe max/imax algebra and Sort(u) polymorphism", () => {
  const checked = inspectHoo(`
    inductive PPair@{u, v}(A: Type(u), B: Type(v)) : Type(max(u, v)) {
      Mk(fst: A, snd: B),
    }

    fn pfst@{u, v}{A: Type(u)}{B: Type(v)}(p: PPair(A, B)) -> A {
      match p {
        case Mk(a, _b) => a
      }
    }

    // Pi codomain at Prop stays Prop via imax(u, 0) = 0
    fn forallPropPi@{u}(A: Type(u), P: A -> Prop) -> Prop {
      (x: A) -> P(x)
    }

    fn maxCommutCheck@{u, v}(X: Sort(max(u, v))) -> Sort(max(v, u)) {
      X
    }

    law pfst_type_nat() : pfst(PPair.Mk(Type, 7n)) === Type {
      refl
    }
  `);

  assert.equal(checked.laws.length, 1);
});

test("CIC Step C: universe soundness rejects Girard paradox, predicativity violations, unbound levels, and unsafe Sort(u) elimination", () => {
  // 1. Girard paradox inside universe-polymorphic function
  assert.throws(
    () =>
      inspectHoo(`
        fn girard@{u}() -> Type(u) {
          Type(u)
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type",
  );

  // 2. Universe predicativity violation in polymorphic inductive
  assert.throws(
    () =>
      inspectHoo(`
        inductive BadPoly@{u} : Type(u) {
          Mk(X: Type(u)),
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type",
  );

  // 3. Unbound universe variable
  assert.throws(
    () =>
      inspectHoo(`
        fn unboundU() -> Type(u) {
          Nat
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type",
  );

  // 4. Polymorphic Sort(u) cannot eliminate into Type because u could be 0 (Prop)
  assert.throws(
    () =>
      inspectHoo(`
        inductive PBox@{u}(A: Sort(u)) : Sort(u) {
          B1(a: A),
          B2(a: A),
        }

        fn unsafeElim@{u}{A: Sort(u)}(b: PBox(A)) -> Nat {
          match b {
            case B1(_a) => 1n
            case B2(_a) => 2n
          }
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type",
  );
});

test("CIC Step C: nested inductive RoseTree accepted while negative nested occurrence is rejected", () => {
  const Mod = hoo(`
    inductive List(T: Type) {
      Nil,
      Cons(head: T, tail: List(T)),
    }

    inductive RoseTree(T: Type) {
      Node(val: T, children: List(RoseTree(T))),
    }

    mutual {
      fn sumTree(t: RoseTree(Nat)) -> Nat {
        match t {
          case Node(v, cs) => v + sumForest(cs)
        }
      }

      fn sumForest(cs: List(RoseTree(Nat))) -> Nat {
        match cs {
          case Nil => 0n
          case Cons(h, t) => sumTree(h) + sumForest(t)
        }
      }

      law sumTree_leaf(v: Nat) : sumTree(RoseTree.Node(v, List.Nil)) === v {
        refl
      }
    }

    law sumTree_nested() :
      sumTree(
        RoseTree.Node(
          10n,
          List.Cons(
            RoseTree.Node(20n, List.Nil),
            List.Cons(RoseTree.Node(12n, List.Nil), List.Nil),
          ),
        ),
      ) === 42n
    {
      refl
    }
  `);

  const tree = Mod.RoseTree.Node(
    10n,
    Mod.List.Cons(
      Mod.RoseTree.Node(20n, Mod.List.Nil),
      Mod.List.Cons(Mod.RoseTree.Node(12n, Mod.List.Nil), Mod.List.Nil),
    ),
  );
  assert.equal(Mod.sumTree(tree), 42n);

  // Negative nested parameter must be rejected
  assert.throws(
    () =>
      inspectHoo(`
        inductive Endo(X: Type) {
          Mk(f: X -> X),
        }

        inductive BadNest {
          Wrap(e: Endo(BadNest)),
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type",
  );
});

test("CIC Step C: mutual inductive families, mutual functions, mutual laws, and termination soundness", () => {
  const Mod = hoo(`
    mutual {
      inductive EvenNat {
        EZero,
        ESucc(prev: OddNat),
      }

      inductive OddNat {
        OSucc(prev: EvenNat),
      }
    }

    mutual {
      fn evenToNat(e: EvenNat) -> Nat {
        match e {
          case EZero => 0n
          case ESucc(o) => 1n + oddToNat(o)
        }
      }

      fn oddToNat(o: OddNat) -> Nat {
        match o {
          case OSucc(e) => 1n + evenToNat(e)
        }
      }
    }

    law two_is_even() : evenToNat(EvenNat.ESucc(OddNat.OSucc(EvenNat.EZero))) === 2n {
      refl
    }
  `);

  const two = Mod.EvenNat.ESucc(Mod.OddNat.OSucc(Mod.EvenNat.EZero));
  assert.equal(Mod.evenToNat(two), 2n);

  // Non-terminating mutual recursion must be rejected
  assert.throws(
    () =>
      inspectHoo(`
        mutual {
          fn ping(n: Nat) -> Nat {
            pong(n)
          }

          fn pong(n: Nat) -> Nat {
            ping(n)
          }
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type",
  );
});
