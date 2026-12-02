import assert from "node:assert/strict";
import test from "node:test";
import { hoo, inspectHoo, OwlError } from "../src/index.mts";

test("CIC-lite parametric recursive inductive types, implicit params, and induction proofs", () => {
  const ListMod = hoo(`
    inductive List(T: Type) {
      Nil,
      Cons(head: T, tail: List(T)),
    }

    fn length{T: Type}(xs: List(T)) -> Nat {
      match xs {
        case Nil => 0n,
        case Cons(h, t) => 1n + length(t),
      }
    }

    fn append{T: Type}(xs: List(T), ys: List(T)) -> List(T) {
      match xs {
        case Nil => ys,
        case Cons(h, t) => List.Cons(h, append(t, ys)),
      }
    }

    fn mapList{A: Type, B: Type}(xs: List(A), f: A -> B) -> List(B) {
      match xs {
        case Nil => List.Nil,
        case Cons(h, t) => List.Cons(f(h), mapList(t, f)),
      }
    }

    law append_nil_right{T: Type}(xs: List(T)) : append(xs, List.Nil) === xs {
      match xs {
        case Nil => refl,
        case Cons(h, t) => rewrite append_nil_right(t) in refl,
      }
    }

    law append_assoc{T: Type}(xs: List(T), ys: List(T), zs: List(T))
      : append(append(xs, ys), zs) === append(xs, append(ys, zs)) {
      match xs {
        case Nil => refl,
        case Cons(h, t) => rewrite append_assoc(t, ys, zs) in refl,
      }
    }

    law length_append{T: Type}(xs: List(T), ys: List(T))
      : length(append(xs, ys)) === (length(xs) + length(ys)) {
      match xs {
        case Nil => refl,
        case Cons(h, t) => rewrite length_append(t, ys) in by linear,
      }
    }

    fn makeSample() -> List(Nat) {
      let xs = List.Cons(10n, List.Cons(20n, List.Nil));
      mapList(xs, x => x + 1n)
    }

    law sample_length() : length(makeSample()) === 2n {
      refl
    }
  `);

  assert.equal(ListMod.length(ListMod.makeSample()), 2n);
  const ys = ListMod.mapList(ListMod.makeSample(), (n: bigint) => n * 2n);
  assert.equal(ListMod.length(ys), 2n);
  assert.deepEqual(ys, {
    tag: "Cons",
    head: 22n,
    tail: { tag: "Cons", head: 42n, tail: { tag: "Nil" } },
  });
});

test("CIC-lite soundness rejects non-positive inductives and non-terminating recursion or circular laws", () => {
  // 1. Non-strictly-positive recursive enum (negative occurrence in arrow domain)
  assert.throws(
    () =>
      inspectHoo(`
        inductive Bad {
          Mk(f: Bad -> Prop),
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type" && err.message.includes("positive"),
  );

  // 2. General non-terminating recursion
  assert.throws(
    () =>
      inspectHoo(`
        fn loop(n: Nat) -> Nat {
          loop(n)
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type" && err.message.includes("decreasing"),
  );

  // 3. Circular induction law
  assert.throws(
    () =>
      inspectHoo(`
        law circular() : false {
          circular()
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type" && err.message.includes("decreasing"),
  );

  // 4. Unapplied recursive function reference
  assert.throws(
    () =>
      inspectHoo(`
        inductive List(T: Type) { Nil, Cons(head: T, tail: List(T)) }
        fn bad(xs: List(Nat)) -> Nat {
          let f = bad;
          0n
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type" && err.message.includes("fully applied"),
  );
});

test("Piecewise if-then-else linear solver proves semilattice & catches non-commutative tie-breaking", () => {
  assert.doesNotThrow(() =>
    inspectHoo(`
      type LWW = { ts: Nat, val: Nat }

      fn maxNat(a: Nat, b: Nat) -> Nat {
        if a >= b { a } else { b }
      }

      fn mergeLWW(a: LWW, b: LWW) -> LWW {
        if a.ts > b.ts {
          a
        } else {
          if b.ts > a.ts {
            b
          } else {
            { ts: a.ts, val: maxNat(a.val, b.val) }
          }
        }
      }

      law max_comm(a: Nat, b: Nat) : maxNat(a, b) === maxNat(b, a) {
        by linear
      }

      law max_assoc(a: Nat, b: Nat, c: Nat)
        : maxNat(maxNat(a, b), c) === maxNat(a, maxNat(b, c)) {
        by linear
      }

      law lww_comm(a: LWW, b: LWW) : mergeLWW(a, b) === mergeLWW(b, a) {
        by linear
      }

      law lww_assoc(a: LWW, b: LWW, c: LWW)
        : mergeLWW(mergeLWW(a, b), c) === mergeLWW(a, mergeLWW(b, c)) {
        by linear
      }
    `),
  );

  // Buggy LWW without deterministic tie-breaking on equal timestamps must fail commutativity with a counterexample!
  assert.throws(
    () =>
      inspectHoo(`
        type LWW = { ts: Nat, val: Nat }
        fn buggyMerge(a: LWW, b: LWW) -> LWW {
          if a.ts >= b.ts { a } else { b }
        }
        law buggy_comm(a: LWW, b: LWW) : buggyMerge(a, b) === buggyMerge(b, a) {
          by linear
        }
      `),
    (err: unknown) =>
      err instanceof OwlError &&
      err.phase === "Proof" &&
      err.message.includes("Counterexample:"),
  );
});
