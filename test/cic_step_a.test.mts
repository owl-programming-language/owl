import assert from "node:assert/strict";
import test from "node:test";
import { hoo, inspectHoo, OwlError, type InferTypes } from "../src/index.mts";

test("Step A: dependent Sigma-records & { x: T | P } refinement types with runtime proof erasure", () => {
  const Mod = hoo(`
    type PosNat = { n: Nat | n > 0n }

    type BoundedWallet = {
      balance: Nat,
      limit: Nat,
      withinLimit: balance <= limit,
    }

    fn makePos(n: Nat, prf: n > 0n) -> PosNat {
      { value: n, prf: prf }
    }

    fn addPos(a: PosNat, b: PosNat) -> PosNat {
      { value: a.value + b.value, prf: by linear }
    }

    fn depositBounded(w: BoundedWallet, delta: Nat, ok: w.balance + delta <= w.limit) -> BoundedWallet {
      { ...w, balance: w.balance + delta, withinLimit: ok }
    }

    law addPos_at_least_two(a: PosNat, b: PosNat) : addPos(a, b).value >= 2n {
      by linear
    }

    law wallet_always_within_limit(w: BoundedWallet) : w.balance <= w.limit {
      by linear
    }
  `);

  type PosNat = InferTypes<typeof Mod>["PosNat"];
  type BoundedWallet = InferTypes<typeof Mod>["BoundedWallet"];

  const p1 = Mod.makePos.try(3n);
  const p2 = Mod.makePos.try(5n);
  assert.ok(p1 !== null && p2 !== null);
  assert.equal(p1.value, 3n);
  // Prop field `prf` is erased completely at runtime
  assert.deepEqual(Object.keys(p1), ["value"]);

  const sum: PosNat = Mod.addPos(p1, p2);
  assert.deepEqual(sum, { value: 8n });

  assert.equal(Mod.makePos.try(0n), null);

  const w0: BoundedWallet = { balance: 100n, limit: 500n };
  const w1 = Mod.depositBounded.try(w0, 250n);
  assert.deepEqual(w1, { balance: 350n, limit: 500n });
  assert.equal(Mod.depositBounded.try(w0, 500n), null);

  // Soundness: universe stratification rejects records holding `Type` typed as `Type`
  assert.throws(
    () =>
      inspectHoo(`
        fn badLargeRecord() -> Type {
          { carrier: Type, dummy: Nat }
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type",
  );
});

test("Step A: Nat structural recursion and mathematical induction proofs", () => {
  const NatMath = hoo(`
    fn addNat(a: Nat, b: Nat) -> Nat {
      match a {
        case 0n => b,
        case Succ(k) => addNat(k, b) + 1n,
      }
    }

    fn mulNat(a: Nat, b: Nat) -> Nat {
      match a {
        case 0n => 0n,
        case Succ(k) => mulNat(k, b) + b,
      }
    }

    fn sumTo(n: Nat) -> Nat {
      match n {
        case 0n => 0n,
        case Succ(k) => sumTo(k) + (k + 1n),
      }
    }

    law addNat_zero_right(a: Nat) : addNat(a, 0n) === a {
      match a {
        case 0n => refl,
        case Succ(k) => rewrite addNat_zero_right(k) in refl,
      }
    }

    law mulNat_zero_right(a: Nat) : mulNat(a, 0n) === 0n {
      match a {
        case 0n => refl,
        case Succ(k) => rewrite mulNat_zero_right(k) in by linear,
      }
    }

    law mulNat_one_left(b: Nat) : mulNat(1n, b) === b {
      by linear
    }

    law addNat_succ_right(a: Nat, b: Nat) : addNat(a, b + 1n) === (addNat(a, b) + 1n) {
      match a {
        case 0n => refl,
        case Succ(k) => rewrite addNat_succ_right(k, b) in refl,
      }
    }

    law sumTo_3() : sumTo(3n) === 6n {
      refl
    }
  `);

  assert.equal(NatMath.addNat(17n, 25n), 42n);
  assert.equal(NatMath.mulNat(6n, 7n), 42n);
  assert.equal(NatMath.sumTo(10n), 55n);
});

test("Step A: constructor injectivity (`injection`) and 0 === Succ(k) `absurd` contradiction", () => {
  assert.doesNotThrow(() =>
    inspectHoo(`
      inductive Box(T: Type) {
        Empty,
        Wrap(val: T),
      }

      law wrap_inj(a: Nat, b: Nat, p: Box.Wrap(a) === Box.Wrap(b)) : a === b {
        injection(p)
      }

      law succ_inj(a: Nat, b: Nat, p: (a + 1n) === (b + 1n)) : a === b {
        injection(p)
      }

      law zero_ne_succ(k: Nat, p: 0n === (k + 1n)) : false {
        absurd(p)
      }
    `),
  );

  // Invalid injection across different variants must fail
  assert.throws(
    () =>
      inspectHoo(`
        inductive Box { Empty, Wrap(val: Nat) }
        law bad_inj(a: Nat, p: Box.Empty === Box.Wrap(a)) : a === 0n {
          injection(p)
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Proof",
  );
});
