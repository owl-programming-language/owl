import assert from "node:assert/strict";
import test from "node:test";
import { inspectHoo, OwlError } from "../src/index.mts";

test("Linear prover verifies valid financial conservation & Int arithmetic laws", () => {
  assert.doesNotThrow(() =>
    inspectHoo(`
      type Wallet = { buyer: Nat, seller: Nat, platform: Nat, escrow: Nat }

      fn totalFunds(w: Wallet) -> Nat {
        w.buyer + w.seller + w.platform + w.escrow
      }

      fn settle(
        w: Wallet,
        amount: Nat,
        fee: Nat,
        prf: (amount <= w.escrow) && (fee <= amount)
      ) -> Wallet {
        {
          buyer: w.buyer,
          seller: w.seller + (amount - fee),
          platform: w.platform + fee,
          escrow: w.escrow - amount,
        }
      }

      law settle_balanced(
        w: Wallet,
        amount: Nat,
        fee: Nat,
        prf: (amount <= w.escrow) && (fee <= amount)
      ) : totalFunds(settle(w, amount, fee, prf)) == totalFunds(w) {
        by linear
      }

      law int_cancel(a: Int, b: Int) : (a - b) + b == a {
        by linear
      }
    `),
  );
});

test("AI mistake #1 blocked: forgetting `+ fee` fails law with concrete counterexample", () => {
  assert.throws(
    () =>
      inspectHoo(`
        type Wallet = { buyer: Nat, seller: Nat, platform: Nat, escrow: Nat }

        fn totalFunds(w: Wallet) -> Nat {
          w.buyer + w.seller + w.platform + w.escrow
        }

        fn buggySettle(
          w: Wallet,
          amount: Nat,
          fee: Nat,
          prf: (amount <= w.escrow) && (fee <= amount)
        ) -> Wallet {
          {
            buyer: w.buyer,
            seller: w.seller + (amount - fee),
            platform: w.platform, // BUG: forgot + fee!
            escrow: w.escrow - amount,
          }
        }

        law settle_balanced(
          w: Wallet,
          amount: Nat,
          fee: Nat,
          prf: (amount <= w.escrow) && (fee <= amount)
        ) : totalFunds(buggySettle(w, amount, fee, prf)) == totalFunds(w) {
          by linear
        }
      `),
    (err: unknown) =>
      err instanceof OwlError &&
      err.phase === "Proof" &&
      err.message.includes("Counterexample:"),
  );
});

test("AI mistake #2 blocked: omitting `fee <= amount` causes Nat truncation money-printing bug", () => {
  assert.throws(
    () =>
      inspectHoo(`
        type Wallet = { buyer: Nat, seller: Nat, platform: Nat, escrow: Nat }

        fn totalFunds(w: Wallet) -> Nat {
          w.buyer + w.seller + w.platform + w.escrow
        }

        fn buggySettleNoFeeGuard(
          w: Wallet,
          amount: Nat,
          fee: Nat,
          prf: amount <= w.escrow
        ) -> Wallet {
          {
            buyer: w.buyer,
            seller: w.seller + (amount - fee),
            platform: w.platform + fee,
            escrow: w.escrow - amount,
          }
        }

        law settle_balanced(
          w: Wallet,
          amount: Nat,
          fee: Nat,
          prf: amount <= w.escrow
        ) : totalFunds(buggySettleNoFeeGuard(w, amount, fee, prf)) == totalFunds(w) {
          by linear
        }
      `),
    (err: unknown) =>
      err instanceof OwlError &&
      err.phase === "Proof" &&
      err.message.includes("Counterexample:"),
  );
});

test("AI mistake #3 blocked: non-exhaustive match and invalid absurd are rejected", () => {
  assert.throws(
    () =>
      inspectHoo(`
        enum Status { Open, Closed }
        fn check(s: Status) -> Bool {
          match s {
            case Open => true
          }
        }
      `),
    (err: unknown) => err instanceof OwlError && err.message.includes("Non-exhaustive match"),
  );

  assert.throws(
    () =>
      inspectHoo(`
        enum Status { Open, Closed }
        fn canClose(s: Status) -> Bool {
          match s {
            case Open => true,
            case Closed => false,
          }
        }
        law false_absurd(s: Status, prf: canClose(s)) : false {
          match s {
            case Open => absurd(prf), // Open IS reachable!
            case Closed => absurd(prf),
          }
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Proof",
  );
});
