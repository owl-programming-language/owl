import { hoo } from "../src/index.mts";
import { settle, refund, type Wallet } from "./escrow_core.hoo";
import * as EscrowCore from "./escrow_core.hoo";
import { settleThenRefund } from "./escrow_audit.hoo";

// 1. Call functions imported directly from standalone `.hoo` files
const w0: Wallet = {
  buyer: 200n,
  seller: 0n,
  platform: 0n,
  escrow: 1000n,
};

const w1 = settle.try(w0, 400n, 20n);
if (!w1) {
  throw new Error("Expected valid settle");
}
console.log("After .hoo settle:", w1);

const auditPrf = settleThenRefund.check(w0, 400n, 20n, 300n);
if (!auditPrf) {
  throw new Error("Expected valid audit check");
}
const w2 = settleThenRefund(w0, 400n, 20n, 300n, auditPrf);
console.log("After cross-module settleThenRefund:", w2);

// 2. Reuse a `.hoo` module inside inline `hoo({ Core }, ...)` via `use Core.{ ... }`
const BatchOps = hoo({ Core: EscrowCore }, `
  use Core.{ Wallet, totalFunds, refund, refund_keeps_books_balanced }

  fn refundAll(w: Wallet, prf: w.escrow <= w.escrow) -> Wallet {
    refund(w, w.escrow, prf)
  }

  law refund_all_balanced(w: Wallet, prf: w.escrow <= w.escrow)
    : totalFunds(refundAll(w, prf)) === totalFunds(w) {
    refund_keeps_books_balanced(w, w.escrow, prf)
  }
`);

// 3. Inline `hoo(...)` can also reuse another inline `hoo(...)` without Node hooks!
const Summary = hoo({ Core: EscrowCore, Batch: BatchOps }, `
  use Core.totalFunds

  fn finalBalance(w: Core.Wallet, prf: w.escrow <= w.escrow) -> Nat {
    totalFunds(Batch.refundAll(w, prf))
  }
`);

const cleared = BatchOps.refundAll.try(w2);
console.log("BatchOps.refundAll:", cleared);
console.log("Summary.finalBalance:", Summary.finalBalance.try(w2));
console.log("Direct refund.try:", refund.try(w1, 100n));
