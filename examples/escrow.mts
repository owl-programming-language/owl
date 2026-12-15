import { hoo, type InferTypes } from "../src/index.mts";

const Escrow = hoo(`
  type Wallet = {
    buyer: Nat,
    seller: Nat,
    platform: Nat,
    escrow: Nat,
  }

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

  fn refund(
    w: Wallet,
    amount: Nat,
    prf: amount <= w.escrow
  ) -> Wallet {
    {
      ...w,
      buyer: w.buyer + amount,
      escrow: w.escrow - amount,
    }
  }

  // Law 1: Settling an order preserves total funds across all accounts.
  law settle_keeps_books_balanced(
    w: Wallet,
    amount: Nat,
    fee: Nat,
    prf: (amount <= w.escrow) && (fee <= amount)
  ) : totalFunds(settle(w, amount, fee, prf)) == totalFunds(w) {
    by linear
  }

  // Law 2: Refunding an order preserves total funds across all accounts.
  law refund_keeps_books_balanced(
    w: Wallet,
    amount: Nat,
    prf: amount <= w.escrow
  ) : totalFunds(refund(w, amount, prf)) == totalFunds(w) {
    by linear
  }
`);

type Wallet = InferTypes<typeof Escrow>["Wallet"];

async function confirmReceiptApi(wallet: Wallet, amount: bigint, fee: bigint): Promise<Wallet> {
  // 1. Acquire runtime proof token via automatically generated guard
  const prf = Escrow.settle.check(wallet, amount, fee);
  if (!prf) {
    throw new Error(`Rejected settlement: amount=${amount}, fee=${fee}, escrow=${wallet.escrow}`);
  }
  // 2. Call verified core function (proof erased at runtime, zero overhead)
  return Escrow.settle(wallet, amount, fee, prf);
}

const initial: Wallet = {
  buyer: 5000n,
  seller: 1000n,
  platform: 200n,
  escrow: 10000n,
};

const settled = await confirmReceiptApi(initial, 6000n, 300n);
console.log("Initial total:", Escrow.totalFunds(initial));
console.log("After settle:", settled, "total:", Escrow.totalFunds(settled));

const refunded = Escrow.refund.try(settled, 4000n);
console.log("After refund (.try):", refunded, "total:", refunded ? Escrow.totalFunds(refunded) : null);

const blocked = Escrow.settle.try(initial, 500n, 800n);
console.log("Fee > amount blocked by .try():", blocked);
