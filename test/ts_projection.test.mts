import assert from "node:assert/strict";
import test from "node:test";
import { hoo, type InferTypes } from "../src/index.mts";

const Ledger = hoo(`
  enum OrderStatus {
    Created,
    Paid(amount: Nat),
    Cancelled,
  }

  type Account = { balance: Nat }

  fn canWithdraw(acc: Account, amt: Nat) -> Bool {
    amt <= acc.balance
  }

  fn withdraw(acc: Account, amt: Nat, prf: amt <= acc.balance) -> Account {
    { balance: acc.balance - amt }
  }

  fn deposit(acc: Account, amt: Nat, prf: amt > 0n) -> Account {
    { balance: acc.balance + amt }
  }

  fn statusAmount(s: OrderStatus) -> Nat {
    match s {
      case Created => 0n,
      case Paid(amount) => amount,
      case Cancelled => 0n,
    }
  }

  law withdraw_never_exceeds(acc: Account, amt: Nat, prf: amt <= acc.balance)
    : withdraw(acc, amt, prf).balance <= acc.balance {
    by linear
  }
`);

type Account = InferTypes<typeof Ledger>["Account"];
type OrderStatus = InferTypes<typeof Ledger>["OrderStatus"];

test("TypeScript 7 static projection & runtime proof guard enforcement", () => {
  const acc: Account = { balance: 500n };

  // Valid flow using .check() + .withdraw()
  const prf = Ledger.withdraw.check(acc, 200n);
  assert.ok(prf !== null);
  const next = Ledger.withdraw(acc, 200n, prf);
  assert.equal(next.balance, 300n);

  // Valid flow using .try()
  assert.deepEqual(Ledger.withdraw.try(acc, 600n), null);
  assert.deepEqual(Ledger.withdraw.try(acc, 100n), { balance: 400n });

  // Enum constructors & union narrowing
  const paid: OrderStatus = Ledger.OrderStatus.Paid(250n);
  assert.equal(Ledger.statusAmount(paid), 250n);
  assert.equal(Ledger.statusAmount(Ledger.OrderStatus.Created), 0n);

  // @ts-expect-error Missing proof argument must be caught by tsc
  void (() => Ledger.withdraw(acc, 100n));

  // @ts-expect-error Forged plain object cannot satisfy OwlProof<"withdraw">
  void (() => Ledger.withdraw(acc, 100n, {}));

  const depositPrf = Ledger.deposit.check(acc, 50n);
  if (depositPrf) {
    // @ts-expect-error Cross-function proof token (deposit -> withdraw) must be rejected by tsc
    void (() => Ledger.withdraw(acc, 50n, depositPrf));
  }

  // @ts-expect-error Passing JS number instead of bigint must be rejected by tsc
  void (() => Ledger.withdraw.check(acc, 100));

  // @ts-expect-error Unknown enum variant must be rejected by tsc
  void (() => Ledger.OrderStatus.NonExistent);

  // Even bypassing tsc via `as any`, the runtime WeakMap guard blocks forged proofs
  assert.throws(
    () => (Ledger.withdraw as (...args: unknown[]) => unknown)(acc, 100n, {}),
    /Owl Runtime Guard/,
  );
});
