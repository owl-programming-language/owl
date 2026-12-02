import { hoo } from "../src/index.mts";
import * as Opt from "../std/option.hoo";
import * as Res from "../std/result.hoo";
import * as ListMod from "../std/list.hoo";
import * as Fin from "../std/finance.hoo";
import * as Crdt from "../std/crdt.hoo";

// 1. Proof-gated Option & Result unwrapping
const someVal = Opt.Option.Some(42n);
const somePrf = Opt.unwrapSome.check(someVal);
if (!somePrf) throw new Error("Expected Some proof");
console.log("Option unwrapSome:", Opt.unwrapSome(someVal, somePrf));
console.log("Option mapOption + unwrapOr(None):", Opt.unwrapOr(Opt.Option.None, 99n));

const okRes = Res.Result.Ok(100n);
const mappedRes = Res.mapResult(okRes, (x) => x * 2n);
console.log("Result unwrapOk.try:", Res.unwrapOk.try(mappedRes));
console.log("Result err.try:", Res.unwrapOk.try(Res.Result.Err("insufficient_balance")));

// 2. Inductive List pipelines & proof-gated head
const { List, append, length, map, sumNat, head } = ListMod;
const xs = List.Cons(10n, List.Cons(20n, List.Nil));
const ys = List.Cons(30n, List.Nil);
const combined = append(xs, ys);
const doubled = map(combined, (x) => x * 2n);
console.log("List length(combined):", length(combined));
console.log("List sumNat(doubled):", sumNat(doubled));
console.log("List head.try(combined):", head.try(combined), "head.try(Nil):", head.try(List.Nil));

// 3. Verified piecewise linear Finance
const split = Fin.deductCapped(500n, 700n);
console.log("Finance deductCapped(500, 700):", split);

const v0: Fin.$Types["VaultAccount"] = { available: 1000n, locked: 0n, feePool: 0n };
const v1 = Fin.lockFunds.try(v0, 400n);
if (!v1) throw new Error("Expected lockFunds to succeed");
const v2 = Fin.settleLocked.try(v1, 400n, 25n);
console.log("Finance vault after lock + settle:", v2, "total:", v2 ? Fin.vaultTotal(v2) : 0n);

// 4. Verified Join-Semilattice CRDT convergence
const rA: Crdt.$Types["LWWRegister"] = { ts: 5n, value: 120n };
const rB: Crdt.$Types["LWWRegister"] = { ts: 5n, value: 350n };
const rC: Crdt.$Types["LWWRegister"] = { ts: 9n, value: 210n };
console.log("CRDT mergeLWW(merge(A, B), C):", Crdt.mergeLWW(Crdt.mergeLWW(rA, rB), rC));
console.log("CRDT mergeLWW(A, merge(B, C)):", Crdt.mergeLWW(rA, Crdt.mergeLWW(rB, rC)));

const g1: Crdt.$Types["GCounter2"] = { nodeA: 4n, nodeB: 7n };
const g2: Crdt.$Types["GCounter2"] = { nodeA: 9n, nodeB: 3n };
console.log("CRDT mergeGCounter:", Crdt.mergeGCounter(g1, g2));

// 5. Inline hoo(...) composing on top of @owl/std modules & reusing their verified laws
const Treasury = hoo({ L: ListMod, F: Fin }, `
  fn batchAvailableSplit(v: F.VaultAccount, batches: L.List(Nat)) -> F.Split2 {
    F.deductCapped(v.available, L.sumNat(batches))
  }

  law batch_split_conserves(v: F.VaultAccount, a: L.List(Nat), b: L.List(Nat))
    : F.deductCapped(v.available, L.sumNat(L.append(a, b))).primary
      + F.deductCapped(v.available, L.sumNat(L.append(a, b))).remainder
      === v.available {
    F.deductCapped_conserves(v.available, L.sumNat(L.append(a, b)))
  }

  law batch_sum_additive(a: L.List(Nat), b: L.List(Nat))
    : L.sumNat(L.append(a, b)) === (L.sumNat(a) + L.sumNat(b)) {
    L.sumNat_append(a, b)
  }
`);

console.log(
  "Treasury.batchAvailableSplit:",
  Treasury.batchAvailableSplit(v0, List.Cons(300n, List.Cons(450n, List.Nil))),
);
