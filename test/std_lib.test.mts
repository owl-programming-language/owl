import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { hoo, loadHooModule, OwlError } from "../src/index.mts";
import { registerHooLoader } from "../src/register.mts";

test("@owl/std Option, Result, List, Finance, and CRDT runtime & TS 7 static projection", async () => {
  registerHooLoader();
  const Opt = await import("../std/option.hoo");
  const Res = await import("../std/result.hoo");
  const ListMod = await import("../std/list.hoo");
  const Fin = await import("../std/finance.hoo");
  const Crdt = await import("../std/crdt.hoo");

  // 1. Option: proof-gated unwrapSome & runtime argument-bound replay protection
  const some42 = Opt.Option.Some(42n);
  const noneVal = Opt.Option.None;
  const prfSome = Opt.unwrapSome.check(some42);
  assert.ok(prfSome !== null);
  assert.equal(Opt.unwrapSome(some42, prfSome), 42n);
  assert.equal(Opt.unwrapSome.try(noneVal), null);
  assert.equal(Opt.unwrapOr(Opt.mapOption(some42, (n) => n + 8n), 0n), 50n);

  // Proof minted for `Some(42n)` must NOT replay on `None` even with `as any`
  assert.throws(
    () => (Opt.unwrapSome as (...args: unknown[]) => unknown)(noneVal, prfSome),
    /Owl Runtime Guard/,
  );

  // @ts-expect-error Missing proof argument for Option.unwrapSome
  void (() => Opt.unwrapSome(some42));

  // 2. Result: Ok / Err, mapResult, andThenResult, unwrapOk
  const ok10 = Res.Result.Ok(10n);
  const errMsg = Res.Result.Err("bad_input");
  const mapped = Res.andThenResult(ok10, (n) => Res.Result.Ok(n * 3n));
  const okPrf = Res.unwrapOk.check(mapped);
  assert.ok(okPrf !== null);
  assert.equal(Res.unwrapOk(mapped, okPrf), 30n);
  assert.equal(Res.unwrapOk.try(errMsg), null);

  // @ts-expect-error Missing proof argument for Result.unwrapOk
  void (() => Res.unwrapOk(ok10));

  // 3. Inductive List: length, append, map, sumNat, proof-gated head
  const xs = ListMod.List.Cons(10n, ListMod.List.Cons(20n, ListMod.List.Nil));
  const ys = ListMod.List.Cons(30n, ListMod.List.Nil);
  const joined = ListMod.append(xs, ys);
  assert.equal(ListMod.length(joined), 3n);
  assert.equal(ListMod.sumNat(ListMod.map(joined, (n) => n + 1n)), 63n);
  assert.equal(ListMod.head.try(ListMod.List.Nil), null);
  assert.equal(ListMod.head.try(joined), 10n);

  // 4. Finance: piecewise deductCapped conservation + VaultAccount locking/settling
  const capped = Fin.deductCapped(500n, 850n);
  assert.deepEqual(capped, { primary: 500n, remainder: 0n });
  const v0 = { available: 1000n, locked: 0n, feePool: 0n };
  const v1 = Fin.lockFunds.try(v0, 400n);
  assert.ok(v1 !== null);
  const v2 = Fin.settleLocked.try(v1, 300n, 20n);
  assert.ok(v2 !== null);
  assert.equal(Fin.vaultTotal(v2), 1000n);

  // 5. CRDT: GCounter & LWWRegister semilattice operations & tie-breaking
  const a = { ts: 5n, value: 12n };
  const b = { ts: 5n, value: 99n };
  const c = { ts: 8n, value: 50n };
  assert.deepEqual(Crdt.mergeLWW(Crdt.mergeLWW(a, b), c), Crdt.mergeLWW(a, Crdt.mergeLWW(b, c)));
  assert.deepEqual(Crdt.mergeLWW(a, b), { ts: 5n, value: 99n });
  assert.deepEqual(Crdt.mergeLWW(a, b), Crdt.mergeLWW(b, a));
  assert.deepEqual(
    Crdt.mergeGCounter({ nodeA: 3n, nodeB: 9n }, { nodeA: 7n, nodeB: 4n }),
    { nodeA: 7n, nodeB: 9n },
  );

  // 6. Cross-module `hoo({ ListMod }, ...)` & standalone `.hoo` file importing `@owl/std`
  const Derived = hoo(
    { ListMod },
    `
    use ListMod.{ List, append, sumNat, sumNat_append }

    fn totalTwo(a: List(Nat), b: List(Nat)) -> Nat {
      sumNat(append(a, b))
    }

    law total_two_splits(a: List(Nat), b: List(Nat))
      : totalTwo(a, b) === (sumNat(a) + sumNat(b)) {
      sumNat_append(a, b)
    }
  `,
  );
  assert.equal(Derived.totalTwo(xs, ys), 60n);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-std-import-"));
  try {
    const stdListRel = path.relative(tmpDir, path.resolve("std/list.hoo")).split(path.sep).join("/");
    const appHoo = path.join(tmpDir, "app.hoo");
    fs.writeFileSync(
      appHoo,
      `
        import { List, length, append, length_append } from ${JSON.stringify(stdListRel)}
        fn concatLen(a: List(Nat), b: List(Nat)) -> Nat {
          length(append(a, b))
        }
        law concat_len_additive(a: List(Nat), b: List(Nat))
          : concatLen(a, b) === (length(a) + length(b)) {
          length_append(a, b)
        }
      `,
      "utf8",
    );
    const meta = loadHooModule(appHoo);
    const concatLen = meta.runtimeExports.concatLen as (a: unknown, b: unknown) => bigint;
    assert.equal(concatLen(xs, ys), 3n);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  // Runtime guard ensures absurd branch throws if ever forced
  const forged = hoo(`
    inductive Flag { On, Off }
    fn isOn(f: Flag) -> Bool {
      match f { case On => true, case Off => false }
    }
    fn requireOn(f: Flag, prf: isOn(f)) -> Nat {
      match f { case On => 1n, case Off => absurd(prf) }
    }
  `);
  const onPrf = forged.requireOn.check(forged.Flag.On);
  assert.ok(onPrf !== null);
  assert.throws(
    () => (forged.requireOn as (...args: unknown[]) => unknown)(forged.Flag.Off, onPrf),
    /Owl Runtime Guard/,
  );

  // Sanity: bogus cross-module import of nonexistent symbol triggers OwlError
  assert.throws(
    () =>
      hoo({ Opt }, `
        use Opt.NonExistent
        fn id(x: Nat) -> Nat { x }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type",
  );
});
