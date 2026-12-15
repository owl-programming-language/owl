import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import {
  generateGoFromPrograms,
  generateHooDts,
  hoo,
  inspectHoo,
} from "../src/index.mts";
import { extractOwlMeta } from "../src/module.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";

test("TS runtime & static projection: Fin(n), Even(n), type-aliased universes, multi-arg arrows, and Unit proof tokens", () => {
  // 1. Fin(n) and Even(n) load and execute cleanly without crashing on unrecovered implicit constructor fields
  const FinAndEven = hoo(`
    inductive Fin(n: Nat) : Type {
      FZero{k: Nat} : Fin(k + 1n),
      FSucc{k: Nat}(i: Fin(k)) : Fin(k + 1n),
    }

    inductive Even(n: Nat) : Prop {
      EvenZero : Even(0n),
      EvenSucc{k: Nat}(prev: Even(k)) : Even(k + 2n),
    }

    fn finToNat{n: Nat}(f: Fin(n)) -> Nat {
      match f {
        case FZero => 0n,
        case FSucc(i) => 1n + finToNat(i),
      }
    }

    fn sampleFin() -> Nat {
      let z: Fin(3n) = Fin.FZero;
      finToNat(Fin.FSucc(z))
    }
  `);
  assert.equal(FinAndEven.sampleFin(), 1n);
  assert.equal("Even" in FinAndEven, false);

  // 2. Non-record type alias, inline record return type, inline refinement param, law with record literal, and tuple enum
  const RichTs = hoo(`
    type Cents = Nat
    type SmallType = Type

    fn id{T: Type}(v: T) -> T { v }
    fn idSmall{T: SmallType}(x: T) -> T { id(x) }

    fn doubleCents(x: Cents) -> Cents { x + x }

    fn splitPair(x: Nat) -> { a: Nat, b: Nat } {
      { a: x, b: x + 1n }
    }

    fn extractPos(x: { n: Nat | n >= 1n }) -> Nat {
      x.value
    }

    type Box = { v: Nat }
    fn unbox(b: Box) -> Nat { b.v }
    law unbox_lit() : unbox({ v: 7n }) === 7n { refl }

    fn combineBool(a: Bool, b: Bool, f: (x: Bool, y: Bool) -> Bool) -> Bool {
      f(a, b)
    }

    enum PairE {
      Pair(Nat, String),
    }
  `);

  const doubled: bigint = RichTs.doubleCents(21n);
  assert.equal(doubled, 42n);
  assert.equal(RichTs.idSmall(99n), 99n);

  const sp: { readonly a: bigint; readonly b: bigint } = RichTs.splitPair(10n);
  assert.deepEqual(sp, { a: 10n, b: 11n });

  const posVal: bigint = RichTs.extractPos({ value: 5n });
  assert.equal(posVal, 5n);

  const combCurried: boolean = RichTs.combineBool(false, true, (x) => (y) => x || y);
  assert.equal(combCurried, true);
  assert.equal(RichTs.combineBool(false, false, (x) => (y) => x || y), false);
  // Plain JS multi-arg callback also auto-curries instead of returning ERASED_PROOF
  const combUncurried = (RichTs.combineBool as (...args: unknown[]) => unknown)(
    false,
    false,
    (x: boolean, y: boolean) => x || y,
  );
  assert.equal(combUncurried, false);

  const pairVal = RichTs.PairE.Pair(7n, "ok");
  const pairFirst: bigint = pairVal.value;
  const pairSecond: string = pairVal._1;
  assert.equal(pairFirst, 7n);
  assert.equal(pairSecond, "ok");

  // 3. Unit (`void`) proof tokens work when `.check()` is called with 0 arguments
  const UnitGuard = hoo(`
    fn ping(u: Unit, prf: 1n <= 2n) -> Nat { 42n }
  `);
  const prf = UnitGuard.ping.check();
  assert.ok(prf !== null);
  assert.equal(UnitGuard.ping(undefined, prf), 42n);

  // 4. Prop TypeAlias / helper predicates are decidable in .check(), while type equality Nat === String is rejected
  const PropAliasMod = hoo(`
    type ValidWithdraw(bal: Nat, amt: Nat) = amt > 0n && amt <= bal
    fn withdraw(bal: Nat, amt: Nat, prf: ValidWithdraw(bal, amt)) -> Nat {
      bal - amt
    }
    fn bogusTypeEq(prf: Nat === String) -> Nat { 0n }
  `);
  assert.equal(PropAliasMod.withdraw.try(100n, 40n), 60n);
  assert.equal(PropAliasMod.withdraw.try(100n, 0n), null);
  assert.throws(() => PropAliasMod.bogusTypeEq.check(), /not decidable/);

  // 5. Built-in JS objects (Date, Map, Set, Uint8Array) are cloned & compared accurately in proof tokens
  const PolyGuard = hoo(`
    inductive Option(T: Type) { None, Some(value: T) }
    fn isSome{T: Type}(o: Option(T)) -> Bool {
      match o { case None => false, case Some(_) => true }
    }
    fn unwrap{T: Type}(o: Option(T), prf: isSome(o)) -> T {
      match o { case None => absurd(prf), case Some(v) => v }
    }
  `);
  const optDate1 = PolyGuard.Option.Some(new Date(1000));
  const optDate2 = PolyGuard.Option.Some(new Date(2000));
  const datePrf = PolyGuard.unwrap.check(optDate1);
  assert.ok(datePrf !== null);
  assert.equal(PolyGuard.unwrap<Date>(optDate1, datePrf).getTime(), 1000);
  assert.throws(() => PolyGuard.unwrap(optDate2, datePrf), /Owl Runtime Guard/);
});

test("dts_gen: parameterized TypeAlias, empty inductive, GADT phantom index, and reserved TS keywords", () => {
  const Mod = hoo(`
    type Pair(A: Type, B: Type) = { first: A, second: B }
    inductive Empty : Type {}
    inductive Expr(T: Type) : Type {
      LitNat(n: Nat) : Expr(Nat),
      LitBool(b: Bool) : Expr(Bool),
    }
    fn swap{A: Type, B: Type}(p: Pair(A, B)) -> Pair(B, A) {
      { first: p.second, second: p.first }
    }
    fn evalExpr{T: Type}(e: Expr(T)) -> T {
      match e {
        case LitNat(n) => n,
        case LitBool(b) => b,
      }
    }
    fn getOrDefault(x: Nat, default: Nat, new: Nat) -> Nat {
      x + default + new
    }
  `);
  const dts = generateHooDts(extractOwlMeta(Mod)!, "sample.hoo");
  assert.match(dts, /export type Pair<T0, T1> = \{ readonly first: T0; readonly second: T1 \};/);
  assert.match(dts, /export type Empty = never;/);
  assert.match(dts, /export type Expr<T0 = unknown> = /);
  assert.match(dts, /export declare function swap<T0, T1>\(p: Pair<T0, T1>\): Pair<T1, T0>;/);
  assert.match(dts, /export declare function evalExpr<T0>\(e: Expr<T0>\): T0;/);
  assert.match(dts, /export declare function getOrDefault\(x: bigint, _default: bigint, _new: bigint\): bigint;/);
});

test("go_gen: records, HOFs, Prop inductives, Fin(n), GADTs, cross-module collisions, and cast idempotency", () => {
  // 1. Nested named records, Option(Record), let-bound record literals, and variable equality
  const recProg = inspectHoo(`
    inductive Option(T: Type) { None, Some(value: T) }
    type Money = { cents: Nat }
    type Outer = { inner: Money }

    fn wrapMoney(c: Nat) -> Option(Money) {
      Option.Some({ cents: c })
    }
    fn getInner(o: Outer) -> Money { o.inner }
    fn setInner(m: Money) -> Outer { { inner: m } }
    fn letMoney(c: Nat) -> Money {
      let m = { cents: c };
      m
    }
    fn sameNat(a: Nat, b: Nat) -> Bool { a == b }
  `);
  const recGo = generateGoFromPrograms([recProg], { packageName: "money", fileSlug: "money" });
  assert.match(recGo, /Inner Money `json:"inner"`/);
  assert.match(recGo, /func WrapMoney\(c uint64\) Option\[Money\]/);
  assert.match(recGo, /OptionSome\[Money\]\{Value: Money\{Cents: c\}\}/);
  assert.doesNotMatch(recGo, /Cents any/);
  assert.doesNotMatch(recGo, /reflect\.DeepEqual/);
  assert.match(recGo, /return \(a == b\)/);

  // 2. Higher-order functions (compose, curried lambdas, partial application)
  const hofProg = inspectHoo(`
    fn compose{A: Type, B: Type, C: Type}(f: A -> B, g: B -> C) -> (A -> C) {
      x => g(f(x))
    }
    fn add(a: Nat, b: Nat) -> Nat { a + b }
    fn makeAdder(a: Nat) -> (Nat -> Nat) { add(a) }
  `);
  const hofGo = generateGoFromPrograms([hofProg], { packageName: "hof", fileSlug: "hof" });
  assert.match(hofGo, /return func\(x A\) C \{\n {2}return g\(f\(x\)\)\n\}/);
  assert.match(hofGo, /func\(b uint64\) uint64 \{ return Add\(a, b\) \}/);

  // 3. Empty & singleton Prop matches (FalseP, Acc, Even helper) + Fin(n) + GADT Expr(T) + Dyn Pack
  const cicProg = inspectHoo(`
    inductive FalseP : Prop {}
    fn fromFalse(x: Nat, p: FalseP) -> Nat { match p {} }

    inductive Acc{A: Type}(R: A -> A -> Prop)(x: A) : Prop {
      AccIntro{x: A}(inv: (y: A, h: R(y, x)) -> Acc(R, y)) : Acc(R, x),
    }
    fn ltNat(a: Nat, b: Nat) -> Prop { a + 1n <= b }
    fn countDownWf(n: Nat, step: Nat, stepPos: step > 0n, acc: Acc(ltNat, n)) -> Nat {
      match acc {
        case AccIntro(inv) =>
          if n < step { n } else { countDownWf(n - step, step, stepPos, inv(n - step, by linear)) }
      }
    }

    inductive Even(n: Nat) : Prop {
      EvenZero : Even(0n),
      EvenSucc{k: Nat}(prev: Even(k)) : Even(k + 2n),
    }
    fn mkEvenTwo() -> Even(2n) { Even.EvenSucc(Even.EvenZero) }
    fn useEvenHelper() -> Nat {
      let p = mkEvenTwo();
      42n
    }

    inductive Fin(n: Nat) : Type {
      FZero{k: Nat} : Fin(k + 1n),
      FSucc{k: Nat}(i: Fin(k)) : Fin(k + 1n),
    }

    inductive Expr(T: Type) : Type {
      LitNat(n: Nat) : Expr(Nat),
      LitBool(b: Bool) : Expr(Bool),
    }
    fn evalExpr{T: Type}(e: Expr(T)) -> T {
      match e {
        case LitNat(n) => n,
        case LitBool(b) => b,
      }
    }

    inductive Dyn : Type(1) { Pack(T: Type, val: T) }
    fn mkDyn() -> Dyn { Dyn.Pack(Nat, 42n) }
  `);
  const cicGo = generateGoFromPrograms([cicProg], { packageName: "cic", fileSlug: "cic" });
  assert.doesNotMatch(cicGo, /switch \(struct\{\}\{\}\)\.\(type\)/);
  assert.doesNotMatch(cicGo, /struct\{\}\{\} < struct\{\}\{\}/);
  assert.doesNotMatch(cicGo, /_owlNatAdd_cic\(struct\{\}\{\}/);
  assert.doesNotMatch(cicGo, /MkEvenTwo\(\)/);
  assert.match(cicGo, /if \(n < step\)/);
  assert.match(cicGo, /return any\(n\)\.\(T\)/);
  assert.match(cicGo, /return DynPack\{Val: uint64\(42\)\}/);

  // 4. Cross-module same-named enums & Prop alias precondition
  const Remote = hoo("enum Status { Pending, Done }");
  const Local = hoo(
    { Remote },
    `
      use Remote.{ Status as RemoteStatus }
      enum Status { Active }
      type ValidAmt(bal: Nat, amt: Nat) = amt > 0n && amt <= bal
      fn convert(r: RemoteStatus) -> Status {
        match r {
          case Pending => Status.Active,
          case Done => Status.Active,
        }
      }
      fn withdraw(bal: Nat, amt: Nat, prf: ValidAmt(bal, amt)) -> Nat { bal - amt }
    `,
  );
  const crossGo = generateGoFromPrograms([extractOwlMeta(Local)!.checked], { packageName: "cross", fileSlug: "cross" });
  assert.match(crossGo, /type StatusActive struct\{\}/);
  assert.match(crossGo, /type RemoteStatusPending struct\{\}/);
  assert.match(crossGo, /func Convert\(r RemoteStatus\) Status/);
  assert.match(crossGo, /func CheckWithdraw\(bal uint64, amt uint64\) \(WithdrawProof, bool\)/);

  // 5. Trailing commas in extractHooRegions + owl cast --go idempotency
  const trailingRegions = extractHooRegions(
    'const M = hoo({ Core }, `fn idFn() -> (Nat -> Nat) { \\\\x: Nat -> x }`,);',
    { language: "ts" },
  );
  assert.equal(trailingRegions.length, 1);
  assert.match(trailingRegions[0]?.cookedCode ?? "", /\\x: Nat -> x/);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-go-idemp-"));
  try {
    fs.copyFileSync("examples/escrow_core.hoo", path.join(tmpDir, "escrow_core.hoo"));
    fs.copyFileSync("examples/escrow_audit.hoo", path.join(tmpDir, "escrow_audit.hoo"));
    const cli = path.resolve("src/cli.mts");
    const cast1 = spawnSync(
      "node",
      [cli, "cast", "--go", path.join(tmpDir, "escrow_core.hoo"), path.join(tmpDir, "escrow_audit.hoo")],
      { encoding: "utf8" },
    );
    assert.equal(cast1.status, 0, cast1.stderr || cast1.stdout);
    const check1 = spawnSync(
      "node",
      [cli, "cast", "--go", "--check", path.join(tmpDir, "escrow_core.hoo"), path.join(tmpDir, "escrow_audit.hoo")],
      { encoding: "utf8" },
    );
    assert.equal(check1.status, 0, check1.stderr || check1.stdout);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
