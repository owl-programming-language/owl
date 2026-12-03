import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { pathToFileURL } from "node:url";
import {
  OwlError,
  compileHooFileToTs,
  generateLeanFromHoo,
  inspectHoo,
  resolveLeanBin,
  verifyLeanCode,
} from "../src/index.mts";

const LEASE_MODEL_PREFIX = `
type LeaseState = { live: Bool, ownerIsA: Bool, rememberedA: Bool, rememberedB: Bool, violated: Bool }
enum Action { ClaimA, ClaimB, ExpireLease, PublishA, PublishB }

fn initialLease() -> LeaseState {
  { live: false, ownerIsA: false, rememberedA: false, rememberedB: false, violated: false }
}
fn claimLease(s: LeaseState, isA: Bool) -> LeaseState {
  if s.live { s } else {
    { live: true, ownerIsA: isA, rememberedA: s.rememberedA || isA,
      rememberedB: s.rememberedB || !isA, violated: s.violated }
  }
}
fn expireLease(s: LeaseState) -> LeaseState {
  { live: false, ownerIsA: s.ownerIsA, rememberedA: s.rememberedA,
    rememberedB: s.rememberedB, violated: s.violated }
}
fn publicationAccepted(s: LeaseState, isA: Bool, checkCurrentOwner: Bool) -> Bool {
  s.live && (if isA { s.rememberedA } else { s.rememberedB })
    && (if checkCurrentOwner { s.ownerIsA == isA } else { true })
}
fn publishEvent(s: LeaseState, isA: Bool, checkCurrentOwner: Bool) -> LeaseState {
  { live: s.live, ownerIsA: s.ownerIsA, rememberedA: s.rememberedA,
    rememberedB: s.rememberedB,
    violated: s.violated || (publicationAccepted(s, isA, checkCurrentOwner) && !(s.ownerIsA == isA)) }
}
fn transition(s: LeaseState, action: Action, checkCurrentOwner: Bool) -> LeaseState {
  match action {
    case ClaimA => claimLease(s, true),
    case ClaimB => claimLease(s, false),
    case ExpireLease => expireLease(s),
    case PublishA => publishEvent(s, true, checkCurrentOwner),
    case PublishB => publishEvent(s, false, checkCurrentOwner),
  }
}
`;

test("owl cast --ts invokes zero-arg functions, supports HOF/partial/poly calls, and executes LeaseSearch.hoo cleanly", async () => {
  const leaseSearchSource = `${LEASE_MODEL_PREFIX}
inductive Budget { Stop, OneMore(tail: Budget) }

fn actionCode(action: Action) -> Nat {
  match action {
    case ClaimA => 1n, case ClaimB => 2n, case ExpireLease => 3n,
    case PublishA => 4n, case PublishB => 5n,
  }
}
fn extendPath(path: Nat, action: Action) -> Nat { path * 10n + actionCode(action) }
fn firstWitness(a: Nat, b: Nat, c: Nat, d: Nat, e: Nat) -> Nat {
  if a == 0n { if b == 0n { if c == 0n { if d == 0n { e } else { d } } else { c } } else { b } } else { a }
}
fn explore(budget: Budget, s: LeaseState, path: Nat, checkCurrentOwner: Bool) -> Nat {
  if s.violated { path } else {
    match budget {
      case Stop => 0n,
      case OneMore(tail) => firstWitness(
        explore(tail, transition(s, Action.ClaimA, checkCurrentOwner), extendPath(path, Action.ClaimA), checkCurrentOwner),
        explore(tail, transition(s, Action.ClaimB, checkCurrentOwner), extendPath(path, Action.ClaimB), checkCurrentOwner),
        explore(tail, transition(s, Action.ExpireLease, checkCurrentOwner), extendPath(path, Action.ExpireLease), checkCurrentOwner),
        explore(tail, transition(s, Action.PublishA, checkCurrentOwner), extendPath(path, Action.PublishA), checkCurrentOwner),
        explore(tail, transition(s, Action.PublishB, checkCurrentOwner), extendPath(path, Action.PublishB), checkCurrentOwner),
      ),
    }
  }
}
fn threeMoves() -> Budget { Budget.OneMore(Budget.OneMore(Budget.OneMore(Budget.Stop))) }
fn fourMoves() -> Budget { Budget.OneMore(threeMoves()) }
fn exploreThree(checkCurrentOwner: Bool) -> Nat { explore(threeMoves(), initialLease(), 0n, checkCurrentOwner) }
fn exploreFour(checkCurrentOwner: Bool) -> Nat { explore(fourMoves(), initialLease(), 0n, checkCurrentOwner) }

// Extra coverage for HOF references, partial application, and local polymorphic lambdas
fn inc(x: Nat) -> Nat { x + 1n }
fn addPair(a: Nat, b: Nat) -> Nat { a + b }
fn applyTwice(f: Nat -> Nat, x: Nat) -> Nat { f(f(x)) }
fn testHofAndPartial(x: Nat) -> Nat {
  let id: (T: Type, v: T) -> T = (T: Type, v: T) => v;
  applyTwice(inc, applyTwice(addPair(2n), id(Nat, x)))
}
`;

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-lease-ts-test-"));
  try {
    const hooPath = path.join(tmpDir, "LeaseSearch.hoo");
    fs.writeFileSync(hooPath, leaseSearchSource, "utf8");
    const compiled = compileHooFileToTs(hooPath);
    fs.writeFileSync(compiled.outPath, compiled.tsCode, "utf8");

    // Zero-arg calls must emit () and non-indexed constructors beta-reduce cleanly
    assert.match(compiled.tsCode, /return \{ tag: "OneMore" as const, tail: threeMoves\(\) \}|OneMore.*threeMoves\(\)/);
    assert.match(compiled.tsCode, /explore\(threeMoves\(\), initialLease\(\), 0n, checkCurrentOwner\)/);
    assert.match(compiled.tsCode, /explore\(fourMoves\(\), initialLease\(\), 0n, checkCurrentOwner\)/);
    // HOF bare reference must NOT invoke inc() with zero args
    assert.match(compiled.tsCode, /applyTwice\(inc,/);

    // Strict TypeScript check on generated .mts
    const tscBin = path.resolve("node_modules/.bin/tsc");
    const tscRes = spawnSync(
      tscBin,
      [
        "--ignoreConfig",
        "--noEmit",
        "--strict",
        "--target",
        "ES2022",
        "--module",
        "NodeNext",
        "--moduleResolution",
        "NodeNext",
        compiled.outPath,
      ],
      { cwd: tmpDir, encoding: "utf8" },
    );
    assert.equal(tscRes.status, 0, tscRes.stdout || tscRes.stderr);

    const mod = (await import(pathToFileURL(compiled.outPath).href)) as {
      exploreThree: (checkCurrentOwner: boolean) => bigint;
      exploreFour: (checkCurrentOwner: boolean) => bigint;
      testHofAndPartial: (x: bigint) => bigint;
    };

    assert.equal(mod.exploreThree(false), 0n);
    assert.equal(mod.exploreFour(false), 1324n);
    assert.equal(mod.exploreFour(true), 0n);
    assert.equal(mod.testHofAndPartial(5n), 11n);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("by decide performs symbolic bounded trace verification, reports replayable action counterexamples, and exports to Lean 4", () => {
  // 1. 3 steps without checkCurrentOwner are provably safe (zero hand-written search loops!)
  const safeThree = `
${LEASE_MODEL_PREFIX}
law three_steps_safe(a: Action, b: Action, c: Action):
  transition(transition(transition(initialLease(), a, false), b, false), c, false).violated === false {
  by decide
}
`;
  const progThree = inspectHoo(safeThree);
  assert.equal(progThree.laws.length, 1);

  // 2. 4 steps without checkCurrentOwner automatically discover ClaimA -> ExpireLease -> ClaimB -> PublishA
  const buggyFour = `
${LEASE_MODEL_PREFIX}
law four_steps_unchecked(a: Action, b: Action, c: Action, d: Action):
  transition(transition(transition(transition(initialLease(), a, false), b, false), c, false), d, false).violated === false {
  by decide
}
`;
  assert.throws(
    () => inspectHoo(buggyFour),
    (err: unknown) =>
      err instanceof OwlError &&
      err.phase === "Proof" &&
      err.message.includes("Counterexample: a = Action.ClaimA, b = Action.ExpireLease, c = Action.ClaimB, d = Action.PublishA"),
  );

  // 3. With checkCurrentOwner = true, 4 steps are proven safe in BOTH Owl and Lean 4
  const fixedFour = `
${LEASE_MODEL_PREFIX}
law four_steps_checked(a: Action, b: Action, c: Action, d: Action):
  transition(transition(transition(transition(initialLease(), a, true), b, true), c, true), d, true).violated === false {
  by decide
}
`;
  const progFixed = inspectHoo(fixedFour);
  assert.equal(progFixed.laws.length, 1);

  if (resolveLeanBin()) {
    const leanCode = generateLeanFromHoo(fixedFour, { moduleName: "LeaseDecideFixed.hoo" });
    const leanRes = verifyLeanCode(leanCode);
    assert.equal(leanRes.ok, true, leanRes.output);
  }
});

test("by decide supports finite records, nested enums, equality hypotheses, non-keyword 'decide', and rejects infinite/recursive types", () => {
  const richFinite = `
${LEASE_MODEL_PREFIX}
enum Opt(T: Type) { None, Some(value: T) }

fn decide(x: Bool) -> Bool { x }

fn applyOpt(s: LeaseState, oa: Opt(Action)) -> LeaseState {
  match oa {
    case None => s,
    case Some(a) => transition(s, a, true),
  }
}

law opt_after_live_safe(owner: Bool, a: Opt(Action), prf: decide(true) == true):
  applyOpt({ live: true, ownerIsA: owner, rememberedA: owner, rememberedB: !owner, violated: false }, a).violated === false {
  by decide
}

law guarded_claim_never_expires(a: Action, notClaimA: a != Action.ClaimA):
  (a == Action.ClaimA) === false {
  by decide
}
`;
  const checked = inspectHoo(richFinite);
  assert.equal(checked.laws.length, 2);

  if (resolveLeanBin()) {
    const leanCode = generateLeanFromHoo(richFinite, {
      moduleName: "RichDecide.hoo",
    });
    const leanRes = verifyLeanCode(leanCode);
    assert.equal(leanRes.ok, true, leanRes.output);
  }

  // Reject infinite Nat parameter
  assert.throws(
    () => inspectHoo("law bad_nat(n: Nat): (n == n) === true { by decide }"),
    (err: unknown) => err instanceof OwlError && err.phase === "Proof" && err.message.includes("infinite type 'Nat'"),
  );

  // Reject recursive inductive parameter
  assert.throws(
    () =>
      inspectHoo(`
        inductive Budget { Stop, OneMore(tail: Budget) }
        law bad_rec(b: Budget): true === true { by decide }
      `),
    (err: unknown) =>
      err instanceof OwlError && err.phase === "Proof" && err.message.includes("recursive inductive type 'Budget'"),
  );
});
