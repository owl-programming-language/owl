import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import test from "node:test";
import {
  compileHooFileToLean,
  generateLeanFromHoo,
} from "../src/index.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";

test("compileHooFileToLean exports reconcile_policy.hoo to valid Lean 4 theorems and omega tactics", () => {
  const res = compileHooFileToLean(path.resolve("examples/go_reconcile/reconcile_policy.hoo"));
  assert.ok(res.outPath.endsWith("reconcile_policy.lean"));
  assert.match(res.leanCode, /inductive ReconcileState : Type where/);
  assert.match(res.leanCode, /def statePotential \(s : ReconcileState\) : Nat :=/);
  assert.match(res.leanCode, /theorem failure_strictly_decreases_potential \(r : Nat\) :/);
  assert.match(res.leanCode, /cases r with/);
  assert.match(res.leanCode, /simp only \[statePotential, onFailureOrLeaseExpired, onVerifiedSuccess\] at \*/);
  assert.match(res.leanCode, /omega/);
  assert.match(res.leanCode, /theorem exhausted_escalates_to_review/);

  // Optional live Lean 4 compiler check if lean binary is present
  const leanVer = spawnSync("lean", ["--version"], { encoding: "utf8" });
  if (leanVer.status === 0) {
    const leanCheck = spawnSync("lean", [res.outPath], { encoding: "utf8" });
    assert.equal(leanCheck.status, 0, leanCheck.stderr || leanCheck.stdout);
  }
});

test("generateLeanFromHoo translates inline worker.go budget laws and std/option.hoo generics", () => {
  const workerGo = fs.readFileSync(path.resolve("examples/go_reconcile/worker.go"), "utf8");
  const regions = extractHooRegions(workerGo, { language: "go" });
  assert.equal(regions.length, 1);

  const baseDir = path.resolve("examples/go_reconcile");
  const leanCode = generateLeanFromHoo(regions[0]!.code, {
    moduleName: "worker.go",
    importResolver: (spec) => {
      const target = path.resolve(baseDir, spec);
      return { source: fs.readFileSync(target, "utf8"), canonicalId: target };
    },
  });

  assert.match(leanCode, /-- Imported from \.\/reconcile_policy\.hoo/);
  assert.match(leanCode, /structure BudgetSplit where/);
  assert.match(leanCode, /def allocateVerifyBudget \(remainingMs : Nat\) \(minReserveMs : Nat\) \(prf : \(minReserveMs ≤ remainingMs\)\) : BudgetSplit :=/);
  assert.match(leanCode, /theorem budget_never_exceeds_deadline/);
  assert.match(leanCode, /theorem receipt_write_budget_guaranteed/);

  const optLean = compileHooFileToLean(path.resolve("std/option.hoo"));
  assert.match(optLean.leanCode, /inductive Option \(T : Type\) : Type where/);
  assert.match(optLean.leanCode, /theorem unwrapOr_some \{T : Type\} \(v : T\) \(fallback : T\) :/);
});
