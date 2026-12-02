import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import test from "node:test";
import {
  compileHooFileToLean,
  generateLeanFromHoo,
  resolveLeanBin,
  verifyLeanCode,
} from "../src/index.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";

test("compileHooFileToLean exports reconcile_policy.hoo to valid Lean 4 theorems and owl_linear tactics", () => {
  const res = compileHooFileToLean(path.resolve("examples/go_reconcile/reconcile_policy.hoo"));
  assert.ok(res.outPath.endsWith("reconcile_policy.lean"));
  assert.match(res.leanCode, /namespace OwlExport/);
  assert.match(res.leanCode, /inductive ReconcileState : Type where/);
  assert.match(res.leanCode, /def statePotential \(s : ReconcileState\) : Nat :=/);
  assert.match(res.leanCode, /theorem failure_strictly_decreases_potential \(r : Nat\) :/);
  assert.match(res.leanCode, /cases r with/);
  assert.match(res.leanCode, /simp only \[statePotential, onFailureOrLeaseExpired, onVerifiedSuccess\] at \*/);
  assert.match(res.leanCode, /owl_linear/);
  assert.match(res.leanCode, /theorem exhausted_escalates_to_review/);
  assert.match(res.leanCode, /end OwlExport/);

  if (resolveLeanBin()) {
    const check = verifyLeanCode(res.leanCode);
    assert.equal(check.ok, true, check.output);
    assert.equal(check.output.trim(), "", `Unexpected Lean diagnostics:\n${check.output}`);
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

test("live Lean 4 kernel verifies all repo .hoo modules and worker.go inline laws with zero warnings", () => {
  const leanBin = resolveLeanBin();
  if (!leanBin) {
    return;
  }

  const hooFiles = [
    "std/option.hoo",
    "std/result.hoo",
    "std/list.hoo",
    "std/finance.hoo",
    "std/crdt.hoo",
    "examples/escrow_core.hoo",
    "examples/escrow_audit.hoo",
    "examples/go_reconcile/reconcile_policy.hoo",
  ];

  for (const relPath of hooFiles) {
    const { leanCode } = compileHooFileToLean(path.resolve(relPath));
    const check = verifyLeanCode(leanCode);
    assert.equal(check.ok, true, `Lean 4 failed on ${relPath}:\n${check.output}`);
    assert.equal(check.output.trim(), "", `Unexpected Lean 4 warnings/errors on ${relPath}:\n${check.output}`);
  }

  const workerGo = fs.readFileSync(path.resolve("examples/go_reconcile/worker.go"), "utf8");
  const regions = extractHooRegions(workerGo, { language: "go" });
  const baseDir = path.resolve("examples/go_reconcile");
  const workerLean = generateLeanFromHoo(regions.map((r) => r.code).join("\n\n"), {
    moduleName: "worker.go",
    importResolver: (spec) => {
      const target = path.resolve(baseDir, spec);
      return { source: fs.readFileSync(target, "utf8"), canonicalId: target };
    },
  });
  const workerCheck = verifyLeanCode(workerLean);
  assert.equal(workerCheck.ok, true, `Lean 4 failed on worker.go:\n${workerCheck.output}`);
  assert.equal(
    workerCheck.output.trim(),
    "",
    `Unexpected Lean 4 warnings/errors on worker.go:\n${workerCheck.output}`,
  );
});
