import assert from "node:assert/strict";
import path from "node:path";
import test from "node:test";
import {
  compileHooFileToLean,
  loadHooModule,
  resolveLeanBin,
  verifyLeanCode,
} from "../src/index.mts";

type PeanoNat = { readonly tag: "Zero" } | { readonly tag: "Succ"; readonly pred: PeanoNat };

function toPeano(n: number): PeanoNat {
  let acc: PeanoNat = { tag: "Zero" };
  for (let i = 0; i < n; i++) {
    acc = { tag: "Succ", pred: acc };
  }
  return acc;
}

function fromPeano(n: PeanoNat): number {
  let cur = n;
  let count = 0;
  while (cur.tag === "Succ") {
    count += 1;
    cur = cur.pred;
  }
  return count;
}

test("Peano Natural Number Game (Worlds 1-8): Owl CIC kernel, runtime, and Lean 4 cross-check", () => {
  const nngPath = path.resolve("examples/natural_number_game.hoo");
  const meta = loadHooModule(nngPath);

  assert.equal(meta.checked.laws.length, 38);
  const lawNames = meta.checked.laws.map((l) => l.name);
  assert.ok(lawNames.includes("two_plus_two_is_four"));
  assert.ok(lawNames.includes("add_sq"));
  assert.ok(lawNames.includes("add_right_cancel"));
  assert.ok(lawNames.includes("le_antisymm"));
  assert.ok(lawNames.includes("le_total"));

  const exp = meta.runtimeExports as {
    add: (a: PeanoNat, b: PeanoNat) => PeanoNat;
    mul: (a: PeanoNat, b: PeanoNat) => PeanoNat;
    pow: (a: PeanoNat, b: PeanoNat) => PeanoNat;
    two: () => PeanoNat;
  };

  const two = exp.two();
  const three = toPeano(3);
  assert.equal(fromPeano(exp.add(two, three)), 5);
  assert.equal(fromPeano(exp.mul(two, three)), 6);
  assert.equal(fromPeano(exp.pow(exp.add(two, three), two)), 25);

  if (resolveLeanBin()) {
    const { leanCode } = compileHooFileToLean(nngPath);
    const res = verifyLeanCode(leanCode);
    assert.equal(res.ok, true, `Lean 4 verification failed:\n${res.output}`);
    assert.equal(res.output, "");
  }
});
