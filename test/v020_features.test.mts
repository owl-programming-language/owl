import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { pathToFileURL } from "node:url";
import {
  OwlError,
  compileHooFileToGo,
  compileHooFileToTs,
  generateGoFromPrograms,
  generateLeanFromHoo,
  hoo,
  inspectHoo,
  owlIntDiv,
  owlIntMod,
  owlNatDiv,
  owlNatMod,
  resolveGoIntMode,
  resolveLeanBin,
  verifyLeanCode,
} from "../src/index.mts";

function findBunBin(): string | null {
  const candidates = ["bun", path.join(os.homedir(), ".bun", "bin", "bun")];
  for (const c of candidates) {
    const res = spawnSync(c, ["--version"], { encoding: "utf8" });
    if (res.status === 0) return c;
  }
  return null;
}

test("Total Euclidean / and % on Nat and Int: NbE, by linear, runtime, and Lean 4 cross-check", () => {
  assert.equal(owlNatDiv(10n, 3n), 3n);
  assert.equal(owlNatMod(10n, 3n), 1n);
  assert.equal(owlNatDiv(10n, 0n), 0n);
  assert.equal(owlNatMod(10n, 0n), 10n);
  assert.equal(owlIntDiv(-7n, 2n), -4n);
  assert.equal(owlIntMod(-7n, 2n), 1n);
  assert.equal(owlIntDiv(7n, -2n), -3n);
  assert.equal(owlIntMod(7n, -2n), 1n);
  assert.equal(owlIntDiv(-7n, -2n), 4n);
  assert.equal(owlIntMod(-7n, -2n), 1n);
  assert.equal(owlIntDiv(-7n, 0n), 0n);
  assert.equal(owlIntMod(-7n, 0n), -7n);

  const code = `
    fn refundPrice(net: Nat, base: Nat, consumed: Nat, prf: (base >= 1n) && (consumed <= base)) -> Nat {
      (net * (base - consumed)) / base
    }

    fn euclidDiv(a: Int, b: Int) -> Int { a / b }
    fn euclidMod(a: Int, b: Int) -> Int { a % b }

    law div_mod_reconstruct(x: Nat) : ((x / 4n) * 4n) + (x % 4n) === x {
      by linear
    }

    law mod_bound(x: Nat) : (x % 12n) <= 11n {
      by linear
    }

    law scaled_div_bound(x: Nat) : ((x * 3n) / 10n) <= x {
      by linear
    }

    law int_div_mod_reconstruct(x: Int) : ((x / 4) * 4) + (x % 4) === x {
      by linear
    }

    law zero_divisor_nat(x: Nat) : (x / 0n == 0n) && (x % 0n == x) {
      refl
    }

    law refund_full_used(net: Nat, base: Nat, prf: (base >= 1n) && (base <= base))
      : refundPrice(net, base, base, prf) === 0n {
      refl
    }
  `;

  const mod = hoo(code) as {
    refundPrice: ((net: bigint, base: bigint, consumed: bigint, prf: unknown) => bigint) & {
      check: (net: bigint, base: bigint, consumed: bigint) => unknown;
      try: (net: bigint, base: bigint, consumed: bigint) => bigint | null;
    };
    euclidDiv: (a: bigint, b: bigint) => bigint;
    euclidMod: (a: bigint, b: bigint) => bigint;
  };

  // Exact scenario from oreturn-workspace: net = 2^62, base = 4, consumed = 0 => net * 4 = 2^64
  const bigNet = 2n ** 62n;
  assert.equal(mod.refundPrice.try(bigNet, 4n, 0n), bigNet);
  assert.equal(mod.refundPrice.try(1000n, 100n, 25n), 750n);
  assert.equal(mod.euclidDiv(-7n, 2n), -4n);
  assert.equal(mod.euclidMod(-7n, 2n), 1n);

  // False property must be rejected by linear solver with counterexample
  assert.throws(
    () => inspectHoo(`law bad_div(x: Nat) : (x / 4n) * 4n === x { by linear }`),
    (err: unknown) => err instanceof OwlError && /Counterexample/.test(err.message),
  );

  if (resolveLeanBin()) {
    const leanCode = generateLeanFromHoo(code, { moduleName: "euclid_test.hoo" });
    const res = verifyLeanCode(leanCode);
    assert.equal(res.ok, true, `Lean 4 verification failed:\n${res.output}`);
    assert.equal(res.output, "");
  }
});

test("Go backend: math/big mode (//go:bigint) avoids uint64 overflow and guards snapshots; fixed mode supports / and %", () => {
  const bigSource = `
    //go:package pricing
    //go:bigint

    type QuoteReq = {
      net: { n: Nat | n >= 0n },
    }

    fn refundCreditPrice(
      net: Nat,
      base: Nat,
      consumed: Nat,
      prf: (base >= 1n) && (consumed <= base),
    ) -> Nat {
      (net * (base - consumed)) / base
    }

    fn intStep(a: Int, b: Int) -> Int {
      (a / b) + (a % b)
    }

    law full_consumed_zero(net: Nat, base: Nat, prf: (base >= 1n) && (base <= base))
      : refundCreditPrice(net, base, base, prf) === 0n {
      refl
    }
  `;
  assert.equal(resolveGoIntMode(bigSource), "big");
  assert.equal(resolveGoIntMode("fn f(x: Nat) -> Nat { x }", "big"), "big");
  assert.equal(resolveGoIntMode("//go:bigint\nfn f(x: Nat) -> Nat { x }", "fixed"), "fixed");

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-gobig-"));
  try {
    const hooPath = path.join(tmpDir, "pricing.hoo");
    fs.writeFileSync(hooPath, bigSource, "utf8");
    const bigRes = compileHooFileToGo(hooPath);
    assert.equal(bigRes.packageName, "pricing");
    assert.match(bigRes.goCode, /"math\/big"/);
    assert.doesNotMatch(bigRes.goCode, /"math\/bits"/);
    assert.match(bigRes.goCode, /\*big\.Int/);
    assert.match(bigRes.goCode, /_owlBigMul_/);
    assert.match(bigRes.goCode, /_owlBigDiv_/);
    assert.match(bigRes.goCode, /_owlBigMod_/);
    assert.match(bigRes.goCode, /_owlBigValidNat_/);
    assert.match(bigRes.goCode, /_owlBigClone_/);
    assert.match(bigRes.goCode, /_owlBigCmp_/);

    // Fixed mode should emit _owlNatDiv / _owlIntMod helpers
    const fixedProg = inspectHoo(`
      fn natSplit(a: Nat, b: Nat) -> Nat { (a / b) + (a % b) }
      fn intSplit(a: Int, b: Int) -> Int { (a / b) + (a % b) }
    `);
    const fixedGo = generateGoFromPrograms([fixedProg], { packageName: "fixedmath", sourceName: "fixed.hoo" });
    assert.match(fixedGo, /_owlNatDiv_/);
    assert.match(fixedGo, /_owlNatMod_/);
    assert.match(fixedGo, /_owlIntDiv_/);
    assert.match(fixedGo, /_owlIntMod_/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("Zero-hook TypeScript pellet (owl cast --ts) passes tsc, runs in Node & Bun, and enforces proofs", async () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-ts-pellet-"));
  try {
    const pricingHoo = path.join(tmpDir, "pricing.hoo");
    fs.writeFileSync(
      pricingHoo,
      `
      enum QuoteStatus {
        ZeroRefund,
        Amount(cents: Nat),
      }

      fn quoteRefund(
        net: Nat,
        base: Nat,
        consumed: Nat,
        prf: base >= 1n,
      ) -> QuoteStatus {
        if consumed >= base {
          QuoteStatus.ZeroRefund
        } else {
          QuoteStatus.Amount((net * (base - consumed)) / base)
        }
      }

      fn identity{T: Type}(x: T) -> T { x }
      `,
      "utf8",
    );

    const tsRes = compileHooFileToTs(pricingHoo);
    assert.equal(path.basename(tsRes.outPath), "pricing_hoo.gen.mts");
    assert.doesNotMatch(tsRes.tsCode, /checkProgram|parseProgram|loadHooModule/);
    fs.writeFileSync(tsRes.outPath, tsRes.tsCode, "utf8");

    // Also test generating TS pellet for std/list.hoo and verifying via tsc --noEmit
    const stdListCopy = path.join(tmpDir, "list.hoo");
    fs.copyFileSync(path.resolve("std/list.hoo"), stdListCopy);
    const listTsRes = compileHooFileToTs(stdListCopy);
    fs.writeFileSync(listTsRes.outPath, listTsRes.tsCode, "utf8");

    // Write a typed consumer app importing generated *_hoo.gen.mts directly
    const appPath = path.join(tmpDir, "app.mts");
    const repoRoot = path.resolve(".");
    fs.writeFileSync(
      appPath,
      [
        `import assert from "node:assert/strict";`,
        `import { QuoteStatus, quoteRefund, identity } from "./pricing_hoo.gen.mts";`,
        `import { List, append, length, map } from "./list_hoo.gen.mts";`,
        ``,
        `const bigNet = 2n ** 62n;`,
        `const prf = quoteRefund.check(bigNet, 4n, 0n);`,
        `assert.ok(prf !== null);`,
        `assert.deepEqual(quoteRefund(bigNet, 4n, 0n, prf), { tag: "Amount", cents: bigNet });`,
        `assert.deepEqual(quoteRefund.try(100n, 4n, 5n), QuoteStatus.ZeroRefund);`,
        `assert.equal(quoteRefund.check(100n, 0n, 0n), null);`,
        `assert.throws(() => quoteRefund(100n, 4n, 0n, prf), /Owl Runtime Guard/);`,
        `assert.equal(identity("ok"), "ok");`,
        ``,
        `const xs = List.Cons(1n, List.Cons(2n, List.Nil));`,
        `const ys = List.Cons(3n, List.Nil);`,
        `const zs = map(append(xs, ys), (x) => x * 10n);`,
        `assert.equal(length(zs), 3n);`,
        `console.log("TS_PELLET_OK");`,
      ].join("\n"),
      "utf8",
    );

    // Point @owl-lang/owl type import in generated files to local src/index.mts via tsconfig paths
    fs.writeFileSync(
      path.join(tmpDir, "tsconfig.json"),
      JSON.stringify({
        compilerOptions: {
          target: "ESNext",
          module: "NodeNext",
          moduleResolution: "NodeNext",
          strict: true,
          allowImportingTsExtensions: true,
          noEmit: true,
          skipLibCheck: true,
          typeRoots: [path.join(repoRoot, "node_modules", "@types")],
          types: ["node"],
          paths: {
            "@owl-lang/owl": [path.join(repoRoot, "src", "index.mts")],
          },
        },
        include: ["./*.mts"],
      }),
      "utf8",
    );

    const tscBin = path.join(repoRoot, "node_modules", ".bin", process.platform === "win32" ? "tsc.cmd" : "tsc");
    const tscRes = spawnSync(tscBin, ["-p", path.join(tmpDir, "tsconfig.json")], {
      encoding: "utf8",
    });
    assert.equal(tscRes.status, 0, `tsc failed on *_hoo.gen.mts:\n${tscRes.stdout}\n${tscRes.stderr}`);

    // Execute directly in Node 24 without any loader hooks
    const nodeRes = spawnSync(process.execPath, [appPath], { encoding: "utf8" });
    assert.equal(nodeRes.status, 0, nodeRes.stderr || nodeRes.stdout);
    assert.match(nodeRes.stdout, /TS_PELLET_OK/);

    // Execute directly in Bun 1.3+ without any loader hooks AND also test Bun --preload loader
    const bunBin = findBunBin();
    if (bunBin) {
      const bunPelletRes = spawnSync(bunBin, [appPath], { encoding: "utf8" });
      assert.equal(bunPelletRes.status, 0, bunPelletRes.stderr || bunPelletRes.stdout);
      assert.match(bunPelletRes.stdout, /TS_PELLET_OK/);

      const preloadEntry = path.join(tmpDir, "bun_preload_app.mts");
      fs.writeFileSync(
        preloadEntry,
        [
          `import assert from "node:assert/strict";`,
          `import { quoteRefund } from "./pricing.hoo";`,
          `const res = quoteRefund.try(2n ** 62n, 4n, 0n);`,
          `assert.deepEqual(res, { tag: "Amount", cents: 2n ** 62n });`,
          `console.log("BUN_PRELOAD_OK");`,
        ].join("\n"),
        "utf8",
      );
      const registerPath = path.join(repoRoot, "src", "register.mts");
      const bunLoaderRes = spawnSync(bunBin, ["--preload", registerPath, preloadEntry], {
        encoding: "utf8",
      });
      assert.equal(bunLoaderRes.status, 0, bunLoaderRes.stderr || bunLoaderRes.stdout);
      assert.match(bunLoaderRes.stdout, /BUN_PRELOAD_OK/);
    }

    // Dynamic ESM import sanity check in current process
    const mod = (await import(pathToFileURL(tsRes.outPath).href)) as {
      quoteRefund: { try: (n: bigint, b: bigint, c: bigint) => unknown };
    };
    assert.deepEqual(mod.quoteRefund.try(100n, 4n, 1n), { tag: "Amount", cents: 75n });
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
