import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { analyzeHoo, completeHoo, findHoverAtOffset } from "../src/analysis.mts";
import { generateHooDts } from "../src/dts_gen.mts";
import { hoo, OwlError, OWL_META, type InferTypes } from "../src/index.mts";
import { extractHooRegions, extractTsImports } from "../src/lsp/regions.mts";
import { loadHooModule } from "../src/module.mts";
import { registerHooLoader } from "../src/register.mts";

test("standalone .hoo imports types, enums, fns, and proven laws across modules", () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "owl-mod-"));
  try {
    const corePath = path.join(tmp, "core.hoo");
    const extPath = path.join(tmp, "ext.hoo");
    fs.writeFileSync(
      corePath,
      `
      enum Currency { USD, EUR }
      type Box = { amount: Nat, cur: Currency }
      fn secretDouble(x: Nat) -> Nat { x + x }
      fn makeBox(x: Nat, c: Currency) -> Box { { amount: secretDouble(x), cur: c } }
      law makeBox_positive(x: Nat, c: Currency) : makeBox(x, c).amount === (x + x) {
        refl
      }
      `,
    );
    fs.writeFileSync(
      extPath,
      `
      import { Currency, Box, makeBox, makeBox_positive } from "./core.hoo"
      fn checkUsd(b: Box) -> Bool {
        match b.cur {
          case USD => true,
          case EUR => false,
        }
      }
      law double_check(x: Nat, c: Currency) : (makeBox(x, c).amount + 1n) === ((x + x) + 1n) {
        rewrite makeBox_positive(x, c) in refl
      }
      `,
    );

    const extMeta = loadHooModule(extPath);
    assert.equal(extMeta.checked.laws.length, 1);
    assert.equal(extMeta.checked.declOrder.includes("secretDouble"), false);
    assert.equal(extMeta.checked.declOrder.includes("makeBox"), false);

    // Transitive runtime execution through coreMeta + extMeta
    const coreMeta = loadHooModule(corePath);
    const makeBox = coreMeta.runtimeExports.makeBox as (x: bigint, c: unknown) => { amount: bigint; cur: unknown };
    const Currency = coreMeta.runtimeExports.Currency as { USD: unknown; EUR: unknown };
    const checkUsd = extMeta.runtimeExports.checkUsd as (b: unknown) => boolean;
    const usdBox = makeBox(15n, Currency.USD);
    assert.equal(usdBox.amount, 30n);
    assert.equal(checkUsd(usdBox), true);
    assert.equal(checkUsd(makeBox(10n, Currency.EUR)), false);

    // Generated .d.hoo.ts expands transitive imported types cleanly when not re-exported
    const extDts = generateHooDts(extMeta, extPath);
    assert.ok(extDts.includes("export declare function checkUsd"));
    assert.ok(extDts.includes("amount: bigint"));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("circular .hoo imports fail with clear Owl Module Error", () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "owl-cycle-"));
  try {
    const aPath = path.join(tmp, "a.hoo");
    const bPath = path.join(tmp, "b.hoo");
    fs.writeFileSync(aPath, `import { bFn } from "./b.hoo"\nfn aFn(x: Nat) -> Nat { bFn(x) }`);
    fs.writeFileSync(bPath, `import { aFn } from "./a.hoo"\nfn bFn(x: Nat) -> Nat { aFn(x) }`);

    assert.throws(
      () => loadHooModule(aPath),
      (err) => err instanceof OwlError && err.phase === "Module" && err.message.includes("Circular"),
    );
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("Node 24 registerHooks imports .hoo modules natively as ESM", async () => {
  registerHooLoader();
  const escrowMod = await import("../examples/escrow_core.hoo");
  const w0 = { buyer: 100n, seller: 0n, platform: 0n, escrow: 500n };
  const w1 = escrowMod.settle.try(w0, 200n, 10n);
  assert.deepEqual(w1, { buyer: 100n, seller: 190n, platform: 10n, escrow: 300n });

  const meta = (escrowMod.default as Record<PropertyKey, unknown>)[OWL_META];
  assert.ok(meta !== undefined);
});

test("inline hoo({ Dep }, ...) supports use and qualified Dep.Member with TS 7 types & cross-module proofs", () => {
  const Base = hoo(`
    type Wallet = { buyer: Nat, escrow: Nat }
    fn total(w: Wallet) -> Nat { w.buyer + w.escrow }
    fn moveOut(w: Wallet, amt: Nat, prf: amt <= w.escrow) -> Wallet {
      { buyer: w.buyer + amt, escrow: w.escrow - amt }
    }
    law moveOut_conserves(w: Wallet, amt: Nat, prf: amt <= w.escrow)
      : total(moveOut(w, amt, prf)) === total(w) {
      by linear
    }
  `);

  const Consumer = hoo({ Base }, `
    use Base.{ Wallet, total as sumWallet, moveOut_conserves }

    fn moveTwice(w: Wallet, a: Nat, b: Nat, p1: a <= w.escrow, p2: b <= (w.escrow - a)) -> Base.Wallet {
      let w1 = Base.moveOut(w, a, p1);
      Base.moveOut(w1, b, p2)
    }

    law move_twice_conserves(w: Wallet, a: Nat, b: Nat, p1: a <= w.escrow, p2: b <= (w.escrow - a))
      : sumWallet(moveTwice(w, a, b, p1, p2)) === sumWallet(w) {
      let w1 = Base.moveOut(w, a, p1);
      trans(
        moveOut_conserves(w1, b, p2),
        moveOut_conserves(w, a, p1)
      )
    }
  `);

  type Wallet = InferTypes<typeof Base>["Wallet"];
  const w: Wallet = { buyer: 50n, escrow: 300n };
  const res = Consumer.moveTwice.try(w, 100n, 50n);
  assert.deepEqual(res, { buyer: 200n, escrow: 150n });

  // Runtime proof token isolation between distinct modules
  const pMoveOut = Base.moveOut.check(w, 10n);
  assert.ok(pMoveOut !== null);
  assert.throws(
    () => (Consumer.moveTwice as (...args: unknown[]) => unknown)(w, 10n, 10n, pMoveOut),
    /Owl Runtime Guard/,
  );

  // @ts-expect-error Missing proof argument must be caught statically by TypeScript 7
  void (() => Consumer.moveTwice(w, 10n, 10n));
});

test("LSP region parsing, dot completion, and cross-file defUri work for hoo({ Dep }, ...)", () => {
  const sampleTs = `
    import * as Core from "./escrow_core.hoo";
    const Base = hoo(\`
      type Box = { v: Nat }
      fn getV(b: Box) -> Nat { b.v }
    \`);
    const Derived = hoo({ B: Base, Core }, \`
      use B.{ Box }
      fn testFn(b: Box) -> Nat {
        B.getV(b)
      }
    \`);
  `;
  const imports = extractTsImports(sampleTs);
  assert.deepEqual(imports, [{ localName: "Core", specifier: "./escrow_core.hoo" }]);

  const regions = extractHooRegions(sampleTs);
  assert.equal(regions.length, 2);
  assert.equal(regions[0]?.bindingName, "Base");
  assert.equal(regions[1]?.bindingName, "Derived");
  assert.deepEqual(regions[1]?.deps, [
    { alias: "B", sourceIdent: "Base" },
    { alias: "Core", sourceIdent: "Core" },
  ]);

  const baseRes = analyzeHoo(regions[0]!.code, undefined, "file:///tmp/app.mts");
  const coreMeta = loadHooModule(path.resolve("examples/escrow_core.hoo"));
  const modMap = new Map([
    ["B", { ...baseRes.moduleInfo, uri: "file:///tmp/app.mts" }],
    ["Core", {
      checked: coreMeta.checked,
      uri: coreMeta.uri,
      defSpans: coreMeta.defSpans,
      defUris: coreMeta.defUris,
      recordFieldSpans: coreMeta.recordFieldSpans,
      fieldDefUris: coreMeta.fieldDefUris,
      enumVariantSpans: coreMeta.enumVariantSpans,
      enumVariantDefUris: coreMeta.enumVariantDefUris,
    }],
  ]);

  const derivedCode = `
    use B.{ Box }
    fn testFn(b: Box) -> Nat {
      B.getV(b)
    }
  `;
  const derivedAnalysis = analyzeHoo(derivedCode, { modules: modMap }, "file:///tmp/app.mts");
  assert.equal(derivedAnalysis.diagnostics.length, 0);
  const hover = findHoverAtOffset(derivedAnalysis.hovers, derivedCode.indexOf("getV") + 1);
  assert.ok(hover !== null);
  assert.equal(hover.defUri, "file:///tmp/app.mts");

  const dotCode = `
    fn f() -> Nat {
      Core.
    }
  `;
  const modItems = completeHoo(dotCode, dotCode.indexOf("Core.") + "Core.".length, { modules: modMap });
  assert.ok(modItems.some((item) => item.label === "settle" && item.kind === "fn"));
  assert.ok(modItems.some((item) => item.label === "Wallet" && item.kind === "type"));
  assert.ok(modItems.some((item) => item.label === "settle_keeps_books_balanced" && item.kind === "law"));
});
