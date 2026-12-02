import assert from "node:assert/strict";
import test from "node:test";
import {
  analyzeHoo,
  completeHoo,
  findHighlightsAtOffset,
  findHoverAtOffset,
} from "../src/analysis.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";

test("extractHooRegions extracts hoo(`...`) and tagged hoo`...` while ignoring comments and strings", () => {
  const sampleTs = `
    // hoo(\`ignored in line comment\`)
    /* hoo(\`ignored in block comment\`) */
    const s = "hoo(\`ignored in string\`)";
    const other = \`plain template \${1 + 2}\`;
    const A = hoo(\`type Wallet = { buyer: Nat }\`);
    const B = hoo\`fn id(x: Nat) -> Nat { x }\`;
  `;
  const regions = extractHooRegions(sampleTs);
  assert.equal(regions.length, 2);
  assert.equal(regions[0]?.code, "type Wallet = { buyer: Nat }");
  assert.equal(regions[1]?.code, "fn id(x: Nat) -> Nat { x }");
});

test("analyzeHoo recovers per declaration and reports clean diagnostics with counterexamples", () => {
  const code = `
    type Wallet = { buyer: Nat, seller: Nat, escrow: Nat }
    fn total(w: Wallet) -> Nat { w.buyer + w.seller + w.escrow }
    fn broken(w: Wallet, amt: Nat) -> Wallet {
      { buyer: w.buyer, seller: w.seller, escrow: w.escrow - amt }
    }
    law broken_law(w: Wallet, amt: Nat) : total(broken(w, amt)) == total(w) {
      by linear
    }
  `;
  const res = analyzeHoo(code);
  assert.equal(res.diagnostics.length, 1);
  assert.equal(res.diagnostics[0]?.phase, "Proof");
  assert.ok(res.diagnostics[0]?.message.includes("Counterexample:"));
  // Earlier valid declarations still have hovers!
  const totalOffset = code.indexOf("fn total") + 4;
  const totalHover = findHoverAtOffset(res.hovers, totalOffset);
  assert.ok(totalHover !== null);
  assert.ok(totalHover.markdown.includes("fn total(w: Wallet) -> Nat"));
});

test("Lean-4-style proof-state hover, branch refinement, and go-to-definition", () => {
  const code = `
    enum OrderStatus {
      Created,
      Paid(amount: Nat),
    }

    fn canShip(s: OrderStatus) -> Bool {
      match s {
        case Created => false,
        case Paid(amt) => true,
      }
    }

    fn isPaid(s: OrderStatus) -> Bool {
      match s {
        case Created => false,
        case Paid(amt) => true,
      }
    }

    law ship_requires_paid(s: OrderStatus, prf: canShip(s)) : isPaid(s) {
      match s {
        case Created => absurd(prf),
        case Paid(amt) => refl,
      }
    }
  `;
  const res = analyzeHoo(code);
  assert.equal(res.diagnostics.length, 0);

  // Hovering `prf` inside `case Created => absurd(prf)` shows branch-refined `false === true`!
  const prfUseOffset = code.indexOf("absurd(prf)") + 7;
  const prfHover = findHoverAtOffset(res.hovers, prfUseOffset);
  assert.ok(prfHover !== null);
  assert.ok(prfHover.markdown.includes("false === true"));
  assert.ok(prfHover.defSpan !== undefined);

  // Hovering `absurd` shows Lean-style Proof State (Hypotheses + Goal)
  const absurdOffset = code.indexOf("absurd(prf)") + 1;
  const absurdHover = findHoverAtOffset(res.hovers, absurdOffset);
  assert.ok(absurdHover !== null);
  assert.ok(absurdHover.markdown.includes("Proof State"));
  assert.ok(absurdHover.markdown.includes("Hypotheses"));
  assert.ok(absurdHover.markdown.includes("Goal"));

  // Hovering `ship_requires_paid` shows verified badge
  const lawOffset = code.indexOf("ship_requires_paid") + 2;
  const lawHover = findHoverAtOffset(res.hovers, lawOffset);
  assert.ok(lawHover !== null);
  assert.ok(lawHover.markdown.includes("Verified Law"));
});

test("completeHoo provides dot-completions on incomplete record and enum expressions", () => {
  const recordCode = `
    type Wallet = { buyer: Nat, seller: Nat, platform: Nat, escrow: Nat }
    fn getEscrow(w: Wallet) -> Nat {
      w.
    }
  `;
  const dotPos = recordCode.indexOf("w.") + 2;
  const recordItems = completeHoo(recordCode, dotPos);
  assert.deepEqual(
    recordItems.map((i) => i.label),
    ["buyer", "seller", "platform", "escrow"],
  );

  const enumCode = `
    enum OrderStatus {
      Created,
      Paid(amount: Nat),
      Cancelled,
    }
    fn make() -> OrderStatus {
      OrderStatus.
    }
  `;
  const enumDotPos = enumCode.indexOf("OrderStatus.") + "OrderStatus.".length;
  const enumItems = completeHoo(enumCode, enumDotPos);
  assert.deepEqual(
    enumItems.map((i) => i.label),
    ["Created", "Paid", "Cancelled"],
  );
  const paidItem = enumItems.find((i) => i.label === "Paid");
  assert.equal(paidItem?.insertText, "Paid(${1:amount})");
});

test("findHighlightsAtOffset isolates Owl symbols, distinguishes write/read, and blocks fallback on whitespace", () => {
  const code = `
    type Wallet = { buyer: Nat, escrow: Nat }
    fn settle(w: Wallet, amt: Nat, prf: amt <= w.escrow) -> Wallet {
      { buyer: w.buyer + amt, escrow: w.escrow - amt }
    }
    fn refund(w: Wallet, amt: Nat, prf: amt <= w.escrow) -> Wallet {
      { ...w, buyer: w.buyer + amt, escrow: w.escrow - amt }
    }
  `;
  const res = analyzeHoo(code);
  assert.equal(res.diagnostics.length, 0);

  // 1. Clicking field `escrow` in `w.escrow` highlights Wallet's `escrow` (write) + all `escrow` field uses (read)
  const escrowUse = code.indexOf("w.escrow") + 2;
  const escrowHighlights = findHighlightsAtOffset(res.hovers, escrowUse);
  assert.ok(escrowHighlights.length >= 5);
  assert.equal(
    escrowHighlights.every((h) => code.slice(h.span.offset, h.span.offset + h.span.length) === "escrow"),
    true,
  );
  assert.equal(escrowHighlights.filter((h) => h.kind === "write").length, 1);
  assert.equal(escrowHighlights[0]?.span.offset, code.indexOf("escrow: Nat"));

  // 2. Clicking parameter `w` in `fn settle` highlights only `settle`'s `w`, NOT `refund`'s `w`
  const settleWUse = code.indexOf("w.buyer", code.indexOf("fn settle"));
  const settleEnd = code.indexOf("fn refund");
  const wHighlights = findHighlightsAtOffset(res.hovers, settleWUse);
  assert.equal(wHighlights.length, 4); // `w` param + `w.escrow` in prf + `w.buyer` + `w.escrow`
  assert.equal(
    wHighlights.every((h) => h.span.offset < settleEnd && code.slice(h.span.offset, h.span.offset + h.span.length) === "w"),
    true,
  );
  assert.equal(wHighlights.filter((h) => h.kind === "write").length, 1);

  // 3. Clicking whitespace/blank area inside hoo returns `[]` (stopping tsgo template-literal fallback)
  const blankOffset = code.indexOf("    fn settle");
  assert.deepEqual(findHighlightsAtOffset(res.hovers, blankOffset), []);
});

test("Hovers emit syntax-highlighted hoo blocks with TypeScript-style formatting and clean refinement types", () => {
  const code = `
    type NonEmptyConfig = {
      name: String,
      replicas: { n: Nat | n >= 1n },
    }

    inductive PList@{u}(T: Type(u)) : Type(u) {
      Nil,
      Cons(head: T, tail: PList(T)),
    }

    fn replicaCount(cfg: NonEmptyConfig) -> Nat {
      let count = cfg.replicas.value;
      count
    }

    fn plen@{u}{T: Type(u)}(xs: PList(T)) -> Nat {
      match xs {
        case Nil => 0n
        case Cons(_h, t) => 1n + plen(t)
      }
    }
  `;

  const res = analyzeHoo(code);
  assert.equal(res.diagnostics.length, 0);

  // 1. Record & refinement type hover uses ```hoo fence, multi-line fields, and `{ n: Nat | n >= 1n }`
  const cfgUseOffset = code.indexOf("cfg: NonEmptyConfig") + 6;
  const cfgTypeHover = findHoverAtOffset(res.hovers, cfgUseOffset);
  assert.ok(cfgTypeHover !== null);
  assert.ok(cfgTypeHover.markdown.startsWith("```hoo\n"));
  assert.ok(cfgTypeHover.markdown.includes("type NonEmptyConfig = {\n  name: String,\n  replicas: { n: Nat | n >= 1n },\n}"));
  assert.ok(!cfgTypeHover.markdown.includes("=== true"));

  // 2. Function hover renders clean signature (not nested Pi arrows) with universe & implicit binders
  const plenDeclOffset = code.indexOf("fn plen") + 4;
  const plenHover = findHoverAtOffset(res.hovers, plenDeclOffset);
  assert.ok(plenHover !== null);
  assert.ok(plenHover.markdown.includes("fn plen@{u}{T: Type(u)}(xs: PList@{u}(T)) -> Nat"));

  // 3. Local usages show `(parameter)` and `(let)` tags like TypeScript
  const cfgBodyOffset = code.indexOf("cfg.replicas") + 1;
  const cfgParamHover = findHoverAtOffset(res.hovers, cfgBodyOffset);
  assert.ok(cfgParamHover !== null);
  assert.ok(cfgParamHover.markdown.includes("(parameter) cfg:"));

  const countBodyOffset = code.lastIndexOf("count");
  const countLetHover = findHoverAtOffset(res.hovers, countBodyOffset);
  assert.ok(countLetHover !== null);
  assert.ok(countLetHover.markdown.includes("(let) count: Nat"));
});
