import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { analyzeHoo, findHoverAtOffset } from "../src/analysis.mts";
import {
  OwlError,
  compileHooFileToGo,
  generateGoFromPrograms,
  inspectHoo,
} from "../src/index.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";

function countDelimBalance(source: string): { braces: number; parens: number } {
  let braces = 0;
  let parens = 0;
  let i = 0;
  while (i < source.length) {
    const ch = source[i]!;
    if (ch === "/" && source[i + 1] === "/") {
      i += 2;
      while (i < source.length && source[i] !== "\n") i += 1;
      continue;
    }
    if (ch === "/" && source[i + 1] === "*") {
      i += 2;
      while (i < source.length && !(source[i] === "*" && source[i + 1] === "/")) i += 1;
      i += 2;
      continue;
    }
    if (ch === '"' || ch === "'") {
      const q = ch;
      i += 1;
      while (i < source.length) {
        if (source[i] === "\\") {
          i += 2;
          continue;
        }
        if (source[i] === q) {
          i += 1;
          break;
        }
        i += 1;
      }
      continue;
    }
    if (ch === "`") {
      const end = source.indexOf("`", i + 1);
      i = end >= 0 ? end + 1 : source.length;
      continue;
    }
    if (ch === "{") braces += 1;
    else if (ch === "}") braces -= 1;
    else if (ch === "(") parens += 1;
    else if (ch === ")") parens -= 1;
    i += 1;
  }
  return { braces, parens };
}

test("extractHooRegions handles Go hooInline raw strings, bindings, and ignores comments/strings", () => {
  const sampleGo = `package reconcile

// hooInline(\`ignored in line comment\`)
/* hooInline(\`ignored in block comment\`) */
const rawOther = \`plain go raw string hooInline(\\\`ignored\\\`)\`
const quoted = "hooInline(\`ignored in string\`)"

var _ = hooInline(\`
  // trailing backslash in raw Go literal \\
  type Pair = { a: Nat, b: Nat }
\`)

var BudgetMod = hooInline(\`
  fn doubleNat(x: Nat) -> Nat { x + x }
\`)
`;
  const regions = extractHooRegions(sampleGo, { language: "go" });
  assert.equal(regions.length, 2);
  assert.equal(regions[0]?.callee, "hooInline");
  assert.equal(regions[0]?.bindingName, undefined);
  assert.match(regions[0]?.code ?? "", /type Pair = \{ a: Nat, b: Nat \}/);
  assert.equal(regions[1]?.callee, "hooInline");
  assert.equal(regions[1]?.bindingName, "BudgetMod");
  assert.match(regions[1]?.code ?? "", /fn doubleNat/);
});

test("inline Go Owl regions produce syntax-highlighted hovers and counterexample diagnostics", () => {
  const goWithHoverAndBug = `package demo

var _ = hooInline(\`
  fn decr(x: Nat) -> Nat { x - 1n }
  law bad_decr(x: Nat): decr(x) + 1n == x {
    by linear
  }
\`)
`;
  const regions = extractHooRegions(goWithHoverAndBug, { language: "go" });
  assert.equal(regions.length, 1);
  const region = regions[0]!;
  const analysis = analyzeHoo(region.code);

  // Hover on decr shows ```hoo code block
  const decrRelOffset = region.code.indexOf("decr(x: Nat)") + 1;
  const hover = findHoverAtOffset(analysis.hovers, decrRelOffset);
  assert.ok(hover);
  assert.match(hover.markdown, /^```hoo\nfn decr\(x: Nat\) -> Nat/);

  // Broken law reports counterexample (at x = 0n saturating subtraction makes 0 + 1 != 0)
  assert.equal(analysis.diagnostics.length, 1);
  const diag = analysis.diagnostics[0]!;
  assert.equal(diag.phase, "Proof");
  assert.ok(diag.span !== undefined);
  assert.match(diag.message, /0|counterexample/i);
});

test("standalone .hoo compiles Option(T) and List(T) to idiomatic Go 1.18+ generics", () => {
  const optRes = compileHooFileToGo(path.resolve("std/option.hoo"), {
    packageName: "stdopt",
  });
  assert.match(optRes.goCode, /^package stdopt$/m);
  assert.match(optRes.goCode, /^import "reflect"$/m);
  assert.match(optRes.goCode, /type Option\[T any\] interface \{\n\tisOption\(T\)\n\}/);
  assert.match(optRes.goCode, /func NewOptionSome\[T any\]\(value T\) Option\[T\]/);
  assert.match(optRes.goCode, /type UnwrapSomeProof\[T any\] struct/);
  assert.match(optRes.goCode, /func CheckUnwrapSome\[T any\]\(opt Option\[T\]\) \(UnwrapSomeProof\[T\], bool\)/);
  assert.match(optRes.goCode, /func TryUnwrapSome\[T any\]\(opt Option\[T\]\) \(T, bool\)/);
  assert.match(optRes.goCode, /_owlEqual_option_hoo\(prf\._arg0, opt\)/);
  assert.match(optRes.goCode, /reflect\.DeepEqual\(a, b\)/);

  const listRes = compileHooFileToGo(path.resolve("std/list.hoo"), {
    packageName: "stdlist",
  });
  assert.match(listRes.goCode, /^package stdlist$/m);
  assert.match(listRes.goCode, /type ListCons\[T any\] struct \{\n\tHead T `json:"head"`\n\tTail List\[T\] `json:"tail"`\n\}/);
});

test("refinement types emit Check<Type> and Nat subtraction emits saturating helper", () => {
  const checked = inspectHoo(`
    type NonZeroNat = { n: Nat | n >= 1n }

    fn clampSub(a: Nat, b: Nat) -> Nat {
      a - b
    }
  `);
  const goCode = generateGoFromPrograms([checked], {
    packageName: "guards",
    fileSlug: "clamp_test",
  });
  assert.match(goCode, /package guards/);
  assert.match(goCode, /type NonZeroNat struct \{\n\tValue uint64 `json:"value"`\n\}/);
  assert.match(goCode, /func CheckNonZeroNat\(value uint64\) \(NonZeroNat, bool\)/);
  assert.match(goCode, /func _owlNatSub_clamp_test\(a, b uint64\) uint64/);
  assert.match(goCode, /return _owlNatSub_clamp_test\(a, b\)/);
});

test("MR !264 dual-mode Go package generates consistent conflict-free Go code", () => {
  const pkgDir = path.resolve("examples/go_reconcile");
  const expectedFiles = [
    "reconcile_policy_hoo.gen.go",
    "worker_inline_hoo.gen.go",
    "hoo_inline.gen.go",
  ];
  for (const f of expectedFiles) {
    assert.equal(fs.existsSync(path.join(pkgDir, f)), true, `Missing ${f}`);
  }
  const policyGo = fs.readFileSync(path.join(pkgDir, "reconcile_policy_hoo.gen.go"), "utf8");
  assert.match(policyGo, /_owlNatAdd_reconcile_policy_hoo/);
  const workerGenGo = fs.readFileSync(path.join(pkgDir, "worker_inline_hoo.gen.go"), "utf8");
  assert.match(workerGenGo, /\t_arg0 uint64/);
  assert.match(workerGenGo, /!\(\(minReserveMs <= remainingMs\)\)/);

  // Verify no duplicate top-level type or function declarations across all non-test .go files
  const nonTestGoFiles = fs
    .readdirSync(pkgDir)
    .filter((f) => f.endsWith(".go") && !f.endsWith("_test.go"))
    .sort();
  const seenTypes = new Map<string, string>();
  const seenFuncs = new Map<string, string>();

  for (const file of nonTestGoFiles) {
    const text = fs.readFileSync(path.join(pkgDir, file), "utf8");
    assert.match(text, /^package reconcile$/m, `${file} should belong to package reconcile`);
    const bal = countDelimBalance(text);
    assert.equal(bal.braces, 0, `${file} has unbalanced braces`);
    assert.equal(bal.parens, 0, `${file} has unbalanced parens`);

    // Strip raw backtick strings and comments so only actual Go top-level declarations are scanned
    const goOnly = text
      .replace(/\/\*[\s\S]*?\*\//g, "")
      .replace(/\/\/[^\n]*/g, "")
      .replace(/`[^`]*`/g, "");
    for (const m of goOnly.matchAll(/^type\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm)) {
      const name = m[1]!;
      assert.equal(
        seenTypes.has(name),
        false,
        `Duplicate type '${name}' in ${file} and ${seenTypes.get(name)}`,
      );
      seenTypes.set(name, file);
    }
    for (const m of goOnly.matchAll(/^func\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[|\()/gm)) {
      const name = m[1]!;
      assert.equal(
        seenFuncs.has(name),
        false,
        `Duplicate func '${name}' in ${file} and ${seenFuncs.get(name)}`,
      );
      seenFuncs.set(name, file);
    }
  }

  // CLI --check passes cleanly on examples/go_reconcile and default scan never pollutes std/
  const cliCheck = spawnSync("node", ["scripts/gen_hoo_go.mts", "--check", "examples/go_reconcile"], {
    encoding: "utf8",
  });
  assert.equal(cliCheck.status, 0, cliCheck.stderr || cliCheck.stdout);

  const defaultRun = spawnSync("node", ["scripts/gen_hoo_go.mts", "--check"], {
    encoding: "utf8",
  });
  assert.equal(defaultRun.status, 0, defaultRun.stderr || defaultRun.stdout);
  const stdGenGo = fs.readdirSync(path.resolve("std")).filter((f) => f.endsWith(".gen.go"));
  assert.deepEqual(stdGenGo, []);

  // Run `go test ./...` inside examples/go_reconcile if Go toolchain is installed
  const goVersion = spawnSync("go", ["version"], { encoding: "utf8" });
  if (goVersion.status === 0) {
    const goTest = spawnSync("go", ["test", "./..."], {
      cwd: pkgDir,
      encoding: "utf8",
    });
    assert.equal(goTest.status, 0, goTest.stderr || goTest.stdout);
  }
});

test("Go codegen rejects intra-module exported symbol collision (enum FixedPolicy vs fn fixedPolicy)", () => {
  const checked = inspectHoo(`
    enum FixedPolicy { Charged(points: Nat), Free, Prepaid }
    fn fixedPolicy(alreadyPaid: Bool, enabled: Bool, price: Nat) -> FixedPolicy {
      if alreadyPaid { FixedPolicy.Prepaid } else {
        if enabled { FixedPolicy.Charged(price) } else { FixedPolicy.Free }
      }
    }
  `);
  assert.throws(
    () =>
      generateGoFromPrograms([checked], {
        packageName: "charging",
        sourceName: "Charging.hoo",
      }),
    (err: unknown) =>
      err instanceof OwlError &&
      err.phase === "Codegen" &&
      err.message.includes("FixedPolicy") &&
      err.message.includes("enum FixedPolicy") &&
      err.message.includes("fn fixedPolicy"),
  );
});

test("Go codegen detects derived variant, proof-helper, and struct-field collisions", () => {
  const variantCollision = inspectHoo(`
    enum Policy { Fixed }
    fn policyFixed() -> Nat { 0n }
  `);
  assert.throws(
    () => generateGoFromPrograms([variantCollision], { packageName: "billing" }),
    (err: unknown) =>
      err instanceof OwlError &&
      err.phase === "Codegen" &&
      err.message.includes("PolicyFixed") &&
      err.message.includes("enum Policy (variant Fixed)") &&
      err.message.includes("fn policyFixed"),
  );

  const proofHelperCollision = inspectHoo(`
    fn settle(x: Nat, prf: x >= 1n) -> Nat { x }
    fn checkSettle(x: Nat) -> Bool { x >= 1n }
  `);
  assert.throws(
    () => generateGoFromPrograms([proofHelperCollision], { packageName: "billing" }),
    (err: unknown) =>
      err instanceof OwlError &&
      err.phase === "Codegen" &&
      err.message.includes("CheckSettle") &&
      err.message.includes("fn settle") &&
      err.message.includes("fn checkSettle"),
  );

  const fieldCollision = inspectHoo(`
    type BadPair = { value: Nat, Value: Nat }
  `);
  assert.throws(
    () => generateGoFromPrograms([fieldCollision], { packageName: "billing" }),
    (err: unknown) =>
      err instanceof OwlError &&
      err.phase === "Codegen" &&
      err.message.includes("Value") &&
      err.message.includes("BadPair"),
  );
});

test("Go codegen does not false-positive when Prop inductive shares Go exported name with fn", () => {
  const checked = inspectHoo(`
    inductive MyLe(a: Nat, b: Nat) : Prop {
      Base(prf: a == b),
    }
    fn myLe(a: Nat, b: Nat) -> Bool { a == b }
  `);
  const goCode = generateGoFromPrograms([checked], { packageName: "props" });
  assert.match(goCode, /^func MyLe\(a uint64, b uint64\) bool/m);
});

test("clean-dir multi-file Go package cast deduplicates imports regardless of order and catches cross-file collisions", () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-go-pkg-test-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "go.mod"), "module example.com/owltest\n\ngo 1.22\n", "utf8");
    fs.writeFileSync(
      path.join(tmpDir, "Zeta.hoo"),
      [
        "//go:package billing",
        "type SharedCap = { limit: Nat }",
        "fn clampCap(x: Nat, c: SharedCap) -> Nat {",
        "  if x <= c.limit { x } else { c.limit }",
        "}",
        "",
      ].join("\n"),
      "utf8",
    );
    fs.writeFileSync(
      path.join(tmpDir, "Alpha.hoo"),
      [
        "//go:package billing",
        'import { SharedCap, clampCap } from "./Zeta.hoo"',
        "fn applyAlpha(x: Nat) -> Nat {",
        "  clampCap(x, { limit: 10n })",
        "}",
        "",
      ].join("\n"),
      "utf8",
    );

    const cliPath = path.resolve("src/cli.mts");
    const firstCast = spawnSync(process.execPath, [cliPath, "cast", "--go", tmpDir], {
      encoding: "utf8",
    });
    assert.equal(firstCast.status, 0, firstCast.stderr || firstCast.stdout);

    const checkCast = spawnSync(process.execPath, [cliPath, "cast", "--go", "--check", tmpDir], {
      encoding: "utf8",
    });
    assert.equal(checkCast.status, 0, checkCast.stderr || checkCast.stdout);

    const alphaGo = fs.readFileSync(path.join(tmpDir, "Alpha_hoo.gen.go"), "utf8");
    assert.doesNotMatch(alphaGo, /^type SharedCap\b/m);
    assert.doesNotMatch(alphaGo, /^func ClampCap\b/m);
    assert.match(alphaGo, /^func ApplyAlpha\b/m);

    const goVersion = spawnSync("go", ["version"], { encoding: "utf8" });
    if (goVersion.status === 0) {
      const goBuild = spawnSync("go", ["build", "./..."], {
        cwd: tmpDir,
        encoding: "utf8",
      });
      assert.equal(goBuild.status, 0, goBuild.stderr || goBuild.stdout);
    }

    // Cross-file collision with different Owl casing mapping to same Go symbol
    fs.writeFileSync(
      path.join(tmpDir, "Conflict.hoo"),
      ["//go:package billing", "fn sharedCap() -> Nat { 0n }", ""].join("\n"),
      "utf8",
    );
    const caseCollision = spawnSync(process.execPath, [cliPath, "cast", "--go", tmpDir], {
      encoding: "utf8",
    });
    assert.notEqual(caseCollision.status, 0);
    const caseOut = `${caseCollision.stdout}\n${caseCollision.stderr}`;
    assert.match(caseOut, /'SharedCap'/);
    assert.match(caseOut, /'type SharedCap' \(Zeta\.hoo\)/);
    assert.match(caseOut, /'fn sharedCap' \(Conflict\.hoo\)/);

    // Cross-file collision with identical Owl declaration name without import
    fs.writeFileSync(
      path.join(tmpDir, "Conflict.hoo"),
      ["//go:package billing", "fn applyAlpha() -> Nat { 1n }", ""].join("\n"),
      "utf8",
    );
    const sameNameCollision = spawnSync(process.execPath, [cliPath, "cast", "--go", tmpDir], {
      encoding: "utf8",
    });
    assert.notEqual(sameNameCollision.status, 0);
    const sameNameOut = `${sameNameCollision.stdout}\n${sameNameCollision.stderr}`;
    assert.match(sameNameOut, /'ApplyAlpha'/);
    assert.match(sameNameOut, /'fn applyAlpha' \(Alpha\.hoo\)/);
    assert.match(sameNameOut, /'fn applyAlpha' \(Conflict\.hoo\)/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
