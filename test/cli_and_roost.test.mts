import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { pathToFileURL } from "node:url";

const rootDir = path.resolve(".");
const distCliPath = path.join(rootDir, "dist", "cli.mjs");
const distIndexPath = path.join(rootDir, "dist", "index.mjs");

function ensureBuiltDist(): void {
  if (!fs.existsSync(distCliPath) || !fs.existsSync(distIndexPath)) {
    const buildRes = spawnSync("node", ["scripts/build_npm.mts"], {
      cwd: rootDir,
      encoding: "utf8",
    });
    assert.equal(buildRes.status, 0, buildRes.stderr || buildRes.stdout);
  }
}

test("Roost.toml & built owl CLI (init, check, cast, cast --check) and compiled dist/index.mjs runtime", async () => {
  ensureBuiltDist();

  const verRes = spawnSync("node", [distCliPath, "--version"], { encoding: "utf8" });
  assert.equal(verRes.status, 0, verRes.stderr);
  assert.equal(verRes.stdout.trim(), "0.2.1");

  const helpRes = spawnSync("node", [distCliPath, "--help"], { encoding: "utf8" });
  assert.equal(helpRes.status, 0, helpRes.stderr);
  assert.match(helpRes.stdout, /owl cast/);

  const builtMod = (await import(pathToFileURL(distIndexPath).href)) as {
    hoo: (code: string) => Record<string, unknown>;
    parseRoostToml: (text: string) => {
      readonly roost: { readonly name: string; readonly include: ReadonlyArray<string> };
      readonly cast: { readonly dts: boolean; readonly go: boolean; readonly pelletIr: boolean };
    };
  };

  const Escrow = builtMod.hoo(`
    fn addBounded(a: Nat, b: Nat, prf: b <= 10n) -> Nat { a + b }
    law bounded_ok(a: Nat, b: Nat, prf: b <= 10n) : addBounded(a, b, prf) >= a {
      by linear
    }
  `) as {
    addBounded: ((a: bigint, b: bigint, prf: unknown) => bigint) & {
      check: (a: bigint, b: bigint) => unknown;
    };
  };
  const okPrf = Escrow.addBounded.check(5n, 3n);
  assert.ok(okPrf !== null);
  assert.equal(Escrow.addBounded(5n, 3n, okPrf), 8n);
  assert.equal(Escrow.addBounded.check(5n, 11n), null);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "owl-cli-test-"));
  try {
    const initRes = spawnSync("node", [distCliPath, "init"], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(initRes.status, 0, initRes.stderr || initRes.stdout);
    const roostPath = path.join(tmpDir, "Roost.toml");
    assert.equal(fs.existsSync(roostPath), true);

    const parsedRoost = builtMod.parseRoostToml(fs.readFileSync(roostPath, "utf8"));
    assert.equal(parsedRoost.cast.dts, true);
    assert.equal(parsedRoost.cast.go, true);

    // Enable pellet_ir in Roost.toml and add both a .hoo module and an inline .go file
    fs.writeFileSync(
      roostPath,
      [
        "[roost]",
        'name = "demo-guard"',
        'version = "0.1.0"',
        'include = ["."]',
        "",
        "[cast]",
        "dts = true",
        "go = true",
        "pellet_ir = true",
        "lean = false",
        "",
      ].join("\n"),
      "utf8",
    );

    fs.writeFileSync(
      path.join(tmpDir, "guard.hoo"),
      [
        "//go:package guardpkg",
        "fn decrSafe(n: Nat, prf: n >= 1n) -> Nat { n - 1n }",
        "law decr_lt(n: Nat, prf: n >= 1n) : decrSafe(n, prf) + 1n === n { by linear }",
      ].join("\n"),
      "utf8",
    );

    fs.writeFileSync(
      path.join(tmpDir, "worker.go"),
      [
        "package guardpkg",
        "",
        "var _ = hooInline(`",
        "fn clampQuota(q: Nat) -> Nat { if q > 100n { 100n } else { q } }",
        "law clamp_ok(q: Nat) : clampQuota(q) <= 100n { by linear }",
        "`)",
      ].join("\n"),
      "utf8",
    );

    const checkRes = spawnSync("node", [distCliPath, "check"], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(checkRes.status, 0, checkRes.stderr || checkRes.stdout);
    assert.match(checkRes.stdout, /Checked 2 module\(s\), 2 law\(s\) verified/);

    const castRes = spawnSync("node", [distCliPath, "cast"], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(castRes.status, 0, castRes.stderr || castRes.stdout);
    assert.match(castRes.stdout, /Cast 5 pellet\(s\)/);

    const castTsBigRes = spawnSync("node", [distCliPath, "cast", "--ts", "--go", "--go-bigint"], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(castTsBigRes.status, 0, castTsBigRes.stderr || castTsBigRes.stdout);
    assert.equal(fs.existsSync(path.join(tmpDir, "guard_hoo.gen.mts")), true);
    assert.match(fs.readFileSync(path.join(tmpDir, "guard_hoo.gen.go"), "utf8"), /"math\/big"/);
    assert.match(fs.readFileSync(path.join(tmpDir, "worker_inline_hoo.gen.go"), "utf8"), /"math\/big"/);

    // Restore fixed-mode Go pellets before checking Roost.toml-driven cast --check
    const restoreGoRes = spawnSync("node", [distCliPath, "cast", "--go"], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(restoreGoRes.status, 0, restoreGoRes.stderr || restoreGoRes.stdout);

    assert.equal(fs.existsSync(path.join(tmpDir, "guard.d.hoo.ts")), true);
    assert.equal(fs.existsSync(path.join(tmpDir, "guard.pellet.json")), true);
    assert.equal(fs.existsSync(path.join(tmpDir, "guard_hoo.gen.go")), true);
    assert.equal(fs.existsSync(path.join(tmpDir, "worker_inline_hoo.gen.go")), true);
    assert.equal(fs.existsSync(path.join(tmpDir, "hoo_inline.gen.go")), true);

    const pelletIr = JSON.parse(fs.readFileSync(path.join(tmpDir, "guard.pellet.json"), "utf8")) as {
      format: string;
      declOrder: string[];
      laws: Array<{ name: string }>;
    };
    assert.equal(pelletIr.format, "owl-pellet/v1");
    assert.deepEqual(pelletIr.declOrder, ["decrSafe", "decr_lt"]);
    assert.equal(pelletIr.laws[0]?.name, "decr_lt");

    const checkCastRes = spawnSync("node", [distCliPath, "cast", "--check"], {
      cwd: tmpDir,
      encoding: "utf8",
    });
    assert.equal(checkCastRes.status, 0, checkCastRes.stderr || checkCastRes.stdout);
    assert.match(checkCastRes.stdout, /Verified 5 pellet\(s\) up to date/);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
