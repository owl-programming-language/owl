import fs from "node:fs";
import path from "node:path";
import { compileHooFileToLean, generateLeanFromHoo } from "../src/lean_gen.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";

const args = process.argv.slice(2).filter((a) => a !== "--");
if (args.length === 0) {
  console.error("Usage: node scripts/gen_hoo_lean.mts <file.hoo | file.go> [...]");
  process.exit(1);
}

for (const raw of args) {
  const abs = path.resolve(raw);
  if (!fs.existsSync(abs)) {
    throw new Error(`File not found: ${raw}`);
  }
  if (abs.endsWith(".hoo")) {
    const res = compileHooFileToLean(abs);
    fs.writeFileSync(res.outPath, res.leanCode, "utf8");
    console.log(`Generated ${path.relative(process.cwd(), res.outPath)}`);
  } else if (abs.endsWith(".go") || abs.endsWith(".ts") || abs.endsWith(".mts")) {
    const src = fs.readFileSync(abs, "utf8");
    const regions = extractHooRegions(src, { language: abs.endsWith(".go") ? "go" : "ts" });
    const combinedHoo = regions.map((r) => r.code).join("\n\n");
    const baseDir = path.dirname(abs);
    const leanCode = generateLeanFromHoo(combinedHoo, {
      moduleName: path.basename(abs),
      importResolver: (specifier) => {
        const target = path.resolve(baseDir, specifier);
        return {
          source: fs.readFileSync(target, "utf8"),
          canonicalId: target,
        };
      },
    });
    const stem = path.basename(abs).replace(/\.[^.]+$/, "");
    const outPath = path.join(baseDir, `${stem}_hoo.lean`);
    fs.writeFileSync(outPath, leanCode, "utf8");
    console.log(`Generated ${path.relative(process.cwd(), outPath)}`);
  } else {
    throw new Error(`Unsupported file type for hoo:lean: ${raw}`);
  }
}
