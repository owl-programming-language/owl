import fs from "node:fs";
import path from "node:path";

export interface RoostConfig {
  readonly roost: {
    readonly name: string;
    readonly version: string;
    readonly include: ReadonlyArray<string>;
  };
  readonly cast: {
    readonly dts: boolean;
    readonly ts: boolean;
    readonly go: boolean;
    readonly pelletIr: boolean;
    readonly lean: boolean;
    readonly goPackage?: string;
    readonly goInt?: "fixed" | "big";
  };
}

export interface LoadedRoost {
  readonly path: string;
  readonly config: RoostConfig;
}

export function DEFAULT_ROOST_TOML(projectName: string): string {
  return [
    "[roost]",
    `name = ${JSON.stringify(projectName)}`,
    'version = "0.2.2"',
    'include = ["."]',
    "",
    "[cast]",
    "dts = true",
    "ts = false",
    "go = true",
    "pellet_ir = false",
    "lean = false",
    "",
  ].join("\n");
}

function stripTomlComment(line: string): string {
  let quote: '"' | "'" | null = null;
  let escaped = false;
  for (let i = 0; i < line.length; i++) {
    const ch = line[i]!;
    if (quote === '"') {
      if (escaped) {
        escaped = false;
      } else if (ch === "\\") {
        escaped = true;
      } else if (ch === '"') {
        quote = null;
      }
      continue;
    }
    if (quote === "'") {
      if (ch === "'") {
        quote = null;
      }
      continue;
    }
    if (ch === '"' || ch === "'") {
      quote = ch;
      continue;
    }
    if (ch === "#") {
      return line.slice(0, i);
    }
  }
  return line;
}

function parseTomlString(raw: string): string {
  const s = raw.trim();
  if (s.startsWith('"') && s.endsWith('"') && s.length >= 2) {
    return JSON.parse(s) as string;
  }
  if (s.startsWith("'") && s.endsWith("'") && s.length >= 2) {
    return s.slice(1, -1);
  }
  throw new Error(`Invalid TOML string value: ${raw}`);
}

function parseTomlStringArray(raw: string): string[] {
  const s = raw.trim();
  if (!s.startsWith("[") || !s.endsWith("]")) {
    throw new Error(`Expected TOML string array, got: ${raw}`);
  }
  const inner = s.slice(1, -1).trim();
  if (!inner) return [];
  const items: string[] = [];
  let i = 0;
  while (i < inner.length) {
    while (i < inner.length && (inner[i] === " " || inner[i] === "\t" || inner[i] === "\n" || inner[i] === "\r" || inner[i] === ",")) {
      i += 1;
    }
    if (i >= inner.length) break;
    const ch = inner[i]!;
    if (ch === '"') {
      let end = i + 1;
      let esc = false;
      while (end < inner.length) {
        const c = inner[end]!;
        if (esc) esc = false;
        else if (c === "\\") esc = true;
        else if (c === '"') break;
        end += 1;
      }
      if (end >= inner.length || inner[end] !== '"') {
        throw new Error(`Unterminated string in TOML array: ${raw}`);
      }
      items.push(JSON.parse(inner.slice(i, end + 1)) as string);
      i = end + 1;
    } else if (ch === "'") {
      const end = inner.indexOf("'", i + 1);
      if (end === -1) {
        throw new Error(`Unterminated literal string in TOML array: ${raw}`);
      }
      items.push(inner.slice(i + 1, end));
      i = end + 1;
    } else {
      throw new Error(`Unexpected token in TOML string array near: ${inner.slice(i)}`);
    }
  }
  return items;
}

function parseTomlBool(raw: string): boolean {
  const s = raw.trim();
  if (s === "true") return true;
  if (s === "false") return false;
  throw new Error(`Expected TOML boolean, got: ${raw}`);
}

export function parseRoostToml(text: string): RoostConfig {
  let name = "owl-project";
  let version = "0.2.2";
  let include: string[] = ["."];
  let dts = true;
  let ts = false;
  let go = true;
  let pelletIr = false;
  let lean = false;
  let goPackage: string | undefined;
  let goInt: "fixed" | "big" | undefined;

  let section = "";
  const rawLines = text.split(/\r?\n/);

  for (let idx = 0; idx < rawLines.length; idx++) {
    const cleaned = stripTomlComment(rawLines[idx]!).trim();
    if (!cleaned) continue;

    if (cleaned.startsWith("[") && cleaned.endsWith("]")) {
      section = cleaned.slice(1, -1).trim();
      continue;
    }

    const eqIdx = cleaned.indexOf("=");
    if (eqIdx === -1) {
      throw new Error(`Invalid line in Roost.toml (${idx + 1}): ${cleaned}`);
    }

    const key = cleaned.slice(0, eqIdx).trim();
    let val = cleaned.slice(eqIdx + 1).trim();

    if (val.startsWith("[") && !val.endsWith("]")) {
      while (!val.endsWith("]") && idx + 1 < rawLines.length) {
        idx += 1;
        const cont = stripTomlComment(rawLines[idx]!).trim();
        if (cont) {
          val = `${val} ${cont}`;
        }
      }
    }

    if (section === "roost" || section === "") {
      if (key === "name") name = parseTomlString(val);
      else if (key === "version") version = parseTomlString(val);
      else if (key === "include") include = parseTomlStringArray(val);
    } else if (section === "cast") {
      if (key === "dts") dts = parseTomlBool(val);
      else if (key === "ts") ts = parseTomlBool(val);
      else if (key === "go") go = parseTomlBool(val);
      else if (key === "pellet_ir" || key === "pelletIr") pelletIr = parseTomlBool(val);
      else if (key === "lean") lean = parseTomlBool(val);
      else if (key === "go_package" || key === "goPackage") goPackage = parseTomlString(val);
      else if (key === "go_int" || key === "goInt") {
        const rawMode = parseTomlString(val);
        if (rawMode !== "fixed" && rawMode !== "big") {
          throw new Error(`Invalid cast.go_int value '${rawMode}' (expected "fixed" or "big")`);
        }
        goInt = rawMode;
      }
    }
  }

  return {
    roost: { name, version, include },
    cast: {
      dts,
      ts,
      go,
      pelletIr,
      lean,
      ...(goPackage !== undefined ? { goPackage } : {}),
      ...(goInt !== undefined ? { goInt } : {}),
    },
  };
}

export function loadRoostConfig(cwd = process.cwd()): LoadedRoost | null {
  let dir = path.resolve(cwd);
  for (let depth = 0; depth < 24; depth++) {
    const candidate = path.join(dir, "Roost.toml");
    if (fs.existsSync(candidate) && fs.statSync(candidate).isFile()) {
      const content = fs.readFileSync(candidate, "utf8");
      return { path: candidate, config: parseRoostToml(content) };
    }
    const parent = path.dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return null;
}
