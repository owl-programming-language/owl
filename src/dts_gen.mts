import fs from "node:fs";
import path from "node:path";
import type { CoreTerm } from "./ast.mts";
import type { OwlModuleMeta } from "./module.mts";
import {
  applyClosure,
  dummyInstantiateRecordFields,
  evalCore,
  makeNeutralVar,
  type GlobalEnv,
  type Value,
} from "./nbe.mts";

function findRepoIndexImport(hooFilePath: string): string {
  let dir = path.dirname(path.resolve(hooFilePath));
  for (let depth = 0; depth < 12; depth++) {
    const candidate = path.join(dir, "src", "index.mts");
    if (fs.existsSync(candidate)) {
      let rel = path.relative(path.dirname(path.resolve(hooFilePath)), candidate);
      rel = rel.split(path.sep).join("/");
      if (!rel.startsWith(".")) {
        rel = `./${rel}`;
      }
      return rel;
    }
    const parent = path.dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return "owl-prototype";
}

function renderValueType(
  val: Value,
  localTypeNames: ReadonlyMap<number, string>,
  exportedSet: ReadonlySet<string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, import("./nbe.mts").GlobalEnumDef>,
  depth = 0,
): string {
  switch (val.tag) {
    case "VPrimType":
      switch (val.kind) {
        case "Nat":
        case "Int":
          return "bigint";
        case "Bool":
          return "boolean";
        case "String":
          return "string";
        case "Unit":
          return "void";
      }
    case "VSort":
      return "unknown";
    case "VRecordType": {
      const inst = dummyInstantiateRecordFields(val, depth).filter(
        (f) => !f.isProp && f.ty.tag !== "VEqType" && f.ty.tag !== "VSort",
      );
      if (inst.length === 0) return "{}";
      const parts = inst.map(
        (f, idx) =>
          `readonly ${f.name}: ${renderValueType(f.ty, localTypeNames, exportedSet, globals, enumDefs, depth + idx + 1)}`,
      );
      return `{ ${parts.join("; ")} }`;
    }
    case "VEnumType": {
      if (exportedSet.has(val.enumName)) {
        if (val.typeArgs.length > 0) {
          const renderedArgs = val.typeArgs.map((a) =>
            renderValueType(a, localTypeNames, exportedSet, globals, enumDefs, depth),
          );
          return `${val.enumName}<${renderedArgs.join(", ")}>`;
        }
        return val.enumName;
      }
      const ed = enumDefs.get(val.enumName);
      if (!ed) return "unknown";
      return ed.variants
        .map((v) => {
          if (v.fields.length === 0) {
            return `{ readonly tag: ${JSON.stringify(v.name)} }`;
          }
          const fParts = v.fields.map((f) => {
            const ft = evalCore(val.typeArgs, globals, f.ty);
            return `readonly ${f.name}: ${renderValueType(ft, localTypeNames, exportedSet, globals, enumDefs, depth)}`;
          });
          return `{ readonly tag: ${JSON.stringify(v.name)}; ${fParts.join("; ")} }`;
        })
        .join(" | ");
    }
    case "VPi": {
      const dom = renderValueType(val.domain, localTypeNames, exportedSet, globals, enumDefs, depth);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const codVal = applyClosure(val.codomain, fresh);
      const cod = renderValueType(codVal, localTypeNames, exportedSet, globals, enumDefs, depth + 1);
      const paramName = val.name === "_" || !/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(val.name) ? "arg" : val.name;
      return `(${paramName}: ${dom}) => ${cod}`;
    }
    case "VNeutral": {
      if (val.neu.tag === "NVar") {
        const mapped = localTypeNames.get(val.neu.level);
        if (mapped) return mapped;
      }
      return "unknown";
    }
    default:
      return "unknown";
  }
}

function renderCoreType(
  term: CoreTerm,
  env: ReadonlyArray<Value>,
  localTypeNames: ReadonlyMap<number, string>,
  exportedSet: ReadonlySet<string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, import("./nbe.mts").GlobalEnumDef>,
): string {
  if (term.tag === "Global" && exportedSet.has(term.name)) {
    const entry = globals.get(term.name);
    if (entry?.tag === "TypeAlias") {
      return term.name;
    }
  }
  if (term.tag === "EnumType" && exportedSet.has(term.enumName)) {
    if (term.typeArgs && term.typeArgs.length > 0) {
      const renderedArgs = term.typeArgs.map((a) =>
        renderCoreType(a, env, localTypeNames, exportedSet, globals, enumDefs),
      );
      return `${term.enumName}<${renderedArgs.join(", ")}>`;
    }
    return term.enumName;
  }
  if (term.tag === "RecordType") {
    const dataFields: string[] = [];
    const curEnv = [...env];
    for (const f of term.fields) {
      const fVal = evalCore(curEnv, globals, f.ty);
      if (!f.isProp && fVal.tag !== "VEqType" && fVal.tag !== "VSort") {
        dataFields.push(
          `readonly ${f.name}: ${renderCoreType(f.ty, curEnv, localTypeNames, exportedSet, globals, enumDefs)}`,
        );
      }
      curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
    }
    if (dataFields.length === 0) return "{}";
    return `{ ${dataFields.join("; ")} }`;
  }
  if (term.tag === "Var") {
    const val = env[env.length - 1 - term.index];
    if (val?.tag === "VNeutral" && val.neu.tag === "NVar") {
      const mapped = localTypeNames.get(val.neu.level);
      if (mapped) return mapped;
    }
  }
  const v = evalCore(env, globals, term);
  return renderValueType(v, localTypeNames, exportedSet, globals, enumDefs, env.length);
}

export function generateHooDts(meta: OwlModuleMeta, hooFilePath: string): string {
  const { checked } = meta;
  const exportedSet = new Set(checked.declOrder);
  const indexImport = findRepoIndexImport(hooFilePath);

  const lines: string[] = [
    "// Auto-generated by Owl (.hoo -> .d.hoo.ts). Do not edit manually.",
    `import type { OwlModuleMeta, OwlProof } from ${JSON.stringify(indexImport)};`,
    "",
  ];

  const typeEntries: Array<{ readonly name: string }> = [];
  const valueExportNames: string[] = [];
  let hasProofFn = false;

  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (!entry) continue;

    if (entry.tag === "TypeAlias") {
      typeEntries.push({ name });
      const rendered = renderValueType(entry.value, new Map(), exportedSet, checked.globals, checked.enumDefs, 0);
      lines.push(`export type ${name} = ${rendered};`);
      lines.push("");
    } else if (entry.tag === "Enum") {
      if (entry.params.length === 0) {
        typeEntries.push({ name });
      }
      valueExportNames.push(name);
      const enumEnv: Value[] = [];
      const enumLocalTypeNames = new Map<number, string>();
      const enumTpNames: string[] = [];
      for (let i = 0; i < entry.params.length; i++) {
        const tp = `T${i}`;
        enumTpNames.push(tp);
        enumLocalTypeNames.set(i, tp);
        enumEnv.push(makeNeutralVar(i, tp, { tag: "VSort", level: 1 }));
      }
      const tpClause = enumTpNames.length > 0 ? `<${enumTpNames.join(", ")}>` : "";

      const unionMembers = entry.variants.map((v) => {
        if (v.fields.length === 0) {
          return `{ readonly tag: ${JSON.stringify(v.name)} }`;
        }
        const fParts = v.fields.map((f) => {
          const tsTy = renderCoreType(f.ty, enumEnv, enumLocalTypeNames, exportedSet, checked.globals, checked.enumDefs);
          return `readonly ${f.name}: ${tsTy}`;
        });
        return `{ readonly tag: ${JSON.stringify(v.name)}; ${fParts.join("; ")} }`;
      });
      lines.push(`export type ${name}${tpClause} = ${unionMembers.join(" | ")};`);
      const ctorProps = entry.variants.map((v) => {
        if (v.fields.length === 0) {
          return `  readonly ${v.name}: { readonly tag: ${JSON.stringify(v.name)} };`;
        }
        const renderedFields = v.fields.map((f) => ({
          name: f.name,
          tsTy: renderCoreType(f.ty, enumEnv, enumLocalTypeNames, exportedSet, checked.globals, checked.enumDefs),
        }));
        const argsStr = renderedFields.map((rf) => `${rf.name}: ${rf.tsTy}`).join(", ");
        const usedTps = enumTpNames.filter((tp) =>
          renderedFields.some((rf) => new RegExp(`\\b${tp}\\b`).test(rf.tsTy)),
        );
        const ctorTp = usedTps.length > 0 ? `<${usedTps.join(", ")}>` : "";
        const retStruct = `{ readonly tag: ${JSON.stringify(v.name)}; ${renderedFields.map((rf) => `readonly ${rf.name}: ${rf.tsTy}`).join("; ")} }`;
        return `  readonly ${v.name}: ${ctorTp}(${argsStr}) => ${retStruct};`;
      });
      lines.push(`export declare const ${name}: {\n${ctorProps.join("\n")}\n};`);
      lines.push("");
    } else if (entry.tag === "Fn") {
      valueExportNames.push(name);
      const fnGlobals = entry.moduleGlobals ?? checked.globals;
      const env: Value[] = [];
      const localTypeNames = new Map<number, string>();
      const typeParams: string[] = [];
      const dataArgs: string[] = [];
      let hasProof = false;

      for (let i = 0; i < entry.params.length; i++) {
        const p = entry.params[i]!;
        const domVal = evalCore(env, fnGlobals, p.ty);
        if (p.ty.tag === "Sort") {
          const tpName = `T${typeParams.length}`;
          typeParams.push(tpName);
          localTypeNames.set(i, tpName);
          env.push(makeNeutralVar(i, tpName, domVal));
        } else if (p.isProp) {
          hasProof = true;
          env.push(makeNeutralVar(i, p.name, domVal));
        } else {
          const tsTy = renderCoreType(p.ty, env, localTypeNames, exportedSet, fnGlobals, checked.enumDefs);
          dataArgs.push(`${p.name}: ${tsTy}`);
          env.push(makeNeutralVar(i, p.name, domVal));
        }
      }

      const retTs = renderCoreType(entry.retType, env, localTypeNames, exportedSet, fnGlobals, checked.enumDefs);
      const tpClause = typeParams.length > 0 ? `<${typeParams.join(", ")}>` : "";

      if (hasProof) {
        hasProofFn = true;
        const callArgs = [...dataArgs, `prf: OwlProof<${JSON.stringify(name)}>`].join(", ");
        const checkArgs = dataArgs.join(", ");
        lines.push(`export declare const ${name}: (`);
        lines.push(`  (${tpClause}(${callArgs}) => ${retTs}) & {`);
        lines.push(`    readonly check: ${tpClause}(${checkArgs}) => OwlProof<${JSON.stringify(name)}> | null;`);
        lines.push(`    readonly try: ${tpClause}(${checkArgs}) => ${retTs} | null;`);
        lines.push(`  }`);
        lines.push(`);`);
      } else {
        lines.push(`export declare function ${name}${tpClause}(${dataArgs.join(", ")}): ${retTs};`);
      }
      lines.push("");
    }
  }

  if (!hasProofFn) {
    lines[1] = `import type { OwlModuleMeta } from ${JSON.stringify(indexImport)};`;
  }

  const typeMapFields = typeEntries.map((t) => `  readonly ${t.name}: ${t.name};`);
  lines.push(
    typeMapFields.length > 0
      ? `export interface $Types {\n${typeMapFields.join("\n")}\n}`
      : `export type $Types = Record<string, never>;`,
  );
  lines.push("export declare const $types: $Types;");
  lines.push("export declare const __owlMeta: OwlModuleMeta;");
  lines.push("");

  const defaultProps = [
    ...valueExportNames.map((n) => `  readonly ${n}: typeof ${n};`),
    "  readonly $types: $Types;",
  ];
  lines.push(`declare const _default: {\n${defaultProps.join("\n")}\n};`);
  lines.push("export default _default;");
  lines.push("");

  return lines.join("\n");
}
