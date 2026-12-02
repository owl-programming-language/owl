import fs from "node:fs";
import path from "node:path";
import type { CoreTerm } from "./ast.mts";
import type { OwlModuleMeta } from "./module.mts";
import {
  applyClosure,
  dummyInstantiateRecordFields,
  evalCore,
  makeNeutralVar,
  type GlobalEnumDef,
  type GlobalEnv,
  type Value,
} from "./nbe.mts";

export function findOwlTypesImport(hooFilePath: string): string {
  let dir = path.dirname(path.resolve(hooFilePath));
  for (let depth = 0; depth < 12; depth++) {
    const pkgPath = path.join(dir, "package.json");
    if (fs.existsSync(pkgPath)) {
      try {
        const pkg = JSON.parse(fs.readFileSync(pkgPath, "utf8")) as {
          readonly name?: string;
          readonly dependencies?: Readonly<Record<string, string>>;
          readonly devDependencies?: Readonly<Record<string, string>>;
        };
        if (pkg.name === "owl-lang") {
          return "owl-lang";
        }
        const deps = { ...pkg.dependencies, ...pkg.devDependencies };
        if (deps["owl-lang"] && !deps["@owl-lang/owl"]) {
          return "owl-lang";
        }
        if (pkg.name === "@owl-lang/owl" || deps["@owl-lang/owl"]) {
          return "@owl-lang/owl";
        }
      } catch {
        // ignore malformed package.json and continue walking up
      }
    }
    const parent = path.dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return "@owl-lang/owl";
}

function resolveEnumByIdOrName(
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  enumName: string,
  enumId?: string,
): GlobalEnumDef | undefined {
  if (enumId !== undefined) {
    const byId = enumDefs.get(enumId);
    if (byId) return byId;
  }
  return enumDefs.get(enumName);
}

function collectReferencedEnumsInValue(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visitedEnums: Set<string>,
  collected: Map<string, GlobalEnumDef>,
  depth = 0,
): void {
  switch (val.tag) {
    case "VRecordType": {
      const inst = dummyInstantiateRecordFields(val, depth);
      for (let i = 0; i < inst.length; i++) {
        collectReferencedEnumsInValue(inst[i]!.ty, globals, enumDefs, visitedEnums, collected, depth + i + 1);
      }
      return;
    }
    case "VEnumType": {
      const ed = resolveEnumByIdOrName(enumDefs, val.enumName, val.enumId);
      const key = val.enumId ?? ed?.enumId ?? val.enumName;
      if (ed && !visitedEnums.has(key)) {
        visitedEnums.add(key);
        collected.set(key, ed);
        const enumEnv: Value[] = ed.params.map((p, i) =>
          p.ty.tag === "Sort"
            ? makeNeutralVar(i, p.name, { tag: "VSort", level: 1 })
            : makeNeutralVar(i, p.name, evalCore([], globals, p.ty)),
        );
        for (const v of ed.variants) {
          const curEnv = [...enumEnv];
          for (const f of v.fields) {
            const ft = evalCore(curEnv, globals, f.ty);
            if (!f.implicit && !f.isProp && ft.tag !== "VEqType") {
              collectReferencedEnumsInValue(ft, globals, enumDefs, visitedEnums, collected, depth + curEnv.length);
            }
            curEnv.push(makeNeutralVar(curEnv.length, f.name, ft));
          }
        }
      }
      for (const ta of val.typeArgs) {
        collectReferencedEnumsInValue(ta, globals, enumDefs, visitedEnums, collected, depth);
      }
      return;
    }
    case "VPi": {
      collectReferencedEnumsInValue(val.domain, globals, enumDefs, visitedEnums, collected, depth);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const cod = applyClosure(val.codomain, fresh);
      collectReferencedEnumsInValue(cod, globals, enumDefs, visitedEnums, collected, depth + 1);
      return;
    }
  }
}

export function renderValueType(
  val: Value,
  localTypeNames: ReadonlyMap<number, string>,
  namedEnumTypes: ReadonlyMap<string, string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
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
          `readonly ${f.name}: ${renderValueType(f.ty, localTypeNames, namedEnumTypes, globals, enumDefs, depth + idx + 1)}`,
      );
      return `{ ${parts.join("; ")} }`;
    }
    case "VEnumType": {
      const ed = resolveEnumByIdOrName(enumDefs, val.enumName, val.enumId);
      const enumKey = val.enumId ?? ed?.enumId ?? val.enumName;
      const mappedName = namedEnumTypes.get(enumKey) ?? namedEnumTypes.get(val.enumName);
      if (mappedName) {
        const sortIndices = ed
          ? ed.params.map((p, i) => (p.ty.tag === "Sort" ? i : -1)).filter((i) => i >= 0)
          : val.typeArgs.map((_, i) => i);
        const tsArgs = sortIndices
          .filter((i) => i < val.typeArgs.length)
          .map((i) => renderValueType(val.typeArgs[i]!, localTypeNames, namedEnumTypes, globals, enumDefs, depth));
        return tsArgs.length > 0 ? `${mappedName}<${tsArgs.join(", ")}>` : mappedName;
      }
      if (!ed) return "unknown";
      return ed.variants
        .map((v) => {
          const curEnv: Value[] = [...val.typeArgs.slice(0, ed.params.length)];
          const fParts: string[] = [];
          for (const f of v.fields) {
            const ft = evalCore(curEnv, globals, f.ty);
            if (!f.implicit && !f.isProp && ft.tag !== "VEqType") {
              fParts.push(
                `readonly ${f.name}: ${renderValueType(ft, localTypeNames, namedEnumTypes, globals, enumDefs, depth + curEnv.length)}`,
              );
            }
            curEnv.push(makeNeutralVar(curEnv.length, f.name, ft));
          }
          return fParts.length === 0
            ? `{ readonly tag: ${JSON.stringify(v.name)} }`
            : `{ readonly tag: ${JSON.stringify(v.name)}; ${fParts.join("; ")} }`;
        })
        .join(" | ");
    }
    case "VPi": {
      const dom = renderValueType(val.domain, localTypeNames, namedEnumTypes, globals, enumDefs, depth);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const codVal = applyClosure(val.codomain, fresh);
      const cod = renderValueType(codVal, localTypeNames, namedEnumTypes, globals, enumDefs, depth + 1);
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

export function renderCoreType(
  term: CoreTerm,
  env: ReadonlyArray<Value>,
  localTypeNames: ReadonlyMap<number, string>,
  exportedSet: ReadonlySet<string>,
  namedEnumTypes: ReadonlyMap<string, string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): string {
  if (term.tag === "Global" && exportedSet.has(term.name)) {
    const entry = globals.get(term.name);
    if (entry?.tag === "TypeAlias") {
      return term.name;
    }
  }
  if (term.tag === "EnumType") {
    const ed = resolveEnumByIdOrName(enumDefs, term.enumName, term.enumId);
    const enumKey = term.enumId ?? ed?.enumId ?? term.enumName;
    const mappedName = namedEnumTypes.get(enumKey) ?? namedEnumTypes.get(term.enumName);
    if (mappedName) {
      const args = term.typeArgs ?? [];
      const sortIndices = ed
        ? ed.params.map((p, i) => (p.ty.tag === "Sort" ? i : -1)).filter((i) => i >= 0)
        : args.map((_, i) => i);
      const tsArgs = sortIndices
        .filter((i) => i < args.length)
        .map((i) => renderCoreType(args[i]!, env, localTypeNames, exportedSet, namedEnumTypes, globals, enumDefs));
      if (tsArgs.length > 0) {
        return `${mappedName}<${tsArgs.join(", ")}>`;
      }
      return mappedName;
    }
  }
  if (term.tag === "RecordType") {
    const dataFields: string[] = [];
    const curEnv = [...env];
    for (const f of term.fields) {
      const fVal = evalCore(curEnv, globals, f.ty);
      if (!f.isProp && fVal.tag !== "VEqType" && fVal.tag !== "VSort") {
        dataFields.push(
          `readonly ${f.name}: ${renderCoreType(f.ty, curEnv, localTypeNames, exportedSet, namedEnumTypes, globals, enumDefs)}`,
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
  return renderValueType(v, localTypeNames, namedEnumTypes, globals, enumDefs, env.length);
}

export function renderEnumTypeAliasDef(
  tsName: string,
  ed: GlobalEnumDef,
  exportedSet: ReadonlySet<string>,
  namedEnumTypes: ReadonlyMap<string, string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): { readonly tpClause: string; readonly unionDef: string; readonly enumEnv: Value[]; readonly enumLocalTypeNames: Map<number, string>; readonly enumTpNames: string[] } {
  const enumEnv: Value[] = [];
  const enumLocalTypeNames = new Map<number, string>();
  const enumTpNames: string[] = [];
  for (let i = 0; i < ed.params.length; i++) {
    const p = ed.params[i]!;
    if (p.ty.tag === "Sort") {
      const tp = `T${enumTpNames.length}`;
      enumTpNames.push(tp);
      enumLocalTypeNames.set(i, tp);
      enumEnv.push(makeNeutralVar(i, tp, { tag: "VSort", level: 1 }));
    } else {
      const pTy = evalCore(enumEnv, globals, p.ty);
      enumEnv.push(makeNeutralVar(i, p.name, pTy));
    }
  }
  const tpClause = enumTpNames.length > 0 ? `<${enumTpNames.join(", ")}>` : "";
  const unionMembers = ed.variants.map((v) => {
    const curEnv = [...enumEnv];
    const fParts: string[] = [];
    for (const f of v.fields) {
      const fVal = evalCore(curEnv, globals, f.ty);
      if (!f.implicit && !f.isProp && fVal.tag !== "VEqType") {
        const tsTy = renderCoreType(f.ty, curEnv, enumLocalTypeNames, exportedSet, namedEnumTypes, globals, enumDefs);
        fParts.push(`readonly ${f.name}: ${tsTy}`);
      }
      curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
    }
    return fParts.length === 0
      ? `{ readonly tag: ${JSON.stringify(v.name)} }`
      : `{ readonly tag: ${JSON.stringify(v.name)}; ${fParts.join("; ")} }`;
  });
  return {
    tpClause,
    unionDef: `type ${tsName}${tpClause} = ${unionMembers.join(" | ")};`,
    enumEnv,
    enumLocalTypeNames,
    enumTpNames,
  };
}

export function collectModuleEnumTypes(checked: OwlModuleMeta["checked"]): {
  readonly exportedSet: Set<string>;
  readonly namedEnumTypes: Map<string, string>;
  readonly helperEnums: ReadonlyArray<{ readonly tsName: string; readonly def: GlobalEnumDef }>;
} {
  const exportedSet = new Set(checked.declOrder);
  const namedEnumTypes = new Map<string, string>();
  const usedTsTypeNames = new Set<string>();
  for (const name of checked.declOrder) {
    usedTsTypeNames.add(name);
    const entry = checked.globals.get(name);
    if (entry?.tag === "Enum") {
      const key = entry.enumId ?? entry.name;
      namedEnumTypes.set(key, name);
      namedEnumTypes.set(entry.name, name);
    }
  }

  const visitedEnums = new Set<string>();
  const referencedEnums = new Map<string, GlobalEnumDef>();
  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (!entry) continue;
    if (entry.tag === "TypeAlias") {
      collectReferencedEnumsInValue(entry.value, checked.globals, checked.enumDefs, visitedEnums, referencedEnums);
    } else if (entry.tag === "Enum") {
      visitedEnums.add(entry.enumId ?? entry.name);
      const enumEnv: Value[] = entry.params.map((p, i) =>
        p.ty.tag === "Sort"
          ? makeNeutralVar(i, p.name, { tag: "VSort", level: 1 })
          : makeNeutralVar(i, p.name, evalCore([], checked.globals, p.ty)),
      );
      for (const v of entry.variants) {
        const curEnv = [...enumEnv];
        for (const f of v.fields) {
          const ft = evalCore(curEnv, checked.globals, f.ty);
          collectReferencedEnumsInValue(ft, checked.globals, checked.enumDefs, visitedEnums, referencedEnums);
          curEnv.push(makeNeutralVar(curEnv.length, f.name, ft));
        }
      }
    } else if (entry.tag === "Fn") {
      const fnGlobals = entry.moduleGlobals ?? checked.globals;
      const env: Value[] = [];
      for (let i = 0; i < entry.params.length; i++) {
        const p = entry.params[i]!;
        const domVal = evalCore(env, fnGlobals, p.ty);
        if (!p.isProp && p.ty.tag !== "Sort" && !p.implicit) {
          collectReferencedEnumsInValue(domVal, fnGlobals, checked.enumDefs, visitedEnums, referencedEnums);
        }
        env.push(makeNeutralVar(i, p.name, domVal));
      }
      const retVal = evalCore(env, fnGlobals, entry.retType);
      collectReferencedEnumsInValue(retVal, fnGlobals, checked.enumDefs, visitedEnums, referencedEnums);
    }
  }

  const helperEnums: Array<{ readonly tsName: string; readonly def: GlobalEnumDef }> = [];
  for (const [key, ed] of referencedEnums) {
    if (namedEnumTypes.has(key)) continue;
    let candidate = `_Owl${ed.name}`;
    let idx = 1;
    while (usedTsTypeNames.has(candidate)) {
      candidate = `_Owl${ed.name}_${idx}`;
      idx += 1;
    }
    usedTsTypeNames.add(candidate);
    namedEnumTypes.set(key, candidate);
    if (!namedEnumTypes.has(ed.name)) {
      namedEnumTypes.set(ed.name, candidate);
    }
    helperEnums.push({ tsName: candidate, def: ed });
  }

  return { exportedSet, namedEnumTypes, helperEnums };
}

export function generateHooDts(meta: OwlModuleMeta, hooFilePath: string): string {
  const { checked } = meta;
  const indexImport = findOwlTypesImport(hooFilePath);
  const { exportedSet, namedEnumTypes, helperEnums } = collectModuleEnumTypes(checked);

  const lines: string[] = [
    "// Auto-generated by Owl (.hoo -> .d.hoo.ts). Do not edit manually.",
    `import type { OwlModuleMeta, OwlProof } from ${JSON.stringify(indexImport)};`,
    "",
  ];

  for (const { tsName, def } of helperEnums) {
    const rendered = renderEnumTypeAliasDef(tsName, def, exportedSet, namedEnumTypes, checked.globals, checked.enumDefs);
    lines.push(rendered.unionDef);
    lines.push("");
  }

  const typeEntries: Array<{ readonly name: string }> = [];
  const valueExportNames: string[] = [];
  let hasProofFn = false;

  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (!entry) continue;

    if (entry.tag === "TypeAlias") {
      typeEntries.push({ name });
      const rendered = renderValueType(entry.value, new Map(), namedEnumTypes, checked.globals, checked.enumDefs, 0);
      lines.push(`export type ${name} = ${rendered};`);
      lines.push("");
    } else if (entry.tag === "Enum") {
      const renderedEnum = renderEnumTypeAliasDef(name, entry, exportedSet, namedEnumTypes, checked.globals, checked.enumDefs);
      const { enumEnv, enumLocalTypeNames, enumTpNames, unionDef } = renderedEnum;
      if (enumTpNames.length === 0) {
        typeEntries.push({ name });
      }
      valueExportNames.push(name);
      lines.push(`export ${unionDef}`);

      const ctorProps = entry.variants.map((v) => {
        const curEnv = [...enumEnv];
        const renderedFields: Array<{ readonly name: string; readonly tsTy: string }> = [];
        for (const f of v.fields) {
          const fVal = evalCore(curEnv, checked.globals, f.ty);
          if (!f.implicit && !f.isProp && fVal.tag !== "VEqType") {
            renderedFields.push({
              name: f.name,
              tsTy: renderCoreType(f.ty, curEnv, enumLocalTypeNames, exportedSet, namedEnumTypes, checked.globals, checked.enumDefs),
            });
          }
          curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
        }
        if (renderedFields.length === 0) {
          return `  readonly ${v.name}: { readonly tag: ${JSON.stringify(v.name)} };`;
        }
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
        } else if (p.implicit) {
          env.push(makeNeutralVar(i, p.name, domVal));
        } else {
          const tsTy = renderCoreType(p.ty, env, localTypeNames, exportedSet, namedEnumTypes, fnGlobals, checked.enumDefs);
          dataArgs.push(`${p.name}: ${tsTy}`);
          env.push(makeNeutralVar(i, p.name, domVal));
        }
      }

      const retTs = renderCoreType(entry.retType, env, localTypeNames, exportedSet, namedEnumTypes, fnGlobals, checked.enumDefs);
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
