import type { CoreTerm } from "./ast.mts";
import { OwlError, type Span } from "./errors.mts";
import {
  conv,
  evalCore,
  makeNeutralVar,
  prettyValue,
  quote,
  type GlobalEnumDef,
  type GlobalEnv,
  type Value,
} from "./nbe.mts";

export const MAX_DECIDE_STATES = 65536;

export interface DecideLocalInfo {
  readonly name: string;
  readonly ty: Value;
  readonly tyCore: CoreTerm;
  readonly isProp: boolean;
  readonly level: number;
}

function isGroundDecidableType(
  ty: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visiting = new Set<string>(),
): boolean {
  switch (ty.tag) {
    case "VPrimType":
      return true;
    case "VRecordType": {
      const fEnv = [...ty.env];
      for (const f of ty.fields) {
        const fTy = evalCore(fEnv, ty.globals, f.ty);
        if (!f.isProp && fTy.tag !== "VEqType") {
          if (!isGroundDecidableType(fTy, globals, enumDefs, visiting)) {
            return false;
          }
        }
        fEnv.push(makeNeutralVar(fEnv.length, f.name, fTy));
      }
      return true;
    }
    case "VEnumType": {
      const ed = enumDefs.get(ty.enumId ?? ty.enumName) ?? enumDefs.get(ty.enumName);
      if (!ed || ed.sortLevel === 0) {
        return false;
      }
      const key = ed.enumId ?? ed.name;
      if (visiting.has(key)) {
        return true;
      }
      const nextVis = new Set(visiting);
      nextVis.add(key);
      const baseEnv = ty.typeArgs.slice(0, ed.params.length);
      for (const v of ed.variants) {
        const vEnv = [...baseEnv];
        for (const f of v.fields) {
          const fTy = evalCore(vEnv, globals, f.ty);
          if (!f.isProp && fTy.tag !== "VEqType") {
            if (!isGroundDecidableType(fTy, globals, enumDefs, nextVis)) {
              return false;
            }
          }
          vEnv.push(makeNeutralVar(vEnv.length, f.name, fTy));
        }
      }
      return true;
    }
    default:
      return false;
  }
}

function enumerateFiniteType(
  ty: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  label: string,
  depth: number,
  localNames: ReadonlyArray<string>,
  visitingEnums: ReadonlySet<string>,
  source?: string,
  span?: Span,
): Value[] {
  switch (ty.tag) {
    case "VPrimType": {
      if (ty.kind === "Unit") {
        return [{ tag: "VUnit" }];
      }
      if (ty.kind === "Bool") {
        return [
          { tag: "VBool", value: false },
          { tag: "VBool", value: true },
        ];
      }
      throw new OwlError(
        "Proof",
        `'by decide' requires finite types (Bool, Unit, finite Enum, or finite Record), but '${label}' has infinite type '${ty.kind}'.`,
        source,
        span,
      );
    }

    case "VRecordType": {
      let partials: Array<{ readonly map: Map<string, Value>; readonly fEnv: Value[] }> = [
        { map: new Map(), fEnv: [...ty.env] },
      ];
      for (const f of ty.fields) {
        const nextPartials: Array<{ readonly map: Map<string, Value>; readonly fEnv: Value[] }> = [];
        for (const p of partials) {
          const fTy = evalCore(p.fEnv, ty.globals, f.ty);
          if (f.isProp || fTy.tag === "VEqType") {
            if (fTy.tag === "VEqType") {
              if (!isGroundDecidableType(fTy.ty, globals, enumDefs)) {
                throw new OwlError(
                  "Proof",
                  `'by decide' cannot decide refinement predicate on '${label}.${f.name}'.`,
                  source,
                  span,
                );
              }
              if (!conv(0, fTy.left, fTy.right)) {
                continue;
              }
            }
            const nextMap = new Map(p.map);
            nextMap.set(f.name, { tag: "VProof" });
            nextPartials.push({ map: nextMap, fEnv: [...p.fEnv, { tag: "VProof" }] });
          } else {
            const vals = enumerateFiniteType(
              fTy,
              globals,
              enumDefs,
              `${label}.${f.name}`,
              depth,
              localNames,
              visitingEnums,
              source,
              span,
            );
            for (const v of vals) {
              if (nextPartials.length >= MAX_DECIDE_STATES) {
                throw new OwlError(
                  "Proof",
                  `'by decide' exceeded maximum state budget (${MAX_DECIDE_STATES} states) while enumerating '${label}'.`,
                  source,
                  span,
                );
              }
              const nextMap = new Map(p.map);
              nextMap.set(f.name, v);
              nextPartials.push({ map: nextMap, fEnv: [...p.fEnv, v] });
            }
          }
        }
        partials = nextPartials;
      }
      return partials.map((p) => ({ tag: "VRecord", fields: p.map }));
    }

    case "VEnumType": {
      const ed = enumDefs.get(ty.enumId ?? ty.enumName) ?? enumDefs.get(ty.enumName);
      if (!ed || ed.sortLevel === 0 || ed.indices.length > 0 || ty.typeArgs.length < ed.params.length) {
        throw new OwlError(
          "Proof",
          `'by decide' cannot enumerate '${prettyValue(depth, ty, localNames)}' for '${label}'.`,
          source,
          span,
        );
      }
      const enumKey = ed.enumId ?? ed.name;
      if (visitingEnums.has(enumKey)) {
        throw new OwlError(
          "Proof",
          `'by decide' requires finite non-recursive types, but '${label}' has recursive inductive type '${ed.name}'.`,
          source,
          span,
        );
      }
      const nextVisiting = new Set(visitingEnums);
      nextVisiting.add(enumKey);

      const baseEnv = ty.typeArgs.slice(0, ed.params.length);
      const out: Value[] = [];
      for (const variant of ed.variants) {
        let partials: Array<{
          readonly fields: Array<{ readonly name: string; readonly val: Value }>;
          readonly vEnv: Value[];
        }> = [{ fields: [], vEnv: [...baseEnv] }];

        for (const f of variant.fields) {
          const nextPartials: Array<{
            readonly fields: Array<{ readonly name: string; readonly val: Value }>;
            readonly vEnv: Value[];
          }> = [];
          for (const p of partials) {
            const fTy = evalCore(p.vEnv, globals, f.ty);
            if (f.isProp || fTy.tag === "VEqType") {
              if (fTy.tag === "VEqType") {
                if (!isGroundDecidableType(fTy.ty, globals, enumDefs)) {
                  throw new OwlError(
                    "Proof",
                    `'by decide' cannot decide refinement predicate in '${ed.name}.${variant.name}'.`,
                    source,
                    span,
                  );
                }
                if (!conv(0, fTy.left, fTy.right)) {
                  continue;
                }
              }
              nextPartials.push({
                fields: [...p.fields, { name: f.name, val: { tag: "VProof" } }],
                vEnv: [...p.vEnv, { tag: "VProof" }],
              });
            } else {
              const vals = enumerateFiniteType(
                fTy,
                globals,
                enumDefs,
                `${label}:${variant.name}.${f.name}`,
                depth,
                localNames,
                nextVisiting,
                source,
                span,
              );
              for (const val of vals) {
                if (out.length + nextPartials.length >= MAX_DECIDE_STATES) {
                  throw new OwlError(
                    "Proof",
                    `'by decide' exceeded maximum state budget (${MAX_DECIDE_STATES} states) while enumerating '${label}'.`,
                    source,
                    span,
                  );
                }
                nextPartials.push({
                  fields: [...p.fields, { name: f.name, val }],
                  vEnv: [...p.vEnv, val],
                });
              }
            }
          }
          partials = nextPartials;
        }

        for (const p of partials) {
          if (out.length >= MAX_DECIDE_STATES) {
            throw new OwlError(
              "Proof",
              `'by decide' exceeded maximum state budget (${MAX_DECIDE_STATES} states) while enumerating '${label}'.`,
              source,
              span,
            );
          }
          out.push({
            tag: "VEnumVal",
            enumName: ed.name,
            ...(ed.enumId !== undefined ? { enumId: ed.enumId } : {}),
            ...(ty.univArgs ? { univArgs: ty.univArgs } : {}),
            variant: variant.name,
            fields: p.fields,
          });
        }
      }
      return out;
    }

    default:
      throw new OwlError(
        "Proof",
        `'by decide' requires finite ground types, but '${label}' has type '${prettyValue(depth, ty, localNames)}'.`,
        source,
        span,
      );
  }
}

export function proveDecide(
  env: ReadonlyArray<Value>,
  locals: ReadonlyArray<DecideLocalInfo>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  goal: Extract<Value, { tag: "VEqType" }>,
  source?: string,
  span?: Span,
): void {
  const depth = env.length;
  const localByLevel = new Map<number, DecideLocalInfo>();
  const namesByLevel = new Array<string>(depth).fill("_");
  for (const b of locals) {
    localByLevel.set(b.level, b);
    if (b.level >= 0 && b.level < depth) {
      namesByLevel[b.level] = b.name;
    }
  }

  const goalCore = quote(depth, goal);
  if (goalCore.tag !== "EqType") {
    throw new OwlError("Proof", "'by decide' expected an equality goal.", source, span);
  }

  let exploredStates = 0;

  const searchLevel = (level: number, concreteEnv: Value[], undecidedHypName: string | null): void => {
    if (level === depth) {
      exploredStates += 1;
      if (exploredStates > MAX_DECIDE_STATES) {
        throw new OwlError(
          "Proof",
          `'by decide' exceeded maximum state budget (${MAX_DECIDE_STATES} states).`,
          source,
          span,
        );
      }
      // Materialize non-free entries (e.g. let-bindings or match-refined outer scrutinees)
      // against all chosen concrete variables so no stale NVar remains.
      const resolvedEnv = [...concreteEnv];
      for (let k = 0; k < depth; k++) {
        const orig = env[k]!;
        const isFreeVar =
          orig.tag === "VNeutral" && orig.neu.tag === "NVar" && orig.neu.level === k;
        if (!isFreeVar) {
          resolvedEnv[k] = evalCore(resolvedEnv, globals, quote(depth, orig));
        }
      }
      const lhsVal = evalCore(resolvedEnv, globals, goalCore.left);
      const rhsVal = evalCore(resolvedEnv, globals, goalCore.right);
      if (!conv(0, lhsVal, rhsVal)) {
        if (undecidedHypName !== null) {
          throw new OwlError(
            "Proof",
            `'by decide' cannot prove goal with non-decidable Prop hypothesis '${undecidedHypName}'.`,
            source,
            span,
          );
        }
        const entries: string[] = [];
        for (const b of locals) {
          if (b.isProp || b.name.startsWith("_")) continue;
          const orig = env[b.level];
          if (
            orig?.tag === "VNeutral" &&
            orig.neu.tag === "NVar" &&
            orig.neu.level === b.level
          ) {
            entries.push(`${b.name} = ${prettyValue(0, resolvedEnv[b.level]!, [])}`);
          }
        }
        const ceSuffix = entries.length > 0 ? `\nCounterexample: ${entries.join(", ")}` : "";
        throw new OwlError(
          "Proof",
          `Decide proof failed for goal: ${prettyValue(depth, goal, namesByLevel)}\n  LHS: ${prettyValue(0, lhsVal, [])}\n  RHS: ${prettyValue(0, rhsVal, [])}${ceSuffix}`,
          source,
          span,
        );
      }
      return;
    }

    const orig = env[level]!;
    const binding = localByLevel.get(level);
    const isFreeVar =
      orig.tag === "VNeutral" && orig.neu.tag === "NVar" && orig.neu.level === level;

    if (!isFreeVar) {
      searchLevel(level + 1, [...concreteEnv, orig], undecidedHypName);
      return;
    }

    if (binding?.isProp) {
      const hypVal = evalCore(concreteEnv, globals, binding.tyCore);
      if (hypVal.tag === "VEqType" && isGroundDecidableType(hypVal.ty, globals, enumDefs)) {
        if (!conv(0, hypVal.left, hypVal.right)) {
          // Hypothesis evaluates to a false equality on this branch -> vacuously holds
          return;
        }
        searchLevel(level + 1, [...concreteEnv, { tag: "VProof" }], undecidedHypName);
        return;
      }
      searchLevel(level + 1, [...concreteEnv, { tag: "VProof" }], undecidedHypName ?? binding.name);
      return;
    }

    const domTy = binding
      ? evalCore(concreteEnv, globals, binding.tyCore)
      : (orig.ty ?? { tag: "VSort", level: 1 });
    const candidates = enumerateFiniteType(
      domTy,
      globals,
      enumDefs,
      binding?.name ?? `arg${level}`,
      depth,
      namesByLevel,
      new Set(),
      source,
      span,
    );
    for (const cand of candidates) {
      searchLevel(level + 1, [...concreteEnv, cand], undecidedHypName);
    }
  };

  searchLevel(0, [], null);
}
