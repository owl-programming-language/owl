import { OwlError, type Span } from "./errors.mts";
import {
  evalCore,
  instantiateRecordFields,
  prettyCore,
  prettyValue,
  projectField,
  quote,
  type Value,
} from "./nbe.mts";

// Linear expression: sum(coeffs[i] * x_i) + constant
interface LinExpr {
  readonly coeffs: Map<number, bigint>;
  readonly constant: bigint;
}

// Inequality constraint: expr >= 0
interface Constraint {
  readonly coeffs: Map<number, bigint>;
  readonly constant: bigint;
}

interface AtomInfo {
  readonly id: number;
  readonly key: string;
  readonly displayName: string;
  readonly isNat: boolean;
  readonly isSubResult: boolean;
}

interface SplitBranch {
  readonly constraints: ReadonlyArray<Constraint>;
  readonly value: LinExpr;
}

interface PiecewiseSplit {
  readonly resultVar: number;
  readonly branches: ReadonlyArray<SplitBranch>;
}

class LinearContext {
  readonly atoms: AtomInfo[] = [];
  private readonly keyToId = new Map<string, number>();
  readonly splits: PiecewiseSplit[] = [];
  readonly extraConstraints: Constraint[] = [];
  private readonly divModCache = new Map<string, { readonly divVar: number; readonly modVar: number }>();
  private readonly depth: number;
  private readonly names: ReadonlyArray<string>;

  constructor(depth: number, names: ReadonlyArray<string>) {
    this.depth = depth;
    this.names = names;
  }

  getOrCreateAtom(val: Value, isNat: boolean): number {
    const quoted = quote(this.depth, val);
    const key = JSON.stringify(quoted, (_k, v) => (typeof v === "bigint" ? `${v}n` : v));
    const existing = this.keyToId.get(key);
    if (existing !== undefined) {
      return existing;
    }
    const id = this.atoms.length;
    const displayName = prettyCore(quoted, this.names);
    this.atoms.push({ id, key, displayName, isNat, isSubResult: false });
    this.keyToId.set(key, id);
    return id;
  }

  getOrCreatePiecewise(
    keyPrefix: string,
    rawVal: Value,
    isNat: boolean,
    buildBranches: () => ReadonlyArray<SplitBranch>,
  ): number {
    const quoted = quote(this.depth, rawVal);
    const key = `${keyPrefix}:${JSON.stringify(quoted, (_k, v) => (typeof v === "bigint" ? `${v}n` : v))}`;
    const existing = this.keyToId.get(key);
    if (existing !== undefined) {
      return existing;
    }
    const id = this.atoms.length;
    const displayName = prettyCore(quoted, this.names);
    this.atoms.push({ id, key, displayName, isNat, isSubResult: true });
    this.keyToId.set(key, id);
    const branches = buildBranches();
    this.splits.push({ resultVar: id, branches });
    return id;
  }

  getOrCreateNatSub(left: LinExpr, right: LinExpr, rawVal: Value): number {
    const diff = linSub(left, right);
    const underflow = linSub(linSub(right, left), linConst(1n));
    return this.getOrCreatePiecewise("nat_sub", rawVal, true, () => [
      { constraints: [diff], value: diff },
      { constraints: [underflow], value: linConst(0n) },
    ]);
  }

  getOrCreateDivMod(
    leftVal: Value,
    leftLin: LinExpr,
    divisor: bigint,
    isNat: boolean,
  ): { readonly divVar: number; readonly modVar: number } {
    const quotedLeft = quote(this.depth, leftVal);
    const leftKey = JSON.stringify(quotedLeft, (_k, v) => (typeof v === "bigint" ? `${v}n` : v));
    const cacheKey = `${isNat ? "nat" : "int"}:${leftKey}/${divisor}n`;
    const cached = this.divModCache.get(cacheKey);
    if (cached) {
      return cached;
    }

    const absK = divisor < 0n ? -divisor : divisor;
    const prettyLeft = prettyCore(quotedLeft, this.names);
    const divId = this.atoms.length;
    this.atoms.push({
      id: divId,
      key: `div:${cacheKey}`,
      displayName: `(${prettyLeft} / ${divisor})`,
      isNat,
      isSubResult: true,
    });
    const modId = this.atoms.length;
    this.atoms.push({
      id: modId,
      key: `mod:${cacheKey}`,
      displayName: `(${prettyLeft} % ${divisor})`,
      isNat: true,
      isSubResult: true,
    });

    const divExpr = linScale(linVar(divId), divisor);
    if (absK <= 8n) {
      const branches: SplitBranch[] = [];
      for (let m = 0n; m < absK; m++) {
        const rhs = linAdd(divExpr, linConst(m));
        branches.push({
          constraints: [linSub(leftLin, rhs), linSub(rhs, leftLin)],
          value: linConst(m),
        });
      }
      this.splits.push({ resultVar: modId, branches });
    } else {
      const rhs = linAdd(divExpr, linVar(modId));
      this.extraConstraints.push(
        linSub(leftLin, rhs),
        linSub(rhs, leftLin),
        linVar(modId),
        linSub(linConst(absK - 1n), linVar(modId)),
      );
    }

    const pair = { divVar: divId, modVar: modId };
    this.divModCache.set(cacheKey, pair);
    return pair;
  }
}

function linConst(c: bigint): LinExpr {
  return { coeffs: new Map(), constant: c };
}

function linVar(id: number): LinExpr {
  const coeffs = new Map<number, bigint>();
  coeffs.set(id, 1n);
  return { coeffs, constant: 0n };
}

function linAdd(a: LinExpr, b: LinExpr): LinExpr {
  const coeffs = new Map(a.coeffs);
  for (const [k, v] of b.coeffs) {
    const next = (coeffs.get(k) ?? 0n) + v;
    if (next === 0n) coeffs.delete(k);
    else coeffs.set(k, next);
  }
  return { coeffs, constant: a.constant + b.constant };
}

function linSub(a: LinExpr, b: LinExpr): LinExpr {
  return linAdd(a, linScale(b, -1n));
}

function linScale(a: LinExpr, factor: bigint): LinExpr {
  if (factor === 0n) return linConst(0n);
  const coeffs = new Map<number, bigint>();
  for (const [k, v] of a.coeffs) {
    coeffs.set(k, v * factor);
  }
  return { coeffs, constant: a.constant * factor };
}

function isNatTypedValue(val: Value): boolean {
  if (val.tag === "VNat") return true;
  if (val.tag === "VNeutral") {
    if (val.ty?.tag === "VPrimType") {
      return val.ty.kind === "Nat";
    }
    if (val.neu.tag === "NBin" && val.neu.domainKind === "Nat") {
      return true;
    }
  }
  return false;
}

function extractBoolBranches(
  ctx: LinearContext,
  condVal: Value,
): { readonly pos: ReadonlyArray<ReadonlyArray<Constraint>>; readonly neg: ReadonlyArray<ReadonlyArray<Constraint>> } | null {
  if (condVal.tag === "VBool") {
    return condVal.value ? { pos: [[]], neg: [] } : { pos: [], neg: [[]] };
  }
  if (condVal.tag !== "VNeutral") {
    return null;
  }
  const neu = condVal.neu;
  if (neu.tag === "NUnary" && neu.op === "!") {
    const inner = extractBoolBranches(ctx, {
      tag: "VNeutral",
      ty: { tag: "VPrimType", kind: "Bool" },
      neu: neu.expr,
    });
    if (!inner) return null;
    return { pos: inner.neg, neg: inner.pos };
  }
  if (neu.tag !== "NBin") {
    return null;
  }
  const { op, domainKind, left, right } = neu;
  if (op === "&&" || op === "||") {
    const a = extractBoolBranches(ctx, left);
    const b = extractBoolBranches(ctx, right);
    if (!a || !b) return null;
    const combine = (
      xs: ReadonlyArray<ReadonlyArray<Constraint>>,
      ys: ReadonlyArray<ReadonlyArray<Constraint>>,
    ): ReadonlyArray<ReadonlyArray<Constraint>> | null => {
      const out: Constraint[][] = [];
      for (const x of xs) {
        for (const y of ys) {
          out.push([...x, ...y]);
          if (out.length > 8) return null;
        }
      }
      return out;
    };
    const pos = op === "&&" ? combine(a.pos, b.pos) : [...a.pos, ...b.pos];
    const neg = op === "&&" ? [...a.neg, ...b.neg] : combine(a.neg, b.neg);
    if (pos === null || neg === null || pos.length > 8 || neg.length > 8) return null;
    return { pos, neg };
  }

  const isNat = domainKind === "Nat" || isNatTypedValue(left) || isNatTypedValue(right);
  const l = toLinExpr(ctx, left, isNat);
  const r = toLinExpr(ctx, right, isNat);
  if (op === "<=") {
    return {
      pos: [[linSub(r, l)]],
      neg: [[linSub(linSub(l, r), linConst(1n))]],
    };
  }
  if (op === "<") {
    return {
      pos: [[linSub(linSub(r, l), linConst(1n))]],
      neg: [[linSub(l, r)]],
    };
  }
  if (op === ">=") {
    return {
      pos: [[linSub(l, r)]],
      neg: [[linSub(linSub(r, l), linConst(1n))]],
    };
  }
  if (op === ">") {
    return {
      pos: [[linSub(linSub(l, r), linConst(1n))]],
      neg: [[linSub(r, l)]],
    };
  }
  if (op === "==" && (domainKind === "Nat" || domainKind === "Int" || isNat)) {
    return {
      pos: [[linSub(l, r), linSub(r, l)]],
      neg: [
        [linSub(linSub(l, r), linConst(1n))],
        [linSub(linSub(r, l), linConst(1n))],
      ],
    };
  }
  if (op === "!=" && (domainKind === "Nat" || domainKind === "Int" || isNat)) {
    return {
      pos: [
        [linSub(linSub(l, r), linConst(1n))],
        [linSub(linSub(r, l), linConst(1n))],
      ],
      neg: [[linSub(l, r), linSub(r, l)]],
    };
  }
  return null;
}

function toLinExpr(ctx: LinearContext, val: Value, expectNat: boolean): LinExpr {
  if (val.tag === "VNat" || val.tag === "VInt") {
    return linConst(val.value);
  }
  if (val.tag === "VNeutral") {
    const neu = val.neu;
    if (neu.tag === "NIf") {
      const condVal: Value = { tag: "VNeutral", ty: { tag: "VPrimType", kind: "Bool" }, neu: neu.cond };
      const condBranches = extractBoolBranches(ctx, condVal);
      if (condBranches !== null) {
        const thenVal = evalCore(neu.env, neu.globals, neu.thenBranch);
        const elseVal = evalCore(neu.env, neu.globals, neu.elseBranch);
        const isNat = expectNat || (isNatTypedValue(thenVal) && isNatTypedValue(elseVal));
        const id = ctx.getOrCreatePiecewise("if_val", val, isNat, () => {
          const thenLin = toLinExpr(ctx, thenVal, isNat);
          const elseLin = toLinExpr(ctx, elseVal, isNat);
          return [
            ...condBranches.pos.map((cs) => ({ constraints: cs, value: thenLin })),
            ...condBranches.neg.map((cs) => ({ constraints: cs, value: elseLin })),
          ];
        });
        return linVar(id);
      }
    }
    if (neu.tag === "NUnary" && neu.op === "-") {
      const inner: Value = { tag: "VNeutral", ty: { tag: "VPrimType", kind: "Int" }, neu: neu.expr };
      return linScale(toLinExpr(ctx, inner, false), -1n);
    }
    if (neu.tag === "NBin") {
      const natMode = neu.domainKind === "Nat" || (expectNat && neu.domainKind !== "Int");
      if (neu.op === "+") {
        return linAdd(toLinExpr(ctx, neu.left, natMode), toLinExpr(ctx, neu.right, natMode));
      }
      if (neu.op === "-") {
        const l = toLinExpr(ctx, neu.left, natMode);
        const r = toLinExpr(ctx, neu.right, natMode);
        if (natMode) {
          // Saturating Nat subtraction: cannot treat as l - r without branching!
          const z = ctx.getOrCreateNatSub(l, r, val);
          return linVar(z);
        }
        return linSub(l, r);
      }
      if (neu.op === "*") {
        const l = toLinExpr(ctx, neu.left, natMode);
        const r = toLinExpr(ctx, neu.right, natMode);
        if (l.coeffs.size === 0) return linScale(r, l.constant);
        if (r.coeffs.size === 0) return linScale(l, r.constant);
      }
      if (neu.op === "/" || neu.op === "%") {
        const l = toLinExpr(ctx, neu.left, natMode);
        const r = toLinExpr(ctx, neu.right, natMode);
        if (r.coeffs.size === 0) {
          if (r.constant === 0n) {
            return neu.op === "/" ? linConst(0n) : l;
          }
          const pair = ctx.getOrCreateDivMod(neu.left, l, r.constant, natMode);
          return linVar(neu.op === "/" ? pair.divVar : pair.modVar);
        }
        const id = ctx.getOrCreateAtom(val, expectNat || isNatTypedValue(val));
        if (natMode) {
          // Total Nat Euclidean division and modulo satisfy 0 <= (a / b) <= a and 0 <= (a % b) <= a.
          ctx.extraConstraints.push(linSub(l, linVar(id)));
        }
        return linVar(id);
      }
    }
  }
  return linVar(ctx.getOrCreateAtom(val, expectNat || isNatTypedValue(val)));
}

function extractPropConstraints(ctx: LinearContext, prop: Value, out: Constraint[]): boolean {
  if (prop.tag === "VBool") {
    if (!prop.value) {
      out.push({ coeffs: new Map(), constant: -1n });
    }
    return true;
  }

  if (prop.tag === "VEqType") {
    if (prop.ty.tag === "VPrimType" && prop.ty.kind === "Bool") {
      if (prop.right.tag === "VBool" && prop.right.value === true) {
        return extractPropConstraints(ctx, prop.left, out);
      }
      if (prop.left.tag === "VBool" && prop.left.value === true) {
        return extractPropConstraints(ctx, prop.right, out);
      }
      if (prop.right.tag === "VBool" && prop.right.value === false) {
        const branches = extractBoolBranches(ctx, prop.left);
        if (branches && branches.neg.length === 1) {
          out.push(...branches.neg[0]!);
          return true;
        }
      }
      if (prop.left.tag === "VBool" && prop.left.value === false) {
        const branches = extractBoolBranches(ctx, prop.right);
        if (branches && branches.neg.length === 1) {
          out.push(...branches.neg[0]!);
          return true;
        }
      }
    }
    if (prop.ty.tag === "VPrimType" && (prop.ty.kind === "Nat" || prop.ty.kind === "Int")) {
      const isNat = prop.ty.kind === "Nat";
      const l = toLinExpr(ctx, prop.left, isNat);
      const r = toLinExpr(ctx, prop.right, isNat);
      out.push(linSub(l, r));
      out.push(linSub(r, l));
      return true;
    }
    return false;
  }

  if (prop.tag === "VNeutral" && prop.neu.tag === "NUnary" && prop.neu.op === "!") {
    const branches = extractBoolBranches(ctx, prop);
    if (branches && branches.pos.length === 1) {
      out.push(...branches.pos[0]!);
      return true;
    }
  }

  if (prop.tag === "VNeutral" && prop.neu.tag === "NBin") {
    const { op, domainKind, left, right } = prop.neu;
    if (op === "&&") {
      const a = extractPropConstraints(ctx, left, out);
      const b = extractPropConstraints(ctx, right, out);
      return a || b;
    }
    const isNat = domainKind === "Nat" || isNatTypedValue(left) || isNatTypedValue(right);
    if (op === "<=") {
      const l = toLinExpr(ctx, left, isNat);
      const r = toLinExpr(ctx, right, isNat);
      out.push(linSub(r, l));
      return true;
    }
    if (op === "<") {
      const l = toLinExpr(ctx, left, isNat);
      const r = toLinExpr(ctx, right, isNat);
      out.push(linSub(linSub(r, l), linConst(1n)));
      return true;
    }
    if (op === ">=") {
      const l = toLinExpr(ctx, left, isNat);
      const r = toLinExpr(ctx, right, isNat);
      out.push(linSub(l, r));
      return true;
    }
    if (op === ">") {
      const l = toLinExpr(ctx, left, isNat);
      const r = toLinExpr(ctx, right, isNat);
      out.push(linSub(linSub(l, r), linConst(1n)));
      return true;
    }
    if (op === "==" && (domainKind === "Nat" || domainKind === "Int")) {
      const l = toLinExpr(ctx, left, isNat);
      const r = toLinExpr(ctx, right, isNat);
      out.push(linSub(l, r));
      out.push(linSub(r, l));
      return true;
    }
    if (op === "!=" && (domainKind === "Nat" || domainKind === "Int")) {
      // Single inequality isn't linear convex; keep opaque
      return false;
    }
  }

  return false;
}

interface GoalObligation {
  readonly label: string;
  readonly negated: Constraint; // To prove C >= 0, refute -C - 1 >= 0
}

function extractGoalObligations(
  ctx: LinearContext,
  goal: Value,
  depth: number,
  names: ReadonlyArray<string>,
): GoalObligation[] | null {
  if (goal.tag === "VBool") {
    return goal.value
      ? []
      : [{ label: "false", negated: { coeffs: new Map(), constant: 0n } }];
  }

  if (goal.tag === "VEqType") {
    if (goal.ty.tag === "VPrimType" && goal.ty.kind === "Bool") {
      if (goal.right.tag === "VBool" && goal.right.value === true) {
        return extractGoalObligations(ctx, goal.left, depth, names);
      }
      if (goal.left.tag === "VBool" && goal.left.value === true) {
        return extractGoalObligations(ctx, goal.right, depth, names);
      }
    }
    if (goal.ty.tag === "VPrimType" && (goal.ty.kind === "Nat" || goal.ty.kind === "Int")) {
      const isNat = goal.ty.kind === "Nat";
      const l = toLinExpr(ctx, goal.left, isNat);
      const r = toLinExpr(ctx, goal.right, isNat);
      const diff1 = linSub(l, r); // l >= r
      const diff2 = linSub(r, l); // r >= l
      return [
        {
          label: `${prettyValue(depth, goal.left, names)} >= ${prettyValue(depth, goal.right, names)}`,
          negated: linSub(linScale(diff1, -1n), linConst(1n)),
        },
        {
          label: `${prettyValue(depth, goal.left, names)} <= ${prettyValue(depth, goal.right, names)}`,
          negated: linSub(linScale(diff2, -1n), linConst(1n)),
        },
      ];
    }
    if (goal.ty.tag === "VRecordType") {
      const all: GoalObligation[] = [];
      for (const f of instantiateRecordFields(goal.ty, goal.left)) {
        if (f.isProp || f.ty.tag === "VEqType") {
          continue;
        }
        const fieldGoal: Value = {
          tag: "VEqType",
          ty: f.ty,
          left: projectField(goal.left, f.name),
          right: projectField(goal.right, f.name),
        };
        const sub = extractGoalObligations(ctx, fieldGoal, depth, names);
        if (sub === null) {
          return null;
        }
        all.push(...sub);
      }
      return all;
    }
    return null;
  }

  if (goal.tag === "VNeutral" && goal.neu.tag === "NBin") {
    const { op, domainKind, left, right } = goal.neu;
    if (op === "&&") {
      const a = extractGoalObligations(ctx, left, depth, names);
      const b = extractGoalObligations(ctx, right, depth, names);
      if (a === null || b === null) return null;
      return [...a, ...b];
    }
    const isNat = domainKind === "Nat" || isNatTypedValue(left) || isNatTypedValue(right);
    const label = prettyValue(depth, goal, names);
    if (op === "<=") {
      const c = linSub(toLinExpr(ctx, right, isNat), toLinExpr(ctx, left, isNat));
      return [{ label, negated: linSub(linScale(c, -1n), linConst(1n)) }];
    }
    if (op === "<") {
      const c = linSub(linSub(toLinExpr(ctx, right, isNat), toLinExpr(ctx, left, isNat)), linConst(1n));
      return [{ label, negated: linSub(linScale(c, -1n), linConst(1n)) }];
    }
    if (op === ">=") {
      const c = linSub(toLinExpr(ctx, left, isNat), toLinExpr(ctx, right, isNat));
      return [{ label, negated: linSub(linScale(c, -1n), linConst(1n)) }];
    }
    if (op === ">") {
      const c = linSub(linSub(toLinExpr(ctx, left, isNat), toLinExpr(ctx, right, isNat)), linConst(1n));
      return [{ label, negated: linSub(linScale(c, -1n), linConst(1n)) }];
    }
    if (op === "==" && (domainKind === "Nat" || domainKind === "Int")) {
      const l = toLinExpr(ctx, left, isNat);
      const r = toLinExpr(ctx, right, isNat);
      const d1 = linSub(l, r);
      const d2 = linSub(r, l);
      return [
        { label: `${label} (>=)`, negated: linSub(linScale(d1, -1n), linConst(1n)) },
        { label: `${label} (<=)`, negated: linSub(linScale(d2, -1n), linConst(1n)) },
      ];
    }
  }

  return null;
}

function absBig(x: bigint): bigint {
  return x < 0n ? -x : x;
}

function gcdBig(a: bigint, b: bigint): bigint {
  let x = absBig(a);
  let y = absBig(b);
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

function floorDiv(a: bigint, b: bigint): bigint {
  const q = a / b;
  return a < 0n && a % b !== 0n ? q - 1n : q;
}

function ceilDiv(a: bigint, b: bigint): bigint {
  // ceil(a / b) for b > 0 = -floor((-a) / b)
  return -floorDiv(-a, b);
}

function normalizeConstraint(c: Constraint): Constraint {
  let g = 0n;
  for (const v of c.coeffs.values()) {
    g = gcdBig(g, v);
  }
  if (g <= 1n) {
    return c;
  }
  const coeffs = new Map<number, bigint>();
  for (const [k, v] of c.coeffs) {
    const nv = v / g;
    if (nv !== 0n) coeffs.set(k, nv);
  }
  return { coeffs, constant: floorDiv(c.constant, g) };
}

type SolveResult =
  | { readonly sat: false }
  | { readonly sat: true; readonly model: Map<number, bigint> | null };

interface ElimStep {
  readonly varId: number;
  readonly constraints: ReadonlyArray<Constraint>;
}

function evalConstraintWithModel(c: Constraint, model: Map<number, bigint>): bigint {
  let sum = c.constant;
  for (const [k, coef] of c.coeffs) {
    sum += coef * (model.get(k) ?? 0n);
  }
  return sum;
}

function solveFM(initial: ReadonlyArray<Constraint>, varIds: ReadonlyArray<number>): SolveResult {
  let current: Constraint[] = [];
  for (const raw of initial) {
    const c = normalizeConstraint(raw);
    if (c.coeffs.size === 0) {
      if (c.constant < 0n) {
        return { sat: false };
      }
      continue;
    }
    current.push(c);
  }

  const history: ElimStep[] = [];

  for (const v of varIds) {
    const pos: Constraint[] = [];
    const neg: Constraint[] = [];
    const rest: Constraint[] = [];
    for (const c of current) {
      const cv = c.coeffs.get(v) ?? 0n;
      if (cv > 0n) pos.push(c);
      else if (cv < 0n) neg.push(c);
      else rest.push(c);
    }

    history.push({ varId: v, constraints: [...pos, ...neg] });

    const next: Constraint[] = [...rest];
    for (const p of pos) {
      const cp = p.coeffs.get(v)!;
      for (const n of neg) {
        const cn = -n.coeffs.get(v)!; // positive
        const combined = normalizeConstraint(linAdd(linScale(p, cn), linScale(n, cp)));
        if (combined.coeffs.size === 0) {
          if (combined.constant < 0n) {
            return { sat: false };
          }
          continue;
        }
        next.push(combined);
      }
    }
    // Deduplicate identical constraints to keep system compact
    const seen = new Set<string>();
    current = [];
    for (const c of next) {
      const sig = `${Array.from(c.coeffs.entries())
        .sort((a, b) => a[0] - b[0])
        .map(([k, val]) => `${k}:${val}`)
        .join(",")}|${c.constant}`;
      if (!seen.has(sig)) {
        seen.add(sig);
        current.push(c);
      }
    }
    if (current.length > 500) {
      return { sat: true, model: null };
    }
  }

  // Reconstruct concrete integer witness via back-substitution
  const model = new Map<number, bigint>();
  for (let i = history.length - 1; i >= 0; i--) {
    const step = history[i]!;
    let lb: bigint | null = null;
    let ub: bigint | null = null;
    for (const c of step.constraints) {
      const cv = c.coeffs.get(step.varId) ?? 0n;
      let restSum = c.constant;
      for (const [k, coef] of c.coeffs) {
        if (k !== step.varId) {
          restSum += coef * (model.get(k) ?? 0n);
        }
      }
      if (cv > 0n) {
        // cv * x + restSum >= 0  =>  x >= ceil(-restSum / cv)
        const bound = ceilDiv(-restSum, cv);
        lb = lb === null ? bound : bound > lb ? bound : lb;
      } else if (cv < 0n) {
        // -|cv| * x + restSum >= 0  =>  x <= floor(restSum / |cv|)
        const bound = floorDiv(restSum, -cv);
        ub = ub === null ? bound : bound < ub ? bound : ub;
      }
    }

    let chosen: bigint;
    if (lb !== null && ub !== null) {
      if (lb > ub) {
        return { sat: true, model: null };
      }
      chosen = lb >= 0n ? lb : ub <= 0n ? ub : 0n;
    } else if (lb !== null) {
      chosen = lb >= 0n ? lb : 0n;
    } else if (ub !== null) {
      chosen = ub <= 0n ? ub : 0n;
    } else {
      chosen = 0n;
    }
    model.set(step.varId, chosen);
  }

  // Verify reconstructed model against all initial constraints
  for (const c of initial) {
    if (evalConstraintWithModel(c, model) < 0n) {
      return { sat: true, model: null };
    }
  }
  return { sat: true, model };
}

function checkWithSplits(
  ctx: LinearContext,
  baseConstraints: ReadonlyArray<Constraint>,
  splitIdx: number,
): { readonly proven: boolean; readonly model: Map<number, bigint> | null } {
  const varIds = ctx.atoms.map((a) => a.id);

  // Eagerly prune infeasible branches
  const quickCheck = solveFM(baseConstraints, varIds);
  if (!quickCheck.sat) {
    return { proven: true, model: null };
  }

  if (splitIdx >= ctx.splits.length) {
    return { proven: false, model: quickCheck.model };
  }

  const split = ctx.splits[splitIdx]!;
  const z = linVar(split.resultVar);

  for (const br of split.branches) {
    const res = checkWithSplits(
      ctx,
      [...baseConstraints, ...br.constraints, linSub(z, br.value), linSub(br.value, z)],
      splitIdx + 1,
    );
    if (!res.proven) {
      return res;
    }
  }

  return { proven: true, model: null };
}

export function proveLinear(
  depth: number,
  names: ReadonlyArray<string>,
  hypotheses: ReadonlyArray<Value>,
  goal: Value,
  source?: string,
  span?: Span,
): void {
  const ctx = new LinearContext(depth, names);
  const hypConstraints: Constraint[] = [];
  for (const h of hypotheses) {
    extractPropConstraints(ctx, h, hypConstraints);
  }

  const obligations = extractGoalObligations(ctx, goal, depth, names);
  if (obligations === null) {
    throw new OwlError(
      "Proof",
      `Goal '${prettyValue(depth, goal, names)}' is not a supported linear arithmetic proposition.`,
      source,
      span,
    );
  }

  for (const ob of obligations) {
    const allConstraints: Constraint[] = [...hypConstraints, ...ctx.extraConstraints, ob.negated];
    for (const atom of ctx.atoms) {
      if (atom.isNat) {
        allConstraints.push(linVar(atom.id));
      }
    }

    const res = checkWithSplits(ctx, allConstraints, 0);
    if (!res.proven) {
      let counterexampleMsg = "";
      if (res.model !== null) {
        const entries = ctx.atoms
          .filter((a) => !a.isSubResult)
          .map((a) => `${a.displayName} = ${res.model!.get(a.id) ?? 0n}${a.isNat ? "n" : ""}`);
        if (entries.length > 0) {
          counterexampleMsg = `\nCounterexample: ${entries.join(", ")}`;
        }
      }
      throw new OwlError(
        "Proof",
        `Linear proof failed for goal: ${prettyValue(depth, goal, names)} (failed sub-obligation: ${ob.label}).${counterexampleMsg}`,
        source,
        span,
      );
    }
  }
}
