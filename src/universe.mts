// Pure JSON-serializable Lean-4-style universe level algebra:
//   u ::= 0 | u + k | max(u, v) | imax(u, v) | Param(name)
// with exact 0/succ IMax-elimination and tropical max/+ atom dominance decision procedures.

export type LevelExpr =
  | { readonly tag: "Lit"; readonly value: number }
  | { readonly tag: "Param"; readonly name: string }
  | { readonly tag: "Add"; readonly inner: LevelExpr; readonly offset: number }
  | { readonly tag: "Max"; readonly left: LevelExpr; readonly right: LevelExpr }
  | { readonly tag: "IMax"; readonly left: LevelExpr; readonly right: LevelExpr };

export interface SortLike {
  readonly level: number;
  readonly levelExpr?: LevelExpr;
}

export function levelOfSort(sort: SortLike): LevelExpr {
  return sort.levelExpr !== undefined
    ? normalizeLevel(sort.levelExpr)
    : { tag: "Lit", value: sort.level };
}

export function makeSortCore(levelExpr: LevelExpr): { readonly tag: "Sort"; readonly level: number; readonly levelExpr?: LevelExpr } {
  const norm = normalizeLevel(levelExpr);
  if (norm.tag === "Lit") {
    return { tag: "Sort", level: norm.value };
  }
  return { tag: "Sort", level: -1, levelExpr: norm };
}

export function makeVSort(levelExpr: LevelExpr): { readonly tag: "VSort"; readonly level: number; readonly levelExpr?: LevelExpr } {
  const norm = normalizeLevel(levelExpr);
  if (norm.tag === "Lit") {
    return { tag: "VSort", level: norm.value };
  }
  return { tag: "VSort", level: -1, levelExpr: norm };
}

export function addOffset(expr: LevelExpr, k: number): LevelExpr {
  if (k === 0) return expr;
  if (expr.tag === "Lit") return { tag: "Lit", value: expr.value + k };
  if (expr.tag === "Add") return { tag: "Add", inner: expr.inner, offset: expr.offset + k };
  if (expr.tag === "Max") {
    return { tag: "Max", left: addOffset(expr.left, k), right: addOffset(expr.right, k) };
  }
  return { tag: "Add", inner: expr, offset: k };
}

export function normalizeLevel(expr: LevelExpr): LevelExpr {
  switch (expr.tag) {
    case "Lit":
    case "Param":
      return expr;
    case "Add": {
      const inner = normalizeLevel(expr.inner);
      return addOffset(inner, expr.offset);
    }
    case "Max": {
      const l = normalizeLevel(expr.left);
      const r = normalizeLevel(expr.right);
      if (l.tag === "Lit" && r.tag === "Lit") {
        return { tag: "Lit", value: Math.max(l.value, r.value) };
      }
      if (l.tag === "Lit" && l.value === 0) return r;
      if (r.tag === "Lit" && r.value === 0) return l;
      if (syntacticEq(l, r)) return l;
      return { tag: "Max", left: l, right: r };
    }
    case "IMax": {
      const l = normalizeLevel(expr.left);
      const r = normalizeLevel(expr.right);
      if (r.tag === "Lit") {
        if (r.value === 0) return { tag: "Lit", value: 0 };
        return normalizeLevel({ tag: "Max", left: l, right: r });
      }
      if (r.tag === "Add" && r.offset > 0) {
        return normalizeLevel({ tag: "Max", left: l, right: r });
      }
      if (r.tag === "Max") {
        return normalizeLevel({
          tag: "Max",
          left: { tag: "IMax", left: l, right: r.left },
          right: { tag: "IMax", left: l, right: r.right },
        });
      }
      if (l.tag === "Lit" && l.value === 0) {
        return r;
      }
      if (syntacticEq(l, r)) {
        return r;
      }
      return { tag: "IMax", left: l, right: r };
    }
  }
}

function syntacticEq(a: LevelExpr, b: LevelExpr): boolean {
  if (a.tag !== b.tag) return false;
  switch (a.tag) {
    case "Lit":
      return b.tag === "Lit" && a.value === b.value;
    case "Param":
      return b.tag === "Param" && a.name === b.name;
    case "Add":
      return b.tag === "Add" && a.offset === b.offset && syntacticEq(a.inner, b.inner);
    case "Max":
      return b.tag === "Max" && syntacticEq(a.left, b.left) && syntacticEq(a.right, b.right);
    case "IMax":
      return b.tag === "IMax" && syntacticEq(a.left, b.left) && syntacticEq(a.right, b.right);
  }
}

export function substLevel(expr: LevelExpr, subst: ReadonlyMap<string, LevelExpr>): LevelExpr {
  switch (expr.tag) {
    case "Lit":
      return expr;
    case "Param":
      return normalizeLevel(subst.get(expr.name) ?? expr);
    case "Add":
      return normalizeLevel({ tag: "Add", inner: substLevel(expr.inner, subst), offset: expr.offset });
    case "Max":
      return normalizeLevel({
        tag: "Max",
        left: substLevel(expr.left, subst),
        right: substLevel(expr.right, subst),
      });
    case "IMax":
      return normalizeLevel({
        tag: "IMax",
        left: substLevel(expr.left, subst),
        right: substLevel(expr.right, subst),
      });
  }
}

export function piSortLevel(dom: LevelExpr, cod: LevelExpr): LevelExpr {
  return normalizeLevel({ tag: "IMax", left: dom, right: cod });
}

function collectParams(expr: LevelExpr, out: Set<string>): void {
  switch (expr.tag) {
    case "Lit":
      return;
    case "Param":
      out.add(expr.name);
      return;
    case "Add":
      collectParams(expr.inner, out);
      return;
    case "Max":
    case "IMax":
      collectParams(expr.left, out);
      collectParams(expr.right, out);
      return;
  }
}

// Flatten a normalized level expression without residual IMax into tropical atoms {base, offset}
interface TropicalAtom {
  readonly base: string | null; // null = constant 0
  readonly offset: number;
}

function toTropicalAtoms(expr: LevelExpr, accOffset = 0, out: TropicalAtom[] = []): TropicalAtom[] | null {
  switch (expr.tag) {
    case "Lit":
      out.push({ base: null, offset: expr.value + accOffset });
      return out;
    case "Param":
      out.push({ base: expr.name, offset: accOffset });
      return out;
    case "Add":
      return toTropicalAtoms(expr.inner, accOffset + expr.offset, out);
    case "Max": {
      const l = toTropicalAtoms(expr.left, accOffset, out);
      if (l === null) return null;
      return toTropicalAtoms(expr.right, accOffset, out);
    }
    case "IMax":
      return null;
  }
}

function findUnreducedIMaxRightParam(expr: LevelExpr): string | null {
  switch (expr.tag) {
    case "Lit":
    case "Param":
      return null;
    case "Add":
      return findUnreducedIMaxRightParam(expr.inner);
    case "Max":
      return findUnreducedIMaxRightParam(expr.left) ?? findUnreducedIMaxRightParam(expr.right);
    case "IMax": {
      const inner = findUnreducedIMaxRightParam(expr.right) ?? findUnreducedIMaxRightParam(expr.left);
      if (inner !== null) return inner;
      if (expr.right.tag === "Param") return expr.right.name;
      return null;
    }
  }
}

function tropicalLeq(l1: LevelExpr, l2: LevelExpr, offsetDiff = 0): boolean {
  // Check l1 + offsetDiff <= l2 across all parameter valuations
  const lhsAtoms = toTropicalAtoms(l1, offsetDiff);
  const rhsAtoms = toTropicalAtoms(l2, 0);
  if (lhsAtoms === null || rhsAtoms === null) {
    return false;
  }
  const maxConstRhs = rhsAtoms.reduce(
    (best, a) => Math.max(best, a.offset),
    0,
  );
  for (const la of lhsAtoms) {
    if (la.base === null) {
      if (la.offset > maxConstRhs) {
        // Also true if some rhs param + offset already dominates la.offset? No: param can be 0!
        return false;
      }
    } else {
      const dominated = rhsAtoms.some((ra) => ra.base === la.base && ra.offset >= la.offset);
      if (!dominated) {
        return false;
      }
    }
  }
  return true;
}

export function levelLeq(raw1: LevelExpr, raw2: LevelExpr, offsetDiff = 0): boolean {
  const l1 = normalizeLevel(raw1);
  const l2 = normalizeLevel(raw2);
  if (offsetDiff === 0 && syntacticEq(l1, l2)) {
    return true;
  }

  // Case split any residual IMax right-hand Param `u` into { u := 0, u := u + 1 }
  const splitParam = findUnreducedIMaxRightParam(l1) ?? findUnreducedIMaxRightParam(l2);
  if (splitParam !== null) {
    const zeroMap = new Map<string, LevelExpr>([[splitParam, { tag: "Lit", value: 0 }]]);
    const succMap = new Map<string, LevelExpr>([
      [splitParam, { tag: "Add", inner: { tag: "Param", name: splitParam }, offset: 1 }],
    ]);
    return (
      levelLeq(substLevel(l1, zeroMap), substLevel(l2, zeroMap), offsetDiff) &&
      levelLeq(substLevel(l1, succMap), substLevel(l2, succMap), offsetDiff)
    );
  }

  return tropicalLeq(l1, l2, offsetDiff);
}

export function levelEq(raw1: LevelExpr, raw2: LevelExpr): boolean {
  return levelLeq(raw1, raw2) && levelLeq(raw2, raw1);
}

export function prettyLevel(raw: LevelExpr): string {
  const l = normalizeLevel(raw);
  switch (l.tag) {
    case "Lit":
      return l.value === 0 ? "Prop" : l.value === 1 ? "Type" : `Type(${l.value - 1})`;
    case "Param":
      return `Sort(${l.name})`;
    case "Add":
      if (l.offset === 1) {
        return `Type(${prettyLevelInner(l.inner)})`;
      }
      if (l.inner.tag === "Param") {
        return `Type(${l.inner.name} + ${l.offset - 1})`;
      }
      return `Sort(${prettyLevelInner(l.inner)} + ${l.offset})`;
    case "Max":
      return `Sort(max(${prettyLevelInner(l.left)}, ${prettyLevelInner(l.right)}))`;
    case "IMax":
      return `Sort(imax(${prettyLevelInner(l.left)}, ${prettyLevelInner(l.right)}))`;
  }
}

export function prettyLevelInner(raw: LevelExpr): string {
  const l = normalizeLevel(raw);
  switch (l.tag) {
    case "Lit":
      return `${l.value}`;
    case "Param":
      return l.name;
    case "Add":
      return `${prettyLevelInner(l.inner)} + ${l.offset}`;
    case "Max":
      return `max(${prettyLevelInner(l.left)}, ${prettyLevelInner(l.right)})`;
    case "IMax":
      return `imax(${prettyLevelInner(l.left)}, ${prettyLevelInner(l.right)})`;
  }
}

export function extractLevelParams(expr: LevelExpr, out: Set<string>): void {
  collectParams(expr, out);
}

export function unifyLevelEq(
  metaNames: ReadonlySet<string>,
  solved: Map<string, LevelExpr>,
  pattern: LevelExpr,
  actual: LevelExpr,
): void {
  const p = substLevel(pattern, solved);
  const a = normalizeLevel(actual);
  if (p.tag === "Param" && metaNames.has(p.name)) {
    const used = new Set<string>();
    collectParams(a, used);
    if (!used.has(p.name)) {
      solved.set(p.name, a);
    }
    return;
  }
  if (p.tag === "Add" && p.inner.tag === "Param" && metaNames.has(p.inner.name)) {
    // e.g. ?u + 1 == 2  ->  ?u := 1 ;  ?u + 1 == v + 1 -> ?u := v ; ?u + 1 == Type(v) -> ?u := v
    if (a.tag === "Lit" && a.value >= p.offset) {
      solved.set(p.inner.name, { tag: "Lit", value: a.value - p.offset });
      return;
    }
    if (a.tag === "Add" && a.offset >= p.offset) {
      const rem = a.offset - p.offset;
      solved.set(p.inner.name, rem === 0 ? a.inner : addOffset(a.inner, rem));
      return;
    }
  }
  if (p.tag === "Max" && a.tag === "Max") {
    unifyLevelEq(metaNames, solved, p.left, a.left);
    unifyLevelEq(metaNames, solved, p.right, a.right);
  }
}
