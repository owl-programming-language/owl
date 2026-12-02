import type {
  CoreBinOpKind,
  CoreLit,
  CoreMatchCase,
  CoreTerm,
  DomainKind,
  SurfaceDecl,
  SurfaceExpr,
  SurfaceParam,
} from "./ast.mts";
import { OwlError, type Span } from "./errors.mts";
import { proveLinear } from "./linear.mts";
import {
  applyClosure,
  conv,
  evalCore,
  makeNeutralVar,
  prettyValue,
  quote,
  type GlobalEnumDef,
  type GlobalEnumVariant,
  type GlobalEntry,
  type GlobalEnv,
  type GlobalFnDef,
  type Value,
  type VType,
} from "./nbe.mts";

export interface LocalBinding {
  readonly name: string;
  readonly ty: VType;
  readonly tyCore: CoreTerm;
  readonly isProp: boolean;
  readonly level: number;
}

export interface CheckCtx {
  readonly globals: Map<string, GlobalEntry>;
  readonly locals: ReadonlyArray<LocalBinding>;
  readonly env: ReadonlyArray<Value>;
  readonly source: string;
}

export interface LawCheckResult {
  readonly name: string;
  readonly goal: CoreTerm;
}

export interface CheckedProgram {
  readonly globals: GlobalEnv;
  readonly declOrder: ReadonlyArray<string>;
  readonly laws: ReadonlyArray<LawCheckResult>;
}

function emptyCtx(source: string): CheckCtx {
  return {
    globals: new Map(),
    locals: [],
    env: [],
    source,
  };
}

function pushLocal(ctx: CheckCtx, name: string, ty: VType, isProp: boolean): CheckCtx {
  const level = ctx.env.length;
  const tyCore = quote(level, ty);
  const fresh = makeNeutralVar(level, name, ty);
  return {
    globals: ctx.globals,
    locals: [...ctx.locals, { name, ty, tyCore, isProp, level }],
    env: [...ctx.env, fresh],
    source: ctx.source,
  };
}

function localNames(ctx: CheckCtx): string[] {
  return ctx.locals.map((l) => l.name);
}

function isPropType(ctx: CheckCtx, ty: VType): boolean {
  const sort = typeOfType(ctx, ty);
  return sort === 0;
}

function typeOfType(ctx: CheckCtx, ty: VType): number {
  switch (ty.tag) {
    case "VSort":
      return ty.level + 1;
    case "VPrimType":
    case "VRecordType":
    case "VEnumType":
      return 1;
    case "VEqType":
      return 0;
    case "VPi": {
      const cod = applyClosure(ty.codomain, makeNeutralVar(ctx.env.length, ty.name, ty.domain));
      const nextCtx = pushLocal(ctx, ty.name, ty.domain, isPropType(ctx, ty.domain));
      const v = typeOfType(nextCtx, cod);
      if (v === 0) return 0;
      const u = typeOfType(ctx, ty.domain);
      return Math.max(u, v);
    }
    default:
      return 1;
  }
}

function expectSort(ctx: CheckCtx, val: Value, span?: Span): number {
  if (val.tag === "VSort") {
    return val.level;
  }
  throw new OwlError(
    "Type",
    `Expected a Type or Prop universe, got '${prettyValue(ctx.env.length, val, localNames(ctx))}'`,
    ctx.source,
    span,
  );
}

function unwrapRecordType(ctx: CheckCtx, val: VType, span?: Span): ReadonlyArray<{ readonly name: string; readonly ty: VType }> {
  if (val.tag === "VRecordType") {
    return val.fields;
  }
  throw new OwlError(
    "Type",
    `Expected a record type, got '${prettyValue(ctx.env.length, val, localNames(ctx))}'`,
    ctx.source,
    span,
  );
}

function checkIsType(
  ctx: CheckCtx,
  expr: SurfaceExpr,
): { readonly term: CoreTerm; readonly value: VType; readonly sortLevel: number } {
  // Special handling for `{ k: T, ... }` directly in type position -> RecordType
  if (expr.tag === "RecordLit" && expr.spread === null) {
    const fields: Array<{ readonly name: string; readonly ty: CoreTerm }> = [];
    const seen = new Set<string>();
    for (const f of expr.fields) {
      if (seen.has(f.name)) {
        throw new OwlError("Type", `Duplicate field '${f.name}' in record type`, ctx.source, f.span);
      }
      seen.add(f.name);
      const res = checkIsType(ctx, f.val);
      if (res.sortLevel === 0) {
        throw new OwlError(
          "Type",
          `Record field '${f.name}' cannot have Prop type in v0.1`,
          ctx.source,
          f.span,
        );
      }
      fields.push({ name: f.name, ty: res.term });
    }
    const term: CoreTerm = { tag: "RecordType", fields };
    const value = evalCore(ctx.env, ctx.globals, term);
    return { term, value, sortLevel: 1 };
  }

  const res = infer(ctx, expr);
  if (res.ty.tag === "VSort") {
    const value = evalCore(ctx.env, ctx.globals, res.term);
    return { term: res.term, value, sortLevel: res.ty.level };
  }

  // Boolean reflection: a Bool expression in a Prop/Type position lifts to Eq(Bool, expr, true)
  if (res.ty.tag === "VPrimType" && res.ty.kind === "Bool") {
    const lifted: CoreTerm = {
      tag: "EqType",
      ty: { tag: "PrimType", kind: "Bool" },
      left: res.term,
      right: { tag: "Lit", lit: { tag: "Bool", value: true } },
    };
    const value = evalCore(ctx.env, ctx.globals, lifted);
    return { term: lifted, value, sortLevel: 0 };
  }

  throw new OwlError(
    "Type",
    `Expected a Type or Prop, but '${prettyValue(ctx.env.length, res.ty, localNames(ctx))}' is not a type`,
    ctx.source,
    expr.span,
  );
}

function isDefinitelyContradictory(depth: number, eqTy: Value): string | null {
  if (eqTy.tag !== "VEqType") {
    return null;
  }
  const { left, right } = eqTy;
  if (left.tag === "VBool" && right.tag === "VBool" && left.value !== right.value) {
    return `${left.value} === ${right.value}`;
  }
  if (left.tag === "VNat" && right.tag === "VNat" && left.value !== right.value) {
    return `${left.value}n === ${right.value}n`;
  }
  if (left.tag === "VInt" && right.tag === "VInt" && left.value !== right.value) {
    return `${left.value} === ${right.value}`;
  }
  if (left.tag === "VString" && right.tag === "VString" && left.value !== right.value) {
    return `${JSON.stringify(left.value)} === ${JSON.stringify(right.value)}`;
  }
  if (
    left.tag === "VEnumVal" &&
    right.tag === "VEnumVal" &&
    left.enumName === right.enumName &&
    left.variant !== right.variant
  ) {
    return `${left.enumName}.${left.variant} === ${right.enumName}.${right.variant}`;
  }
  return null;
}

function replaceQuotedTerm(target: CoreTerm, from: CoreTerm, to: CoreTerm): CoreTerm {
  const fromJson = JSON.stringify(from, (_k, v) => (typeof v === "bigint" ? `${v}n` : v));
  const targetJson = JSON.stringify(target, (_k, v) => (typeof v === "bigint" ? `${v}n` : v));
  if (targetJson === fromJson) {
    return to;
  }
  switch (target.tag) {
    case "Var":
    case "Global":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "EnumType":
    case "Refl":
    case "Proof":
      return target;
    case "App":
      return {
        tag: "App",
        fn: replaceQuotedTerm(target.fn, from, to),
        arg: replaceQuotedTerm(target.arg, from, to),
      };
    case "Field":
      return {
        tag: "Field",
        target: replaceQuotedTerm(target.target, from, to),
        field: target.field,
      };
    case "Unary":
      return {
        tag: "Unary",
        op: target.op,
        expr: replaceQuotedTerm(target.expr, from, to),
      };
    case "Bin":
      return {
        tag: "Bin",
        op: target.op,
        domainKind: target.domainKind,
        left: replaceQuotedTerm(target.left, from, to),
        right: replaceQuotedTerm(target.right, from, to),
      };
    case "If":
      return {
        tag: "If",
        cond: replaceQuotedTerm(target.cond, from, to),
        thenBranch: replaceQuotedTerm(target.thenBranch, from, to),
        elseBranch: replaceQuotedTerm(target.elseBranch, from, to),
      };
    case "RecordLit":
      return {
        tag: "RecordLit",
        fields: target.fields.map((f) => ({
          name: f.name,
          val: replaceQuotedTerm(f.val, from, to),
        })),
      };
    case "EnumVal":
      return {
        tag: "EnumVal",
        enumName: target.enumName,
        variant: target.variant,
        fields: target.fields.map((f) => ({
          name: f.name,
          val: replaceQuotedTerm(f.val, from, to),
        })),
      };
    case "EqType":
      return {
        tag: "EqType",
        ty: replaceQuotedTerm(target.ty, from, to),
        left: replaceQuotedTerm(target.left, from, to),
        right: replaceQuotedTerm(target.right, from, to),
      };
    default:
      return target;
  }
}

function collectHypotheses(ctx: CheckCtx): Value[] {
  const hyps: Value[] = [];
  for (const b of ctx.locals) {
    if (b.isProp) {
      hyps.push(b.ty);
    }
  }
  return hyps;
}

function check(ctx: CheckCtx, expr: SurfaceExpr, expected: VType): CoreTerm {
  // Unannotated lambda checked against Pi
  if (expr.tag === "Lam" && expr.paramType === null) {
    if (expected.tag !== "VPi") {
      throw new OwlError(
        "Type",
        `Cannot check unannotated lambda against non-function type '${prettyValue(ctx.env.length, expected, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    const domIsProp = isPropType(ctx, expected.domain);
    const nextCtx = pushLocal(ctx, expr.param, expected.domain, domIsProp);
    const fresh = nextCtx.env[nextCtx.env.length - 1]!;
    const cod = applyClosure(expected.codomain, fresh);
    const bodyCore = check(nextCtx, expr.body, cod);
    return {
      tag: "Lam",
      name: expr.param,
      domain: quote(ctx.env.length, expected.domain),
      body: bodyCore,
    };
  }

  // Plain integer token checked against Int
  if (expr.tag === "IntToken" && !expr.explicitNat && expected.tag === "VPrimType" && expected.kind === "Int") {
    return { tag: "Lit", lit: { tag: "Int", value: expr.value } };
  }

  // Unary minus on plain integer token checked against Int
  if (
    expr.tag === "UnaryOp" &&
    expr.op === "-" &&
    expr.expr.tag === "IntToken" &&
    !expr.expr.explicitNat &&
    expected.tag === "VPrimType" &&
    expected.kind === "Int"
  ) {
    return { tag: "Lit", lit: { tag: "Int", value: -expr.expr.value } };
  }

  // Let binding checked against expected (keep checking body against expected)
  if (expr.tag === "Let") {
    let valCore: CoreTerm;
    let valTy: VType;
    if (expr.ty !== null) {
      const tyInfo = checkIsType(ctx, expr.ty);
      valTy = tyInfo.value;
      valCore = check(ctx, expr.val, valTy);
    } else {
      const inf = infer(ctx, expr.val);
      valCore = inf.term;
      valTy = inf.ty;
    }
    const valVal = evalCore(ctx.env, ctx.globals, valCore);
    const isProp = isPropType(ctx, valTy);
    const nextCtx: CheckCtx = {
      globals: ctx.globals,
      locals: [
        ...ctx.locals,
        {
          name: expr.name,
          ty: valTy,
          tyCore: quote(ctx.env.length, valTy),
          isProp,
          level: ctx.env.length,
        },
      ],
      env: [...ctx.env, valVal],
      source: ctx.source,
    };
    const bodyCore = check(nextCtx, expr.body, expected);
    return {
      tag: "Let",
      name: expr.name,
      ty: quote(ctx.env.length, valTy),
      val: valCore,
      body: bodyCore,
    };
  }

  // If checked against expected
  if (expr.tag === "If") {
    const condCore = check(ctx, expr.cond, { tag: "VPrimType", kind: "Bool" });
    const condVal = evalCore(ctx.env, ctx.globals, condCore);

    // Dependent refinement when branching on a local boolean variable or neutral
    let thenCtx = ctx;
    let elseCtx = ctx;
    if (condCore.tag === "Var") {
      const targetLevel = ctx.env.length - 1 - condCore.index;
      thenCtx = refineCtxAtLevel(ctx, targetLevel, { tag: "VBool", value: true });
      elseCtx = refineCtxAtLevel(ctx, targetLevel, { tag: "VBool", value: false });
    }
    // Also record condition truthiness as a local Prop hypothesis in each branch!
    const thenProp: VType = {
      tag: "VEqType",
      ty: { tag: "VPrimType", kind: "Bool" },
      left: condVal,
      right: { tag: "VBool", value: true },
    };
    const elseProp: VType = {
      tag: "VEqType",
      ty: { tag: "VPrimType", kind: "Bool" },
      left: condVal,
      right: { tag: "VBool", value: false },
    };
    const thenWithHyp = pushLocal(thenCtx, "_if_true", thenProp, true);
    const elseWithHyp = pushLocal(elseCtx, "_if_false", elseProp, true);

    const expectedQuoted = quote(ctx.env.length, expected);
    const expectedThen = evalCore(thenCtx.env, ctx.globals, expectedQuoted);
    const expectedElse = evalCore(elseCtx.env, ctx.globals, expectedQuoted);

    const thenCore = check(thenWithHyp, expr.thenBranch, expectedThen);
    const elseCore = check(elseWithHyp, expr.elseBranch, expectedElse);
    // Strip the dummy local hyp binder by wrapping in a Let or keeping direct?
    // Wait: if we pushed a local binder into thenWithHyp, De Bruijn indices inside thenCore
    // would be shifted by 1! So instead of pushing a binder onto env, push only onto `locals`!
    void thenCore;
    void elseCore;
    const thenCtxNoShift: CheckCtx = {
      ...thenCtx,
      locals: [
        ...thenCtx.locals,
        { name: "_if_true", ty: thenProp, tyCore: quote(thenCtx.env.length, thenProp), isProp: true, level: -1 },
      ],
    };
    const elseCtxNoShift: CheckCtx = {
      ...elseCtx,
      locals: [
        ...elseCtx.locals,
        { name: "_if_false", ty: elseProp, tyCore: quote(elseCtx.env.length, elseProp), isProp: true, level: -1 },
      ],
    };
    return {
      tag: "If",
      cond: condCore,
      thenBranch: check(thenCtxNoShift, expr.thenBranch, expectedThen),
      elseBranch: check(elseCtxNoShift, expr.elseBranch, expectedElse),
    };
  }

  // Dependent Match checked against expected
  if (expr.tag === "Match") {
    return checkMatch(ctx, expr, expected).term;
  }

  // Proof terms
  if (expr.tag === "Refl") {
    if (expected.tag !== "VEqType") {
      throw new OwlError(
        "Proof",
        `'refl' requires an equality goal, but expected '${prettyValue(ctx.env.length, expected, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    if (!conv(ctx.env.length, expected.left, expected.right)) {
      throw new OwlError(
        "Proof",
        `refl failed: left-hand side and right-hand side are not definitionally equal.\n  LHS: ${prettyValue(ctx.env.length, expected.left, localNames(ctx))}\n  RHS: ${prettyValue(ctx.env.length, expected.right, localNames(ctx))}`,
        ctx.source,
        expr.span,
      );
    }
    return {
      tag: "Refl",
      ty: quote(ctx.env.length, expected.ty),
      val: quote(ctx.env.length, expected.left),
    };
  }

  if (expr.tag === "Linear") {
    if (expected.tag !== "VEqType" && !(expected.tag === "VPrimType" && expected.kind === "Bool")) {
      throw new OwlError(
        "Proof",
        `'linear' requires a Prop / arithmetic goal, got '${prettyValue(ctx.env.length, expected, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    proveLinear(ctx.env.length, localNames(ctx), collectHypotheses(ctx), expected, ctx.source, expr.span);
    return { tag: "Proof", kind: "Linear" };
  }

  if (expr.tag === "Sym") {
    if (expected.tag !== "VEqType") {
      throw new OwlError("Proof", "'sym' requires an equality goal", ctx.source, expr.span);
    }
    const flipped: Value = {
      tag: "VEqType",
      ty: expected.ty,
      left: expected.right,
      right: expected.left,
    };
    check(ctx, expr.proof, flipped);
    return { tag: "Proof", kind: "Sym" };
  }

  if (expr.tag === "Trans") {
    if (expected.tag !== "VEqType") {
      throw new OwlError("Proof", "'trans' requires an equality goal", ctx.source, expr.span);
    }
    const p1 = infer(ctx, expr.left);
    if (p1.ty.tag !== "VEqType") {
      throw new OwlError("Proof", "First argument of 'trans' must be an equality proof", ctx.source, expr.left.span);
    }
    if (!conv(ctx.env.length, p1.ty.ty, expected.ty) || !conv(ctx.env.length, p1.ty.left, expected.left)) {
      throw new OwlError(
        "Proof",
        `First argument of 'trans' has type '${prettyValue(ctx.env.length, p1.ty, localNames(ctx))}', expected left side '${prettyValue(ctx.env.length, expected.left, localNames(ctx))}'`,
        ctx.source,
        expr.left.span,
      );
    }
    const restGoal: Value = {
      tag: "VEqType",
      ty: expected.ty,
      left: p1.ty.right,
      right: expected.right,
    };
    check(ctx, expr.right, restGoal);
    return { tag: "Proof", kind: "Trans" };
  }

  if (expr.tag === "Absurd") {
    const p = infer(ctx, expr.proof);
    const contradiction = isDefinitelyContradictory(ctx.env.length, p.ty);
    if (contradiction === null) {
      throw new OwlError(
        "Proof",
        `'absurd' requires a contradictory proof (e.g. false === true or distinct variants), got '${prettyValue(ctx.env.length, p.ty, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    return { tag: "Proof", kind: "Absurd" };
  }

  if (expr.tag === "Rewrite") {
    const eqRes = infer(ctx, expr.eqProof);
    if (eqRes.ty.tag !== "VEqType") {
      throw new OwlError("Proof", "'rewrite' requires an equality proof", ctx.source, expr.eqProof.span);
    }
    const depth = ctx.env.length;
    const goalQuoted = quote(depth, expected);
    const fromQuoted = quote(depth, eqRes.ty.left);
    const toQuoted = quote(depth, eqRes.ty.right);
    const rewrittenQuoted = replaceQuotedTerm(goalQuoted, fromQuoted, toQuoted);
    const rewrittenVal = evalCore(ctx.env, ctx.globals, rewrittenQuoted);
    check(ctx, expr.body, rewrittenVal);
    return { tag: "Proof", kind: "Rewrite" };
  }

  // Fallback: infer and check conversion
  const inferred = infer(ctx, expr);
  if (!conv(ctx.env.length, inferred.ty, expected)) {
    throw new OwlError(
      "Type",
      `Type mismatch:\n  Expected: ${prettyValue(ctx.env.length, expected, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, inferred.ty, localNames(ctx))}`,
      ctx.source,
      expr.span,
    );
  }
  return inferred.term;
}

function refineCtxAtLevel(ctx: CheckCtx, level: number, refinedVal: Value): CheckCtx {
  if (level < 0 || level >= ctx.env.length) {
    return ctx;
  }
  const newEnv = [...ctx.env];
  newEnv[level] = refinedVal;

  const newLocals: LocalBinding[] = [];
  for (const b of ctx.locals) {
    if (b.level >= 0 && b.level > level) {
      const reEvaluatedTy = evalCore(newEnv.slice(0, b.level), ctx.globals, b.tyCore);
      newLocals.push({
        ...b,
        ty: reEvaluatedTy,
      });
      if (b.level < newEnv.length && newEnv[b.level]?.tag === "VNeutral") {
        newEnv[b.level] = makeNeutralVar(b.level, b.name, reEvaluatedTy);
      }
    } else {
      newLocals.push(b);
    }
  }
  return {
    globals: ctx.globals,
    locals: newLocals,
    env: newEnv,
    source: ctx.source,
  };
}

function checkMatch(
  ctx: CheckCtx,
  expr: Extract<SurfaceExpr, { tag: "Match" }>,
  expected: VType | null,
): { readonly term: CoreTerm; readonly ty: VType } {
  const scrut = infer(ctx, expr.scrutinee);
  if (scrut.ty.tag !== "VEnumType") {
    throw new OwlError(
      "Type",
      `'match' scrutinee must be an enum type, got '${prettyValue(ctx.env.length, scrut.ty, localNames(ctx))}'`,
      ctx.source,
      expr.scrutinee.span,
    );
  }

  const enumName = scrut.ty.enumName;
  const enumDef = ctx.globals.get(enumName);
  if (!enumDef || enumDef.tag !== "Enum") {
    throw new OwlError("Type", `Unknown enum '${enumName}'`, ctx.source, expr.scrutinee.span);
  }

  const scrutineeLevel =
    scrut.term.tag === "Var" ? ctx.env.length - 1 - scrut.term.index : -1;

  const covered = new Set<string>();
  const coreCases: CoreMatchCase[] = [];
  let inferredBranchTy: VType | null = expected;

  for (const c of expr.cases) {
    if (c.enumQualifier !== undefined && c.enumQualifier !== enumName) {
      throw new OwlError(
        "Type",
        `Variant qualifier '${c.enumQualifier}' does not match enum '${enumName}'`,
        ctx.source,
        c.span,
      );
    }
    const vDef = enumDef.variants.find((v) => v.name === c.variant);
    if (!vDef) {
      throw new OwlError(
        "Type",
        `Enum '${enumName}' has no variant '${c.variant}'`,
        ctx.source,
        c.span,
      );
    }
    if (covered.has(c.variant)) {
      throw new OwlError(
        "Type",
        `Duplicate match case '${enumName}.${c.variant}'`,
        ctx.source,
        c.span,
      );
    }
    covered.add(c.variant);

    if (c.bindings.length !== vDef.fields.length) {
      throw new OwlError(
        "Type",
        `Variant '${enumName}.${c.variant}' expects ${vDef.fields.length} binding(s), got ${c.bindings.length}`,
        ctx.source,
        c.span,
      );
    }

    let branchCtx = ctx;
    const fieldVars: Array<{ readonly name: string; readonly val: Value }> = [];
    for (let i = 0; i < vDef.fields.length; i++) {
      const fDef = vDef.fields[i]!;
      const bName = c.bindings[i]!;
      const fTy = evalCore([], ctx.globals, fDef.ty);
      branchCtx = pushLocal(branchCtx, bName, fTy, isPropType(branchCtx, fTy));
      fieldVars.push({ name: fDef.name, val: branchCtx.env[branchCtx.env.length - 1]! });
    }

    if (scrutineeLevel >= 0) {
      const refinedEnumVal: Value = {
        tag: "VEnumVal",
        enumName,
        variant: vDef.name,
        fields: fieldVars,
      };
      branchCtx = refineCtxAtLevel(branchCtx, scrutineeLevel, refinedEnumVal);
    }

    let bodyCore: CoreTerm;
    if (inferredBranchTy !== null) {
      const expectedAtParent = quote(ctx.env.length, inferredBranchTy);
      const refinedExpected = evalCore(branchCtx.env.slice(0, ctx.env.length), ctx.globals, expectedAtParent);
      bodyCore = check(branchCtx, c.body, refinedExpected);
    } else {
      const inf = infer(branchCtx, c.body);
      bodyCore = inf.term;
      inferredBranchTy = inf.ty;
    }

    coreCases.push({
      variant: c.variant,
      bindings: c.bindings,
      body: bodyCore,
    });
  }

  const missing = enumDef.variants.filter((v) => !covered.has(v.name)).map((v) => v.name);
  if (missing.length > 0) {
    throw new OwlError(
      "Type",
      `Non-exhaustive match on '${enumName}': missing case(s) ${missing.map((m) => `'${m}'`).join(", ")}`,
      ctx.source,
      expr.span,
    );
  }

  return {
    term: {
      tag: "Match",
      enumName,
      scrutinee: scrut.term,
      cases: coreCases,
    },
    ty: inferredBranchTy ?? { tag: "VPrimType", kind: "Unit" },
  };
}

function inferNumericBin(
  ctx: CheckCtx,
  leftExpr: SurfaceExpr,
  rightExpr: SurfaceExpr,
  span?: Span,
): {
  readonly left: CoreTerm;
  readonly right: CoreTerm;
  readonly domainKind: DomainKind;
  readonly domainTy: VType;
} {
  // Check if one side forces Int while the other is an unannotated integer token
  const leftIsPlainNum = leftExpr.tag === "IntToken" && !leftExpr.explicitNat;
  const rightIsPlainNum = rightExpr.tag === "IntToken" && !rightExpr.explicitNat;

  if (leftIsPlainNum && !rightIsPlainNum) {
    const r = infer(ctx, rightExpr);
    if (r.ty.tag === "VPrimType" && r.ty.kind === "Int") {
      const l = check(ctx, leftExpr, r.ty);
      return { left: l, right: r.term, domainKind: "Int", domainTy: r.ty };
    }
  }
  if (rightIsPlainNum && !leftIsPlainNum) {
    const l = infer(ctx, leftExpr);
    if (l.ty.tag === "VPrimType" && l.ty.kind === "Int") {
      const r = check(ctx, rightExpr, l.ty);
      return { left: l.term, right: r, domainKind: "Int", domainTy: l.ty };
    }
  }

  const l = infer(ctx, leftExpr);
  if (l.ty.tag !== "VPrimType" || (l.ty.kind !== "Nat" && l.ty.kind !== "Int")) {
    throw new OwlError(
      "Type",
      `Arithmetic operator expects Nat or Int, got '${prettyValue(ctx.env.length, l.ty, localNames(ctx))}'`,
      ctx.source,
      span,
    );
  }
  const rCore = check(ctx, rightExpr, l.ty);
  return { left: l.term, right: rCore, domainKind: l.ty.kind, domainTy: l.ty };
}

function infer(ctx: CheckCtx, expr: SurfaceExpr): { readonly term: CoreTerm; readonly ty: VType } {
  switch (expr.tag) {
    case "Sort":
      return {
        term: { tag: "Sort", level: expr.level },
        ty: { tag: "VSort", level: expr.level + 1 },
      };

    case "PrimType":
      return {
        term: { tag: "PrimType", kind: expr.kind },
        ty: { tag: "VSort", level: 1 },
      };

    case "IntToken":
      return {
        term: { tag: "Lit", lit: { tag: "Nat", value: expr.value } },
        ty: { tag: "VPrimType", kind: "Nat" },
      };

    case "BoolLit":
      return {
        term: { tag: "Lit", lit: { tag: "Bool", value: expr.value } },
        ty: { tag: "VPrimType", kind: "Bool" },
      };

    case "StringLit":
      return {
        term: { tag: "Lit", lit: { tag: "String", value: expr.value } },
        ty: { tag: "VPrimType", kind: "String" },
      };

    case "UnitLit":
      return {
        term: { tag: "Lit", lit: { tag: "Unit" } },
        ty: { tag: "VPrimType", kind: "Unit" },
      };

    case "Var": {
      for (let i = ctx.locals.length - 1; i >= 0; i--) {
        const b = ctx.locals[i]!;
        if (b.name === expr.name && b.level >= 0) {
          return {
            term: { tag: "Var", index: ctx.env.length - 1 - b.level, debugName: b.name },
            ty: b.ty,
          };
        }
      }
      const g = ctx.globals.get(expr.name);
      if (g) {
        if (g.tag === "Fn") {
          return {
            term: { tag: "Global", name: expr.name },
            ty: evalCore([], ctx.globals, g.fullType),
          };
        }
        if (g.tag === "TypeAlias") {
          return {
            term: { tag: "Global", name: expr.name },
            ty: g.ty,
          };
        }
        if (g.tag === "Enum") {
          return {
            term: { tag: "EnumType", enumName: expr.name },
            ty: { tag: "VSort", level: 1 },
          };
        }
      }
      throw new OwlError("Type", `Undefined identifier '${expr.name}'`, ctx.source, expr.span);
    }

    case "Pi": {
      const dom = checkIsType(ctx, expr.domain);
      const domIsProp = dom.sortLevel === 0;
      const nextCtx = pushLocal(ctx, expr.param, dom.value, domIsProp);
      const cod = checkIsType(nextCtx, expr.codomain);
      const piLevel = cod.sortLevel === 0 ? 0 : Math.max(dom.sortLevel, cod.sortLevel);
      return {
        term: { tag: "Pi", name: expr.param, domain: dom.term, codomain: cod.term },
        ty: { tag: "VSort", level: piLevel },
      };
    }

    case "Lam": {
      if (expr.paramType === null) {
        throw new OwlError(
          "Type",
          `Cannot infer type of unannotated lambda parameter '${expr.param}'; add a type annotation`,
          ctx.source,
          expr.span,
        );
      }
      const dom = checkIsType(ctx, expr.paramType);
      const domIsProp = dom.sortLevel === 0;
      const nextCtx = pushLocal(ctx, expr.param, dom.value, domIsProp);
      const body = infer(nextCtx, expr.body);
      const codCore = quote(nextCtx.env.length, body.ty);
      return {
        term: { tag: "Lam", name: expr.param, domain: dom.term, body: body.term },
        ty: {
          tag: "VPi",
          name: expr.param,
          domain: dom.value,
          codomain: { env: ctx.env, globals: ctx.globals, body: codCore },
        },
      };
    }

    case "App": {
      const fnRes = infer(ctx, expr.fn);
      if (fnRes.ty.tag !== "VPi") {
        throw new OwlError(
          "Type",
          `Cannot call non-function of type '${prettyValue(ctx.env.length, fnRes.ty, localNames(ctx))}'`,
          ctx.source,
          expr.fn.span,
        );
      }
      const argCore = check(ctx, expr.arg, fnRes.ty.domain);
      const argVal = evalCore(ctx.env, ctx.globals, argCore);
      const retTy = applyClosure(fnRes.ty.codomain, argVal);
      return {
        term: { tag: "App", fn: fnRes.term, arg: argCore },
        ty: retTy,
      };
    }

    case "Let": {
      let valCore: CoreTerm;
      let valTy: VType;
      if (expr.ty !== null) {
        const tyInfo = checkIsType(ctx, expr.ty);
        valTy = tyInfo.value;
        valCore = check(ctx, expr.val, valTy);
      } else {
        const inf = infer(ctx, expr.val);
        valCore = inf.term;
        valTy = inf.ty;
      }
      const valVal = evalCore(ctx.env, ctx.globals, valCore);
      const isProp = isPropType(ctx, valTy);
      const nextCtx: CheckCtx = {
        globals: ctx.globals,
        locals: [
          ...ctx.locals,
          {
            name: expr.name,
            ty: valTy,
            tyCore: quote(ctx.env.length, valTy),
            isProp,
            level: ctx.env.length,
          },
        ],
        env: [...ctx.env, valVal],
        source: ctx.source,
      };
      const body = infer(nextCtx, expr.body);
      const bodyTyCore = quote(nextCtx.env.length, body.ty);
      const retTy = evalCore([...ctx.env, valVal], ctx.globals, bodyTyCore);
      return {
        term: {
          tag: "Let",
          name: expr.name,
          ty: quote(ctx.env.length, valTy),
          val: valCore,
          body: body.term,
        },
        ty: retTy,
      };
    }

    case "If": {
      const condCore = check(ctx, expr.cond, { tag: "VPrimType", kind: "Bool" });
      const thenRes = infer(ctx, expr.thenBranch);
      const elseCore = check(ctx, expr.elseBranch, thenRes.ty);
      return {
        term: { tag: "If", cond: condCore, thenBranch: thenRes.term, elseBranch: elseCore },
        ty: thenRes.ty,
      };
    }

    case "RecordType": {
      const fields = expr.fields.map((f) => ({
        name: f.name,
        ty: checkIsType(ctx, f.ty).term,
      }));
      return {
        term: { tag: "RecordType", fields },
        ty: { tag: "VSort", level: 1 },
      };
    }

    case "RecordLit": {
      if (expr.spread !== null) {
        const base = infer(ctx, expr.spread);
        const baseFields = unwrapRecordType(ctx, base.ty, expr.spread.span);
        const overrides = new Map<string, { readonly val: SurfaceExpr; readonly span?: Span }>();
        for (const f of expr.fields) {
          if (!baseFields.some((bf) => bf.name === f.name)) {
            throw new OwlError(
              "Type",
              `Unknown field '${f.name}' in record spread`,
              ctx.source,
              f.span,
            );
          }
          overrides.set(f.name, { val: f.val, span: f.span });
        }
        const finalFields: Array<{ readonly name: string; readonly val: CoreTerm }> = [];
        for (const bf of baseFields) {
          const ov = overrides.get(bf.name);
          if (ov) {
            finalFields.push({ name: bf.name, val: check(ctx, ov.val, bf.ty) });
          } else {
            finalFields.push({
              name: bf.name,
              val: { tag: "Field", target: base.term, field: bf.name },
            });
          }
        }
        return {
          term: { tag: "RecordLit", fields: finalFields },
          ty: base.ty,
        };
      }

      const inferredFields = expr.fields.map((f) => ({
        name: f.name,
        res: infer(ctx, f.val),
        span: f.span,
      }));

      // In unified λC: if every field expression has a Sort type (e.g., { x: Nat, y: Bool }),
      // elaborate as a RecordType!
      if (
        inferredFields.length > 0 &&
        inferredFields.every((f) => f.res.ty.tag === "VSort" && f.res.ty.level > 0)
      ) {
        return {
          term: {
            tag: "RecordType",
            fields: inferredFields.map((f) => ({ name: f.name, ty: f.res.term })),
          },
          ty: { tag: "VSort", level: 1 },
        };
      }

      return {
        term: {
          tag: "RecordLit",
          fields: inferredFields.map((f) => ({ name: f.name, val: f.res.term })),
        },
        ty: {
          tag: "VRecordType",
          fields: inferredFields.map((f) => ({ name: f.name, ty: f.res.ty })),
        },
      };
    }

    case "Field": {
      // Enum constructor lookup: EnumName.Variant
      if (expr.target.tag === "Var") {
        const g = ctx.globals.get(expr.target.name);
        if (g && g.tag === "Enum") {
          const variant = g.variants.find((v) => v.name === expr.field);
          if (!variant) {
            throw new OwlError(
              "Type",
              `Enum '${g.name}' has no variant '${expr.field}'`,
              ctx.source,
              expr.span,
            );
          }
          if (variant.fields.length === 0) {
            return {
              term: { tag: "EnumVal", enumName: g.name, variant: variant.name, fields: [] },
              ty: { tag: "VEnumType", enumName: g.name },
            };
          }
          // Build curried constructor lambda: (f0: T0) => ... => EnumVal(Enum, Variant, ...)
          const n = variant.fields.length;
          let ctorTerm: CoreTerm = {
            tag: "EnumVal",
            enumName: g.name,
            variant: variant.name,
            fields: variant.fields.map((f, idx) => ({
              name: f.name,
              val: { tag: "Var", index: n - 1 - idx, debugName: f.name },
            })),
          };
          let ctorTy: CoreTerm = { tag: "EnumType", enumName: g.name };
          for (let i = n - 1; i >= 0; i--) {
            const f = variant.fields[i]!;
            ctorTerm = { tag: "Lam", name: f.name, domain: f.ty, body: ctorTerm };
            ctorTy = { tag: "Pi", name: f.name, domain: f.ty, codomain: ctorTy };
          }
          return {
            term: ctorTerm,
            ty: evalCore([], ctx.globals, ctorTy),
          };
        }
      }

      const targetRes = infer(ctx, expr.target);
      const fields = unwrapRecordType(ctx, targetRes.ty, expr.target.span);
      const f = fields.find((item) => item.name === expr.field);
      if (!f) {
        throw new OwlError(
          "Type",
          `Record has no field '${expr.field}'`,
          ctx.source,
          expr.span,
        );
      }
      return {
        term: { tag: "Field", target: targetRes.term, field: expr.field },
        ty: f.ty,
      };
    }

    case "Match":
      return checkMatch(ctx, expr, null);

    case "UnaryOp": {
      if (expr.op === "!") {
        const inner = check(ctx, expr.expr, { tag: "VPrimType", kind: "Bool" });
        return {
          term: { tag: "Unary", op: "!", expr: inner },
          ty: { tag: "VPrimType", kind: "Bool" },
        };
      }
      // Unary '-' on integer literal or Int expression
      if (expr.expr.tag === "IntToken" && !expr.expr.explicitNat) {
        return {
          term: { tag: "Lit", lit: { tag: "Int", value: -expr.expr.value } },
          ty: { tag: "VPrimType", kind: "Int" },
        };
      }
      const inner = check(ctx, expr.expr, { tag: "VPrimType", kind: "Int" });
      return {
        term: { tag: "Unary", op: "-", expr: inner },
        ty: { tag: "VPrimType", kind: "Int" },
      };
    }

    case "BinOp": {
      const { op } = expr;
      if (op === "+" || op === "-" || op === "*") {
        // Allow String concatenation with '+'
        if (op === "+") {
          const lInf = infer(ctx, expr.left);
          if (lInf.ty.tag === "VPrimType" && lInf.ty.kind === "String") {
            const rCore = check(ctx, expr.right, lInf.ty);
            return {
              term: { tag: "Bin", op: "+", domainKind: "String", left: lInf.term, right: rCore },
              ty: lInf.ty,
            };
          }
        }
        const num = inferNumericBin(ctx, expr.left, expr.right, expr.span);
        return {
          term: {
            tag: "Bin",
            op,
            domainKind: num.domainKind,
            left: num.left,
            right: num.right,
          },
          ty: num.domainTy,
        };
      }

      if (op === "<=" || op === "<" || op === ">=" || op === ">") {
        const num = inferNumericBin(ctx, expr.left, expr.right, expr.span);
        return {
          term: {
            tag: "Bin",
            op,
            domainKind: num.domainKind,
            left: num.left,
            right: num.right,
          },
          ty: { tag: "VPrimType", kind: "Bool" },
        };
      }

      if (op === "&&" || op === "||") {
        const boolTy: VType = { tag: "VPrimType", kind: "Bool" };
        const lCore = check(ctx, expr.left, boolTy);
        const rCore = check(ctx, expr.right, boolTy);
        return {
          term: { tag: "Bin", op, domainKind: "Bool", left: lCore, right: rCore },
          ty: boolTy,
        };
      }

      if (op === "==" || op === "!=") {
        const leftIsPlain = expr.left.tag === "IntToken" && !expr.left.explicitNat;
        const rightIsPlain = expr.right.tag === "IntToken" && !expr.right.explicitNat;
        let lCore: CoreTerm;
        let rCore: CoreTerm;
        let eqTy: VType;
        if (leftIsPlain && !rightIsPlain) {
          const rInf = infer(ctx, expr.right);
          eqTy = rInf.ty;
          rCore = rInf.term;
          lCore = check(ctx, expr.left, eqTy);
        } else {
          const lInf = infer(ctx, expr.left);
          eqTy = lInf.ty;
          lCore = lInf.term;
          rCore = check(ctx, expr.right, eqTy);
        }
        const dk: DomainKind = eqTy.tag === "VPrimType" ? eqTy.kind : "Gen";
        return {
          term: { tag: "Bin", op, domainKind: dk, left: lCore, right: rCore },
          ty: { tag: "VPrimType", kind: "Bool" },
        };
      }

      throw new OwlError("Type", `Unsupported operator '${op}'`, ctx.source, expr.span);
    }

    case "EqType": {
      let tyCore: CoreTerm;
      let tyVal: VType;
      let lCore: CoreTerm;
      let rCore: CoreTerm;
      if (expr.ty !== null) {
        const tyInfo = checkIsType(ctx, expr.ty);
        tyCore = tyInfo.term;
        tyVal = tyInfo.value;
        lCore = check(ctx, expr.left, tyVal);
        rCore = check(ctx, expr.right, tyVal);
      } else {
        const leftIsPlain = expr.left.tag === "IntToken" && !expr.left.explicitNat;
        const rightIsPlain = expr.right.tag === "IntToken" && !expr.right.explicitNat;
        if (leftIsPlain && !rightIsPlain) {
          const rInf = infer(ctx, expr.right);
          tyVal = rInf.ty;
          tyCore = quote(ctx.env.length, tyVal);
          rCore = rInf.term;
          lCore = check(ctx, expr.left, tyVal);
        } else {
          const lInf = infer(ctx, expr.left);
          tyVal = lInf.ty;
          tyCore = quote(ctx.env.length, tyVal);
          lCore = lInf.term;
          rCore = check(ctx, expr.right, tyVal);
        }
      }
      return {
        term: { tag: "EqType", ty: tyCore, left: lCore, right: rCore },
        ty: { tag: "VSort", level: 0 },
      };
    }

    case "Refl":
    case "Linear":
    case "Sym":
    case "Trans":
    case "Rewrite":
    case "Absurd":
      throw new OwlError(
        "Proof",
        `Cannot infer type of proof term '${expr.tag}' without an expected goal type`,
        ctx.source,
        expr.span,
      );
  }
}

function checkParamsAndBody(
  ctx: CheckCtx,
  params: ReadonlyArray<SurfaceParam>,
  body: SurfaceExpr,
  retTypeExpr: SurfaceExpr | null,
): {
  readonly paramDefs: ReadonlyArray<{ readonly name: string; readonly ty: CoreTerm; readonly isProp: boolean }>;
  readonly retTypeCore: CoreTerm;
  readonly fullTypeCore: CoreTerm;
  readonly fullBodyCore: CoreTerm;
} {
  let curCtx = ctx;
  const paramDefs: Array<{ readonly name: string; readonly ty: CoreTerm; readonly isProp: boolean }> = [];
  for (const p of params) {
    const tyInfo = checkIsType(curCtx, p.ty);
    const isProp = tyInfo.sortLevel === 0;
    paramDefs.push({ name: p.name, ty: tyInfo.term, isProp });
    curCtx = pushLocal(curCtx, p.name, tyInfo.value, isProp);
  }

  let retTypeCore: CoreTerm;
  let retTypeVal: VType;
  if (retTypeExpr !== null) {
    const retInfo = checkIsType(curCtx, retTypeExpr);
    retTypeCore = retInfo.term;
    retTypeVal = retInfo.value;
  } else {
    throw new OwlError("Type", "Missing return/goal type", ctx.source);
  }

  const bodyCore = check(curCtx, body, retTypeVal);

  let fullTypeCore = retTypeCore;
  let fullBodyCore = bodyCore;
  for (let i = paramDefs.length - 1; i >= 0; i--) {
    const pd = paramDefs[i]!;
    fullTypeCore = { tag: "Pi", name: pd.name, domain: pd.ty, codomain: fullTypeCore };
    fullBodyCore = { tag: "Lam", name: pd.name, domain: pd.ty, body: fullBodyCore };
  }

  return { paramDefs, retTypeCore, fullTypeCore, fullBodyCore };
}

export function checkProgram(decls: ReadonlyArray<SurfaceDecl>, source: string): CheckedProgram {
  const ctx = emptyCtx(source);
  const declOrder: string[] = [];
  const laws: LawCheckResult[] = [];

  for (const decl of decls) {
    if (ctx.globals.has(decl.name)) {
      throw new OwlError("Type", `Duplicate top-level declaration '${decl.name}'`, source, decl.span);
    }

    switch (decl.tag) {
      case "TypeDecl": {
        let curCtx = ctx;
        const paramDefs: Array<{ readonly name: string; readonly ty: CoreTerm; readonly isProp: boolean }> = [];
        for (const p of decl.params) {
          const pInfo = checkIsType(curCtx, p.ty);
          const isProp = pInfo.sortLevel === 0;
          paramDefs.push({ name: p.name, ty: pInfo.term, isProp });
          curCtx = pushLocal(curCtx, p.name, pInfo.value, isProp);
        }
        const bodyInfo = checkIsType(curCtx, decl.body);
        let fullTerm = bodyInfo.term;
        let fullTyCore: CoreTerm = { tag: "Sort", level: bodyInfo.sortLevel };
        for (let i = paramDefs.length - 1; i >= 0; i--) {
          const pd = paramDefs[i]!;
          fullTerm = { tag: "Lam", name: pd.name, domain: pd.ty, body: fullTerm };
          const sortLvl = bodyInfo.sortLevel === 0 ? 0 : Math.max(1, bodyInfo.sortLevel);
          fullTyCore = { tag: "Pi", name: pd.name, domain: pd.ty, codomain: fullTyCore };
          void sortLvl;
        }
        const value = evalCore([], ctx.globals, fullTerm);
        const ty = evalCore([], ctx.globals, fullTyCore);
        ctx.globals.set(decl.name, { tag: "TypeAlias", name: decl.name, value, ty });
        declOrder.push(decl.name);
        break;
      }

      case "EnumDecl": {
        const seenVariants = new Set<string>();
        const variants: GlobalEnumVariant[] = [];
        for (const v of decl.variants) {
          if (seenVariants.has(v.name)) {
            throw new OwlError(
              "Type",
              `Duplicate variant '${v.name}' in enum '${decl.name}'`,
              source,
              v.span,
            );
          }
          seenVariants.add(v.name);
          const fields: Array<{ readonly name: string; readonly ty: CoreTerm }> = [];
          const seenFields = new Set<string>();
          for (const f of v.fields) {
            if (seenFields.has(f.name)) {
              throw new OwlError(
                "Type",
                `Duplicate field '${f.name}' in variant '${decl.name}.${v.name}'`,
                source,
                f.span,
              );
            }
            seenFields.add(f.name);
            const fTy = checkIsType(ctx, f.ty);
            fields.push({ name: f.name, ty: fTy.term });
          }
          variants.push({ name: v.name, fields });
        }
        const enumDef: GlobalEnumDef = { tag: "Enum", name: decl.name, variants };
        ctx.globals.set(decl.name, enumDef);
        declOrder.push(decl.name);
        break;
      }

      case "FnDecl": {
        const res = checkParamsAndBody(ctx, decl.params, decl.body, decl.retType);
        const value = evalCore([], ctx.globals, res.fullBodyCore);
        const fnDef: GlobalFnDef = {
          tag: "Fn",
          name: decl.name,
          params: res.paramDefs,
          retType: res.retTypeCore,
          fullType: res.fullTypeCore,
          body: res.fullBodyCore,
          value,
        };
        ctx.globals.set(decl.name, fnDef);
        declOrder.push(decl.name);
        break;
      }

      case "LawDecl": {
        const res = checkParamsAndBody(ctx, decl.params, decl.proof, decl.goal);
        // Verify that the goal is indeed a Prop (Sort 0) or Bool proposition
        let curCtx = ctx;
        for (const p of decl.params) {
          const pInfo = checkIsType(curCtx, p.ty);
          curCtx = pushLocal(curCtx, p.name, pInfo.value, pInfo.sortLevel === 0);
        }
        const goalInfo = checkIsType(curCtx, decl.goal);
        if (goalInfo.sortLevel !== 0) {
          throw new OwlError(
            "Proof",
            `Law '${decl.name}' goal must be a Prop (Sort 0), got Type(${goalInfo.sortLevel - 1})`,
            source,
            decl.goal.span,
          );
        }
        laws.push({ name: decl.name, goal: res.retTypeCore });
        break;
      }
    }
  }

  return { globals: ctx.globals, declOrder, laws };
}

export function inferExpr(source: string): { readonly term: CoreTerm; readonly ty: VType } {
  // Helper for standalone single-expression testing
  throw new Error(`Use parseExpr + checkProgram for ${source}`);
}
