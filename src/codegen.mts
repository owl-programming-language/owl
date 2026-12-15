import type { CoreTerm } from "./ast.mts";
import type { CheckedProgram } from "./check.mts";
import {
  applyClosure,
  areDefinitelyDisjoint,
  buildUnivSubst,
  conv,
  evalCore,
  makeNeutralVar,
  maxFreeLevelValue,
  owlIntDiv,
  owlIntMod,
  owlNatDiv,
  owlNatMod,
  quote,
  resolveGlobalTerm,
  type GlobalEntry,
  type GlobalEnumDef,
  type GlobalEnv,
  type GlobalFnDef,
  type Value,
} from "./nbe.mts";
import { substLevel } from "./universe.mts";

const OWL_TYPE_ARGS = Symbol("owl.typeArgs");
const OWL_IMPLICIT_FIELDS = Symbol("owl.implicitFields");
const OWL_HAS_ERASED_TYPE = Symbol("owl.hasErasedType");
const OWL_ORIG_FN = Symbol("owl.origFn");
const OWL_CURRIED_LAM = Symbol("owl.curriedLam");
const OWL_UNCURRIED_ARITY = Symbol("owl.uncurriedArity");
const OWL_CALLBACK_META = Symbol("owl.callbackMeta");
const OWL_ERASED_PROOF_FIELDS = Symbol("owl.erasedProofFields");
const OWL_ERASED_PROOF_KINDS = Symbol("owl.erasedProofKinds");
const OWL_ERASED_PROOF_PROPS = Symbol("owl.erasedProofProps");
const PUBLIC_PROOF_META = Symbol("owl.publicProof");
const OWL_LAM_META = Symbol("owl.lamMeta");
const OWL_TYPE_ARG_VALUE = Symbol("owl.typeArgValue");
const internalLams = new WeakSet<Function>();

type RuntimeLamMeta = {
  readonly domVal: Value;
  readonly isType: boolean;
  readonly isProp: boolean;
};

function getRuntimeLamMeta(val: unknown): RuntimeLamMeta | undefined {
  if (typeof val !== "function") return undefined;
  return (val as unknown as Record<PropertyKey, unknown>)[OWL_LAM_META] as RuntimeLamMeta | undefined;
}

function attachRuntimeLamMeta<T extends (...args: unknown[]) => unknown>(fn: T, meta: RuntimeLamMeta): T {
  Object.defineProperty(fn, OWL_LAM_META, {
    value: meta,
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return fn;
}

function markInternalLam<T extends (...args: unknown[]) => unknown>(fn: T): T {
  internalLams.add(fn);
  return fn;
}

function isInternalLam(val: unknown): boolean {
  return typeof val === "function" && internalLams.has(val);
}

function makeTypeArgBox(val: Value): object {
  return { [OWL_TYPE_ARG_VALUE]: val };
}

function getTypeArgValue(val: unknown): Value | undefined {
  if (typeof val !== "object" || val === null) return undefined;
  const meta = (val as Record<PropertyKey, unknown>)[OWL_TYPE_ARG_VALUE];
  return meta as Value | undefined;
}

// Sentinel callable returned for erased types/proofs/laws so calling an erased
// helper/law proof term as an argument to another function safely erases to itself.
const ERASED_PROOF: (..._args: unknown[]) => unknown = () => ERASED_PROOF;

function makePublicProofValue(prop: Value | null): (...args: unknown[]) => unknown {
  const fn = ((..._args: unknown[]) => fn) as ((...args: unknown[]) => unknown);
  Object.defineProperty(fn, PUBLIC_PROOF_META, {
    value: Object.freeze({ prop }),
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return fn;
}

function needsPublicExposure(val: unknown, visited = new WeakSet<object>()): boolean {
  if (typeof val === "function") return internalLams.has(val);
  if (val === null || typeof val !== "object") return false;
  if (visited.has(val)) return false;
  visited.add(val);
  if (Array.isArray(val)) {
    for (let i = 0; i < val.length; i++) {
      if (needsPublicExposure(val[i], visited)) return true;
    }
    return false;
  }
  if (val instanceof Map) {
    for (const [k, v] of val.entries()) {
      if (needsPublicExposure(k, visited) || needsPublicExposure(v, visited)) return true;
    }
    return false;
  }
  if (val instanceof Set) {
    for (const v of val.values()) {
      if (needsPublicExposure(v, visited)) return true;
    }
    return false;
  }
  for (const key of Reflect.ownKeys(val)) {
    if (typeof key === "symbol" && isOwlInternalSymbol(key)) continue;
    const desc = Object.getOwnPropertyDescriptor(val, key);
    if (desc && "value" in desc && needsPublicExposure(desc.value, visited)) return true;
  }
  return false;
}

function cloneForPublicExposure(val: unknown, seen: WeakMap<object, unknown>): unknown {
  if (typeof val === "function") {
    if (!internalLams.has(val)) return val;
    const rawFn = val as (...args: unknown[]) => unknown;
    return (...args: unknown[]) => exposePublicValue(rawFn(...args));
  }
  if (val === null || typeof val !== "object") return val;
  const obj = val as object;
  const existing = seen.get(obj);
  if (existing !== undefined) return existing;
  if (Array.isArray(val)) {
    const clone = new Array<unknown>(val.length);
    Object.setPrototypeOf(clone, Object.getPrototypeOf(val));
    seen.set(obj, clone);
    for (let i = 0; i < val.length; i++) {
      if (i in val) clone[i] = cloneForPublicExposure(val[i], seen);
    }
    for (const key of Reflect.ownKeys(val)) {
      if (typeof key === "string" && /^(0|[1-9]\d*)$/.test(key) && Number(key) < val.length) continue;
      const desc = Object.getOwnPropertyDescriptor(val, key);
      if (!desc) continue;
      if (typeof key === "symbol" && isOwlInternalSymbol(key)) {
        Object.defineProperty(clone, key, desc);
      } else if ("value" in desc) {
        Object.defineProperty(clone, key, { ...desc, value: cloneForPublicExposure(desc.value, seen) });
      } else {
        Object.defineProperty(clone, key, desc);
      }
    }
    return clone;
  }
  if (val instanceof Map) {
    const clone = new Map<unknown, unknown>();
    Object.setPrototypeOf(clone, Object.getPrototypeOf(val));
    seen.set(obj, clone);
    for (const [k, v] of val.entries()) {
      clone.set(cloneForPublicExposure(k, seen), cloneForPublicExposure(v, seen));
    }
    return clone;
  }
  if (val instanceof Set) {
    const clone = new Set<unknown>();
    Object.setPrototypeOf(clone, Object.getPrototypeOf(val));
    seen.set(obj, clone);
    for (const v of val.values()) {
      clone.add(cloneForPublicExposure(v, seen));
    }
    return clone;
  }
  const clone = Object.create(Object.getPrototypeOf(obj)) as object;
  seen.set(obj, clone);
  for (const key of Reflect.ownKeys(obj)) {
    const desc = Object.getOwnPropertyDescriptor(obj, key);
    if (!desc) continue;
    if (typeof key === "symbol" && isOwlInternalSymbol(key)) {
      Object.defineProperty(clone, key, desc);
    } else if ("value" in desc) {
      Object.defineProperty(clone, key, { ...desc, value: cloneForPublicExposure(desc.value, seen) });
    } else {
      Object.defineProperty(clone, key, desc);
    }
  }
  return clone;
}

function exposePublicValue(val: unknown, seen = new WeakMap<object, unknown>()): unknown {
  if (typeof val === "function") {
    if (!internalLams.has(val)) return val;
    const rawFn = val as (...args: unknown[]) => unknown;
    return (...args: unknown[]) => exposePublicValue(rawFn(...args));
  }
  if (val === null || typeof val !== "object") return val;
  if (!needsPublicExposure(val)) return val;
  return cloneForPublicExposure(val, seen);
}
function getPublicProofProp(val: unknown): Value | null | undefined {
  if (typeof val !== "function") return undefined;
  const meta = (val as unknown as Record<PropertyKey, unknown>)[PUBLIC_PROOF_META];
  if (!meta || typeof meta !== "object") return undefined;
  return (meta as { readonly prop: Value | null }).prop;
}

function attachErasedProofFields(
  obj: object,
  fields: ReadonlyMap<string, unknown>,
  kinds?: ReadonlyMap<string, string>,
  props?: ReadonlyMap<string, Value>,
): void {
  if (fields.size === 0) return;
  Object.defineProperty(obj, OWL_ERASED_PROOF_FIELDS, {
    value: fields,
    enumerable: false,
    configurable: false,
    writable: false,
  });
  if (kinds && kinds.size > 0) {
    Object.defineProperty(obj, OWL_ERASED_PROOF_KINDS, {
      value: kinds,
      enumerable: false,
      configurable: false,
      writable: false,
    });
  }
  if (props && props.size > 0) {
    Object.defineProperty(obj, OWL_ERASED_PROOF_PROPS, {
      value: props,
      enumerable: false,
      configurable: false,
      writable: false,
    });
  }
}

function getAttachedErasedProofFields(obj: unknown): ReadonlyMap<string, unknown> | undefined {
  if (typeof obj !== "object" || obj === null) return undefined;
  return (obj as Record<PropertyKey, unknown>)[OWL_ERASED_PROOF_FIELDS] as ReadonlyMap<string, unknown> | undefined;
}

function getAttachedErasedProofKinds(obj: unknown): ReadonlyMap<string, string> | undefined {
  if (typeof obj !== "object" || obj === null) return undefined;
  return (obj as Record<PropertyKey, unknown>)[OWL_ERASED_PROOF_KINDS] as ReadonlyMap<string, string> | undefined;
}

function getAttachedErasedProofProps(obj: unknown): ReadonlyMap<string, Value> | undefined {
  if (typeof obj !== "object" || obj === null) return undefined;
  return (obj as Record<PropertyKey, unknown>)[OWL_ERASED_PROOF_PROPS] as ReadonlyMap<string, Value> | undefined;
}

function isOwlInternalSymbol(key: PropertyKey): boolean {
  return (
    key === OWL_TYPE_ARGS ||
    key === OWL_IMPLICIT_FIELDS ||
    key === OWL_HAS_ERASED_TYPE ||
    key === OWL_ORIG_FN ||
    key === OWL_CURRIED_LAM ||
    key === OWL_UNCURRIED_ARITY ||
    key === OWL_CALLBACK_META ||
    key === OWL_ERASED_PROOF_FIELDS ||
    key === OWL_ERASED_PROOF_KINDS ||
    key === OWL_ERASED_PROOF_PROPS ||
    key === PUBLIC_PROOF_META ||
    key === OWL_LAM_META ||
    key === OWL_TYPE_ARG_VALUE
  );
}

function getErasedProofField(obj: unknown, field: string): { readonly found: boolean; readonly value?: unknown } {
  const map = getAttachedErasedProofFields(obj);
  if (!map || !map.has(field)) return { found: false };
  return { found: true, value: map.get(field) };
}

function getErasedProofKind(obj: unknown, field: string): string | undefined {
  return getAttachedErasedProofKinds(obj)?.get(field);
}

// Runtime proof tokens are tracked in an unexported WeakMap keyed by both the
// function/constructor Symbol and deep-cloned data arguments so mutations cannot replay tokens.
const issuedProofs = new WeakMap<
  object,
  { readonly fnKey: symbol; readonly dataArgs: ReadonlyArray<unknown> }
>();

export function enumFieldPropKey(fieldName: string): string {
  return fieldName === "tag" ? "$tag" : fieldName;
}

function setOwnDataProp(obj: object, key: PropertyKey, value: unknown, writable = false): void {
  Object.defineProperty(obj, key, {
    value,
    enumerable: true,
    configurable: writable,
    writable,
  });
}

function ownEnumerableKeys(obj: object): Array<string | symbol> {
  const keys: Array<string | symbol> = Object.keys(obj);
  for (const sym of Object.getOwnPropertySymbols(obj)) {
    if (Object.prototype.propertyIsEnumerable.call(obj, sym)) keys.push(sym);
  }
  return keys;
}

function markOrigFn<T extends (...args: unknown[]) => unknown>(wrapper: T, orig: (...args: unknown[]) => unknown): T {
  Object.defineProperty(wrapper, OWL_ORIG_FN, {
    value: orig,
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return wrapper;
}

function unwrapOrigFn(val: unknown): unknown {
  if (typeof val === "function") {
    const inner = (val as unknown as Record<PropertyKey, unknown>)[OWL_ORIG_FN];
    if (typeof inner === "function") {
      return inner;
    }
  }
  return val;
}

function attachTypeArgs<T extends Record<string, unknown>>(obj: T, typeArgs: ReadonlyArray<unknown>): T {
  Object.defineProperty(obj, OWL_TYPE_ARGS, {
    value: Object.freeze([...typeArgs]),
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return obj;
}

function getAttachedTypeArgs(val: unknown): ReadonlyArray<unknown> | undefined {
  if (typeof val !== "object" || val === null) {
    return undefined;
  }
  return (val as Record<PropertyKey, unknown>)[OWL_TYPE_ARGS] as ReadonlyArray<unknown> | undefined;
}

class FrozenImplicitFields implements ReadonlyMap<number, unknown> {
  readonly #entries: Map<number, unknown>;
  constructor(entries: Iterable<readonly [number, unknown]>) {
    this.#entries = new Map(entries);
    Object.freeze(this);
  }
  get size(): number { return this.#entries.size; }
  get(key: number): unknown { return this.#entries.get(key); }
  has(key: number): boolean { return this.#entries.has(key); }
  entries(): MapIterator<[number, unknown]> { return this.#entries.entries(); }
  keys(): MapIterator<number> { return this.#entries.keys(); }
  values(): MapIterator<unknown> { return this.#entries.values(); }
  forEach(cb: (value: unknown, key: number, map: ReadonlyMap<number, unknown>) => void, thisArg?: unknown): void {
    this.#entries.forEach((v, k) => cb.call(thisArg, v, k, this));
  }
  [Symbol.iterator](): MapIterator<[number, unknown]> { return this.#entries.entries(); }
}

function attachImplicitFields<T extends Record<string, unknown>>(
  obj: T,
  implicitVals: ReadonlyMap<number, unknown>,
): T {
  if (implicitVals.size === 0) return obj;
  Object.defineProperty(obj, OWL_IMPLICIT_FIELDS, {
    value: new FrozenImplicitFields(implicitVals.entries()),
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return obj;
}

function getAttachedImplicitFields(val: unknown): ReadonlyMap<number, unknown> | undefined {
  if (typeof val !== "object" || val === null) {
    return undefined;
  }
  return (val as Record<PropertyKey, unknown>)[OWL_IMPLICIT_FIELDS] as ReadonlyMap<number, unknown> | undefined;
}

function markHasErasedType<T extends Record<string, unknown>>(obj: T): T {
  Object.defineProperty(obj, OWL_HAS_ERASED_TYPE, {
    value: true,
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return obj;
}

function hasErasedTypeMarker(val: unknown): boolean {
  if (typeof val !== "object" || val === null) {
    return false;
  }
  return (val as Record<PropertyKey, unknown>)[OWL_HAS_ERASED_TYPE] === true;
}

function markCurriedLam<T extends (...args: unknown[]) => unknown>(fn: T): T {
  Object.defineProperty(fn, OWL_CURRIED_LAM, {
    value: true,
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return fn;
}

function isCurriedLam(val: unknown): boolean {
  return typeof val === "function" && Boolean((val as unknown as Record<PropertyKey, unknown>)[OWL_CURRIED_LAM]);
}

function markUncurriedArity<T extends (...args: unknown[]) => unknown>(fn: T, arity: number): T {
  Object.defineProperty(fn, OWL_UNCURRIED_ARITY, {
    value: arity,
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return fn;
}

function getUncurriedArity(val: unknown): number | undefined {
  if (typeof val !== "function") return undefined;
  return (val as unknown as Record<PropertyKey, unknown>)[OWL_UNCURRIED_ARITY] as number | undefined;
}

function deepCloneRuntime(val: unknown, seen = new WeakMap<object, unknown>()): unknown {
  if (val === null || typeof val !== "object") {
    return val;
  }
  const existing = seen.get(val);
  if (existing !== undefined) {
    return existing;
  }
  const cloneOwnEnumerableProps = (source: object, target: object): void => {
    for (const k of ownEnumerableKeys(source)) {
      const existingDesc = Object.getOwnPropertyDescriptor(target, k);
      if (existingDesc && !existingDesc.configurable) continue;
      setOwnDataProp(target, k, deepCloneRuntime((source as Record<PropertyKey, unknown>)[k], seen), true);
    }
  };
  if (val instanceof Date) {
    const cloned = new Date(val.getTime());
    Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
    seen.set(val, cloned);
    cloneOwnEnumerableProps(val, cloned);
    return cloned;
  }
  if (val instanceof RegExp) {
    const cloned = new RegExp(val.source, val.flags);
    cloned.lastIndex = val.lastIndex;
    Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
    seen.set(val, cloned);
    cloneOwnEnumerableProps(val, cloned);
    return cloned;
  }
  if (typeof URLSearchParams !== "undefined" && val instanceof URLSearchParams) {
    const cloned = new URLSearchParams(val.toString());
    Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
    seen.set(val, cloned);
    cloneOwnEnumerableProps(val, cloned);
    return cloned;
  }
  if (typeof URL !== "undefined" && val instanceof URL) {
    let cloned: URL;
    try {
      cloned = new URL(val.href);
    } catch {
      cloned = val;
    }
    if (cloned !== val) {
      Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
      seen.set(val, cloned);
      cloneOwnEnumerableProps(val, cloned);
    }
    return cloned;
  }
  if (
    (typeof Promise !== "undefined" && val instanceof Promise) ||
    (typeof WeakMap !== "undefined" && val instanceof WeakMap) ||
    (typeof WeakSet !== "undefined" && val instanceof WeakSet) ||
    (typeof WeakRef !== "undefined" && val instanceof WeakRef)
  ) {
    seen.set(val, val);
    return val;
  }
  if (val instanceof Number) {
    const cloned = Object(val.valueOf()) as Number;
    Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
    seen.set(val, cloned);
    cloneOwnEnumerableProps(val, cloned);
    return cloned;
  }
  if (val instanceof String) {
    const cloned = Object(val.valueOf()) as String;
    Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
    seen.set(val, cloned);
    cloneOwnEnumerableProps(val, cloned);
    return cloned;
  }
  if (val instanceof Boolean) {
    const cloned = Object(val.valueOf()) as Boolean;
    Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
    seen.set(val, cloned);
    cloneOwnEnumerableProps(val, cloned);
    return cloned;
  }
  if (typeof BigInt !== "undefined" && val instanceof BigInt) {
    const cloned = Object(val.valueOf()) as unknown as object;
    Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
    seen.set(val, cloned);
    cloneOwnEnumerableProps(val, cloned);
    return cloned;
  }
  if (typeof Symbol !== "undefined" && val instanceof Symbol) {
    const cloned = Object(val.valueOf()) as unknown as object;
    Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
    seen.set(val, cloned);
    cloneOwnEnumerableProps(val, cloned);
    return cloned;
  }
  if (val instanceof Error) {
    const cloned = new Error(val.message);
    Object.setPrototypeOf(cloned, Object.getPrototypeOf(val));
    seen.set(val, cloned);
    const hasOwn = (k: string): boolean => Object.prototype.hasOwnProperty.call(val, k);
    const isEnum = (k: string): boolean => Object.prototype.propertyIsEnumerable.call(val, k);
    if (hasOwn("name")) {
      Object.defineProperty(cloned, "name", {
        value: val.name,
        writable: true,
        configurable: true,
        enumerable: isEnum("name"),
      });
    }
    if (hasOwn("message")) {
      Object.defineProperty(cloned, "message", {
        value: val.message,
        writable: true,
        configurable: true,
        enumerable: isEnum("message"),
      });
    }
    if (hasOwn("cause")) {
      Object.defineProperty(cloned, "cause", {
        value: deepCloneRuntime((val as Error & { cause?: unknown }).cause, seen),
        writable: true,
        configurable: true,
        enumerable: isEnum("cause"),
      });
    }
    if (hasOwn("errors")) {
      Object.defineProperty(cloned, "errors", {
        value: deepCloneRuntime((val as Error & { errors?: unknown }).errors, seen),
        writable: true,
        configurable: true,
        enumerable: isEnum("errors"),
      });
    }
    for (const k of ownEnumerableKeys(val)) {
      if (k === "name" || k === "message" || k === "cause" || k === "errors") continue;
      setOwnDataProp(cloned, k, deepCloneRuntime((val as unknown as Record<PropertyKey, unknown>)[k], seen), true);
    }
    return cloned;
  }
  if (typeof SharedArrayBuffer !== "undefined" && val instanceof SharedArrayBuffer) {
    const copy = new SharedArrayBuffer(val.byteLength);
    new Uint8Array(copy).set(new Uint8Array(val as unknown as ArrayBufferLike));
    Object.setPrototypeOf(copy, Object.getPrototypeOf(val));
    seen.set(val, copy);
    cloneOwnEnumerableProps(val, copy);
    return copy;
  }
  if (val instanceof ArrayBuffer) {
    const copy = val.slice(0);
    Object.setPrototypeOf(copy, Object.getPrototypeOf(val));
    seen.set(val, copy);
    cloneOwnEnumerableProps(val, copy);
    return copy;
  }
  if (ArrayBuffer.isView(val)) {
    const fullBuffer = val.buffer.slice(0) as ArrayBufferLike;
    let copy: object;
    if (val instanceof DataView) {
      copy = new DataView(fullBuffer, val.byteOffset, val.byteLength);
    } else {
      const Ctor = val.constructor as new (buf: ArrayBufferLike, byteOffset?: number, length?: number) => object;
      const len = (val as unknown as { readonly length?: number }).length;
      copy = new Ctor(fullBuffer, val.byteOffset, len);
    }
    Object.setPrototypeOf(copy, Object.getPrototypeOf(val));
    seen.set(val, copy);
    cloneOwnEnumerableProps(val, copy);
    return copy;
  }
  if (val instanceof Map) {
    const clonedMap = new Map<unknown, unknown>();
    Object.setPrototypeOf(clonedMap, Object.getPrototypeOf(val));
    seen.set(val, clonedMap);
    for (const [k, v] of val.entries()) {
      clonedMap.set(deepCloneRuntime(k, seen), deepCloneRuntime(v, seen));
    }
    cloneOwnEnumerableProps(val, clonedMap);
    return clonedMap;
  }
  if (val instanceof Set) {
    const clonedSet = new Set<unknown>();
    Object.setPrototypeOf(clonedSet, Object.getPrototypeOf(val));
    seen.set(val, clonedSet);
    for (const v of val.values()) {
      clonedSet.add(deepCloneRuntime(v, seen));
    }
    cloneOwnEnumerableProps(val, clonedSet);
    return clonedSet;
  }
  if (Array.isArray(val)) {
    const clonedArr = new Array<unknown>(val.length);
    Object.setPrototypeOf(clonedArr, Object.getPrototypeOf(val));
    seen.set(val, clonedArr);
    for (let i = 0; i < val.length; i++) {
      if (i in val) {
        clonedArr[i] = deepCloneRuntime(val[i], seen);
      }
    }
    for (const k of ownEnumerableKeys(val)) {
      if (typeof k === "string" && /^(0|[1-9]\d*)$/.test(k) && Number(k) < val.length) continue;
      setOwnDataProp(
        clonedArr,
        k,
        deepCloneRuntime((val as unknown as Record<PropertyKey, unknown>)[k], seen),
        true,
      );
    }
    return clonedArr;
  }
  const proto = Object.getPrototypeOf(val) as object | null;
  const cloned: Record<string, unknown> =
    proto === null
      ? (Object.create(null) as Record<string, unknown>)
      : proto === Object.prototype
        ? {}
        : (Object.create(proto) as Record<string, unknown>);
  seen.set(val, cloned);
  for (const k of ownEnumerableKeys(val)) {
    setOwnDataProp(cloned, k, deepCloneRuntime((val as unknown as Record<PropertyKey, unknown>)[k], seen), true);
  }
  const tArgs = getAttachedTypeArgs(val);
  if (tArgs !== undefined) {
    attachTypeArgs(
      cloned,
      tArgs.map((a) => deepCloneRuntime(a, seen)),
    );
  }
  const implFields = getAttachedImplicitFields(val);
  if (implFields !== undefined) {
    const clonedImpl = new Map<number, unknown>();
    for (const [k, v] of implFields.entries()) {
      clonedImpl.set(k, deepCloneRuntime(v, seen));
    }
    attachImplicitFields(cloned, clonedImpl);
  }
  if (hasErasedTypeMarker(val)) {
    markHasErasedType(cloned);
  }
  const cloneProofFields = getAttachedErasedProofFields(val);
  if (cloneProofFields && cloneProofFields.size > 0) {
    const cloneProofKinds = getAttachedErasedProofKinds(val);
    const cloneProofProps = getAttachedErasedProofProps(val);
    attachErasedProofFields(
      cloned,
      new Map(cloneProofFields),
      cloneProofKinds ? new Map(cloneProofKinds) : undefined,
      cloneProofProps ? new Map(cloneProofProps) : undefined,
    );
  }
  return cloned;
}

function mintProofToken(fnKey: symbol, dataArgs: ReadonlyArray<unknown>): object {
  const token = Object.freeze({ __owlProofFor: fnKey.description ?? "fn" });
  issuedProofs.set(token, { fnKey, dataArgs: dataArgs.map((a) => deepCloneRuntime(a)) });
  return token;
}

function isValidProofToken(
  token: unknown,
  fnKey: symbol,
  dataArgs: ReadonlyArray<unknown>,
): boolean {
  if (typeof token !== "object" || token === null) {
    return false;
  }
  const entry = issuedProofs.get(token);
  if (!entry || entry.fnKey !== fnKey || entry.dataArgs.length !== dataArgs.length) {
    return false;
  }
  return entry.dataArgs.every((arg, i) => deepEqual(arg, dataArgs[i]));
}

function viewBytes(view: ArrayBufferView): Uint8Array {
  return new Uint8Array(view.buffer, view.byteOffset, view.byteLength);
}

function equalBytes(a: Uint8Array, b: Uint8Array): boolean {
  if (a.byteLength !== b.byteLength) return false;
  for (let i = 0; i < a.byteLength; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

type EqualSeen = {
  readonly pairs: Map<object, Set<object>>;
  readonly reverse: Map<object, Set<object>>;
  readonly log: Array<readonly [object, object]>;
};

function rollbackSeen(seen: EqualSeen, logStart: number): void {
  for (let i = seen.log.length - 1; i >= logStart; i--) {
    const [a, b] = seen.log[i]!;
    const set = seen.pairs.get(a);
    if (set) {
      set.delete(b);
      if (set.size === 0) seen.pairs.delete(a);
    }
    const rev = seen.reverse.get(b);
    if (rev) {
      rev.delete(a);
      if (rev.size === 0) seen.reverse.delete(b);
    }
  }
  seen.log.length = logStart;
}

function hasBijectiveMatch<L, R>(
  leftItems: ReadonlyArray<L>,
  rightItems: ReadonlyArray<R>,
  matches: (l: L, r: R) => boolean,
): boolean {
  const n = leftItems.length;
  if (n !== rightItems.length) return false;
  const rightMatch = new Array<number>(n).fill(-1);

  const dfs = (lIdx: number, visitedRight: boolean[]): boolean => {
    for (let rIdx = 0; rIdx < n; rIdx++) {
      if (visitedRight[rIdx]) continue;
      if (!matches(leftItems[lIdx]!, rightItems[rIdx]!)) continue;
      visitedRight[rIdx] = true;
      if (rightMatch[rIdx] === -1 || dfs(rightMatch[rIdx]!, visitedRight)) {
        rightMatch[rIdx] = lIdx;
        return true;
      }
    }
    return false;
  };

  for (let lIdx = 0; lIdx < n; lIdx++) {
    const visitedRight = new Array<boolean>(n).fill(false);
    if (!dfs(lIdx, visitedRight)) {
      return false;
    }
  }
  return true;
}

function equalAttachedArray(
  a: ReadonlyArray<unknown> | undefined,
  b: ReadonlyArray<unknown> | undefined,
  seen: EqualSeen,
  memoMode = false,
): boolean {
  if (a === undefined && b === undefined) return true;
  if (a === undefined || b === undefined) {
    const present = a ?? b!;
    return present.every((x) => x === undefined || x === ERASED_PROOF);
  }
  const len = Math.max(a.length, b.length);
  for (let i = 0; i < len; i++) {
    const av = a[i];
    const bv = b[i];
    if ((av === ERASED_PROOF || av === undefined) && (bv === ERASED_PROOF || bv === undefined)) continue;
    if (!deepEqual(av, bv, seen, memoMode)) return false;
  }
  return true;
}

function deepEqual(a: unknown, b: unknown, seen?: EqualSeen, memoMode = false): boolean {
  const activeSeen: EqualSeen = seen ?? { pairs: new Map(), reverse: new Map(), log: [] };
  const logStart = activeSeen.log.length;
  const ua = unwrapOrigFn(a);
  const ub = unwrapOrigFn(b);
  if (Object.is(ua, ub)) {
    return true;
  }
  if (typeof ua !== "object" || ua === null || typeof ub !== "object" || ub === null) {
    return false;
  }
  if (Object.getPrototypeOf(ua) !== Object.getPrototypeOf(ub)) {
    return false;
  }
  const existing = activeSeen.pairs.get(ua);
  if (existing?.has(ub)) {
    return true;
  }
  if (memoMode) {
    if (existing) return false;
    const reverseExisting = activeSeen.reverse.get(ub);
    if (reverseExisting && reverseExisting.size > 0) return false;
  }
  if (existing) {
    existing.add(ub);
  } else {
    activeSeen.pairs.set(ua, new Set([ub]));
  }
  const revSet = activeSeen.reverse.get(ub);
  if (revSet) {
    revSet.add(ua);
  } else {
    activeSeen.reverse.set(ub, new Set([ua]));
  }
  activeSeen.log.push([ua, ub]);

  const eq = ((): boolean => {
    if (ua instanceof Number && ub instanceof Number) {
      if (!Object.is(ua.valueOf(), ub.valueOf())) return false;
    }
    if (ua instanceof String && ub instanceof String) {
      if (ua.valueOf() !== ub.valueOf()) return false;
    }
    if (ua instanceof Boolean && ub instanceof Boolean) {
      if (ua.valueOf() !== ub.valueOf()) return false;
    }
    if (typeof BigInt !== "undefined" && ua instanceof BigInt && ub instanceof BigInt) {
      if (ua.valueOf() !== ub.valueOf()) return false;
    }
    if (typeof Symbol !== "undefined" && ua instanceof Symbol && ub instanceof Symbol) {
      if (ua.valueOf() !== ub.valueOf()) return false;
    }
    if (ua instanceof Error || ub instanceof Error) {
      if (!(ua instanceof Error) || !(ub instanceof Error)) return false;
      if (ua.name !== ub.name || ua.message !== ub.message) return false;
      if ("cause" in ua || "cause" in ub) {
        const ca = (ua as Error & { cause?: unknown }).cause;
        const cb = (ub as Error & { cause?: unknown }).cause;
        if (!deepEqual(ca, cb, activeSeen, memoMode)) return false;
      }
      if ("errors" in ua || "errors" in ub) {
        const ea = (ua as Error & { errors?: unknown }).errors;
        const eb = (ub as Error & { errors?: unknown }).errors;
        if (!deepEqual(ea, eb, activeSeen, memoMode)) return false;
      }
    }
    if (Array.isArray(ua)) {
      if (!Array.isArray(ub) || ua.length !== ub.length) {
        return false;
      }
    }
    if (ua instanceof Date && ub instanceof Date) {
      if (!Object.is(ua.getTime(), ub.getTime())) return false;
    }
    if (ua instanceof RegExp && ub instanceof RegExp) {
      if (ua.source !== ub.source || ua.flags !== ub.flags || ua.lastIndex !== ub.lastIndex) return false;
    }
    if (typeof SharedArrayBuffer !== "undefined" && ua instanceof SharedArrayBuffer && ub instanceof SharedArrayBuffer) {
      if (!equalBytes(
        new Uint8Array(ua as unknown as ArrayBufferLike),
        new Uint8Array(ub as unknown as ArrayBufferLike),
      )) return false;
    }
    if (ua instanceof ArrayBuffer && ub instanceof ArrayBuffer) {
      if (!equalBytes(new Uint8Array(ua), new Uint8Array(ub))) return false;
    }
    if (ArrayBuffer.isView(ua) && ArrayBuffer.isView(ub)) {
      if (memoMode && (ua.byteOffset !== ub.byteOffset || ua.byteLength !== ub.byteLength || ua.buffer.byteLength !== ub.buffer.byteLength)) {
        return false;
      }
      if (memoMode && !equalBytes(new Uint8Array(ua.buffer as ArrayBufferLike), new Uint8Array(ub.buffer as ArrayBufferLike))) {
        return false;
      }
      if (!equalBytes(viewBytes(ua), viewBytes(ub))) return false;
    }
    if (ua instanceof Map && ub instanceof Map) {
      if (ua.size !== ub.size) return false;
      const ea = Array.from(ua.entries());
      const eb = Array.from(ub.entries());
      if (memoMode) {
        for (let i = 0; i < ea.length; i++) {
          if (!deepEqual(ea[i]![0], eb[i]![0], activeSeen, memoMode) || !deepEqual(ea[i]![1], eb[i]![1], activeSeen, memoMode)) {
            return false;
          }
        }
      } else if (!hasBijectiveMatch(
        ea,
        eb,
        ([ak, av], [bk, bv]) => deepEqual(ak, bk, activeSeen, memoMode) && deepEqual(av, bv, activeSeen, memoMode),
      )) return false;
    }
    if (ua instanceof Set && ub instanceof Set) {
      if (ua.size !== ub.size) return false;
      const va = Array.from(ua.values());
      const vb = Array.from(ub.values());
      if (memoMode) {
        for (let i = 0; i < va.length; i++) {
          if (!deepEqual(va[i], vb[i], activeSeen, memoMode)) return false;
        }
      } else if (!hasBijectiveMatch(
        va,
        vb,
        (av, bv) => deepEqual(av, bv, activeSeen, memoMode),
      )) return false;
    }
    if (typeof URL !== "undefined" && ua instanceof URL && ub instanceof URL) {
      if (ua.href !== ub.href) return false;
    }
    if (typeof URLSearchParams !== "undefined" && ua instanceof URLSearchParams && ub instanceof URLSearchParams) {
      if (ua.toString() !== ub.toString()) return false;
    }
    if (
      (typeof Promise !== "undefined" && (ua instanceof Promise || ub instanceof Promise)) ||
      (typeof WeakMap !== "undefined" && (ua instanceof WeakMap || ub instanceof WeakMap)) ||
      (typeof WeakSet !== "undefined" && (ua instanceof WeakSet || ub instanceof WeakSet)) ||
      (typeof WeakRef !== "undefined" && (ua instanceof WeakRef || ub instanceof WeakRef))
    ) {
      return false;
    }

    if (!equalAttachedArray(getAttachedTypeArgs(ua), getAttachedTypeArgs(ub), activeSeen, memoMode)) {
      return false;
    }
    const implA = getAttachedImplicitFields(ua);
    const implB = getAttachedImplicitFields(ub);
    if (implA !== undefined || implB !== undefined) {
      const keys = new Set<number>([...(implA?.keys() ?? []), ...(implB?.keys() ?? [])]);
      for (const k of keys) {
        if (!deepEqual(implA?.get(k), implB?.get(k), activeSeen, memoMode)) {
          return false;
        }
      }
    }

    const compareKeys = (obj: object): Array<string | symbol> => {
      const keys: Array<string | symbol> = memoMode
        ? Reflect.ownKeys(obj).filter((k) => !(typeof k === "symbol" && isOwlInternalSymbol(k)))
        : ownEnumerableKeys(obj);
      if (ArrayBuffer.isView(obj) && !(obj instanceof DataView)) {
        const len = (obj as { readonly length?: unknown }).length;
        return keys.filter(
          (k) =>
            !(typeof k === "string" && /^(0|[1-9]\d*)$/.test(k) && Number(k) < (typeof len === "number" ? len : 0)),
        );
      }
      return keys;
    };
    const objA = ua as Record<PropertyKey, unknown>;
    const objB = ub as Record<PropertyKey, unknown>;
    const keysA = compareKeys(ua);
    const keysB = compareKeys(ub);
    if (keysA.length !== keysB.length) {
      return false;
    }
    if (memoMode) {
      for (let i = 0; i < keysA.length; i++) {
        if (keysA[i] !== keysB[i]) return false;
      }
    }
    for (const k of keysA) {
      if (!Object.prototype.hasOwnProperty.call(objB, k) || !deepEqual(objA[k], objB[k], activeSeen, memoMode)) {
        return false;
      }
    }
    return true;
  })();

  if (!eq) {
    rollbackSeen(activeSeen, logStart);
  }
  return eq;
}

function resolveRuntimeEnumDef(
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  enumName: string,
  enumId?: string,
): GlobalEnumDef | undefined {
  if (enumId !== undefined) {
    const byId = enumDefs.get(enumId);
    if (byId) return byId;
    const gById = globals.get(enumId);
    if (gById?.tag === "Enum") return gById;
  }
  const gEnum = globals.get(enumName);
  if (gEnum?.tag === "Enum") {
    return gEnum;
  }
  return enumDefs.get(enumName);
}

export function unwrapVerifiedEnumTypeArgs(
  term: CoreTerm,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  symEnv?: ReadonlyArray<Value>,
): { readonly enumDef: GlobalEnumDef; readonly typeArgs: ReadonlyArray<CoreTerm> } | null {
  if (term.tag === "EnumType") {
    const ed = resolveRuntimeEnumDef(globals, enumDefs, term.enumName, term.enumId);
    if (!ed) return null;
    return { enumDef: ed, typeArgs: term.typeArgs ?? [] };
  }
  if (term.tag === "App") {
    const args: CoreTerm[] = [];
    let cur: CoreTerm = term;
    while (cur.tag === "App") {
      args.push(cur.arg);
      cur = cur.fn;
    }
    args.reverse();
    if (cur.tag === "Global") {
      const g = globals.get(cur.name);
      if (g?.tag === "Enum") {
        return { enumDef: g, typeArgs: args };
      }
    }
  }
  if (symEnv) {
    try {
      const ev = evalCore(symEnv, globals, term);
      if (ev.tag === "VEnumType") {
        const ed = resolveRuntimeEnumDef(globals, enumDefs, ev.enumName, ev.enumId);
        if (ed) {
          return {
            enumDef: ed,
            typeArgs: ev.typeArgs.map((a) => quote(symEnv.length, a)),
          };
        }
      }
    } catch {
      // fall through
    }
  }
  return null;
}

function isPropEnumDef(ed: GlobalEnumDef | undefined): boolean {
  if (!ed) return false;
  if (ed.sortLevelExpr) {
    return ed.sortLevelExpr.tag === "Lit" && ed.sortLevelExpr.value === 0;
  }
  return ed.sortLevel === 0;
}

function isPropEnumTerm(
  term: { readonly enumName: string; readonly enumId?: string; readonly univArgs?: ReadonlyArray<import("./universe.mts").LevelExpr> },
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  const ed = resolveRuntimeEnumDef(globals, enumDefs, term.enumName, term.enumId);
  if (!ed) return false;
  if (ed.sortLevelExpr) {
    const uSubst =
      term.univArgs && term.univArgs.length > 0 && (ed.univParams?.length ?? 0) > 0
        ? buildUnivSubst(ed.univParams, term.univArgs)
        : undefined;
    const sortLE = uSubst ? substLevel(ed.sortLevelExpr, uSubst) : ed.sortLevelExpr;
    return sortLE.tag === "Lit" && sortLE.value === 0;
  }
  return ed.sortLevel === 0;
}

function propKindFromCoreTerm(
  term: CoreTerm,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): string | undefined {
  if (term.tag === "EnumVal" && isPropEnumTerm(term, globals, enumDefs)) {
    const ed = resolveRuntimeEnumDef(globals, enumDefs, term.enumName, term.enumId);
    return `enum:${ed?.enumId ?? ed?.name ?? term.enumName}`;
  }
  return undefined;
}

function propKindFromValueType(val: Value, enumDefs: ReadonlyMap<string, GlobalEnumDef>): string | undefined {
  if (val.tag === "VEnumType" && (val.isProp || isPropEnumDef(enumDefs.get(val.enumId ?? val.enumName) ?? enumDefs.get(val.enumName)))) {
    return `enum:${val.enumId ?? val.enumName}`;
  }
  return undefined;
}

function classifyValueErasure(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  depth = 0,
): { readonly isTypeFamily: boolean; readonly isProp: boolean } {
  if (val.tag === "VSort") {
    return { isTypeFamily: true, isProp: false };
  }
  if (val.tag === "VEqType" || val.tag === "VProof") {
    return { isTypeFamily: false, isProp: true };
  }
  if (val.tag === "VEnumType") {
    const ed = resolveRuntimeEnumDef(globals, enumDefs, val.enumName, val.enumId);
    if (val.isProp || isPropEnumDef(ed)) {
      return { isTypeFamily: false, isProp: true };
    }
    return { isTypeFamily: false, isProp: false };
  }
  if (val.tag === "VPi") {
    const fresh = makeNeutralVar(depth, val.name, val.domain);
    const cod = applyClosure(val.codomain, fresh);
    const inner = classifyValueErasure(cod, globals, enumDefs, depth + 1);
    if (inner.isTypeFamily) {
      return { isTypeFamily: true, isProp: false };
    }
    if (inner.isProp) {
      return { isTypeFamily: false, isProp: true };
    }
  }
  return { isTypeFamily: false, isProp: false };
}

export interface VariantFieldClassification {
  readonly isTypeOrPropErased: boolean;
  readonly isProp: boolean;
  readonly isPromotedImplicitData: boolean;
  readonly isRecoverableImplicitData: boolean;
  readonly isRuntimeParam: boolean;
}

export function classifyEnumVariantFields(
  enumDef: GlobalEnumDef,
  variant: GlobalEnumDef["variants"][number],
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): VariantFieldClassification[] {
  const enumGlobals = enumDef.moduleGlobals ?? globals;
  const enumEnv: Value[] = [];
  for (let i = 0; i < enumDef.params.length; i++) {
    const p = enumDef.params[i]!;
    const domVal = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumEnv, enumGlobals, p.ty);
    enumEnv.push(makeNeutralVar(i, p.name, domVal));
  }
  const curEnv = [...enumEnv];
  const prelim: Array<{ readonly isTypeFamily: boolean; readonly isProp: boolean }> = [];
  const fieldEnvs: Value[][] = [];
  for (const f of variant.fields) {
    fieldEnvs.push([...curEnv]);
    const fVal = evalCore(curEnv, enumGlobals, f.ty);
    const cls = classifyValueErasure(fVal, enumGlobals, enumDefs, curEnv.length);
    const isType = f.ty.tag === "Sort" || cls.isTypeFamily;
    const isProp = !isType && Boolean(f.isProp || cls.isProp);
    prelim.push({ isTypeFamily: isType, isProp });
    curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
  }

  return variant.fields.map((f, fi) => {
    const pre = prelim[fi]!;
    const isTypeOrPropErased = pre.isTypeFamily || pre.isProp;
    if (isTypeOrPropErased) {
      return {
        isTypeOrPropErased: true,
        isProp: pre.isProp,
        isPromotedImplicitData: false,
        isRecoverableImplicitData: false,
        isRuntimeParam: false,
      };
    }
    if (!f.implicit) {
      return {
        isTypeOrPropErased: false,
        isProp: false,
        isPromotedImplicitData: false,
        isRecoverableImplicitData: false,
        isRuntimeParam: true,
      };
    }
    // Check if implicit data field `fi` can be recovered from any subsequent explicit non-erased enum field
    let recoverable = false;
    for (let fj = fi + 1; fj < variant.fields.length; fj++) {
      const ef = variant.fields[fj]!;
      const efPre = prelim[fj]!;
      if (ef.implicit || efPre.isTypeFamily || efPre.isProp) continue;
      const unwrapped = unwrapVerifiedEnumTypeArgs(ef.ty, enumGlobals, enumDefs, fieldEnvs[fj]);
      if (!unwrapped) continue;
      const targetIdx = fj - fi - 1;
      for (const pat of unwrapped.typeArgs) {
        if (pat.tag === "Var" && pat.index === targetIdx) {
          recoverable = true;
          break;
        }
        if (pat.tag === "Bin" && pat.op === "+" && pat.domainKind === "Nat") {
          const hasOffset =
            (pat.left.tag === "Var" && pat.left.index === targetIdx && pat.right.tag === "Lit" && pat.right.lit.tag === "Nat") ||
            (pat.right.tag === "Var" && pat.right.index === targetIdx && pat.left.tag === "Lit" && pat.left.lit.tag === "Nat");
          if (hasOffset) {
            recoverable = true;
            break;
          }
        }
      }
      if (recoverable) break;
    }
    return {
      isTypeOrPropErased: false,
      isProp: false,
      isPromotedImplicitData: !recoverable,
      isRecoverableImplicitData: recoverable,
      isRuntimeParam: !recoverable,
    };
  });
}

export interface EnumUniformValueParamInfo {
  readonly paramIdx: number;
  readonly name: string;
  readonly ty: CoreTerm;
  readonly domVal: Value;
  readonly isRecoverableFromFields: boolean;
}

export function classifyEnumUniformValueParams(
  enumDef: GlobalEnumDef,
  variant: GlobalEnumDef["variants"][number],
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): EnumUniformValueParamInfo[] {
  const enumGlobals = enumDef.moduleGlobals ?? globals;
  const enumEnv: Value[] = [];
  const candidates: Array<{ readonly paramIdx: number; readonly name: string; readonly ty: CoreTerm; readonly domVal: Value }> = [];
  for (let pi = 0; pi < enumDef.params.length; pi++) {
    const p = enumDef.params[pi]!;
    const domVal = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumEnv, enumGlobals, p.ty);
    const cls = classifyValueErasure(domVal, enumGlobals, enumDefs, pi);
    const isErased = p.ty.tag === "Sort" || cls.isTypeFamily || cls.isProp;
    if (!isErased) {
      candidates.push({ paramIdx: pi, name: p.name, ty: p.ty, domVal });
    }
    enumEnv.push(makeNeutralVar(pi, p.name, domVal));
  }
  if (candidates.length === 0) {
    return [];
  }

  const fieldCls = classifyEnumVariantFields(enumDef, variant, enumGlobals, enumDefs);
  const curEnv = [...enumEnv];
  const fieldEnvs: Value[][] = [];
  for (const f of variant.fields) {
    fieldEnvs.push([...curEnv]);
    const fVal = evalCore(curEnv, enumGlobals, f.ty);
    curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
  }

  return candidates.map((cand) => {
    let recoverable = false;
    for (let fj = 0; fj < variant.fields.length; fj++) {
      const ef = variant.fields[fj]!;
      if (ef.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
      const unwrapped = unwrapVerifiedEnumTypeArgs(ef.ty, enumGlobals, enumDefs, fieldEnvs[fj]);
      if (!unwrapped) continue;
      const targetIdx = enumDef.params.length + fj - 1 - cand.paramIdx;
      for (const pat of unwrapped.typeArgs) {
        if (pat.tag === "Var" && pat.index === targetIdx) {
          recoverable = true;
          break;
        }
        if (pat.tag === "Bin" && pat.op === "+" && pat.domainKind === "Nat") {
          const hasOffset =
            (pat.left.tag === "Var" && pat.left.index === targetIdx && pat.right.tag === "Lit" && pat.right.lit.tag === "Nat") ||
            (pat.right.tag === "Var" && pat.right.index === targetIdx && pat.left.tag === "Lit" && pat.left.lit.tag === "Nat");
          if (hasOffset) {
            recoverable = true;
            break;
          }
        }
      }
      if (recoverable) break;
    }
    return {
      ...cand,
      isRecoverableFromFields: recoverable,
    };
  });
}

export function valueDomainMentionsLevel(
  domVal: Value,
  targetLevel: number,
  baseDepth: number,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visited = new Set<string>(),
): boolean {
  if (domVal.tag === "VRecordType") {
    const evalEnv = [...domVal.env];
    for (let k = 0; k < domVal.fields.length; k++) {
      const f = domVal.fields[k]!;
      const fVal = evalCore(evalEnv, domVal.globals, f.ty);
      const cls = classifyValueErasure(fVal, domVal.globals, enumDefs, baseDepth + k);
      const isType = f.ty.tag === "Sort" || cls.isTypeFamily;
      const isProp = !isType && Boolean(f.isProp || cls.isProp);
      if (isProp) {
        const normProp = quote(baseDepth + k, fVal);
        const targetVarIdx = baseDepth + k - 1 - targetLevel;
        if (targetVarIdx >= 0 && mentionsVarIndex(normProp, targetVarIdx)) {
          return true;
        }
      } else if (!isType) {
        if (valueDomainMentionsLevel(fVal, targetLevel, baseDepth + k, domVal.globals, enumDefs, visited)) {
          return true;
        }
      }
      evalEnv.push(makeNeutralVar(baseDepth + k, f.name, fVal));
    }
    return false;
  }
  if (domVal.tag === "VEnumType") {
    const ed = resolveRuntimeEnumDef(globals, enumDefs, domVal.enumName, domVal.enumId);
    if (!ed || domVal.isProp || isPropEnumDef(ed)) return false;
    const enumGlobals = ed.moduleGlobals ?? globals;
    const allBinders = [...ed.params, ...ed.indices];
    const bEnv: Value[] = [];
    for (let bi = 0; bi < allBinders.length; bi++) {
      const b = allBinders[bi]!;
      const bDom = b.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(bEnv, enumGlobals, b.ty);
      const bCls = classifyValueErasure(bDom, enumGlobals, enumDefs, bi);
      const isRtArg = !(b.ty.tag === "Sort" || bCls.isTypeFamily || bCls.isProp);
      if (isRtArg && bi < domVal.typeArgs.length) {
        const qArg = quote(baseDepth, domVal.typeArgs[bi]!);
        const targetVarIdx = baseDepth - 1 - targetLevel;
        if (targetVarIdx >= 0 && mentionsVarIndex(qArg, targetVarIdx)) {
          return true;
        }
      }
      bEnv.push(makeNeutralVar(bi, b.name, bDom));
    }
    const key = ed.enumId ?? ed.name;
    if (!visited.has(key)) {
      const nextVisited = new Set(visited);
      nextVisited.add(key);
      for (const v of ed.variants) {
        const curEnv = [...domVal.typeArgs.slice(0, ed.params.length)];
        while (curEnv.length < ed.params.length) {
          curEnv.push(makeNeutralVar(baseDepth + curEnv.length, "_", { tag: "VSort", level: 1 }));
        }
        for (let fi = 0; fi < v.fields.length; fi++) {
          const vf = v.fields[fi]!;
          const fVal = evalCore(curEnv, enumGlobals, vf.ty);
          const cls = classifyValueErasure(fVal, enumGlobals, enumDefs, baseDepth + fi);
          if (!(vf.ty.tag === "Sort" || cls.isTypeFamily || vf.isProp || cls.isProp)) {
            if (valueDomainMentionsLevel(fVal, targetLevel, baseDepth + fi, enumGlobals, enumDefs, nextVisited)) {
              return true;
            }
          }
          curEnv.push(makeNeutralVar(baseDepth + fi, vf.name, fVal));
        }
      }
    }
    return false;
  }
  if (domVal.tag === "VPi") {
    const cls = classifyValueErasure(domVal, globals, enumDefs, baseDepth);
    if (cls.isTypeFamily || cls.isProp) return false;
    const fresh = makeNeutralVar(baseDepth, domVal.name, domVal.domain);
    const cod = applyClosure(domVal.codomain, fresh);
    return valueDomainMentionsLevel(cod, targetLevel, baseDepth + 1, globals, enumDefs, visited);
  }
  return false;
}

function extractMatchedVarPattern(
  pattern: CoreTerm,
  actualVal: unknown,
  targetVarIndex: number,
): { readonly found: boolean; readonly value?: unknown; readonly underflow?: boolean } {
  if (pattern.tag === "Var" && pattern.index === targetVarIndex) {
    return { found: true, value: actualVal };
  }
  if (pattern.tag === "Bin" && pattern.op === "+" && pattern.domainKind === "Nat" && typeof actualVal === "bigint") {
    const offset =
      pattern.left.tag === "Var" && pattern.left.index === targetVarIndex && pattern.right.tag === "Lit" && pattern.right.lit.tag === "Nat"
        ? pattern.right.lit.value
        : pattern.right.tag === "Var" && pattern.right.index === targetVarIndex && pattern.left.tag === "Lit" && pattern.left.lit.tag === "Nat"
          ? pattern.left.lit.value
          : null;
    if (offset !== null) {
      if (actualVal < offset) {
        return { found: true, underflow: true };
      }
      return { found: true, value: actualVal - offset };
    }
  }
  return { found: false };
}

export function mentionsVarIndex(term: CoreTerm, varIdx: number): boolean {
  switch (term.tag) {
    case "Var":
      return term.index === varIdx;
    case "Global":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "Refl":
    case "Proof":
      return false;
    case "Pi":
      return mentionsVarIndex(term.domain, varIdx) || mentionsVarIndex(term.codomain, varIdx + 1);
    case "Lam":
      return mentionsVarIndex(term.domain, varIdx) || mentionsVarIndex(term.body, varIdx + 1);
    case "App":
      return mentionsVarIndex(term.fn, varIdx) || mentionsVarIndex(term.arg, varIdx);
    case "Let":
      return mentionsVarIndex(term.ty, varIdx) || mentionsVarIndex(term.val, varIdx) || mentionsVarIndex(term.body, varIdx + 1);
    case "If":
      return mentionsVarIndex(term.cond, varIdx) || mentionsVarIndex(term.thenBranch, varIdx) || mentionsVarIndex(term.elseBranch, varIdx);
    case "RecordType":
      return term.fields.some((f, j) => mentionsVarIndex(f.ty, varIdx + j));
    case "RecordLit":
      return term.fields.some((f) => !f.erased && mentionsVarIndex(f.val, varIdx));
    case "Field":
      return mentionsVarIndex(term.target, varIdx);
    case "EnumType":
      return term.typeArgs?.some((a) => mentionsVarIndex(a, varIdx)) ?? false;
    case "EnumVal":
      return (
        (term.typeArgs?.some((a) => mentionsVarIndex(a, varIdx)) ?? false) ||
        term.fields.some((f) => mentionsVarIndex(f.val, varIdx))
      );
    case "Match":
      return (
        (term.typeArgs?.some((a) => mentionsVarIndex(a, varIdx)) ?? false) ||
        mentionsVarIndex(term.scrutinee, varIdx) ||
        term.cases.some((c) => mentionsVarIndex(c.body, varIdx + c.bindings.length))
      );
    case "Unary":
      return mentionsVarIndex(term.expr, varIdx);
    case "Bin":
      return mentionsVarIndex(term.left, varIdx) || mentionsVarIndex(term.right, varIdx);
    case "EqType":
      return mentionsVarIndex(term.ty, varIdx) || mentionsVarIndex(term.left, varIdx) || mentionsVarIndex(term.right, varIdx);
  }
}

function makeAutoCurriedExternal(
  fn: (...args: unknown[]) => unknown,
  arity: number,
  collected: ReadonlyArray<unknown>,
): (...args: unknown[]) => unknown {
  return markCurriedLam((nextArg: unknown) => {
    const next = [...collected, nextArg];
    if (next.length >= arity) {
      return fn(...next);
    }
    return makeAutoCurriedExternal(fn, arity, next);
  });
}

function evalRuntime(
  term: CoreTerm,
  env: ReadonlyArray<unknown>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  typeEnv?: ReadonlyArray<Value>,
): unknown {
  const activeTypeEnv: ReadonlyArray<Value> =
    typeEnv ??
    env.map((v, idx) => runtimeValueToNbeGuess(v) ?? makeNeutralVar(idx, `_v${idx}`, null));
  switch (term.tag) {
    case "Var":
      return env[env.length - 1 - term.index];
    case "Global": {
      const entry: GlobalEntry | undefined = resolveGlobalTerm(globals, term);
      if (!entry) {
        throw new Error(`Runtime error: unknown global '${term.name}'`);
      }
      if (entry.tag === "Fn") {
        return evalRuntime(entry.body, [], entry.moduleGlobals ?? globals, enumDefs, []);
      }
      return ERASED_PROOF;
    }
    case "Sort":
    case "PrimType":
    case "RecordType":
    case "EnumType":
    case "EqType":
    case "Refl":
    case "Pi":
      return ERASED_PROOF;
    case "Proof":
      if (term.kind === "Absurd") {
        throw new Error("Runtime error: unreachable absurd branch executed");
      }
      return ERASED_PROOF;
    case "Lit":
      switch (term.lit.tag) {
        case "Nat":
        case "Int":
        case "Bool":
        case "String":
          return term.lit.value;
        case "Unit":
          return undefined;
      }
    case "Lam": {
      const capturedTypeEnv = activeTypeEnv;
      let lamDomVal: Value;
      try {
        lamDomVal = evalCore(capturedTypeEnv, globals, term.domain);
      } catch {
        lamDomVal = { tag: "VNeutral", ty: null, neu: { tag: "NVar", level: env.length, debugName: "_" } };
      }
      const lamCls = classifyValueErasure(lamDomVal, globals, enumDefs, env.length);
      const lamIsType = term.domain.tag === "Sort" || lamDomVal.tag === "VSort" || lamCls.isTypeFamily;
      const lamIsProp =
        !lamIsType &&
        (lamDomVal.tag === "VEqType" ||
          lamDomVal.tag === "VProof" ||
          lamCls.isProp ||
          (lamDomVal.tag === "VEnumType" &&
            (lamDomVal.isProp ||
              isPropEnumDef(resolveRuntimeEnumDef(globals, enumDefs, lamDomVal.enumName, lamDomVal.enumId)))));
      const lamFn = markInternalLam(markCurriedLam((arg: unknown) => {
        if (lamIsType) {
          const explicitTypeVal = getTypeArgValue(arg);
          const typeVarVal =
            explicitTypeVal ??
            (lamDomVal.tag === "VSort"
              ? lamDomVal
              : makeNeutralVar(env.length, term.name, lamDomVal));
          return evalRuntime(term.body, [...env, ERASED_PROOF], globals, enumDefs, [...capturedTypeEnv, typeVarVal]);
        }
        if (lamIsProp) {
          const publicProofProp = getPublicProofProp(arg);
          if (publicProofProp !== undefined) {
            if (lamDomVal.tag === "VEqType") {
              const normTerm = quote(env.length, lamDomVal);
              const eqDom = lamDomVal.ty;
              let holds = false;
              try {
                holds = normTerm.tag === "EqType"
                  ? evalPropPredicate(normTerm, eqDom, env, globals, enumDefs)
                  : false;
              } catch {
                holds = false;
              }
              if (!holds) {
                throw new Error("[Owl Runtime Guard] proof parameter failed dynamic precondition check");
              }
              return evalRuntime(
                term.body,
                [...env, ERASED_PROOF],
                globals,
                enumDefs,
                [...capturedTypeEnv, makeNeutralVar(env.length, term.name, lamDomVal)],
              );
            }
            if (publicProofProp !== null && piValuesEquivalent(lamDomVal, publicProofProp)) {
              return evalRuntime(
                term.body,
                [...env, ERASED_PROOF],
                globals,
                enumDefs,
                [...capturedTypeEnv, makeNeutralVar(env.length, term.name, lamDomVal)],
              );
            }
            throw new Error("[Owl Runtime Guard] proof argument rejected for non-decidable proposition");
          }
          if (lamDomVal.tag === "VEqType") {
            const normTerm = quote(env.length, lamDomVal);
            const eqDom = lamDomVal.ty;
            let dependsOnErased = false;
            if (arg === ERASED_PROOF) {
              for (let idx = 0; idx < env.length; idx++) {
                if (env[idx] !== ERASED_PROOF) continue;
                if (normTerm.tag === "EqType" && mentionsVarIndex(normTerm, env.length - 1 - idx)) {
                  dependsOnErased = true;
                  break;
                }
              }
            }
            let undecidableEqDomain = false;
            try {
              undecidableEqDomain = isUndecidableEqDomain(eqDom, globals, enumDefs);
            } catch {
              undecidableEqDomain = false;
            }
            const trustedInternalProof = arg === ERASED_PROOF || isInternalLam(arg);
            if (!dependsOnErased && !(undecidableEqDomain && trustedInternalProof)) {
              let holds = false;
              try {
                holds = normTerm.tag === "EqType"
                  ? evalPropPredicate(normTerm, eqDom, env, globals, enumDefs)
                  : false;
              } catch {
                holds = false;
              }
              if (!holds) {
                throw new Error("[Owl Runtime Guard] proof parameter failed dynamic precondition check");
              }
            }
            return evalRuntime(
              term.body,
              [...env, ERASED_PROOF],
              globals,
              enumDefs,
              [...capturedTypeEnv, makeNeutralVar(env.length, term.name, lamDomVal)],
            );
          }
          if (arg === ERASED_PROOF || isInternalLam(arg)) {
            return evalRuntime(
              term.body,
              [...env, ERASED_PROOF],
              globals,
              enumDefs,
              [...capturedTypeEnv, makeNeutralVar(env.length, term.name, lamDomVal)],
            );
          }
          throw new Error("[Owl Runtime Guard] proof argument rejected for non-decidable proposition");
        }
        const sanitized = sanitizeAndValidateHostValue(arg, lamDomVal, env, env.length, globals, enumDefs);
        if (!sanitized.ok) {
          throw new Error(`[Owl Runtime Guard] ${sanitized.reason ?? "invalid function argument"}`);
        }
        const argNbe =
          runtimeValueToNbe(sanitized.value, lamDomVal, globals, enumDefs) ??
          runtimeValueToNbeGuess(sanitized.value) ??
          makeNeutralVar(env.length, term.name, lamDomVal);
        return evalRuntime(
          term.body,
          [...env, sanitized.value],
          globals,
          enumDefs,
          [...capturedTypeEnv, argNbe],
        );
      }));
      attachRuntimeLamMeta(lamFn, { domVal: lamDomVal, isType: lamIsType, isProp: lamIsProp });
      return lamFn;
    }
    case "App": {
      const fnVal = evalRuntime(term.fn, env, globals, enumDefs, activeTypeEnv);
      if (fnVal === ERASED_PROOF) {
        return ERASED_PROOF;
      }
      if (typeof fnVal !== "function") {
        throw new Error(`Runtime error: attempted to call non-function value (${typeof fnVal})`);
      }
      const lamMeta = getRuntimeLamMeta(fnVal);
      let argVal: unknown;
      if (lamMeta?.isType) {
        let typeVal: Value;
        try {
          typeVal = evalCore(activeTypeEnv, globals, term.arg);
        } catch {
          typeVal = { tag: "VNeutral", ty: null, neu: { tag: "NVar", level: env.length, debugName: "_" } };
        }
        argVal = makeTypeArgBox(typeVal);
      } else {
        argVal = evalRuntime(term.arg, env, globals, enumDefs, activeTypeEnv);
      }
      if (!isCurriedLam(fnVal)) {
        const arity = getUncurriedArity(fnVal) ?? fnVal.length;
        if (arity > 1) {
          return makeAutoCurriedExternal(fnVal as (...args: unknown[]) => unknown, arity, [argVal]);
        }
      }
      return (fnVal as (arg: unknown) => unknown)(argVal);
    }
    case "Let": {
      let annotTy: Value | null = null;
      try {
        annotTy = evalCore(activeTypeEnv, globals, term.ty);
      } catch {
        annotTy = null;
      }
      if (annotTy?.tag === "VSort") {
        let typeVal: Value;
        try {
          typeVal = evalCore(activeTypeEnv, globals, term.val);
        } catch {
          typeVal = makeNeutralVar(env.length, term.name, annotTy);
        }
        return evalRuntime(term.body, [...env, ERASED_PROOF], globals, enumDefs, [...activeTypeEnv, typeVal]);
      }
      const val = evalRuntime(term.val, env, globals, enumDefs, activeTypeEnv);
      let valTy: Value;
      try {
        valTy = evalCore(activeTypeEnv, globals, term.ty);
      } catch {
        valTy = runtimeValueToNbeGuess(val) ?? makeNeutralVar(env.length, term.name, null);
      }
      const valNbe =
        runtimeValueToNbe(val, valTy, globals, enumDefs) ??
        runtimeValueToNbeGuess(val) ??
        makeNeutralVar(env.length, term.name, valTy);
      return evalRuntime(term.body, [...env, val], globals, enumDefs, [...activeTypeEnv, valNbe]);
    }
    case "If": {
      const cond = evalRuntime(term.cond, env, globals, enumDefs, activeTypeEnv) as boolean;
      return cond
        ? evalRuntime(term.thenBranch, env, globals, enumDefs, activeTypeEnv)
        : evalRuntime(term.elseBranch, env, globals, enumDefs, activeTypeEnv);
    }
    case "RecordLit": {
      const obj: Record<string, unknown> = {};
      const erasedProofFields = new Map<string, unknown>();
      const erasedProofKinds = new Map<string, string>();
      const erasedProofProps = new Map<string, Value>();
      let hadErasedType = false;
      for (const f of term.fields) {
        if (f.erased) {
          if (f.typeErased) {
            hadErasedType = true;
          } else {
            erasedProofFields.set(f.name, ERASED_PROOF);
            const kind = propKindFromCoreTerm(f.val, globals, enumDefs);
            if (kind) erasedProofKinds.set(f.name, kind);
            if (f.proofTy) {
              try {
                erasedProofProps.set(f.name, evalCore(activeTypeEnv, globals, f.proofTy));
              } catch {
                // Keep fallback kind metadata when the proof type cannot be evaluated.
              }
            }
          }
          continue;
        }
        setOwnDataProp(obj, f.name, evalRuntime(f.val, env, globals, enumDefs, activeTypeEnv));
      }
      if (hadErasedType) {
        markHasErasedType(obj);
      }
      attachErasedProofFields(obj, erasedProofFields, erasedProofKinds, erasedProofProps);
      return Object.freeze(obj);
    }
    case "Field": {
      const target = evalRuntime(term.target, env, globals, enumDefs, activeTypeEnv) as Record<string, unknown>;
      if (Object.prototype.hasOwnProperty.call(target, term.field)) return target[term.field];
      const erased = getErasedProofField(target, term.field);
      if (erased.found) return erased.value;
      return target[term.field];
    }
    case "EnumVal": {
      const enumDef = resolveRuntimeEnumDef(globals, enumDefs, term.enumName, term.enumId);
      if (isPropEnumTerm(term, globals, enumDefs)) {
        return ERASED_PROOF;
      }
      const enumGlobals = enumDef?.moduleGlobals ?? globals;
      const variantDef = enumDef?.variants.find((v) => v.name === term.variant);
      const fieldCls =
        enumDef && variantDef ? classifyEnumVariantFields(enumDef, variantDef, enumGlobals, enumDefs) : undefined;
      const obj: Record<string, unknown> = {};
      setOwnDataProp(obj, "tag", term.variant);
      const implicitVals = new Map<number, unknown>();
      let hadErasedType = false;
      for (let fi = 0; fi < term.fields.length; fi++) {
        const f = term.fields[fi]!;
        const cls = fieldCls?.[fi];
        if (cls) {
          if (cls.isTypeOrPropErased) {
            if (!cls.isProp) {
              hadErasedType = true;
            }
            continue;
          }
          if (variantDef?.fields[fi]?.implicit) {
            implicitVals.set(fi, evalRuntime(f.val, env, globals, enumDefs, activeTypeEnv));
            continue;
          }
          setOwnDataProp(obj, enumFieldPropKey(f.name), evalRuntime(f.val, env, globals, enumDefs, activeTypeEnv));
        } else {
          if (f.erased) continue;
          setOwnDataProp(obj, enumFieldPropKey(f.name), evalRuntime(f.val, env, globals, enumDefs, activeTypeEnv));
        }
      }
      attachImplicitFields(obj, implicitVals);
      if (hadErasedType) {
        markHasErasedType(obj);
      }
      if (term.typeArgs && term.typeArgs.length > 0) {
        const evaluatedArgs = term.typeArgs.map((a) => {
          const v = evalRuntime(a, env, globals, enumDefs, activeTypeEnv);
          return v === ERASED_PROOF ? undefined : v;
        });
        attachTypeArgs(obj, evaluatedArgs);
      }
      return Object.freeze(obj);
    }
    case "Match": {
      if (term.enumName === "Nat") {
        const n = evalRuntime(term.scrutinee, env, globals, enumDefs, activeTypeEnv) as bigint;
        if (n === 0n) {
          const zeroCase = term.cases.find((c) => c.variant === "Zero");
          if (!zeroCase) {
            throw new Error("Runtime error: unmatched Nat Zero case");
          }
          return evalRuntime(zeroCase.body, env, globals, enumDefs, activeTypeEnv);
        }
        const succCase = term.cases.find((c) => c.variant === "Succ");
        if (!succCase) {
          throw new Error("Runtime error: unmatched Nat Succ case");
        }
        return evalRuntime(succCase.body, [...env, n - 1n], globals, enumDefs, [...activeTypeEnv, { tag: "VNat", value: n - 1n }]);
      }
      const enumDef = resolveRuntimeEnumDef(globals, enumDefs, term.enumName, term.enumId);
      const rawScrut = evalRuntime(term.scrutinee, env, globals, enumDefs, activeTypeEnv);
      if (isPropEnumDef(enumDef) || rawScrut === ERASED_PROOF) {
        const firstCase = term.cases[0];
        if (!firstCase) {
          throw new Error("Runtime error: unreachable absurd Prop match executed");
        }
        const erasedBindings = new Array<unknown>(firstCase.bindings.length).fill(ERASED_PROOF);
        return evalRuntime(firstCase.body, [...env, ...erasedBindings], globals, enumDefs, [...activeTypeEnv, ...erasedBindings.map(() => ({ tag: "VProof" } as Value))]);
      }
      if (typeof rawScrut !== "object" || rawScrut === null || typeof (rawScrut as { tag?: unknown }).tag !== "string") {
        throw new Error("[Owl Runtime Guard] Invalid enum value at match");
      }
      const scrut = rawScrut as { readonly tag: string } & Record<string, unknown>;
      const matched = term.cases.find((c) => c.variant === scrut.tag);
      if (!matched) {
        throw new Error(`Runtime error: unmatched enum variant '${scrut.tag}'`);
      }
      const variantDef = enumDef?.variants.find((v) => v.name === scrut.tag);
      let boundVals: unknown[] = [];
      if (enumDef && variantDef) {
        const fieldCls = classifyEnumVariantFields(enumDef, variantDef, enumDef?.moduleGlobals ?? globals, enumDefs);
        const attachedImpl = getAttachedImplicitFields(scrut);
        boundVals = variantDef.fields.map((f, idx) => {
          const cls = fieldCls[idx]!;
          if (cls.isTypeOrPropErased) return ERASED_PROOF;
          if (f.implicit) {
            return attachedImpl?.get(idx);
          }
          return scrut[enumFieldPropKey(f.name)];
        });
        // Recover implicit variant fields from explicit field type args or scrutinee's own return indices
        for (let fi = 0; fi < variantDef.fields.length; fi++) {
          if (boundVals[fi] !== undefined) continue;
          const cls = fieldCls[fi]!;
          const implField = variantDef.fields[fi]!;
          if (!implField.implicit || cls.isTypeOrPropErased) continue;
          for (let fj = fi + 1; fj < variantDef.fields.length; fj++) {
            const explicitField = variantDef.fields[fj]!;
            if (explicitField.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
            const unwrapped = unwrapVerifiedEnumTypeArgs(explicitField.ty, globals, enumDefs);
            if (!unwrapped) continue;
            const fieldTypeArgs = getAttachedTypeArgs(scrut[enumFieldPropKey(explicitField.name)]);
            if (!fieldTypeArgs) continue;
            for (let ai = 0; ai < unwrapped.typeArgs.length && ai < fieldTypeArgs.length; ai++) {
              const matchedRes = extractMatchedVarPattern(
                unwrapped.typeArgs[ai]!,
                fieldTypeArgs[ai],
                fj - fi - 1,
              );
              if (matchedRes.found && !matchedRes.underflow) {
                boundVals[fi] = matchedRes.value;
                break;
              }
            }
            if (boundVals[fi] !== undefined) break;
          }
          if (boundVals[fi] === undefined && variantDef.returnIndices) {
            const scrutTypeArgs = getAttachedTypeArgs(scrut);
            if (scrutTypeArgs) {
              const targetRetVarIdx = variantDef.fields.length - 1 - fi;
              for (let ri = 0; ri < variantDef.returnIndices.length; ri++) {
                const actualIdxVal = scrutTypeArgs[enumDef.params.length + ri];
                const matchedRes = extractMatchedVarPattern(
                  variantDef.returnIndices[ri]!,
                  actualIdxVal,
                  targetRetVarIdx,
                );
                if (matchedRes.found && !matchedRes.underflow) {
                  boundVals[fi] = matchedRes.value;
                  break;
                }
              }
            }
          }
        }
      }
      const boundTypeVals: Value[] = [];
      for (let bi = 0; bi < boundVals.length; bi++) {
        const fDef = variantDef?.fields[bi];
        let fTy: Value | null = null;
        if (fDef && enumDef && variantDef) {
          try {
            const prefix = (term.typeArgs ?? []).map((a) => {
              const av = evalRuntime(a, env, globals, enumDefs, activeTypeEnv);
              return runtimeValueToNbeGuess(av) ?? { tag: "VSort", level: 1 } as Value;
            });
            const enumGlobals = enumDef.moduleGlobals ?? globals;
            const fieldEnv = [...prefix.slice(0, enumDef.params.length)];
            while (fieldEnv.length < enumDef.params.length) fieldEnv.push({ tag: "VSort", level: 1 });
            for (let fi = 0; fi < bi && fi < variantDef.fields.length; fi++) {
              const pf = variantDef.fields[fi]!;
              const pv = evalCore(fieldEnv, enumGlobals, pf.ty);
              fieldEnv.push(runtimeValueToNbe(boundVals[fi], pv, enumGlobals, enumDefs) ?? makeNeutralVar(fi, pf.name, pv));
            }
            fTy = evalCore(fieldEnv, enumGlobals, fDef.ty);
          } catch {
            fTy = null;
          }
        }
        boundTypeVals.push(
          (fTy ? runtimeValueToNbe(boundVals[bi], fTy, globals, enumDefs) : null) ??
            runtimeValueToNbeGuess(boundVals[bi]) ??
            makeNeutralVar(env.length + bi, fDef?.name ?? "_", fTy),
        );
      }
      return evalRuntime(matched.body, [...env, ...boundVals], globals, enumDefs, [...activeTypeEnv, ...boundTypeVals]);
    }
    case "Unary": {
      const val = evalRuntime(term.expr, env, globals, enumDefs, activeTypeEnv);
      if (term.op === "!") return !(val as boolean);
      return -(val as bigint);
    }
    case "Bin": {
      if (term.op === "&&") {
        const l = evalRuntime(term.left, env, globals, enumDefs, activeTypeEnv) as boolean;
        return l ? (evalRuntime(term.right, env, globals, enumDefs, activeTypeEnv) as boolean) : false;
      }
      if (term.op === "||") {
        const l = evalRuntime(term.left, env, globals, enumDefs, activeTypeEnv) as boolean;
        return l ? true : (evalRuntime(term.right, env, globals, enumDefs, activeTypeEnv) as boolean);
      }
      const l = evalRuntime(term.left, env, globals, enumDefs, activeTypeEnv);
      const r = evalRuntime(term.right, env, globals, enumDefs, activeTypeEnv);
      switch (term.op) {
        case "+":
          return term.domainKind === "String" ? (l as string) + (r as string) : (l as bigint) + (r as bigint);
        case "-": {
          const diff = (l as bigint) - (r as bigint);
          return term.domainKind === "Nat" ? (diff >= 0n ? diff : 0n) : diff;
        }
        case "*":
          return (l as bigint) * (r as bigint);
        case "/":
          return term.domainKind === "Nat"
            ? owlNatDiv(l as bigint, r as bigint)
            : owlIntDiv(l as bigint, r as bigint);
        case "%":
          return term.domainKind === "Nat"
            ? owlNatMod(l as bigint, r as bigint)
            : owlIntMod(l as bigint, r as bigint);
        case "==":
          if (containsUndecidableRuntimeValue(l) || containsUndecidableRuntimeValue(r)) {
            throw new Error("Runtime boolean equality '==' is not decidable on types or functions");
          }
          return deepEqual(l, r);
        case "!=":
          if (containsUndecidableRuntimeValue(l) || containsUndecidableRuntimeValue(r)) {
            throw new Error("Runtime boolean inequality '!=' is not decidable on types or functions");
          }
          return !deepEqual(l, r);
        case "<=":
          return (l as bigint) <= (r as bigint);
        case "<":
          return (l as bigint) < (r as bigint);
        case ">=":
          return (l as bigint) >= (r as bigint);
        case ">":
          return (l as bigint) > (r as bigint);
      }
    }
  }
}

function containsUndecidableRuntimeValue(val: unknown, seen = new WeakSet<object>()): boolean {
  if (val === ERASED_PROOF || typeof val === "function") {
    return true;
  }
  if (val === null || typeof val !== "object") {
    return false;
  }
  if (hasErasedTypeMarker(val)) {
    return true;
  }
  if (seen.has(val)) {
    return false;
  }
  seen.add(val);
  if (typeof WeakMap !== "undefined" && val instanceof WeakMap) return true;
  if (typeof WeakSet !== "undefined" && val instanceof WeakSet) return true;
  if (typeof WeakRef !== "undefined" && val instanceof WeakRef) return true;
  if (typeof Promise !== "undefined" && (val instanceof Promise || Object.getPrototypeOf(val) === Promise.prototype)) return true;
  if (val instanceof Error) {
    if ("cause" in val && containsUndecidableRuntimeValue((val as Error & { cause?: unknown }).cause, seen)) return true;
    if ("errors" in val && containsUndecidableRuntimeValue((val as Error & { errors?: unknown }).errors, seen)) return true;
  }
  const recognizedOpaque =
    Array.isArray(val) ||
    val instanceof Date ||
    val instanceof RegExp ||
    (typeof URLSearchParams !== "undefined" && val instanceof URLSearchParams) ||
    val instanceof ArrayBuffer ||
    (typeof SharedArrayBuffer !== "undefined" && val instanceof SharedArrayBuffer) ||
    ArrayBuffer.isView(val) ||
    val instanceof Map ||
    val instanceof Set ||
    val instanceof Error ||
    val instanceof Number ||
    val instanceof String ||
    val instanceof Boolean ||
    (typeof BigInt !== "undefined" && val instanceof BigInt) ||
    (typeof Symbol !== "undefined" && val instanceof Symbol);
  if (!recognizedOpaque) {
    const proto = Object.getPrototypeOf(val) as object | null;
    if (proto !== Object.prototype && proto !== null && Object.keys(val as object).length === 0) {
      return true;
    }
  }
  if (Array.isArray(val)) {
    for (const item of val) {
      if (containsUndecidableRuntimeValue(item, seen)) return true;
    }
  } else if (val instanceof Map) {
    for (const [k, v] of val.entries()) {
      if (containsUndecidableRuntimeValue(k, seen) || containsUndecidableRuntimeValue(v, seen)) {
        return true;
      }
    }
  } else if (val instanceof Set) {
    for (const v of val.values()) {
      if (containsUndecidableRuntimeValue(v, seen)) {
        return true;
      }
    }
  }
  for (const k of ownEnumerableKeys(val as object)) {
    if (containsUndecidableRuntimeValue((val as Record<PropertyKey, unknown>)[k], seen)) {
      return true;
    }
  }
  return false;
}

function typeContainsErasedDataDistinction(
  tyVal: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visited = new Set<string>(),
  depth = 0,
): boolean {
  if (tyVal.tag === "VSort" || tyVal.tag === "VPi" || tyVal.tag === "VEqType" || tyVal.tag === "VProof") {
    return true;
  }
  if (tyVal.tag === "VRecordType") {
    const evalEnv = [...tyVal.env];
    for (let i = 0; i < tyVal.fields.length; i++) {
      const f = tyVal.fields[i]!;
      const fVal = evalCore(evalEnv, tyVal.globals, f.ty);
      const cls = classifyValueErasure(fVal, tyVal.globals, enumDefs, depth + i);
      if (!f.isProp && !cls.isProp) {
        if (f.ty.tag === "Sort" || cls.isTypeFamily || typeContainsErasedDataDistinction(fVal, tyVal.globals, enumDefs, visited, depth + i)) {
          return true;
        }
      }
      evalEnv.push(makeNeutralVar(depth + i, f.name, fVal));
    }
    return false;
  }
  if (tyVal.tag === "VEnumType") {
    const ed = resolveRuntimeEnumDef(globals, enumDefs, tyVal.enumName, tyVal.enumId);
    if (!ed || isPropEnumDef(ed)) {
      return false;
    }
    const key = ed.enumId ?? ed.name;
    if (visited.has(key)) {
      return false;
    }
    const nextVisited = new Set(visited);
    nextVisited.add(key);

    const edGlobals = ed.moduleGlobals ?? globals;
    const paramEnv: Value[] = [];
    for (let i = 0; i < ed.params.length; i++) {
      const p = ed.params[i]!;
      const domVal = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(paramEnv, edGlobals, p.ty);
      if ((p.ty.tag === "Sort" || domVal.tag === "VSort") && i < tyVal.typeArgs.length) {
        if (typeContainsErasedDataDistinction(tyVal.typeArgs[i]!, globals, enumDefs, nextVisited, depth)) {
          return true;
        }
      }
      paramEnv.push(tyVal.typeArgs[i] ?? makeNeutralVar(depth + i, p.name, domVal));
    }
    for (const v of ed.variants) {
      const curEnv = [...paramEnv];
      for (const f of v.fields) {
        const fVal = evalCore(curEnv, edGlobals, f.ty);
        const cls = classifyValueErasure(fVal, edGlobals, enumDefs, curEnv.length);
        if (!f.isProp && !cls.isProp) {
          if (f.ty.tag === "Sort" || cls.isTypeFamily || typeContainsErasedDataDistinction(fVal, edGlobals, enumDefs, nextVisited, curEnv.length)) {
            return true;
          }
        }
        curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
      }
    }
  }
  return false;
}

function isUndecidableEqDomain(
  tyVal: Value | null,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  if (!tyVal) return false;
  const cls = classifyValueErasure(tyVal, globals, enumDefs);
  if (cls.isTypeFamily || cls.isProp) {
    return true;
  }
  return typeContainsErasedDataDistinction(tyVal, globals, enumDefs);
}

function selectRuntimePropMatchBranch(
  term: Extract<CoreTerm, { tag: "Match" }>,
  env: ReadonlyArray<unknown>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): { readonly body: CoreTerm; readonly nextEnv: unknown[] } {
  if (term.enumName === "Nat") {
    const n = evalRuntime(term.scrutinee, env, globals, enumDefs) as bigint;
    if (n === 0n) {
      const zeroCase = term.cases.find((c) => c.variant === "Zero");
      if (!zeroCase) throw new Error("Runtime error: unmatched Nat Zero case");
      return { body: zeroCase.body, nextEnv: [...env] };
    }
    const succCase = term.cases.find((c) => c.variant === "Succ");
    if (!succCase) throw new Error("Runtime error: unmatched Nat Succ case");
    return { body: succCase.body, nextEnv: [...env, n - 1n] };
  }
  const enumDef = resolveRuntimeEnumDef(globals, enumDefs, term.enumName, term.enumId);
  const rawScrut = evalRuntime(term.scrutinee, env, globals, enumDefs);
  if (isPropEnumDef(enumDef) || rawScrut === ERASED_PROOF) {
    const firstCase = term.cases[0];
    if (!firstCase) throw new Error("Runtime error: unreachable absurd Prop match executed");
    const erasedBindings = new Array<unknown>(firstCase.bindings.length).fill(ERASED_PROOF);
    return { body: firstCase.body, nextEnv: [...env, ...erasedBindings] };
  }
  if (typeof rawScrut !== "object" || rawScrut === null || typeof (rawScrut as { tag?: unknown }).tag !== "string") {
    throw new Error("[Owl Runtime Guard] Invalid enum value at match");
  }
  const scrut = rawScrut as { readonly tag: string } & Record<string, unknown>;
  const matched = term.cases.find((c) => c.variant === scrut.tag);
  if (!matched) throw new Error(`Runtime error: unmatched enum variant '${scrut.tag}'`);
  const variantDef = enumDef?.variants.find((v) => v.name === scrut.tag);
  let boundVals: unknown[] = [];
  if (enumDef && variantDef) {
    const fieldCls = classifyEnumVariantFields(enumDef, variantDef, enumDef.moduleGlobals ?? globals, enumDefs);
    const attachedImpl = getAttachedImplicitFields(scrut);
    boundVals = variantDef.fields.map((f, idx) => {
      const cls = fieldCls[idx]!;
      if (cls.isTypeOrPropErased) return ERASED_PROOF;
      if (f.implicit) return attachedImpl?.has(idx) ? attachedImpl.get(idx) : undefined;
      return scrut[enumFieldPropKey(f.name)];
    });
    for (let fi = 0; fi < variantDef.fields.length; fi++) {
      if (boundVals[fi] !== undefined) continue;
      const cls = fieldCls[fi]!;
      const implField = variantDef.fields[fi]!;
      if (!implField.implicit || cls.isTypeOrPropErased) continue;
      for (let fj = fi + 1; fj < variantDef.fields.length; fj++) {
        const explicitField = variantDef.fields[fj]!;
        if (explicitField.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
        const unwrapped = unwrapVerifiedEnumTypeArgs(explicitField.ty, globals, enumDefs);
        if (!unwrapped) continue;
        const fieldTypeArgs = getAttachedTypeArgs(scrut[enumFieldPropKey(explicitField.name)]);
        if (!fieldTypeArgs) continue;
        for (let ai = 0; ai < unwrapped.typeArgs.length && ai < fieldTypeArgs.length; ai++) {
          const matchedRes = extractMatchedVarPattern(unwrapped.typeArgs[ai]!, fieldTypeArgs[ai], fj - fi - 1);
          if (matchedRes.found && !matchedRes.underflow) {
            boundVals[fi] = matchedRes.value;
            break;
          }
        }
        if (boundVals[fi] !== undefined) break;
      }
      if (boundVals[fi] === undefined && variantDef.returnIndices) {
        const scrutTypeArgs = getAttachedTypeArgs(scrut);
        if (scrutTypeArgs) {
          const targetRetVarIdx = variantDef.fields.length - 1 - fi;
          for (let ri = 0; ri < variantDef.returnIndices.length; ri++) {
            const actualIdxVal = scrutTypeArgs[enumDef.params.length + ri];
            const matchedRes = extractMatchedVarPattern(variantDef.returnIndices[ri]!, actualIdxVal, targetRetVarIdx);
            if (matchedRes.found && !matchedRes.underflow) {
              boundVals[fi] = matchedRes.value;
              break;
            }
          }
        }
      }
    }
  }
  return { body: matched.body, nextEnv: [...env, ...boundVals] };
}

function evalPropPredicate(
  propTerm: CoreTerm,
  eqDomainVal: Value | null,
  env: ReadonlyArray<unknown>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  if (propTerm.tag === "If") {
    const cond = evalRuntime(propTerm.cond, env, globals, enumDefs);
    if (typeof cond !== "boolean") {
      throw new Error("Runtime proof check condition did not evaluate to boolean");
    }
    return evalPropPredicate(cond ? propTerm.thenBranch : propTerm.elseBranch, eqDomainVal, env, globals, enumDefs);
  }
  if (propTerm.tag === "EqType") {
    if (isUndecidableEqDomain(eqDomainVal, globals, enumDefs)) {
      throw new Error("Runtime proof check is not decidable for equality on erased or function types");
    }
    const l = evalRuntime(propTerm.left, env, globals, enumDefs);
    const r = evalRuntime(propTerm.right, env, globals, enumDefs);
    if (containsUndecidableRuntimeValue(l) || containsUndecidableRuntimeValue(r)) {
      throw new Error("Runtime proof check is not decidable for equality involving functions or types");
    }
    return deepEqual(l, r);
  }
  if (propTerm.tag === "Match") {
    const selected = selectRuntimePropMatchBranch(propTerm, env, globals, enumDefs);
    return evalPropPredicate(selected.body, eqDomainVal, selected.nextEnv, globals, enumDefs);
  }
  if (propTerm.tag === "RecordType") {
    const curEnv = [...env];
    const curTypeEnv: Value[] = env.map((v, idx) =>
      runtimeValueToNbeGuess(v) ?? makeNeutralVar(idx, `_v${idx}`, null),
    );
    for (const field of propTerm.fields) {
      let fieldEqDomain: Value | null = null;
      try {
        const fieldTyVal = evalCore(curTypeEnv, globals, field.ty);
        if (fieldTyVal.tag === "VEqType") fieldEqDomain = fieldTyVal.ty;
      } catch {
        fieldEqDomain = null;
      }
      if (!evalPropPredicate(field.ty, fieldEqDomain, curEnv, globals, enumDefs)) {
        return false;
      }
      curEnv.push(ERASED_PROOF);
      curTypeEnv.push({ tag: "VProof" });
    }
    return true;
  }
  const res = evalRuntime(propTerm, env, globals, enumDefs);
  if (typeof res === "boolean") {
    return res;
  }
  throw new Error(`Runtime proof check is not decidable for predicate of shape '${propTerm.tag}'`);
}

function piValuesEquivalent(a: Value, b: Value): boolean {
  if (a === b) return true;
  try {
    return conv(0, a, b, false);
  } catch {
    return false;
  }
}

function runtimeValueToNbeGuess(val: unknown, seen = new WeakSet<object>()): Value | null {
  if (val === ERASED_PROOF) return null;
  if (typeof val === "bigint") {
    return val < 0n ? { tag: "VInt", value: val } : { tag: "VNat", value: val };
  }
  if (typeof val === "boolean") return { tag: "VBool", value: val };
  if (typeof val === "string") return { tag: "VString", value: val };
  if (val === undefined) return { tag: "VUnit" };
  if (typeof val !== "object" || val === null) return null;
  if (seen.has(val)) return null;
  seen.add(val);
  if (val instanceof Number) return runtimeValueToNbeGuess(val.valueOf(), seen);
  if (val instanceof String) return runtimeValueToNbeGuess(val.valueOf(), seen);
  if (val instanceof Boolean) return runtimeValueToNbeGuess(val.valueOf(), seen);
  return null;
}

function applyCallbackPiCodomain(
  piVal: Extract<Value, { tag: "VPi" }>,
  cbArgs: ReadonlyArray<unknown>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): Value {
  let cur: Value = piVal;
  for (let i = 0; i < cbArgs.length && cur.tag === "VPi"; i++) {
    const argNbe =
      runtimeValueToNbe(cbArgs[i], cur.domain, globals, enumDefs) ??
      makeNeutralVar(i, cur.name, cur.domain);
    cur = applyClosure(cur.codomain, argNbe);
  }
  return cur;
}

function looksLikeCurriedFunction(fn: (...args: unknown[]) => unknown): boolean {
  let src = "";
  try {
    src = Function.prototype.toString.call(fn).trim();
  } catch {
    return false;
  }
  if (!src) return false;
  const stripAsync = (text: string): string => text.replace(/^async\s+/, "");
  const startsWithArrowOrFunction = (expr: string): boolean => {
    const text = expr.trim();
    if (/^(?:async\s+)?function\b/.test(text)) return true;
    if (/^(?:async\s+)?[A-Za-z_$][A-Za-z0-9_$]*\s*=>/.test(text)) return true;
    if (/^(?:async\s*)?\(/.test(text)) {
      let depth = 0;
      let i = text.indexOf("(");
      for (; i < text.length; i++) {
        const c = text[i]!;
        if (c === "(") depth += 1;
        else if (c === ")") {
          depth -= 1;
          if (depth === 0) break;
        }
      }
      if (depth === 0 && i < text.length) {
        return /^\s*=>/.test(text.slice(i + 1));
      }
    }
    return false;
  };
  let body: string | null = null;
  if (/^(?:async\s+)?function\b/.test(src)) {
    const brace = src.indexOf("{");
    if (brace >= 0) body = src.slice(brace + 1).replace(/}\s*$/, "");
  } else {
    const normalized = stripAsync(src);
    let arrowIdx = -1;
    let depthParen = 0;
    let depthBrace = 0;
    let depthBracket = 0;
    for (let i = 0; i < normalized.length - 1; i++) {
      const c = normalized[i]!;
      if (c === "(") depthParen += 1;
      else if (c === ")") depthParen = Math.max(0, depthParen - 1);
      else if (c === "{") depthBrace += 1;
      else if (c === "}") depthBrace = Math.max(0, depthBrace - 1);
      else if (c === "[") depthBracket += 1;
      else if (c === "]") depthBracket = Math.max(0, depthBracket - 1);
      else if (
        c === "=" &&
        normalized[i + 1] === ">" &&
        depthParen === 0 &&
        depthBrace === 0 &&
        depthBracket === 0
      ) {
        arrowIdx = i;
        break;
      }
    }
    if (arrowIdx >= 0) body = normalized.slice(arrowIdx + 2);
  }
  if (body === null) return false;
  const trimmedBody = body.trim();
  if (trimmedBody.startsWith("{")) {
    const inner = trimmedBody.slice(1, trimmedBody.endsWith("}") ? -1 : undefined).trim();
    if (!inner.startsWith("return")) return false;
    return startsWithArrowOrFunction(inner.slice("return".length));
  }
  return startsWithArrowOrFunction(trimmedBody);
}

function wrapHostCallback(
  rawVal: (...args: unknown[]) => unknown,
  piVal: Extract<Value, { tag: "VPi" }>,
  callerRuntimeEnv: ReadonlyArray<unknown>,
  callerDepth: number,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): (...args: unknown[]) => unknown {
  if (typeof rawVal === "function" && rawVal !== null) {
    const meta = (rawVal as unknown as Record<PropertyKey, unknown>)[OWL_CALLBACK_META] as
      | { readonly raw: (...args: unknown[]) => unknown; readonly piVal: unknown }
      | undefined;
    if (meta && piValuesEquivalent(meta.piVal as Value, piVal)) {
      return rawVal;
    }
  }
  const existingMeta = (rawVal as unknown as Record<PropertyKey, unknown>)[OWL_CALLBACK_META] as
    | { readonly raw: (...args: unknown[]) => unknown; readonly piVal: unknown }
    | undefined;
  const baseFn = existingMeta?.raw ?? ((unwrapOrigFn(rawVal) as (...args: unknown[]) => unknown) ?? rawVal);
  const arity =
    isCurriedLam(rawVal) || looksLikeCurriedFunction(baseFn)
      ? 1
      : (getUncurriedArity(baseFn) ?? baseFn.length);

  const sanitizeCallbackResult = (
    rawRes: unknown,
    codVal: Value,
    runtimeEnv: ReadonlyArray<unknown>,
    depth: number,
  ): { readonly ok: boolean; readonly value?: unknown; readonly reason?: string } => {
    if (codVal.tag === "VPrimType" && codVal.kind === "Unit") {
      return { ok: true, value: undefined };
    }
    return sanitizeAndValidateHostValue(rawRes, codVal, runtimeEnv, depth, globals, enumDefs);
  };

  const validateCallbackArgs = (
    cbArgs: ReadonlyArray<unknown>,
  ): { readonly ok: boolean; readonly args: unknown[]; readonly finalPi: Value; readonly reason?: string } => {
    let curPi: Value = piVal;
    const args: unknown[] = [];
    for (let i = 0; i < cbArgs.length && curPi.tag === "VPi"; i++) {
      const domVal = curPi.domain;
      const vRes = sanitizeAndValidateHostValue(
        cbArgs[i],
        domVal,
        [...callerRuntimeEnv, ...args],
        callerDepth + i,
        globals,
        enumDefs,
      );
      if (!vRes.ok) {
        return { ok: false, args: [], finalPi: curPi, reason: vRes.reason };
      }
      args.push(vRes.value);
      const argNbe =
        runtimeValueToNbe(vRes.value, domVal, globals, enumDefs) ??
        runtimeValueToNbeGuess(vRes.value) ??
        makeNeutralVar(callerDepth + i, curPi.name, domVal);
      curPi = applyClosure(curPi.codomain, argNbe);
    }
    return { ok: true, args, finalPi: curPi };
  };

  if (!isCurriedLam(rawVal) && arity > 1) {
    let checkPi: Value = piVal;
    let unrolled = 0;
    while (checkPi.tag === "VPi" && unrolled < arity) {
      checkPi = { tag: "VPi", name: checkPi.name, domain: checkPi.domain, codomain: checkPi.codomain };
      const tmp = applyClosure(checkPi.codomain, makeNeutralVar(callerDepth + unrolled, checkPi.name, checkPi.domain));
      checkPi = tmp;
      unrolled += 1;
    }
    if (unrolled === arity) {
      const memo: Array<{ readonly args: ReadonlyArray<unknown>; readonly result: unknown }> = [];
      const multiWrapper = (...cbArgs: unknown[]): unknown => {
        const prep = validateCallbackArgs(cbArgs);
        if (!prep.ok) {
          throw new Error(
            `[Owl Runtime Guard] Callback argument failed domain invariant: ${prep.reason ?? "invalid argument"}`,
          );
        }
        const sanitizedArgs = prep.args;
        for (const entry of memo) {
          if (entry.args.length === sanitizedArgs.length && entry.args.every((a, i) => deepEqual(a, sanitizedArgs[i], undefined, true))) {
            return entry.result;
          }
        }
        const memoArgs = sanitizedArgs.map((a) => deepCloneRuntime(a));
        const rawRes = baseFn(...sanitizedArgs);
        let vRes = sanitizeCallbackResult(
          rawRes,
          prep.finalPi,
          [...callerRuntimeEnv, ...sanitizedArgs],
          callerDepth + sanitizedArgs.length,
        );
        if (!vRes.ok && typeof rawRes === "function") {
          for (let startIdx = 1; startIdx < sanitizedArgs.length && !vRes.ok; startIdx++) {
            let candidate: unknown = rawRes;
            let threw = false;
            try {
              for (let ai = startIdx; ai < sanitizedArgs.length; ai++) {
                if (typeof candidate !== "function") {
                  threw = true;
                  break;
                }
                candidate = (candidate as (...args: unknown[]) => unknown)(sanitizedArgs[ai]);
              }
            } catch {
              threw = true;
            }
            if (threw) continue;
            vRes = sanitizeCallbackResult(
              candidate,
              prep.finalPi,
              [...callerRuntimeEnv, ...sanitizedArgs],
              callerDepth + sanitizedArgs.length,
            );
          }
        }
        if (!vRes.ok) {
          throw new Error(
            `[Owl Runtime Guard] Callback return value failed domain invariant: ${vRes.reason ?? "invalid value"}`,
          );
        }
        memo.push({ args: memoArgs, result: vRes.value });
        return vRes.value;
      };
      markUncurriedArity(multiWrapper, arity);
      markOrigFn(multiWrapper, baseFn);
      Object.defineProperty(multiWrapper, OWL_CALLBACK_META, {
        value: { raw: baseFn, piVal },
        enumerable: false,
        configurable: false,
        writable: false,
      });
      return multiWrapper;
    }
  }

  const memo: Array<{ readonly arg: unknown; readonly result: unknown }> = [];
  const singleWrapper = (cbArg: unknown): unknown => {
    const prep = validateCallbackArgs([cbArg]);
    if (!prep.ok) {
      throw new Error(
        `[Owl Runtime Guard] Callback argument failed domain invariant: ${prep.reason ?? "invalid argument"}`,
      );
    }
    const sanitizedArg = prep.args[0];
    for (const entry of memo) {
      if (deepEqual(entry.arg, sanitizedArg, undefined, true)) {
        return entry.result;
      }
    }
    const memoArg = deepCloneRuntime(sanitizedArg);
    const rawRes = baseFn(sanitizedArg);
    const vRes = sanitizeCallbackResult(
      rawRes,
      prep.finalPi,
      [...callerRuntimeEnv, ...prep.args],
      callerDepth + prep.args.length,
    );
    if (!vRes.ok) {
      throw new Error(
        `[Owl Runtime Guard] Callback return value failed domain invariant: ${vRes.reason ?? "invalid value"}`,
      );
    }
    memo.push({ arg: memoArg, result: vRes.value });
    return vRes.value;
  };
  markCurriedLam(singleWrapper);
  markOrigFn(singleWrapper, baseFn);
  Object.defineProperty(singleWrapper, OWL_CALLBACK_META, {
    value: { raw: baseFn, piVal },
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return singleWrapper;
}

function tryEvalExpectedRuntimeValue(
  rawVal: Value,
  callerDepth: number,
  callerRuntimeEnv: ReadonlyArray<unknown>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): { readonly ok: boolean; readonly value?: unknown; readonly error?: string } {
  if (maxFreeLevelValue(rawVal) >= callerDepth) {
    return { ok: false };
  }
  let q: CoreTerm;
  try {
    q = quote(callerDepth, rawVal);
  } catch {
    return { ok: false };
  }
  for (let lvl = 0; lvl < callerDepth; lvl++) {
    const idx = callerDepth - 1 - lvl;
    if (callerRuntimeEnv[lvl] === ERASED_PROOF && mentionsVarIndex(q, idx)) {
      return { ok: false };
    }
  }
  try {
    const v = evalRuntime(q, callerRuntimeEnv, globals, enumDefs);
    if (v === ERASED_PROOF) return { ok: false };
    return { ok: true, value: v };
  } catch (err) {
    return { ok: false, error: err instanceof Error ? err.message : String(err) };
  }
}

function nbeValueToRuntime(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): unknown {
  switch (val.tag) {
    case "VNat":
    case "VInt":
      return val.value;
    case "VBool":
      return val.value;
    case "VString":
      return val.value;
    case "VUnit":
      return undefined;
    case "VProof":
      return ERASED_PROOF;
    case "VRecord": {
      const obj: Record<string, unknown> = {};
      for (const [name, fieldVal] of val.fields) {
        setOwnDataProp(obj, name, nbeValueToRuntime(fieldVal, globals, enumDefs));
      }
      return obj;
    }
    case "VEnumVal": {
      const ed = resolveRuntimeEnumDef(globals, enumDefs, val.enumName, val.enumId);
      const obj: Record<string, unknown> = {};
      setOwnDataProp(obj, "tag", val.variant);
      const implicitVals = new Map<number, unknown>();
      const vDef = ed?.variants.find((v) => v.name === val.variant);
      for (let fi = 0; fi < val.fields.length; fi++) {
        const f = val.fields[fi]!;
        const raw = nbeValueToRuntime(f.val, globals, enumDefs);
        const fieldDef = vDef?.fields[fi];
        if (fieldDef?.implicit) {
          implicitVals.set(fi, raw);
        } else {
          setOwnDataProp(obj, enumFieldPropKey(f.name), raw);
        }
      }
      attachImplicitFields(obj, implicitVals);
      if (val.typeArgs && val.typeArgs.length > 0) {
        attachTypeArgs(
          obj,
          val.typeArgs.map((a) => {
            const converted = nbeValueToRuntime(a, globals, enumDefs);
            return converted === ERASED_PROOF ? undefined : converted;
          }),
        );
      }
      return obj;
    }
    case "VHostFn":
      return (arg: unknown) => {
        const nbeArg =
          runtimeValueToNbeGuess(arg) ??
          makeNeutralVar(0, "_arg", { tag: "VSort", level: 1 });
        const res = val.apply(nbeArg);
        return nbeValueToRuntime(res, globals, enumDefs);
      };
    default:
      throw new Error(`Cannot convert NBE value '${val.tag}' to a runtime value`);
  }
}

function runtimeValueToNbe(
  val: unknown,
  tyVal: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): Value | null {
  if (tyVal.tag === "VPrimType") {
    switch (tyVal.kind) {
      case "Nat":
      case "Int":
        return typeof val === "bigint"
          ? tyVal.kind === "Nat"
            ? { tag: "VNat", value: val }
            : { tag: "VInt", value: val }
          : null;
      case "Bool":
        return typeof val === "boolean" ? { tag: "VBool", value: val } : null;
      case "String":
        return typeof val === "string" ? { tag: "VString", value: val } : null;
      case "Unit":
        return val === undefined ? { tag: "VUnit" } : null;
    }
  }
  if (tyVal.tag === "VPi") {
    if (typeof val !== "function") return null;
    const hostFn = val as (...args: unknown[]) => unknown;
    return {
      tag: "VHostFn",
      name: tyVal.name,
      apply: (argVal: Value): Value => {
        const argRuntime = nbeValueToRuntime(argVal, globals, enumDefs);
        const rawRes = hostFn(argRuntime);
        let codVal: Value;
        try {
          codVal = applyClosure(tyVal.codomain, argVal);
        } catch {
          codVal = { tag: "VNeutral", ty: null, neu: { tag: "NVar", level: -1, debugName: "_" } };
        }
        return (
          runtimeValueToNbe(rawRes, codVal, globals, enumDefs) ??
          runtimeValueToNbeGuess(rawRes) ??
          makeNeutralVar(0, "_hostResult", codVal)
        );
      },
    };
  }
  if (tyVal.tag === "VRecordType") {
    if (typeof val !== "object" || val === null) return null;
    const obj = val as Record<string, unknown>;
    const fields = new Map<string, Value>();
    const nbeEnv = [...tyVal.env];
    for (let i = 0; i < tyVal.fields.length; i++) {
      const f = tyVal.fields[i]!;
      const fVal = evalCore(nbeEnv, tyVal.globals, f.ty);
      const cls = classifyValueErasure(fVal, tyVal.globals, enumDefs, nbeEnv.length);
      const isType = f.ty.tag === "Sort" || cls.isTypeFamily;
      const isProp = !isType && Boolean(f.isProp || cls.isProp);
      let fieldNbe: Value = makeNeutralVar(nbeEnv.length, f.name, fVal);
      if (!isProp && !isType) {
        if (!(f.name in obj)) return null;
        const sub = runtimeValueToNbe(obj[f.name], fVal, tyVal.globals, enumDefs);
        if (!sub) return null;
        fields.set(f.name, sub);
        fieldNbe = sub;
      }
      nbeEnv.push(fieldNbe);
    }
    return { tag: "VRecord", fields };
  }
  if (tyVal.tag === "VEnumType") {
    const ed = resolveRuntimeEnumDef(globals, enumDefs, tyVal.enumName, tyVal.enumId);
    if (!ed || typeof val !== "object" || val === null) return null;
    const scrut = val as { readonly tag?: unknown } & Record<string, unknown>;
    if (typeof scrut.tag !== "string") return null;
    const variantDef = ed.variants.find((v) => v.name === scrut.tag);
    if (!variantDef) return null;
    const enumGlobals = ed.moduleGlobals ?? globals;
    const env: Value[] = [...tyVal.typeArgs.slice(0, ed.params.length)];
    while (env.length < ed.params.length) env.push(makeNeutralVar(env.length, "_", { tag: "VSort", level: 1 }));
    const fields: Array<{ readonly name: string; readonly val: Value }> = [];
    const attachedImpl = getAttachedImplicitFields(val);
    for (let fi = 0; fi < variantDef.fields.length; fi++) {
      const vf = variantDef.fields[fi]!;
      const fVal = evalCore(env, enumGlobals, vf.ty);
      const cls = classifyValueErasure(fVal, enumGlobals, enumDefs, env.length);
      let fieldNbe: Value = makeNeutralVar(env.length, vf.name, fVal);
      if (cls.isProp || cls.isTypeFamily) {
        fields.push({ name: vf.name, val: { tag: "VProof" } });
      } else if (vf.implicit) {
        const rawImpl = attachedImpl?.has(fi) ? attachedImpl.get(fi) : undefined;
        const sub = runtimeValueToNbe(rawImpl, fVal, enumGlobals, enumDefs);
        fields.push({ name: vf.name, val: sub ?? { tag: "VProof" } });
        if (sub) fieldNbe = sub;
      } else {
        const sub = runtimeValueToNbe(scrut[enumFieldPropKey(vf.name)], fVal, enumGlobals, enumDefs);
        if (!sub) return null;
        fields.push({ name: vf.name, val: sub });
        fieldNbe = sub;
      }
      env.push(fieldNbe);
    }
    return {
      tag: "VEnumVal",
      enumName: ed.name,
      ...(ed.enumId !== undefined ? { enumId: ed.enumId } : {}),
      typeArgs: tyVal.typeArgs,
      variant: variantDef.name,
      fields,
    };
  }
  if (tyVal.tag === "VNeutral" && tyVal.neu.tag === "NVar") {
    return makeNeutralVar(tyVal.neu.level, tyVal.neu.debugName, tyVal.ty);
  }
  return null;
}

function sanitizeAndValidateHostValue(
  val: unknown,
  tyVal: Value,
  callerRuntimeEnv: ReadonlyArray<unknown>,
  callerDepth: number,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): { readonly ok: boolean; readonly value?: unknown; readonly reason?: string } {
  if (tyVal.tag === "VPrimType") {
    if (tyVal.kind === "Nat") {
      if (typeof val !== "bigint" || val < 0n) {
        return { ok: false, reason: "Nat argument must be a non-negative bigint" };
      }
      return { ok: true, value: val };
    }
    if (tyVal.kind === "Int") {
      if (typeof val !== "bigint") {
        return { ok: false, reason: "Int argument must be a bigint" };
      }
      return { ok: true, value: val };
    }
    if (tyVal.kind === "Bool") {
      if (typeof val !== "boolean") {
        return { ok: false, reason: "Bool argument must be a boolean" };
      }
      return { ok: true, value: val };
    }
    if (tyVal.kind === "String") {
      if (typeof val !== "string") {
        return { ok: false, reason: "String argument must be a string" };
      }
      return { ok: true, value: val };
    }
    if (tyVal.kind === "Unit") {
      if (val !== undefined) {
        return { ok: false, reason: "Unit argument must be undefined" };
      }
      return { ok: true, value: undefined };
    }
    return { ok: true, value: val };
  }

  if (tyVal.tag === "VPi") {
    const cls = classifyValueErasure(tyVal, globals, enumDefs, callerDepth);
    if (cls.isTypeFamily || cls.isProp) {
      return { ok: true, value: val };
    }
    if (typeof val !== "function") {
      return { ok: false, reason: "Function argument must be callable" };
    }
    return {
      ok: true,
      value: wrapHostCallback(
        val as (...args: unknown[]) => unknown,
        tyVal,
        callerRuntimeEnv,
        callerDepth,
        globals,
        enumDefs,
      ),
    };
  }

  if (tyVal.tag === "VRecordType") {
    if (typeof val !== "object" || val === null) {
      return { ok: false, reason: "Record argument must be a non-null object" };
    }
    const recObj = val as Record<string, unknown>;
    const nbeEnv = [...tyVal.env];
    let baseDepth = callerDepth;
    let maxEnvLevel = -1;
    for (const ev of tyVal.env) maxEnvLevel = Math.max(maxEnvLevel, maxFreeLevelValue(ev));
    if (maxEnvLevel >= baseDepth) baseDepth = maxEnvLevel + 1;
    const rtEnv: unknown[] = [...callerRuntimeEnv];
    while (rtEnv.length < baseDepth) rtEnv.push(ERASED_PROOF);

    const normalizedObj: Record<string, unknown> = {};
    let hadErasedType = hasErasedTypeMarker(val);
    for (let i = 0; i < tyVal.fields.length; i++) {
      const f = tyVal.fields[i]!;
      const fVal = evalCore(nbeEnv, tyVal.globals, f.ty);
      const cls = classifyValueErasure(fVal, tyVal.globals, enumDefs, baseDepth + i);
      const isType = f.ty.tag === "Sort" || cls.isTypeFamily;
      const isProp = !isType && Boolean(f.isProp || cls.isProp);
      if (isProp) {
        const existingProof = getErasedProofField(val, f.name);
        const normProp = quote(baseDepth + i, fVal);
        const eqDom = fVal.tag === "VEqType" ? fVal.ty : null;
        if (existingProof.found) {
          let checkedDynamic = false;
          let dynamicHolds = false;
          try {
            dynamicHolds = evalPropPredicate(normProp, eqDom, rtEnv, tyVal.globals, enumDefs);
            checkedDynamic = true;
          } catch {
            checkedDynamic = false;
          }
          if (checkedDynamic) {
            if (!dynamicHolds) {
              return { ok: false, reason: `Record refinement invariant '${f.name}' failed` };
            }
          } else {
            const actualProps = getAttachedErasedProofProps(val);
            const actualProp = actualProps?.get(f.name);
            if (actualProp !== undefined) {
              try {
                const cmpDepth = Math.max(maxFreeLevelValue(fVal), maxFreeLevelValue(actualProp)) + 1;
                if (!conv(cmpDepth, fVal, actualProp, true)) {
                  return { ok: false, reason: `Record refinement invariant '${f.name}' failed` };
                }
              } catch {
                return { ok: false, reason: `Record refinement invariant '${f.name}' failed` };
              }
            } else {
              const expectedKind = propKindFromValueType(fVal, enumDefs);
              const actualKind = getErasedProofKind(val, f.name);
              if (expectedKind === undefined || actualKind !== expectedKind) {
                return { ok: false, reason: `Record refinement invariant '${f.name}' failed` };
              }
            }
          }
        } else {
          const holds = evalPropPredicate(normProp, eqDom, rtEnv, tyVal.globals, enumDefs);
          if (!holds) {
            return { ok: false, reason: `Record refinement invariant '${f.name}' failed` };
          }
        }
        nbeEnv.push(makeNeutralVar(baseDepth + i, f.name, fVal));
        rtEnv.push(ERASED_PROOF);
      } else if (isType) {
        hadErasedType = true;
        nbeEnv.push(makeNeutralVar(baseDepth + i, f.name, fVal));
        rtEnv.push(ERASED_PROOF);
      } else {
        if (!(f.name in (val as object))) {
          return { ok: false, reason: `Missing field '${f.name}' in record argument` };
        }
        const rawFieldVal = recObj[f.name];
        const sub = sanitizeAndValidateHostValue(rawFieldVal, fVal, rtEnv, rtEnv.length, tyVal.globals, enumDefs);
        if (!sub.ok) return sub;
        setOwnDataProp(normalizedObj, f.name, sub.value);
        const fieldNbe = runtimeValueToNbe(sub.value, fVal, tyVal.globals, enumDefs);
        nbeEnv.push(fieldNbe ?? makeNeutralVar(baseDepth + i, f.name, fVal));
        rtEnv.push(sub.value);
      }
    }
    if (hadErasedType) {
      markHasErasedType(normalizedObj);
    }
    const existingProofFields = getAttachedErasedProofFields(val);
    if (existingProofFields && existingProofFields.size > 0) {
      const existingProofKinds = getAttachedErasedProofKinds(val);
      const existingProofProps = getAttachedErasedProofProps(val);
      attachErasedProofFields(
        normalizedObj,
        new Map(existingProofFields),
        existingProofKinds ? new Map(existingProofKinds) : undefined,
        existingProofProps ? new Map(existingProofProps) : undefined,
      );
    }
    return { ok: true, value: Object.freeze(normalizedObj) };
  }

  if (tyVal.tag === "VEnumType") {
    const ed = resolveRuntimeEnumDef(globals, enumDefs, tyVal.enumName, tyVal.enumId);
    if (!ed || tyVal.isProp || isPropEnumDef(ed)) return { ok: true, value: val };
    const enumGlobals = ed.moduleGlobals ?? globals;
    if (typeof val !== "object" || val === null || typeof (val as { tag?: unknown }).tag !== "string") {
      return { ok: false, reason: `Expected enum '${ed.name}' value` };
    }
    const scrut = val as { readonly tag: string } & Record<string, unknown>;
    const variantDef = ed.variants.find((v) => v.name === scrut.tag);
    if (!variantDef) {
      return { ok: false, reason: `Unknown variant '${scrut.tag}' for enum '${ed.name}'` };
    }

    const fieldCls = classifyEnumVariantFields(ed, variantDef, enumGlobals, enumDefs);
    const attachedImpl = getAttachedImplicitFields(scrut);
    const attachedTypeArgs = getAttachedTypeArgs(scrut);

    let maxFree = callerDepth - 1;
    for (const ta of tyVal.typeArgs) {
      maxFree = Math.max(maxFree, maxFreeLevelValue(ta));
    }
    const baseLevel = maxFree + 1;
    const paramSymEnv: Value[] = [];
    const rtParamEnv: unknown[] = [];
    const expectedParamValues: unknown[] = [];
    const expectedParamAvailable: boolean[] = [];
    const hasActualParam: boolean[] = [];
    const paramErasedType: boolean[] = [];
    for (let pi = 0; pi < ed.params.length; pi++) {
      const p = ed.params[pi]!;
      const pDom = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(paramSymEnv, enumGlobals, p.ty);
      const pCls = classifyValueErasure(pDom, enumGlobals, enumDefs, pi);
      const isErasedParam = p.ty.tag === "Sort" || pCls.isTypeFamily || pCls.isProp;
      paramErasedType.push(isErasedParam);
      const hasActual = attachedTypeArgs !== undefined && pi < attachedTypeArgs.length;
      hasActualParam.push(hasActual);
      const actualParamVal = hasActual ? attachedTypeArgs![pi] : undefined;
      let rtVal: unknown = hasActual ? actualParamVal : ERASED_PROOF;
      let expectedAvailable = false;
      let expectedVal: unknown = undefined;
      if (!isErasedParam && pi < tyVal.typeArgs.length) {
        const expTry = tryEvalExpectedRuntimeValue(tyVal.typeArgs[pi]!, callerDepth, callerRuntimeEnv, globals, enumDefs);
        if (expTry.error) {
          return { ok: false, reason: `Failed to evaluate expected enum parameter: ${expTry.error}` };
        }
        if (expTry.ok) {
          expectedAvailable = true;
          expectedVal = expTry.value;
          rtVal = expectedVal;
        }
      }
      rtParamEnv.push(rtVal);
      expectedParamValues.push(expectedVal);
      expectedParamAvailable.push(expectedAvailable);
      paramSymEnv.push(makeNeutralVar(baseLevel + pi, p.name, pDom));
    }
    const curNbeEnv: Value[] = ed.params.map((p, pi) =>
      (p.ty.tag === "Sort" || paramErasedType[pi]) && pi < tyVal.typeArgs.length
        ? tyVal.typeArgs[pi]!
        : paramSymEnv[pi]!,
    );
    const rtFieldEnvPrefix: unknown[] = new Array(baseLevel + ed.params.length).fill(ERASED_PROOF);
    for (let lvl = 0; lvl < callerDepth; lvl++) {
      rtFieldEnvPrefix[lvl] = callerRuntimeEnv[lvl] ?? ERASED_PROOF;
    }
    for (let pi = 0; pi < ed.params.length; pi++) {
      rtFieldEnvPrefix[baseLevel + pi] = rtParamEnv[pi];
    }

    // Check GADT static index disjointness (e.g. `Expr.B(true)` passed to `e: Expr(Nat)`)
    if (
      ed.indices.length > 0 &&
      variantDef.returnIndices &&
      tyVal.typeArgs.length >= ed.params.length + variantDef.returnIndices.length
    ) {
      const dummyEnv: Value[] = ed.params.map((p, pi) =>
        pi < tyVal.typeArgs.length ? tyVal.typeArgs[pi]! : paramSymEnv[pi]!,
      );
      for (let fi = 0; fi < variantDef.fields.length; fi++) {
        const vf = variantDef.fields[fi]!;
        const fTy = evalCore(dummyEnv, enumGlobals, vf.ty);
        dummyEnv.push(makeNeutralVar(baseLevel + ed.params.length + fi, vf.name, fTy));
      }
      for (let ri = 0; ri < variantDef.returnIndices.length; ri++) {
        const cIdx = evalCore(dummyEnv, enumGlobals, variantDef.returnIndices[ri]!);
        const sIdx = tyVal.typeArgs[ed.params.length + ri]!;
        if (areDefinitelyDisjoint(sIdx, cIdx)) {
          return {
            ok: false,
            reason: `Variant '${ed.name}.${variantDef.name}' is incompatible with expected index`,
          };
        }
      }
    }

    // Specialize constructor-local erased type binders using the expected enum indices.
    const variantFieldSubst = new Map<number, Value>();
    if (variantDef.returnIndices && variantDef.returnIndices.length > 0) {
      const fieldCount = variantDef.fields.length;
      for (let ri = 0; ri < variantDef.returnIndices.length; ri++) {
        const retTerm = variantDef.returnIndices[ri]!;
        const expectedIdx = tyVal.typeArgs[ed.params.length + ri];
        if (!expectedIdx || retTerm.tag !== "Var") continue;
        if (retTerm.index < 0 || retTerm.index >= fieldCount) continue;
        const fieldIdx = fieldCount - 1 - retTerm.index;
        const fDef = variantDef.fields[fieldIdx]!;
        const fCls = fieldCls[fieldIdx]!;
        if (!fDef.isProp && fCls.isTypeOrPropErased) {
          variantFieldSubst.set(fieldIdx, expectedIdx);
        }
      }
    }

    // Read explicit/promoted fields first
    const rawFieldVals = new Array<unknown>(variantDef.fields.length).fill(ERASED_PROOF);
    const populatedFields = new Array<boolean>(variantDef.fields.length).fill(false);
    for (let fi = 0; fi < variantDef.fields.length; fi++) {
      const vf = variantDef.fields[fi]!;
      const cls = fieldCls[fi]!;
      if (cls.isTypeOrPropErased) continue;
      if (!vf.implicit) {
        const key = enumFieldPropKey(vf.name);
        if (!(key in scrut)) {
          return { ok: false, reason: `Missing field '${vf.name}' on '${ed.name}.${variantDef.name}'` };
        }
        rawFieldVals[fi] = scrut[key];
        populatedFields[fi] = true;
      } else if (cls.isPromotedImplicitData) {
        if (!attachedImpl?.has(fi)) {
          return { ok: false, reason: `Missing implicit index data on '${ed.name}.${variantDef.name}'` };
        }
        rawFieldVals[fi] = attachedImpl.get(fi);
        populatedFields[fi] = true;
      }
    }

    const fieldEnvsForRecovery: Value[][] = [];
    const scanEnv = [...curNbeEnv];
    for (let fi = 0; fi < variantDef.fields.length; fi++) {
      const vf = variantDef.fields[fi]!;
      fieldEnvsForRecovery.push([...scanEnv]);
      const fieldTy = evalCore(scanEnv, enumGlobals, vf.ty);
      scanEnv.push(
        variantFieldSubst.get(fi) ?? makeNeutralVar(baseLevel + ed.params.length + fi, vf.name, fieldTy),
      );
    }
    const makeChildRuntimeEnv = (uptoExclusive: number): unknown[] => {
      const arr = [...rtFieldEnvPrefix];
      for (let fi = 0; fi < uptoExclusive; fi++) {
        const cls = fieldCls[fi]!;
        arr.push(cls.isTypeOrPropErased ? ERASED_PROOF : (rawFieldVals[fi] ?? ERASED_PROOF));
      }
      return arr;
    };
    const prevalidatedFields = new Map<number, unknown>();

    // Validate explicit children supporting recovered implicit fields (memoized within this validation)
    for (let fi = 0; fi < variantDef.fields.length; fi++) {
      const cls = fieldCls[fi]!;
      if (!cls.isRecoverableImplicitData) continue;
      for (let fj = fi + 1; fj < variantDef.fields.length; fj++) {
        const ef = variantDef.fields[fj]!;
        if (ef.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
        const unwrapped = unwrapVerifiedEnumTypeArgs(ef.ty, enumGlobals, enumDefs, fieldEnvsForRecovery[fj]);
        if (!unwrapped) continue;
        let childValue: unknown;
        if (prevalidatedFields.has(fj)) {
          childValue = prevalidatedFields.get(fj);
        } else {
          const approxChildTy = evalCore(fieldEnvsForRecovery[fj]!, enumGlobals, ef.ty);
          const childEnv = makeChildRuntimeEnv(fj);
          const childCheck = sanitizeAndValidateHostValue(
            rawFieldVals[fj],
            approxChildTy,
            childEnv,
            childEnv.length,
            enumGlobals,
            enumDefs,
          );
          if (!childCheck.ok) return childCheck;
          childValue = childCheck.value;
          prevalidatedFields.set(fj, childValue);
        }
        rawFieldVals[fj] = childValue;
        const tArgs = getAttachedTypeArgs(childValue);
        if (!tArgs) continue;
        const targetIdx = fj - fi - 1;
        for (let ai = 0; ai < unwrapped.typeArgs.length && ai < tArgs.length; ai++) {
          const m = extractMatchedVarPattern(unwrapped.typeArgs[ai]!, tArgs[ai], targetIdx);
          if (m.found) {
            if (m.underflow) {
              return { ok: false, reason: `Invalid negative recovered index on '${ed.name}.${variantDef.name}'` };
            }
            if (m.found && !m.underflow) {
              rawFieldVals[fi] = m.value;
              populatedFields[fi] = true;
              break;
            }
          }
        }
        if (populatedFields[fi]) break;
      }
      if (!populatedFields[fi]) {
        if (attachedImpl?.has(fi)) {
          rawFieldVals[fi] = attachedImpl.get(fi);
          populatedFields[fi] = true;
        }
      }
    }

    const rtFieldEnv: unknown[] = [...rtFieldEnvPrefix];
    const normalizedVariantObj: Record<string, unknown> = {};
    setOwnDataProp(normalizedVariantObj, "tag", variantDef.name);
    const implicitValsOut = new Map<number, unknown>();
    let hadErasedType = hasErasedTypeMarker(scrut);

    for (let fi = 0; fi < variantDef.fields.length; fi++) {
      const vf = variantDef.fields[fi]!;
      const cls = fieldCls[fi]!;
      const fTyVal = evalCore(curNbeEnv, enumGlobals, vf.ty);
      if (cls.isProp) {
        const normProp = quote(rtFieldEnv.length, fTyVal);
        const eqDom = fTyVal.tag === "VEqType" ? fTyVal.ty : null;
        const holds = evalPropPredicate(normProp, eqDom, rtFieldEnv, enumGlobals, enumDefs);
        if (!holds) {
          return { ok: false, reason: `Constructor invariant '${ed.name}.${variantDef.name}.${vf.name}' failed` };
        }
        curNbeEnv.push(
          variantFieldSubst.get(fi) ?? makeNeutralVar(baseLevel + ed.params.length + fi, vf.name, fTyVal),
        );
        rtFieldEnv.push(ERASED_PROOF);
      } else if (cls.isTypeOrPropErased) {
        hadErasedType = true;
        curNbeEnv.push(
          variantFieldSubst.get(fi) ?? makeNeutralVar(baseLevel + ed.params.length + fi, vf.name, fTyVal),
        );
        rtFieldEnv.push(ERASED_PROOF);
      } else {
        const fv = rawFieldVals[fi];
        let sanitizedFv = fv;
        if (populatedFields[fi] && fTyVal.tag !== "VNeutral") {
          if (prevalidatedFields.has(fi)) {
            const normalizedChild = prevalidatedFields.get(fi);
            const recheck = validateNormalizedEnumAgainstExpected(
              normalizedChild,
              fTyVal,
              rtFieldEnv,
              rtFieldEnv.length,
              enumGlobals,
              enumDefs,
            );
            if (!recheck.ok) return recheck;
            sanitizedFv = normalizedChild;
          } else {
            const sub = sanitizeAndValidateHostValue(fv, fTyVal, rtFieldEnv, rtFieldEnv.length, enumGlobals, enumDefs);
            if (!sub.ok) return sub;
            sanitizedFv = sub.value;
          }
        }
        if (vf.implicit) {
          if (populatedFields[fi]) {
            implicitValsOut.set(fi, sanitizedFv);
          }
        } else {
          setOwnDataProp(normalizedVariantObj, enumFieldPropKey(vf.name), sanitizedFv);
        }
        const fieldNbe = populatedFields[fi]
          ? runtimeValueToNbe(sanitizedFv, fTyVal, enumGlobals, enumDefs)
          : null;
        curNbeEnv.push(fieldNbe ?? makeNeutralVar(baseLevel + ed.params.length + fi, vf.name, fTyVal));
        rtFieldEnv.push(sanitizedFv);
      }
    }

    attachImplicitFields(normalizedVariantObj, implicitValsOut);
    if (hadErasedType) {
      markHasErasedType(normalizedVariantObj);
    }

    // Recompute and verify runtime uniform value params and return indices
    const allBinders = [...ed.params, ...ed.indices];
    const bEnv: Value[] = [];
    const nonErasedArgMask: boolean[] = [];
    for (let bi = 0; bi < allBinders.length; bi++) {
      const b = allBinders[bi]!;
      const bDom = b.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(bEnv, enumGlobals, b.ty);
      const bCls = classifyValueErasure(bDom, enumGlobals, enumDefs, bi);
      nonErasedArgMask.push(!(b.ty.tag === "Sort" || bCls.isTypeFamily || bCls.isProp));
      bEnv.push(makeNeutralVar(bi, b.name, bDom));
    }

    if (nonErasedArgMask.some(Boolean)) {
      const unrecoveredLevels = new Set<number>();
      for (let pi = 0; pi < ed.params.length; pi++) {
        if (!nonErasedArgMask[pi] || rtParamEnv[pi] === ERASED_PROOF) {
          unrecoveredLevels.add(pi);
        }
      }
      for (let fi = 0; fi < variantDef.fields.length; fi++) {
        if (!populatedFields[fi] && !fieldCls[fi]!.isTypeOrPropErased) {
          unrecoveredLevels.add(ed.params.length + fi);
        }
      }

      const freshTypeArgs = new Array<unknown>(allBinders.length).fill(undefined);
      for (let pi = 0; pi < ed.params.length; pi++) {
        if (!nonErasedArgMask[pi]) continue;
        const actualParamVal = hasActualParam[pi] ? attachedTypeArgs![pi] : undefined;
        if (expectedParamAvailable[pi]) {
          const expVal = expectedParamValues[pi];
          if (hasActualParam[pi] && !deepEqual(actualParamVal, expVal)) {
            return {
              ok: false,
              reason: `Enum parameter #${pi + 1} on '${ed.name}.${variantDef.name}' does not match expected value`,
            };
          }
          freshTypeArgs[pi] = expVal;
        } else {
          freshTypeArgs[pi] = hasActualParam[pi] ? actualParamVal : rtParamEnv[pi];
        }
      }

      const logicalEnvLen = ed.params.length + variantDef.fields.length;
      for (let ri = 0; ri < ed.indices.length; ri++) {
        const ai = ed.params.length + ri;
        if (!nonErasedArgMask[ai]) continue;
        const retIdxTerm = variantDef.returnIndices?.[ri];
        let actualIdxVal: unknown;
        if (retIdxTerm && !mentionsUnrecoveredSlot(retIdxTerm, unrecoveredLevels, logicalEnvLen)) {
          actualIdxVal = evalRuntime(retIdxTerm, rtFieldEnv, enumGlobals, enumDefs);
        } else {
          actualIdxVal = attachedTypeArgs?.[ai];
        }
        freshTypeArgs[ai] = actualIdxVal;

        if (ai < tyVal.typeArgs.length) {
          const targetIdxVal = tyVal.typeArgs[ai]!;
          const expTry = tryEvalExpectedRuntimeValue(targetIdxVal, callerDepth, callerRuntimeEnv, globals, enumDefs);
          if (expTry.error) {
            return { ok: false, reason: `Failed to evaluate expected enum index: ${expTry.error}` };
          }
          if (expTry.ok) {
            if (!deepEqual(actualIdxVal, expTry.value)) {
              return {
                ok: false,
                reason: `Indexed enum '${ed.name}.${variantDef.name}' does not match expected index`,
              };
            }
          }
        }
      }
      attachTypeArgs(normalizedVariantObj, freshTypeArgs);
    } else if (attachedTypeArgs) {
      attachTypeArgs(normalizedVariantObj, attachedTypeArgs);
    }

    return { ok: true, value: Object.freeze(normalizedVariantObj) };
  }

  return { ok: true, value: val };
}

function validateNormalizedEnumAgainstExpected(
  normVal: unknown,
  tyVal: Value,
  callerRuntimeEnv: ReadonlyArray<unknown>,
  callerDepth: number,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): { readonly ok: boolean; readonly reason?: string } {
  if (tyVal.tag !== "VEnumType") {
    const res = sanitizeAndValidateHostValue(normVal, tyVal, callerRuntimeEnv, callerDepth, globals, enumDefs);
    return res.ok ? { ok: true } : { ok: false, reason: res.reason };
  }
  const ed = resolveRuntimeEnumDef(globals, enumDefs, tyVal.enumName, tyVal.enumId);
  if (!ed || tyVal.isProp || isPropEnumDef(ed)) return { ok: true };
  const enumGlobals = ed.moduleGlobals ?? globals;
  if (typeof normVal !== "object" || normVal === null) {
    return { ok: false, reason: `Expected enum '${ed.name}' value` };
  }
  const scrut = normVal as { readonly tag?: unknown };
  if (typeof scrut.tag !== "string") {
    return { ok: false, reason: `Expected enum '${ed.name}' value` };
  }
  const variantDef = ed.variants.find((v) => v.name === scrut.tag);
  if (!variantDef) {
    return { ok: false, reason: `Unknown variant '${scrut.tag}' for enum '${ed.name}'` };
  }
  if (
    ed.indices.length > 0 &&
    variantDef.returnIndices &&
    tyVal.typeArgs.length >= ed.params.length + variantDef.returnIndices.length
  ) {
    const dummyEnv: Value[] = ed.params.map((p, pi) =>
      pi < tyVal.typeArgs.length ? tyVal.typeArgs[pi]! : makeNeutralVar(pi, p.name, { tag: "VSort", level: 1 }),
    );
    for (let fi = 0; fi < variantDef.fields.length; fi++) {
      const vf = variantDef.fields[fi]!;
      const fTy = evalCore(dummyEnv, enumGlobals, vf.ty);
      dummyEnv.push(makeNeutralVar(ed.params.length + fi, vf.name, fTy));
    }
    for (let ri = 0; ri < variantDef.returnIndices.length; ri++) {
      const cIdx = evalCore(dummyEnv, enumGlobals, variantDef.returnIndices[ri]!);
      const sIdx = tyVal.typeArgs[ed.params.length + ri]!;
      if (areDefinitelyDisjoint(sIdx, cIdx)) {
        return { ok: false, reason: `Variant '${ed.name}.${variantDef.name}' is incompatible with expected index` };
      }
    }
  }
  const attached = getAttachedTypeArgs(normVal);
  const allBinders = [...ed.params, ...ed.indices];
  const bEnv: Value[] = [];
  for (let ai = 0; ai < allBinders.length; ai++) {
    const b = allBinders[ai]!;
    const bDom = b.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(bEnv, enumGlobals, b.ty);
    const bCls = classifyValueErasure(bDom, enumGlobals, enumDefs, ai);
    const isErased = b.ty.tag === "Sort" || bCls.isTypeFamily || bCls.isProp;
    if (!isErased && ai < tyVal.typeArgs.length) {
      const target = tyVal.typeArgs[ai]!;
      const expTry = tryEvalExpectedRuntimeValue(target, callerDepth, callerRuntimeEnv, globals, enumDefs);
      if (expTry.error) {
        return { ok: false, reason: `Failed to evaluate expected enum argument: ${expTry.error}` };
      }
      if (expTry.ok && attached !== undefined && ai < attached.length && !deepEqual(attached[ai], expTry.value)) {
        return {
          ok: false,
          reason:
            ai < ed.params.length
              ? `Enum parameter #${ai + 1} on '${ed.name}.${variantDef.name}' does not match expected value`
              : `Indexed enum '${ed.name}.${variantDef.name}' does not match expected index`,
        };
      }
    }
    bEnv.push(makeNeutralVar(ai, b.name, bDom));
  }
  return { ok: true };
}

function canRecoverFnImplicitParam(
  def: GlobalFnDef,
  implicitIdx: number,
  explicitDataIndices: ReadonlyArray<number>,
  paramSymEnvs: ReadonlyArray<ReadonlyArray<Value>>,
  fnGlobals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  for (const pPos of explicitDataIndices) {
    if (pPos <= implicitIdx) continue;
    const dp = def.params[pPos]!;
    const unwrapped = unwrapVerifiedEnumTypeArgs(dp.ty, fnGlobals, enumDefs, paramSymEnvs[pPos]);
    if (!unwrapped) continue;
    const targetIdxInDp = pPos - 1 - implicitIdx;
    for (const pat of unwrapped.typeArgs) {
      if (pat.tag === "Var" && pat.index === targetIdxInDp) {
        return true;
      }
      if (pat.tag === "Bin" && pat.op === "+" && pat.domainKind === "Nat") {
        const hasOffset =
          (pat.left.tag === "Var" && pat.left.index === targetIdxInDp && pat.right.tag === "Lit" && pat.right.lit.tag === "Nat") ||
          (pat.right.tag === "Var" && pat.right.index === targetIdxInDp && pat.left.tag === "Lit" && pat.left.lit.tag === "Nat");
        if (hasOffset) {
          return true;
        }
      }
    }
  }
  return false;
}

function buildImplicitExtractorsFromSortedDataParams(
  def: GlobalFnDef,
  recoverableImplicits: ReadonlySet<number>,
  sortedDataParamIndices: ReadonlyArray<number>,
  paramSymEnvs: ReadonlyArray<ReadonlyArray<Value>>,
  fnGlobals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): Map<number, (dataArgs: ReadonlyArray<unknown>) => { readonly ok: boolean; readonly value?: unknown }> {
  const extractors = new Map<
    number,
    (dataArgs: ReadonlyArray<unknown>) => { readonly ok: boolean; readonly value?: unknown }
  >();

  for (const i of recoverableImplicits) {
    for (let dIdx = 0; dIdx < sortedDataParamIndices.length; dIdx++) {
      const pPos = sortedDataParamIndices[dIdx]!;
      if (pPos <= i) continue;
      const dp = def.params[pPos]!;
      const unwrapped = unwrapVerifiedEnumTypeArgs(dp.ty, fnGlobals, enumDefs, paramSymEnvs[pPos]);
      if (!unwrapped) continue;
      const targetIdxInDp = pPos - 1 - i;
      for (let ai = 0; ai < unwrapped.typeArgs.length; ai++) {
        const pat = unwrapped.typeArgs[ai]!;
        if (pat.tag === "Var" && pat.index === targetIdxInDp) {
          extractors.set(i, (dataArgs) => {
            const tArgs = getAttachedTypeArgs(dataArgs[dIdx]);
            if (!tArgs || ai >= tArgs.length) return { ok: false };
            return { ok: true, value: tArgs[ai] };
          });
          break;
        }
        if (pat.tag === "Bin" && pat.op === "+" && pat.domainKind === "Nat") {
          const offset =
            pat.left.tag === "Var" && pat.left.index === targetIdxInDp && pat.right.tag === "Lit" && pat.right.lit.tag === "Nat"
              ? pat.right.lit.value
              : pat.right.tag === "Var" && pat.right.index === targetIdxInDp && pat.left.tag === "Lit" && pat.left.lit.tag === "Nat"
                ? pat.left.lit.value
                : null;
          if (offset !== null) {
            extractors.set(i, (dataArgs) => {
              const raw = getAttachedTypeArgs(dataArgs[dIdx])?.[ai];
              if (typeof raw !== "bigint" || raw < offset) {
                return { ok: false };
              }
              return { ok: true, value: raw - offset };
            });
            break;
          }
        }
      }
      if (extractors.has(i)) break;
    }
  }
  return extractors;
}

function buildRuntimeFn(
  def: GlobalFnDef,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): unknown {
  const fnGlobals = def.moduleGlobals ?? globals;
  const fnKey = Symbol(def.name);
  let innerBody: CoreTerm = def.body;
  for (let i = 0; i < def.params.length; i++) {
    if (innerBody.tag === "Lam") {
      innerBody = innerBody.body;
    }
  }

  const symEnv: Value[] = [];
  const paramSymVals: Value[] = [];
  const paramSymEnvs: Value[][] = [];
  const paramDomVals: Value[] = [];
  const erasedTypeMask: boolean[] = [];
  const propMask: boolean[] = [];
  const explicitDataIndices: number[] = [];
  const propParamSpecs: Array<{
    readonly index: number;
    readonly normTerm: CoreTerm;
    readonly eqDomainVal: Value | null;
  }> = [];

  for (let idx = 0; idx < def.params.length; idx++) {
    const p = def.params[idx]!;
    paramSymEnvs.push([...symEnv]);
    const domVal = evalCore(symEnv, fnGlobals, p.ty);
    paramDomVals.push(domVal);
    const cls = classifyValueErasure(domVal, fnGlobals, enumDefs, idx);
    const isErasedType = p.ty.tag === "Sort" || cls.isTypeFamily;
    const isProp = !isErasedType && (p.isProp || cls.isProp);
    erasedTypeMask.push(isErasedType);
    propMask.push(isProp);
    if (isProp) {
      const normTerm = quote(idx, domVal);
      const eqDomainVal = domVal.tag === "VEqType" ? domVal.ty : null;
      propParamSpecs.push({ index: idx, normTerm, eqDomainVal });
    } else if (!isErasedType && !p.implicit) {
      explicitDataIndices.push(idx);
    }
    const symVar = makeNeutralVar(idx, p.name, domVal);
    symEnv.push(symVar);
    paramSymVals.push(symVar);
  }

  const termMentionsVar = (term: CoreTerm): boolean => {
    switch (term.tag) {
      case "Var":
        return true;
      case "Global":
      case "Sort":
      case "PrimType":
      case "Lit":
      case "Refl":
      case "Proof":
        return false;
      case "Pi":
      case "Lam":
        return termMentionsVar(term.domain) || termMentionsVar(term.tag === "Pi" ? term.codomain : term.body);
      case "App":
        return termMentionsVar(term.fn) || termMentionsVar(term.arg);
      case "Let":
        return termMentionsVar(term.ty) || termMentionsVar(term.val) || termMentionsVar(term.body);
      case "If":
        return termMentionsVar(term.cond) || termMentionsVar(term.thenBranch) || termMentionsVar(term.elseBranch);
      case "RecordType":
        return term.fields.some((f) => termMentionsVar(f.ty));
      case "RecordLit":
        return term.fields.some((f) => termMentionsVar(f.val));
      case "Field":
        return termMentionsVar(term.target);
      case "EnumType":
        return (term.typeArgs ?? []).some(termMentionsVar);
      case "EnumVal":
        return (term.typeArgs ?? []).some(termMentionsVar) || term.fields.some((f) => termMentionsVar(f.val));
      case "Match":
        return (
          (term.typeArgs ?? []).some(termMentionsVar) ||
          termMentionsVar(term.scrutinee) ||
          term.cases.some((c) => termMentionsVar(c.body))
        );
      case "Unary":
        return termMentionsVar(term.expr);
      case "Bin":
        return termMentionsVar(term.left) || termMentionsVar(term.right);
      case "EqType":
        return termMentionsVar(term.ty) || termMentionsVar(term.left) || termMentionsVar(term.right);
    }
  };
  const paramDependsOnPrev = def.params.map((p) => termMentionsVar(p.ty));
  const resolveRuntimeDomain = (pIdx: number, runtimeEnvValues: ReadonlyArray<unknown>): Value => {
    if (!paramDependsOnPrev[pIdx]) return paramDomVals[pIdx]!;
    const nbeEnv: Value[] = [];
    let dom: Value = paramDomVals[pIdx]!;
    for (let j = 0; j <= pIdx; j++) {
      try {
        dom = paramDependsOnPrev[j] ? evalCore(nbeEnv, fnGlobals, def.params[j]!.ty) : paramDomVals[j]!;
      } catch {
        dom = paramDomVals[j]!;
      }
      if (j === pIdx) return dom;
      const raw = runtimeEnvValues[j];
      let nv: Value | null = null;
      if (raw !== ERASED_PROOF) {
        nv = runtimeValueToNbe(raw, dom, fnGlobals, enumDefs);
      }
      if (!nv) nv = paramSymVals[j]!;
      nbeEnv.push(nv);
    }
    return dom;
  };

  const buildRuntimeTypeEnv = (env: ReadonlyArray<unknown>): Value[] => {
    const out: Value[] = [];
    for (let i = 0; i < def.params.length; i++) {
      let domVal = paramDomVals[i]!;
      try {
        if (paramDependsOnPrev[i]) domVal = resolveRuntimeDomain(i, env);
      } catch {
        // keep symbolic domain
      }
      const raw = env[i];
      let nbeVal: Value | null = null;
      if (raw !== ERASED_PROOF) {
        nbeVal =
          runtimeValueToNbe(raw, domVal, fnGlobals, enumDefs) ??
          runtimeValueToNbeGuess(raw);
      }
      if (!nbeVal) {
        nbeVal = paramSymVals[i] ?? makeNeutralVar(i, def.params[i]!.name, domVal);
      }
      out.push(nbeVal);
    }
    return out;
  };

  const dataParamIndices: number[] = [...explicitDataIndices];
  const recoverableImplicits = new Set<number>();

  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    if (!p.implicit || erasedTypeMask[i] || propMask[i]) continue;
    const bodyVarIdx = def.params.length - 1 - i;
    const usedInBody = mentionsVarIndex(innerBody, bodyVarIdx);
    const usedInProp = propParamSpecs.some(
      (spec) => spec.index > i && mentionsVarIndex(spec.normTerm, spec.index - 1 - i),
    );
    const usedInDataParamDomain = explicitDataIndices.some(
      (pPos) => pPos > i && valueDomainMentionsLevel(paramDomVals[pPos]!, i, pPos, fnGlobals, enumDefs),
    );
    if (!usedInBody && !usedInProp && !usedInDataParamDomain) continue;

    if (canRecoverFnImplicitParam(def, i, explicitDataIndices, paramSymEnvs, fnGlobals, enumDefs)) {
      recoverableImplicits.add(i);
    } else {
      dataParamIndices.push(i);
    }
  }
  dataParamIndices.sort((a, b) => a - b);

  const implicitExtractors = buildImplicitExtractorsFromSortedDataParams(
    def,
    recoverableImplicits,
    dataParamIndices,
    paramSymEnvs,
    fnGlobals,
    enumDefs,
  );

  const normalizeDataArgs = (rawArgs: ReadonlyArray<unknown>): unknown[] => {
    return Array.from({ length: dataParamIndices.length }, (_, i) => rawArgs[i]);
  };

  const buildAndValidateFullEnv = (
    rawDataArgs: ReadonlyArray<unknown>,
  ): {
    readonly ok: boolean;
    readonly env: unknown[];
    readonly sanitizedDataArgs: unknown[];
    readonly reason?: string;
  } => {
    const env = new Array<unknown>(def.params.length).fill(ERASED_PROOF);
    const sanitizedDataArgs = [...rawDataArgs];
    for (let i = 0; i < dataParamIndices.length; i++) {
      env[dataParamIndices[i]!] = sanitizedDataArgs[i];
    }

    // First pre-sanitize any source enum parameters so attached type args are freshly recomputed before extraction
    for (let i = 0; i < dataParamIndices.length; i++) {
      const pIdx = dataParamIndices[i]!;
      const domVal = resolveRuntimeDomain(pIdx, env);
      if (domVal.tag === "VEnumType") {
        const pre = sanitizeAndValidateHostValue(sanitizedDataArgs[i], domVal, env.slice(0, pIdx), pIdx, fnGlobals, enumDefs);
        if (!pre.ok) {
          return { ok: false, env, sanitizedDataArgs, reason: pre.reason };
        }
        sanitizedDataArgs[i] = pre.value;
        env[pIdx] = pre.value;
      }
    }

    for (const [idx, extractFn] of implicitExtractors) {
      const res = extractFn(sanitizedDataArgs);
      if (!res.ok) {
        return {
          ok: false,
          env,
          sanitizedDataArgs,
          reason: `Implicit index constraint failed for '${def.params[idx]!.name}'`,
        };
      }
      env[idx] = res.value;
    }

    // Sanitize and validate all runtime data parameters & recovered implicits in declaration order
    const orderedValidationIndices = [...dataParamIndices, ...recoverableImplicits].sort((a, b) => a - b);
    const dataPosByParamIdx = new Map<number, number>();
    for (let i = 0; i < dataParamIndices.length; i++) {
      dataPosByParamIdx.set(dataParamIndices[i]!, i);
    }

    for (const pIdx of orderedValidationIndices) {
      const domVal = resolveRuntimeDomain(pIdx, env);
      const vRes = sanitizeAndValidateHostValue(env[pIdx], domVal, env.slice(0, pIdx), pIdx, fnGlobals, enumDefs);
      if (!vRes.ok) {
        return { ok: false, env, sanitizedDataArgs, reason: vRes.reason };
      }
      env[pIdx] = vRes.value;
      const dPos = dataPosByParamIdx.get(pIdx);
      if (dPos !== undefined) {
        sanitizedDataArgs[dPos] = vRes.value;
      }
    }

    return { ok: true, env, sanitizedDataArgs };
  };

  if (propParamSpecs.length === 0) {
    const plainFn = (...args: unknown[]): unknown => {
      const built = buildAndValidateFullEnv(normalizeDataArgs(args));
      if (!built.ok) {
        throw new Error(`[Owl Runtime Guard] ${built.reason ?? `Invalid argument to '${def.name}'`}`);
      }
      const rtEnv = buildRuntimeTypeEnv(built.env);
      const res = evalRuntime(innerBody, built.env, fnGlobals, enumDefs, rtEnv);
      let claimedProp: Value | null = null;
      try {
        claimedProp = evalCore(rtEnv, fnGlobals, def.retType);
      } catch {
        claimedProp = null;
      }
      let claimedIsProp = false;
      if (claimedProp !== null) {
        try {
          claimedIsProp = classifyValueErasure(claimedProp, fnGlobals, enumDefs, 0).isProp;
        } catch {
          claimedIsProp = false;
        }
      }
      if (res === ERASED_PROOF || getPublicProofProp(res) !== undefined || claimedIsProp) {
        return makePublicProofValue(claimedProp);
      }
      return exposePublicValue(res);
    };
    return markUncurriedArity(plainFn, dataParamIndices.length);
  }

  const check = (...rawDataArgs: unknown[]): object | null => {
    const dataArgs = normalizeDataArgs(rawDataArgs);
    const built = buildAndValidateFullEnv(dataArgs);
    if (!built.ok) {
      return null;
    }
    for (const spec of propParamSpecs) {
      const ok = evalPropPredicate(spec.normTerm, spec.eqDomainVal, built.env.slice(0, spec.index), fnGlobals, enumDefs);
      if (!ok) {
        return null;
      }
    }
    return mintProofToken(fnKey, built.sanitizedDataArgs);
  };

  const mainFn = (...allArgs: unknown[]): unknown => {
    const dataCount = dataParamIndices.length;
    const dataArgs = normalizeDataArgs(allArgs.slice(0, dataCount));
    const prfToken = allArgs[dataCount];
    const built = buildAndValidateFullEnv(dataArgs);
    if (!built.ok) {
      throw new Error(`[Owl Runtime Guard] ${built.reason ?? `Precondition failed for '${def.name}' at call time.`}`);
    }
    if (!isValidProofToken(prfToken, fnKey, built.sanitizedDataArgs)) {
      throw new Error(
        `[Owl Runtime Guard] Invalid or missing proof token for '${def.name}'. Call '${def.name}.check(...)' or '${def.name}.try(...)' first.`,
      );
    }
    for (const spec of propParamSpecs) {
      if (!evalPropPredicate(spec.normTerm, spec.eqDomainVal, built.env.slice(0, spec.index), fnGlobals, enumDefs)) {
        throw new Error(
          `[Owl Runtime Guard] Precondition failed for '${def.name}' at call time.`,
        );
      }
    }
    const rtEnv = buildRuntimeTypeEnv(built.env);
    const res = evalRuntime(innerBody, built.env, fnGlobals, enumDefs, rtEnv);
    let claimedProp: Value | null = null;
    try {
      claimedProp = evalCore(rtEnv, fnGlobals, def.retType);
    } catch {
      claimedProp = null;
    }
    let claimedIsProp = false;
    if (claimedProp !== null) {
      try {
        claimedIsProp = classifyValueErasure(claimedProp, fnGlobals, enumDefs, 0).isProp;
      } catch {
        claimedIsProp = false;
      }
    }
    if (res === ERASED_PROOF || getPublicProofProp(res) !== undefined || claimedIsProp) {
      return makePublicProofValue(claimedProp);
    }
    return exposePublicValue(res);
  };

  const tryFn = (...rawDataArgs: unknown[]): unknown => {
    const dataArgs = normalizeDataArgs(rawDataArgs);
    const built = buildAndValidateFullEnv(dataArgs);
    if (!built.ok) {
      return null;
    }
    for (const spec of propParamSpecs) {
      const ok = evalPropPredicate(spec.normTerm, spec.eqDomainVal, built.env.slice(0, spec.index), fnGlobals, enumDefs);
      if (!ok) {
        return null;
      }
    }
    const token = mintProofToken(fnKey, built.sanitizedDataArgs);
    return mainFn(...built.sanitizedDataArgs, token);
  };

  markUncurriedArity(mainFn, dataParamIndices.length + 1);
  markUncurriedArity(check, dataParamIndices.length);
  markUncurriedArity(tryFn, dataParamIndices.length);
  return Object.assign(mainFn, { check, try: tryFn });
}

function mentionsUnrecoveredSlot(term: CoreTerm, unrecoveredLevels: ReadonlySet<number>, envLen: number): boolean {
  for (const lvl of unrecoveredLevels) {
    const varIdx = envLen - 1 - lvl;
    if (varIdx >= 0 && mentionsVarIndex(term, varIdx)) {
      return true;
    }
  }
  return false;
}

function buildRuntimeEnumVariantCtor(
  enumDef: GlobalEnumDef,
  variant: GlobalEnumDef["variants"][number],
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): unknown {
  const enumGlobals = enumDef.moduleGlobals ?? globals;
  const fieldCls = classifyEnumVariantFields(enumDef, variant, enumGlobals, enumDefs);
  const uniformValueParams = classifyEnumUniformValueParams(enumDef, variant, enumGlobals, enumDefs);
  const promotedUniformParams = uniformValueParams.filter((u) => !u.isRecoverableFromFields);

  const runtimeFieldIndices: number[] = [];
  const propSpecs: Array<{
    readonly fieldIdx: number;
    readonly normTerm: CoreTerm;
    readonly eqDomainVal: Value | null;
  }> = [];

  const enumSymEnv: Value[] = [];
  const paramDomVals: Value[] = [];
  for (let i = 0; i < enumDef.params.length; i++) {
    const p = enumDef.params[i]!;
    const domVal = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumSymEnv, enumGlobals, p.ty);
    paramDomVals.push(domVal);
    enumSymEnv.push(makeNeutralVar(i, p.name, domVal));
  }
  const fieldSymEnv = [...enumSymEnv];
  const fieldSymEnvs: Value[][] = [];
  const fieldDomVals: Value[] = [];

  for (let fi = 0; fi < variant.fields.length; fi++) {
    const f = variant.fields[fi]!;
    const cls = fieldCls[fi]!;
    fieldSymEnvs.push([...fieldSymEnv]);
    const fVal = evalCore(fieldSymEnv, enumGlobals, f.ty);
    fieldDomVals.push(fVal);
    if (cls.isRuntimeParam) {
      runtimeFieldIndices.push(fi);
    }
    if (cls.isProp) {
      const depth = fieldSymEnv.length;
      propSpecs.push({
        fieldIdx: fi,
        normTerm: quote(depth, fVal),
        eqDomainVal: fVal.tag === "VEqType" ? fVal.ty : null,
      });
    }
    fieldSymEnv.push(makeNeutralVar(fieldSymEnv.length, f.name, fVal));
  }

  const totalRuntimeArity = promotedUniformParams.length + runtimeFieldIndices.length;
  const needsTypeArgs = enumDef.indices.length > 0 || uniformValueParams.length > 0;
  const ctorName = `${enumDef.name}.${variant.name}`;
  const ctorKey = Symbol(ctorName);

  const normalizeCtorArgs = (rawArgs: ReadonlyArray<unknown>): unknown[] => {
    return Array.from({ length: totalRuntimeArity }, (_, i) => rawArgs[i]);
  };

  const prepareVariantEval = (
    args: ReadonlyArray<unknown>,
  ): {
    readonly ok: boolean;
    readonly reason?: string;
    readonly sanitizedArgs: unknown[];
    readonly paramVals: unknown[];
    readonly populatedParams: boolean[];
    readonly fieldVals: unknown[];
    readonly populatedFields: boolean[];
    readonly evalEnv: unknown[];
  } => {
    const sanitizedArgs = [...args];
    const paramVals = new Array<unknown>(enumDef.params.length).fill(ERASED_PROOF);
    const populatedParams = new Array<boolean>(enumDef.params.length).fill(false);
    for (let uIdx = 0; uIdx < promotedUniformParams.length; uIdx++) {
      const pi = promotedUniformParams[uIdx]!.paramIdx;
      paramVals[pi] = sanitizedArgs[uIdx];
      populatedParams[pi] = true;
    }

    const fieldVals = new Array<unknown>(variant.fields.length).fill(ERASED_PROOF);
    const populatedFields = new Array<boolean>(variant.fields.length).fill(false);
    for (let aIdx = 0; aIdx < runtimeFieldIndices.length; aIdx++) {
      const fi = runtimeFieldIndices[aIdx]!;
      fieldVals[fi] = sanitizedArgs[promotedUniformParams.length + aIdx];
      populatedFields[fi] = true;
    }

    // Pre-sanitize explicit enum fields so their attached indices are freshly recomputed before recovery
    for (let fj = 0; fj < variant.fields.length; fj++) {
      const ef = variant.fields[fj]!;
      if (ef.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
      if (fieldDomVals[fj]!.tag === "VEnumType") {
        const pre = sanitizeAndValidateHostValue(
          fieldVals[fj],
          fieldDomVals[fj]!,
          [...paramVals, ...fieldVals.slice(0, fj)],
          enumDef.params.length + fj,
          enumGlobals,
          enumDefs,
        );
        if (!pre.ok) {
          return { ok: false, reason: pre.reason, sanitizedArgs, paramVals, populatedParams, fieldVals, populatedFields, evalEnv: [] };
        }
        fieldVals[fj] = pre.value;
      }
    }

    // Recover uniform value params that are recoverable from explicit fields
    for (const uParam of uniformValueParams) {
      if (!uParam.isRecoverableFromFields || populatedParams[uParam.paramIdx]) continue;
      for (let fj = 0; fj < variant.fields.length; fj++) {
        const ef = variant.fields[fj]!;
        if (ef.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
        const unwrapped = unwrapVerifiedEnumTypeArgs(ef.ty, enumGlobals, enumDefs, fieldSymEnvs[fj]);
        if (!unwrapped) continue;
        const tArgs = getAttachedTypeArgs(fieldVals[fj]);
        if (!tArgs) continue;
        const targetIdx = enumDef.params.length + fj - 1 - uParam.paramIdx;
        for (let ai = 0; ai < unwrapped.typeArgs.length && ai < tArgs.length; ai++) {
          const m = extractMatchedVarPattern(unwrapped.typeArgs[ai]!, tArgs[ai], targetIdx);
          if (m.found) {
            if (m.underflow) {
              return { ok: false, reason: `Invalid negative recovered parameter for '${ctorName}'`, sanitizedArgs, paramVals, populatedParams, fieldVals, populatedFields, evalEnv: [] };
            }
            if (m.found && !m.underflow) {
              paramVals[uParam.paramIdx] = m.value;
              populatedParams[uParam.paramIdx] = true;
              break;
            }
          }
        }
        if (populatedParams[uParam.paramIdx]) break;
      }
    }

    // Recover implicit variant fields (e.g. {m: Nat} from tail: Vec(T, m))
    for (let fi = 0; fi < variant.fields.length; fi++) {
      const cls = fieldCls[fi]!;
      if (!cls.isRecoverableImplicitData || populatedFields[fi]) continue;
      for (let fj = fi + 1; fj < variant.fields.length; fj++) {
        const ef = variant.fields[fj]!;
        if (ef.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
        const unwrapped = unwrapVerifiedEnumTypeArgs(ef.ty, enumGlobals, enumDefs, fieldSymEnvs[fj]);
        if (!unwrapped) continue;
        const tArgs = getAttachedTypeArgs(fieldVals[fj]);
        if (!tArgs) continue;
        const targetIdx = fj - fi - 1;
        for (let ai = 0; ai < unwrapped.typeArgs.length && ai < tArgs.length; ai++) {
          const m = extractMatchedVarPattern(unwrapped.typeArgs[ai]!, tArgs[ai], targetIdx);
          if (m.found) {
            if (m.underflow) {
              return { ok: false, reason: `Invalid negative recovered index for '${ctorName}'`, sanitizedArgs, paramVals, populatedParams, fieldVals, populatedFields, evalEnv: [] };
            }
            if (m.found && !m.underflow) {
              fieldVals[fi] = m.value;
              populatedFields[fi] = true;
              break;
            }
          }
        }
        if (populatedFields[fi]) break;
      }
    }

    const evalEnv = [...paramVals, ...fieldVals];

    // Validate uniform value parameters
    for (let uIdx = 0; uIdx < uniformValueParams.length; uIdx++) {
      const u = uniformValueParams[uIdx]!;
      if (!populatedParams[u.paramIdx]) continue;
      const vRes = sanitizeAndValidateHostValue(
        paramVals[u.paramIdx],
        paramDomVals[u.paramIdx]!,
        evalEnv.slice(0, u.paramIdx),
        u.paramIdx,
        enumGlobals,
        enumDefs,
      );
      if (!vRes.ok) {
        return { ok: false, reason: vRes.reason, sanitizedArgs, paramVals, populatedParams, fieldVals, populatedFields, evalEnv };
      }
      paramVals[u.paramIdx] = vRes.value;
      evalEnv[u.paramIdx] = vRes.value;
      const promPos = promotedUniformParams.findIndex((p) => p.paramIdx === u.paramIdx);
      if (promPos >= 0) {
        sanitizedArgs[promPos] = vRes.value;
      }
    }

    // Validate ALL populated variant fields (including recovered implicits AND shared index consistency across all fields!)
    const fieldNbeEnv: Value[] = enumDef.params.map((p, pi) =>
      populatedParams[pi] && paramVals[pi] !== ERASED_PROOF
        ? runtimeValueToNbe(paramVals[pi], paramDomVals[pi]!, enumGlobals, enumDefs) ??
          makeNeutralVar(pi, p.name, paramDomVals[pi]!)
        : makeNeutralVar(pi, p.name, paramDomVals[pi]!),
    );
    for (let fi = 0; fi < variant.fields.length; fi++) {
      const vf = variant.fields[fi]!;
      if (!populatedFields[fi] || fieldCls[fi]!.isTypeOrPropErased) {
        fieldNbeEnv.push(makeNeutralVar(fieldNbeEnv.length, vf.name, fieldDomVals[fi]!));
        continue;
      }
      let domVal: Value;
      try {
        domVal = evalCore(fieldNbeEnv, enumGlobals, vf.ty);
      } catch {
        domVal = fieldDomVals[fi]!;
      }
      if (domVal.tag !== "VNeutral") {
        const vRes = sanitizeAndValidateHostValue(
          fieldVals[fi],
          domVal,
          evalEnv.slice(0, enumDef.params.length + fi),
          enumDef.params.length + fi,
          enumGlobals,
          enumDefs,
        );
        if (!vRes.ok) {
          return { ok: false, reason: vRes.reason, sanitizedArgs, paramVals, populatedParams, fieldVals, populatedFields, evalEnv };
        }
        fieldVals[fi] = vRes.value;
        evalEnv[enumDef.params.length + fi] = vRes.value;
        const rtPos = runtimeFieldIndices.indexOf(fi);
        if (rtPos >= 0) {
          sanitizedArgs[promotedUniformParams.length + rtPos] = vRes.value;
        }
      }
      const fieldNbe = runtimeValueToNbe(fieldVals[fi], domVal, enumGlobals, enumDefs);
      fieldNbeEnv.push(fieldNbe ?? makeNeutralVar(fieldNbeEnv.length, vf.name, domVal));
    }

    return { ok: true, sanitizedArgs, paramVals, populatedParams, fieldVals, populatedFields, evalEnv };
  };

  const makeObjFromPrepared = (
    prepared: ReturnType<typeof prepareVariantEval>,
  ): Record<string, unknown> => {
    const obj: Record<string, unknown> = {};
    setOwnDataProp(obj, "tag", variant.name);
    const implicitVals = new Map<number, unknown>();
    let hadErasedType = false;
    for (let fi = 0; fi < variant.fields.length; fi++) {
      const f = variant.fields[fi]!;
      const cls = fieldCls[fi]!;
      if (cls.isTypeOrPropErased) {
        if (!cls.isProp) {
          hadErasedType = true;
        }
        continue;
      }
      if (f.implicit) {
        if (prepared.populatedFields[fi]) {
          implicitVals.set(fi, prepared.fieldVals[fi]);
        }
      } else {
        setOwnDataProp(obj, enumFieldPropKey(f.name), prepared.fieldVals[fi]);
      }
    }
    attachImplicitFields(obj, implicitVals);
    if (hadErasedType) {
      markHasErasedType(obj);
    }

    if (needsTypeArgs) {
      const unrecoveredLevels = new Set<number>();
      for (let pi = 0; pi < enumDef.params.length; pi++) {
        if (!prepared.populatedParams[pi]) {
          unrecoveredLevels.add(pi);
        }
      }
      for (let fi = 0; fi < variant.fields.length; fi++) {
        if (!prepared.populatedFields[fi] && !fieldCls[fi]!.isTypeOrPropErased) {
          unrecoveredLevels.add(enumDef.params.length + fi);
        }
      }
      const paramSlots = enumDef.params.map((_, pi) => {
        if (!prepared.populatedParams[pi]) return undefined;
        const pv = prepared.paramVals[pi];
        return pv === ERASED_PROOF ? undefined : pv;
      });
      const idxVals = (variant.returnIndices ?? []).map((ic) => {
        if (mentionsUnrecoveredSlot(ic, unrecoveredLevels, prepared.evalEnv.length)) {
          return undefined;
        }
        const iv = evalRuntime(ic, prepared.evalEnv, enumGlobals, enumDefs);
        return iv === ERASED_PROOF ? undefined : iv;
      });
      attachTypeArgs(obj, [...paramSlots, ...idxVals]);
    }
    return Object.freeze(obj);
  };

  if (propSpecs.length === 0) {
    if (totalRuntimeArity === 0) {
      const prep = prepareVariantEval([]);
      return makeObjFromPrepared(prep);
    }
    return markUncurriedArity((...rawArgs: unknown[]) => {
      const args = normalizeCtorArgs(rawArgs);
      const prep = prepareVariantEval(args);
      if (!prep.ok) {
        throw new Error(`[Owl Runtime Guard] ${prep.reason ?? `Invalid argument to '${ctorName}'`}`);
      }
      return makeObjFromPrepared(prep);
    }, totalRuntimeArity);
  }

  // Proof-carrying variant constructor (e.g. `Void.Bad(p: false)` or `Nonzero.Mk(n: Nat, p: n > 0n)`)
  const checkCtor = (...rawDataArgs: unknown[]): object | null => {
    const dataArgs = normalizeCtorArgs(rawDataArgs);
    const prep = prepareVariantEval(dataArgs);
    if (!prep.ok) return null;
    for (const spec of propSpecs) {
      const sliceLen = enumDef.params.length + spec.fieldIdx;
      const ok = evalPropPredicate(spec.normTerm, spec.eqDomainVal, prep.evalEnv.slice(0, sliceLen), enumGlobals, enumDefs);
      if (!ok) return null;
    }
    return mintProofToken(ctorKey, prep.sanitizedArgs);
  };

  const mainCtor = (...allArgs: unknown[]): Record<string, unknown> => {
    const dataCount = totalRuntimeArity;
    const dataArgs = normalizeCtorArgs(allArgs.slice(0, dataCount));
    const prfToken = allArgs[dataCount];
    const prep = prepareVariantEval(dataArgs);
    if (!prep.ok) {
      throw new Error(`[Owl Runtime Guard] ${prep.reason ?? `Precondition failed for '${ctorName}'`}`);
    }
    if (!isValidProofToken(prfToken, ctorKey, prep.sanitizedArgs)) {
      throw new Error(
        `[Owl Runtime Guard] Invalid or missing proof token for '${ctorName}'. Call '${ctorName}.check(...)' or '${ctorName}.try(...)' first.`,
      );
    }
    for (const spec of propSpecs) {
      const sliceLen = enumDef.params.length + spec.fieldIdx;
      if (!evalPropPredicate(spec.normTerm, spec.eqDomainVal, prep.evalEnv.slice(0, sliceLen), enumGlobals, enumDefs)) {
        throw new Error(`[Owl Runtime Guard] Precondition failed for '${ctorName}' at call time.`);
      }
    }
    return makeObjFromPrepared(prep);
  };

  const tryCtor = (...rawDataArgs: unknown[]): Record<string, unknown> | null => {
    const dataArgs = normalizeCtorArgs(rawDataArgs);
    const prep = prepareVariantEval(dataArgs);
    if (!prep.ok) return null;
    for (const spec of propSpecs) {
      const sliceLen = enumDef.params.length + spec.fieldIdx;
      const ok = evalPropPredicate(spec.normTerm, spec.eqDomainVal, prep.evalEnv.slice(0, sliceLen), enumGlobals, enumDefs);
      if (!ok) return null;
    }
    const tok = mintProofToken(ctorKey, prep.sanitizedArgs);
    return mainCtor(...prep.sanitizedArgs, tok);
  };

  markUncurriedArity(mainCtor, totalRuntimeArity + 1);
  markUncurriedArity(checkCtor, totalRuntimeArity);
  markUncurriedArity(tryCtor, totalRuntimeArity);
  return Object.assign(mainCtor, { check: checkCtor, try: tryCtor });
}

export function compileCheckedProgram(program: CheckedProgram): Record<string, unknown> {
  const exportsObj: Record<string, unknown> = {};

  for (const name of program.declOrder) {
    const entry = program.globals.get(name);
    if (!entry) continue;

    if (entry.tag === "Fn") {
      setOwnDataProp(exportsObj, name, buildRuntimeFn(entry, program.globals, program.enumDefs));
    } else if (entry.tag === "Enum") {
      if (isPropEnumDef(entry)) {
        continue;
      }
      const enumNamespace: Record<string, unknown> = {};
      for (const variant of entry.variants) {
        setOwnDataProp(
          enumNamespace,
          variant.name,
          buildRuntimeEnumVariantCtor(
            entry,
            variant,
            program.globals,
            program.enumDefs,
          ),
        );
      }
      setOwnDataProp(exportsObj, name, Object.freeze(enumNamespace));
    }
  }

  return exportsObj;
}
