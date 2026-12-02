// Zero-codegen TypeScript 7 template-literal signature extractor for `hoo(...)`.
// Uses chunk/line/brace-jumping recursion so recursion depth scales with declaration
// and field counts rather than character length.

declare const __owlProofBrand: unique symbol;

export interface OwlProof<FnName extends string> {
  readonly [__owlProofBrand]: FnName;
}

// ============================================================================
// 1. Whitespace & Comment Stripping (chunk-based, shallow recursion)
// ============================================================================

type TrimLeft<S extends string> =
  S extends `        ${infer R}` ? TrimLeft<R> :
  S extends `    ${infer R}` ? TrimLeft<R> :
  S extends `  ${infer R}` ? TrimLeft<R> :
  S extends ` ${infer R}` ? TrimLeft<R> :
  S extends `\n${infer R}` ? TrimLeft<R> :
  S extends `\r${infer R}` ? TrimLeft<R> :
  S extends `\t${infer R}` ? TrimLeft<R> :
  S;

type TrimRight<S extends string> =
  S extends `${infer R}        ` ? TrimRight<R> :
  S extends `${infer R}    ` ? TrimRight<R> :
  S extends `${infer R}  ` ? TrimRight<R> :
  S extends `${infer R} ` ? TrimRight<R> :
  S extends `${infer R}\n` ? TrimRight<R> :
  S extends `${infer R}\r` ? TrimRight<R> :
  S extends `${infer R}\t` ? TrimRight<R> :
  S;

type Trim<S extends string> = TrimLeft<TrimRight<S>>;

type StripLineComments<S extends string, Acc extends string = ""> =
  S extends `${infer H}//${string}\n${infer T}`
    ? StripLineComments<T, `${Acc}${H}\n`>
    : S extends `${infer H}//${string}`
      ? `${Acc}${H}`
      : `${Acc}${S}`;

type StripBlockComments<S extends string, Acc extends string = ""> =
  S extends `${infer H}/*${string}*/${infer T}`
    ? StripBlockComments<T, `${Acc}${H} `>
    : `${Acc}${S}`;

type ReplaceChar<
  S extends string,
  From extends string,
  To extends string,
  Acc extends string = "",
> = S extends `${infer H}${From}${infer T}`
  ? ReplaceChar<T, From, To, `${Acc}${H}${To}`>
  : `${Acc}${S}`;

type CleanCode<S extends string> = Trim<
  ReplaceChar<
    ReplaceChar<
      ReplaceChar<StripBlockComments<StripLineComments<S>>, "\r\n", " ">,
      "\n",
      " "
    >,
    "\t",
    " "
  >
>;

// ============================================================================
// 2. Balanced Brace & Paren Skippers (recurse only per `{`/`}` or `(`/`)`)
// ============================================================================

type SkipBraceBlock<
  S extends string,
  Acc extends string = "",
  Depth extends readonly unknown[] = [unknown],
> = Depth extends []
  ? [Acc, S]
  : S extends `${infer Before}{${infer After}`
    ? Before extends `${infer BeforeClose}}${infer AfterClose}`
      ? Depth extends [unknown, ...infer Rest]
        ? Rest extends []
          ? [`${Acc}${BeforeClose}`, `${AfterClose}{${After}`]
          : SkipBraceBlock<`${AfterClose}{${After}`, `${Acc}${BeforeClose}}`, Rest>
        : never
      : SkipBraceBlock<After, `${Acc}${Before}{`, [...Depth, unknown]>
    : S extends `${infer BeforeClose}}${infer AfterClose}`
      ? Depth extends [unknown, ...infer Rest]
        ? Rest extends []
          ? [`${Acc}${BeforeClose}`, AfterClose]
          : SkipBraceBlock<AfterClose, `${Acc}${BeforeClose}}`, Rest>
        : never
      : [Acc, ""];

type TakeParenBlock<
  S extends string,
  Acc extends string = "",
  Depth extends readonly unknown[] = [unknown],
> = Depth extends []
  ? [Acc, S]
  : S extends `${infer Before}(${infer After}`
    ? Before extends `${infer BeforeClose})${infer AfterClose}`
      ? Depth extends [unknown, ...infer Rest]
        ? Rest extends []
          ? [`${Acc}${BeforeClose}`, `${AfterClose}(${After}`]
          : TakeParenBlock<`${AfterClose}(${After}`, `${Acc}${BeforeClose})`, Rest>
        : never
      : TakeParenBlock<After, `${Acc}${Before}(`, [...Depth, unknown]>
    : S extends `${infer BeforeClose})${infer AfterClose}`
      ? Depth extends [unknown, ...infer Rest]
        ? Rest extends []
          ? [`${Acc}${BeforeClose}`, AfterClose]
          : TakeParenBlock<AfterClose, `${Acc}${BeforeClose})`, Rest>
        : never
      : [Acc, ""];

// Split on top-level commas (outside nested (...), {...}) using earliest-delimiter matching
type HasAnyDelim<S extends string, Exclude extends string = never> =
  S extends `${string}${Exclude extends "(" ? never : "("}${string}` ? true :
  S extends `${string}${Exclude extends ")" ? never : ")"}${string}` ? true :
  S extends `${string}${Exclude extends "{" ? never : "{"}${string}` ? true :
  S extends `${string}${Exclude extends "}" ? never : "}"}${string}` ? true :
  S extends `${string}${Exclude extends "," ? never : ","}${string}` ? true :
  false;

type SplitTopCommas<
  S extends string,
  Cur extends string = "",
  Parens extends readonly unknown[] = [],
  Braces extends readonly unknown[] = [],
  Acc extends ReadonlyArray<string> = [],
> = Trim<S> extends ""
  ? Trim<Cur> extends ""
    ? Acc
    : [...Acc, Trim<Cur>]
  : S extends `${infer H},${infer T}`
    ? HasAnyDelim<H, ","> extends false
      ? Parens extends []
        ? Braces extends []
          ? SplitTopCommas<T, "", [], [], Trim<`${Cur}${H}`> extends "" ? Acc : [...Acc, Trim<`${Cur}${H}`>]>
          : SplitTopCommas<T, `${Cur}${H},`, Parens, Braces, Acc>
        : SplitTopCommas<T, `${Cur}${H},`, Parens, Braces, Acc>
      : SplitNextDelim<S, Cur, Parens, Braces, Acc>
    : SplitNextDelim<S, Cur, Parens, Braces, Acc>;

type SplitNextDelim<
  S extends string,
  Cur extends string,
  Parens extends readonly unknown[],
  Braces extends readonly unknown[],
  Acc extends ReadonlyArray<string>,
> = S extends `${infer H}(${infer T}`
  ? HasAnyDelim<H, "("> extends false
    ? SplitTopCommas<T, `${Cur}${H}(`, [...Parens, unknown], Braces, Acc>
    : SplitAfterLParen<S, Cur, Parens, Braces, Acc>
  : SplitAfterLParen<S, Cur, Parens, Braces, Acc>;

type SplitAfterLParen<
  S extends string,
  Cur extends string,
  Parens extends readonly unknown[],
  Braces extends readonly unknown[],
  Acc extends ReadonlyArray<string>,
> = S extends `${infer H})${infer T}`
  ? HasAnyDelim<H, ")"> extends false
    ? Parens extends [unknown, ...infer Rest]
      ? SplitTopCommas<T, `${Cur}${H})`, Rest, Braces, Acc>
      : SplitTopCommas<T, `${Cur}${H})`, [], Braces, Acc>
    : SplitAfterRParen<S, Cur, Parens, Braces, Acc>
  : SplitAfterRParen<S, Cur, Parens, Braces, Acc>;

type SplitAfterRParen<
  S extends string,
  Cur extends string,
  Parens extends readonly unknown[],
  Braces extends readonly unknown[],
  Acc extends ReadonlyArray<string>,
> = S extends `${infer H}{${infer T}`
  ? HasAnyDelim<H, "{"> extends false
    ? SplitTopCommas<T, `${Cur}${H}{`, Parens, [...Braces, unknown], Acc>
    : SplitAfterLBrace<S, Cur, Parens, Braces, Acc>
  : SplitAfterLBrace<S, Cur, Parens, Braces, Acc>;

type SplitAfterLBrace<
  S extends string,
  Cur extends string,
  Parens extends readonly unknown[],
  Braces extends readonly unknown[],
  Acc extends ReadonlyArray<string>,
> = S extends `${infer H}}${infer T}`
  ? HasAnyDelim<H, "}"> extends false
    ? Braces extends [unknown, ...infer Rest]
      ? SplitTopCommas<T, `${Cur}${H}}`, Parens, Rest, Acc>
      : SplitTopCommas<T, `${Cur}${H}}`, Parens, [], Acc>
    : Trim<`${Cur}${S}`> extends ""
      ? Acc
      : [...Acc, Trim<`${Cur}${S}`>]
  : Trim<`${Cur}${S}`> extends ""
    ? Acc
    : [...Acc, Trim<`${Cur}${S}`>];

// ============================================================================
// 3. Owl Type Resolution -> TypeScript Types
// ============================================================================

type ResolveRecordFields<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
> = {
  readonly [Item in Fields[number] as Item extends `${infer K}:${string}` ? Trim<K> : never]:
    Item extends `${string}:${infer V}` ? ResolveType<Trim<V>, TMap> : never;
};

type ResolveArrow<
  S extends string,
  TMap extends Record<string, unknown>,
> = S extends `(${infer ArgsStr}) -> ${infer RetStr}`
  ? (...args: ResolveParamTypesList<SplitTopCommas<ArgsStr>, TMap>) => ResolveType<Trim<RetStr>, TMap>
  : S extends `${infer Dom} -> ${infer Cod}`
    ? (arg: ResolveType<Trim<Dom>, TMap>) => ResolveType<Trim<Cod>, TMap>
    : unknown;

type ResolveParamTypesList<
  Items extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
> = Items extends readonly [infer Head extends string, ...infer Tail extends ReadonlyArray<string>]
  ? Head extends `${string}:${infer TyStr}`
    ? [ResolveType<Trim<TyStr>, TMap>, ...ResolveParamTypesList<Tail, TMap>]
    : [ResolveType<Trim<Head>, TMap>, ...ResolveParamTypesList<Tail, TMap>]
  : [];

type ResolveType<
  Raw extends string,
  TMap extends Record<string, unknown>,
> = Trim<Raw> extends infer T extends string
  ? T extends "Nat" | "Int" ? bigint
  : T extends "Bool" ? boolean
  : T extends "String" ? string
  : T extends "Unit" ? void
  : T extends "Prop" | "Type" | `Type(${string})` ? unknown
  : T extends keyof TMap ? TMap[T]
  : T extends `{${infer Inner}}` ? ResolveRecordFields<SplitTopCommas<Inner>, TMap>
  : T extends `${string}->${string}` ? ResolveArrow<T, TMap>
  : unknown
  : unknown;

// ============================================================================
// 4. Enum Parsing -> Union Type + Runtime Constructor Namespace
// ============================================================================

type ParseVariantFields<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
> = {
  readonly [Item in Fields[number] as Item extends `${infer K}:${string}` ? Trim<K> : "value"]:
    Item extends `${string}:${infer V}` ? ResolveType<Trim<V>, TMap> : ResolveType<Trim<Item>, TMap>;
};

type VariantUnionMember<
  VStr extends string,
  TMap extends Record<string, unknown>,
> = Trim<VStr> extends `${infer VName}(${infer FStr})`
  ? { readonly tag: Trim<VName> } & ParseVariantFields<SplitTopCommas<FStr>, TMap>
  : { readonly tag: Trim<VStr> };

type EnumUnion<
  Variants extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
> = Variants extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? VariantUnionMember<H, TMap> | EnumUnion<T, TMap>
  : never;

type VariantCtorArgs<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
> = Fields extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? H extends `${infer _K}:${infer V}`
    ? [ResolveType<Trim<V>, TMap>, ...VariantCtorArgs<T, TMap>]
    : [ResolveType<Trim<H>, TMap>, ...VariantCtorArgs<T, TMap>]
  : [];

type EnumCtorNamespace<
  Variants extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
> = {
  readonly [VStr in Variants[number] as Trim<VStr> extends `${infer VName}(${string})`
    ? Trim<VName>
    : Trim<VStr>]: Trim<VStr> extends `${infer VName}(${infer FStr})`
    ? (...args: VariantCtorArgs<SplitTopCommas<FStr>, TMap>) => VariantUnionMember<VStr, TMap>
    : { readonly tag: Trim<VStr> };
};

// ============================================================================
// 5. Function Signature Extraction (Data Params vs Type Params vs Proof Params)
// ============================================================================

type IsTypeUniverse<T extends string> =
  Trim<T> extends "Type" | "Prop" | `Type(${string})` ? true : false;

type StripArrows<T extends string> = ReplaceChar<T, "->", " ">;

type HasInequalityOrLogic<T extends string> =
  T extends `${string}<=${string}` ? true :
  T extends `${string}>=${string}` ? true :
  T extends `${string}==${string}` ? true :
  T extends `${string}!=${string}` ? true :
  T extends `${string}&&${string}` ? true :
  T extends `${string}||${string}` ? true :
  T extends `!${string}` ? true :
  StripArrows<T> extends `${string}<${string}` ? true :
  StripArrows<T> extends `${string}>${string}` ? true :
  false;

type IsProofAnnotation<T extends string> =
  HasInequalityOrLogic<T> extends true
    ? true
    : T extends `${string}->${string}`
      ? false
      : Trim<T> extends `${infer Head}(${string})`
        ? Trim<Head> extends ""
          ? false
          : true
        : false;

type ClassifyParams<
  Items extends ReadonlyArray<string>,
  TypeParamNames extends ReadonlyArray<string> = [],
  DataParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }> = [],
  HasProof extends boolean = false,
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? H extends `${infer PName}:${infer PTy}`
    ? IsTypeUniverse<Trim<PTy>> extends true
      ? ClassifyParams<T, [...TypeParamNames, Trim<PName>], DataParams, HasProof>
      : IsProofAnnotation<Trim<PTy>> extends true
        ? ClassifyParams<T, TypeParamNames, DataParams, true>
        : ClassifyParams<T, TypeParamNames, [...DataParams, { readonly name: Trim<PName>; readonly ty: Trim<PTy> }], HasProof>
    : ClassifyParams<T, TypeParamNames, DataParams, HasProof>
  : {
      readonly typeParams: TypeParamNames;
      readonly dataParams: DataParams;
      readonly hasProof: HasProof;
    };

type BuildDataTuple<
  Params extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TMap extends Record<string, unknown>,
> = Params extends readonly [
  infer H extends { readonly name: string; readonly ty: string },
  ...infer T extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
]
  ? [ResolveType<H["ty"], TMap>, ...BuildDataTuple<T, TMap>]
  : [];

type BuildFnExport<
  FnName extends string,
  Classified extends {
    readonly typeParams: ReadonlyArray<string>;
    readonly dataParams: ReadonlyArray<{ readonly name: string; readonly ty: string }>;
    readonly hasProof: boolean;
  },
  RetStr extends string,
  TMap extends Record<string, unknown>,
> = Classified["typeParams"] extends readonly [infer TP0 extends string]
  ? <T0>(
      ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0> & Record<TP0, T0>>
    ) => ResolveType<RetStr, Omit<TMap, TP0> & Record<TP0, T0>>
  : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string]
    ? <T0, T1>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>>
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>>
    : Classified["hasProof"] extends true
      ? ((
          ...args: [...BuildDataTuple<Classified["dataParams"], TMap>, prf: OwlProof<FnName>]
        ) => ResolveType<RetStr, TMap>) & {
          readonly check: (...args: BuildDataTuple<Classified["dataParams"], TMap>) => OwlProof<FnName> | null;
          readonly try: (...args: BuildDataTuple<Classified["dataParams"], TMap>) => ResolveType<RetStr, TMap> | null;
        }
      : (...args: BuildDataTuple<Classified["dataParams"], TMap>) => ResolveType<RetStr, TMap>;

// ============================================================================
// 6. Top-Level Declaration Scanner
// ============================================================================

type SkipLeadingSemis<S extends string> =
  Trim<S> extends `;${infer R}` ? SkipLeadingSemis<R> : Trim<S>;

type ExtractReturnType<S extends string> =
  S extends `${infer Ret}{${infer After}`
    ? [Trim<Ret>, After]
    : never;

type ParseDecls<
  S extends string,
  TMap extends Record<string, unknown> = {},
  Exports extends Record<string, unknown> = {},
> = SkipLeadingSemis<S> extends infer C extends string
  ? C extends ""
    ? Exports & { readonly $types: TMap }
    : C extends `type ${infer Name} = {${infer After}`
      ? SkipBraceBlock<After> extends [infer FieldsStr extends string, infer Rest extends string]
        ? ParseDecls<
            Rest,
            TMap & Record<Trim<Name>, ResolveRecordFields<SplitTopCommas<FieldsStr>, TMap>>,
            Exports
          >
        : Exports & { readonly $types: TMap }
      : C extends `enum ${infer Name} {${infer After}`
        ? SkipBraceBlock<After> extends [infer VariantsStr extends string, infer Rest extends string]
          ? ParseDecls<
              Rest,
              TMap & Record<Trim<Name>, EnumUnion<SplitTopCommas<VariantsStr>, TMap>>,
              Exports & Record<Trim<Name>, EnumCtorNamespace<SplitTopCommas<VariantsStr>, TMap>>
            >
          : Exports & { readonly $types: TMap }
        : C extends `fn ${infer Name}(${infer AfterLParen}`
          ? TakeParenBlock<AfterLParen> extends [infer ParamsStr extends string, infer AfterRParen extends string]
            ? Trim<AfterRParen> extends `-> ${infer AfterArrow}`
              ? ExtractReturnType<AfterArrow> extends [infer RetStr extends string, infer AfterBodyOpen extends string]
                ? SkipBraceBlock<AfterBodyOpen> extends [string, infer Rest extends string]
                  ? ParseDecls<
                      Rest,
                      TMap,
                      Exports &
                        Record<
                          Trim<Name>,
                          BuildFnExport<
                            Trim<Name>,
                            ClassifyParams<SplitTopCommas<ParamsStr>>,
                            RetStr,
                            TMap
                          >
                        >
                    >
                  : Exports & { readonly $types: TMap }
                : Exports & { readonly $types: TMap }
              : Exports & { readonly $types: TMap }
            : Exports & { readonly $types: TMap }
          : C extends `law ${string}{${infer After}`
            ? SkipBraceBlock<After> extends [string, infer Rest extends string]
              ? Trim<Rest> extends `{${infer AfterProof}`
                ? SkipBraceBlock<AfterProof> extends [string, infer Rest2 extends string]
                  ? ParseDecls<Rest2, TMap, Exports>
                  : Exports & { readonly $types: TMap }
                : ParseDecls<Rest, TMap, Exports>
              : Exports & { readonly $types: TMap }
            : Exports & { readonly $types: TMap }
  : Exports & { readonly $types: TMap };

export type HooModule<Code extends string> = ParseDecls<CleanCode<Code>>;

export type InferTypes<Mod extends { readonly $types: unknown }> = Mod["$types"];
