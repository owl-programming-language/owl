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

type StripUnivAnnotations<S extends string, Acc extends string = ""> =
  S extends `${infer H}@{${string}}${infer T}`
    ? StripUnivAnnotations<T, `${Acc}${H}`>
    : `${Acc}${S}`;

type CleanCode<S extends string> = Trim<
  StripUnivAnnotations<
    ReplaceChar<
      ReplaceChar<
        ReplaceChar<StripBlockComments<StripLineComments<S>>, "\r\n", " ">,
        "\n",
        " "
      >,
      "\t",
      " "
    >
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

type LookupDepTypes<
  Deps extends Record<string, unknown>,
  ModName extends string,
> = ModName extends keyof Deps
  ? Deps[ModName] extends { readonly $types: infer T }
    ? T
    : {}
  : {};

type LookupDepType<
  Deps extends Record<string, unknown>,
  ModName extends string,
  TypeName extends string,
> = LookupDepTypes<Deps, ModName> extends infer DT
  ? TypeName extends keyof DT
    ? DT[TypeName]
    : unknown
  : unknown;

type ResolveUseItemRecord<
  Items extends ReadonlyArray<string>,
  DepT,
  Acc extends Record<string, unknown> = {},
> = Items extends readonly [infer Head extends string, ...infer Tail extends ReadonlyArray<string>]
  ? Trim<Head> extends `${infer Orig} as ${infer Alias}`
    ? Trim<Orig> extends keyof DepT
      ? ResolveUseItemRecord<Tail, DepT, Acc & Record<Trim<Alias>, DepT[Trim<Orig>]>>
      : ResolveUseItemRecord<Tail, DepT, Acc>
    : Trim<Head> extends keyof DepT
      ? ResolveUseItemRecord<Tail, DepT, Acc & Record<Trim<Head>, DepT[Trim<Head>]>>
      : ResolveUseItemRecord<Tail, DepT, Acc>
  : Acc;

type TakeLeadingIdent<S extends string> =
  Trim<S> extends `${infer Id};${infer Rest}` ? [Trim<Id>, Rest] :
  Trim<S> extends `${infer Id} ${infer Rest}` ? [Trim<Id>, Rest] :
  [Trim<S>, ""];

// ============================================================================
// 3. Owl Type Resolution -> TypeScript Types
// ============================================================================

type HasNoIdentBreak<S extends string> =
  S extends "" ? false :
  S extends `${string} ${string}` ? false :
  S extends `${string}(${string}` ? false :
  S extends `${string})${string}` ? false :
  S extends `${string}{${string}` ? false :
  S extends `${string}}${string}` ? false :
  S extends `${string}:${string}` ? false :
  S extends `${string};${string}` ? false :
  S extends `${string},${string}` ? false :
  true;

type UppercaseAscii =
  | "A" | "B" | "C" | "D" | "E" | "F" | "G" | "H" | "I" | "J" | "K" | "L" | "M"
  | "N" | "O" | "P" | "Q" | "R" | "S" | "T" | "U" | "V" | "W" | "X" | "Y" | "Z";

type LastDotSegment<S extends string> =
  S extends `${string}.${infer Rest}` ? LastDotSegment<Rest> : S;

type StartsWithUpper<S extends string> =
  S extends `${infer C}${string}` ? (C extends UppercaseAscii ? true : false) : false;

type IsParameterizedDataType<S extends string, GenNames extends string> =
  Trim<S> extends `${infer Head}(${string})`
    ? Trim<Head> extends GenNames
      ? true
      : StartsWithUpper<LastDotSegment<Trim<Head>>>
    : false;

type IsErasedFieldType<V extends string, GenNames extends string> =
  IsTypeUniverse<V> extends true ? true : IsProofAnnotation<V, GenNames>;

type ResolveRecordFields<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = {
  readonly [Item in Fields[number] as Item extends `${infer K}:${infer V}`
    ? IsErasedFieldType<Trim<V>, GenNames> extends true
      ? never
      : Trim<K>
    : never]:
    Item extends `${string}:${infer V}` ? ResolveType<Trim<V>, TMap, Deps, GenNames> : never;
};

type ResolveRefinementOrRecord<
  Inner extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
> = Trim<Inner> extends `${string},${string}`
  ? ResolveRecordFields<SplitTopCommas<Inner>, TMap, Deps, GenNames>
  : Trim<Inner> extends `${string}:${infer Rest}`
    ? Rest extends `${infer BaseTy}|${infer AfterPipe}`
      ? AfterPipe extends `|${string}`
        ? ResolveRecordFields<SplitTopCommas<Inner>, TMap, Deps, GenNames>
        : { readonly value: ResolveType<Trim<BaseTy>, TMap, Deps, GenNames> }
      : ResolveRecordFields<SplitTopCommas<Inner>, TMap, Deps, GenNames>
    : ResolveRecordFields<SplitTopCommas<Inner>, TMap, Deps, GenNames>;

type ResolveArrow<
  S extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = S extends `(${infer ArgsStr}) -> ${infer RetStr}`
  ? (...args: ResolveParamTypesList<SplitTopCommas<ArgsStr>, TMap, Deps, GenNames>) => ResolveType<Trim<RetStr>, TMap, Deps, GenNames>
  : S extends `${infer Dom} -> ${infer Cod}`
    ? (arg: ResolveType<Trim<Dom>, TMap, Deps, GenNames>) => ResolveType<Trim<Cod>, TMap, Deps, GenNames>
    : unknown;

type ResolveParamTypesList<
  Items extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = Items extends readonly [infer Head extends string, ...infer Tail extends ReadonlyArray<string>]
  ? Head extends `${string}:${infer TyStr}`
    ? [ResolveType<Trim<TyStr>, TMap, Deps, GenNames>, ...ResolveParamTypesList<Tail, TMap, Deps, GenNames>]
    : [ResolveType<Trim<Head>, TMap, Deps, GenNames>, ...ResolveParamTypesList<Tail, TMap, Deps, GenNames>]
  : [];

type ResolveType<
  Raw extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown> = {},
  GenNames extends string = never,
> = Trim<Raw> extends infer T extends string
  ? T extends "Nat" | "Int" ? bigint
  : T extends "Bool" ? boolean
  : T extends "String" ? string
  : T extends "Unit" ? void
  : T extends "Prop" | "Type" | `Type(${string})` | `Sort(${string})` ? unknown
  : T extends keyof TMap ? TMap[T]
  : T extends `{${infer Inner}}` ? ResolveRefinementOrRecord<Inner, TMap, Deps, GenNames>
  : T extends `${string}->${string}` ? ResolveArrow<T, TMap, Deps, GenNames>
  : IsParameterizedDataType<T, GenNames> extends true ? { readonly tag: string; readonly [k: string]: any }
  : T extends `${infer ModName}.${infer TypeName}` ? LookupDepType<Deps, Trim<ModName>, Trim<TypeName>>
  : unknown
  : unknown;

// ============================================================================
// 4. Enum Parsing -> Union Type + Runtime Constructor Namespace
// ============================================================================

type ParseVariantFields<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = {
  readonly [Item in Fields[number] as Item extends `${infer K}:${string}` ? Trim<K> : "value"]:
    Item extends `${string}:${infer V}` ? ResolveType<Trim<V>, TMap, Deps, GenNames> : ResolveType<Trim<Item>, TMap, Deps, GenNames>;
};

type VariantUnionMember<
  VStr extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = Trim<VStr> extends `${infer VName}(${infer FStr})`
  ? { readonly tag: Trim<VName> } & ParseVariantFields<SplitTopCommas<FStr>, TMap, Deps, GenNames>
  : { readonly tag: Trim<VStr> };

type EnumUnion<
  Variants extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = Variants extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? VariantUnionMember<H, TMap, Deps, GenNames> | EnumUnion<T, TMap, Deps, GenNames>
  : never;

type VariantCtorArgs<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = Fields extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? H extends `${infer _K}:${infer V}`
    ? [ResolveType<Trim<V>, TMap, Deps, GenNames>, ...VariantCtorArgs<T, TMap, Deps, GenNames>]
    : [ResolveType<Trim<H>, TMap, Deps, GenNames>, ...VariantCtorArgs<T, TMap, Deps, GenNames>]
  : [];

type EnumCtorNamespace<
  Variants extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = {
  readonly [VStr in Variants[number] as Trim<VStr> extends `${infer VName}(${string})`
    ? Trim<VName>
    : Trim<VStr>]: Trim<VStr> extends `${infer VName}(${infer FStr})`
    ? (...args: VariantCtorArgs<SplitTopCommas<FStr>, TMap, Deps, GenNames>) => VariantUnionMember<VStr, TMap, Deps, GenNames>
    : { readonly tag: Trim<VStr> };
};

// ============================================================================
// 5. Function Signature Extraction (Data Params vs Type Params vs Proof Params)
// ============================================================================

type IsTypeUniverse<T extends string> =
  Trim<T> extends "Type" | "Prop" | `Type(${string})` | `Sort(${string})` ? true : false;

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

type IsProofAnnotation<T extends string, GenNames extends string = never> =
  HasInequalityOrLogic<T> extends true
    ? true
    : T extends `${string}->${string}`
      ? false
      : Trim<T> extends `${infer Head}(${string})`
        ? Trim<Head> extends ""
          ? false
          : IsParameterizedDataType<T, GenNames> extends true
            ? false
            : true
        : false;

type ClassifyParams<
  Items extends ReadonlyArray<string>,
  GenNames extends string = never,
  TypeParamNames extends ReadonlyArray<string> = [],
  DataParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }> = [],
  HasProof extends boolean = false,
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? H extends `${infer PName}:${infer PTy}`
    ? IsTypeUniverse<Trim<PTy>> extends true
      ? ClassifyParams<T, GenNames, [...TypeParamNames, Trim<PName>], DataParams, HasProof>
      : IsProofAnnotation<Trim<PTy>, GenNames> extends true
        ? ClassifyParams<T, GenNames, TypeParamNames, DataParams, true>
        : ClassifyParams<T, GenNames, TypeParamNames, [...DataParams, { readonly name: Trim<PName>; readonly ty: Trim<PTy> }], HasProof>
    : ClassifyParams<T, GenNames, TypeParamNames, DataParams, HasProof>
  : {
      readonly typeParams: TypeParamNames;
      readonly dataParams: DataParams;
      readonly hasProof: HasProof;
    };

type BuildDataTuple<
  Params extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = Params extends readonly [
  infer H extends { readonly name: string; readonly ty: string },
  ...infer T extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
]
  ? [ResolveType<H["ty"], TMap, Deps, GenNames>, ...BuildDataTuple<T, TMap, Deps, GenNames>]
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
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
> = Classified["hasProof"] extends true
  ? Classified["typeParams"] extends readonly [infer TP0 extends string]
    ? (<T0>(
        ...args: [...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames>) & {
        readonly check: <T0>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames>
        ) => OwlProof<FnName> | null;
        readonly try: <T0>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames>
        ) => ResolveType<RetStr, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames> | null;
      }
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string]
      ? (<T0, T1>(
          ...args: [
            ...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames>,
            prf: OwlProof<FnName>,
          ]
        ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames>) & {
          readonly check: <T0, T1>(
            ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames>
          ) => OwlProof<FnName> | null;
          readonly try: <T0, T1>(
            ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames>
          ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames> | null;
        }
      : ((
          ...args: [...BuildDataTuple<Classified["dataParams"], TMap, Deps, GenNames>, prf: OwlProof<FnName>]
        ) => ResolveType<RetStr, TMap, Deps, GenNames>) & {
          readonly check: (...args: BuildDataTuple<Classified["dataParams"], TMap, Deps, GenNames>) => OwlProof<FnName> | null;
          readonly try: (...args: BuildDataTuple<Classified["dataParams"], TMap, Deps, GenNames>) => ResolveType<RetStr, TMap, Deps, GenNames> | null;
        }
  : Classified["typeParams"] extends readonly [infer TP0 extends string]
    ? <T0>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames>
      ) => ResolveType<RetStr, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames>
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string]
      ? <T0, T1>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames>
        ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames>
      : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string]
        ? <T0, T1, T2>(
            ...args: BuildDataTuple<
              Classified["dataParams"],
              Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>,
              Deps,
              GenNames
            >
          ) => ResolveType<
            RetStr,
            Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>,
            Deps,
            GenNames
          >
        : (...args: BuildDataTuple<Classified["dataParams"], TMap, Deps, GenNames>) => ResolveType<RetStr, TMap, Deps, GenNames>;

// ============================================================================
// 6. Top-Level Declaration Scanner
// ============================================================================

type SkipLeadingSemis<S extends string> =
  Trim<S> extends `;${infer R}` ? SkipLeadingSemis<R> : Trim<S>;

type ExtractReturnType<S extends string> =
  S extends `${infer Ret}{${infer After}`
    ? [Trim<Ret>, After]
    : never;

type ParseEnumLikeDecl<
  RawHeader extends string,
  AfterBrace extends string,
  Deps extends Record<string, unknown>,
  TMap extends Record<string, unknown>,
  Exports extends Record<string, unknown>,
  GenNames extends string,
> = Trim<RawHeader> extends `${infer Name}(${string}`
  ? HasNoIdentBreak<Trim<Name>> extends true
    ? SkipBraceBlock<AfterBrace> extends [string, infer Rest extends string]
      ? ParseDecls<Rest, Deps, TMap, Exports & Record<Trim<Name>, Record<string, any>>, GenNames | Trim<Name>>
      : Exports & { readonly $types: TMap }
    : Exports & { readonly $types: TMap }
  : (
      Trim<RawHeader> extends `${infer HPart}:${string}` ? Trim<HPart> : Trim<RawHeader>
    ) extends infer CleanHeader extends string
    ? HasNoIdentBreak<CleanHeader> extends true
      ? SkipBraceBlock<AfterBrace> extends [string, infer AfterFirstBrace extends string]
        ? Trim<AfterFirstBrace> extends `(${string}{${infer BodyAfterBrace}`
          ? SkipBraceBlock<BodyAfterBrace> extends [string, infer Rest extends string]
            ? ParseDecls<Rest, Deps, TMap, Exports & Record<CleanHeader, Record<string, any>>, GenNames | CleanHeader>
            : Exports & { readonly $types: TMap }
          : ParseDecls<
              AfterFirstBrace,
              Deps,
              TMap &
                Record<
                  CleanHeader,
                  EnumUnion<
                    SplitTopCommas<
                      SkipBraceBlock<AfterBrace> extends [infer VStr extends string, string] ? VStr : ""
                    >,
                    TMap,
                    Deps,
                    GenNames
                  >
                >,
              Exports &
                Record<
                  CleanHeader,
                  EnumCtorNamespace<
                    SplitTopCommas<
                      SkipBraceBlock<AfterBrace> extends [infer VStr extends string, string] ? VStr : ""
                    >,
                    TMap,
                    Deps,
                    GenNames
                  >
                >,
              GenNames
            >
        : Exports & { readonly $types: TMap }
      : Exports & { readonly $types: TMap }
    : Exports & { readonly $types: TMap };

type ExtractImplicitTypeParams<
  Items extends ReadonlyArray<string>,
  Acc extends ReadonlyArray<string> = [],
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? H extends `${infer PName}:${infer PTy}`
    ? IsTypeUniverse<Trim<PTy>> extends true
      ? ExtractImplicitTypeParams<T, [...Acc, Trim<PName>]>
      : ExtractImplicitTypeParams<T, Acc>
    : ExtractImplicitTypeParams<T, Acc>
  : Acc;

type ParseFnTail<
  FnName extends string,
  RawImplParams extends ReadonlyArray<string>,
  AfterLParen extends string,
  Deps extends Record<string, unknown>,
  TMap extends Record<string, unknown>,
  Exports extends Record<string, unknown>,
  GenNames extends string,
> = TakeParenBlock<AfterLParen> extends [infer ParamsStr extends string, infer AfterRParen extends string]
  ? Trim<AfterRParen> extends `-> ${infer AfterArrow}`
    ? ExtractReturnType<AfterArrow> extends [infer RetStr extends string, infer AfterBodyOpen extends string]
      ? SkipBraceBlock<AfterBodyOpen> extends [string, infer Rest extends string]
        ? ParseDecls<
            Rest,
            Deps,
            TMap,
            Exports &
              Record<
                FnName,
                BuildFnExport<
                  FnName,
                  ClassifyParams<
                    SplitTopCommas<ParamsStr>,
                    GenNames,
                    ExtractImplicitTypeParams<RawImplParams>
                  >,
                  RetStr,
                  TMap,
                  Deps,
                  GenNames
                >
              >,
            GenNames
          >
        : Exports & { readonly $types: TMap }
      : Exports & { readonly $types: TMap }
    : Exports & { readonly $types: TMap }
  : Exports & { readonly $types: TMap };

type ParseDecls<
  S extends string,
  Deps extends Record<string, unknown> = {},
  TMap extends Record<string, unknown> = {},
  Exports extends Record<string, unknown> = {},
  GenNames extends string = never,
> = SkipLeadingSemis<S> extends infer C extends string
  ? C extends ""
    ? Exports & { readonly $types: TMap }
    : C extends `import ${string}{${infer After}`
      ? SkipBraceBlock<After> extends [string, infer AfterClose extends string]
        ? Trim<AfterClose> extends `from "${string}"${infer Rest}`
          ? ParseDecls<Rest, Deps, TMap, Exports, GenNames>
          : Trim<AfterClose> extends `from '${string}'${infer Rest}`
            ? ParseDecls<Rest, Deps, TMap, Exports, GenNames>
            : Exports & { readonly $types: TMap }
        : Exports & { readonly $types: TMap }
    : C extends `use ${infer ModName}.${infer AfterDot}`
      ? Trim<AfterDot> extends `{${infer AfterBrace}`
        ? SkipBraceBlock<AfterBrace> extends [infer ItemsStr extends string, infer Rest extends string]
          ? ParseDecls<
              Rest,
              Deps,
              TMap & ResolveUseItemRecord<SplitTopCommas<ItemsStr>, LookupDepTypes<Deps, Trim<ModName>>>,
              Exports,
              GenNames
            >
          : Exports & { readonly $types: TMap }
        : TakeLeadingIdent<AfterDot> extends [infer Orig extends string, infer Rest1 extends string]
          ? Orig extends ""
            ? Exports & { readonly $types: TMap }
            : Trim<Rest1> extends `as ${infer AfterAs}`
              ? TakeLeadingIdent<AfterAs> extends [infer Alias extends string, infer Rest2 extends string]
                ? Alias extends ""
                  ? Exports & { readonly $types: TMap }
                  : ParseDecls<
                      Rest2,
                      Deps,
                      TMap & Record<Alias, LookupDepType<Deps, Trim<ModName>, Orig>>,
                      Exports,
                      GenNames
                    >
                : Exports & { readonly $types: TMap }
              : ParseDecls<
                  Rest1,
                  Deps,
                  TMap & Record<Orig, LookupDepType<Deps, Trim<ModName>, Orig>>,
                  Exports,
                  GenNames
                >
          : Exports & { readonly $types: TMap }
    : C extends `mutual {${infer AfterMutual}`
      ? SkipBraceBlock<AfterMutual> extends [infer MutualInner extends string, infer MutualRest extends string]
        ? ParseDecls<`${MutualInner} ${MutualRest}`, Deps, TMap, Exports, GenNames>
        : Exports & { readonly $types: TMap }
    : C extends `mutual{${infer AfterMutual2}`
      ? SkipBraceBlock<AfterMutual2> extends [infer MutualInner2 extends string, infer MutualRest2 extends string]
        ? ParseDecls<`${MutualInner2} ${MutualRest2}`, Deps, TMap, Exports, GenNames>
        : Exports & { readonly $types: TMap }
    : C extends `type ${infer Name} = {${infer After}`
      ? SkipBraceBlock<After> extends [infer FieldsStr extends string, infer Rest extends string]
        ? (Trim<Name> extends `${infer BaseName}(${string})` ? Trim<BaseName> : Trim<Name>) extends infer CleanTypeName extends string
          ? ParseDecls<
              Rest,
              Deps,
              TMap & Record<CleanTypeName, ResolveRefinementOrRecord<FieldsStr, TMap, Deps, GenNames>>,
              Exports,
              GenNames
            >
          : Exports & { readonly $types: TMap }
        : Exports & { readonly $types: TMap }
    : C extends `enum ${infer Header}{${infer After}`
      ? ParseEnumLikeDecl<Header, After, Deps, TMap, Exports, GenNames>
    : C extends `inductive ${infer Header}{${infer After}`
      ? ParseEnumLikeDecl<Header, After, Deps, TMap, Exports, GenNames>
    : C extends `fn ${infer FnAfter}`
      ? Trim<FnAfter> extends `${infer RawHead}(${infer AfterLParen}`
        ? RawHead extends `${infer Name}{${infer AfterImplOpen}`
          ? HasNoIdentBreak<Trim<Name>> extends true
            ? (FnAfter extends `${Name}{${infer FullAfterImpl}` ? SkipBraceBlock<FullAfterImpl> : never) extends [infer ImplParamsStr extends string, infer AfterImplClose extends string]
              ? Trim<AfterImplClose> extends `(${infer RealAfterLParen}`
                ? ParseFnTail<Trim<Name>, SplitTopCommas<ImplParamsStr>, RealAfterLParen, Deps, TMap, Exports, GenNames>
                : Exports & { readonly $types: TMap }
              : Exports & { readonly $types: TMap }
            : Exports & { readonly $types: TMap }
          : HasNoIdentBreak<Trim<RawHead>> extends true
            ? ParseFnTail<Trim<RawHead>, [], AfterLParen, Deps, TMap, Exports, GenNames>
            : Exports & { readonly $types: TMap }
        : Exports & { readonly $types: TMap }
    : C extends `law ${infer LawAfter}`
      ? Trim<LawAfter> extends `${infer RawLawHead}(${infer AfterLawLParen}`
        ? (
            RawLawHead extends `${infer LName}{${string}`
              ? HasNoIdentBreak<Trim<LName>> extends true
                ? (LawAfter extends `${LName}{${infer FullAfterImpl}` ? SkipBraceBlock<FullAfterImpl> : never) extends [string, infer AfterImplClose extends string]
                  ? Trim<AfterImplClose> extends `(${infer RealAfterLParen}`
                    ? TakeParenBlock<RealAfterLParen>
                    : never
                  : never
                : never
              : TakeParenBlock<AfterLawLParen>
          ) extends [string, infer AfterParams extends string]
          ? AfterParams extends `${string}{${infer AfterBrace1}`
            ? SkipBraceBlock<AfterBrace1> extends [string, infer Rest1 extends string]
              ? Trim<Rest1> extends `{${infer AfterBrace2}`
                ? SkipBraceBlock<AfterBrace2> extends [string, infer Rest2 extends string]
                  ? ParseDecls<Rest2, Deps, TMap, Exports, GenNames>
                  : Exports & { readonly $types: TMap }
                : ParseDecls<Rest1, Deps, TMap, Exports, GenNames>
              : Exports & { readonly $types: TMap }
            : Exports & { readonly $types: TMap }
          : Exports & { readonly $types: TMap }
        : Exports & { readonly $types: TMap }
    : Exports & { readonly $types: TMap }
  : Exports & { readonly $types: TMap };

export type HooModule<
  Code extends string,
  Deps extends Record<string, unknown> = {},
> = ParseDecls<CleanCode<Code>, Deps>;

export type InferTypes<Mod extends { readonly $types: unknown }> = Mod["$types"];
