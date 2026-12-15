// Zero-codegen TypeScript 7 template-literal signature extractor for `hoo(...)`.
// Uses chunk/line/brace-jumping recursion so recursion depth scales with declaration
// and field counts rather than character length.

declare const __owlProofBrand: unique symbol;

export interface OwlProof<FnName extends string> {
  readonly [__owlProofBrand]: FnName;
}

declare const __owlPhantomBrand: unique symbol;

export const OWL_TYPE_MAP: unique symbol = Symbol("owl.typeMap");

export type OwlPhantom<T> = {
  readonly [__owlPhantomBrand]?: (v: T) => T;
};

// ============================================================================
// 1. Whitespace & Quote-Safe Comment Stripping (chunk-based, shallow recursion)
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

type HasCommentOrQuote<S extends string, Exclude extends string = never> =
  S extends `${string}${Exclude extends "//" ? never : "//"}${string}` ? true :
  S extends `${string}${Exclude extends "/*" ? never : "/*"}${string}` ? true :
  S extends `${string}${Exclude extends '"' ? never : '"'}${string}` ? true :
  S extends `${string}${Exclude extends "'" ? never : "'"}${string}` ? true :
  false;

type TakeDoubleQuoted<S extends string, Acc extends string = '"'> =
  S extends `${infer H}\\${infer Esc}${infer T}`
    ? H extends `${infer BeforeQuote}"${infer AfterQuote}`
      ? [`${Acc}${BeforeQuote}"`, `${AfterQuote}\\${Esc}${T}`]
      : TakeDoubleQuoted<T, `${Acc}${H}\\${Esc}`>
    : S extends `${infer BeforeQuote}"${infer AfterQuote}`
      ? [`${Acc}${BeforeQuote}"`, AfterQuote]
      : [`${Acc}${S}`, ""];

type TakeSingleQuoted<S extends string, Acc extends string = "'"> =
  S extends `${infer H}\\${infer Esc}${infer T}`
    ? H extends `${infer BeforeQuote}'${infer AfterQuote}`
      ? [`${Acc}${BeforeQuote}'`, `${AfterQuote}\\${Esc}${T}`]
      : TakeSingleQuoted<T, `${Acc}${H}\\${Esc}`>
    : S extends `${infer BeforeQuote}'${infer AfterQuote}`
      ? [`${Acc}${BeforeQuote}'`, AfterQuote]
      : [`${Acc}${S}`, ""];

type MaskDoubleStrings<S extends string, Acc extends string = ""> =
  S extends `${infer H}"${infer Rest}`
    ? TakeDoubleQuoted<Rest> extends [infer _Lit extends string, infer AfterLit extends string]
      ? MaskDoubleStrings<AfterLit, `${Acc}${H}""`>
      : `${Acc}${S}`
    : `${Acc}${S}`;

type MaskSingleStrings<S extends string, Acc extends string = ""> =
  S extends `${infer H}'${infer Rest}`
    ? TakeSingleQuoted<Rest> extends [infer _Lit extends string, infer AfterLit extends string]
      ? MaskSingleStrings<AfterLit, `${Acc}${H}''`>
      : `${Acc}${S}`
    : `${Acc}${S}`;

type MaskStrings<S extends string, Acc extends string = ""> =
  S extends `${infer H}"${infer AfterDq}`
    ? H extends `${string}'${string}`
      ? S extends `${infer H2}'${infer AfterSq}`
        ? TakeSingleQuoted<AfterSq> extends [infer _Lit extends string, infer AfterLit extends string]
          ? MaskStrings<AfterLit, `${Acc}${H2}''`>
          : `${Acc}${S}`
        : `${Acc}${S}`
      : TakeDoubleQuoted<AfterDq> extends [infer _Lit extends string, infer AfterLit extends string]
        ? MaskStrings<AfterLit, `${Acc}${H}""`>
        : `${Acc}${S}`
    : S extends `${infer H2}'${infer AfterSq}`
      ? TakeSingleQuoted<AfterSq> extends [infer _Lit extends string, infer AfterLit extends string]
        ? MaskStrings<AfterLit, `${Acc}${H2}''`>
        : `${Acc}${S}`
      : `${Acc}${S}`;

type StripWordPrefix<S extends string> =
  S extends `${infer C}${infer R}`
    ? IsWordChar<C> extends true
      ? StripWordPrefix<R>
      : S
    : S;

type MaskDotFields<S extends string, Acc extends string = ""> =
  S extends `${infer H}.${infer R}`
    ? MaskDotFields<StripWordPrefix<R>, `${Acc}${H}._`>
    : `${Acc}${S}`;

type MaskColonLabels<S extends string, Acc extends string = "", CurWord extends string = ""> =
  S extends `${infer C}${infer R}`
    ? IsWordChar<C> extends true
      ? MaskColonLabels<R, Acc, `${CurWord}${C}`>
      : C extends ":"
        ? MaskColonLabels<R, `${Acc}:`, "">
        : MaskColonLabels<R, `${Acc}${CurWord}${C}`, "">
    : `${Acc}${CurWord}`;

type MaskStructuralNames<S extends string> = MaskDotFields<MaskColonLabels<S>>;

type ContainsValueWord<S extends string, W extends string> = ContainsIdentWord<MaskStructuralNames<S>, W>;

type StripCommentsSafe<S extends string, Acc extends string = ""> =
  S extends `${infer H}//${infer Rest}`
    ? HasCommentOrQuote<H, "//"> extends false
      ? Rest extends `${string}\n${infer AfterNl}`
        ? StripCommentsSafe<AfterNl, `${Acc}${H}\n`>
        : `${Acc}${H}`
      : StripCommentsAfterLine<S, Acc>
    : StripCommentsAfterLine<S, Acc>;

type StripCommentsAfterLine<S extends string, Acc extends string> =
  S extends `${infer H}/*${infer Rest}`
    ? HasCommentOrQuote<H, "/*"> extends false
      ? Rest extends `${string}*/${infer AfterBlock}`
        ? StripCommentsSafe<AfterBlock, `${Acc}${H} `>
        : `${Acc}${H}`
      : StripCommentsAfterBlock<S, Acc>
    : StripCommentsAfterBlock<S, Acc>;

type StripCommentsAfterBlock<S extends string, Acc extends string> =
  S extends `${infer H}"${infer Rest}`
    ? HasCommentOrQuote<H, '"'> extends false
      ? TakeDoubleQuoted<Rest> extends [infer Lit extends string, infer AfterLit extends string]
        ? StripCommentsSafe<AfterLit, `${Acc}${H}${Lit}`>
        : `${Acc}${S}`
      : StripCommentsAfterDQuote<S, Acc>
    : StripCommentsAfterDQuote<S, Acc>;

type StripCommentsAfterDQuote<S extends string, Acc extends string> =
  S extends `${infer H}'${infer Rest}`
    ? HasCommentOrQuote<H, "'"> extends false
      ? TakeSingleQuoted<Rest> extends [infer Lit extends string, infer AfterLit extends string]
        ? StripCommentsSafe<AfterLit, `${Acc}${H}${Lit}`>
        : `${Acc}${S}`
      : `${Acc}${S}`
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
  S extends `${infer H}@{${infer AfterAt}`
    ? SkipBraceBlock<AfterAt> extends [string, infer T extends string]
      ? StripUnivAnnotations<T, `${Acc}${H}`>
      : `${Acc}${S}`
    : `${Acc}${S}`;

type CleanCode<S extends string> = Trim<
  StripUnivAnnotations<
    ReplaceChar<
      ReplaceChar<
        ReplaceChar<MaskStrings<StripCommentsSafe<S>>, "\r\n", " ">,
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

type UnwrapOuterParens<S extends string> =
  Trim<S> extends `(${infer AfterOpen}`
    ? TakeParenBlock<AfterOpen> extends [infer Inner extends string, infer AfterClose extends string]
      ? Trim<AfterClose> extends ""
        ? UnwrapOuterParens<Inner>
        : Trim<S>
      : Trim<S>
    : Trim<S>;

type SplitTopArrow<
  S extends string,
  Cur extends string = "",
  Parens extends readonly unknown[] = [],
  Braces extends readonly unknown[] = [],
> = S extends `${infer C}${infer Rest}`
  ? C extends "("
    ? SplitTopArrow<Rest, `${Cur}${C}`, [...Parens, unknown], Braces>
    : C extends ")"
      ? Parens extends [unknown, ...infer PRest]
        ? SplitTopArrow<Rest, `${Cur}${C}`, PRest, Braces>
        : SplitTopArrow<Rest, `${Cur}${C}`, [], Braces>
      : C extends "{"
        ? SplitTopArrow<Rest, `${Cur}${C}`, Parens, [...Braces, unknown]>
        : C extends "}"
          ? Braces extends [unknown, ...infer BRest]
            ? SplitTopArrow<Rest, `${Cur}${C}`, Parens, BRest>
            : SplitTopArrow<Rest, `${Cur}${C}`, Parens, []>
          : C extends "-"
            ? Rest extends `>${infer After}`
              ? Parens extends []
                ? Braces extends []
                  ? [Trim<Cur>, Trim<After>]
                  : SplitTopArrow<After, `${Cur}->`, Parens, Braces>
                : SplitTopArrow<After, `${Cur}->`, Parens, Braces>
              : SplitTopArrow<Rest, `${Cur}-`, Parens, Braces>
            : SplitTopArrow<Rest, `${Cur}${C}`, Parens, Braces>
  : "";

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

type TypeMapOfModuleLike<M> =
  M extends { readonly [OWL_TYPE_MAP]: infer T }
    ? T
    : M extends { readonly default: { readonly [OWL_TYPE_MAP]: infer T2 } }
      ? T2
      : M extends { readonly [OWL_TYPE_MAP]?: infer T3 }
        ? NonNullable<T3>
        : M extends { readonly default: { readonly [OWL_TYPE_MAP]?: infer T4 } }
          ? NonNullable<T4>
          : {};

type LookupDepTypes<
  Deps extends Record<string, unknown>,
  ModName extends string,
> = ModName extends keyof Deps ? TypeMapOfModuleLike<Deps[ModName]> : {};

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
  S extends `${string}=${string}` ? false :
  true;

type UppercaseAscii =
  | "A" | "B" | "C" | "D" | "E" | "F" | "G" | "H" | "I" | "J" | "K" | "L" | "M"
  | "N" | "O" | "P" | "Q" | "R" | "S" | "T" | "U" | "V" | "W" | "X" | "Y" | "Z";

type LowercaseAscii =
  | "a" | "b" | "c" | "d" | "e" | "f" | "g" | "h" | "i" | "j" | "k" | "l" | "m"
  | "n" | "o" | "p" | "q" | "r" | "s" | "t" | "u" | "v" | "w" | "x" | "y" | "z";

type DigitAscii = "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9";

type IsWordChar<C extends string> =
  C extends LowercaseAscii ? true :
  C extends UppercaseAscii ? true :
  C extends DigitAscii ? true :
  C extends "_" ? true :
  false;

type EndsAtWordBoundary<After extends string> =
  After extends "" ? true :
  After extends `${infer C}${string}` ? (IsWordChar<C> extends true ? false : true) :
  true;

type ContainsIdentWord<
  S extends string,
  W extends string,
  AtBoundary extends boolean = true,
> = S extends ""
  ? false
  : AtBoundary extends true
    ? S extends `${W}${infer After}`
      ? EndsAtWordBoundary<After> extends true
        ? true
        : S extends `${infer C}${infer Rest}`
          ? ContainsIdentWord<Rest, W, IsWordChar<C> extends true ? false : true>
          : false
      : S extends `${infer C}${infer Rest}`
        ? ContainsIdentWord<Rest, W, IsWordChar<C> extends true ? false : true>
        : false
    : S extends `${infer C}${infer Rest}`
      ? ContainsIdentWord<Rest, W, IsWordChar<C> extends true ? false : true>
      : false;

type ParamTypePart<S extends string> =
  S extends `${infer Head}:${infer Ty}`
    ? HasNoIdentBreak<Trim<Head>> extends true
      ? Ty
      : S
    : S;

type AnyExplicitParamMentions<
  Items extends ReadonlyArray<string>,
  W extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? TypeMentionsRuntimeVar<ParamTypePart<H>, W, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
    ? true
    : AnyExplicitParamMentions<T, W, TMap, Deps, GenNames, PropNames, UnivAliases>
  : false;

type ItemTypePart<S extends string> = ParamTypePart<S>;

type AnyItemTypePartMentions<
  Items extends ReadonlyArray<string>,
  W extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? TypeMentionsRuntimeVar<ItemTypePart<H>, W, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
    ? true
    : AnyItemTypePartMentions<T, W, TMap, Deps, GenNames, PropNames, UnivAliases>
  : false;

type StripLeadingArrow<S extends string> =
  Trim<S> extends `-> ${infer R}`
    ? R
    : Trim<S> extends `->${infer R}`
      ? TrimLeft<R>
      : never;

type StripLeadingColon<S extends string> =
  Trim<S> extends `: ${infer R}`
    ? R
    : Trim<S> extends `:${infer R}`
      ? TrimLeft<R>
      : never;

type SplitLeadingWord<S extends string, W extends string = ""> =
  S extends `${infer C}${infer R}`
    ? IsWordChar<C> extends true
      ? SplitLeadingWord<R, `${W}${C}`>
      : [W, S]
    : [W, ""];

type AfterOptionalImplicitBlock<S extends string> =
  Trim<S> extends `{${infer AfterOpen}`
    ? SkipBraceBlock<AfterOpen> extends [string, infer AfterClose extends string]
      ? Trim<AfterClose>
      : Trim<S>
    : Trim<S>;

type ParseVariantShape<RawVStr extends string> =
  SplitLeadingWord<Trim<RawVStr>> extends [infer VName extends string, infer AfterName extends string]
    ? VName extends ""
      ? ["", null, null]
      : AfterOptionalImplicitBlock<AfterName> extends infer Rest extends string
        ? Rest extends `(${infer AfterOpen}`
          ? TakeParenBlock<AfterOpen> extends [infer Fields extends string, infer AfterClose extends string]
            ? Trim<AfterClose> extends `:${infer Ret}`
              ? [VName, Fields, Trim<Ret>]
              : [VName, Fields, null]
            : [VName, null, null]
          : Rest extends `:${infer Ret}`
            ? [VName, null, Trim<Ret>]
            : [VName, null, null]
        : [VName, null, null]
    : ["", null, null];

type ExtractVariantReturnType<RawVStr extends string> =
  ParseVariantShape<RawVStr>[2] extends infer Ret
    ? Ret extends string
      ? Ret
      : undefined
    : undefined;

type VariantHasReturnAnnotation<RawVStr extends string> =
  ExtractVariantReturnType<RawVStr> extends string ? true : false;

type AnyVariantHasReturnAnnotation<Variants extends ReadonlyArray<string>> =
  Variants extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
    ? VariantHasReturnAnnotation<H> extends true
      ? true
      : AnyVariantHasReturnAnnotation<T>
    : false;

type StripVariantReturnAnnotation<VStr extends string> =
  ParseVariantShape<VStr> extends [infer VName extends string, infer Fields, infer _Ret]
    ? Fields extends string
      ? `${VName}(${Fields})`
      : VName
    : Trim<VStr>;

type LastDotSegment<S extends string> =
  S extends `${string}.${infer Rest}` ? LastDotSegment<Rest> : S;

type StartsWithUpper<S extends string> =
  S extends `${infer C}${string}` ? (C extends UppercaseAscii ? true : false) : false;

type IsParameterizedDataType<S extends string, GenNames extends string, PropNames extends string = never> =
  Trim<S> extends `${infer Head}(${string})`
    ? Trim<Head> extends PropNames
      ? false
      : Trim<Head> extends GenNames
        ? true
        : StartsWithUpper<LastDotSegment<Trim<Head>>>
    : false;

type IsErasedFieldType<
  V extends string,
  GenNames extends string,
  PropNames extends string = never,
  UnivAliases extends string = never,
  BoolVars extends string = never,
> = IsTypeUniverse<V, UnivAliases> extends true ? true : IsProofAnnotation<V, GenNames, PropNames, BoolVars>;

type ResolveRecordFields<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
  BoolVars extends string = never,
> = Fields extends readonly [infer Head extends string, ...infer Tail extends ReadonlyArray<string>]
  ? Head extends `${infer K}:${infer V}`
    ? IsErasedFieldType<Trim<V>, GenNames, PropNames, UnivAliases, BoolVars> extends true
      ? ResolveRecordFields<Tail, TMap, Deps, GenNames, PropNames, UnivAliases, BoolVars>
      : { readonly [Item in Trim<K>]: ResolveType<Trim<V>, TMap, Deps, GenNames, PropNames, UnivAliases> } &
          ResolveRecordFields<
            Tail,
            TMap,
            Deps,
            GenNames,
            PropNames,
            UnivAliases,
            ResolveType<Trim<V>, TMap, Deps, GenNames, PropNames, UnivAliases> extends boolean ? BoolVars | Trim<K> : BoolVars
          >
    : {}
  : object;

type ResolveRefinementOrRecord<
  Inner extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = Trim<Inner> extends `${string},${string}`
  ? ResolveRecordFields<SplitTopCommas<Inner>, TMap, Deps, GenNames, PropNames, UnivAliases>
  : Trim<Inner> extends `${string}:${infer Rest}`
    ? Rest extends `${infer BaseTy}|${infer AfterPipe}`
      ? AfterPipe extends `|${string}`
        ? ResolveRecordFields<SplitTopCommas<Inner>, TMap, Deps, GenNames, PropNames, UnivAliases>
        : { readonly value: ResolveType<Trim<BaseTy>, TMap, Deps, GenNames, PropNames, UnivAliases> }
      : ResolveRecordFields<SplitTopCommas<Inner>, TMap, Deps, GenNames, PropNames, UnivAliases>
    : ResolveRecordFields<SplitTopCommas<Inner>, TMap, Deps, GenNames, PropNames, UnivAliases>;

type BuildCurriedArrow<
  Params extends ReadonlyArray<unknown>,
  Ret,
> = Params extends readonly [infer H, ...infer T]
  ? (arg: H) => BuildCurriedArrow<T, Ret>
  : Ret;

type ResolveArrow<
  S extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = S extends `(${infer AfterOpen}`
  ? TakeParenBlock<AfterOpen> extends [infer ParenInner extends string, infer AfterClose extends string]
    ? StripLeadingArrow<Trim<AfterClose>> extends infer AfterArrow extends string
      ? [AfterArrow] extends [never]
        ? unknown
        : Trim<ParenInner> extends ""
          ? (arg: void) => ResolveType<Trim<AfterArrow>, TMap, Deps, GenNames, PropNames, UnivAliases>
          : BuildCurriedArrow<
              ResolveParamTypesList<SplitTopCommas<ParenInner>, TMap, Deps, GenNames, PropNames, UnivAliases>,
              ResolveType<Trim<AfterArrow>, TMap, Deps, GenNames, PropNames, UnivAliases>
            >
      : unknown
    : unknown
  : S extends `${infer Dom}->${infer Cod}`
    ? (arg: IsProofAnnotation<Trim<Dom>, GenNames, PropNames> extends true
        ? never
        : ResolveType<Trim<Dom>, TMap, Deps, GenNames, PropNames, UnivAliases>) =>
        ResolveType<Trim<Cod>, TMap, Deps, GenNames, PropNames, UnivAliases>
    : unknown;

type ExtractParamTypeStr<S extends string> =
  S extends `(${string}`
    ? S
    : S extends `{${string}`
      ? S
      : S extends `${infer Head}:${infer TyStr}`
        ? HasNoIdentBreak<Trim<Head>> extends true
          ? Trim<TyStr>
          : S
        : S;

type ResolveParamTypesList<
  Items extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = Items extends readonly [infer Head extends string, ...infer Tail extends ReadonlyArray<string>]
  ? [
      IsProofAnnotation<Trim<ExtractParamTypeStr<Trim<Head>>>, GenNames, PropNames> extends true
        ? never
        : ResolveType<ExtractParamTypeStr<Trim<Head>>, TMap, Deps, GenNames, PropNames, UnivAliases>,
      ...ResolveParamTypesList<Tail, TMap, Deps, GenNames, PropNames, UnivAliases>,
    ]
  : [];

type StripGadtMeta<M extends Record<string, unknown>> = Omit<
  M,
  Extract<keyof M, `__owlGadt_${string}`>
>;

type StripAppliedEnumMeta<M extends Record<string, unknown>> = Omit<
  M,
  Extract<keyof M, `__owlGadt_${string}` | `__owlParamEnum_${string}` | "__owlEnumDepth">
>;

type ParamEnumExpansionDepth<M extends Record<string, unknown>> =
  "__owlEnumDepth" extends keyof M
    ? M["__owlEnumDepth"] extends ReadonlyArray<unknown>
      ? M["__owlEnumDepth"]
      : []
    : [];

type WithNextParamEnumDepth<M extends Record<string, unknown>> = Omit<
  StripGadtMeta<M>,
  "__owlEnumDepth"
> & {
  readonly __owlEnumDepth: [...ParamEnumExpansionDepth<M>, unknown];
};

type ParamEnumMetaExpansionLimitReached<M extends Record<string, unknown>> =
  ParamEnumExpansionDepth<M> extends readonly [unknown, ...ReadonlyArray<unknown>]
    ? true
    : false;

type BindAppliedEnumParams<
  Params extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
  BaseMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
  Acc extends Record<string, unknown> = {},
> = Params extends readonly [infer P extends string, ...infer PT extends ReadonlyArray<string>]
  ? Args extends readonly [infer A extends string, ...infer AT extends ReadonlyArray<string>]
    ? BindAppliedEnumParams<
        PT,
        AT,
        BaseMap,
        Deps,
        GenNames,
        PropNames,
        UnivAliases,
        Acc & Record<P, ResolveType<Trim<A>, BaseMap & Acc, Deps, GenNames, PropNames, UnivAliases>>
      >
    : BindAppliedEnumParams<
        PT,
        [],
        BaseMap,
        Deps,
        GenNames,
        PropNames,
        UnivAliases,
        Acc & Record<P, unknown>
      >
  : Acc;

type ExtractVariantImplicitFields<RawVStr extends string> =
  SplitLeadingWord<Trim<RawVStr>> extends [infer VName extends string, infer AfterName extends string]
    ? VName extends ""
      ? ""
      : Trim<AfterName> extends `{${infer AfterOpen}`
        ? SkipBraceBlock<AfterOpen> extends [infer ImplicitStr extends string, infer _AfterClose extends string]
          ? Trim<ImplicitStr>
          : ""
        : ""
    : "";

type FilterVariantTypeBinders<
  Items extends ReadonlyArray<string>,
  UnivAliases extends string,
  Acc extends ReadonlyArray<string> = [],
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? Trim<H> extends `${infer N}:${infer Ty}`
    ? IsTypeUniverse<Trim<Ty>, UnivAliases> extends true
      ? FilterVariantTypeBinders<T, UnivAliases, [...Acc, Trim<N>]>
      : FilterVariantTypeBinders<T, UnivAliases, Acc>
    : FilterVariantTypeBinders<T, UnivAliases, Acc>
  : Acc;

type VariantTypeBinderNames<RawVStr extends string, UnivAliases extends string = never> =
  ExtractVariantImplicitFields<RawVStr> extends infer F extends string
    ? F extends "" ? [] : FilterVariantTypeBinders<SplitTopCommas<F>, UnivAliases>
    : [];

type ResolveArgsTuple<
  Args extends ReadonlyArray<string>,
  BaseMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Args extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? [
      ResolveType<Trim<H>, BaseMap, Deps, GenNames, PropNames, UnivAliases>,
      ...ResolveArgsTuple<T, BaseMap, Deps, GenNames, PropNames, UnivAliases>,
    ]
  : [];

type BindOneVariantLocal<
  Name extends string,
  RetArgs extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
  BaseMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = RetArgs extends readonly [infer R extends string, ...infer RT extends ReadonlyArray<string>]
  ? Args extends readonly [infer A extends string, ...infer AT extends ReadonlyArray<string>]
    ? Trim<R> extends Name
      ? Record<Name, ResolveType<Trim<A>, BaseMap, Deps, GenNames, PropNames, UnivAliases>>
      : BindOneVariantLocal<Name, RT, AT, BaseMap, Deps, GenNames, PropNames, UnivAliases>
    : {}
  : {};

type BindVariantLocalFromReturn<
  Binders extends ReadonlyArray<string>,
  RetArgs extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
  BaseMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Binders extends readonly [infer B extends string, ...infer BT extends ReadonlyArray<string>]
  ? BindOneVariantLocal<B, RetArgs, Args, BaseMap, Deps, GenNames, PropNames, UnivAliases> &
      BindVariantLocalFromReturn<BT, RetArgs, Args, BaseMap, Deps, GenNames, PropNames, UnivAliases>
  : {};

type AnyHeaderParamMap<Params extends ReadonlyArray<string>> = {
  readonly [P in Params[number]]: any;
};

type VariantNameOf<RawVStr extends string> =
  StripVariantReturnAnnotation<RawVStr> extends `${infer VName}(${string})`
    ? Trim<VName>
    : Trim<StripVariantReturnAnnotation<RawVStr>>;

type VariantFieldsOf<RawVStr extends string> =
  StripVariantReturnAnnotation<RawVStr> extends `${string}(${infer FStr})` ? FStr : "";

type GadtEqualityConstraint<A, B> =
  0 extends (1 & A) ? unknown :
  0 extends (1 & B) ? unknown :
  [A] extends [B] ? ([B] extends [A] ? unknown : never) : never;

type BuildGadtConstraints<
  Params extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
  RetArgs extends ReadonlyArray<string>,
  BoundMap extends Record<string, unknown>,
  BaseMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Params extends readonly [string, ...infer PT extends ReadonlyArray<string>]
  ? Args extends readonly [infer A extends string, ...infer AT extends ReadonlyArray<string>]
    ? RetArgs extends readonly [infer R extends string, ...infer RT extends ReadonlyArray<string>]
      ? GadtEqualityConstraint<
          ResolveType<Trim<A>, BaseMap, Deps, GenNames, PropNames, UnivAliases>,
          ResolveType<Trim<R>, BaseMap & BoundMap, Deps, GenNames, PropNames, UnivAliases>
        > &
          BuildGadtConstraints<PT, AT, RT, BoundMap, BaseMap, Deps, GenNames, PropNames, UnivAliases>
      : unknown
    : unknown
  : unknown;

type GadtAppliedMember<
  RawVStr extends string,
  Params extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = BindAppliedEnumParams<Params, Args, TMap, Deps, GenNames, PropNames, UnivAliases> extends infer Bound extends Record<string, unknown>
  ? StripAppliedEnumMeta<TMap> & Bound extends infer BaseFieldMap extends Record<string, unknown>
    ? ExtractVariantReturnType<RawVStr> extends `${infer _Head}(${infer RetArgsStr})`
      ? SplitTopCommas<RetArgsStr> extends infer RetArgs extends ReadonlyArray<string>
        ? VariantTypeBinderNames<RawVStr, UnivAliases> extends infer Binders extends ReadonlyArray<string>
          ? BindVariantLocalFromReturn<Binders, RetArgs, Args, TMap, Deps, GenNames, PropNames, UnivAliases> extends infer LocalBind extends Record<string, unknown>
            ? BaseFieldMap & LocalBind extends infer FieldMap extends Record<string, unknown>
              ? VariantUnionMember<RawVStr, FieldMap, Deps, GenNames, PropNames, UnivAliases> &
                  BuildGadtConstraints<Params, Args, RetArgs, Bound & LocalBind, TMap, Deps, GenNames, PropNames, UnivAliases> &
                  OwlPhantom<ResolveArgsTuple<Args, TMap, Deps, GenNames, PropNames, UnivAliases>>
              : never
            : never
          : never
        : never
      : VariantUnionMember<RawVStr, BaseFieldMap, Deps, GenNames, PropNames, UnivAliases> &
          OwlPhantom<ResolveArgsTuple<Args, TMap, Deps, GenNames, PropNames, UnivAliases>>
    : never
  : never;

type GadtAppliedUnion<
  Variants extends ReadonlyArray<string>,
  Params extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Variants extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? GadtAppliedMember<H, Params, Args, TMap, Deps, GenNames, PropNames, UnivAliases> |
      GadtAppliedUnion<T, Params, Args, TMap, Deps, GenNames, PropNames, UnivAliases>
  : never;

type ParamEnumAppliedUnion<
  Variants extends ReadonlyArray<string>,
  Params extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = BindAppliedEnumParams<Params, Args, TMap, Deps, GenNames, PropNames, UnivAliases> extends infer Bound extends Record<string, unknown>
  ? Variants extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
    ? VariantUnionMember<
        H,
        WithNextParamEnumDepth<TMap> & Bound,
        Deps,
        GenNames,
        PropNames,
        UnivAliases,
        true
      > |
        ParamEnumAppliedUnion<T, Params, Args, TMap, Deps, GenNames, PropNames, UnivAliases>
    : never
  : never;

type ResolveAppliedFallback<
  T extends string,
  Head extends string,
  Args extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = `__owlGadt_${Trim<Head>}` extends keyof TMap
  ? TMap[`__owlGadt_${Trim<Head>}` & keyof TMap] extends {
      readonly params: infer P extends ReadonlyArray<string>;
      readonly variants: infer V extends string;
    }
    ? GadtAppliedUnion<SplitTopCommas<V>, P, SplitTopCommas<Args>, TMap, Deps, GenNames, PropNames, UnivAliases>
    : { readonly tag: string; readonly [k: string]: any }
  : `__owlParamEnum_${Trim<Head>}` extends keyof TMap
    ? ParamEnumMetaExpansionLimitReached<TMap> extends true
      ? { readonly tag: string; readonly [k: string]: any }
      : TMap[`__owlParamEnum_${Trim<Head>}` & keyof TMap] extends {
          readonly params: infer P extends ReadonlyArray<string>;
          readonly variants: infer V extends string;
        }
        ? ParamEnumAppliedUnion<SplitTopCommas<V>, P, SplitTopCommas<Args>, TMap, Deps, GenNames, PropNames, UnivAliases>
        : { readonly tag: string; readonly [k: string]: any }
    : IsParameterizedDataType<T, GenNames, PropNames> extends true
      ? { readonly tag: string; readonly [k: string]: any }
      : unknown;

type ExtractParamName<S extends string> =
  Trim<S> extends `${infer N}:${string}` ? Trim<N> : Trim<S>;

type ExtractParamNames<
  Items extends ReadonlyArray<string>,
  Acc extends ReadonlyArray<string> = [],
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? ExtractParamNames<T, [...Acc, ExtractParamName<H>]>
  : Acc;

type OwlAliasDef<Params extends ReadonlyArray<string>, Body extends string> = {
  readonly __owlAliasParams: Params;
  readonly __owlAliasBody: Body;
};

type BuildAliasBindings<
  Params extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Params extends readonly [infer P extends string, ...infer PT extends ReadonlyArray<string>]
  ? Args extends readonly [infer A extends string, ...infer AT extends ReadonlyArray<string>]
    ? Record<P, ResolveType<Trim<A>, TMap, Deps, GenNames, PropNames, UnivAliases>> &
        BuildAliasBindings<PT, AT, TMap, Deps, GenNames, PropNames, UnivAliases>
    : Record<P, unknown> & BuildAliasBindings<PT, [], TMap, Deps, GenNames, PropNames, UnivAliases>
  : {};

type ApplyParameterizedAlias<
  Body extends string,
  Params extends ReadonlyArray<string>,
  ArgsRaw extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = BuildAliasBindings<Params, ArgsRaw, TMap, Deps, GenNames, PropNames, UnivAliases> extends infer Bindings extends Record<string, unknown>
  ? SubstituteAliasBody<Body, Params, ArgsRaw> extends infer SubBody extends string
    ? ResolveType<
        SubBody,
        Omit<TMap, Extract<keyof TMap, keyof Bindings>> & Bindings,
        Deps,
        GenNames,
        PropNames,
        UnivAliases
      >
    : unknown
  : unknown;

type ResolveType<
  Raw extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown> = {},
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = UnwrapOuterParens<Raw> extends infer T extends string
  ? T extends "__owlWildcard__" ? any
  : T extends "Nat" | "Int" ? bigint
  : T extends "Bool" ? boolean
  : T extends "String" ? string
  : T extends "Unit" ? void
  : T extends "Prop" | "Type" | `Type(${string})` | `Sort(${string})` ? unknown
  : T extends UnivAliases ? unknown
  : ParseConditionalTypeParts<T> extends [infer Cond extends string, infer ThenStr extends string, infer ElseStr extends string]
    ? Cond extends "true"
      ? ResolveType<Trim<ThenStr>, TMap, Deps, GenNames, PropNames, UnivAliases>
      : Cond extends "false"
        ? ResolveType<Trim<ElseStr>, TMap, Deps, GenNames, PropNames, UnivAliases>
        : ResolveType<Trim<ThenStr>, TMap, Deps, GenNames, PropNames, UnivAliases> |
            ResolveType<Trim<ElseStr>, TMap, Deps, GenNames, PropNames, UnivAliases>
  : T extends keyof TMap ? TMap[T]
  : SplitTopArrow<T> extends [string, string]
    ? ResolveArrow<T, TMap, Deps, GenNames, PropNames, UnivAliases>
  : T extends `${infer Head}(${infer Args})`
    ? `__owlGadt_${Trim<Head>}` extends keyof TMap
      ? ResolveAppliedFallback<T, Head, Args, TMap, Deps, GenNames, PropNames, UnivAliases>
      : Trim<Head> extends keyof TMap
      ? TMap[Trim<Head>] extends {
          readonly __owlAliasParams: infer AP extends ReadonlyArray<string>;
          readonly __owlAliasBody: infer AB extends string;
        }
        ? ApplyParameterizedAlias<AB, AP, SplitTopCommas<Args>, TMap, Deps, GenNames, PropNames, UnivAliases>
        : [TMap[Trim<Head>]] extends [never]
          ? ResolveAppliedFallback<T, Head, Args, TMap, Deps, GenNames, PropNames, UnivAliases>
          : TMap[Trim<Head>] extends Record<string, any>
            ? TMap[Trim<Head>]
            : ResolveAppliedFallback<T, Head, Args, TMap, Deps, GenNames, PropNames, UnivAliases>
      : ResolveAppliedFallback<T, Head, Args, TMap, Deps, GenNames, PropNames, UnivAliases>
  : T extends `{${infer Inner}}` ? ResolveRefinementOrRecord<Inner, TMap, Deps, GenNames, PropNames, UnivAliases>
  : IsParameterizedDataType<T, GenNames, PropNames> extends true ? { readonly tag: string; readonly [k: string]: any }
  : T extends `${infer ModName}.${infer TypeName}` ? LookupDepType<Deps, Trim<ModName>, Trim<TypeName>>
  : unknown
  : unknown;

type AnyAliasUsedArgMentions<
  Params extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
  Body extends string,
  W extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Params extends readonly [infer P extends string, ...infer PT extends ReadonlyArray<string>]
  ? Args extends readonly [infer A extends string, ...infer AT extends ReadonlyArray<string>]
    ? ContainsValueWord<Body, P> extends true
      ? TypeMentionsRuntimeVar<A, W, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
        ? true
        : AnyAliasUsedArgMentions<PT, AT, Body, W, TMap, Deps, GenNames, PropNames, UnivAliases>
      : AnyAliasUsedArgMentions<PT, AT, Body, W, TMap, Deps, GenNames, PropNames, UnivAliases>
    : false
  : false;

type TypeMentionsRuntimeVar<
  Raw extends string,
  W extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = UnwrapOuterParens<Raw> extends infer T extends string
  ? T extends `${infer Head}(${infer Args})`
    ? Trim<Head> extends keyof TMap
      ? TMap[Trim<Head>] extends {
          readonly __owlAliasParams: infer AP extends ReadonlyArray<string>;
          readonly __owlAliasBody: infer AB extends string;
        }
        ? AnyAliasUsedArgMentions<AP, SplitTopCommas<Args>, AB, W, TMap, Deps, GenNames, PropNames, UnivAliases>
        : ContainsValueWord<T, W>
      : ContainsValueWord<T, W>
    : ContainsValueWord<T, W>
  : false;

// ============================================================================
// 4. Enum Parsing -> Union Type + Runtime Constructor Namespace
// ============================================================================

type SafeVariantPropName<K extends string> = K extends "tag" ? "$tag" : K;

type ParseVariantFields<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
  Pos extends readonly unknown[] = [],
  BoolVars extends string = never,
> = Fields extends readonly [infer Head extends string, ...infer Tail extends ReadonlyArray<string>]
  ? Trim<Head> extends `${infer K}:${infer V}`
    ? HasNoIdentBreak<Trim<K>> extends true
      ? IsErasedFieldType<Trim<V>, GenNames, PropNames, UnivAliases, BoolVars> extends true
        ? ParseVariantFields<Tail, TMap, Deps, GenNames, PropNames, UnivAliases, [...Pos, unknown], BoolVars>
        : { readonly [P in SafeVariantPropName<Trim<K>>]: ResolveType<Trim<V>, TMap, Deps, GenNames, PropNames, UnivAliases> } &
            ParseVariantFields<
              Tail,
              TMap,
              Deps,
              GenNames,
              PropNames,
              UnivAliases,
              [...Pos, unknown],
              ResolveType<Trim<V>, TMap, Deps, GenNames, PropNames, UnivAliases> extends boolean ? BoolVars | Trim<K> : BoolVars
            >
      : (Pos extends [] ? "value" : `_${Pos["length"]}`) extends infer TKey extends string
        ? { readonly [P in TKey]: ResolveType<Trim<Head>, TMap, Deps, GenNames, PropNames, UnivAliases> } &
            ParseVariantFields<Tail, TMap, Deps, GenNames, PropNames, UnivAliases, [...Pos, unknown], BoolVars>
        : {}
    : (Pos extends [] ? "value" : `_${Pos["length"]}`) extends infer TKey extends string
      ? { readonly [P in TKey]: ResolveType<Trim<Head>, TMap, Deps, GenNames, PropNames, UnivAliases> } &
          ParseVariantFields<Tail, TMap, Deps, GenNames, PropNames, UnivAliases, [...Pos, unknown], BoolVars>
      : {}
  : {};

type CountGadtArgOccurrences<
  Args extends ReadonlyArray<string>,
  S extends string,
  Acc extends readonly unknown[] = [],
> = Args extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? Trim<H> extends S
    ? CountGadtArgOccurrences<T, S, [...Acc, unknown]>
    : CountGadtArgOccurrences<T, S, Acc>
  : Acc;

type ResolveGadtArgForPhantom<
  H extends string,
  AllArgs extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = ResolveType<Trim<H>, TMap, Deps, GenNames, PropNames, UnivAliases> extends infer R
  ? [unknown] extends [R]
    ? [R] extends [unknown]
      ? CountGadtArgOccurrences<AllArgs, Trim<H>> extends readonly [unknown, unknown, ...unknown[]]
        ? never
        : any
      : R
    : R
  : unknown;

type BuildGadtPhantomTuple<
  Args extends ReadonlyArray<string>,
  AllArgs extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Args extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? [
      ResolveGadtArgForPhantom<H, AllArgs, TMap, Deps, GenNames, PropNames, UnivAliases>,
      ...BuildGadtPhantomTuple<T, AllArgs, TMap, Deps, GenNames, PropNames, UnivAliases>,
    ]
  : [];

type BuildGadtPhantom<
  Args extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
  Pos extends readonly unknown[] = [],
  AllArgs extends ReadonlyArray<string> = Args,
> = OwlPhantom<BuildGadtPhantomTuple<Args, AllArgs, TMap, Deps, GenNames, PropNames, UnivAliases>>;

type VariantGadtPhantom<
  RawVStr extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = [ExtractVariantReturnType<RawVStr>] extends [string]
  ? ExtractVariantReturnType<RawVStr> extends `${infer _Head}(${infer Args})`
    ? BuildGadtPhantom<SplitTopCommas<Args>, TMap, Deps, GenNames, PropNames, UnivAliases>
    : unknown
  : unknown;

type VariantUnionMember<
  RawVStr extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
  PreserveAppliedMeta extends boolean = false,
> = StripVariantReturnAnnotation<RawVStr> extends infer VStr extends string
  ? VStr extends `${infer VName}(${infer FStr})`
    ? { readonly tag: Trim<VName> } &
        ParseVariantFields<
          SplitTopCommas<FStr>,
          PreserveAppliedMeta extends true ? StripGadtMeta<TMap> : StripAppliedEnumMeta<TMap>,
          Deps,
          GenNames,
          PropNames,
          UnivAliases
        >
    : { readonly tag: Trim<VStr> }
  : never;

type EnumUnion<
  Variants extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = Variants extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? VariantUnionMember<H, TMap, Deps, GenNames, PropNames, UnivAliases> | EnumUnion<T, TMap, Deps, GenNames, PropNames, UnivAliases>
  : never;

type ResolveCtorFieldType<
  V extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Trim<V> extends `${string}(${string})`
  ? NoInfer<ResolveType<Trim<V>, TMap, Deps, GenNames, PropNames, UnivAliases>>
  : ResolveType<Trim<V>, TMap, Deps, GenNames, PropNames, UnivAliases>;

type VariantCtorArgs<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
  BoolVars extends string = never,
  SkipBoolTypes extends string = never,
> = Fields extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? Trim<H> extends `${infer K}:${infer V}`
    ? HasNoIdentBreak<Trim<K>> extends true
      ? IsErasedFieldType<Trim<V>, GenNames, PropNames, UnivAliases, BoolVars> extends true
        ? VariantCtorArgs<T, TMap, Deps, GenNames, PropNames, UnivAliases, BoolVars, SkipBoolTypes>
        : [
            ResolveCtorFieldType<V, TMap, Deps, GenNames, PropNames, UnivAliases>,
            ...VariantCtorArgs<
              T,
              TMap,
              Deps,
              GenNames,
              PropNames,
              UnivAliases,
              Trim<V> extends SkipBoolTypes
                ? BoolVars
                : ResolveType<Trim<V>, TMap, Deps, GenNames, PropNames, UnivAliases> extends boolean
                  ? BoolVars | Trim<K>
                  : BoolVars,
              SkipBoolTypes
            >,
          ]
      : [ResolveType<Trim<H>, TMap, Deps, GenNames, PropNames, UnivAliases>, ...VariantCtorArgs<T, TMap, Deps, GenNames, PropNames, UnivAliases, BoolVars, SkipBoolTypes>]
    : IsErasedFieldType<Trim<H>, GenNames, PropNames, UnivAliases, BoolVars> extends true
      ? VariantCtorArgs<T, TMap, Deps, GenNames, PropNames, UnivAliases, BoolVars, SkipBoolTypes>
      : [ResolveType<Trim<H>, TMap, Deps, GenNames, PropNames, UnivAliases>, ...VariantCtorArgs<T, TMap, Deps, GenNames, PropNames, UnivAliases, BoolVars, SkipBoolTypes>]
  : [];

type VariantHasProofField<
  Fields extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
  BoolVars extends string = never,
> = Fields extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? Trim<H> extends `${infer K}:${infer V}`
    ? HasNoIdentBreak<Trim<K>> extends true
      ? IsTypeUniverse<Trim<V>, UnivAliases> extends true
        ? VariantHasProofField<T, TMap, Deps, GenNames, PropNames, UnivAliases, BoolVars>
        : IsProofAnnotation<Trim<V>, GenNames, PropNames, BoolVars> extends true
          ? true
          : VariantHasProofField<
              T,
              TMap,
              Deps,
              GenNames,
              PropNames,
              UnivAliases,
              ResolveType<Trim<V>, TMap, Deps, GenNames, PropNames, UnivAliases> extends boolean ? BoolVars | Trim<K> : BoolVars
            >
      : IsProofAnnotation<Trim<H>, GenNames, PropNames, BoolVars> extends true
        ? true
        : VariantHasProofField<T, TMap, Deps, GenNames, PropNames, UnivAliases, BoolVars>
    : IsTypeUniverse<Trim<H>, UnivAliases> extends true
      ? VariantHasProofField<T, TMap, Deps, GenNames, PropNames, UnivAliases, BoolVars>
      : IsProofAnnotation<Trim<H>, GenNames, PropNames, BoolVars> extends true
        ? true
        : VariantHasProofField<T, TMap, Deps, GenNames, PropNames, UnivAliases, BoolVars>
  : false;

type BuildVariantCtorType<
  EnumName extends string,
  VName extends string,
  RawVStr extends string,
  FStr extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantCtorArgs<SplitTopCommas<FStr>, TMap, Deps, GenNames, PropNames, UnivAliases> extends infer Args extends ReadonlyArray<unknown>
  ? VariantHasProofField<SplitTopCommas<FStr>, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
    ? ((...args: [...Args, prf: OwlProof<`${EnumName}.${VName}`>]) => VariantUnionMember<RawVStr, TMap, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: (...args: Args) => OwlProof<`${EnumName}.${VName}`> | null;
        readonly try: (...args: Args) => VariantUnionMember<RawVStr, TMap, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : Args extends readonly []
      ? VariantUnionMember<RawVStr, TMap, Deps, GenNames, PropNames, UnivAliases>
      : (...args: Args) => VariantUnionMember<RawVStr, TMap, Deps, GenNames, PropNames, UnivAliases>
  : never;

type EnumCtorNamespace<
  EnumName extends string,
  Variants extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = {
  readonly [RawVStr in Variants[number] as VariantNameOf<RawVStr>]: StripVariantReturnAnnotation<RawVStr> extends `${infer VName}(${infer FStr})`
    ? BuildVariantCtorType<EnumName, Trim<VName>, RawVStr, FStr, TMap, Deps, GenNames, PropNames, UnivAliases>
    : VariantUnionMember<RawVStr, TMap, Deps, GenNames, PropNames, UnivAliases>;
};

type GadtCtorResult<
  RawVStr extends string,
  Map extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantUnionMember<RawVStr, Map, Deps, GenNames, PropNames, UnivAliases> &
  ([ExtractVariantReturnType<RawVStr>] extends [string]
    ? ExtractVariantReturnType<RawVStr> extends `${infer _Head}(${infer RetArgsStr})`
      ? OwlPhantom<ResolveArgsTuple<SplitTopCommas<RetArgsStr>, Map, Deps, GenNames, PropNames, UnivAliases>>
      : unknown
    : unknown);

type GadtCtorBody<
  EnumName extends string,
  RawVStr extends string,
  Map extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = FieldsOrEmpty<VariantFieldsOf<RawVStr>> extends infer Fields extends ReadonlyArray<string>
  ? VariantCtorArgs<Fields, Map, Deps, GenNames, PropNames, UnivAliases> extends infer Args extends ReadonlyArray<unknown>
    ? VariantHasProofField<Fields, Map, Deps, GenNames, PropNames, UnivAliases> extends true
      ? ((...args: [...Args, prf: OwlProof<`${EnumName}.${VariantNameOf<RawVStr>}`>]) => GadtCtorResult<RawVStr, Map, Deps, GenNames, PropNames, UnivAliases>) & {
          readonly check: (...args: Args) => OwlProof<`${EnumName}.${VariantNameOf<RawVStr>}`> | null;
          readonly try: (...args: Args) => GadtCtorResult<RawVStr, Map, Deps, GenNames, PropNames, UnivAliases> | null;
        }
      : Args extends readonly []
        ? GadtCtorResult<RawVStr, Map, Deps, GenNames, PropNames, UnivAliases>
        : (...args: Args) => GadtCtorResult<RawVStr, Map, Deps, GenNames, PropNames, UnivAliases>
    : never
  : never;

type GadtCtorLocal1<
  EnumName extends string,
  RawVStr extends string,
  B0 extends string,
  Map extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = FieldsOrEmpty<VariantFieldsOf<RawVStr>> extends infer Fields extends ReadonlyArray<string>
  ? VariantHasProofField<Fields, Map & Record<B0, unknown>, Deps, GenNames, PropNames, UnivAliases> extends true
    ? (<T0>(
        ...args: [
          ...VariantCtorArgs<Fields, Map & Record<B0, T0>, Deps, GenNames, PropNames, UnivAliases>,
          prf: OwlProof<`${EnumName}.${VariantNameOf<RawVStr>}`>,
        ]
      ) => GadtCtorResult<RawVStr, Map & Record<B0, T0>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0>(
          ...args: VariantCtorArgs<Fields, Map & Record<B0, T0>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<`${EnumName}.${VariantNameOf<RawVStr>}`> | null;
        readonly try: <T0>(
          ...args: VariantCtorArgs<Fields, Map & Record<B0, T0>, Deps, GenNames, PropNames, UnivAliases>
        ) => GadtCtorResult<RawVStr, Map & Record<B0, T0>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : VariantCtorArgs<Fields, Map & Record<B0, any>, Deps, GenNames, PropNames, UnivAliases> extends readonly []
      ? GadtCtorResult<RawVStr, Map & Record<B0, any>, Deps, GenNames, PropNames, UnivAliases>
      : <T0>(
          ...args: VariantCtorArgs<Fields, Map & Record<B0, T0>, Deps, GenNames, PropNames, UnivAliases>
        ) => GadtCtorResult<RawVStr, Map & Record<B0, T0>, Deps, GenNames, PropNames, UnivAliases>
  : never;

type GadtCtorLocal2<
  EnumName extends string,
  RawVStr extends string,
  B0 extends string,
  B1 extends string,
  Map extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = FieldsOrEmpty<VariantFieldsOf<RawVStr>> extends infer Fields extends ReadonlyArray<string>
  ? VariantHasProofField<Fields, Map & Record<B0, unknown> & Record<B1, unknown>, Deps, GenNames, PropNames, UnivAliases> extends true
    ? (<T0, T1>(
        ...args: [
          ...VariantCtorArgs<Fields, Map & Record<B0, T0> & Record<B1, T1>, Deps, GenNames, PropNames, UnivAliases>,
          prf: OwlProof<`${EnumName}.${VariantNameOf<RawVStr>}`>,
        ]
      ) => GadtCtorResult<RawVStr, Map & Record<B0, T0> & Record<B1, T1>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0, T1>(
          ...args: VariantCtorArgs<Fields, Map & Record<B0, T0> & Record<B1, T1>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<`${EnumName}.${VariantNameOf<RawVStr>}`> | null;
        readonly try: <T0, T1>(
          ...args: VariantCtorArgs<Fields, Map & Record<B0, T0> & Record<B1, T1>, Deps, GenNames, PropNames, UnivAliases>
        ) => GadtCtorResult<RawVStr, Map & Record<B0, T0> & Record<B1, T1>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : VariantCtorArgs<Fields, Map & Record<B0, any> & Record<B1, any>, Deps, GenNames, PropNames, UnivAliases> extends readonly []
      ? GadtCtorResult<RawVStr, Map & Record<B0, any> & Record<B1, any>, Deps, GenNames, PropNames, UnivAliases>
      : <T0, T1>(
          ...args: VariantCtorArgs<Fields, Map & Record<B0, T0> & Record<B1, T1>, Deps, GenNames, PropNames, UnivAliases>
        ) => GadtCtorResult<RawVStr, Map & Record<B0, T0> & Record<B1, T1>, Deps, GenNames, PropNames, UnivAliases>
  : never;

type GadtCtorVariant<
  EnumName extends string,
  RawVStr extends string,
  Map extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantTypeBinderNames<RawVStr, UnivAliases> extends readonly []
  ? GadtCtorBody<EnumName, RawVStr, Map, Deps, GenNames, PropNames, UnivAliases>
  : VariantTypeBinderNames<RawVStr, UnivAliases> extends readonly [infer B0 extends string]
    ? GadtCtorLocal1<EnumName, RawVStr, B0, Map, Deps, GenNames, PropNames, UnivAliases>
    : VariantTypeBinderNames<RawVStr, UnivAliases> extends readonly [infer B0 extends string, infer B1 extends string]
      ? GadtCtorLocal2<EnumName, RawVStr, B0, B1, Map, Deps, GenNames, PropNames, UnivAliases>
      : GadtCtorBody<EnumName, RawVStr, Map, Deps, GenNames, PropNames, UnivAliases>;

type GadtCtorNamespace<
  EnumName extends string,
  VariantsStr extends string,
  HeaderParamsStr extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = {
  readonly [RawVStr in SplitTopCommas<VariantsStr>[number] as VariantNameOf<RawVStr>]: GadtCtorVariant<
    EnumName,
    RawVStr,
    ExtendTMapWithGadt<
      EnumName,
      HeaderParamsStr,
      VariantsStr,
      TMap,
      Deps,
      GenNames,
      PropNames,
      UnivAliases
    > &
      AnyHeaderParamMap<ExtractParamNames<SplitTopCommas<HeaderParamsStr>>>,
    Deps,
    GenNames,
    PropNames,
    UnivAliases
  >;
};

type HeaderParamEntries<
  ParamsStr extends string,
  UnivAliases extends string,
  Items extends ReadonlyArray<string> = SplitTopCommas<ParamsStr>,
  Acc extends ReadonlyArray<{ readonly name: string; readonly ty: string }> = [],
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? Trim<H> extends `${infer N}:${infer Ty}`
    ? IsTypeUniverse<Trim<Ty>, UnivAliases> extends true
      ? HeaderParamEntries<ParamsStr, UnivAliases, T, Acc>
      : HeaderParamEntries<ParamsStr, UnivAliases, T, [...Acc, { readonly name: Trim<N>; readonly ty: Trim<Ty> }]>
    : HeaderParamEntries<ParamsStr, UnivAliases, T, Acc>
  : Acc;

type HeaderTypeParamNames<
  ParamsStr extends string,
  UnivAliases extends string,
  Items extends ReadonlyArray<string> = SplitTopCommas<ParamsStr>,
  Acc extends ReadonlyArray<string> = [],
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? Trim<H> extends `${infer N}:${infer Ty}`
    ? IsTypeUniverse<Trim<Ty>, UnivAliases> extends true
      ? HeaderTypeParamNames<ParamsStr, UnivAliases, T, [...Acc, Trim<N>]>
      : HeaderTypeParamNames<ParamsStr, UnivAliases, T, Acc>
    : HeaderTypeParamNames<ParamsStr, UnivAliases, T, Acc>
  : Acc;

type AnyFieldTypeMentions<
  Fields extends ReadonlyArray<string>,
  W extends string,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = Fields extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? IsErasedFieldType<Trim<ParamTypePart<H>>, GenNames, PropNames, UnivAliases> extends true
    ? AnyFieldTypeMentions<T, W, GenNames, PropNames, UnivAliases>
    : ContainsValueWord<ParamTypePart<H>, W> extends true
      ? true
      : AnyFieldTypeMentions<T, W, GenNames, PropNames, UnivAliases>
  : false;

type PromotedHeaderParams<
  Params extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  Fields extends ReadonlyArray<string>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = Params extends readonly [
  infer H extends { readonly name: string; readonly ty: string },
  ...infer T extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
]
  ? AnyFieldTypeMentions<Fields, H["name"], GenNames, PropNames, UnivAliases> extends true
    ? PromotedHeaderParams<T, Fields, GenNames, PropNames, UnivAliases>
    : [H, ...PromotedHeaderParams<T, Fields, GenNames, PropNames, UnivAliases>]
  : [];

type ResolvedHeaderParamTuple<
  Params extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Params extends readonly [
  infer H extends { readonly name: string; readonly ty: string },
  ...infer T extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
]
  ? [
      ResolveType<H["ty"], TMap, Deps, GenNames, PropNames, UnivAliases>,
      ...ResolvedHeaderParamTuple<T, TMap, Deps, GenNames, PropNames, UnivAliases>,
    ]
  : [];

type FieldsOrEmpty<S extends string> = Trim<S> extends "" ? [] : SplitTopCommas<S>;

type ParamEnumCtorFields<RawVStr extends string> =
  StripVariantReturnAnnotation<RawVStr> extends `${string}(${infer FStr})`
    ? FieldsOrEmpty<FStr>
    : [];

type ParamEnumCtorVName<RawVStr extends string> =
  StripVariantReturnAnnotation<RawVStr> extends `${infer VName}(${string})`
    ? Trim<VName>
    : Trim<StripVariantReturnAnnotation<RawVStr>>;

type ParamEnumCtorArgTypes<
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  BoundMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
  SkipBoolTypes extends string = never,
> = StripVariantReturnAnnotation<RawVStr> extends `${infer _VName}(${infer FStr})`
  ? PromotedHeaderParams<HeaderParams, FieldsOrEmpty<FStr>, GenNames, PropNames, UnivAliases> extends infer Promoted extends ReadonlyArray<{ readonly name: string; readonly ty: string }>
    ? [
        ...ResolvedHeaderParamTuple<Promoted, BoundMap, Deps, GenNames, PropNames, UnivAliases>,
        ...VariantCtorArgs<
          FieldsOrEmpty<FStr>,
          StripGadtMeta<BoundMap>,
          Deps,
          GenNames,
          PropNames,
          UnivAliases,
          never,
          SkipBoolTypes
        >,
      ]
    : never
  : PromotedHeaderParams<HeaderParams, [], GenNames, PropNames, UnivAliases> extends infer Promoted extends ReadonlyArray<{ readonly name: string; readonly ty: string }>
    ? ResolvedHeaderParamTuple<Promoted, BoundMap, Deps, GenNames, PropNames, UnivAliases>
    : never;

type ParamEnumCtorForMap<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  BoundMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = ParamEnumCtorArgTypes<RawVStr, HeaderParams, BoundMap, Deps, GenNames, PropNames, UnivAliases> extends infer Args extends ReadonlyArray<unknown>
  ? VariantHasProofField<
      ParamEnumCtorFields<RawVStr>,
      StripAppliedEnumMeta<BoundMap>,
      Deps,
      GenNames,
      PropNames,
      UnivAliases
    > extends true
    ? ((...args: [...Args, prf: OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`>]) => VariantUnionMember<RawVStr, BoundMap, Deps, GenNames, PropNames, UnivAliases, true>) & {
        readonly check: (...args: Args) => OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`> | null;
        readonly try: (...args: Args) => VariantUnionMember<RawVStr, BoundMap, Deps, GenNames, PropNames, UnivAliases, true> | null;
      }
    : Args extends readonly []
      ? VariantUnionMember<RawVStr, BoundMap, Deps, GenNames, PropNames, UnivAliases, true>
      : (...args: Args) => VariantUnionMember<RawVStr, BoundMap, Deps, GenNames, PropNames, UnivAliases, true>
  : never;

type ParamEnumCtorGen1<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TP0 extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantHasProofField<
  ParamEnumCtorFields<RawVStr>,
  StripAppliedEnumMeta<Omit<TMap, TP0> & Record<TP0, unknown>>,
  Deps,
  GenNames,
  PropNames,
  UnivAliases
> extends true
  ? (<T0>(
      ...args: [
        ...ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases, TP0>,
        prf: OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`>,
      ]
    ) => VariantUnionMember<RawVStr, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases, true>) & {
      readonly check: <T0>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases, TP0>
      ) => OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`> | null;
      readonly try: <T0>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases, TP0>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases, true> | null;
    }
  : ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0> & Record<TP0, unknown>, Deps, GenNames, PropNames, UnivAliases, TP0> extends readonly []
    ? VariantUnionMember<RawVStr, Omit<TMap, TP0> & Record<TP0, unknown>, Deps, GenNames, PropNames, UnivAliases, true>
    : <T0>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases, TP0>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases, true>;

type ParamEnumCtorGen2<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TP0 extends string,
  TP1 extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantHasProofField<
  ParamEnumCtorFields<RawVStr>,
  StripAppliedEnumMeta<Omit<TMap, TP0 | TP1> & Record<TP0, unknown> & Record<TP1, unknown>>,
  Deps,
  GenNames,
  PropNames,
  UnivAliases
> extends true
  ? (<T0, T1>(
      ...args: [
        ...ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1>,
        prf: OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`>,
      ]
    ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases, true>) & {
      readonly check: <T0, T1>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1>
      ) => OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`> | null;
      readonly try: <T0, T1>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases, true> | null;
    }
  : ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1> & Record<TP0, unknown> & Record<TP1, unknown>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1> extends readonly []
    ? VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1> & Record<TP0, unknown> & Record<TP1, unknown>, Deps, GenNames, PropNames, UnivAliases, true>
    : <T0, T1>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases, true>;

type ParamEnumCtorGen3<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TP0 extends string,
  TP1 extends string,
  TP2 extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantHasProofField<
  ParamEnumCtorFields<RawVStr>,
  StripAppliedEnumMeta<Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown>>,
  Deps,
  GenNames,
  PropNames,
  UnivAliases
> extends true
  ? (<T0, T1, T2>(
      ...args: [
        ...ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2>,
        prf: OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`>,
      ]
    ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases, true>) & {
      readonly check: <T0, T1, T2>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2>
      ) => OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`> | null;
      readonly try: <T0, T1, T2>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases, true> | null;
    }
  : ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2> extends readonly []
    ? VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown>, Deps, GenNames, PropNames, UnivAliases, true>
    : <T0, T1, T2>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases, true>;

type ParamEnumCtorGen4<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TP0 extends string,
  TP1 extends string,
  TP2 extends string,
  TP3 extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantHasProofField<
  ParamEnumCtorFields<RawVStr>,
  StripAppliedEnumMeta<Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown>>,
  Deps,
  GenNames,
  PropNames,
  UnivAliases
> extends true
  ? (<T0, T1, T2, T3>(
      ...args: [
        ...ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3>,
        prf: OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`>,
      ]
    ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases, true>) & {
      readonly check: <T0, T1, T2, T3>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3>
      ) => OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`> | null;
      readonly try: <T0, T1, T2, T3>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases, true> | null;
    }
  : ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3> extends readonly []
    ? VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown>, Deps, GenNames, PropNames, UnivAliases, true>
    : <T0, T1, T2, T3>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases, true>;

type ParamEnumCtorGen5<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TP0 extends string,
  TP1 extends string,
  TP2 extends string,
  TP3 extends string,
  TP4 extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantHasProofField<
  ParamEnumCtorFields<RawVStr>,
  StripAppliedEnumMeta<Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown>>,
  Deps,
  GenNames,
  PropNames,
  UnivAliases
> extends true
  ? (<T0, T1, T2, T3, T4>(
      ...args: [
        ...ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4>,
        prf: OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`>,
      ]
    ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases, true>) & {
      readonly check: <T0, T1, T2, T3, T4>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4>
      ) => OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`> | null;
      readonly try: <T0, T1, T2, T3, T4>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases, true> | null;
    }
  : ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4> extends readonly []
    ? VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown>, Deps, GenNames, PropNames, UnivAliases, true>
    : <T0, T1, T2, T3, T4>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases, true>;

type ParamEnumCtorGen6<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TP0 extends string,
  TP1 extends string,
  TP2 extends string,
  TP3 extends string,
  TP4 extends string,
  TP5 extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantHasProofField<
  ParamEnumCtorFields<RawVStr>,
  StripAppliedEnumMeta<Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown> & Record<TP5, unknown>>,
  Deps,
  GenNames,
  PropNames,
  UnivAliases
> extends true
  ? (<T0, T1, T2, T3, T4, T5>(
      ...args: [
        ...ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5>,
        prf: OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`>,
      ]
    ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases, true>) & {
      readonly check: <T0, T1, T2, T3, T4, T5>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5>
      ) => OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`> | null;
      readonly try: <T0, T1, T2, T3, T4, T5>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases, true> | null;
    }
  : ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown> & Record<TP5, unknown>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> extends readonly []
    ? VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown> & Record<TP5, unknown>, Deps, GenNames, PropNames, UnivAliases, true>
    : <T0, T1, T2, T3, T4, T5>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases, true>;

type ParamEnumCtorGen7<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TP0 extends string,
  TP1 extends string,
  TP2 extends string,
  TP3 extends string,
  TP4 extends string,
  TP5 extends string,
  TP6 extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantHasProofField<
  ParamEnumCtorFields<RawVStr>,
  StripAppliedEnumMeta<Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown> & Record<TP5, unknown> & Record<TP6, unknown>>,
  Deps,
  GenNames,
  PropNames,
  UnivAliases
> extends true
  ? (<T0, T1, T2, T3, T4, T5, T6>(
      ...args: [
        ...ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6>,
        prf: OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`>,
      ]
    ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases, true>) & {
      readonly check: <T0, T1, T2, T3, T4, T5, T6>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6>
      ) => OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`> | null;
      readonly try: <T0, T1, T2, T3, T4, T5, T6>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases, true> | null;
    }
  : ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown> & Record<TP5, unknown> & Record<TP6, unknown>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> extends readonly []
    ? VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown> & Record<TP5, unknown> & Record<TP6, unknown>, Deps, GenNames, PropNames, UnivAliases, true>
    : <T0, T1, T2, T3, T4, T5, T6>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases, true>;

type ParamEnumCtorGen8<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TP0 extends string,
  TP1 extends string,
  TP2 extends string,
  TP3 extends string,
  TP4 extends string,
  TP5 extends string,
  TP6 extends string,
  TP7 extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = VariantHasProofField<
  ParamEnumCtorFields<RawVStr>,
  StripAppliedEnumMeta<Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown> & Record<TP5, unknown> & Record<TP6, unknown> & Record<TP7, unknown>>,
  Deps,
  GenNames,
  PropNames,
  UnivAliases
> extends true
  ? (<T0, T1, T2, T3, T4, T5, T6, T7>(
      ...args: [
        ...ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7>,
        prf: OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`>,
      ]
    ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases, true>) & {
      readonly check: <T0, T1, T2, T3, T4, T5, T6, T7>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7>
      ) => OwlProof<`${EnumName}.${ParamEnumCtorVName<RawVStr>}`> | null;
      readonly try: <T0, T1, T2, T3, T4, T5, T6, T7>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases, true> | null;
    }
  : ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown> & Record<TP5, unknown> & Record<TP6, unknown> & Record<TP7, unknown>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> extends readonly []
    ? VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, unknown> & Record<TP1, unknown> & Record<TP2, unknown> & Record<TP3, unknown> & Record<TP4, unknown> & Record<TP5, unknown> & Record<TP6, unknown> & Record<TP7, unknown>, Deps, GenNames, PropNames, UnivAliases, true>
    : <T0, T1, T2, T3, T4, T5, T6, T7>(
        ...args: ParamEnumCtorArgTypes<RawVStr, HeaderParams, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7>
      ) => VariantUnionMember<RawVStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases, true>;

type BuildParamEnumVariantCtor<
  EnumName extends string,
  RawVStr extends string,
  HeaderParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TypeParamNames extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = TypeParamNames extends readonly [infer TP0 extends string]
  ? ParamEnumCtorGen1<EnumName, RawVStr, HeaderParams, TP0, TMap, Deps, GenNames, PropNames, UnivAliases>
  : TypeParamNames extends readonly [infer TP0 extends string, infer TP1 extends string]
    ? ParamEnumCtorGen2<EnumName, RawVStr, HeaderParams, TP0, TP1, TMap, Deps, GenNames, PropNames, UnivAliases>
    : TypeParamNames extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string]
      ? ParamEnumCtorGen3<EnumName, RawVStr, HeaderParams, TP0, TP1, TP2, TMap, Deps, GenNames, PropNames, UnivAliases>
      : TypeParamNames extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string]
        ? ParamEnumCtorGen4<EnumName, RawVStr, HeaderParams, TP0, TP1, TP2, TP3, TMap, Deps, GenNames, PropNames, UnivAliases>
      : TypeParamNames extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string]
        ? ParamEnumCtorGen5<EnumName, RawVStr, HeaderParams, TP0, TP1, TP2, TP3, TP4, TMap, Deps, GenNames, PropNames, UnivAliases>
      : TypeParamNames extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string, infer TP5 extends string]
        ? ParamEnumCtorGen6<EnumName, RawVStr, HeaderParams, TP0, TP1, TP2, TP3, TP4, TP5, TMap, Deps, GenNames, PropNames, UnivAliases>
      : TypeParamNames extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string, infer TP5 extends string, infer TP6 extends string]
        ? ParamEnumCtorGen7<EnumName, RawVStr, HeaderParams, TP0, TP1, TP2, TP3, TP4, TP5, TP6, TMap, Deps, GenNames, PropNames, UnivAliases>
      : TypeParamNames extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string, infer TP5 extends string, infer TP6 extends string, infer TP7 extends string]
        ? ParamEnumCtorGen8<EnumName, RawVStr, HeaderParams, TP0, TP1, TP2, TP3, TP4, TP5, TP6, TP7, TMap, Deps, GenNames, PropNames, UnivAliases>
      : ParamEnumCtorForMap<EnumName, RawVStr, HeaderParams, TMap, Deps, GenNames, PropNames, UnivAliases>;

type ParamEnumCtorNamespace<
  EnumName extends string,
  Variants extends ReadonlyArray<string>,
  ParamsStr extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = {
  readonly [RawVStr in Variants[number] as StripVariantReturnAnnotation<RawVStr> extends `${infer VName}(${string})`
    ? Trim<VName>
    : StripVariantReturnAnnotation<RawVStr>]: BuildParamEnumVariantCtor<
      EnumName,
      RawVStr,
      HeaderParamEntries<ParamsStr, UnivAliases>,
      HeaderTypeParamNames<ParamsStr, UnivAliases>,
      TMap,
      Deps,
      GenNames,
      PropNames,
      UnivAliases
    >;
};

// ============================================================================
// 5. Function Signature Extraction (Data Params vs Type Params vs Proof Params)
// ============================================================================

type IsTypeUniverse<T extends string, UnivAliases extends string = never> =
  UnwrapOuterParens<T> extends infer U extends string
    ? U extends "Type" | "Prop" | `Type(${string})` | `Sort(${string})` | UnivAliases
      ? true
      : U extends `${string}->${infer Cod}`
        ? IsTypeUniverse<Cod, UnivAliases>
        : false
    : false;

type StripArrows<T extends string> = ReplaceChar<ReplaceChar<T, "->", " ">, "=>", " ">;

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

type IsBracedEqType<Inner extends string> =
  Inner extends `${string}|${string}`
    ? false
    : Inner extends `${infer BeforeColon}:${string}`
      ? BeforeColon extends `${string}==${string}`
        ? true
        : false
      : false;

type ParseConditionalTypeParts<S extends string> =
  Trim<S> extends `if${infer AfterIf}`
    ? AfterIf extends ""
      ? "__owl_not_conditional__"
      : AfterIf extends `${infer First}${string}`
        ? IsWordChar<First> extends true
          ? "__owl_not_conditional__"
          : Trim<AfterIf> extends `${infer Cond}{${infer AfterThen}`
            ? SkipBraceBlock<AfterThen> extends [infer ThenStr extends string, infer AfterClose extends string]
              ? Trim<AfterClose> extends `else${infer ElseRest}`
                ? Trim<ElseRest> extends `{${infer AfterElse}`
                  ? SkipBraceBlock<AfterElse> extends [infer ElseStr extends string, infer Final extends string]
                    ? Trim<Final> extends "" ? [Trim<Cond>, Trim<ThenStr>, Trim<ElseStr>] : "__owl_not_conditional__"
                    : "__owl_not_conditional__"
                  : "__owl_not_conditional__"
                : "__owl_not_conditional__"
              : "__owl_not_conditional__"
            : "__owl_not_conditional__"
        : "__owl_not_conditional__"
    : "__owl_not_conditional__";

type ParseConditionalType<S extends string> =
  ParseConditionalTypeParts<S> extends [infer _Cond extends string, infer ThenStr extends string, infer ElseStr extends string]
    ? [ThenStr, ElseStr]
    : "__owl_not_conditional__";

type ReplaceTypeWord<
  S extends string,
  W extends string,
  R extends string,
  AtBoundary extends boolean = true,
  Acc extends string = "",
> = S extends ""
  ? Acc
  : AtBoundary extends true
    ? S extends `${W}${infer After}`
      ? EndsAtWordBoundary<After> extends true
        ? ReplaceTypeWord<After, W, R, false, `${Acc}${R}`>
        : S extends `${infer C}${infer Rest}`
          ? ReplaceTypeWord<Rest, W, R, IsWordChar<C> extends true ? false : true, `${Acc}${C}`>
          : Acc
      : S extends `${infer C}${infer Rest}`
        ? ReplaceTypeWord<Rest, W, R, IsWordChar<C> extends true ? false : true, `${Acc}${C}`>
        : Acc
    : S extends `${infer C}${infer Rest}`
      ? ReplaceTypeWord<Rest, W, R, IsWordChar<C> extends true ? false : true, `${Acc}${C}`>
      : Acc;

type SubstituteAliasBody<
  Body extends string,
  Params extends ReadonlyArray<string>,
  ArgsRaw extends ReadonlyArray<string>,
  Acc extends string = Body,
> = Params extends readonly [infer P extends string, ...infer PT extends ReadonlyArray<string>]
  ? ArgsRaw extends readonly [infer A extends string, ...infer AT extends ReadonlyArray<string>]
    ? SubstituteAliasBody<Body, PT, AT, ReplaceTypeWord<Acc, Trim<P>, Trim<A>>>
    : SubstituteAliasBody<Body, PT, [], Acc>
  : Acc;

type ReplicateAnyArgs<
  Params extends ReadonlyArray<string>,
  Acc extends ReadonlyArray<string> = [],
> = Params extends readonly [string, ...infer T extends ReadonlyArray<string>]
  ? ReplicateAnyArgs<T, [...Acc, "__owlWildcard__"]>
  : Acc;

type ExtendTMapWithGadt<
  Name extends string,
  ParamsStr extends string,
  VariantsStr extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = (TMap &
  Record<
    `__owlGadt_${Name}`,
    { readonly params: ExtractParamNames<SplitTopCommas<ParamsStr>>; readonly variants: VariantsStr }
  >) extends infer MetaMap extends Record<string, unknown>
  ? MetaMap &
      Record<
        Name,
        GadtAppliedUnion<
          SplitTopCommas<VariantsStr>,
          ExtractParamNames<SplitTopCommas<ParamsStr>>,
          ReplicateAnyArgs<ExtractParamNames<SplitTopCommas<ParamsStr>>>,
          MetaMap,
          Deps,
          GenNames | Name,
          PropNames,
          UnivAliases
        >
      >
  : never;

type ParamAliasProof<
  RhsStr extends string,
  ParamsStr extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = Trim<RhsStr> extends "Prop" | "Sort(0)"
  ? true
  : IsProofAnnotation<
      RhsStr,
      GenNames,
      PropNames,
      ParamBoolVars<SplitTopCommas<ParamsStr>, TMap, Deps, GenNames, PropNames, UnivAliases>
    >;

type ParamBoolVars<
  Items extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
  Acc extends string = never,
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? Trim<H> extends `${infer N}:${infer Ty}`
    ? IsBoolTypeStr<Trim<Ty>, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
      ? ParamBoolVars<T, TMap, Deps, GenNames, PropNames, UnivAliases, Acc | Trim<N>>
      : ParamBoolVars<T, TMap, Deps, GenNames, PropNames, UnivAliases, Acc>
    : ParamBoolVars<T, TMap, Deps, GenNames, PropNames, UnivAliases, Acc>
  : Acc;

type IsAllProofRecordFields<
  Fields extends ReadonlyArray<string>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
  BoolVars extends string,
> = Fields extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? H extends `${string}:${infer V}`
    ? Trim<V> extends `${string}|${string}`
      ? false
      : IsProofAnnotation<Trim<V>, GenNames, PropNames, BoolVars> extends true
        ? T extends readonly []
          ? true
          : IsAllProofRecordFields<T, GenNames, PropNames, UnivAliases, BoolVars>
        : false
    : false
  : false;

type IsProofAnnotation<
  T extends string,
  GenNames extends string = never,
  PropNames extends string = never,
  BoolVars extends string = never,
> = UnwrapOuterParens<T> extends infer U extends string
  ? ParseConditionalType<U> extends [infer ThenStr extends string, infer ElseStr extends string]
    ? IsProofAnnotation<ThenStr, GenNames, PropNames, BoolVars> extends true
      ? IsProofAnnotation<ElseStr, GenNames, PropNames, BoolVars> extends true
        ? true
        : false
      : false
    : U extends "true" | "false" | PropNames | BoolVars
      ? true
      : U extends `{${infer Inner}}`
        ? IsBracedEqType<Inner> extends true
          ? true
          : IsAllProofRecordFields<SplitTopCommas<Inner>, GenNames, PropNames, never, BoolVars>
        : U extends `${string}->${infer Cod}`
          ? IsProofAnnotation<Cod, GenNames, PropNames, BoolVars>
          : HasInequalityOrLogic<U> extends true
            ? true
            : U extends `${infer Head}(${string})`
              ? Trim<Head> extends ""
                ? false
                : Trim<Head> extends PropNames
                  ? true
                  : IsParameterizedDataType<U, GenNames, PropNames> extends true
                    ? false
                    : true
              : false
  : false;

type MatchesRecoverableIndexArg<ArgStr extends string, TargetVar extends string> =
  Trim<ArgStr> extends TargetVar
    ? true
    : Trim<ArgStr> extends `${infer L}+${infer R}`
      ? Trim<L> extends TargetVar
        ? Trim<R> extends `${number}n` | `${number}`
          ? true
          : false
        : Trim<R> extends TargetVar
          ? Trim<L> extends `${number}n` | `${number}`
            ? true
            : false
          : false
      : false;

type AnyArgMatchesIndexVar<
  Args extends ReadonlyArray<string>,
  TargetVar extends string,
> = Args extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? MatchesRecoverableIndexArg<H, TargetVar> extends true
    ? true
    : AnyArgMatchesIndexVar<T, TargetVar>
  : false;

type FindAliasParamArg<
  Param extends string,
  Params extends ReadonlyArray<string>,
  Args extends ReadonlyArray<string>,
> = Params extends readonly [infer P extends string, ...infer PT extends ReadonlyArray<string>]
  ? Args extends readonly [infer A extends string, ...infer AT extends ReadonlyArray<string>]
    ? Trim<P> extends Param
      ? A
      : FindAliasParamArg<Param, PT, AT>
    : ""
  : "";

type AnyBodyArgRecoversTarget<
  BodyArgs extends ReadonlyArray<string>,
  AliasParams extends ReadonlyArray<string>,
  CallerArgs extends ReadonlyArray<string>,
  TargetVar extends string,
> = BodyArgs extends readonly [infer B extends string, ...infer BT extends ReadonlyArray<string>]
  ? Trim<B> extends `${infer P}+${infer Off}`
    ? FindAliasParamArg<Trim<P>, AliasParams, CallerArgs> extends infer CallerArg extends string
      ? CallerArg extends ""
        ? AnyBodyArgRecoversTarget<BT, AliasParams, CallerArgs, TargetVar>
        : MatchesRecoverableIndexArg<`${CallerArg}+${Off}`, TargetVar> extends true
          ? true
          : AnyBodyArgRecoversTarget<BT, AliasParams, CallerArgs, TargetVar>
      : AnyBodyArgRecoversTarget<BT, AliasParams, CallerArgs, TargetVar>
    : FindAliasParamArg<Trim<B>, AliasParams, CallerArgs> extends infer CallerArg extends string
      ? CallerArg extends ""
        ? AnyBodyArgRecoversTarget<BT, AliasParams, CallerArgs, TargetVar>
        : MatchesRecoverableIndexArg<CallerArg, TargetVar> extends true
          ? true
          : AnyBodyArgRecoversTarget<BT, AliasParams, CallerArgs, TargetVar>
      : AnyBodyArgRecoversTarget<BT, AliasParams, CallerArgs, TargetVar>
  : false;

type AliasBodyRecoversTarget<
  Body extends string,
  AliasParams extends ReadonlyArray<string>,
  CallerArgs extends ReadonlyArray<string>,
  TargetVar extends string,
  GenNames extends string,
  PropNames extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  UnivAliases extends string,
> = Trim<Body> extends `${infer BHead}(${infer BArgs})`
  ? Trim<BHead> extends keyof TMap
    ? TMap[Trim<BHead>] extends {
        readonly __owlAliasParams: infer NestedParams extends ReadonlyArray<string>;
        readonly __owlAliasBody: infer NestedBody extends string;
      }
      ? AnyBodyArgRecoversTarget<SplitTopCommas<BArgs>, AliasParams, CallerArgs, TargetVar> extends true
        ? true
        : false
      : Trim<BHead> extends PropNames | ""
        ? false
        : IsParameterizedDataType<`${Trim<BHead>}(${BArgs})`, GenNames, PropNames> extends true
          ? AnyBodyArgRecoversTarget<SplitTopCommas<BArgs>, AliasParams, CallerArgs, TargetVar>
          : AnyBodyArgRecoversTarget<SplitTopCommas<BArgs>, AliasParams, CallerArgs, TargetVar>
    : IsParameterizedDataType<`${Trim<BHead>}(${BArgs})`, GenNames, PropNames> extends true
      ? AnyBodyArgRecoversTarget<SplitTopCommas<BArgs>, AliasParams, CallerArgs, TargetVar>
      : AnyBodyArgRecoversTarget<SplitTopCommas<BArgs>, AliasParams, CallerArgs, TargetVar>
  : false;

type CanRecoverImplicitInExplicitParams<
  TargetVar extends string,
  ExplicitParams extends ReadonlyArray<string>,
  GenNames extends string,
  AliasGenNames extends string,
  PropNames extends string,
  TMap extends Record<string, unknown> = {},
  Deps extends Record<string, unknown> = {},
  UnivAliases extends string = never,
> = ExplicitParams extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? H extends `${string}:${infer RawPTy}`
    ? UnwrapOuterParens<RawPTy> extends `${infer Head}(${infer InnerArgs})`
      ? Trim<Head> extends keyof TMap
        ? TMap[Trim<Head>] extends {
            readonly __owlAliasParams: infer AP extends ReadonlyArray<string>;
            readonly __owlAliasBody: infer AB extends string;
          }
          ? AliasBodyRecoversTarget<AB, AP, SplitTopCommas<InnerArgs>, TargetVar, GenNames, PropNames, TMap, Deps, UnivAliases> extends true
            ? true
            : CanRecoverImplicitInExplicitParams<TargetVar, T, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases>
          : Trim<Head> extends AliasGenNames | PropNames | ""
            ? CanRecoverImplicitInExplicitParams<TargetVar, T, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases>
            : IsParameterizedDataType<UnwrapOuterParens<RawPTy>, GenNames, PropNames> extends true
              ? AnyArgMatchesIndexVar<SplitTopCommas<InnerArgs>, TargetVar> extends true
                ? true
                : CanRecoverImplicitInExplicitParams<TargetVar, T, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases>
              : CanRecoverImplicitInExplicitParams<TargetVar, T, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases>
        : Trim<Head> extends AliasGenNames | PropNames | ""
          ? CanRecoverImplicitInExplicitParams<TargetVar, T, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases>
          : IsParameterizedDataType<UnwrapOuterParens<RawPTy>, GenNames, PropNames> extends true
            ? AnyArgMatchesIndexVar<SplitTopCommas<InnerArgs>, TargetVar> extends true
              ? true
              : CanRecoverImplicitInExplicitParams<TargetVar, T, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases>
            : CanRecoverImplicitInExplicitParams<TargetVar, T, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases>
      : CanRecoverImplicitInExplicitParams<TargetVar, T, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases>
    : CanRecoverImplicitInExplicitParams<TargetVar, T, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases>
  : false;

type IsBoolTypeStr<
  PTy extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = UnwrapOuterParens<PTy> extends "Bool"
  ? true
  : [ResolveType<PTy, TMap, Deps, GenNames, PropNames, UnivAliases>] extends [boolean]
    ? [boolean] extends [ResolveType<PTy, TMap, Deps, GenNames, PropNames, UnivAliases>]
      ? true
      : false
    : false;

type BoolProjectionPaths<
  Prefix extends string,
  R,
  Depth extends ReadonlyArray<unknown> = [],
> = Depth["length"] extends 8
  ? never
  : R extends boolean
    ? Prefix
    : R extends object
      ? {
          [K in Extract<keyof R, string>]: BoolProjectionPaths<`${Prefix}.${K}`, R[K], [...Depth, unknown]>;
        }[Extract<keyof R, string>]
      : never;

type BoolProjectionVars<
  ParamName extends string,
  PTy extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
> = ResolveType<Trim<PTy>, TMap, Deps, GenNames, PropNames, UnivAliases> extends infer R
  ? R extends boolean
    ? ParamName
    : BoolProjectionPaths<ParamName, R>
  : never;

type BoolVarsAfterParam<
  ParamName extends string,
  PTy extends string,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
  BoolVars extends string,
> = (
  | (IsBoolTypeStr<PTy, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
      ? BoolVars | ParamName
      : BoolVars)
  | BoolProjectionVars<ParamName, PTy, TMap, Deps, GenNames, PropNames, UnivAliases>
);

type ClassifyParams<
  Items extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
  TypeParamNames extends ReadonlyArray<string> = [],
  DataParams extends ReadonlyArray<{ readonly name: string; readonly ty: string }> = [],
  HasProof extends boolean = false,
  BoolVars extends string = never,
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? H extends `${infer PName}:${infer PTy}`
    ? IsTypeUniverse<Trim<PTy>, UnivAliases> extends true
      ? UnwrapOuterParens<PTy> extends `${string}->${string}`
        ? ClassifyParams<T, TMap, Deps, GenNames, PropNames, UnivAliases, TypeParamNames, DataParams, HasProof, BoolVars>
        : ClassifyParams<
            T,
            TMap,
            Deps,
            GenNames,
            Trim<PTy> extends "Prop" | "Sort(0)" ? PropNames | Trim<PName> : PropNames,
            UnivAliases,
            [...TypeParamNames, Trim<PName>],
            DataParams,
            HasProof,
            BoolVars
          >
      : IsProofAnnotation<Trim<PTy>, GenNames, PropNames, BoolVars> extends true
        ? ClassifyParams<T, TMap, Deps, GenNames, PropNames, UnivAliases, TypeParamNames, DataParams, true, BoolVars>
        : ClassifyParams<
            T,
            TMap,
            Deps,
            GenNames,
            PropNames,
            UnivAliases,
            TypeParamNames,
            [...DataParams, { readonly name: Trim<PName>; readonly ty: Trim<PTy> }],
            HasProof,
            BoolVarsAfterParam<
              Trim<PName>,
              Trim<PTy>,
              TMap,
              Deps,
              GenNames,
              PropNames,
              UnivAliases,
              BoolVars
            >
          >
    : ClassifyParams<T, TMap, Deps, GenNames, PropNames, UnivAliases, TypeParamNames, DataParams, HasProof, BoolVars>
  : {
      readonly typeParams: TypeParamNames;
      readonly dataParams: DataParams;
      readonly hasProof: HasProof;
    };

type BeforeFirstSemi<S extends string> = S extends `${infer H};${infer _T}` ? H : S;

type LetInitMentionsAfterW<AfterW extends string, W extends string> =
  TrimLeft<AfterW> extends `=${infer Init}`
    ? ContainsValueWord<BeforeFirstSemi<Init>, W>
    : TrimLeft<AfterW> extends `:${infer Rest}`
      ? Rest extends `${string}=${infer Init}`
        ? ContainsValueWord<BeforeFirstSemi<Init>, W>
        : false
      : false;

type LetBinderBranch<AfterLet extends string, W extends string> =
  TrimLeft<AfterLet> extends `${W}${infer AfterW}`
    ? AfterW extends ""
      ? "shadowed"
      : AfterW extends `${infer C}${string}`
        ? IsWordChar<C> extends true
          ? "notbinder"
          : LetInitMentionsAfterW<AfterW, W> extends true
            ? "used-in-init"
            : "shadowed"
        : "shadowed"
    : "notbinder";

type EndsWithWordChar<S extends string> =
  S extends "" ? false :
  S extends `${infer C}${infer R}` ? (R extends "" ? IsWordChar<C> : EndsWithWordChar<R>) : false;

type PatternBindsWord<Pattern extends string, W extends string> =
  Trim<Pattern> extends `${string}(${infer Inner})`
    ? SplitTopCommas<Inner> extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
      ? Trim<H> extends W
        ? true
        : PatternBindsWord<`(${SplitTopCommas<Inner>[number] & string})`, W>
      : false
    : false;

type TrimmedMembersContain<
  Items extends ReadonlyArray<string>,
  W extends string,
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? Trim<H> extends W
    ? true
    : TrimmedMembersContain<T, W>
  : false;

type PatternBindingsContain<Pattern extends string, W extends string> =
  Trim<Pattern> extends `${string}(${infer Inner})`
    ? TrimmedMembersContain<SplitTopCommas<Inner>, W>
    : false;

type MatchCaseContributes<CaseStr extends string, W extends string> =
  Trim<CaseStr> extends `case${infer CaseRest}`
    ? Trim<CaseRest> extends `${infer Pattern}=>${infer Body}`
      ? PatternBindingsContain<Pattern, W> extends true
        ? false
        : ContainsBodyValueWord<Body, W>
      : false
    : false;

type MatchCasesContribute<
  Cases extends ReadonlyArray<string>,
  W extends string,
> = Cases extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? MatchCaseContributes<H, W> extends true
    ? true
    : MatchCasesContribute<T, W>
  : false;

type ContainsMatchExprValueWord<
  BeforeMatch extends string,
  AfterMatch extends string,
  W extends string,
> = ContainsBodyValueWord<BeforeMatch, W> extends true
  ? true
  : AfterMatch extends `${infer Scrutinee}{${infer CasesAndRest}`
    ? SkipBraceBlock<CasesAndRest> extends [infer CasesInner extends string, infer Rest extends string]
      ? ContainsBodyValueWord<Scrutinee, W> extends true
        ? true
        : MatchCasesContribute<SplitTopCommas<CasesInner>, W> extends true
          ? true
          : ContainsBodyValueWord<Rest, W>
      : false
    : ContainsBodyValueWord<AfterMatch, W>;

type ContainsMatchValueWord<S extends string, W extends string> =
  S extends `${infer Before}match${infer After}`
    ? EndsWithWordChar<Before> extends true
      ? ContainsValueWord<`${Before}match`, W> extends true
        ? true
        : ContainsMatchValueWord<After, W>
      : After extends ""
        ? ContainsValueWord<S, W>
        : After extends `${infer C}${string}`
          ? IsWordChar<C> extends true
            ? ContainsValueWord<`${Before}match`, W> extends true
              ? true
              : ContainsMatchValueWord<After, W>
            : ContainsMatchExprValueWord<Before, After, W>
          : ContainsValueWord<S, W>
    : ContainsValueWord<S, W>;

type ContainsBodyValueWord<S extends string, W extends string> =
  S extends `${infer Before}let${infer After}`
    ? ContainsValueWord<Before, W> extends true
      ? true
      : LetBinderBranch<After, W> extends "used-in-init"
        ? true
        : LetBinderBranch<After, W> extends "shadowed"
          ? false
          : ContainsBodyValueWord<After, W>
    : ContainsMatchValueWord<S, W>;

type ExtractImplicitInfo<
  Items extends ReadonlyArray<string>,
  ExplicitItems extends ReadonlyArray<string>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  AliasGenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
  TypeParams extends ReadonlyArray<string> = [],
  PromotedData extends ReadonlyArray<{ readonly name: string; readonly ty: string }> = [],
  HasProof extends boolean = false,
  BoolVars extends string = never,
  BodyText extends string = "",
  RetText extends string = "",
> = Items extends readonly [infer H extends string, ...infer T extends ReadonlyArray<string>]
  ? H extends `${infer PName}:${infer PTy}`
    ? IsTypeUniverse<Trim<PTy>, UnivAliases> extends true
      ? UnwrapOuterParens<PTy> extends `${string}->${string}`
        ? ExtractImplicitInfo<T, ExplicitItems, TMap, Deps, GenNames, AliasGenNames, PropNames, UnivAliases, TypeParams, PromotedData, HasProof, BoolVars, BodyText, RetText>
        : ExtractImplicitInfo<
            T,
            ExplicitItems,
            TMap,
            Deps,
            GenNames,
            AliasGenNames,
            Trim<PTy> extends "Prop" | "Sort(0)" ? PropNames | Trim<PName> : PropNames,
            UnivAliases,
            [...TypeParams, Trim<PName>],
            PromotedData,
            HasProof,
            BoolVars,
            BodyText,
            RetText
          >
      : IsProofAnnotation<Trim<PTy>, GenNames, PropNames, BoolVars> extends true
        ? ExtractImplicitInfo<T, ExplicitItems, TMap, Deps, GenNames, AliasGenNames, PropNames, UnivAliases, TypeParams, PromotedData, true, BoolVars, BodyText, RetText>
        : CanRecoverImplicitInExplicitParams<Trim<PName>, ExplicitItems, GenNames, AliasGenNames, PropNames, TMap, Deps, UnivAliases> extends true
          ? ExtractImplicitInfo<
              T,
              ExplicitItems,
              TMap,
              Deps,
              GenNames,
              AliasGenNames,
              PropNames,
              UnivAliases,
              TypeParams,
              PromotedData,
              HasProof,
              IsBoolTypeStr<Trim<PTy>, TMap, Deps, GenNames, PropNames, UnivAliases> extends true ? BoolVars | Trim<PName> : BoolVars,
              BodyText,
              RetText
            >
          : (
              TypeMentionsRuntimeVar<RetText, Trim<PName>, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
                ? true
                : AnyExplicitParamMentions<ExplicitItems, Trim<PName>, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
                  ? true
                  : AnyItemTypePartMentions<T, Trim<PName>, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
                    ? true
                    : ContainsBodyValueWord<BodyText, Trim<PName>> extends true
                      ? true
                      : false
            ) extends true
            ? ExtractImplicitInfo<
                T,
                ExplicitItems,
                TMap,
                Deps,
                GenNames,
                AliasGenNames,
                PropNames,
                UnivAliases,
                TypeParams,
                [...PromotedData, { readonly name: Trim<PName>; readonly ty: Trim<PTy> }],
                HasProof,
                IsBoolTypeStr<Trim<PTy>, TMap, Deps, GenNames, PropNames, UnivAliases> extends true ? BoolVars | Trim<PName> : BoolVars,
                BodyText,
                RetText
              >
            : ExtractImplicitInfo<T, ExplicitItems, TMap, Deps, GenNames, AliasGenNames, PropNames, UnivAliases, TypeParams, PromotedData, HasProof, BoolVars, BodyText, RetText>
    : ExtractImplicitInfo<T, ExplicitItems, TMap, Deps, GenNames, AliasGenNames, PropNames, UnivAliases, TypeParams, PromotedData, HasProof, BoolVars, BodyText, RetText>
  : { readonly typeParams: TypeParams; readonly promotedData: PromotedData; readonly hasProof: HasProof; readonly boolVars: BoolVars };

type BuildDataTuple<
  Params extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
  TMap extends Record<string, unknown>,
  Deps extends Record<string, unknown>,
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
> = Params extends readonly [
  infer H extends { readonly name: string; readonly ty: string },
  ...infer T extends ReadonlyArray<{ readonly name: string; readonly ty: string }>,
]
  ? [ResolveType<H["ty"], TMap, Deps, GenNames, PropNames, UnivAliases>, ...BuildDataTuple<T, TMap, Deps, GenNames, PropNames, UnivAliases>]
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
  PropNames extends string = never,
  UnivAliases extends string = never,
> = Classified["hasProof"] extends true
  ? Classified["typeParams"] extends readonly [infer TP0 extends string]
    ? (<T0>(
        ...args: [...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<FnName> | null;
        readonly try: <T0>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases>
        ) => ResolveType<RetStr, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string]
    ? (<T0, T1>(
        ...args: [...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0, T1>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<FnName> | null;
        readonly try: <T0, T1>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases>
        ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string]
    ? (<T0, T1, T2>(
        ...args: [...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0, T1, T2>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<FnName> | null;
        readonly try: <T0, T1, T2>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases>
        ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string]
    ? (<T0, T1, T2, T3>(
        ...args: [...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0, T1, T2, T3>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<FnName> | null;
        readonly try: <T0, T1, T2, T3>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases>
        ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string]
    ? (<T0, T1, T2, T3, T4>(
        ...args: [...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0, T1, T2, T3, T4>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<FnName> | null;
        readonly try: <T0, T1, T2, T3, T4>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases>
        ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string, infer TP5 extends string]
    ? (<T0, T1, T2, T3, T4, T5>(
        ...args: [...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0, T1, T2, T3, T4, T5>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<FnName> | null;
        readonly try: <T0, T1, T2, T3, T4, T5>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases>
        ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string, infer TP5 extends string, infer TP6 extends string]
    ? (<T0, T1, T2, T3, T4, T5, T6>(
        ...args: [...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0, T1, T2, T3, T4, T5, T6>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<FnName> | null;
        readonly try: <T0, T1, T2, T3, T4, T5, T6>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases>
        ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string, infer TP5 extends string, infer TP6 extends string, infer TP7 extends string]
    ? (<T0, T1, T2, T3, T4, T5, T6, T7>(
        ...args: [...BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases>) & {
        readonly check: <T0, T1, T2, T3, T4, T5, T6, T7>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases>
        ) => OwlProof<FnName> | null;
        readonly try: <T0, T1, T2, T3, T4, T5, T6, T7>(
          ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases>
        ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases> | null;
      }
    : ((
        ...args: [...BuildDataTuple<Classified["dataParams"], TMap, Deps, GenNames, PropNames, UnivAliases>, prf: OwlProof<FnName>]
      ) => ResolveType<RetStr, TMap, Deps, GenNames, PropNames, UnivAliases>) & {
      readonly check: (...args: BuildDataTuple<Classified["dataParams"], TMap, Deps, GenNames, PropNames, UnivAliases>) => OwlProof<FnName> | null;
      readonly try: (...args: BuildDataTuple<Classified["dataParams"], TMap, Deps, GenNames, PropNames, UnivAliases>) => ResolveType<RetStr, TMap, Deps, GenNames, PropNames, UnivAliases> | null;
    }
  : Classified["typeParams"] extends readonly [infer TP0 extends string]
    ? <T0>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases>
      ) => ResolveType<RetStr, Omit<TMap, TP0> & Record<TP0, T0>, Deps, GenNames, PropNames, UnivAliases>
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string]
    ? <T0, T1>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases>
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1> & Record<TP0, T0> & Record<TP1, T1>, Deps, GenNames, PropNames, UnivAliases>
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string]
    ? <T0, T1, T2>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases>
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2>, Deps, GenNames, PropNames, UnivAliases>
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string]
    ? <T0, T1, T2, T3>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases>
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3>, Deps, GenNames, PropNames, UnivAliases>
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string]
    ? <T0, T1, T2, T3, T4>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases>
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4>, Deps, GenNames, PropNames, UnivAliases>
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string, infer TP5 extends string]
    ? <T0, T1, T2, T3, T4, T5>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases>
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5>, Deps, GenNames, PropNames, UnivAliases>
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string, infer TP5 extends string, infer TP6 extends string]
    ? <T0, T1, T2, T3, T4, T5, T6>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases>
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6>, Deps, GenNames, PropNames, UnivAliases>
    : Classified["typeParams"] extends readonly [infer TP0 extends string, infer TP1 extends string, infer TP2 extends string, infer TP3 extends string, infer TP4 extends string, infer TP5 extends string, infer TP6 extends string, infer TP7 extends string]
    ? <T0, T1, T2, T3, T4, T5, T6, T7>(
        ...args: BuildDataTuple<Classified["dataParams"], Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases>
      ) => ResolveType<RetStr, Omit<TMap, TP0 | TP1 | TP2 | TP3 | TP4 | TP5 | TP6 | TP7> & Record<TP0, T0> & Record<TP1, T1> & Record<TP2, T2> & Record<TP3, T3> & Record<TP4, T4> & Record<TP5, T5> & Record<TP6, T6> & Record<TP7, T7>, Deps, GenNames, PropNames, UnivAliases>
    : (...args: BuildDataTuple<Classified["dataParams"], TMap, Deps, GenNames, PropNames, UnivAliases>) => ResolveType<RetStr, TMap, Deps, GenNames, PropNames, UnivAliases>;

// ============================================================================
// 6. Top-Level Declaration Scanner
// ============================================================================

type SkipLeadingSemis<S extends string> =
  Trim<S> extends `;${infer R}` ? SkipLeadingSemis<R> : Trim<S>;

type StartsWithTopDeclOrEof<S extends string> =
  SkipLeadingSemis<S> extends infer C extends string
    ? C extends "" ? true
    : C extends `import ${string}` ? true
    : C extends `use ${string}` ? true
    : C extends `type ${string}` ? true
    : C extends `enum ${string}` ? true
    : C extends `inductive ${string}` ? true
    : C extends `mutual ${string}` ? true
    : C extends `mutual{${string}` ? true
    : C extends `fn ${string}` ? true
    : C extends `law ${string}` ? true
    : false
    : false;

// Scans `<RetType> { <FnBody> } <Rest>`, handling `{...}` record/refinement return types cleanly!
type ExtractFnReturnAndBody<S extends string, RetAcc extends string = ""> =
  S extends `${infer Before}{${infer AfterOpen}`
    ? SkipBraceBlock<AfterOpen> extends [infer BlockInner extends string, infer AfterClose extends string]
      ? Trim<`${RetAcc}${Before}`> extends ""
        ? ExtractFnReturnAndBody<AfterClose, `{${BlockInner}}`>
        : Trim<`${RetAcc}${Before}`> extends `${string}->`
          ? ExtractFnReturnAndBody<AfterClose, `${RetAcc}${Before}{${BlockInner}}`>
          : StartsWithTopDeclOrEof<AfterClose> extends true
            ? [Trim<`${RetAcc}${Before}`>, `{${BlockInner}}`, AfterClose]
            : ExtractFnReturnAndBody<AfterClose, `${RetAcc}${Before}{${BlockInner}}`>
      : never
    : never;

// Scans `: <LawGoal> { <ProofBody> } <Rest>`, handling arbitrary `{...}` record literals in the goal!
type SkipLawGoalAndProof<S extends string> =
  S extends `${string}{${infer AfterOpen}`
    ? SkipBraceBlock<AfterOpen> extends [string, infer AfterClose extends string]
      ? StartsWithTopDeclOrEof<AfterClose> extends true
        ? AfterClose
        : SkipLawGoalAndProof<AfterClose>
      : ""
    : "";

// Peels 0, 1, or multiple `{...}` implicit binder blocks before `(`
type PeelImplicitBlocks<
  S extends string,
  Acc extends ReadonlyArray<string> = [],
> = Trim<S> extends `{${infer AfterOpen}`
  ? SkipBraceBlock<AfterOpen> extends [infer ImplStr extends string, infer AfterClose extends string]
    ? PeelImplicitBlocks<AfterClose, [...Acc, ...SplitTopCommas<ImplStr>]>
    : [Acc, Trim<S>]
  : [Acc, Trim<S>];

type HeaderTargetsProp<S extends string> =
  Trim<S> extends `${string}:${infer SortPart}`
    ? Trim<SortPart> extends "Prop" | "Sort(0)"
      ? true
      : Trim<SortPart> extends `Sort(${infer Lvl})`
        ? Trim<Lvl> extends "0"
          ? true
          : Trim<Lvl> extends `${number}`
            ? false
            : true
        : false
    : false;

// Scans non-record `type Name = <TypeExpr> <Rest>` up to `;` or the next top-level keyword at depth 0
type HasTopDeclKeywordToken<S extends string> =
  S extends `${string};${string}` ? true :
  S extends `${string} import ${string}` ? true :
  S extends `${string} use ${string}` ? true :
  S extends `${string} type ${string}` ? true :
  S extends `${string} enum ${string}` ? true :
  S extends `${string} inductive ${string}` ? true :
  S extends `${string} mutual ${string}` ? true :
  S extends `${string} mutual{${string}` ? true :
  S extends `${string} fn ${string}` ? true :
  S extends `${string} law ${string}` ? true :
  false;

type SplitAtFirstTopKeyword<S extends string> =
  S extends `${infer B};${infer A}` ? (HasTopDeclKeywordToken<B> extends true ? SplitAtFirstTopKeywordAfterSemi<S> : [Trim<B>, A]) :
  SplitAtFirstTopKeywordAfterSemi<S>;

type SplitAtFirstTopKeywordAfterSemi<S extends string> =
  S extends `${infer B} fn ${infer A}` ? (HasTopDeclKeywordToken<B> extends true ? SplitAtKw2<S> : [Trim<B>, `fn ${A}`]) : SplitAtKw2<S>;
type SplitAtKw2<S extends string> =
  S extends `${infer B} type ${infer A}` ? (HasTopDeclKeywordToken<B> extends true ? SplitAtKw3<S> : [Trim<B>, `type ${A}`]) : SplitAtKw3<S>;
type SplitAtKw3<S extends string> =
  S extends `${infer B} law ${infer A}` ? (HasTopDeclKeywordToken<B> extends true ? SplitAtKw4<S> : [Trim<B>, `law ${A}`]) : SplitAtKw4<S>;
type SplitAtKw4<S extends string> =
  S extends `${infer B} enum ${infer A}` ? (HasTopDeclKeywordToken<B> extends true ? SplitAtKw5<S> : [Trim<B>, `enum ${A}`]) : SplitAtKw5<S>;
type SplitAtKw5<S extends string> =
  S extends `${infer B} inductive ${infer A}` ? (HasTopDeclKeywordToken<B> extends true ? SplitAtKw6<S> : [Trim<B>, `inductive ${A}`]) : SplitAtKw6<S>;
type SplitAtKw6<S extends string> =
  S extends `${infer B} mutual ${infer A}` ? (HasTopDeclKeywordToken<B> extends true ? SplitAtKw7<S> : [Trim<B>, `mutual ${A}`]) : SplitAtKw7<S>;
type SplitAtKw7<S extends string> =
  S extends `${infer B} mutual{${infer A}` ? (HasTopDeclKeywordToken<B> extends true ? SplitAtKw8<S> : [Trim<B>, `mutual{${A}`]) : SplitAtKw8<S>;
type SplitAtKw8<S extends string> =
  S extends `${infer B} import ${infer A}` ? (HasTopDeclKeywordToken<B> extends true ? SplitAtKw9<S> : [Trim<B>, `import ${A}`]) : SplitAtKw9<S>;
type SplitAtKw9<S extends string> =
  S extends `${infer B} use ${infer A}` ? [Trim<B>, `use ${A}`] : [Trim<S>, ""];

type ScanTypeRhs<S extends string, Acc extends string = ""> =
  S extends `${infer Before}{${infer AfterBrace}`
    ? HasTopDeclKeywordToken<Before> extends true
      ? SplitAtFirstTopKeyword<S> extends [infer Head extends string, infer Rest extends string]
        ? [Trim<`${Acc}${Head}`>, Rest]
        : [Trim<`${Acc}${S}`>, ""]
      : Before extends `${infer BOpen}(${infer AOpen}`
        ? TakeParenBlock<AOpen> extends [infer PInner extends string, infer PAfter extends string]
          ? ScanTypeRhs<PAfter, `${Acc}${BOpen}(${PInner})`>
          : [Trim<`${Acc}${S}`>, ""]
        : SkipBraceBlock<AfterBrace> extends [infer BInner extends string, infer BAfter extends string]
          ? ScanTypeRhs<BAfter, `${Acc}${Before}{${BInner}}`>
          : [Trim<`${Acc}${S}`>, ""]
    : S extends `${infer BOpen}(${infer AOpen}`
      ? HasTopDeclKeywordToken<BOpen> extends true
        ? SplitAtFirstTopKeyword<S> extends [infer Head extends string, infer Rest extends string]
          ? [Trim<`${Acc}${Head}`>, Rest]
          : [Trim<`${Acc}${S}`>, ""]
        : TakeParenBlock<AOpen> extends [infer PInner extends string, infer PAfter extends string]
          ? ScanTypeRhs<PAfter, `${Acc}${BOpen}(${PInner})`>
          : [Trim<`${Acc}${S}`>, ""]
      : SplitAtFirstTopKeyword<S> extends [infer Head extends string, infer Rest extends string]
        ? [Trim<`${Acc}${Head}`>, Rest]
        : [Trim<`${Acc}${S}`>, ""];

type ParseTypeHeader<S extends string> =
  Trim<S> extends `${infer BeforeEq}=${infer AfterEq}`
    ? HasNoIdentBreak<Trim<BeforeEq>> extends true
      ? [Trim<BeforeEq>, "no", "", Trim<AfterEq>]
      : Trim<BeforeEq> extends `${infer Name}(${infer AfterLParen}`
        ? HasNoIdentBreak<Trim<Name>> extends true
          ? TakeParenBlock<AfterLParen> extends [infer ParamsStr extends string, infer AfterRParen extends string]
            ? Trim<AfterRParen> extends ""
              ? [Trim<Name>, "yes", ParamsStr, Trim<AfterEq>]
              : never
            : never
          : never
        : never
    : never;

type ParseNonParamEnumLikeDecl<
  RawHeader extends string,
  AfterBrace extends string,
  Deps extends Record<string, unknown>,
  TMap extends Record<string, unknown>,
  Exports extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
  AliasGenNames extends string,
> = (
  Trim<RawHeader> extends `${infer HPart}:${string}` ? Trim<HPart> : Trim<RawHeader>
) extends infer CleanHeader extends string
  ? HasNoIdentBreak<CleanHeader> extends true
    ? SkipBraceBlock<AfterBrace> extends [string, infer AfterFirstBrace extends string]
      ? Trim<AfterFirstBrace> extends `(${string}{${infer BodyAfterBrace}`
        ? SkipBraceBlock<BodyAfterBrace> extends [string, infer Rest extends string]
          ? HeaderTargetsProp<AfterFirstBrace> extends true
            ? ParseDecls<Rest, Deps, TMap, Exports, GenNames, PropNames | CleanHeader, UnivAliases, AliasGenNames>
            : ParseDecls<Rest, Deps, TMap, Exports & Record<CleanHeader, Record<string, any>>, GenNames | CleanHeader, PropNames, UnivAliases, AliasGenNames>
          : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
        : HeaderTargetsProp<RawHeader> extends true
          ? ParseDecls<AfterFirstBrace, Deps, TMap & Record<CleanHeader, unknown>, Exports, GenNames, PropNames | CleanHeader, UnivAliases, AliasGenNames>
          : AnyVariantHasReturnAnnotation<
                SplitTopCommas<
                  SkipBraceBlock<AfterBrace> extends [infer VStr extends string, string] ? VStr : ""
                >
              > extends true
            ? ParseDecls<
                AfterFirstBrace,
                Deps,
                TMap &
                  Record<CleanHeader, EnumUnion<SplitTopCommas<SkipBraceBlock<AfterBrace> extends [infer VStr extends string, string] ? VStr : "">, TMap, Deps, GenNames, PropNames, UnivAliases>> &
                  Record<`__owlGadt_${CleanHeader}`, true>,
                Exports &
                  Record<
                    CleanHeader,
                    EnumCtorNamespace<
                      CleanHeader,
                      SplitTopCommas<
                        SkipBraceBlock<AfterBrace> extends [infer VStr extends string, string] ? VStr : ""
                      >,
                      TMap,
                      Deps,
                      GenNames,
                      PropNames,
                      UnivAliases
                    >
                  >,
                GenNames,
                PropNames,
                UnivAliases,
                AliasGenNames
              >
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
                      GenNames,
                      PropNames,
                      UnivAliases
                    >
                  >,
                Exports &
                  Record<
                    CleanHeader,
                    EnumCtorNamespace<
                      CleanHeader,
                      SplitTopCommas<
                        SkipBraceBlock<AfterBrace> extends [infer VStr extends string, string] ? VStr : ""
                      >,
                      TMap,
                      Deps,
                      GenNames,
                      PropNames,
                      UnivAliases
                    >
                  >,
                GenNames,
                PropNames,
                UnivAliases,
                AliasGenNames
              >
      : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
  : Exports & { readonly [OWL_TYPE_MAP]?: TMap };

type ParseEnumLikeDecl<
  RawHeader extends string,
  AfterBrace extends string,
  Deps extends Record<string, unknown>,
  TMap extends Record<string, unknown>,
  Exports extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
  AliasGenNames extends string,
> = Trim<RawHeader> extends `${infer Name}(${infer HeaderAfterOpen}`
  ? HasNoIdentBreak<Trim<Name>> extends true
    ? TakeParenBlock<HeaderAfterOpen> extends [infer HeaderParams extends string, infer HeaderAfterClose extends string]
      ? SkipBraceBlock<AfterBrace> extends [infer VariantsStr extends string, infer Rest extends string]
        ? HeaderTargetsProp<RawHeader> extends true
          ? ParseDecls<Rest, Deps, TMap, Exports, GenNames, PropNames | Trim<Name>, UnivAliases, AliasGenNames>
          : AnyVariantHasReturnAnnotation<SplitTopCommas<VariantsStr>> extends true
            ? ParseDecls<
                Rest,
                Deps,
                ExtendTMapWithGadt<
                  Trim<Name>,
                  HeaderParams,
                  VariantsStr,
                  TMap,
                  Deps,
                  GenNames,
                  PropNames,
                  UnivAliases
                >,
                Exports &
                  Record<
                    Trim<Name>,
                    GadtCtorNamespace<
                      Trim<Name>,
                      VariantsStr,
                      HeaderParams,
                      TMap,
                      Deps,
                      GenNames | Trim<Name>,
                      PropNames,
                      UnivAliases
                    >
                  >,
                GenNames | Trim<Name>,
                PropNames,
                UnivAliases,
                AliasGenNames
              >
            : ParseDecls<
                Rest,
                Deps,
                TMap &
                  Record<
                    `__owlParamEnum_${Trim<Name>}`,
                    { readonly params: ExtractParamNames<SplitTopCommas<HeaderParams>>; readonly variants: VariantsStr }
                  >,
                Exports &
                  Record<
                    Trim<Name>,
                    ParamEnumCtorNamespace<
                      Trim<Name>,
                      SplitTopCommas<VariantsStr>,
                      HeaderParams,
                      Omit<TMap, Extract<keyof TMap, `__owlParamEnum_${string}`>> &
                        Record<
                          `__owlParamEnum_${Trim<Name>}`,
                          { readonly params: ExtractParamNames<SplitTopCommas<HeaderParams>>; readonly variants: VariantsStr }
                        >,
                      Deps,
                      GenNames,
                      PropNames,
                      UnivAliases
                    >
                  >,
                GenNames | Trim<Name>,
                PropNames,
                UnivAliases,
                AliasGenNames
              >
        : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
      : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : ParseNonParamEnumLikeDecl<RawHeader, AfterBrace, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>
  : ParseNonParamEnumLikeDecl<RawHeader, AfterBrace, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>;

type ParseFnTail<
  FnName extends string,
  RawImplParams extends ReadonlyArray<string>,
  AfterLParen extends string,
  Deps extends Record<string, unknown>,
  TMap extends Record<string, unknown>,
  Exports extends Record<string, unknown>,
  GenNames extends string,
  PropNames extends string,
  UnivAliases extends string,
  AliasGenNames extends string,
> = TakeParenBlock<AfterLParen> extends [infer ParamsStr extends string, infer AfterRParen extends string]
  ? StripLeadingArrow<AfterRParen> extends infer AfterArrow extends string
    ? [AfterArrow] extends [never]
      ? Exports & { readonly [OWL_TYPE_MAP]?: TMap }
      : ExtractFnReturnAndBody<AfterArrow> extends [infer RetStr extends string, infer FnBody extends string, infer Rest extends string]
        ? SplitTopCommas<ParamsStr> extends infer ExplicitList extends ReadonlyArray<string>
          ? ExtractImplicitInfo<
              RawImplParams,
              ExplicitList,
              TMap,
              Deps,
              GenNames,
              AliasGenNames,
              PropNames,
              UnivAliases,
              [],
              [],
              false,
              never,
              FnBody,
              RetStr
            > extends infer ImplInfo extends {
              readonly typeParams: ReadonlyArray<string>;
              readonly promotedData: ReadonlyArray<{ readonly name: string; readonly ty: string }>;
              readonly hasProof: boolean;
              readonly boolVars: string;
            }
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
                        ExplicitList,
                        TMap,
                        Deps,
                        GenNames,
                        PropNames,
                        UnivAliases,
                        ImplInfo["typeParams"],
                        ImplInfo["promotedData"],
                        ImplInfo["hasProof"],
                        ImplInfo["boolVars"]
                      >,
                      RetStr,
                      TMap,
                      Deps,
                      GenNames,
                      PropNames,
                      UnivAliases
                    >
                  >,
                GenNames,
                Trim<RetStr> extends "Prop" | "Sort(0)"
                  ? PropNames | FnName
                  : IsBoolTypeStr<Trim<RetStr>, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
                    ? PropNames | FnName
                    : PropNames,
                UnivAliases,
                AliasGenNames
              >
            : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
          : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
        : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
  : Exports & { readonly [OWL_TYPE_MAP]?: TMap };


type ParseDecls<
  S extends string,
  Deps extends Record<string, unknown> = {},
  TMap extends Record<string, unknown> = {},
  Exports extends Record<string, unknown> = {},
  GenNames extends string = never,
  PropNames extends string = never,
  UnivAliases extends string = never,
  AliasGenNames extends string = never,
> = SkipLeadingSemis<S> extends infer C extends string
  ? C extends ""
    ? Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : C extends `import ${string}{${infer After}`
      ? SkipBraceBlock<After> extends [string, infer AfterClose extends string]
        ? Trim<AfterClose> extends `from "${string}"${infer Rest}`
          ? ParseDecls<Rest, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>
          : Trim<AfterClose> extends `from '${string}'${infer Rest}`
            ? ParseDecls<Rest, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>
            : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
        : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : C extends `use ${infer ModName}.${infer AfterDot}`
      ? Trim<AfterDot> extends `{${infer AfterBrace}`
        ? SkipBraceBlock<AfterBrace> extends [infer ItemsStr extends string, infer Rest extends string]
          ? ParseDecls<
              Rest,
              Deps,
              TMap & ResolveUseItemRecord<SplitTopCommas<ItemsStr>, LookupDepTypes<Deps, Trim<ModName>>>,
              Exports,
              GenNames,
              PropNames,
              UnivAliases,
              AliasGenNames
            >
          : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
        : TakeLeadingIdent<AfterDot> extends [infer Orig extends string, infer Rest1 extends string]
          ? Orig extends ""
            ? Exports & { readonly [OWL_TYPE_MAP]?: TMap }
            : Trim<Rest1> extends `as ${infer AfterAs}`
              ? TakeLeadingIdent<AfterAs> extends [infer Alias extends string, infer Rest2 extends string]
                ? Alias extends ""
                  ? Exports & { readonly [OWL_TYPE_MAP]?: TMap }
                  : ParseDecls<
                      Rest2,
                      Deps,
                      TMap & Record<Alias, LookupDepType<Deps, Trim<ModName>, Orig>>,
                      Exports,
                      GenNames,
                      PropNames,
                      UnivAliases,
                      AliasGenNames
                    >
                : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
              : ParseDecls<
                  Rest1,
                  Deps,
                  TMap & Record<Orig, LookupDepType<Deps, Trim<ModName>, Orig>>,
                  Exports,
                  GenNames,
                  PropNames,
                  UnivAliases,
                  AliasGenNames
                >
          : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : C extends `mutual${infer AfterMutualSpaced}`
      ? TrimLeft<AfterMutualSpaced> extends `{${infer AfterMutual}`
        ? SkipBraceBlock<AfterMutual> extends [infer MutualInner extends string, infer MutualRest extends string]
          ? ParseDecls<`${MutualInner} ${MutualRest}`, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>
          : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
        : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : C extends `type ${infer AfterType}`
      ? ParseTypeHeader<AfterType> extends [
          infer CleanTypeName extends string,
          infer ParamKind extends string,
          infer ParamsStr extends string,
          infer AfterEq extends string,
        ]
        ? ScanTypeRhs<AfterEq> extends [infer RhsStr extends string, infer Rest extends string]
          ? ParseDecls<
              Rest,
              Deps,
              ParamKind extends "yes"
                ? TMap &
                    Record<
                      CleanTypeName,
                      OwlAliasDef<ExtractParamNames<SplitTopCommas<ParamsStr>>, RhsStr>
                    >
                : TMap & Record<CleanTypeName, ResolveType<RhsStr, TMap, Deps, GenNames, PropNames, UnivAliases>>,
              Exports,
              ParamKind extends "yes"
                ? ParamAliasProof<RhsStr, ParamsStr, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
                  ? GenNames
                  : GenNames | CleanTypeName
                : GenNames,
              ParamKind extends "yes"
                ? ParamAliasProof<RhsStr, ParamsStr, TMap, Deps, GenNames, PropNames, UnivAliases> extends true
                  ? PropNames | CleanTypeName
                  : PropNames
                : IsProofAnnotation<RhsStr, GenNames, PropNames> extends true
                  ? PropNames | CleanTypeName
                  : Trim<RhsStr> extends "Prop" | "Sort(0)"
                    ? PropNames | CleanTypeName
                    : PropNames,
              ParamKind extends "no"
                ? IsTypeUniverse<RhsStr, UnivAliases> extends true
                  ? UnivAliases | CleanTypeName
                  : UnivAliases
                : UnivAliases,
              ParamKind extends "yes" ? AliasGenNames | CleanTypeName : AliasGenNames
            >
          : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
        : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : C extends `enum ${infer Header}{${infer After}`
      ? ParseEnumLikeDecl<Header, After, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>
    : C extends `inductive ${infer Header}{${infer After}`
      ? ParseEnumLikeDecl<Header, After, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>
    : C extends `fn ${infer FnAfter}`
      ? Trim<FnAfter> extends `${infer RawHead}(${string}`
        ? RawHead extends `${infer Name}{${infer AfterFirstImpl}`
          ? HasNoIdentBreak<Trim<Name>> extends true
            ? (Trim<FnAfter> extends `${Name}{${infer FullAfterFirstImpl}` ? PeelImplicitBlocks<`{${FullAfterFirstImpl}`> : never) extends [
                infer AllImplParams extends ReadonlyArray<string>,
                infer AfterImpls extends string,
              ]
              ? Trim<AfterImpls> extends `(${infer RealAfterLParen}`
                ? ParseFnTail<Trim<Name>, AllImplParams, RealAfterLParen, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>
                : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
              : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
            : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
          : HasNoIdentBreak<Trim<RawHead>> extends true
            ? (Trim<FnAfter> extends `${string}(${infer DirectAfterLParen}` ? DirectAfterLParen : never) extends infer AfterLP extends string
              ? ParseFnTail<Trim<RawHead>, [], AfterLP, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>
              : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
            : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
        : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : C extends `law ${infer LawAfter}`
      ? Trim<LawAfter> extends `${infer RawLawHead}(${infer AfterLawLParen}`
        ? (
            RawLawHead extends `${infer LName}{${string}`
              ? HasNoIdentBreak<Trim<LName>> extends true
                ? (Trim<LawAfter> extends `${LName}{${infer FullAfterImpl}` ? PeelImplicitBlocks<`{${FullAfterImpl}`> : never) extends [
                    ReadonlyArray<string>,
                    infer AfterImplClose extends string,
                  ]
                  ? Trim<AfterImplClose> extends `(${infer RealAfterLParen}`
                    ? TakeParenBlock<RealAfterLParen>
                    : never
                  : never
                : never
              : TakeParenBlock<AfterLawLParen>
          ) extends [string, infer AfterParams extends string]
          ? ParseDecls<SkipLawGoalAndProof<AfterParams>, Deps, TMap, Exports, GenNames, PropNames, UnivAliases, AliasGenNames>
          : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
        : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
    : Exports & { readonly [OWL_TYPE_MAP]?: TMap }
  : Exports & { readonly [OWL_TYPE_MAP]?: TMap };

export type HooModule<
  Code extends string,
  Deps extends Record<string, unknown> = {},
> = ParseDecls<CleanCode<Code>, Deps>;

export type InferTypes<Mod> = TypeMapOfModuleLike<Mod>;
