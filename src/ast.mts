import type { Span } from "./errors.mts";
import type { LevelExpr } from "./universe.mts";

export type PrimKind = "Nat" | "Int" | "Bool" | "String" | "Unit";

export type UnaryOpKind = "!" | "-";

export type BinOpKind =
  | "+"
  | "-"
  | "*"
  | "/"
  | "%"
  | "=="
  | "!="
  | "<="
  | "<"
  | ">="
  | ">"
  | "&&"
  | "||"
  | "===";

export type CoreBinOpKind = Exclude<BinOpKind, "===">;

export type DomainKind = "Nat" | "Int" | "Bool" | "String" | "Unit" | "Gen";

export interface SurfaceParam {
  readonly name: string;
  readonly ty: SurfaceExpr;
  readonly implicit?: boolean;
  readonly span?: Span;
}

export interface SurfaceRecordFieldType {
  readonly name: string;
  readonly ty: SurfaceExpr;
  readonly span?: Span;
}

export interface SurfaceRecordFieldVal {
  readonly name: string;
  readonly val: SurfaceExpr;
  readonly span?: Span;
}

export interface SurfaceMatchCase {
  readonly variant: string;
  readonly enumQualifier?: string;
  readonly qualifierSpan?: Span;
  readonly bindings: ReadonlyArray<string>;
  readonly bindingSpans?: ReadonlyArray<Span>;
  readonly body: SurfaceExpr;
  readonly span?: Span;
  readonly variantSpan?: Span;
}

export interface SurfaceEnumVariant {
  readonly name: string;
  readonly implicitParams?: ReadonlyArray<SurfaceParam>;
  readonly fields: ReadonlyArray<SurfaceParam>;
  readonly returnType?: SurfaceExpr;
  readonly span?: Span;
  readonly nameSpan?: Span;
}

export type SurfaceExpr =
  | { readonly tag: "Sort"; readonly level: number; readonly levelExpr?: LevelExpr; readonly span?: Span }
  | { readonly tag: "PrimType"; readonly kind: PrimKind; readonly span?: Span }
  | {
      readonly tag: "IntToken";
      readonly value: bigint;
      readonly explicitNat: boolean;
      readonly span?: Span;
    }
  | { readonly tag: "BoolLit"; readonly value: boolean; readonly span?: Span }
  | { readonly tag: "StringLit"; readonly value: string; readonly span?: Span }
  | { readonly tag: "UnitLit"; readonly span?: Span }
  | { readonly tag: "Var"; readonly name: string; readonly span?: Span }
  | {
      readonly tag: "Pi";
      readonly param: string;
      readonly paramSpan?: Span;
      readonly domain: SurfaceExpr;
      readonly codomain: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "Lam";
      readonly param: string;
      readonly paramSpan?: Span;
      readonly paramType: SurfaceExpr | null;
      readonly body: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "App";
      readonly fn: SurfaceExpr;
      readonly arg: SurfaceExpr;
      readonly emptyCall?: boolean;
      readonly span?: Span;
    }
  | {
      readonly tag: "Let";
      readonly name: string;
      readonly nameSpan?: Span;
      readonly ty: SurfaceExpr | null;
      readonly val: SurfaceExpr;
      readonly body: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "If";
      readonly cond: SurfaceExpr;
      readonly thenBranch: SurfaceExpr;
      readonly elseBranch: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "RecordType";
      readonly fields: ReadonlyArray<SurfaceRecordFieldType>;
      readonly span?: Span;
    }
  | {
      readonly tag: "RecordLit";
      readonly spread: SurfaceExpr | null;
      readonly fields: ReadonlyArray<SurfaceRecordFieldVal>;
      readonly span?: Span;
    }
  | {
      readonly tag: "Field";
      readonly target: SurfaceExpr;
      readonly field: string;
      readonly span?: Span;
    }
  | {
      readonly tag: "Match";
      readonly scrutinee: SurfaceExpr;
      readonly asName?: string;
      readonly asSpan?: Span;
      readonly returnMotive?: SurfaceExpr;
      readonly cases: ReadonlyArray<SurfaceMatchCase>;
      readonly span?: Span;
    }
  | {
      readonly tag: "UnaryOp";
      readonly op: UnaryOpKind;
      readonly expr: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "BinOp";
      readonly op: BinOpKind;
      readonly left: SurfaceExpr;
      readonly right: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "EqType";
      readonly ty: SurfaceExpr | null;
      readonly left: SurfaceExpr;
      readonly right: SurfaceExpr;
      readonly span?: Span;
    }
  | { readonly tag: "Refl"; readonly span?: Span }
  | { readonly tag: "Linear"; readonly span?: Span }
  | { readonly tag: "Decide"; readonly span?: Span }
  | { readonly tag: "Sym"; readonly proof: SurfaceExpr; readonly span?: Span }
  | {
      readonly tag: "Trans";
      readonly left: SurfaceExpr;
      readonly right: SurfaceExpr;
      readonly span?: Span;
    }
  | { readonly tag: "Absurd"; readonly proof: SurfaceExpr; readonly span?: Span }
  | {
      readonly tag: "Rewrite";
      readonly eqProof: SurfaceExpr;
      readonly body: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "UnivInst";
      readonly target: SurfaceExpr;
      readonly levels: ReadonlyArray<LevelExpr>;
      readonly span?: Span;
    }
  | {
      readonly tag: "Injection";
      readonly proof: SurfaceExpr;
      readonly fieldIndex: number;
      readonly span?: Span;
    };

export interface SurfaceImportItem {
  readonly imported: string;
  readonly importedSpan: Span;
  readonly local: string;
  readonly localSpan: Span;
}

export type SurfaceDecl =
  | {
      readonly tag: "ImportDecl";
      readonly items: ReadonlyArray<SurfaceImportItem>;
      readonly specifier: string;
      readonly specifierSpan: Span;
      readonly span?: Span;
    }
  | {
      readonly tag: "UseDecl";
      readonly moduleName: string;
      readonly moduleSpan: Span;
      readonly items: ReadonlyArray<SurfaceImportItem>;
      readonly span?: Span;
    }
  | {
      readonly tag: "TypeDecl";
      readonly name: string;
      readonly nameSpan?: Span;
      readonly univParams?: ReadonlyArray<string>;
      readonly params: ReadonlyArray<SurfaceParam>;
      readonly body: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "EnumDecl";
      readonly name: string;
      readonly nameSpan?: Span;
      readonly univParams?: ReadonlyArray<string>;
      readonly params: ReadonlyArray<SurfaceParam>;
      readonly indices?: ReadonlyArray<SurfaceParam>;
      readonly targetSort?: SurfaceExpr;
      readonly variants: ReadonlyArray<SurfaceEnumVariant>;
      readonly span?: Span;
    }
  | {
      readonly tag: "FnDecl";
      readonly name: string;
      readonly nameSpan?: Span;
      readonly univParams?: ReadonlyArray<string>;
      readonly params: ReadonlyArray<SurfaceParam>;
      readonly retType: SurfaceExpr;
      readonly body: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "LawDecl";
      readonly name: string;
      readonly nameSpan?: Span;
      readonly univParams?: ReadonlyArray<string>;
      readonly params: ReadonlyArray<SurfaceParam>;
      readonly goal: SurfaceExpr;
      readonly proof: SurfaceExpr;
      readonly span?: Span;
    }
  | {
      readonly tag: "MutualDecl";
      readonly decls: ReadonlyArray<SurfaceDecl>;
      readonly span?: Span;
    };

// Pure CoreTerm: 100% first-order JSON-serializable data with De Bruijn indices.
// Contains zero host JS functions or closures.
export type CoreLit =
  | { readonly tag: "Nat"; readonly value: bigint }
  | { readonly tag: "Int"; readonly value: bigint }
  | { readonly tag: "Bool"; readonly value: boolean }
  | { readonly tag: "String"; readonly value: string }
  | { readonly tag: "Unit" };

export interface CoreMatchCase {
  readonly variant: string;
  readonly bindings: ReadonlyArray<string>;
  readonly body: CoreTerm;
}

export type CoreTerm =
  | { readonly tag: "Var"; readonly index: number; readonly debugName?: string }
  | { readonly tag: "Global"; readonly name: string; readonly declId?: string; readonly univArgs?: ReadonlyArray<LevelExpr> }
  | { readonly tag: "Sort"; readonly level: number; readonly levelExpr?: LevelExpr }
  | { readonly tag: "PrimType"; readonly kind: PrimKind }
  | { readonly tag: "Lit"; readonly lit: CoreLit }
  | {
      readonly tag: "Pi";
      readonly name: string;
      readonly domain: CoreTerm;
      readonly codomain: CoreTerm;
    }
  | {
      readonly tag: "Lam";
      readonly name: string;
      readonly domain: CoreTerm;
      readonly body: CoreTerm;
    }
  | { readonly tag: "App"; readonly fn: CoreTerm; readonly arg: CoreTerm }
  | {
      readonly tag: "Let";
      readonly name: string;
      readonly ty: CoreTerm;
      readonly val: CoreTerm;
      readonly body: CoreTerm;
    }
  | {
      readonly tag: "If";
      readonly cond: CoreTerm;
      readonly thenBranch: CoreTerm;
      readonly elseBranch: CoreTerm;
    }
  | {
      readonly tag: "RecordType";
      readonly fields: ReadonlyArray<{ readonly name: string; readonly ty: CoreTerm; readonly isProp?: boolean }>;
    }
  | {
      readonly tag: "RecordLit";
      readonly fields: ReadonlyArray<{
        readonly name: string;
        readonly val: CoreTerm;
        readonly proofTy?: CoreTerm;
        readonly erased?: boolean;
        readonly typeErased?: boolean;
      }>;
    }
  | { readonly tag: "Field"; readonly target: CoreTerm; readonly field: string }
  | {
      readonly tag: "EnumType";
      readonly enumName: string;
      readonly enumId?: string;
      readonly univArgs?: ReadonlyArray<LevelExpr>;
      readonly typeArgs?: ReadonlyArray<CoreTerm>;
    }
  | {
      readonly tag: "EnumVal";
      readonly enumName: string;
      readonly enumId?: string;
      readonly univArgs?: ReadonlyArray<LevelExpr>;
      readonly typeArgs?: ReadonlyArray<CoreTerm>;
      readonly variant: string;
      readonly fields: ReadonlyArray<{ readonly name: string; readonly val: CoreTerm; readonly erased?: boolean }>;
    }
  | {
      readonly tag: "Match";
      readonly enumName: string;
      readonly enumId?: string;
      readonly typeArgs?: ReadonlyArray<CoreTerm>;
      readonly scrutinee: CoreTerm;
      readonly cases: ReadonlyArray<CoreMatchCase>;
    }
  | { readonly tag: "Unary"; readonly op: "!" | "-"; readonly expr: CoreTerm }
  | {
      readonly tag: "Bin";
      readonly op: CoreBinOpKind;
      readonly domainKind: DomainKind;
      readonly left: CoreTerm;
      readonly right: CoreTerm;
    }
  | {
      readonly tag: "EqType";
      readonly ty: CoreTerm;
      readonly left: CoreTerm;
      readonly right: CoreTerm;
    }
  | { readonly tag: "Refl"; readonly ty: CoreTerm; readonly val: CoreTerm }
  | { readonly tag: "Proof"; readonly kind: "Linear" | "Decide" | "Absurd" | "Sym" | "Trans" | "Rewrite" | "Injection" };
