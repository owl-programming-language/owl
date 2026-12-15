import type {
  BinOpKind,
  PrimKind,
  SurfaceDecl,
  SurfaceEnumVariant,
  SurfaceExpr,
  SurfaceImportItem,
  SurfaceMatchCase,
  SurfaceParam,
  SurfaceRecordFieldVal,
} from "./ast.mts";
import { OwlError, type Span } from "./errors.mts";
import { tokenize, type Token, type TokenKind } from "./lexer.mts";
import { addOffset, normalizeLevel, type LevelExpr } from "./universe.mts";

class Parser {
  private readonly tokens: ReadonlyArray<Token>;
  private readonly source: string;
  private pos = 0;
  private stopAtGt = 0;

  constructor(source: string, tokens: ReadonlyArray<Token>) {
    this.source = source;
    this.tokens = tokens;
  }

  private peek(offset = 0): Token {
    const idx = Math.min(this.pos + offset, this.tokens.length - 1);
    return this.tokens[idx]!;
  }

  private advance(): Token {
    const tok = this.peek();
    if (this.pos < this.tokens.length - 1) {
      this.pos += 1;
    }
    return tok;
  }

  private is(kind: TokenKind, text?: string): boolean {
    const tok = this.peek();
    if (tok.kind !== kind) {
      return false;
    }
    return text === undefined || tok.text === text;
  }

  private match(kind: TokenKind, text?: string): Token | null {
    if (!this.is(kind, text)) {
      return null;
    }
    return this.advance();
  }

  private expect(kind: TokenKind, text?: string): Token {
    const tok = this.peek();
    if (!this.is(kind, text)) {
      const expected = text !== undefined ? `'${text}'` : kind;
      const got = tok.kind === "EOF" ? "EOF" : `'${tok.text}'`;
      throw new OwlError("Parser", `Expected ${expected}, got ${got}`, this.source, tok.span);
    }
    return this.advance();
  }

  private tryParse<T>(fn: () => T): T | null {
    const saved = this.pos;
    try {
      return fn();
    } catch (err) {
      if (err instanceof OwlError) {
        this.pos = saved;
        return null;
      }
      throw err;
    }
  }

  parseProgram(): SurfaceDecl[] {
    const decls: SurfaceDecl[] = [];
    while (!this.is("EOF")) {
      decls.push(this.parseDecl());
      this.match("Semi");
    }
    return decls;
  }

  private parseDecl(): SurfaceDecl {
    const tok = this.peek();
    if (tok.kind === "Keyword") {
      switch (tok.text) {
        case "import":
          return this.parseImportDecl();
        case "use":
          return this.parseUseDecl();
        case "type":
          return this.parseTypeDecl();
        case "enum":
        case "inductive":
          return this.parseEnumDecl();
        case "fn":
          return this.parseFnDecl();
        case "law":
          return this.parseLawDecl();
        case "mutual":
          return this.parseMutualDecl();
      }
    }
    throw new OwlError(
      "Parser",
      `Expected top-level declaration ('import', 'use', 'type', 'enum', 'inductive', 'mutual', 'fn', or 'law'), got '${tok.text}'`,
      this.source,
      tok.span,
    );
  }

  private parseUnivBinderList(): string[] {
    if (!this.match("At")) {
      return [];
    }
    this.expect("LBrace");
    const params: string[] = [];
    while (!this.is("RBrace") && !this.is("EOF")) {
      const idTok = this.expect("Ident");
      params.push(idTok.text);
      if (!this.match("Comma")) {
        break;
      }
    }
    this.expect("RBrace");
    return params;
  }

  private parseLevelExpr(): LevelExpr {
    let base: LevelExpr;
    const tok = this.peek();
    if (tok.kind === "Number") {
      this.advance();
      const parsedLevel = Number(tok.text);
      if (!Number.isSafeInteger(parsedLevel) || parsedLevel < 0) {
        throw new OwlError("Parser", `Universe level '${tok.text}' exceeds exact integer range`, this.source, tok.span);
      }
      base = { tag: "Lit", value: parsedLevel };
    } else if (tok.kind === "Ident") {
      this.advance();
      if ((tok.text === "max" || tok.text === "imax") && this.match("LParen")) {
        const l = this.parseLevelExpr();
        this.expect("Comma");
        const r = this.parseLevelExpr();
        this.expect("RParen");
        base = { tag: tok.text === "max" ? "Max" : "IMax", left: l, right: r };
      } else {
        base = { tag: "Param", name: tok.text };
      }
    } else {
      throw new OwlError("Parser", `Expected universe level expression, got '${tok.text}'`, this.source, tok.span);
    }
    while (this.match("Plus")) {
      const nTok = this.expect("Number");
      const parsedOffset = Number(nTok.text);
      if (!Number.isSafeInteger(parsedOffset) || parsedOffset < 0) {
        throw new OwlError("Parser", `Universe level offset '${nTok.text}' exceeds exact integer range`, this.source, nTok.span);
      }
      base = addOffset(base, parsedOffset);
    }
    return base;
  }

  private parseMutualDecl(): SurfaceDecl {
    const start = this.expect("Keyword", "mutual");
    this.expect("LBrace");
    const decls: SurfaceDecl[] = [];
    while (!this.is("RBrace") && !this.is("EOF")) {
      decls.push(this.parseDecl());
      this.match("Semi");
    }
    this.expect("RBrace");
    return { tag: "MutualDecl", decls, span: start.span };
  }

  private parseImportItem(): SurfaceImportItem {
    const importedTok = this.expect("Ident");
    let local = importedTok.text;
    let localSpan = importedTok.span;
    if (this.match("Keyword", "as")) {
      const aliasTok = this.expect("Ident");
      local = aliasTok.text;
      localSpan = aliasTok.span;
    }
    return {
      imported: importedTok.text,
      importedSpan: importedTok.span,
      local,
      localSpan,
    };
  }

  private parseImportItemList(): SurfaceImportItem[] {
    this.expect("LBrace");
    const items: SurfaceImportItem[] = [];
    while (!this.is("RBrace") && !this.is("EOF")) {
      items.push(this.parseImportItem());
      if (!this.match("Comma")) {
        break;
      }
    }
    this.expect("RBrace");
    return items;
  }

  private parseImportDecl(): SurfaceDecl {
    const start = this.expect("Keyword", "import");
    const items = this.parseImportItemList();
    this.expect("Keyword", "from");
    const specTok = this.expect("String");
    return {
      tag: "ImportDecl",
      items,
      specifier: specTok.text,
      specifierSpan: specTok.span,
      span: start.span,
    };
  }

  private parseUseDecl(): SurfaceDecl {
    const start = this.expect("Keyword", "use");
    const modTok = this.expect("Ident");
    this.expect("Dot");
    const items = this.is("LBrace") ? this.parseImportItemList() : [this.parseImportItem()];
    return {
      tag: "UseDecl",
      moduleName: modTok.text,
      moduleSpan: modTok.span,
      items,
      span: start.span,
    };
  }

  private parseParamList(): SurfaceParam[] {
    this.expect("LParen");
    const params: SurfaceParam[] = [];
    while (!this.is("RParen") && !this.is("EOF")) {
      const nameTok = this.expect("Ident");
      this.expect("Colon");
      const ty = this.parseExpr();
      params.push({ name: nameTok.text, ty, span: nameTok.span });
      if (!this.match("Comma")) {
        break;
      }
    }
    this.expect("RParen");
    return params;
  }

  private parseImplicitParamList(): SurfaceParam[] {
    this.expect("LBrace");
    const params: SurfaceParam[] = [];
    while (!this.is("RBrace") && !this.is("EOF")) {
      const nameTok = this.expect("Ident");
      this.expect("Colon");
      const ty = this.parseExpr();
      params.push({ name: nameTok.text, ty, implicit: true, span: nameTok.span });
      if (!this.match("Comma")) {
        break;
      }
    }
    this.expect("RBrace");
    return params;
  }

  private parseTypeDecl(): SurfaceDecl {
    const start = this.expect("Keyword", "type");
    const nameTok = this.expect("Ident");
    const univParams = this.parseUnivBinderList();
    const params = this.is("LParen") ? this.parseParamList() : [];
    this.expect("Eq");
    const body = this.parseExpr();
    return {
      tag: "TypeDecl",
      name: nameTok.text,
      nameSpan: nameTok.span,
      ...(univParams.length > 0 ? { univParams } : {}),
      params,
      body,
      span: start.span,
    };
  }

  private parseEnumDecl(): SurfaceDecl {
    const start = this.match("Keyword", "enum") ?? this.expect("Keyword", "inductive");
    const nameTok = this.expect("Ident");
    const univParams = this.parseUnivBinderList();
    const implicitParams =
      this.tryParse(() => {
        const ps = this.parseImplicitParamList();
        if (!this.is("LParen") && !this.is("Colon") && !this.is("LBrace")) {
          throw new OwlError("Parser", "Expected enum header", this.source, this.peek().span);
        }
        return ps;
      }) ?? [];
    const firstGroup = this.is("LParen") ? this.parseParamList() : [];
    const secondGroup = this.is("LParen") ? this.parseParamList() : undefined;
    const params = [...implicitParams, ...firstGroup];
    const targetSort = this.match("Colon") ? this.parseExpr() : undefined;
    this.expect("LBrace");
    const variants: SurfaceEnumVariant[] = [];
    while (!this.is("RBrace") && !this.is("EOF")) {
      const vTok = this.expect("Ident");
      const vImplicit = this.is("LBrace") ? this.parseImplicitParamList() : [];
      const fields: SurfaceParam[] = [];
      if (this.match("LParen")) {
        while (!this.is("RParen") && !this.is("EOF")) {
          if (this.is("Ident") && this.peek(1).kind === "Colon") {
            const fTok = this.advance();
            this.advance();
            const fTy = this.parseExpr();
            fields.push({ name: fTok.text, ty: fTy, span: fTok.span });
          } else {
            const fTy = this.parseExpr();
            const fName = fields.length === 0 ? "value" : `_${fields.length}`;
            fields.push({ name: fName, ty: fTy, span: fTy.span });
          }
          if (!this.match("Comma")) {
            break;
          }
        }
        this.expect("RParen");
      }
      const returnType = this.match("Colon") ? this.parseExpr() : undefined;
      variants.push({
        name: vTok.text,
        ...(vImplicit.length > 0 ? { implicitParams: vImplicit } : {}),
        fields,
        ...(returnType !== undefined ? { returnType } : {}),
        span: vTok.span,
        nameSpan: vTok.span,
      });
      this.match("Comma");
    }
    this.expect("RBrace");
    return {
      tag: "EnumDecl",
      name: nameTok.text,
      nameSpan: nameTok.span,
      ...(univParams.length > 0 ? { univParams } : {}),
      params,
      ...(secondGroup !== undefined ? { indices: secondGroup } : {}),
      ...(targetSort !== undefined ? { targetSort } : {}),
      variants,
      span: start.span,
    };
  }

  private parseFnDecl(): SurfaceDecl {
    const start = this.expect("Keyword", "fn");
    const nameTok = this.expect("Ident");
    const univParams = this.parseUnivBinderList();
    const implicitParams: SurfaceParam[] = [];
    while (this.is("LBrace")) {
      implicitParams.push(...this.parseImplicitParamList());
    }
    const explicitParams = this.parseParamList();
    this.expect("Arrow");
    const retType = this.parseExpr();
    const body = this.parseBlock();
    return {
      tag: "FnDecl",
      name: nameTok.text,
      nameSpan: nameTok.span,
      ...(univParams.length > 0 ? { univParams } : {}),
      params: [...implicitParams, ...explicitParams],
      retType,
      body,
      span: start.span,
    };
  }

  private parseLawDecl(): SurfaceDecl {
    const start = this.expect("Keyword", "law");
    const nameTok = this.expect("Ident");
    const univParams = this.parseUnivBinderList();
    const implicitParams: SurfaceParam[] = [];
    while (this.is("LBrace")) {
      implicitParams.push(...this.parseImplicitParamList());
    }
    const explicitParams = this.parseParamList();
    this.expect("Colon");
    const goal = this.parseExpr();
    const proof = this.parseBlock();
    return {
      tag: "LawDecl",
      name: nameTok.text,
      nameSpan: nameTok.span,
      ...(univParams.length > 0 ? { univParams } : {}),
      params: [...implicitParams, ...explicitParams],
      goal,
      proof,
      span: start.span,
    };
  }

  private parseBlock(): SurfaceExpr {
    const start = this.expect("LBrace");
    const expr = this.parseBlockBody(start.span);
    this.expect("RBrace");
    return expr;
  }

  private parseBlockBody(startSpan: Span): SurfaceExpr {
    if (this.is("RBrace")) {
      return { tag: "UnitLit", span: startSpan };
    }
    if (this.match("Keyword", "let")) {
      return this.parseLetRest(true, startSpan);
    }
    const first = this.parseExpr();
    if (this.match("Semi")) {
      if (this.is("RBrace")) {
        return first;
      }
      const rest = this.parseBlockBody(this.peek().span);
      return {
        tag: "Let",
        name: "_",
        ty: null,
        val: first,
        body: rest,
        span: first.span,
      };
    }
    return first;
  }

  private parseLetRest(inBlock: boolean, startSpan: Span): SurfaceExpr {
    const nameTok = this.expect("Ident");
    let ty: SurfaceExpr | null = null;
    if (this.match("Colon")) {
      ty = this.parseExpr();
    }
    this.expect("Eq");
    const val = this.parseExpr();
    this.match("Semi");
    const body = inBlock ? this.parseBlockBody(this.peek().span) : this.parseExpr();
    return {
      tag: "Let",
      name: nameTok.text,
      nameSpan: nameTok.span,
      ty,
      val,
      body,
      span: startSpan,
    };
  }

  parseExpr(): SurfaceExpr {
    return this.parseArrowOrLam();
  }

  private parseArrowOrLam(): SurfaceExpr {
    // \x: A -> body  OR  \x -> body
    if (this.is("Backslash")) {
      const start = this.advance();
      const nameTok = this.expect("Ident");
      let paramType: SurfaceExpr | null = null;
      if (this.match("Colon")) {
        paramType = this.parseOr();
      }
      if (this.match("FatArrow") || this.match("Arrow")) {
        const body = this.parseArrowOrLam();
        return {
          tag: "Lam",
          param: nameTok.text,
          paramSpan: nameTok.span,
          paramType,
          body,
          span: start.span,
        };
      }
      throw new OwlError("Parser", "Expected '->' or '=>' in lambda", this.source, this.peek().span);
    }

    // (x: A, y: B) -> Ret   OR   (x: A, y: B) => body   OR   (x, y) => body
    if (this.is("LParen")) {
      const piAttempt = this.tryParse(() => {
        const start = this.expect("LParen");
        const params: SurfaceParam[] = [];
        while (!this.is("RParen")) {
          const pTok = this.expect("Ident");
          this.expect("Colon");
          const pTy = this.parseExpr();
          params.push({ name: pTok.text, ty: pTy, span: pTok.span });
          if (!this.match("Comma")) {
            break;
          }
        }
        this.expect("RParen");
        if (this.match("Arrow")) {
          const ret = this.parseArrowOrLam();
          if (params.length === 0) {
            return {
              tag: "Pi",
              param: "_",
              domain: { tag: "PrimType", kind: "Unit", span: start.span },
              codomain: ret,
              span: start.span,
            } satisfies SurfaceExpr;
          }
          return params.reduceRight<SurfaceExpr>(
            (acc, p) => ({
              tag: "Pi",
              param: p.name,
              ...(p.span !== undefined ? { paramSpan: p.span } : {}),
              domain: p.ty,
              codomain: acc,
              span: p.span,
            }),
            ret,
          );
        }
        if (this.match("FatArrow")) {
          const body = this.parseArrowOrLam();
          if (params.length === 0) {
            return {
              tag: "Lam",
              param: "_",
              paramType: { tag: "PrimType", kind: "Unit", span: start.span },
              body,
              span: start.span,
            } satisfies SurfaceExpr;
          }
          return params.reduceRight<SurfaceExpr>(
            (acc, p) => ({
              tag: "Lam",
              param: p.name,
              ...(p.span !== undefined ? { paramSpan: p.span } : {}),
              paramType: p.ty,
              body: acc,
              span: p.span,
            }),
            body,
          );
        }
        throw new OwlError("Parser", "Not a Pi or typed Lam", this.source, this.peek().span);
      });
      if (piAttempt !== null) {
        return piAttempt;
      }

      // Untyped lambda (x, y) => body
      const untypedLamAttempt = this.tryParse(() => {
        const start = this.expect("LParen");
        const names: Token[] = [];
        while (!this.is("RParen")) {
          names.push(this.expect("Ident"));
          if (!this.match("Comma")) {
            break;
          }
        }
        this.expect("RParen");
        this.expect("FatArrow");
        const body = this.parseArrowOrLam();
        if (names.length === 0) {
          return {
            tag: "Lam",
            param: "_",
            paramType: { tag: "PrimType", kind: "Unit", span: start.span },
            body,
            span: start.span,
          } satisfies SurfaceExpr;
        }
        return names.reduceRight<SurfaceExpr>(
          (acc, n) => ({
            tag: "Lam",
            param: n.text,
            paramSpan: n.span,
            paramType: null,
            body: acc,
            span: n.span,
          }),
          body,
        );
      });
      if (untypedLamAttempt !== null) {
        return untypedLamAttempt;
      }
    }

    // Single-ident untyped lambda: x => body
    if (this.is("Ident") && this.peek(1).kind === "FatArrow") {
      const nameTok = this.advance();
      this.advance();
      const body = this.parseArrowOrLam();
      return {
        tag: "Lam",
        param: nameTok.text,
        paramSpan: nameTok.span,
        paramType: null,
        body,
        span: nameTok.span,
      };
    }

    const left = this.parseOr();
    if (this.match("Arrow")) {
      const right = this.parseArrowOrLam();
      return {
        tag: "Pi",
        param: "_",
        domain: left,
        codomain: right,
        span: left.span,
      };
    }
    return left;
  }

  private parseOr(): SurfaceExpr {
    let left = this.parseAnd();
    while (this.match("OrOr")) {
      const right = this.parseAnd();
      left = { tag: "BinOp", op: "||", left, right, span: left.span };
    }
    return left;
  }

  private parseAnd(): SurfaceExpr {
    let left = this.parseComparison();
    while (this.match("AndAnd")) {
      const right = this.parseComparison();
      left = { tag: "BinOp", op: "&&", left, right, span: left.span };
    }
    return left;
  }

  private parseComparison(): SurfaceExpr {
    let left = this.parseAdditive();
    while (true) {
      let op: BinOpKind | null = null;
      if (this.match("TripleEq")) op = "===";
      else if (this.match("EqEq")) op = "==";
      else if (this.match("BangEq")) op = "!=";
      else if (this.match("Le")) op = "<=";
      else if (this.match("Lt")) op = "<";
      else if (this.match("Ge")) op = ">=";
      else if (this.is("Gt")) {
        if (this.stopAtGt > 0) break;
        this.advance();
        op = ">";
      }

      if (op === null) {
        break;
      }
      const right = this.parseAdditive();
      if (op === "===") {
        left = { tag: "EqType", ty: null, left, right, span: left.span };
      } else {
        left = { tag: "BinOp", op, left, right, span: left.span };
      }
    }
    return left;
  }

  private parseAdditive(): SurfaceExpr {
    let left = this.parseMultiplicative();
    while (true) {
      if (this.match("Plus")) {
        const right = this.parseMultiplicative();
        left = { tag: "BinOp", op: "+", left, right, span: left.span };
      } else if (this.match("Minus")) {
        const right = this.parseMultiplicative();
        left = { tag: "BinOp", op: "-", left, right, span: left.span };
      } else {
        break;
      }
    }
    return left;
  }

  private parseMultiplicative(): SurfaceExpr {
    let left = this.parseUnary();
    while (true) {
      if (this.match("Star")) {
        const right = this.parseUnary();
        left = { tag: "BinOp", op: "*", left, right, span: left.span };
      } else if (this.match("Slash")) {
        const right = this.parseUnary();
        left = { tag: "BinOp", op: "/", left, right, span: left.span };
      } else if (this.match("Percent")) {
        const right = this.parseUnary();
        left = { tag: "BinOp", op: "%", left, right, span: left.span };
      } else {
        break;
      }
    }
    return left;
  }

  private parseUnary(): SurfaceExpr {
    if (this.is("Bang")) {
      const tok = this.advance();
      return { tag: "UnaryOp", op: "!", expr: this.parseUnary(), span: tok.span };
    }
    if (this.is("Minus")) {
      const tok = this.advance();
      return { tag: "UnaryOp", op: "-", expr: this.parseUnary(), span: tok.span };
    }
    return this.parsePostfix();
  }

  private parsePostfix(): SurfaceExpr {
    let expr = this.parsePrimary();
    while (true) {
      if (this.match("LParen")) {
        const args: SurfaceExpr[] = [];
        const savedStopAtGt = this.stopAtGt;
        this.stopAtGt = 0;
        try {
          while (!this.is("RParen") && !this.is("EOF")) {
            args.push(this.parseExpr());
            if (!this.match("Comma")) {
              break;
            }
          }
        } finally {
          this.stopAtGt = savedStopAtGt;
        }
        this.expect("RParen");
        if (args.length === 0) {
          expr = {
            tag: "App",
            fn: expr,
            arg: { tag: "UnitLit", span: expr.span },
            emptyCall: true,
            span: expr.span,
          };
        } else {
          for (const a of args) {
            expr = { tag: "App", fn: expr, arg: a, span: expr.span };
          }
        }
      } else if (this.match("Dot")) {
        const fieldTok = this.expect("Ident");
        expr = { tag: "Field", target: expr, field: fieldTok.text, span: fieldTok.span };
      } else if (this.match("At")) {
        this.expect("LBrace");
        const levels: LevelExpr[] = [];
        while (!this.is("RBrace") && !this.is("EOF")) {
          levels.push(this.parseLevelExpr());
          if (!this.match("Comma")) {
            break;
          }
        }
        this.expect("RBrace");
        expr = { tag: "UnivInst", target: expr, levels, span: expr.span };
      } else {
        break;
      }
    }
    return expr;
  }

  private parsePrimary(): SurfaceExpr {
    const tok = this.peek();

    if (tok.kind === "Number") {
      this.advance();
      return {
        tag: "IntToken",
        value: BigInt(tok.text),
        explicitNat: tok.explicitNat ?? false,
        span: tok.span,
      };
    }

    if (tok.kind === "String") {
      this.advance();
      return { tag: "StringLit", value: tok.text, span: tok.span };
    }

    if (tok.kind === "Keyword") {
      switch (tok.text) {
        case "true":
          this.advance();
          return { tag: "BoolLit", value: true, span: tok.span };
        case "false":
          this.advance();
          return { tag: "BoolLit", value: false, span: tok.span };
        case "unit":
          this.advance();
          return { tag: "UnitLit", span: tok.span };
        case "Prop":
          this.advance();
          return { tag: "Sort", level: 0, span: tok.span };
        case "Sort": {
          this.advance();
          this.expect("LParen");
          const lvl = this.parseLevelExpr();
          this.expect("RParen");
          if (lvl.tag === "Lit") {
            return { tag: "Sort", level: lvl.value, span: tok.span };
          }
          return { tag: "Sort", level: -1, levelExpr: lvl, span: tok.span };
        }
        case "Type": {
          this.advance();
          if (this.match("LParen")) {
            const inner = this.parseLevelExpr();
            this.expect("RParen");
            const shifted = addOffset(inner, 1);
            if (shifted.tag === "Lit") {
              return { tag: "Sort", level: shifted.value, span: tok.span };
            }
            return { tag: "Sort", level: -1, levelExpr: shifted, span: tok.span };
          }
          return { tag: "Sort", level: 1, span: tok.span };
        }
        case "Nat":
        case "Int":
        case "Bool":
        case "String":
        case "Unit":
          this.advance();
          return { tag: "PrimType", kind: tok.text as PrimKind, span: tok.span };
        case "Eq": {
          this.advance();
          this.expect("Lt");
          const savedStopAtGt = this.stopAtGt;
          this.stopAtGt = savedStopAtGt + 1;
          let ty: SurfaceExpr;
          try {
            ty = this.parseExpr();
          } finally {
            this.stopAtGt = savedStopAtGt;
          }
          this.expect("Gt");
          this.expect("LParen");
          const left = this.parseExpr();
          this.expect("Comma");
          const right = this.parseExpr();
          this.expect("RParen");
          return { tag: "EqType", ty, left, right, span: tok.span };
        }
        case "refl":
          this.advance();
          return { tag: "Refl", span: tok.span };
        case "linear":
          this.advance();
          return { tag: "Linear", span: tok.span };
        case "by": {
          this.advance();
          if (this.match("Keyword", "linear")) {
            return { tag: "Linear", span: tok.span };
          }
          if (this.match("Ident", "decide")) {
            return { tag: "Decide", span: tok.span };
          }
          throw new OwlError(
            "Parser",
            `Expected 'linear' or 'decide' after 'by', got '${this.peek().text}'`,
            this.source,
            this.peek().span,
          );
        }
        case "sym": {
          this.advance();
          this.expect("LParen");
          const proof = this.parseExpr();
          this.expect("RParen");
          return { tag: "Sym", proof, span: tok.span };
        }
        case "trans": {
          this.advance();
          this.expect("LParen");
          const left = this.parseExpr();
          this.expect("Comma");
          const right = this.parseExpr();
          this.expect("RParen");
          return { tag: "Trans", left, right, span: tok.span };
        }
        case "absurd": {
          this.advance();
          this.expect("LParen");
          const proof = this.parseExpr();
          this.expect("RParen");
          return { tag: "Absurd", proof, span: tok.span };
        }
        case "rewrite": {
          this.advance();
          const eqProof = this.parseExpr();
          if (!this.match("Semi") && !this.match("Ident", "in")) {
            throw new OwlError(
              "Parser",
              "Expected ';' or 'in' after rewrite proof",
              this.source,
              this.peek().span,
            );
          }
          const body = this.parseExpr();
          return { tag: "Rewrite", eqProof, body, span: tok.span };
        }
        case "injection": {
          this.advance();
          this.expect("LParen");
          const proof = this.parseExpr();
          let fieldIndex = 0;
          if (this.match("Comma")) {
            const idxTok = this.expect("Number");
            fieldIndex = Number(idxTok.text);
          }
          this.expect("RParen");
          return { tag: "Injection", proof, fieldIndex, span: tok.span };
        }
        case "let":
          this.advance();
          return this.parseLetRest(false, tok.span);
        case "if":
          return this.parseIf();
        case "match":
          return this.parseMatch();
      }
    }

    if (tok.kind === "Ident") {
      this.advance();
      return { tag: "Var", name: tok.text, span: tok.span };
    }

    if (tok.kind === "LParen") {
      this.advance();
      if (this.match("RParen")) {
        return { tag: "UnitLit", span: tok.span };
      }
      const savedStopAtGt = this.stopAtGt;
      this.stopAtGt = 0;
      let inner: SurfaceExpr;
      try {
        inner = this.parseExpr();
      } finally {
        this.stopAtGt = savedStopAtGt;
      }
      this.expect("RParen");
      return inner;
    }

    if (tok.kind === "LBrace") {
      return this.parseBraceExpr();
    }

    throw new OwlError(
      "Parser",
      `Unexpected token '${tok.text || tok.kind}'`,
      this.source,
      tok.span,
    );
  }

  private parseIf(): SurfaceExpr {
    const start = this.expect("Keyword", "if");
    const savedStopAtGt = this.stopAtGt;
    this.stopAtGt = 0;
    let cond: SurfaceExpr;
    let thenBranch: SurfaceExpr;
    let elseBranch: SurfaceExpr;
    try {
      cond = this.parseExpr();
      thenBranch = this.parseBlock();
      this.expect("Keyword", "else");
      elseBranch = this.is("Keyword", "if") ? this.parseIf() : this.parseBlock();
    } finally {
      this.stopAtGt = savedStopAtGt;
    }
    return { tag: "If", cond, thenBranch, elseBranch, span: start.span };
  }

  private parseMatch(): SurfaceExpr {
    const start = this.expect("Keyword", "match");
    const scrutinee = this.parseExpr();
    let asName: string | undefined;
    let asSpan: Span | undefined;
    if (this.match("Keyword", "as")) {
      const asTok = this.expect("Ident");
      asName = asTok.text;
      asSpan = asTok.span;
    }
    let returnMotive: SurfaceExpr | undefined;
    if (this.match("Ident", "return")) {
      returnMotive = this.parseExpr();
    }
    this.expect("LBrace");
    const cases: SurfaceMatchCase[] = [];
    while (!this.is("RBrace") && !this.is("EOF")) {
      const caseTok = this.expect("Keyword", "case");
      let enumQualifier: string | undefined;
      let qualifierSpan: Span | undefined;
      let variant: string;
      let variantSpan: Span;
      if (this.is("Number") && this.peek().text === "0") {
        const zeroTok = this.advance();
        variant = "Zero";
        variantSpan = zeroTok.span;
      } else {
        const firstIdent = this.expect("Ident");
        variant = firstIdent.text;
        variantSpan = firstIdent.span;
        if (this.match("Dot")) {
          enumQualifier = firstIdent.text;
          qualifierSpan = firstIdent.span;
          const vTok = this.expect("Ident");
          variant = vTok.text;
          variantSpan = vTok.span;
        }
      }
      const bindings: string[] = [];
      const bindingSpans: Span[] = [];
      if (this.match("LParen")) {
        while (!this.is("RParen") && !this.is("EOF")) {
          const bTok = this.expect("Ident");
          bindings.push(bTok.text);
          bindingSpans.push(bTok.span);
          if (!this.match("Comma")) {
            break;
          }
        }
        this.expect("RParen");
      }
      this.expect("FatArrow");
      const body = this.is("LBrace") ? this.parseBlock() : this.parseExpr();
      this.match("Comma");
      cases.push({
        variant,
        ...(enumQualifier !== undefined ? { enumQualifier } : {}),
        ...(qualifierSpan !== undefined ? { qualifierSpan } : {}),
        bindings,
        bindingSpans,
        variantSpan,
        body,
        span: caseTok.span,
      });
    }
    this.expect("RBrace");
    return {
      tag: "Match",
      scrutinee,
      ...(asName !== undefined ? { asName } : {}),
      ...(asSpan !== undefined ? { asSpan } : {}),
      ...(returnMotive !== undefined ? { returnMotive } : {}),
      cases,
      span: start.span,
    };
  }

  private parseBraceExpr(): SurfaceExpr {
    const start = this.expect("LBrace");
    if (this.match("RBrace")) {
      return { tag: "RecordLit", spread: null, fields: [], span: start.span };
    }

    // Spread record literal: { ...base, k: v }
    if (this.match("Spread")) {
      const spread = this.parseExpr();
      const fields: SurfaceRecordFieldVal[] = [];
      while (this.match("Comma")) {
        if (this.is("RBrace")) {
          break;
        }
        const fTok = this.expect("Ident");
        this.expect("Colon");
        const val = this.parseExpr();
        fields.push({ name: fTok.text, val, span: fTok.span });
      }
      this.expect("RBrace");
      return { tag: "RecordLit", spread, fields, span: start.span };
    }

    // Record literal, RecordType, or Refinement type `{ x: T | P }`
    if (this.is("Ident") && this.peek(1).kind === "Colon") {
      const firstField = this.advance();
      this.expect("Colon");
      const firstVal = this.parseExpr();
      if (this.match("Pipe")) {
        const pred = this.parseExpr();
        this.expect("RBrace");
        return {
          tag: "RecordType",
          fields: [
            { name: "value", ty: firstVal, span: firstField.span },
            {
              name: "prf",
              ty:
                firstField.text === "value"
                  ? pred
                  : {
                      tag: "Let",
                      name: firstField.text,
                      nameSpan: firstField.span,
                      ty: null,
                      val: { tag: "Var", name: "value", span: firstField.span },
                      body: pred,
                      span: pred.span,
                    },
              span: pred.span,
            },
          ],
          span: start.span,
        };
      }
      const fields: SurfaceRecordFieldVal[] = [{ name: firstField.text, val: firstVal, span: firstField.span }];
      while (this.match("Comma")) {
        if (this.is("RBrace")) {
          break;
        }
        const fTok = this.expect("Ident");
        this.expect("Colon");
        const val = this.parseExpr();
        fields.push({ name: fTok.text, val, span: fTok.span });
      }
      this.expect("RBrace");
      return { tag: "RecordLit", spread: null, fields, span: start.span };
    }

    // Explicit typed equality: { lhs == rhs : T }
    const eqAttempt = this.tryParse(() => {
      const lhs = this.parseAdditive();
      if (this.match("EqEq") || this.match("TripleEq")) {
        const rhs = this.parseAdditive();
        this.expect("Colon");
        const ty = this.parseExpr();
        this.expect("RBrace");
        return { tag: "EqType", ty, left: lhs, right: rhs, span: start.span } satisfies SurfaceExpr;
      }
      throw new OwlError("Parser", "Not braced EqType", this.source, this.peek().span);
    });
    if (eqAttempt !== null) {
      return eqAttempt;
    }

    // Fallback: block expression { let ...; expr }
    const blockBody = this.parseBlockBody(start.span);
    this.expect("RBrace");
    return blockBody;
  }
}

export function parseProgram(source: string): SurfaceDecl[] {
  const tokens = tokenize(source);
  return new Parser(source, tokens).parseProgram();
}

export function parseExpr(source: string): SurfaceExpr {
  const tokens = tokenize(source);
  const parser = new Parser(source, tokens);
  const expr = parser.parseExpr();
  return expr;
}
