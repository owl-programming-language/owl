import assert from "node:assert/strict";
import test from "node:test";
import {
  OwlError,
  generateLeanFromHoo,
  hoo,
  inspectHoo,
  resolveLeanBin,
  verifyLeanCode,
} from "../src/index.mts";

function assertOwlRejects(label: string, fn: () => unknown): void {
  assert.throws(
    fn,
    (err: unknown) => err instanceof OwlError,
    `Expected OwlError rejection for: ${label}`,
  );
}

test("Systematic CIC Kernel Soundness Probes (32 probes across 6 subsystems)", () => {
  // === 1. Universes, Stratification & Predicativity (including Lean #14613 imax patterns) ===
  assertOwlRejects("U1: Type : Type direct annotation", () =>
    inspectHoo(`fn bad() -> Type { Type }`),
  );
  assertOwlRejects("U2: Type(0) in Type(0) (Sort 1 in Sort 1)", () =>
    inspectHoo(`fn bad() -> Type(0) { Type(0) }`),
  );
  assertOwlRejects("U3: LargeBox inductive in Type carrying Type", () =>
    inspectHoo(`inductive LargeBox : Type { Mk(A: Type) }`),
  );
  assertOwlRejects("U4: Polymorphic Sort(u) non-singleton elimination into Nat", () =>
    inspectHoo(`
      inductive PBox@{u}(A: Sort(u)) : Sort(u) { B1(a: A), B2(a: A) }
      fn bad@{u}{A: Sort(u)}(b: PBox(A)) -> Nat {
        match b { case B1(_) => 1n, case B2(_) => 2n }
      }
    `),
  );
  assertOwlRejects("U5: imax(1, u) Predicativity — storing Type(1) field into Sort(imax(1, u))", () =>
    inspectHoo(`
      inductive Wrap@{u}(A: Type(1)) : Sort(imax(1, u)) { Mk(a: A) }
    `),
  );
  assertOwlRejects("U6: Unbound universe variable leak", () =>
    inspectHoo(`fn leak() -> Type(u) { Nat }`),
  );

  // === 2. Strict Positivity, Nested Inductives (#14576), Reynolds & Mutual (#4279) ===
  assertOwlRejects("P1: Direct negative occurrence (Self -> FalseP)", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      inductive Loop { Mk(f: Loop -> FalseP) }
    `),
  );
  assertOwlRejects("P2: Reynolds double-negation ((X -> FalseP) -> FalseP)", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      inductive Cont : Prop { Mk(f: (Cont -> FalseP) -> FalseP) }
    `),
  );
  assertOwlRejects("P3: TypeAlias negative occurrence bypass", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      type Neg(X: Type) = X -> FalseP
      inductive Bad { Mk(f: Neg(Bad)) }
    `),
  );
  assertOwlRejects("P4: Hurkens higher-order Prop constructor", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      type PSet(X: Type) = X -> Prop
      inductive U : Prop { Mk(f: (X: Prop) -> (PSet(PSet(X)) -> X) -> PSet(PSet(X))) }
    `),
  );
  assertOwlRejects("P5: Negative nested inductive Endo(Bad)", () =>
    inspectHoo(`
      inductive Endo(X: Type) { Mk(f: X -> X) }
      inductive Bad { Wrap(e: Endo(Bad)) }
    `),
  );
  assertOwlRejects("P6: Nested inductive inside indexed Prop container (Bug N4)", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      inductive IdxContainer(X: Prop, Q: Prop) : Prop {
        Mk : IdxContainer(X, X -> FalseP)
      }
      inductive Bad : Prop {
        Wrap{Q: Prop}(c: IdxContainer(Bad, Q), q: Q)
      }
    `),
  );
  assertOwlRejects("P7: Cross-universe nested inductive (Prop container inside Type inductive, Bug N4)", () =>
    inspectHoo(`
      inductive WrapProp(X: Type) : Prop {
        Mk(x: X)
      }
      inductive Bad : Type {
        Node(w: WrapProp(Bad))
      }
    `),
  );
  assertOwlRejects("P8: Mutual inductive mixing Prop and Type universes (Bug N3)", () =>
    inspectHoo(`
      mutual {
        inductive P : Prop { MkP(t: T) }
        inductive T : Type { MkT(p: P) }
      }
    `),
  );
  assertOwlRejects("P9: Mutual inductive parameter-count gap Russell paradox (Coq #4279 / Bug N3)", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      mutual {
        inductive A(T: Type) {
          MkA(b: B(T, A(T) -> FalseP))
        }
        inductive B(T: Type, V: Prop) {
          MkB(f: V)
        }
      }
    `),
  );
  assertOwlRejects("P10: Mutual inductive parameter-type mismatch", () =>
    inspectHoo(`
      mutual {
        inductive EvenList(A: Type) { Nil, Cons(h: A, t: OddList(Nat)) }
        inductive OddList(B: Nat) { OCons(t: EvenList(Nat)) }
      }
    `),
  );
  assertOwlRejects("P11: Nested inductive inside non-positive phantom parameter container", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      inductive Phantom(X: Type) { Mk(f: X -> FalseP) }
      inductive Bad { Wrap(p: Phantom(Bad)) }
    `),
  );

  // === 3. Termination & Guard Checker (including Bug N1 PolyProp) ===
  assertOwlRejects("T1: Non-decreasing self recursion", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      fn loop(n: Nat) -> FalseP { loop(n) }
    `),
  );
  assertOwlRejects("T2: Guard bypass via local let alias", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      fn loop(n: Nat) -> FalseP { let g = loop; g(n) }
    `),
  );
  assertOwlRejects("T3: Guard bypass via higher-order non-recursive PolyProp field (Bug N1)", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      inductive PolyProp : Prop {
        Mk(run: (P: Prop) -> P -> P)
      }
      law boom(x: PolyProp) : FalseP {
        match x {
          case Mk(run) => boom(run(PolyProp, x))
        }
      }
    `),
  );
  assertOwlRejects("T4: Mutual law parameter-swapping non-termination (Issue #1 P0-3)", () =>
    inspectHoo(`
      mutual {
        law bad(a: Nat, b: Nat) : a === 0n {
          match a {
            case 0n => refl,
            case Succ(k) => bad(a, k),
          }
        }
      }
    `),
  );
  assertOwlRejects("T5: Non-terminating mutual ping/pong", () =>
    inspectHoo(`
      mutual {
        fn ping(n: Nat) -> Nat { pong(n) }
        fn pong(n: Nat) -> Nat { ping(n) }
      }
    `),
  );

  // === 4. Proof Irrelevance, Prop Elimination & Cross-Module Shadowing (Bug N5) ===
  assertOwlRejects("R1: Large elimination of 2-variant Prop into Nat", () =>
    inspectHoo(`
      inductive Choice : Prop { Left, Right }
      fn bad(c: Choice) -> Nat {
        match c { case Left => 0n, case Right => 1n }
      }
    `),
  );
  assertOwlRejects("R2: Singleton elimination carrying Nat data into Nat", () =>
    inspectHoo(`
      inductive Secret : Prop { Hide(n: Nat) }
      fn leak(s: Secret) -> Nat { match s { case Hide(n) => n } }
    `),
  );
  assertOwlRejects("R3: Prop equality absurd (TwoP.P1 === TwoP.P2)", () =>
    inspectHoo(`
      inductive TwoP : Prop { P1, P2 }
      law bad() : 0n === 1n { absurd((refl : TwoP.P1 === TwoP.P2)) }
    `),
  );
  assertOwlRejects("R4: Cross-module shadowed Prop enum GADT match must NOT lose isProp (Bug N5)", () => {
    const ModA = hoo(`inductive TwoP : Prop { P1, P2 }`);
    return hoo(
      { ModA },
      `
        inductive TwoP : Type { P1, P2 }
        inductive G(p: ModA.TwoP) : Type { Mk : G(ModA.TwoP.P1) }
        fn boom(g: G(ModA.TwoP.P2)) -> Nat { match g {} }
      `,
    );
  });

  // === 5. Dependent Pattern Matching, Type-Ctor Injectivity (Bug N2) & Motives ===
  assertOwlRejects("D1: Cantor / Chung-Kil Hur type-constructor injectivity paradox (Bug N2)", () =>
    inspectHoo(`
      inductive FalseP : Prop {}
      inductive Box(F: Prop -> Prop) : Prop {}
      inductive Unbox(p: Prop, F: Prop -> Prop) : Prop {
        Mk{G: Prop -> Prop} : Unbox(Box(G), G)
      }
      inductive Diag(p: Prop) : Prop {
        MkD{F: Prop -> Prop}(eq: Unbox(p, F), notSelf: F(p) -> FalseP) : Diag(p)
      }
      law notDiagB(d: Diag(Box(Diag))) : FalseP {
        match d {
          case MkD(eq, notSelf) =>
            match eq {
              case Mk => notSelf(d)
            }
        }
      }
    `),
  );
  assertOwlRejects("D2: Type-index disjointness claim Expr(T) impossible branch on Type (Bug N2)", () =>
    inspectHoo(`
      inductive TyBox(T: Type) : Type { MkNat : TyBox(Nat) }
      fn bad(x: TyBox(Bool)) -> Nat { match x {} }
    `),
  );
  assertOwlRejects("D3: Forged match return motive escaping outer expected type", () =>
    inspectHoo(`
      inductive Flag { A, B }
      law bad(f: Flag) : 0n === 1n {
        match f as _ return 0n === 0n {
          case A => refl,
          case B => refl,
        }
      }
    `),
  );
  assertOwlRejects("D4: Dependent injection with non-convertible prefix field", () =>
    inspectHoo(`
      fn depTy(b: Bool) -> Type { if b { Nat } else { Bool } }
      inductive DepPair { Mk(b: Bool, v: depTy(b)) }
      law bad(h: DepPair.Mk(true, 0n) === DepPair.Mk(false, false)) : 0n === 0n {
        let _x = injection(h, 1);
        refl
      }
    `),
  );
  assertOwlRejects("D5: Rewrite into non-Prop Nat type leaking VProof", () =>
    inspectHoo(`
      fn sneak(h: 0n === 0n) -> Nat { rewrite h in 0n }
    `),
  );

  // === 6. Linear Arithmetic Solver ===
  assertOwlRejects("L1: Large DNF > 8 branches must fail safely rather than truncate to sound subset", () =>
    inspectHoo(`
      law badBigOr(a: Nat, b: Nat, c: Nat, d: Nat)
        : (a >= 1n) {
        if ((a == 1n || a == 2n || a == 3n || a == 4n || a == 5n) &&
            (b == 1n || b == 2n || b == 3n)) {
          by linear
        } else {
          by linear
        }
      }
    `),
  );
});

test("Differential Kernel Conformance (Negative): 14 canonical exploits rejected by BOTH Owl and Lean 4.36", () => {
  const leanBin = resolveLeanBin();

  const negativeCases: ReadonlyArray<{
    readonly name: string;
    readonly hooCode: string;
    readonly leanCode: string;
  }> = [
    {
      name: "Girard / Type in Type",
      hooCode: `fn girard() -> Type { Type }`,
      leanCode: `def girard : Type := Type`,
    },
    {
      name: "Large predicativity violation in inductive field",
      hooCode: `inductive Box : Type { Mk(A: Type) }`,
      leanCode: `inductive Box : Type where | Mk (A : Type)`,
    },
    {
      name: "Non-positive self arrow (Loop -> False)",
      hooCode: `
        inductive FalseP : Prop {}
        inductive Loop { Mk(f: Loop -> FalseP) }
      `,
      leanCode: `inductive Loop : Type where | Mk (f : Loop → False)`,
    },
    {
      name: "Reynolds double-negation positivity violation",
      hooCode: `
        inductive FalseP : Prop {}
        inductive Cont : Prop { Mk(f: (Cont -> FalseP) -> FalseP) }
      `,
      leanCode: `inductive Cont : Prop where | Mk (f : (Cont → False) → False)`,
    },
    {
      name: "Nested inductive inside indexed Prop container (#14576 sibling)",
      hooCode: `
        inductive FalseP : Prop {}
        inductive IdxC(X: Prop, Q: Prop) : Prop { Mk : IdxC(X, X -> FalseP) }
        inductive Bad : Prop { Wrap{Q: Prop}(c: IdxC(Bad, Q), q: Q) }
      `,
      leanCode: `
        inductive IdxC (X : Prop) : Prop → Prop where
          | Mk : IdxC X (X → False)
        inductive Bad : Prop where
          | Wrap {Q : Prop} (c : IdxC Bad Q) (q : Q)
      `,
    },
    {
      name: "Cross-universe nested inductive (Prop container inside Type)",
      hooCode: `
        inductive WrapP(X: Type) : Prop { Mk(x: X) }
        inductive Bad : Type { Node(w: WrapP(Bad)) }
      `,
      leanCode: `
        inductive WrapP (X : Type) : Prop where | Mk (x : X)
        inductive Bad : Type where | Node (w : WrapP Bad)
      `,
    },
    {
      name: "Mutual inductive mixing Prop and Type",
      hooCode: `
        mutual {
          inductive P : Prop { MkP(t: T) }
          inductive T : Type { MkT(p: P) }
        }
      `,
      leanCode: `
        mutual
          inductive P : Prop where | MkP (t : T)
          inductive T : Type where | MkT (p : P)
        end
      `,
    },
    {
      name: "Mutual inductive parameter-count mismatch (Coq #4279 sibling)",
      hooCode: `
        inductive FalseP : Prop {}
        mutual {
          inductive A(T: Type) { MkA(b: B(T, A(T) -> FalseP)) }
          inductive B(T: Type, V: Prop) { MkB(f: V) }
        }
      `,
      leanCode: `
        mutual
          inductive A (T : Type) : Prop where
            | MkA (b : B T (A T → False))
          inductive B (T : Type) (V : Prop) : Prop where
            | MkB (f : V)
        end
      `,
    },
    {
      name: "Higher-order non-recursive PolyProp field guard bypass",
      hooCode: `
        inductive FalseP : Prop {}
        inductive PolyProp : Prop { Mk(run: (P: Prop) -> P -> P) }
        law boom(x: PolyProp) : FalseP {
          match x { case Mk(run) => boom(run(PolyProp, x)) }
        }
      `,
      leanCode: `
        inductive PolyProp : Prop where | Mk (run : (P : Prop) → P → P)
        theorem boom (x : PolyProp) : False := by
          cases x with
          | Mk run => exact boom (run PolyProp x)
      `,
    },
    {
      name: "Cantor / Hur type-constructor injectivity paradox in Prop",
      hooCode: `
        inductive FalseP : Prop {}
        inductive Box(F: Prop -> Prop) : Prop {}
        inductive Unbox(p: Prop, F: Prop -> Prop) : Prop {
          Mk{G: Prop -> Prop} : Unbox(Box(G), G)
        }
        inductive Diag(p: Prop) : Prop {
          MkD{F: Prop -> Prop}(eq: Unbox(p, F), notSelf: F(p) -> FalseP) : Diag(p)
        }
        law notDiagB(d: Diag(Box(Diag))) : FalseP {
          match d {
            case MkD(eq, notSelf) =>
              match eq { case Mk => notSelf(d) }
          }
        }
      `,
      leanCode: `
        inductive Box (F : Prop → Prop) : Prop where
        inductive Unbox : Prop → (Prop → Prop) → Prop where
          | Mk {G : Prop → Prop} : Unbox (Box G) G
        inductive Diag (p : Prop) : Prop where
          | MkD {F : Prop → Prop} (eq : Unbox p F) (notSelf : F p → False) : Diag p
        theorem notDiagB (d : Diag (Box Diag)) : False := by
          cases d with
          | MkD eq notSelf =>
            cases eq with
            | Mk => exact notSelf d
      `,
    },
    {
      name: "Two-variant Prop large elimination into Nat",
      hooCode: `
        inductive Choice : Prop { Left, Right }
        fn bad(c: Choice) -> Nat {
          match c { case Left => 0n, case Right => 1n }
        }
      `,
      leanCode: `
        inductive Choice : Prop where | Left | Right
        def bad (c : Choice) : Nat := match c with | .Left => 0 | .Right => 1
      `,
    },
    {
      name: "Singleton Prop elimination carrying Nat",
      hooCode: `
        inductive Secret : Prop { Hide(n: Nat) }
        fn leak(s: Secret) -> Nat { match s { case Hide(n) => n } }
      `,
      leanCode: `
        inductive Secret : Prop where | Hide (n : Nat)
        def leak (s : Secret) : Nat := match s with | .Hide n => n
      `,
    },
    {
      name: "Non-terminating direct recursion",
      hooCode: `
        inductive FalseP : Prop {}
        fn loop(n: Nat) -> FalseP { loop(n) }
      `,
      leanCode: `def loop (n : Nat) : False := loop n`,
    },
    {
      name: "Polymorphic Sort(u) non-singleton elimination into Nat",
      hooCode: `
        inductive PBox@{u}(A: Sort(u)) : Sort(u) { B1(a: A), B2(a: A) }
        fn bad@{u}{A: Sort(u)}(b: PBox(A)) -> Nat {
          match b { case B1(_) => 1n, case B2(_) => 2n }
        }
      `,
      leanCode: `
        inductive PBox.{u} (A : Sort u) : Sort u where | B1 (a : A) | B2 (a : A)
        def bad.{u} {A : Sort u} (b : PBox A) : Nat :=
          match b with | .B1 _ => 1 | .B2 _ => 2
      `,
    },
  ];

  for (const c of negativeCases) {
    assertOwlRejects(c.name, () => inspectHoo(c.hooCode));
    if (leanBin) {
      const leanRes = verifyLeanCode(c.leanCode);
      assert.equal(
        leanRes.ok,
        false,
        `Lean 4 unexpectedly accepted negative conformance case: ${c.name}`,
      );
    }
  }
});

test("Differential Kernel Conformance (Positive): valid CIC constructions accepted & cross-verified by BOTH Owl and Lean 4.36", () => {
  const leanBin = resolveLeanBin();

  const positiveCases: ReadonlyArray<{ readonly name: string; readonly hooCode: string }> = [
    {
      name: "Polymorphic identity & composition",
      hooCode: `
        fn id{A: Type}(x: A) -> A { x }
        law id_idem{A: Type}(x: A) : id(id(x)) === x { refl }
      `,
    },
    {
      name: "Nat structural recursion & associativity of addNat",
      hooCode: `
        fn addNat(a: Nat, b: Nat) -> Nat {
          match a {
            case 0n => b,
            case Succ(k) => addNat(k, b) + 1n,
          }
        }
        law add_zero_right(a: Nat) : addNat(a, 0n) === a {
          match a {
            case 0n => refl,
            case Succ(k) => rewrite add_zero_right(k) in refl,
          }
        }
      `,
    },
    {
      name: "Length-indexed Vec(T, n) impossible VNil branch & head",
      hooCode: `
        inductive Vec(T: Type, n: Nat) : Type {
          VNil : Vec(T, 0n),
          VCons{m: Nat}(head: T, tail: Vec(T, m)) : Vec(T, m + 1n),
        }
        fn vhead{T: Type, n: Nat}(xs: Vec(T, n + 1n)) -> T {
          match xs { case VCons(h, _t) => h }
        }
      `,
    },
    {
      name: "Nested inductive RoseTree with mutual sumTree/sumForest",
      hooCode: `
        inductive RoseList(T: Type) {
          RNil,
          RCons(head: T, tail: RoseList(T)),
        }
        inductive RoseTree(T: Type) {
          Node(val: T, children: RoseList(RoseTree(T))),
        }
        mutual {
          fn sumTree(t: RoseTree(Nat)) -> Nat {
            match t { case Node(v, cs) => v + sumForest(cs) }
          }
          fn sumForest(cs: RoseList(RoseTree(Nat))) -> Nat {
            match cs { case RNil => 0n, case RCons(h, t) => sumTree(h) + sumForest(t) }
          }
        }
        law leaf_eq(v: Nat) : sumTree(RoseTree.Node(v, RoseList.RNil)) === v { refl }
      `,
    },
    {
      name: "Mutual EvenNat / OddNat inductives and functions",
      hooCode: `
        mutual {
          inductive EvenNat { EZero, ESucc(prev: OddNat) }
          inductive OddNat { OSucc(prev: EvenNat) }
        }
        mutual {
          fn evenToNat(e: EvenNat) -> Nat {
            match e { case EZero => 0n, case ESucc(o) => 1n + oddToNat(o) }
          }
          fn oddToNat(o: OddNat) -> Nat {
            match o { case OSucc(e) => 1n + evenToNat(e) }
          }
        }
        law two_eq() : evenToNat(EvenNat.ESucc(OddNat.OSucc(EvenNat.EZero))) === 2n { refl }
      `,
    },
    {
      name: "Universe-polymorphic PList@{u} across Sort(u)",
      hooCode: `
        inductive PList@{u}(A: Sort(u)) : Sort(max(1, u)) {
          PNil,
          PCons(head: A, tail: PList@{u}(A)),
        }
        fn pheadOr@{u}{A: Sort(u)}(xs: PList@{u}(A), fallback: A) -> A {
          match xs { case PNil => fallback, case PCons(h, _) => h }
        }
        law phead_cons@{u}{A: Sort(u)}(x: A, fallback: A) :
          pheadOr@{u}(PList.PCons(x, PList.PNil), fallback) === x { refl }
      `,
    },
    {
      name: "Empty Prop elimination (FalseP -> FalseP -> ...)",
      hooCode: `
        inductive FalseP : Prop {}
        fn exFalso{A: Type}(f: FalseP) -> A { match f {} }
      `,
    },
    {
      name: "Linear arithmetic conservation with refinement Sigma type",
      hooCode: `
        type Positive = { n: Nat | n >= 1n }
        fn addOne(p: Positive) -> Nat { p.value + 1n }
        law addOne_ge_2(p: Positive) : addOne(p) >= 2n {
          let _h = p.prf;
          by linear
        }
      `,
    },
  ];

  for (const c of positiveCases) {
    assert.doesNotThrow(() => inspectHoo(c.hooCode), `Owl failed on positive case: ${c.name}`);
    if (leanBin) {
      const leanCode = generateLeanFromHoo(c.hooCode);
      const res = verifyLeanCode(leanCode);
      assert.equal(res.ok, true, `Lean 4 rejected exported positive case '${c.name}':\n${res.output}\n---\n${leanCode}`);
      assert.equal(res.output.trim(), "", `Lean 4 emitted warnings on '${c.name}':\n${res.output}`);
    }
  }
});
