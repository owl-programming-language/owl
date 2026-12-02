import { hoo } from "../src/index.mts";

// Full CIC Showcase (Steps A + B + C):
// 1. Refinement types & Σ-records (erased proofs)
// 2. Indexed inductive families (`Vec`) & GADT (`Expr`)
// 3. Inductive `Prop` & singleton elimination
// 4. Universe polymorphism `PList@{u}` (used over both `Nat` and `Type`)
// 5. Nested inductive `RoseTree(T)` with `List(RoseTree(T))` and `mutual` recursion
const FullCIC = hoo(`
  // Step A: Refinement type with compile-time / check()-time proof erasure
  type NonEmptyConfig = {
    name: String,
    replicas: { n: Nat | n >= 1n },
  }

  fn replicaCount(cfg: NonEmptyConfig) -> Nat {
    cfg.replicas.value
  }

  // Step B: Indexed length-safe Vec & typed GADT Expr
  inductive Vec(T: Type, n: Nat) {
    VNil : Vec(T, 0n),
    VCons { m: Nat } (head: T, tail: Vec(T, m)) : Vec(T, m + 1n),
  }

  fn vhead{T: Type, n: Nat}(xs: Vec(T, n + 1n)) -> T {
    match xs {
      case VCons(h, _t) => h
    }
  }

  // Step C: Universe polymorphism across Type levels u = 0, u = 1
  inductive PList@{u}(T: Type(u)) : Type(u) {
    Nil,
    Cons(head: T, tail: PList(T)),
  }

  fn plen@{u}{T: Type(u)}(xs: PList(T)) -> Nat {
    match xs {
      case Nil => 0n
      case Cons(_h, t) => 1n + plen(t)
    }
  }

  // Step C: Nested inductive RoseTree + mutual structural recursion
  inductive RoseTree(T: Type) {
    Node(val: T, children: PList(RoseTree(T))),
  }

  mutual {
    fn sumRose(tr: RoseTree(Nat)) -> Nat {
      match tr {
        case Node(v, cs) => v + sumForest(cs)
      }
    }

    fn sumForest(cs: PList(RoseTree(Nat))) -> Nat {
      match cs {
        case Nil => 0n
        case Cons(h, t) => sumRose(h) + sumForest(t)
      }
    }

    law sumRose_leaf(v: Nat) : sumRose(RoseTree.Node(v, PList.Nil)) === v {
      refl
    }
  }

  // Kernel-verified universe-polymorphic theorem: PList(Type) at Type(1)
  law type_level_list_len() : plen(PList.Cons(Nat, PList.Cons(Bool, PList.Nil))) === 2n {
    refl
  }

  law vec_head_sound(h: Nat, t: Vec(Nat, 0n)) : vhead(Vec.VCons(h, t)) === h {
    refl
  }
`);

const vec = FullCIC.Vec.VCons(100n, FullCIC.Vec.VNil);
const plist = FullCIC.PList.Cons(10n, FullCIC.PList.Cons(20n, FullCIC.PList.Nil));
const tree = FullCIC.RoseTree.Node(
  10n,
  FullCIC.PList.Cons(
    FullCIC.RoseTree.Node(20n, FullCIC.PList.Nil),
    FullCIC.PList.Cons(FullCIC.RoseTree.Node(12n, FullCIC.PList.Nil), FullCIC.PList.Nil),
  ),
);

console.log("=== Owl Full CIC Demo (Steps A + B + C) ===");
console.log("Vec.VCons head =", FullCIC.vhead(vec));
console.log("PList length (u=0, Nat) =", FullCIC.plen(plist));
console.log("RoseTree mutual sumRose =", FullCIC.sumRose(tree));
console.log("Verified laws: sumRose_leaf, type_level_list_len (PList@{1}(Type)), vec_head_sound");
