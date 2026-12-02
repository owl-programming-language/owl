import assert from "node:assert/strict";
import test from "node:test";
import { hoo, inspectHoo, OwlError } from "../src/index.mts";

test("λC polymorphism and Term-as-Type (Choose)", () => {
  const Mod = hoo(`
    fn id(A: Type, x: A) -> A {
      x
    }

    fn Choose(b: Bool) -> Type {
      if b { Nat } else { String }
    }

    fn defaultVal(b: Bool) -> Choose(b) {
      if b { 42n } else { "hello" }
    }

    law id_preserves_value(A: Type, x: A) : id(A, x) === x {
      refl
    }

    law choose_true_is_nat() : defaultVal(true) === 42n {
      refl
    }

    law choose_false_is_str() : defaultVal(false) === "hello" {
      refl
    }
  `);

  assert.equal(Mod.id(123n), 123n);
  assert.equal(Mod.id("owl"), "owl");
  assert.equal(Mod.defaultVal(true), 42n);
  assert.equal(Mod.defaultVal(false), "hello");
});

test("Universe stratification prevents Girard's Type : Type paradox", () => {
  // Valid: Type : Type(1)
  assert.doesNotThrow(() =>
    inspectHoo(`
      fn typeOfType() -> Type(1) {
        Type
      }
    `),
  );

  // Invalid: Type : Type must be rejected
  assert.throws(
    () =>
      inspectHoo(`
        fn paradox() -> Type {
          Type
        }
      `),
    (err: unknown) => err instanceof OwlError && err.phase === "Type",
  );
});

test("De Bruijn NbE prevents variable shadowing and capture bugs", () => {
  // (\x -> \x -> x)(10n)(20n) must return 20n (inner x shadows outer x)
  // (\x -> \y -> x)(y)(99n) must not capture outer y!
  const Mod = hoo(`
    fn shadowTest(a: Nat, b: Nat) -> Nat {
      let f = (x: Nat) => (x: Nat) => x;
      f(a)(b)
    }

    fn captureFreeTest(y: Nat) -> Nat {
      let k = (x: Nat) => (y: Nat) => x;
      k(y)(999n)
    }

    law shadow_law(a: Nat, b: Nat) : shadowTest(a, b) === b {
      refl
    }

    law capture_free_law(y: Nat) : captureFreeTest(y) === y {
      refl
    }
  `);

  assert.equal(Mod.shadowTest(10n, 20n), 20n);
  assert.equal(Mod.captureFreeTest(77n), 77n);
});

test("Constructive proof combinators: sym, trans, rewrite", () => {
  assert.doesNotThrow(() =>
    inspectHoo(`
      law sym_and_trans(a: Nat, b: Nat, c: Nat, p: a === b, q: b === c) : c === a {
        sym(trans(p, q))
      }

      law rewrite_works(a: Nat, b: Nat, p: a === b) : (a + 1n) === (b + 1n) {
        rewrite p in refl
      }
    `),
  );
});

test("CoreTerm produced by elaboration is 100% pure JSON-serializable data", () => {
  const checked = inspectHoo(`
    fn addOne(n: Nat) -> Nat {
      n + 1n
    }
  `);
  const fnDef = checked.globals.get("addOne");
  assert.ok(fnDef && fnDef.tag === "Fn");
  const serialized = JSON.stringify(fnDef.body, (_k, v) => (typeof v === "bigint" ? `${v}n` : v));
  assert.ok(serialized.includes('"Lam"'));
  assert.ok(!serialized.includes("function"));
});
