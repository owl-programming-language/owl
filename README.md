# Owl

> **The Owl Programming Language** — inline verified CIC guardrails and proof-erased pellets for TypeScript and Go, with optional Lean 4 cross-verification.

- **Kernel**: Pure TypeScript Full CIC engine (universal polymorphism `Sort(u)`/`max`/`imax`, indexed inductive families & GADTs, strict positivity, structural termination, `Prop` proof irrelevance & erasure, piecewise linear arithmetic counterexample solver `by linear` with total Euclidean `/` & `%` on `Nat`/`Int`, and finite-domain symbolic trace solver `by decide`).
- **Zero-Drift Host Integration**: Write `.hoo` modules or embed `hoo(\`...\`)` directly inside TypeScript and `hooInline(\`...\`)` directly inside Go.
- **Proof-Carrying Runtime Gates**: Erased proofs project into opaque TypeScript `OwlProof` brands and unexported Go `<Fn>Proof` tokens guarded by `.check()` / `Check<Fn>()`. Supports both fixed-width checked Go arithmetic (`uint64`/`int64`) and arbitrary-precision `math/big` (`*big.Int`) mode (`//go:bigint`, `--go-bigint`).
- **Zero-Hook Pellets & Multi-Runtime**: Cast standalone `*_hoo.gen.mts` TypeScript pellets (`owl cast --ts`) for Node, Bun, Deno, and bundlers — or import `.hoo` directly via `--import @owl-lang/owl/register` (Node 24) or `--preload @owl-lang/owl/register` (Bun 1.3+).
- **Lean 4 Backstop**: Export `.hoo` modules and laws to native Lean 4 and verify them independently with `owl verify`.

---

## Install

```bash
pnpm add @owl-lang/owl
```

Or use the isomorphic re-export package `owl-lang` (`npx owl-lang ...` works without global install):

```bash
pnpm add owl-lang
```

---

## Core Concepts

| Concept | Name | Role |
| --- | --- | --- |
| **CLI** | `owl` | `owl init`, `owl check`, `owl cast` (`owl build`), `owl verify` |
| **Manifest** | `Roost.toml` | Project configuration (`include`, cast targets, Go package override) |
| **Source** | `.hoo` | Standalone `.hoo` files or inline `hoo(...)` / `hooInline(...)` regions |
| **Artifact** | `pellet` | Proof-erased artifacts cast from `.hoo` (`.d.hoo.ts`, `*_hoo.gen.mts`, `*_hoo.gen.go`, `.pellet.json`, `.lean`) |

---

## Quick Start

### 1. Inline Verified Guardrail in TypeScript

```ts
import { hoo } from "@owl-lang/owl";

const Escrow = hoo(`
  type Wallet = { available: Nat, escrow: Nat }

  fn settle(w: Wallet, amount: Nat, prf: amount <= w.escrow) -> Wallet {
    { available: w.available + amount, escrow: w.escrow - amount }
  }

  law settle_conserves(w: Wallet, amount: Nat, prf: amount <= w.escrow)
    : (settle(w, amount, prf).available + settle(w, amount, prf).escrow)
      === (w.available + w.escrow) {
    by linear
  }
`);

const wallet = { available: 100n, escrow: 50n };
const prf = Escrow.settle.check(wallet, 25n);
if (prf) {
  const next = Escrow.settle(wallet, 25n, prf);
  console.log(next);
}
```

### 2. Inline or Standalone Go Guardrails (`hooInline` / `.hoo`)

```go
var _ = hooInline(`
  import { ReconcileState } from "./reconcile_policy.hoo"

  type BudgetSplit = { verifyMs: Nat, reserveMs: Nat }

  fn allocateVerifyBudget(
    remainingMs: Nat,
    minReserveMs: Nat,
    prf: minReserveMs <= remainingMs,
  ) -> BudgetSplit {
    let maxVerify = remainingMs - minReserveMs;
    let verify = if maxVerify > 20000n { 20000n } else { maxVerify };
    { verifyMs: verify, reserveMs: remainingMs - verify }
  }
`)
```

Cast Go pellets with:

```bash
npx owl cast --go              # Checked uint64/int64 via math/bits
npx owl cast --go --go-bigint  # Arbitrary-precision *big.Int via math/big (or add //go:bigint in .hoo / go_int = "big" in Roost.toml)
```

This generates unexported-field `<Fn>Proof` structs, `Check<Fn>()`, `Try<Fn>()`, checked `math/bits` arithmetic (or `math/big` snapshot-cloned `*big.Int`), and runtime precondition re-checks into `*_hoo.gen.go` / `*_inline_hoo.gen.go`.

### 3. CLI Usage & `Roost.toml`

```bash
npx owl init          # Create Roost.toml
npx owl check         # Type-check & prove all .hoo and inline TS/Go regions
npx owl cast          # Cast .d.hoo.ts and .gen.go pellets
npx owl cast --ts     # Cast standalone zero-hook *_hoo.gen.mts TypeScript runtime pellets
npx owl cast --ir     # Also cast .pellet.json normalized Core IR
npx owl cast --check  # Verify all generated pellets are up to date (CI)
npx owl verify        # Cross-verify laws with local Lean 4 toolchain
```

### 4. Native `.hoo` Imports (Node.js & Bun)

```bash
node --import @owl-lang/owl/register app.mts
bun --preload @owl-lang/owl/register app.mts
```

### 5. From-Scratch Proofs: Peano Natural Number Game

See [`examples/natural_number_game.hoo`](./examples/natural_number_game.hoo) and [`examples/natural_number_game.mts`](./examples/natural_number_game.mts) for a complete 8-world Peano Natural Number Game (38 laws through `(a + b)^2`, cancellation, `le_antisymm`, and `le_total`) built from scratch without built-in `Nat` or linear tactics, verified by both Owl's CIC kernel and Lean 4.

---

## License

MIT © 2023–2026 [owl-programming-language](https://github.com/owl-programming-language/owl)
