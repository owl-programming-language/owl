//go:generate node ../../scripts/gen_hoo_go.mts .

package reconcile

import "fmt"

// MR !264 Guardrail (Inline Go mode):
// Proves every verify-timeout allocation keeps verifyMs + reserveMs <= remainingMs
// and guarantees reserveMs >= minReserveMs for failure receipt & offset commit.
var _ = hooInline(`
import { ReconcileState, onFailureOrLeaseExpired, onVerifiedSuccess } from "./reconcile_policy.hoo";

type BudgetSplit = {
  verifyMs: Nat,
  reserveMs: Nat,
}

fn allocateVerifyBudget(
  remainingMs: Nat,
  minReserveMs: Nat,
  prf: minReserveMs <= remainingMs
) -> BudgetSplit {
  let maxVerify = remainingMs - minReserveMs;
  {
    verifyMs: if maxVerify > 20000n { 20000n } else { maxVerify },
    reserveMs: remainingMs - (if maxVerify > 20000n { 20000n } else { maxVerify }),
  }
}

law budget_never_exceeds_deadline(
  remainingMs: Nat,
  minReserveMs: Nat,
  prf: minReserveMs <= remainingMs
) : (allocateVerifyBudget(remainingMs, minReserveMs, prf).verifyMs +
     allocateVerifyBudget(remainingMs, minReserveMs, prf).reserveMs) == remainingMs {
  by linear
}

law receipt_write_budget_guaranteed(
  remainingMs: Nat,
  minReserveMs: Nat,
  prf: minReserveMs <= remainingMs
) : minReserveMs <= allocateVerifyBudget(remainingMs, minReserveMs, prf).reserveMs {
  by linear
}

fn handleAttemptOutcome(
  state: ReconcileState,
  verifiedSuccess: Bool
) -> ReconcileState {
  if verifiedSuccess {
    onVerifiedSuccess(state)
  } else {
    onFailureOrLeaseExpired(state)
  }
}
`)

type AttemptOutcome struct {
	Split     BudgetSplit
	NextState ReconcileState
}

// ExecuteAutoHistoryAttempt enforces the Owl-verified timeout budget split
// before dispatching the verified state transition.
func ExecuteAutoHistoryAttempt(
	remainingMs uint64,
	minReserveMs uint64,
	state ReconcileState,
	verifyFn func(verifyBudgetMs uint64) bool,
) (AttemptOutcome, error) {
	prf, ok := CheckAllocateVerifyBudget(remainingMs, minReserveMs)
	if !ok {
		return AttemptOutcome{}, fmt.Errorf(
			"insufficient budget for receipt commit: remainingMs=%d minReserveMs=%d",
			remainingMs,
			minReserveMs,
		)
	}
	split := AllocateVerifyBudget(remainingMs, minReserveMs, prf)
	succeeded := verifyFn(split.VerifyMs)
	nextState := HandleAttemptOutcome(state, succeeded)
	return AttemptOutcome{
		Split:     split,
		NextState: nextState,
	}, nil
}
