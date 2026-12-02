package reconcile

import "testing"

func TestAllocateVerifyBudgetGuardsDeadline(t *testing.T) {
	// MR !264 failure case: remaining budget too small for receipt write reserve
	if _, ok := CheckAllocateVerifyBudget(2500, 3000); ok {
		t.Fatalf("expected CheckAllocateVerifyBudget(2500, 3000) to reject insufficient reserve")
	}

	// Normal 30s Kafka record budget with 10s receipt reserve -> caps verify at 20s
	split, ok := TryAllocateVerifyBudget(30000, 10000)
	if !ok {
		t.Fatalf("expected TryAllocateVerifyBudget(30000, 10000) to succeed")
	}
	if split.VerifyMs != 20000 || split.ReserveMs != 10000 {
		t.Fatalf("unexpected split: %+v", split)
	}
	if split.VerifyMs+split.ReserveMs > 30000 || split.ReserveMs < 10000 {
		t.Fatalf("budget invariant violated: %+v", split)
	}
}

func TestForgedProofPanics(t *testing.T) {
	defer func() {
		if r := recover(); r == nil {
			t.Fatalf("expected panic when calling AllocateVerifyBudget with forged zero-value proof")
		}
	}()
	_ = AllocateVerifyBudget(30000, 10000, AllocateVerifyBudgetProof{})
}

func TestBoundedRetryEscalatesToReviewRequired(t *testing.T) {
	state := NewReconcileStateActive(4) // 1 initial attempt + 4 retries = 5 max attempts
	for i := 0; i < 4; i++ {
		outcome, err := ExecuteAutoHistoryAttempt(30000, 10000, state, func(uint64) bool { return false })
		if err != nil {
			t.Fatalf("unexpected error at attempt %d: %v", i, err)
		}
		state = outcome.NextState
		if _, isActive := state.(ReconcileStateActive); !isActive {
			t.Fatalf("expected Active state at retry %d, got %T", i, state)
		}
	}

	// Final failure escalates cleanly to ReviewRequired (eliminates infinite retry loop)
	finalOutcome, err := ExecuteAutoHistoryAttempt(30000, 10000, state, func(uint64) bool { return false })
	if err != nil {
		t.Fatalf("unexpected error on final attempt: %v", err)
	}
	if _, ok := finalOutcome.NextState.(ReconcileStateReviewRequired); !ok {
		t.Fatalf("expected ReconcileStateReviewRequired, got %T", finalOutcome.NextState)
	}

	// Verified success transitions Active -> Completed
	okOutcome, err := ExecuteAutoHistoryAttempt(30000, 10000, NewReconcileStateActive(2), func(uint64) bool { return true })
	if err != nil {
		t.Fatalf("unexpected error on success attempt: %v", err)
	}
	if _, ok := okOutcome.NextState.(ReconcileStateCompleted); !ok {
		t.Fatalf("expected ReconcileStateCompleted, got %T", okOutcome.NextState)
	}
}
