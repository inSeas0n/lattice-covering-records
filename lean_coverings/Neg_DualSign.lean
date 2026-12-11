import LeanCoverings.Cert_Control_L12_5

/-! NEGATIVE SOUNDNESS CONTROL 2 (MUST FAIL COMPILATION):
Flipping a dual multiplier sign negative (`-1`) on a feasible leaf
MUST cause `checkInterval` to return `false` and Lean compilation to FAIL! -/

open LeanCoverings
open LeanCoverings.Control_L12_5

def negDualTree : BnbTree :=
  .leafFeas ⟨1000, [(0, -1)]⟩

def negDualIv5 : IntervalCert :=
  { iv_5 with tree := negDualTree }

theorem neg_dual_sign_must_fail : checkInterval params negDualIv5 = true := rfl
