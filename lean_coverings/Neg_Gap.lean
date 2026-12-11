import LeanCoverings.Cert_Control_L12_5

/-! NEGATIVE SOUNDNESS CONTROL 1 (MUST FAIL COMPILATION):
Leaving a 1/dX gap in `[0, 1/(2m)]` by shifting `iv_1.xLo` upward by 1
MUST cause `verifyCert` to return `false` and Lean compilation to FAIL! -/

open LeanCoverings
open LeanCoverings.Control_L12_5

def gappedIv1 : IntervalCert :=
  { iv_1 with xLo := iv_1.xLo + 1 }

def gappedCert : ExactCert :=
  { params := params, intervals := [iv_0, gappedIv1, iv_2, iv_3, iv_4, iv_5] }

theorem neg_gap_must_fail : verifyCert gappedCert = true := rfl
