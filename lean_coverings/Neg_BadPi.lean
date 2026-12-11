import LeanCoverings.Cert_Theta21

/-! NEGATIVE SOUNDNESS CONTROL 4 (MUST FAIL COMPILATION):
Supplying a bogus rational upper bound on `pi` that is actually LESS than `pi`
(`3141592 / 1000000 = 3.141592 < pi`, or `1 / 1000000`) MUST cause `checkThetaSqBeat`
to return `false` and Lean compilation to FAIL! -/

open LeanCoverings
open LeanCoverings.Theta21

theorem neg_bad_pi_must_fail :
    checkThetaSqBeat params 3141592 1000000 7713473054596 10000000000 = true := rfl
