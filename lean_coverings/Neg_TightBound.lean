import LeanCoverings.Cert_Control_L12_5

/-! NEGATIVE SOUNDNESS CONTROL 3 (MUST FAIL COMPILATION):
Claiming a tighter bound `R^2 <= 1209/1000 = 1.209` (below the certified `243/200 = 1.215`
and genuinely below the true exact deep hole `7923733897/6550000000 ≈ 1.209730366`)
on `L_{12,5}(79/100)` MUST cause `checkInterval` to return `false` and Lean compilation to FAIL! -/

open LeanCoverings
open LeanCoverings.Control_L12_5

def tighterParams : CertParams :=
  { params with r2Num := 1209, r2Den := 1000 }

theorem neg_tight_bound_must_fail : checkInterval tighterParams iv_0 = true := rfl
