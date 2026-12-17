import LeanCoverings

/-!
# Palomar Verification Challenge — Lattice Covering Records (Pure-`Init` Lean 4.36.0)

Hayden-style minimal-import challenge specification for the 9 exact integer-scaled
branch-and-bound lattice covering & packing-covering certificates in `LeanCoverings`
(8 open world records across `n = 13, 15, 18, 19, 21` + 1 ground-truth control `L_{12,5}(79/100)`):
- Zero Mathlib imports, zero floats, zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
- Definitional `rfl` checks unfolding core arithmetic helpers into primitive Lean `Init` types.
- Unabbreviated `example` restatements for ALL 22 headline theorems (all 9 `cert_ok` trees totaling
  12,979 leaves + all 13 exact arithmetic beat theorems) plus all 6 `ExactChecker` BnB tree rules.
- `#guard_msgs` `#print axioms` pins for 5-kernel NDJSON external replay (`leanchecker-paranoid`,
  `nanoda_bin`, `con-leche`, `con-ron`) covering all 13 zero-axiom arithmetic beats, all 6
  `ExactChecker` structural BnB introduction rules, and the complete 236-leaf `Gamma15.cert_ok`
  open-world-record tree (20 theorems total). All 9 `cert_ok` trees are additionally axiom-audited
  in `lean_coverings/CertAxioms.lean` and bridged end-to-end to `ℝ` in `lean/Challenge.lean`.
-/

namespace LatticeCoveringChallenge

-- =============================================================================
-- 1. Definitional unfolding checks (primitive Lean Init types)
-- =============================================================================

example (p : LeanCoverings.CertParams) :
    p.nm = p.n - 1 := rfl

example (p : LeanCoverings.CertParams) :
    p.detGNum = Int.ofNat p.cDen + Int.ofNat p.n * p.cNum := rfl

example : LeanCoverings.factNat 6 = 720 := rfl

example : LeanCoverings.oddDoubleFactNat 13 = 135135 := rfl

example : LeanCoverings.oddDoubleFactNat 21 = 13749310575 := rfl

example (p : LeanCoverings.CertParams) (lamNum : Int) (lamDen : Nat)
    (baseNum : Int) (baseDen : Nat) :
    LeanCoverings.checkGammaSqBeat p lamNum lamDen baseNum baseDen =
      (lamNum > 0 && lamDen ≥ 1 && baseDen ≥ 1 &&
       LeanCoverings.checkLambda1SqLb p lamNum lamDen &&
       4 * p.r2Num * Int.ofNat lamDen * Int.ofNat baseDen <
         baseNum * Int.ofNat p.r2Den * lamNum) := rfl

-- =============================================================================
-- 2. Unabbreviated headline theorem restatements (all 9 certificates, 22 theorems)
-- =============================================================================

-- Ground-truth control: L_{12,5}(79/100) (979 leaves)
example : LeanCoverings.verifyCert LeanCoverings.Control_L12_5.cert = true :=
  LeanCoverings.Control_L12_5.cert_ok

-- Open World Record Theta_13: L_{13,5}(19/20) (1,039 leaves)
example : LeanCoverings.verifyCert LeanCoverings.Theta13.cert = true :=
  LeanCoverings.Theta13.cert_ok

example : LeanCoverings.checkThetaSqBeat LeanCoverings.Theta13.params
    3141593 1000000 60250305079449 1000000000000 = true :=
  LeanCoverings.Theta13.theta_beat_ok

-- Open World Record gamma_13: L_{13,5}(1) (930 leaves)
example : LeanCoverings.verifyCert LeanCoverings.Gamma13.cert = true :=
  LeanCoverings.Gamma13.cert_ok

example : LeanCoverings.checkLambda1SqLb LeanCoverings.Gamma13.params 2 1 = true :=
  LeanCoverings.Gamma13.lambda1_lb_ok

example : LeanCoverings.checkGammaSqBeat LeanCoverings.Gamma13.params 2 1 75 26 = true :=
  LeanCoverings.Gamma13.gamma_beat_ok

-- Open World Record Theta_15: L_{15,6}(13/25) (1,652 leaves)
example : LeanCoverings.verifyCert LeanCoverings.Theta15.cert = true :=
  LeanCoverings.Theta15.cert_ok

example : LeanCoverings.checkThetaSqBeat LeanCoverings.Theta15.params
    3141593 1000000 7441367484769 62500000000 = true :=
  LeanCoverings.Theta15.theta_beat_ok

-- Open World Record gamma_15: L_{15,6}(1) (236 leaves)
example : LeanCoverings.verifyCert LeanCoverings.Gamma15.cert = true :=
  LeanCoverings.Gamma15.cert_ok

example : LeanCoverings.checkLambda1SqLb LeanCoverings.Gamma15.params 2 1 = true :=
  LeanCoverings.Gamma15.lambda1_lb_ok

example : LeanCoverings.checkGammaSqBeat LeanCoverings.Gamma15.params 2 1 37 12 = true :=
  LeanCoverings.Gamma15.gamma_beat_ok

-- Open World Record gamma_18: L_{18,7}(1) (3,612 leaves)
example : LeanCoverings.verifyCert LeanCoverings.Gamma18.cert = true :=
  LeanCoverings.Gamma18.cert_ok

example : LeanCoverings.checkLambda1SqLb LeanCoverings.Gamma18.params 2 1 = true :=
  LeanCoverings.Gamma18.lambda1_lb_ok

example : LeanCoverings.checkGammaSqBeat LeanCoverings.Gamma18.params
    2 1 1042817071 305138288 = true :=
  LeanCoverings.Gamma18.gamma_beat_ok

-- Open World Record gamma_19: L_{19,7}(1) (482 leaves)
example : LeanCoverings.verifyCert LeanCoverings.Gamma19.cert = true :=
  LeanCoverings.Gamma19.cert_ok

example : LeanCoverings.checkLambda1SqLb LeanCoverings.Gamma19.params 2 1 = true :=
  LeanCoverings.Gamma19.lambda1_lb_ok

example : LeanCoverings.checkGammaSqBeat LeanCoverings.Gamma19.params 2 1 96 25 = true :=
  LeanCoverings.Gamma19.gamma_beat_ok

-- Open World Record gamma_21: L_{21,8}(1) (856 leaves)
example : LeanCoverings.verifyCert LeanCoverings.Gamma21.cert = true :=
  LeanCoverings.Gamma21.cert_ok

example : LeanCoverings.checkLambda1SqLb LeanCoverings.Gamma21.params 2 1 = true :=
  LeanCoverings.Gamma21.lambda1_lb_ok

example : LeanCoverings.checkGammaSqBeat LeanCoverings.Gamma21.params 2 1 4 1 = true :=
  LeanCoverings.Gamma21.gamma_beat_ok

-- Open World Record Theta_21: L_{21,8}(4/5) (3,193 leaves)
example : LeanCoverings.verifyCert LeanCoverings.Theta21.cert = true :=
  LeanCoverings.Theta21.cert_ok

example : LeanCoverings.checkThetaSqBeat LeanCoverings.Theta21.params
    3141593 1000000 1928368263649 2500000000 = true :=
  LeanCoverings.Theta21.theta_beat_ok

-- =============================================================================
-- 3. Axiom pins for 5-kernel external NDJSON replay (20 theorems; 0 sorryAx/native_decide)
-- =============================================================================

/-- info: 'LeanCoverings.checkTree_tighten_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCoverings.checkTree_tighten_intro

/-- info: 'LeanCoverings.checkTree_splitX_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCoverings.checkTree_splitX_intro

/-- info: 'LeanCoverings.checkTree_splitS_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCoverings.checkTree_splitS_intro

/-- info: 'LeanCoverings.checkTree_splitU_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCoverings.checkTree_splitU_intro

/-- info: 'LeanCoverings.checkInterval_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCoverings.checkInterval_intro

/-- info: 'LeanCoverings.verifyCert_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCoverings.verifyCert_intro

/-- info: 'LeanCoverings.Gamma15.cert_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCoverings.Gamma15.cert_ok

/-- info: 'LeanCoverings.Theta13.theta_beat_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Theta13.theta_beat_ok

/-- info: 'LeanCoverings.Gamma13.lambda1_lb_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma13.lambda1_lb_ok

/-- info: 'LeanCoverings.Gamma13.gamma_beat_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma13.gamma_beat_ok

/-- info: 'LeanCoverings.Theta15.theta_beat_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Theta15.theta_beat_ok

/-- info: 'LeanCoverings.Gamma15.lambda1_lb_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma15.lambda1_lb_ok

/-- info: 'LeanCoverings.Gamma15.gamma_beat_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma15.gamma_beat_ok

/-- info: 'LeanCoverings.Gamma18.lambda1_lb_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma18.lambda1_lb_ok

/-- info: 'LeanCoverings.Gamma18.gamma_beat_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma18.gamma_beat_ok

/-- info: 'LeanCoverings.Gamma19.lambda1_lb_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma19.lambda1_lb_ok

/-- info: 'LeanCoverings.Gamma19.gamma_beat_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma19.gamma_beat_ok

/-- info: 'LeanCoverings.Gamma21.lambda1_lb_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma21.lambda1_lb_ok

/-- info: 'LeanCoverings.Gamma21.gamma_beat_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Gamma21.gamma_beat_ok

/-- info: 'LeanCoverings.Theta21.theta_beat_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanCoverings.Theta21.theta_beat_ok

end LatticeCoveringChallenge
