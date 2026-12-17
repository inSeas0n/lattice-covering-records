import LatticeCoverings

/-!
# Palomar Verification Challenge — Lattice Covering Records (Mathlib4 End-to-End ℝ Bridge)

Hayden-style minimal-import challenge specification for the Mathlib4 real-analysis soundness
bridge (`LatticeCoverings`), linking the Pure-`Init` kernel certificates in `LeanCoverings`
to continuous `ℝ` Voronoi cells, `MeasureTheory.volume` unit-ball geometry, and
`AddSubgroup.relIndex` lattice covolumes for all 9 certified records (8 open world records
+ 1 ground-truth control).

Every theorem depends strictly on standard Lean/Mathlib axioms
`[propext, Classical.choice, Quot.sound]` — ZERO `sorryAx`, ZERO `native_decide`.
-/

namespace LatticeCoveringsMathlibChallenge

open LatticeCoverings.OpenCoverings
open LatticeCoverings.OpenCoveringsBridge
open LatticeCoverings.OpenCoveringsMeasure

-- =============================================================================
-- 1. Unabbreviated end-to-end ℝ theorem restatements (all 9 certified records)
-- =============================================================================

example :
    ∀ x : Fin 12 → ℝ, IsInVoronoi 12 5 (79 / 100 : ℝ) x → Q_c (79 / 100 : ℝ) x ≤ 243 / 200 :=
  LatticeCoverings.OpenCoveringsRecords.end_to_end_control_L12_5

example :
    (∀ x : Fin 13 → ℝ, IsInVoronoi 13 5 (19 / 20 : ℝ) x → Q_c (19 / 20 : ℝ) x ≤ 2649 / 2000) ∧
    (∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 2649 / 2000 →
      thetaSqReal 13 5 (19 / 20 : ℝ) R2 < (7762107 / 1000000 : ℝ) ^ 2) ∧
    (∀ x : Fin 13 → ℝ, IsInVoronoi 13 5 (19 / 20 : ℝ) x →
      thetaSqReal 13 5 (19 / 20 : ℝ) (Q_c (19 / 20 : ℝ) x) < (7762107 / 1000000 : ℝ) ^ 2) ∧
    (∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 2649 / 2000 →
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 13)) (Real.sqrt R2))).toReal /
        (Real.sqrt (gramMatrix 13 (19 / 20 : ℝ)).det /
          ((ZSubgroup 13).relIndex (LnmSubgroup 13 5) : ℝ)) < 7762107 / 1000000) ∧
    (∀ x : Fin 13 → ℝ, IsInVoronoi 13 5 (19 / 20 : ℝ) x →
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 13))
          (Real.sqrt (Q_c (19 / 20 : ℝ) x)))).toReal /
        (Real.sqrt (gramMatrix 13 (19 / 20 : ℝ)).det /
          ((ZSubgroup 13).relIndex (LnmSubgroup 13 5) : ℝ)) < 7762107 / 1000000) :=
  LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_13

example :
    (∀ x : Fin 13 → ℝ, IsInVoronoi 13 5 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 133 / 100) ∧
    (∀ v : Fin 13 → ℝ, IsLatticeVec 13 5 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 13 → ℝ, IsInVoronoi 13 5 (1 : ℝ) x → IsLatticeVec 13 5 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 75 / 26) :=
  LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_13

example :
    (∀ x : Fin 15 → ℝ, IsInVoronoi 15 6 (13 / 25 : ℝ) x → Q_c (13 / 25 : ℝ) x ≤ 1423 / 1000) ∧
    (∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 1423 / 1000 →
      thetaSqReal 15 6 (13 / 25 : ℝ) R2 < (10911548 / 1000000 : ℝ) ^ 2) ∧
    (∀ x : Fin 15 → ℝ, IsInVoronoi 15 6 (13 / 25 : ℝ) x →
      thetaSqReal 15 6 (13 / 25 : ℝ) (Q_c (13 / 25 : ℝ) x) < (10911548 / 1000000 : ℝ) ^ 2) ∧
    (∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 1423 / 1000 →
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 15)) (Real.sqrt R2))).toReal /
        (Real.sqrt (gramMatrix 15 (13 / 25 : ℝ)).det /
          ((ZSubgroup 15).relIndex (LnmSubgroup 15 6) : ℝ)) < 10911548 / 1000000) ∧
    (∀ x : Fin 15 → ℝ, IsInVoronoi 15 6 (13 / 25 : ℝ) x →
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 15))
          (Real.sqrt (Q_c (13 / 25 : ℝ) x)))).toReal /
        (Real.sqrt (gramMatrix 15 (13 / 25 : ℝ)).det /
          ((ZSubgroup 15).relIndex (LnmSubgroup 15 6) : ℝ)) < 10911548 / 1000000) :=
  LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_15

example :
    (∀ x : Fin 15 → ℝ, IsInVoronoi 15 6 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 307 / 200) ∧
    (∀ v : Fin 15 → ℝ, IsLatticeVec 15 6 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 15 → ℝ, IsInVoronoi 15 6 (1 : ℝ) x → IsLatticeVec 15 6 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 37 / 12) :=
  LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_15

example :
    (∀ x : Fin 18 → ℝ, IsInVoronoi 18 7 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 427 / 250) ∧
    (∀ v : Fin 18 → ℝ, IsLatticeVec 18 7 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 18 → ℝ, IsInVoronoi 18 7 (1 : ℝ) x → IsLatticeVec 18 7 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 1042817071 / 305138288 ∧
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 13 / 3) :=
  LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_18

example :
    (∀ x : Fin 19 → ℝ, IsInVoronoi 19 7 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 37 / 20) ∧
    (∀ v : Fin 19 → ℝ, IsLatticeVec 19 7 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 19 → ℝ, IsInVoronoi 19 7 (1 : ℝ) x → IsLatticeVec 19 7 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 96 / 25) :=
  LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_19

example :
    (∀ x : Fin 21 → ℝ, IsInVoronoi 21 8 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 199 / 100) ∧
    (∀ v : Fin 21 → ℝ, IsLatticeVec 21 8 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 21 → ℝ, IsInVoronoi 21 8 (1 : ℝ) x → IsLatticeVec 21 8 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 4) :=
  LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_21

example :
    (∀ x : Fin 21 → ℝ, IsInVoronoi 21 8 (4 / 5 : ℝ) x → Q_c (4 / 5 : ℝ) x ≤ 242 / 125) ∧
    (∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 242 / 125 →
      thetaSqReal 21 8 (4 / 5 : ℝ) R2 < (2777314 / 100000 : ℝ) ^ 2) ∧
    (∀ x : Fin 21 → ℝ, IsInVoronoi 21 8 (4 / 5 : ℝ) x →
      thetaSqReal 21 8 (4 / 5 : ℝ) (Q_c (4 / 5 : ℝ) x) < (2777314 / 100000 : ℝ) ^ 2) ∧
    (∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 242 / 125 →
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 21)) (Real.sqrt R2))).toReal /
        (Real.sqrt (gramMatrix 21 (4 / 5 : ℝ)).det /
          ((ZSubgroup 21).relIndex (LnmSubgroup 21 8) : ℝ)) < 2777314 / 100000) ∧
    (∀ x : Fin 21 → ℝ, IsInVoronoi 21 8 (4 / 5 : ℝ) x →
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 21))
          (Real.sqrt (Q_c (4 / 5 : ℝ) x)))).toReal /
        (Real.sqrt (gramMatrix 21 (4 / 5 : ℝ)).det /
          ((ZSubgroup 21).relIndex (LnmSubgroup 21 8) : ℝ)) < 2777314 / 100000) :=
  LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_21

-- =============================================================================
-- 2. Axiom pins (fully-qualified names; strictly <= {propext, Classical.choice, Quot.sound})
-- =============================================================================

/-- info: 'LatticeCoverings.OpenCoveringsBridge.verifyCert_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsBridge.verifyCert_sound

/-- info: 'LatticeCoverings.OpenCoveringsMeasure.geomTheta_lt_of_thetaSqReal_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsMeasure.geomTheta_lt_of_thetaSqReal_lt

/-- info: 'LatticeCoverings.OpenCoveringsRecords.end_to_end_control_L12_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_control_L12_5

/-- info: 'LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_13

/-- info: 'LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_13

/-- info: 'LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_15

/-- info: 'LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_15

/-- info: 'LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_18

/-- info: 'LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_19

/-- info: 'LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_21

/-- info: 'LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_21

end LatticeCoveringsMathlibChallenge
