import Mathlib
import LatticeCoverings.OpenCoverings
import LatticeCoverings.OpenCoveringsBridge
import LatticeCoverings.OpenCoveringsMeasure
import LeanCoverings

/-!
# End-to-End Machine-Checked Open Lattice Covering & Packing-Covering Records

Single-theorem end-to-end formal proofs combining:
  - the pure `Init`-only kernel-checked integer B&B leaf-dual certificates
    (`LeanCoverings.Control_L12_5`, `Theta13`, `Gamma13`, `Theta15`, `Gamma15`,
     `Gamma18`, `Gamma19`, `Gamma21`, `Theta21`), AND
  - the Mathlib4 real-analysis soundness bridge
    (`LatticeCoverings.OpenCoveringsBridge.verifyCert_sound`,
     `checkLambda1SqLb_sound`, `checkGammaSqBeat_sound`, `checkThetaSqBeat_sound`).

Every theorem proves directly over `ℝ` (with **0 `sorry`**, **0 `native_decide`**,
standard Lean/Mathlib axioms `[propext, Classical.choice, Quot.sound]` only):
  - exact Voronoi covering radius upper bound `∀ x ∈ V(0), Q_c(x) ≤ R²_cert`,
  - exact shortest-vector lower bound `∀ v ∈ L_{n,m}(c) \ {0}, λ₁²_lb ≤ Q_c(v)` (for `γ` records),
  - strict real covering-thickness beat `Θ(L)² < Θ_baseline²` (using `Real.pi_lt_d6` & `det_gramMatrix`)
    and/or strict real packing-covering beat `4 Q_c(x) / Q_c(v) < γ_baseline²`.
-/

open LatticeCoverings.OpenCoverings
open LatticeCoverings.OpenCoveringsBridge
open LatticeCoverings.OpenCoveringsMeasure

attribute [local irreducible] thetaSqReal

namespace LatticeCoverings.OpenCoveringsRecords

private lemma Q_c_nonneg {n : ℕ} {c : ℝ} (hn : 0 < n) (hpd : 0 < 1 + (n : ℝ) * c)
    (x : Fin n → ℝ) : 0 ≤ Q_c c x := by
  rw [Q_c_orth_decomp hn c x]
  refine add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hpd)) (sq_nonneg _)

/-- **Control (`Θ₁₂`)**: `L_{12,5}(79/100)` has Voronoi covering radius `R² ≤ 243/200 = 1.215`
(exact deep hole `7923733897/6550000000 ≈ 1.209730366`, 979 leaves). -/
theorem end_to_end_control_L12_5 :
    ∀ x : Fin 12 → ℝ, IsInVoronoi 12 5 (79 / 100 : ℝ) x → Q_c (79 / 100 : ℝ) x ≤ 243 / 200 := by
  have h := verifyCert_sound LeanCoverings.Control_L12_5.cert LeanCoverings.Control_L12_5.cert_ok
  have hc : cReal LeanCoverings.Control_L12_5.cert.params = 79 / 100 := by
    norm_num [LeanCoverings.Control_L12_5.cert, LeanCoverings.Control_L12_5.params, cReal]
  have hr : r2Real LeanCoverings.Control_L12_5.cert.params = 243 / 200 := by
    norm_num [LeanCoverings.Control_L12_5.cert, LeanCoverings.Control_L12_5.params, r2Real]
  rw [hc, hr] at h
  exact h

/-- **Open World Record (`Θ₁₃`)**: `L_{13,5}(19/20)` has Voronoi covering radius `R² ≤ 2649/2000`
and strictly beats the `L₁₃ᶜ` baseline (`7.762108`, DSV 2008 / Garber `arXiv:2611.28562v2` Table 1;
conservative rational cutoff `< 7.762107`, 1,039 leaves). Includes both the algebraic `thetaSqReal`
inequality and the direct `MeasureTheory.volume` / `AddSubgroup.relIndex` geometric thickness bound. -/
theorem end_to_end_Theta_13 :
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
          ((ZSubgroup 13).relIndex (LnmSubgroup 13 5) : ℝ)) < 7762107 / 1000000) := by
  have hc : cReal LeanCoverings.Theta13.params = 19 / 20 := by
    norm_num [LeanCoverings.Theta13.params, cReal]
  have hr : r2Real LeanCoverings.Theta13.params = 2649 / 2000 := by
    norm_num [LeanCoverings.Theta13.params, r2Real]
  have hVor : ∀ x : Fin 13 → ℝ, IsInVoronoi 13 5 (19 / 20 : ℝ) x → Q_c (19 / 20 : ℝ) x ≤ 2649 / 2000 := by
    have h := verifyCert_sound LeanCoverings.Theta13.cert LeanCoverings.Theta13.cert_ok
    change ∀ x : Fin 13 → ℝ,
      IsInVoronoi 13 5 (cReal LeanCoverings.Theta13.params) x →
      Q_c (cReal LeanCoverings.Theta13.params) x ≤ r2Real LeanCoverings.Theta13.params at h
    rw [hc, hr] at h
    exact h
  have hBeat : ∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 2649 / 2000 →
      thetaSqReal 13 5 (19 / 20 : ℝ) R2 < (7762107 / 1000000 : ℝ) ^ 2 := by
    intro R2 h0 hLe
    have h := checkThetaSqBeat_sound LeanCoverings.Theta13.params 3141593 1000000
      60250305079449 1000000000000 LeanCoverings.Theta13.theta_beat_ok h0 (hr ▸ hLe)
    have hBase : ((60250305079449 : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ) = (7762107 / 1000000 : ℝ) ^ 2 := by
      norm_num
    rw [hc, hBase] at h
    exact h
  have hGeom : ∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 2649 / 2000 →
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 13)) (Real.sqrt R2))).toReal /
        (Real.sqrt (gramMatrix 13 (19 / 20 : ℝ)).det /
          ((ZSubgroup 13).relIndex (LnmSubgroup 13 5) : ℝ)) < 7762107 / 1000000 :=
    fun R2 h0 hLe =>
      geomTheta_lt_of_thetaSqReal_lt (by norm_num) (by norm_num) (by norm_num) h0 (by norm_num)
        (hBeat R2 h0 hLe)
  exact ⟨hVor, hBeat,
    fun x hx => hBeat (Q_c (19 / 20 : ℝ) x) (Q_c_nonneg (by norm_num) (by norm_num) x) (hVor x hx),
    hGeom,
    fun x hx => hGeom (Q_c (19 / 20 : ℝ) x) (Q_c_nonneg (by norm_num) (by norm_num) x) (hVor x hx)⟩

/-- **Open World Record (`γ₁₃`)**: `L_{13,5}(1)` has `R² ≤ 133/100`, `λ₁² ≥ 2`, and strictly beats
Pullagurla's Nov 25, 2026 rescaled `A₁₄⁵` projection (`γ² = 75/26 ≈ 1.698416²`, 930 leaves). -/
theorem end_to_end_gamma_13 :
    (∀ x : Fin 13 → ℝ, IsInVoronoi 13 5 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 133 / 100) ∧
    (∀ v : Fin 13 → ℝ, IsLatticeVec 13 5 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 13 → ℝ, IsInVoronoi 13 5 (1 : ℝ) x → IsLatticeVec 13 5 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 75 / 26) := by
  have hc : cReal LeanCoverings.Gamma13.params = 1 := by
    norm_num [LeanCoverings.Gamma13.params, cReal]
  have hr : r2Real LeanCoverings.Gamma13.params = 133 / 100 := by
    norm_num [LeanCoverings.Gamma13.params, r2Real]
  have h2 : ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  have hVor : ∀ x : Fin 13 → ℝ, IsInVoronoi 13 5 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 133 / 100 := by
    have h := verifyCert_sound LeanCoverings.Gamma13.cert LeanCoverings.Gamma13.cert_ok
    change ∀ x : Fin 13 → ℝ,
      IsInVoronoi 13 5 (cReal LeanCoverings.Gamma13.params) x →
      Q_c (cReal LeanCoverings.Gamma13.params) x ≤ r2Real LeanCoverings.Gamma13.params at h
    rw [hc, hr] at h
    exact h
  have hLam : ∀ v : Fin 13 → ℝ, IsLatticeVec 13 5 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v := by
    have h := checkLambda1SqLb_sound LeanCoverings.Gamma13.params 2 1 LeanCoverings.Gamma13.lambda1_lb_ok
    rw [hc, h2] at h
    exact h
  have hBeat : ∀ x v : Fin 13 → ℝ, IsInVoronoi 13 5 (1 : ℝ) x → IsLatticeVec 13 5 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 75 / 26 := by
    intro x v hx hv hne
    have h := checkGammaSqBeat_sound LeanCoverings.Gamma13.params 2 1 75 26
      LeanCoverings.Gamma13.gamma_beat_ok (hr ▸ hVor x hx) (h2.symm ▸ hLam v hv hne)
    have hBase : ((75 : ℤ) : ℝ) / ((26 : ℕ) : ℝ) = 75 / 26 := by norm_num
    rw [hBase] at h
    exact h
  exact ⟨hVor, hLam, hBeat⟩

/-- **Open World Record (`Θ₁₅`)**: `L_{15,6}(13/25)` has Voronoi covering radius `R² ≤ 1423/1000`
and strictly beats Pullagurla's `L_{15,7}(1/2)` (`10.911549`, `decomposition.ai` 2026-12-07;
conservative rational cutoff `< 10.911548`, 1,652 leaves). Includes both the algebraic `thetaSqReal`
inequality and the direct `MeasureTheory.volume` / `AddSubgroup.relIndex` geometric thickness bound. -/
theorem end_to_end_Theta_15 :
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
          ((ZSubgroup 15).relIndex (LnmSubgroup 15 6) : ℝ)) < 10911548 / 1000000) := by
  have hc : cReal LeanCoverings.Theta15.params = 13 / 25 := by
    norm_num [LeanCoverings.Theta15.params, cReal]
  have hr : r2Real LeanCoverings.Theta15.params = 1423 / 1000 := by
    norm_num [LeanCoverings.Theta15.params, r2Real]
  have hVor : ∀ x : Fin 15 → ℝ, IsInVoronoi 15 6 (13 / 25 : ℝ) x → Q_c (13 / 25 : ℝ) x ≤ 1423 / 1000 := by
    have h := verifyCert_sound LeanCoverings.Theta15.cert LeanCoverings.Theta15.cert_ok
    change ∀ x : Fin 15 → ℝ,
      IsInVoronoi 15 6 (cReal LeanCoverings.Theta15.params) x →
      Q_c (cReal LeanCoverings.Theta15.params) x ≤ r2Real LeanCoverings.Theta15.params at h
    rw [hc, hr] at h
    exact h
  have hBeat : ∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 1423 / 1000 →
      thetaSqReal 15 6 (13 / 25 : ℝ) R2 < (10911548 / 1000000 : ℝ) ^ 2 := by
    intro R2 h0 hLe
    have h := checkThetaSqBeat_sound LeanCoverings.Theta15.params 3141593 1000000
      7441367484769 62500000000 LeanCoverings.Theta15.theta_beat_ok h0 (hr ▸ hLe)
    have hBase : ((7441367484769 : ℤ) : ℝ) / ((62500000000 : ℕ) : ℝ) = (10911548 / 1000000 : ℝ) ^ 2 := by
      norm_num
    rw [hc, hBase] at h
    exact h
  have hGeom : ∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 1423 / 1000 →
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 15)) (Real.sqrt R2))).toReal /
        (Real.sqrt (gramMatrix 15 (13 / 25 : ℝ)).det /
          ((ZSubgroup 15).relIndex (LnmSubgroup 15 6) : ℝ)) < 10911548 / 1000000 :=
    fun R2 h0 hLe =>
      geomTheta_lt_of_thetaSqReal_lt (by norm_num) (by norm_num) (by norm_num) h0 (by norm_num)
        (hBeat R2 h0 hLe)
  exact ⟨hVor, hBeat,
    fun x hx => hBeat (Q_c (13 / 25 : ℝ) x) (Q_c_nonneg (by norm_num) (by norm_num) x) (hVor x hx),
    hGeom,
    fun x hx => hGeom (Q_c (13 / 25 : ℝ) x) (Q_c_nonneg (by norm_num) (by norm_num) x) (hVor x hx)⟩

/-- **Open World Record (`γ₁₅`)**: `L_{15,6}(1)` has `R² ≤ 307/200`, `λ₁² ≥ 2`, and strictly beats
Pullagurla's Dec 2026 `BW₁₆` minimal-vector projection (`γ² = 37/12 ≈ 1.755942²`, 236 leaves). -/
theorem end_to_end_gamma_15 :
    (∀ x : Fin 15 → ℝ, IsInVoronoi 15 6 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 307 / 200) ∧
    (∀ v : Fin 15 → ℝ, IsLatticeVec 15 6 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 15 → ℝ, IsInVoronoi 15 6 (1 : ℝ) x → IsLatticeVec 15 6 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 37 / 12) := by
  have hc : cReal LeanCoverings.Gamma15.params = 1 := by
    norm_num [LeanCoverings.Gamma15.params, cReal]
  have hr : r2Real LeanCoverings.Gamma15.params = 307 / 200 := by
    norm_num [LeanCoverings.Gamma15.params, r2Real]
  have h2 : ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  have hVor : ∀ x : Fin 15 → ℝ, IsInVoronoi 15 6 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 307 / 200 := by
    have h := verifyCert_sound LeanCoverings.Gamma15.cert LeanCoverings.Gamma15.cert_ok
    change ∀ x : Fin 15 → ℝ,
      IsInVoronoi 15 6 (cReal LeanCoverings.Gamma15.params) x →
      Q_c (cReal LeanCoverings.Gamma15.params) x ≤ r2Real LeanCoverings.Gamma15.params at h
    rw [hc, hr] at h
    exact h
  have hLam : ∀ v : Fin 15 → ℝ, IsLatticeVec 15 6 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v := by
    have h := checkLambda1SqLb_sound LeanCoverings.Gamma15.params 2 1 LeanCoverings.Gamma15.lambda1_lb_ok
    rw [hc, h2] at h
    exact h
  have hBeat : ∀ x v : Fin 15 → ℝ, IsInVoronoi 15 6 (1 : ℝ) x → IsLatticeVec 15 6 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 37 / 12 := by
    intro x v hx hv hne
    have h := checkGammaSqBeat_sound LeanCoverings.Gamma15.params 2 1 37 12
      LeanCoverings.Gamma15.gamma_beat_ok (hr ▸ hVor x hx) (h2.symm ▸ hLam v hv hne)
    have hBase : ((37 : ℤ) : ℝ) / ((12 : ℕ) : ℝ) = 37 / 12 := by norm_num
    rw [hBase] at h
    exact h
  exact ⟨hVor, hLam, hBeat⟩

/-- **Open World Record (`γ₁₈`)**: `L_{18,7}(1)` has `R² ≤ 427/250`, `λ₁² ≥ 2`, and strictly beats
BOTH Pullagurla's implicit `L_{18,7}(5/4)` (`γ² = 1042817071/305138288`) AND `BW₁₆ ⊕ A₂` (`γ² = 13/3`,
3,612 leaves). -/
theorem end_to_end_gamma_18 :
    (∀ x : Fin 18 → ℝ, IsInVoronoi 18 7 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 427 / 250) ∧
    (∀ v : Fin 18 → ℝ, IsLatticeVec 18 7 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 18 → ℝ, IsInVoronoi 18 7 (1 : ℝ) x → IsLatticeVec 18 7 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 1042817071 / 305138288 ∧
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 13 / 3) := by
  have hc : cReal LeanCoverings.Gamma18.params = 1 := by
    norm_num [LeanCoverings.Gamma18.params, cReal]
  have hr : r2Real LeanCoverings.Gamma18.params = 427 / 250 := by
    norm_num [LeanCoverings.Gamma18.params, r2Real]
  have h2 : ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  have hVor : ∀ x : Fin 18 → ℝ, IsInVoronoi 18 7 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 427 / 250 := by
    have h := verifyCert_sound LeanCoverings.Gamma18.cert LeanCoverings.Gamma18.cert_ok
    change ∀ x : Fin 18 → ℝ,
      IsInVoronoi 18 7 (cReal LeanCoverings.Gamma18.params) x →
      Q_c (cReal LeanCoverings.Gamma18.params) x ≤ r2Real LeanCoverings.Gamma18.params at h
    rw [hc, hr] at h
    exact h
  have hLam : ∀ v : Fin 18 → ℝ, IsLatticeVec 18 7 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v := by
    have h := checkLambda1SqLb_sound LeanCoverings.Gamma18.params 2 1 LeanCoverings.Gamma18.lambda1_lb_ok
    rw [hc, h2] at h
    exact h
  have hBeat : ∀ x v : Fin 18 → ℝ, IsInVoronoi 18 7 (1 : ℝ) x → IsLatticeVec 18 7 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 1042817071 / 305138288 ∧
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 13 / 3 := by
    intro x v hx hv hne
    have h1 := checkGammaSqBeat_sound LeanCoverings.Gamma18.params 2 1 1042817071 305138288
      LeanCoverings.Gamma18.gamma_beat_ok (hr ▸ hVor x hx) (h2.symm ▸ hLam v hv hne)
    have hBase : ((1042817071 : ℤ) : ℝ) / ((305138288 : ℕ) : ℝ) = 1042817071 / 305138288 := by
      norm_num
    rw [hBase] at h1
    exact ⟨h1, lt_trans h1 (by norm_num)⟩
  exact ⟨hVor, hLam, hBeat⟩

/-- **Open World Record (`γ₁₉`)**: `L_{19,7}(1)` has `R² ≤ 37/20`, `λ₁² ≥ 2`, and strictly beats
`A₁₉⁵` (`γ² = 96/25 ≈ 1.959592²`, 482 leaves). -/
theorem end_to_end_gamma_19 :
    (∀ x : Fin 19 → ℝ, IsInVoronoi 19 7 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 37 / 20) ∧
    (∀ v : Fin 19 → ℝ, IsLatticeVec 19 7 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 19 → ℝ, IsInVoronoi 19 7 (1 : ℝ) x → IsLatticeVec 19 7 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 96 / 25) := by
  have hc : cReal LeanCoverings.Gamma19.params = 1 := by
    norm_num [LeanCoverings.Gamma19.params, cReal]
  have hr : r2Real LeanCoverings.Gamma19.params = 37 / 20 := by
    norm_num [LeanCoverings.Gamma19.params, r2Real]
  have h2 : ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  have hVor : ∀ x : Fin 19 → ℝ, IsInVoronoi 19 7 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 37 / 20 := by
    have h := verifyCert_sound LeanCoverings.Gamma19.cert LeanCoverings.Gamma19.cert_ok
    change ∀ x : Fin 19 → ℝ,
      IsInVoronoi 19 7 (cReal LeanCoverings.Gamma19.params) x →
      Q_c (cReal LeanCoverings.Gamma19.params) x ≤ r2Real LeanCoverings.Gamma19.params at h
    rw [hc, hr] at h
    exact h
  have hLam : ∀ v : Fin 19 → ℝ, IsLatticeVec 19 7 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v := by
    have h := checkLambda1SqLb_sound LeanCoverings.Gamma19.params 2 1 LeanCoverings.Gamma19.lambda1_lb_ok
    rw [hc, h2] at h
    exact h
  have hBeat : ∀ x v : Fin 19 → ℝ, IsInVoronoi 19 7 (1 : ℝ) x → IsLatticeVec 19 7 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 96 / 25 := by
    intro x v hx hv hne
    have h := checkGammaSqBeat_sound LeanCoverings.Gamma19.params 2 1 96 25
      LeanCoverings.Gamma19.gamma_beat_ok (hr ▸ hVor x hx) (h2.symm ▸ hLam v hv hne)
    have hBase : ((96 : ℤ) : ℝ) / ((25 : ℕ) : ℝ) = 96 / 25 := by norm_num
    rw [hBase] at h
    exact h
  exact ⟨hVor, hLam, hBeat⟩

/-- **Open World Record (`γ₂₁`)**: `L_{21,8}(1)` has `R² ≤ 199/100`, `λ₁² ≥ 2`, and strictly beats
`Λ₂₁*` (`γ² = 4`, 856 leaves). -/
theorem end_to_end_gamma_21 :
    (∀ x : Fin 21 → ℝ, IsInVoronoi 21 8 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 199 / 100) ∧
    (∀ v : Fin 21 → ℝ, IsLatticeVec 21 8 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v) ∧
    (∀ x v : Fin 21 → ℝ, IsInVoronoi 21 8 (1 : ℝ) x → IsLatticeVec 21 8 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 4) := by
  have hc : cReal LeanCoverings.Gamma21.params = 1 := by
    norm_num [LeanCoverings.Gamma21.params, cReal]
  have hr : r2Real LeanCoverings.Gamma21.params = 199 / 100 := by
    norm_num [LeanCoverings.Gamma21.params, r2Real]
  have h2 : ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  have hVor : ∀ x : Fin 21 → ℝ, IsInVoronoi 21 8 (1 : ℝ) x → Q_c (1 : ℝ) x ≤ 199 / 100 := by
    have h := verifyCert_sound LeanCoverings.Gamma21.cert LeanCoverings.Gamma21.cert_ok
    change ∀ x : Fin 21 → ℝ,
      IsInVoronoi 21 8 (cReal LeanCoverings.Gamma21.params) x →
      Q_c (cReal LeanCoverings.Gamma21.params) x ≤ r2Real LeanCoverings.Gamma21.params at h
    rw [hc, hr] at h
    exact h
  have hLam : ∀ v : Fin 21 → ℝ, IsLatticeVec 21 8 v → v ≠ 0 → (2 : ℝ) ≤ Q_c (1 : ℝ) v := by
    have h := checkLambda1SqLb_sound LeanCoverings.Gamma21.params 2 1 LeanCoverings.Gamma21.lambda1_lb_ok
    rw [hc, h2] at h
    exact h
  have hBeat : ∀ x v : Fin 21 → ℝ, IsInVoronoi 21 8 (1 : ℝ) x → IsLatticeVec 21 8 v → v ≠ 0 →
      4 * Q_c (1 : ℝ) x / Q_c (1 : ℝ) v < 4 := by
    intro x v hx hv hne
    have h := checkGammaSqBeat_sound LeanCoverings.Gamma21.params 2 1 4 1
      LeanCoverings.Gamma21.gamma_beat_ok (hr ▸ hVor x hx) (h2.symm ▸ hLam v hv hne)
    have hBase : ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 4 := by norm_num
    rw [hBase] at h
    exact h
  exact ⟨hVor, hLam, hBeat⟩

/-- **Open World Record (`Θ₂₁`)**: `L_{21,8}(4/5)` has Voronoi covering radius `R² ≤ 242/125`
and strictly beats `A₂₁¹¹` (`27.77314`, Garber arXiv:2611.28562v2 Table 1, 3,193 leaves). Includes
both the algebraic `thetaSqReal` inequality and the direct `MeasureTheory.volume` /
`AddSubgroup.relIndex` geometric covering-thickness bound. -/
theorem end_to_end_Theta_21 :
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
          ((ZSubgroup 21).relIndex (LnmSubgroup 21 8) : ℝ)) < 2777314 / 100000) := by
  have hc : cReal LeanCoverings.Theta21.params = 4 / 5 := by
    norm_num [LeanCoverings.Theta21.params, cReal]
  have hr : r2Real LeanCoverings.Theta21.params = 242 / 125 := by
    norm_num [LeanCoverings.Theta21.params, r2Real]
  have hVor : ∀ x : Fin 21 → ℝ, IsInVoronoi 21 8 (4 / 5 : ℝ) x → Q_c (4 / 5 : ℝ) x ≤ 242 / 125 := by
    have h := verifyCert_sound LeanCoverings.Theta21.cert LeanCoverings.Theta21.cert_ok
    change ∀ x : Fin 21 → ℝ,
      IsInVoronoi 21 8 (cReal LeanCoverings.Theta21.params) x →
      Q_c (cReal LeanCoverings.Theta21.params) x ≤ r2Real LeanCoverings.Theta21.params at h
    rw [hc, hr] at h
    exact h
  have hBeat : ∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 242 / 125 →
      thetaSqReal 21 8 (4 / 5 : ℝ) R2 < (2777314 / 100000 : ℝ) ^ 2 := by
    intro R2 h0 hLe
    have h := checkThetaSqBeat_sound LeanCoverings.Theta21.params 3141593 1000000
      1928368263649 2500000000 LeanCoverings.Theta21.theta_beat_ok h0 (hr ▸ hLe)
    have hBase : ((1928368263649 : ℤ) : ℝ) / ((2500000000 : ℕ) : ℝ) = (2777314 / 100000 : ℝ) ^ 2 := by
      norm_num
    rw [hc, hBase] at h
    exact h
  have hGeom : ∀ R2 : ℝ, 0 ≤ R2 → R2 ≤ 242 / 125 →
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 21)) (Real.sqrt R2))).toReal /
        (Real.sqrt (gramMatrix 21 (4 / 5 : ℝ)).det /
          ((ZSubgroup 21).relIndex (LnmSubgroup 21 8) : ℝ)) < 2777314 / 100000 :=
    fun R2 h0 hLe =>
      geomTheta_lt_of_thetaSqReal_lt (by norm_num) (by norm_num) (by norm_num) h0 (by norm_num)
        (hBeat R2 h0 hLe)
  exact ⟨hVor, hBeat,
    fun x hx => hBeat (Q_c (4 / 5 : ℝ) x) (Q_c_nonneg (by norm_num) (by norm_num) x) (hVor x hx),
    hGeom,
    fun x hx => hGeom (Q_c (4 / 5 : ℝ) x) (Q_c_nonneg (by norm_num) (by norm_num) x) (hVor x hx)⟩

export LatticeCoverings.OpenCoveringsMeasure
  (volume_unitBall_sq_eq volume_ball_sqrt_sq_eq
   LnmSubgroup ZSubgroup ZSubgroup_le_LnmSubgroup
   LnmQuotientEquivZMod ZSubgroup_relIndex_LnmSubgroup card_LnmSubgroup_quotient_ZSubgroup
   covol_sq_Lnm_eq thetaSqReal_eq_measure_div_covol_sq thetaSqReal_eq_measure_div_det_div_m_sq
   geomTheta_lt_of_thetaSqReal_lt)

end LatticeCoverings.OpenCoveringsRecords
