import Mathlib
import LatticeCoverings.OpenCoverings
import LeanCoverings.ExactChecker

/-!
# End-to-End Formal Soundness Bridge (`LeanCoverings.ExactChecker` → `LatticeCoverings.OpenCoverings`)

Connects the pure `Init`-only executable integer certificate checker
(`LeanCoverings.ExactChecker`) directly to the Mathlib4 real-analysis theorems over `ℝ`
(`LatticeCoverings.OpenCoverings`), proving end-to-end with **0 `sorry`** and **0 `native_decide`**:

  1. `verifyCert_sound`:
     `LeanCoverings.verifyCert cert = true → ∀ x ∈ V(0), Q_c(x) ≤ r2Num / r2Den`.
  2. `checkLambda1SqLb_sound`:
     `LeanCoverings.checkLambda1SqLb p lamNum lamDen = true → ∀ v ∈ L_{n,m}(c) \ {0}, lamNum / lamDen ≤ Q_c(v)`.
  3. `checkGammaSqBeat_sound`:
     strict real packing-covering beat `4 * R2 / lam1Sq < baseNum / baseDen`.
  4. `checkThetaSqBeat_sound`:
     strict real covering-thickness beat `Θ(L_{n,m}(c))² < baseNum / baseDen`
     (using Mathlib's `Real.pi_lt_d6` and `det_gramMatrix`).
-/

open Finset Matrix
open scoped BigOperators
open LatticeCoverings.OpenCoverings
open LeanCoverings

namespace LatticeCoverings.OpenCoveringsBridge

-- ============================================================================
-- Section 1: Basic Helper Lemmas on `ExactChecker` Primitives
-- ============================================================================

@[simp] private lemma intOfNat_eq_natCast (k : ℕ) : Int.ofNat k = (k : ℤ) := rfl
@[simp] private lemma cast_intOfNat_real (k : ℕ) : ((Int.ofNat k : ℤ) : ℝ) = (k : ℝ) := rfl

lemma intLe_iff (a b : ℤ) : intLe a b = true ↔ a ≤ b := by
  unfold intLe
  cases h : b - a with
  | ofNat k =>
    simp only [true_iff]
    have h1 : b - a = (k : ℤ) := h
    omega
  | negSucc k =>
    simp only [Bool.false_eq_true, false_iff]
    rw [Int.negSucc_eq] at h
    omega

lemma intLe_false_iff (a b : ℤ) : intLe a b = false ↔ b < a := by
  cases h : intLe a b
  · have hnot : ¬ (a ≤ b) := fun hle => by rw [(intLe_iff a b).mpr hle] at h; cases h
    simp only [true_iff]; omega
  · have hle := (intLe_iff a b).mp h
    simp only [Bool.true_eq_false, false_iff]; omega

lemma intLt_iff (a b : ℤ) : intLt a b = true ↔ a < b := by
  unfold intLt
  rw [intLe_iff]
  omega

lemma intLt_false_iff (a b : ℤ) : intLt a b = false ↔ b ≤ a := by
  unfold intLt
  rw [intLe_false_iff]
  omega

lemma natMin_eq (a b : ℕ) : natMin a b = min a b := by
  unfold natMin
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := by rw [← Nat.ble_eq]; simp [h]
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have : a ≤ b := Nat.ble_eq.mp h
    simp only [↓reduceIte]; omega

lemma natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := by rw [← Nat.ble_eq]; simp [h]
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have : a ≤ b := Nat.ble_eq.mp h
    simp only [↓reduceIte]; omega

lemma listSet_length {α : Type} (xs : List α) (k : ℕ) (v : α) :
    (listSet xs k v).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => simp only [listSet, List.length_cons, ih]

lemma listGetD_listSet_eq {α : Type} (xs : List α) (k : ℕ) (hk : k < xs.length) (v d : α) :
    listGetD (listSet xs k v) k d = v := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [listSet, listGetD]
      exact ih k' (by simpa using hk)

lemma listGetD_listSet_ne {α : Type} (xs : List α) (k l : ℕ) (hne : l ≠ k) (v d : α) :
    listGetD (listSet xs k v) l d = listGetD xs l d := by
  induction xs generalizing k l with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero =>
      cases l with
      | zero => exact absurd rfl hne
      | succ l' => rfl
    | succ k' =>
      cases l with
      | zero => rfl
      | succ l' =>
        simp only [listSet, listGetD]
        exact ih k' l' (by omega)

lemma listAll_getD {α : Type} (xs : List α) (P : α → Bool) (d : α)
    (hall : xs.all P = true) (k : ℕ) (hk : k < xs.length) :
    P (listGetD xs k d) = true := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases k with
    | zero => exact hall.1
    | succ k' => exact ih hall.2 k' (by simpa using hk)

lemma listGetD_buildVoronoiVecs_go (p : CertParams) (idx : ℕ) (qs : List ℤ) (j : ℕ)
    (hj : j < qs.length) :
    listGetD (buildVoronoiVecs.go p idx qs) j (0, 0) =
      (betaNumAt p (idx + j) (listGetD qs j 0), gammaNumAt p (idx + j) (listGetD qs j 0)) := by
  induction qs generalizing idx j with
  | nil => simp at hj
  | cons q qs ih =>
    cases j with
    | zero =>
      simp only [buildVoronoiVecs.go, listGetD, add_zero]
    | succ j' =>
      simp only [buildVoronoiVecs.go, listGetD]
      have h := ih (idx + 1) j' (by simpa using hj)
      have hidx : idx + 1 + j' = idx + (j' + 1) := by omega
      rwa [hidx] at h

lemma listGetD_buildVoronoiVecs (p : CertParams) (qs : List ℤ) (j : ℕ) (hj : j < qs.length) :
    listGetD (buildVoronoiVecs p qs) j (0, 0) =
      (betaNumAt p j (listGetD qs j 0), gammaNumAt p j (listGetD qs j 0)) := by
  simpa [buildVoronoiVecs] using listGetD_buildVoronoiVecs_go p 0 qs j hj

-- ============================================================================
-- Section 2: Real-Valued Parameter Interpretation & Exact Scaling Identities
-- ============================================================================

noncomputable def cReal (p : CertParams) : ℝ := (p.cNum : ℝ) / (p.cDen : ℝ)

noncomputable def r2Real (p : CertParams) : ℝ := (p.r2Num : ℝ) / (p.r2Den : ℝ)

noncomputable def alphaReal (p : CertParams) : ℝ :=
  (p.n : ℝ) * (1 + (p.n : ℝ) * cReal p)

noncomputable def tReal (n j k : ℕ) : ℝ :=
  ((min (j + 1) (k + 1) * (n - max (j + 1) (k + 1)) : ℕ) : ℝ) / (n : ℝ)

noncomputable def uOf (n : ℕ) (s : Fin (n - 1) → ℝ) (j : ℕ) : ℝ :=
  ∑ l : Fin (n - 1), tReal n j l.val * s l

private lemma uOf_eq_sum_nm (p : CertParams) (s : Fin p.nm → ℝ) (j : ℕ) :
    uOf p.n s j = ∑ l : Fin p.nm, tReal p.n j l.val * s l := rfl

/-- Unpacked arithmetic validity of `CertParams`. -/
structure ValidParams (p : CertParams) : Prop where
  hn : 2 ≤ p.n
  hm : 1 ≤ p.m
  hcDen : 1 ≤ p.cDen
  hdetG : 0 < p.detGNum
  hdS : 1 ≤ p.dS
  hdX : 1 ≤ p.dX
  hdXMod : p.dX % (2 * p.m) = 0
  hr2Num : 0 < p.r2Num
  hr2Den : 1 ≤ p.r2Den

lemma validParams_of_checkParams {p : CertParams} (h : checkParams p = true) : ValidParams p := by
  simp only [checkParams, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

namespace ValidParams

variable {p : CertParams} (vp : ValidParams p)
include vp

lemma hn0 : 0 < p.n := by have := vp.hn; omega
lemma hnR : (0 : ℝ) < p.n := Nat.cast_pos.mpr vp.hn0
lemma hmR : (0 : ℝ) < p.m := Nat.cast_pos.mpr (by have := vp.hm; omega)
lemma hcDenR : (0 : ℝ) < p.cDen := Nat.cast_pos.mpr (by have := vp.hcDen; omega)
lemma hdSR : (0 : ℝ) < p.dS := Nat.cast_pos.mpr (by have := vp.hdS; omega)
lemma hdXR : (0 : ℝ) < p.dX := Nat.cast_pos.mpr (by have := vp.hdX; omega)
lemma hr2DenR : (0 : ℝ) < p.r2Den := Nat.cast_pos.mpr (by have := vp.hr2Den; omega)
lemma hdetGR : (0 : ℝ) < (p.detGNum : ℝ) := Int.cast_pos.mpr vp.hdetG

lemma detGNum_cast : (p.detGNum : ℝ) / (p.cDen : ℝ) = 1 + (p.n : ℝ) * cReal p := by
  have hc : (p.cDen : ℝ) ≠ 0 := ne_of_gt vp.hcDenR
  unfold CertParams.detGNum cReal
  simp only [intOfNat_eq_natCast]
  push_cast
  field_simp [hc]

lemma hpd : 0 < 1 + (p.n : ℝ) * cReal p := by
  rw [← vp.detGNum_cast]
  exact div_pos vp.hdetGR vp.hcDenR

lemma halpha : 0 < alphaReal p := mul_pos vp.hnR vp.hpd

lemma alphaNum_cast : (p.alphaNum : ℝ) / (p.cDen : ℝ) = alphaReal p := by
  have hc : (p.cDen : ℝ) ≠ 0 := ne_of_gt vp.hcDenR
  unfold CertParams.alphaNum alphaReal
  rw [← vp.detGNum_cast]
  simp only [intOfNat_eq_natCast]
  push_cast
  ring

lemma hdGammaR : (0 : ℝ) < (p.dGamma : ℝ) := by
  unfold CertParams.dGamma
  simp only [intOfNat_eq_natCast]
  push_cast
  exact mul_pos vp.hcDenR vp.hmR

lemma hdBetaR : (0 : ℝ) < (p.dBeta : ℝ) := by
  unfold CertParams.dBeta
  simp only [intOfNat_eq_natCast]
  push_cast
  have h1 : (0 : ℝ) < 2 * (p.cDen : ℝ) := mul_pos (by norm_num) vp.hcDenR
  have h2 : (0 : ℝ) < 2 * (p.cDen : ℝ) * (p.m : ℝ) := mul_pos h1 vp.hmR
  have h3 : (0 : ℝ) < 2 * (p.cDen : ℝ) * (p.m : ℝ) * (p.m : ℝ) := mul_pos h2 vp.hmR
  exact mul_pos h3 vp.hnR

omit vp in
lemma dBeta_eq_dGamma : (p.dBeta : ℝ) = 2 * (p.m : ℝ) * (p.n : ℝ) * (p.dGamma : ℝ) := by
  unfold CertParams.dBeta CertParams.dGamma
  simp only [intOfNat_eq_natCast]
  push_cast
  ring

lemma tInt_cast (j k : ℕ) : (tInt p.n j k : ℝ) = (p.n : ℝ) * tReal p.n j k := by
  have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
  unfold tInt tReal
  rw [natMin_eq, natMax_eq]
  simp only [intOfNat_eq_natCast]
  push_cast
  field_simp [hn]

lemma tReal_nonneg (j k : ℕ) : 0 ≤ tReal p.n j k := by
  unfold tReal
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt vp.hnR)

lemma gammaNumAt_cast (idx : ℕ) (q : ℤ) :
    (gammaNumAt p idx q : ℝ) / (p.dGamma : ℝ) =
      alphaReal p * ((q : ℝ) / (p.m : ℝ) + ((idx + 1 : ℕ) : ℝ) / (p.n : ℝ)) := by
  have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
  have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
  have hc : (p.cDen : ℝ) ≠ 0 := ne_of_gt vp.hcDenR
  unfold gammaNumAt CertParams.dGamma alphaReal
  rw [← vp.detGNum_cast]
  simp only [intOfNat_eq_natCast]
  push_cast
  field_simp [hn, hm, hc]

lemma betaNumAt_cast (idx : ℕ) (hidx : idx + 1 ≤ p.n) (q : ℤ) :
    (betaNumAt p idx q : ℝ) / (p.dBeta : ℝ) =
      (((idx + 1 : ℕ) : ℝ) * ((p.n : ℝ) - ((idx + 1 : ℕ) : ℝ))) / (2 * (p.n : ℝ)) +
        alphaReal p * ((q : ℝ) / (p.m : ℝ) + ((idx + 1 : ℕ) : ℝ) / (p.n : ℝ)) ^ 2 / 2 := by
  have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
  have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
  have hc : (p.cDen : ℝ) ≠ 0 := ne_of_gt vp.hcDenR
  unfold betaNumAt CertParams.dBeta alphaReal
  rw [← vp.detGNum_cast]
  simp only [intOfNat_eq_natCast]
  push_cast
  rw [Nat.cast_sub hidx]
  push_cast
  field_simp [hn, hm, hc]

end ValidParams

-- ============================================================================
-- Section 3: Fundamental Cone & Box Invariants
-- ============================================================================

/-- Point `(s, xbar)` lies in the ordered Voronoi cone for interval shifts `qShifts`. -/
structure InCone (p : CertParams) (qShifts : List ℤ) (s : Fin p.nm → ℝ) (xbar : ℝ) : Prop where
  hqLen : qShifts.length = p.nm
  hs_nn : ∀ k : Fin p.nm, 0 ≤ s k
  hs_sum : ∑ k : Fin p.nm, s k ≤ 1
  hvor : ∀ j : Fin p.nm,
    let (bNum, gNum) := listGetD (buildVoronoiVecs p qShifts) j.val (0, 0)
    uOf p.n s j.val + (gNum : ℝ) / (p.dGamma : ℝ) * xbar ≤ (bNum : ℝ) / (p.dBeta : ℝ)

lemma InCone.hu_nn {p : CertParams} (vp : ValidParams p) {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar) (j : ℕ) : 0 ≤ uOf p.n s j := by
  unfold uOf
  exact sum_nonneg fun l _ => mul_nonneg (vp.tReal_nonneg j l.val) (hc.hs_nn l)

lemma InCone.hs_le_one {p : CertParams} {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar) (k : Fin p.nm) : s k ≤ 1 := by
  have h := single_le_sum (f := s) (fun l _ => hc.hs_nn l) (mem_univ k)
  exact le_trans h hc.hs_sum

/-- Point `(s, xbar)` lies inside the integer-scaled box `(box, xLo, xHi)`. -/
structure InBox (p : CertParams) (box : List BoxEntry) (xLo xHi : ℤ)
    (s : Fin p.nm → ℝ) (xbar : ℝ) : Prop where
  hLen : box.length = p.nm
  hxLo : (xLo : ℝ) / (p.dX : ℝ) ≤ xbar
  hxHi : xbar ≤ (xHi : ℝ) / (p.dX : ℝ)
  hCoord : ∀ k : Fin p.nm,
    let (sl, sh, ul, uh) := listGetD box k.val (0, 0, 0, 0)
    (sl : ℝ) / (p.dS : ℝ) ≤ s k ∧
    s k ≤ (sh : ℝ) / (p.dS : ℝ) ∧
    (ul : ℝ) / (p.dS : ℝ) ≤ uOf p.n s k.val ∧
    uOf p.n s k.val ≤ (uh : ℝ) / (p.dS : ℝ)

-- ============================================================================
-- Section 4: Root OBBT Dual Soundness (`checkRootDual`, `verifyAndBuildRootBox`)
-- ============================================================================

private def rootPairFold (dBeta : ℤ) (vor : List (ℤ × ℤ)) (init : ℤ × ℤ)
    (ps : List (ℕ × ℤ)) : ℤ × ℤ :=
  ps.foldl (init := init) fun (yb, ax) (r, yNum) =>
    if r == 0 then (yb + yNum * dBeta, ax)
    else
      let (bNum, gNum) := listGetD vor (r - 1) (0, 0)
      (yb + yNum * bNum, ax + yNum * gNum)

private def rootSFold (n l : ℕ) (nI : ℤ) (init : ℤ) (ps : List (ℕ × ℤ)) : ℤ :=
  ps.foldl (init := init) fun s (r, yNum) =>
    if r == 0 then s + yNum * nI
    else s + yNum * tInt n (r - 1) l

private lemma rootPairFold_shift (dBeta : ℤ) (vor : List (ℤ × ℤ)) (yb0 ax0 : ℤ)
    (ps : List (ℕ × ℤ)) :
    (rootPairFold dBeta vor (yb0, ax0) ps).1 = yb0 + (rootPairFold dBeta vor (0, 0) ps).1 ∧
    (rootPairFold dBeta vor (yb0, ax0) ps).2 = ax0 + (rootPairFold dBeta vor (0, 0) ps).2 := by
  induction ps generalizing yb0 ax0 with
  | nil => simp [rootPairFold]
  | cons py rest ih =>
    rcases py with ⟨r, yNum⟩
    simp only [rootPairFold, List.foldl_cons]
    split_ifs
    · have h1 := ih (yb0 + yNum * dBeta) ax0
      have h2 := ih (0 + yNum * dBeta) 0
      constructor <;> dsimp only [rootPairFold] at h1 h2 ⊢ <;> omega
    · have h1 := ih (yb0 + yNum * (listGetD vor (r - 1) (0, 0)).1)
          (ax0 + yNum * (listGetD vor (r - 1) (0, 0)).2)
      have h2 := ih (0 + yNum * (listGetD vor (r - 1) (0, 0)).1)
          (0 + yNum * (listGetD vor (r - 1) (0, 0)).2)
      constructor <;> dsimp only [rootPairFold] at h1 h2 ⊢ <;> omega

private lemma rootSFold_shift (n l : ℕ) (nI s0 : ℤ) (ps : List (ℕ × ℤ)) :
    rootSFold n l nI s0 ps = s0 + rootSFold n l nI 0 ps := by
  induction ps generalizing s0 with
  | nil => simp [rootSFold]
  | cons py rest ih =>
    rcases py with ⟨r, yNum⟩
    simp only [rootSFold, List.foldl_cons]
    split_ifs
    · have h1 := ih (s0 + yNum * nI)
      have h2 := ih (0 + yNum * nI)
      dsimp only [rootSFold] at h1 h2 ⊢; omega
    · have h1 := ih (s0 + yNum * tInt n (r - 1) l)
      have h2 := ih (0 + yNum * tInt n (r - 1) l)
      dsimp only [rootSFold] at h1 h2 ⊢; omega

private lemma rootDual_conic_ineq {p : CertParams} (vp : ValidParams p)
    {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar) (ps : List (ℕ × ℤ))
    (hSyntax : ps.all (fun (r, yNum) => Nat.blt r p.n && intLe 0 yNum) = true) :
    (∑ l : Fin p.nm, (rootSFold p.n l.val (Int.ofNat p.n) 0 ps : ℝ) / (p.n : ℝ) * s l) +
      ((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) ps).2 : ℝ) / (p.dGamma : ℝ) * xbar ≤
      ((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) ps).1 : ℝ) / (p.dBeta : ℝ) := by
  induction ps with
  | nil =>
    simp [rootPairFold, rootSFold]
  | cons py rest ih =>
    rcases py with ⟨r, yNum⟩
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq, intLe_iff] at hSyntax
    have hrLt : r < p.n := hSyntax.1.1
    have hyNN : (0 : ℝ) ≤ (yNum : ℝ) := by exact_mod_cast hSyntax.1.2
    have hIH := ih hSyntax.2
    have hPair := rootPairFold_shift p.dBeta (buildVoronoiVecs p qs)
    have hS := fun l : Fin p.nm => rootSFold_shift p.n l.val (Int.ofNat p.n)
    by_cases hr0 : r = 0
    · subst hr0
      have hP1 : (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) ((0, yNum) :: rest)).1 =
          yNum * p.dBeta + (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).1 := by
        simp only [rootPairFold, List.foldl_cons, beq_self_eq_true, ↓reduceIte, zero_add]
        exact (hPair (yNum * p.dBeta) 0 rest).1
      have hP2 : (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) ((0, yNum) :: rest)).2 =
          (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).2 := by
        simp only [rootPairFold, List.foldl_cons, beq_self_eq_true, ↓reduceIte, zero_add]
        have h := (hPair (yNum * p.dBeta) 0 rest).2
        dsimp only [rootPairFold] at h
        rw [h, zero_add]
      have hSL : ∀ l : Fin p.nm,
          rootSFold p.n l.val (Int.ofNat p.n) 0 ((0, yNum) :: rest) =
            yNum * Int.ofNat p.n + rootSFold p.n l.val (Int.ofNat p.n) 0 rest := by
        intro l
        simp only [rootSFold, List.foldl_cons, beq_self_eq_true, ↓reduceIte, zero_add]
        exact hS l (yNum * Int.ofNat p.n) rest
      rw [hP1, hP2]
      have hsum :
          (∑ l : Fin p.nm, (rootSFold p.n l.val (Int.ofNat p.n) 0 ((0, yNum) :: rest) : ℝ) / (p.n : ℝ) * s l) =
            (yNum : ℝ) * (∑ l : Fin p.nm, s l) +
              (∑ l : Fin p.nm, (rootSFold p.n l.val (Int.ofNat p.n) 0 rest : ℝ) / (p.n : ℝ) * s l) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [hSL l]
        have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
        simp only [intOfNat_eq_natCast]
        push_cast
        field_simp [hn]
      rw [hsum]
      have hdB : (p.dBeta : ℝ) ≠ 0 := ne_of_gt vp.hdBetaR
      have hRhs : (((yNum * p.dBeta + (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).1 : ℤ) : ℝ) / (p.dBeta : ℝ)) =
          (yNum : ℝ) + ((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).1 : ℝ) / (p.dBeta : ℝ) := by
        push_cast; field_simp [hdB]
      rw [hRhs]
      have hSimp : (yNum : ℝ) * (∑ l : Fin p.nm, s l) ≤ (yNum : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hc.hs_sum hyNN
      linarith
    · have hjLt : r - 1 < p.nm := by unfold CertParams.nm; omega
      let jFin : Fin p.nm := ⟨r - 1, hjLt⟩
      have hVorJ := hc.hvor jFin
      set bg := listGetD (buildVoronoiVecs p qs) (r - 1) (0, 0) with hbgDef
      have hrb : (r == 0) = false := beq_false_of_ne hr0
      have hP1 : (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) ((r, yNum) :: rest)).1 =
          yNum * bg.1 + (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).1 := by
        simp only [rootPairFold, List.foldl_cons, hrb, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact (hPair (yNum * bg.1) (yNum * bg.2) rest).1
      have hP2 : (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) ((r, yNum) :: rest)).2 =
          yNum * bg.2 + (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).2 := by
        simp only [rootPairFold, List.foldl_cons, hrb, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact (hPair (yNum * bg.1) (yNum * bg.2) rest).2
      have hSL : ∀ l : Fin p.nm,
          rootSFold p.n l.val (Int.ofNat p.n) 0 ((r, yNum) :: rest) =
            yNum * tInt p.n (r - 1) l.val + rootSFold p.n l.val (Int.ofNat p.n) 0 rest := by
        intro l
        simp only [rootSFold, List.foldl_cons, hrb, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact hS l (yNum * tInt p.n (r - 1) l.val) rest
      rw [hP1, hP2]
      have hsum :
          (∑ l : Fin p.nm, (rootSFold p.n l.val (Int.ofNat p.n) 0 ((r, yNum) :: rest) : ℝ) / (p.n : ℝ) * s l) =
            (yNum : ℝ) * uOf p.n s (r - 1) +
              (∑ l : Fin p.nm, (rootSFold p.n l.val (Int.ofNat p.n) 0 rest : ℝ) / (p.n : ℝ) * s l) := by
        rw [uOf_eq_sum_nm, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [hSL l]
        have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
        push_cast
        rw [vp.tInt_cast]
        field_simp [hn]
      rw [hsum]
      have hRhs1 : (((yNum * bg.1 + (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).1 : ℤ) : ℝ) / (p.dBeta : ℝ)) =
          (yNum : ℝ) * ((bg.1 : ℝ) / (p.dBeta : ℝ)) +
            ((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).1 : ℝ) / (p.dBeta : ℝ) := by
        push_cast; ring
      have hRhs2 : (((yNum * bg.2 + (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).2 : ℤ) : ℝ) / (p.dGamma : ℝ)) =
          (yNum : ℝ) * ((bg.2 : ℝ) / (p.dGamma : ℝ)) +
            ((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) rest).2 : ℝ) / (p.dGamma : ℝ) := by
        push_cast; ring
      rw [hRhs1, hRhs2]
      have hStep : (yNum : ℝ) * (uOf p.n s (r - 1) + (bg.2 : ℝ) / (p.dGamma : ℝ) * xbar) ≤
          (yNum : ℝ) * ((bg.1 : ℝ) / (p.dBeta : ℝ)) :=
        mul_le_mul_of_nonneg_left hVorJ hyNN
      linarith

private lemma checkRootDual_sumS_eq (p : CertParams) (isU : Bool) (k : ℕ) (dual : SparseDual)
    (dY nI : ℤ) (rem l : ℕ) (acc : ℤ) :
    (checkRootDual.sumS p isU k dual dY nI rem l acc : ℝ) =
      (acc : ℝ) + ∑ i : Fin rem,
        let col := l + i.val
        let cInt : ℤ := if isU then tInt p.n k col else (if col == k then nI else 0)
        let rl := dY * cInt - rootSFold p.n col nI 0 dual.pairs
        if intLt 0 rl then (rl : ℝ) else 0 := by
  induction rem generalizing l acc with
  | zero =>
    simp [checkRootDual.sumS]
  | succ rem' ih =>
    simp only [checkRootDual.sumS]
    rw [ih (l + 1)]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    have hcongr : ∀ i : Fin rem', l + 1 + i.val = l + (i.val + 1) := fun i => by omega
    simp_rw [hcongr]
    dsimp only [rootSFold]
    split_ifs <;> push_cast <;> ring

lemma checkRootDual_sound {p : CertParams} (vp : ValidParams p)
    {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar)
    {xLo xHi : ℤ} (hxLo : (xLo : ℝ) / (p.dX : ℝ) ≤ xbar) (hxHi : xbar ≤ (xHi : ℝ) / (p.dX : ℝ))
    (isU : Bool) (k : Fin p.nm) (claimedUb : ℤ) (dual : SparseDual)
    (hOk : checkRootDual p (buildVoronoiVecs p qs) xLo xHi isU k.val claimedUb dual = true) :
    (if isU then uOf p.n s k.val else s k) ≤ (claimedUb : ℝ) / (p.dS : ℝ) := by
  unfold checkRootDual at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i hNeg hSyn
  have hSyn' : checkDualSyntax dual p.n = true := by
    cases h : checkDualSyntax dual p.n <;> simp_all
  simp only [checkDualSyntax, Bool.and_eq_true, Nat.ble_eq] at hSyn'
  have hdYPos : (0 : ℝ) < (Int.ofNat dual.den : ℝ) := by
    have : 1 ≤ dual.den := hSyn'.1
    exact Nat.cast_pos.mpr (by omega)
  have hConic := rootDual_conic_ineq vp hc dual.pairs hSyn'.2
  have hLe : (((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).1 * Int.ofNat p.n * Int.ofNat p.dX +
      checkRootDual.sumS p isU k.val dual (Int.ofNat dual.den) (Int.ofNat p.n) p.nm 0 0 * p.dBeta * Int.ofNat p.dX +
      (if intLe 0 (-(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2)
       then -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xHi
       else -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xLo) *
        (2 * Int.ofNat p.m * Int.ofNat p.n * Int.ofNat p.n)) * Int.ofNat p.dS : ℤ) ≤
      claimedUb * Int.ofNat dual.den * Int.ofNat p.n * p.dBeta * Int.ofNat p.dX := by
    simpa [rootPairFold] using (intLe_iff _ _).mp hOk
  have hLeR : ((((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).1 * Int.ofNat p.n * Int.ofNat p.dX +
      checkRootDual.sumS p isU k.val dual (Int.ofNat dual.den) (Int.ofNat p.n) p.nm 0 0 * p.dBeta * Int.ofNat p.dX +
      (if intLe 0 (-(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2)
       then -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xHi
       else -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xLo) *
        (2 * Int.ofNat p.m * Int.ofNat p.n * Int.ofNat p.n)) * Int.ofNat p.dS : ℤ) : ℝ) ≤
      ((claimedUb * Int.ofNat dual.den * Int.ofNat p.n * p.dBeta * Int.ofNat p.dX : ℤ) : ℝ) := by
    exact_mod_cast hLe
  -- Divide by S_root = n * dBeta * dX * dS > 0
  have hDenPos : (0 : ℝ) < (p.n : ℝ) * (p.dBeta : ℝ) * (p.dX : ℝ) * (p.dS : ℝ) :=
    mul_pos (mul_pos (mul_pos vp.hnR vp.hdBetaR) vp.hdXR) vp.hdSR
  have hDiv :
      ((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).1 : ℝ) / (p.dBeta : ℝ) +
      (checkRootDual.sumS p isU k.val dual (Int.ofNat dual.den) (Int.ofNat p.n) p.nm 0 0 : ℝ) / (p.n : ℝ) +
      ((if intLe 0 (-(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2)
        then -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xHi
        else -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xLo : ℤ) : ℝ) /
        ((p.dGamma : ℝ) * (p.dX : ℝ)) ≤
      (Int.ofNat dual.den : ℝ) * ((claimedUb : ℝ) / (p.dS : ℝ)) := by
      rw [← mul_le_mul_iff_left₀ hDenPos]
      have hLHS :
          ((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).1 : ℝ) / (p.dBeta : ℝ) +
          (checkRootDual.sumS p isU k.val dual (Int.ofNat dual.den) (Int.ofNat p.n) p.nm 0 0 : ℝ) / (p.n : ℝ) +
          ((if intLe 0 (-(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2)
            then -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xHi
            else -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xLo : ℤ) : ℝ) /
            ((p.dGamma : ℝ) * (p.dX : ℝ)) =
          ((((rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).1 * Int.ofNat p.n * Int.ofNat p.dX +
            checkRootDual.sumS p isU k.val dual (Int.ofNat dual.den) (Int.ofNat p.n) p.nm 0 0 * p.dBeta * Int.ofNat p.dX +
            (if intLe 0 (-(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2)
             then -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xHi
             else -(rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2 * xLo) *
              (2 * Int.ofNat p.m * Int.ofNat p.n * Int.ofNat p.n)) * Int.ofNat p.dS : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dX : ℝ) * (p.dS : ℝ)) := by
        have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
        have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
        have hdB : (p.dBeta : ℝ) ≠ 0 := ne_of_gt vp.hdBetaR
        have hdG : (p.dGamma : ℝ) ≠ 0 := ne_of_gt vp.hdGammaR
        have hdX : (p.dX : ℝ) ≠ 0 := ne_of_gt vp.hdXR
        have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
        simp only [intOfNat_eq_natCast]
        push_cast
        rw [ValidParams.dBeta_eq_dGamma]
        field_simp [hn, hm, hdB, hdG, hdX, hdS]
      have hRHS :
          (Int.ofNat dual.den : ℝ) * ((claimedUb : ℝ) / (p.dS : ℝ)) *
            ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dX : ℝ) * (p.dS : ℝ)) =
          ((claimedUb * Int.ofNat dual.den * Int.ofNat p.n * p.dBeta * Int.ofNat p.dX : ℤ) : ℝ) := by
        have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
        simp only [intOfNat_eq_natCast]; push_cast; field_simp [hdS]
      rw [hLHS, div_mul_cancel₀ _ (ne_of_gt hDenPos), hRHS]
      exact hLeR
  -- Bound xBox term from below by -(atyX / dGamma) * xbar
  set atyX := (rootPairFold p.dBeta (buildVoronoiVecs p qs) (0, 0) dual.pairs).2
  have hxBound :
      -((atyX : ℝ) / (p.dGamma : ℝ)) * xbar ≤
      ((if intLe 0 (-atyX) then (-atyX) * xHi else (-atyX) * xLo : ℤ) : ℝ) /
        ((p.dGamma : ℝ) * (p.dX : ℝ)) := by
    split_ifs with hrx
    · have hrxNN : (0 : ℝ) ≤ (-atyX : ℝ) / (p.dGamma : ℝ) :=
        div_nonneg (by exact_mod_cast (intLe_iff 0 (-atyX)).mp hrx) (le_of_lt vp.hdGammaR)
      have hm := mul_le_mul_of_nonneg_left hxHi hrxNN
      calc -((atyX : ℝ) / (p.dGamma : ℝ)) * xbar
          = ((-atyX : ℝ) / (p.dGamma : ℝ)) * xbar := by ring
        _ ≤ ((-atyX : ℝ) / (p.dGamma : ℝ)) * ((xHi : ℝ) / (p.dX : ℝ)) := hm
        _ = (((-atyX) * xHi : ℤ) : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ)) := by push_cast; ring
    · have hrxNeg : ((-atyX : ℝ) / (p.dGamma : ℝ)) ≤ 0 := by
        have hlt : -atyX < 0 := (intLe_false_iff 0 (-atyX)).mp (Bool.eq_false_iff.mpr hrx)
        have hltR : (-atyX : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hlt)
        exact div_nonpos_of_nonpos_of_nonneg hltR (le_of_lt vp.hdGammaR)
      have hm := mul_le_mul_of_nonpos_left hxLo hrxNeg
      calc -((atyX : ℝ) / (p.dGamma : ℝ)) * xbar
          = ((-atyX : ℝ) / (p.dGamma : ℝ)) * xbar := by ring
        _ ≤ ((-atyX : ℝ) / (p.dGamma : ℝ)) * ((xLo : ℝ) / (p.dX : ℝ)) := hm
        _ = (((-atyX) * xLo : ℤ) : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ)) := by push_cast; ring
  -- Bound sBox term from below by ∑_l (dY * c_l - atySL/n) * s l
  have hsBound :
      (Int.ofNat dual.den : ℝ) * (if isU then uOf p.n s k.val else s k) -
        (∑ l : Fin p.nm, (rootSFold p.n l.val (Int.ofNat p.n) 0 dual.pairs : ℝ) / (p.n : ℝ) * s l) ≤
      (checkRootDual.sumS p isU k.val dual (Int.ofNat dual.den) (Int.ofNat p.n) p.nm 0 0 : ℝ) / (p.n : ℝ) := by
    rw [checkRootDual_sumS_eq, Int.cast_zero, zero_add, sum_div]
    have hObj : (if isU then uOf p.n s k.val else s k) =
        ∑ l : Fin p.nm,
          ((if isU then tInt p.n k.val l.val else (if l.val == k.val then Int.ofNat p.n else 0) : ℤ) : ℝ) /
            (p.n : ℝ) * s l := by
      cases isU
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpt : ∀ l : Fin p.nm,
            ((if l.val == k.val then Int.ofNat p.n else 0 : ℤ) : ℝ) / (p.n : ℝ) * s l =
              if l = k then s k else 0 := by
          intro l
          by_cases hlk : l = k
          · subst hlk
            have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
            simp [hn]
          · have hne : (l.val == k.val) = false := beq_false_of_ne (fun h => hlk (Fin.ext h))
            simp [hlk, hne]
        simp_rw [hpt]
        simp
      · simp only [↓reduceIte]
        rw [uOf_eq_sum_nm]
        refine sum_congr rfl fun l _ => ?_
        have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
        rw [vp.tInt_cast]
        field_simp [hn]
    rw [hObj, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun l _ => ?_
    simp only [zero_add]
    set cInt : ℤ := if isU then tInt p.n k.val l.val else (if l.val == k.val then Int.ofNat p.n else 0)
    set rl : ℤ := Int.ofNat dual.den * cInt - rootSFold p.n l.val (Int.ofNat p.n) 0 dual.pairs
    have hEq : (Int.ofNat dual.den : ℝ) * ((cInt : ℝ) / (p.n : ℝ) * s l) -
        (rootSFold p.n l.val (Int.ofNat p.n) 0 dual.pairs : ℝ) / (p.n : ℝ) * s l =
        ((rl : ℝ) / (p.n : ℝ)) * s l := by
      dsimp only [rl]; push_cast; ring
    rw [hEq]
    split_ifs with hpos
    · have hrlNN : 0 ≤ (rl : ℝ) / (p.n : ℝ) :=
        div_nonneg (by exact_mod_cast le_of_lt ((intLt_iff 0 rl).mp hpos)) (le_of_lt vp.hnR)
      calc ((rl : ℝ) / (p.n : ℝ)) * s l
          ≤ ((rl : ℝ) / (p.n : ℝ)) * 1 := mul_le_mul_of_nonneg_left (hc.hs_le_one l) hrlNN
        _ = (rl : ℝ) / (p.n : ℝ) := mul_one _
    · have hrlNP : (rl : ℝ) / (p.n : ℝ) ≤ 0 := by
        have hle : rl ≤ 0 := (intLt_false_iff 0 rl).mp (Bool.eq_false_iff.mpr hpos)
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) (le_of_lt vp.hnR)
      rw [zero_div]
      exact mul_nonpos_of_nonpos_of_nonneg hrlNP (hc.hs_nn l)
  -- Combine hConic, hxBound, hsBound, hDiv and cancel dY > 0
  have hFinal : (Int.ofNat dual.den : ℝ) * (if isU then uOf p.n s k.val else s k) ≤
      (Int.ofNat dual.den : ℝ) * ((claimedUb : ℝ) / (p.dS : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_left hFinal hdYPos

lemma verifyAndBuildRootBox_sound {p : CertParams} (vp : ValidParams p)
    {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar)
    {xLo xHi : ℤ} (hxLo : (xLo : ℝ) / (p.dX : ℝ) ≤ xbar) (hxHi : xbar ≤ (xHi : ℝ) / (p.dX : ℝ))
    (rootSHi : List ℤ) (rootSDuals : List SparseDual)
    (rootUHi : List ℤ) (rootUDuals : List SparseDual) (rootBox : List BoxEntry)
    (hOk : verifyAndBuildRootBox p (buildVoronoiVecs p qs) xLo xHi rootSHi rootSDuals rootUHi rootUDuals = some rootBox) :
    InBox p rootBox xLo xHi s xbar := by
  unfold verifyAndBuildRootBox at hOk
  split at hOk
  · cases hOk
  rename_i hLenBad
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hLenBad
  -- Prove invariant for `verifyAndBuildRootBox.go` by induction on lists
  suffices hGo : ∀ (k0 : ℕ) (shs : List ℤ) (sds : List SparseDual) (uhs : List ℤ)
      (uds : List SparseDual) (res : List BoxEntry)
      (hSum : k0 + shs.length = p.nm),
      shs.length = sds.length → shs.length = uhs.length → shs.length = uds.length →
      verifyAndBuildRootBox.go p (buildVoronoiVecs p qs) xLo xHi k0 shs sds uhs uds = some res →
      res.length = shs.length ∧
      ∀ (i : ℕ) (hi : i < shs.length),
        let kFin : Fin p.nm := ⟨k0 + i, by omega⟩
        let (sl, sh, ul, uh) := listGetD res i (0, 0, 0, 0)
        (sl : ℝ) / (p.dS : ℝ) ≤ s kFin ∧ s kFin ≤ (sh : ℝ) / (p.dS : ℝ) ∧
        (ul : ℝ) / (p.dS : ℝ) ≤ uOf p.n s kFin.val ∧ uOf p.n s kFin.val ≤ (uh : ℝ) / (p.dS : ℝ) by
    have h0 := hGo 0 rootSHi rootSDuals rootUHi rootUDuals rootBox
      (by omega) (by omega) (by omega) (by omega) hOk
    refine ⟨by rw [h0.1, hLenBad.1.1.1], hxLo, hxHi, fun k => ?_⟩
    simpa using h0.2 k.val (by omega)
  intro k0 shs
  induction shs generalizing k0 with
  | nil =>
    intro sds uhs uds res _ h1 h2 h3 hEq
    cases sds <;> cases uhs <;> cases uds <;> simp at h1 h2 h3
    simp only [verifyAndBuildRootBox.go, Option.some.injEq] at hEq
    subst hEq
    exact ⟨rfl, fun _ hi => by simp at hi⟩
  | cons sh shs' ih =>
    intro sds uhs uds res hSum h1 h2 h3 hEq
    cases sds with
    | nil => simp at h1
    | cons sd sds' =>
      cases uhs with
      | nil => simp at h2
      | cons uh uhs' =>
        cases uds with
        | nil => simp at h3
        | cons ud uds' =>
          simp only [verifyAndBuildRootBox.go] at hEq
          split at hEq
          · rename_i hDuals
            simp only [Bool.and_eq_true] at hDuals
            cases hRec : verifyAndBuildRootBox.go p (buildVoronoiVecs p qs) xLo xHi (k0 + 1) shs' sds' uhs' uds' with
            | none => rw [hRec] at hEq; cases hEq
            | some rest =>
              rw [hRec] at hEq
              simp only [Option.some.injEq] at hEq
              subst hEq
              have hSub := ih (k0 + 1) sds' uhs' uds' rest (by simp at hSum; omega)
                (by simpa using h1) (by simpa using h2) (by simpa using h3) hRec
              refine ⟨by simp [hSub.1], fun i hi => ?_⟩
              cases i with
              | zero =>
                let kFin : Fin p.nm := ⟨k0 + 0, by simp at hSum; omega⟩
                have hS := checkRootDual_sound vp hc hxLo hxHi false kFin sh sd hDuals.1
                have hU := checkRootDual_sound vp hc hxLo hxHi true kFin uh ud hDuals.2
                simp only [Bool.false_eq_true, ↓reduceIte] at hS
                simp only [↓reduceIte] at hU
                simp only [listGetD, Int.cast_zero, zero_div]
                exact ⟨hc.hs_nn kFin, hS, hc.hu_nn vp kFin.val, hU⟩
              | succ i' =>
                have hNext := hSub.2 i' (by simpa using hi)
                have hIdx : k0 + 1 + i' = k0 + (i' + 1) := by omega
                simp only [listGetD]
                simpa only [hIdx] using hNext
          · cases hEq

-- ============================================================================
-- Section 5: Atomic FBBT & Box Emptiness Soundness
-- ============================================================================

private lemma sumTIntRow_go_eq (n j : ℕ) (useHi : Bool) (skipOpt : Option ℕ)
    (l0 : ℕ) (b : List BoxEntry) (acc : ℤ) :
    (sumTIntRow.go n j useHi skipOpt l0 b acc : ℝ) =
      (acc : ℝ) + ∑ i : Fin b.length,
        let col := l0 + i.val
        let e := listGetD b i.val (0, 0, 0, 0)
        if skipOpt == some col then 0
        else (tInt n j col : ℝ) * (if useHi then (e.2.1 : ℝ) else (e.1 : ℝ)) := by
  induction b generalizing l0 acc with
  | nil => simp [sumTIntRow.go]
  | cons e rest ih =>
    rcases e with ⟨sl, sh, ul, uh⟩
    simp only [sumTIntRow.go, List.length_cons]
    rw [ih (l0 + 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, listGetD]
    have hcongr : ∀ i : Fin rest.length, l0 + 1 + i.val = l0 + (i.val + 1) := fun i => by omega
    simp_rw [hcongr]
    split_ifs <;> push_cast <;> ring

private lemma sumSLoExcept_go_eq (k l0 : ℕ) (b : List BoxEntry) (acc : ℤ) :
    (sumSLoExcept.go k l0 b acc : ℝ) =
      (acc : ℝ) + ∑ i : Fin b.length,
        let col := l0 + i.val
        let e := listGetD b i.val (0, 0, 0, 0)
        if col == k then 0 else (e.1 : ℝ) := by
  induction b generalizing l0 acc with
  | nil => simp [sumSLoExcept.go]
  | cons e rest ih =>
    rcases e with ⟨sl, sh, ul, uh⟩
    simp only [sumSLoExcept.go, List.length_cons]
    rw [ih (l0 + 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, listGetD]
    have hcongr : ∀ i : Fin rest.length, l0 + 1 + i.val = l0 + (i.val + 1) := fun i => by omega
    simp_rw [hcongr]
    split_ifs <;> push_cast <;> ring

private lemma sumTIntRow_eq {p : CertParams} (vp : ValidParams p) (j : ℕ) (box : List BoxEntry)
    (hLen : box.length = p.nm) (useHi : Bool) (skipOpt : Option ℕ) :
    (sumTIntRow p.n j box useHi skipOpt : ℝ) =
      ∑ l : Fin p.nm,
        let e := listGetD box l.val (0, 0, 0, 0)
        if skipOpt == some l.val then 0
        else (p.n : ℝ) * tReal p.n j l.val * (if useHi then (e.2.1 : ℝ) else (e.1 : ℝ)) := by
  unfold sumTIntRow
  rw [sumTIntRow_go_eq, Int.cast_zero, zero_add]
  refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun l _ => ⟨⟨l.val, by omega⟩, mem_univ _, Fin.ext rfl⟩) fun i _ => ?_
  simp only [zero_add]
  by_cases hskip : (skipOpt == some i.val) = true
  · simp [hskip]
  · simp [hskip, vp.tInt_cast]

private lemma sumSLoExcept_eq {p : CertParams} (box : List BoxEntry) (hLen : box.length = p.nm) (k : ℕ) :
    (sumSLoExcept box k : ℝ) =
      ∑ l : Fin p.nm,
        if l.val == k then 0 else ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ) := by
  unfold sumSLoExcept
  rw [sumSLoExcept_go_eq, Int.cast_zero, zero_add]
  refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun l _ => ⟨⟨l.val, by omega⟩, mem_univ _, Fin.ext rfl⟩) fun i _ => ?_
  simp only [zero_add]

lemma applyAtomicUpdate_sound {p : CertParams} (vp : ValidParams p)
    {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar)
    {box box' : List BoxEntry} {xLo xHi : ℤ} (hb : InBox p box xLo xHi s xbar)
    (upd : AtomicUpdate)
    (hOk : applyAtomicUpdate p (buildVoronoiVecs p qs) xLo xHi box upd = some box') :
    InBox p box' xLo xHi s xbar := by
  have hdSPos := vp.hdSR
  have hnPos := vp.hnR
  cases upd with
  | uhV j val =>
    unfold applyAtomicUpdate at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    rename_i hjBad
    set bg := listGetD (buildVoronoiVecs p qs) j (0, 0)
    set gMin := if intLe 0 bg.2 then 2 * Int.ofNat p.m * Int.ofNat p.n * bg.2 * xLo
                else 2 * Int.ofNat p.m * Int.ofNat p.n * bg.2 * xHi
    have hOk' : (if intLt (val * p.dBeta * Int.ofNat p.dX) (Int.ofNat p.dS * (bg.1 * Int.ofNat p.dX - gMin)) = true
        then none
        else some (if intLt val (listGetD box j (0, 0, 0, 0)).2.2.2 = true
          then listSet box j ((listGetD box j (0, 0, 0, 0)).1, (listGetD box j (0, 0, 0, 0)).2.1,
                              (listGetD box j (0, 0, 0, 0)).2.2.1, val)
          else box)) = some box' := hOk
    split at hOk'
    · cases hOk'
    rename_i hTightBad
    simp only [Option.some.injEq] at hOk'
    subst hOk'
    have hjLt : j < p.nm := by
      have := Bool.eq_false_iff.mpr hjBad
      rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
    let jFin : Fin p.nm := ⟨j, hjLt⟩
    have hVor := hc.hvor jFin
    have hInt : Int.ofNat p.dS * (bg.1 * Int.ofNat p.dX - gMin) ≤
        val * p.dBeta * Int.ofNat p.dX :=
      (intLt_false_iff _ _).mp (Bool.eq_false_iff.mpr hTightBad)
    have hIntR : (p.dS : ℝ) * ((bg.1 : ℝ) * (p.dX : ℝ) - (gMin : ℝ)) ≤
        (val : ℝ) * (p.dBeta : ℝ) * (p.dX : ℝ) := by exact_mod_cast hInt
    have hgx : (gMin : ℝ) / ((p.dBeta : ℝ) * (p.dX : ℝ)) ≤
        ((bg.2 : ℝ) / (p.dGamma : ℝ)) * xbar := by
      dsimp only [gMin]
      by_cases hg : intLe 0 bg.2 = true
      · simp only [hg, ↓reduceIte]
        have hgNN : (0 : ℝ) ≤ (bg.2 : ℝ) / (p.dGamma : ℝ) :=
          div_nonneg (by exact_mod_cast (intLe_iff 0 bg.2).mp hg) (le_of_lt vp.hdGammaR)
        have hmul := mul_le_mul_of_nonneg_left hb.hxLo hgNN
        have hEq : ((2 * Int.ofNat p.m * Int.ofNat p.n * bg.2 * xLo : ℤ) : ℝ) /
            ((p.dBeta : ℝ) * (p.dX : ℝ)) =
            ((bg.2 : ℝ) / (p.dGamma : ℝ)) * ((xLo : ℝ) / (p.dX : ℝ)) := by
          have hdG : (p.dGamma : ℝ) ≠ 0 := ne_of_gt vp.hdGammaR
          have hdX : (p.dX : ℝ) ≠ 0 := ne_of_gt vp.hdXR
          have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
          have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
          simp only [intOfNat_eq_natCast]; push_cast; rw [ValidParams.dBeta_eq_dGamma]; field_simp [hdG, hdX, hm, hn]
        linarith
      · have hgf : intLe 0 bg.2 = false := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]
        have hgNP : (bg.2 : ℝ) / (p.dGamma : ℝ) ≤ 0 := by
          have hlt : bg.2 < 0 := (intLe_false_iff 0 bg.2).mp hgf
          exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hlt) (le_of_lt vp.hdGammaR)
        have hmul := mul_le_mul_of_nonpos_left hb.hxHi hgNP
        have hEq : ((2 * Int.ofNat p.m * Int.ofNat p.n * bg.2 * xHi : ℤ) : ℝ) /
            ((p.dBeta : ℝ) * (p.dX : ℝ)) =
            ((bg.2 : ℝ) / (p.dGamma : ℝ)) * ((xHi : ℝ) / (p.dX : ℝ)) := by
          have hdG : (p.dGamma : ℝ) ≠ 0 := ne_of_gt vp.hdGammaR
          have hdX : (p.dX : ℝ) ≠ 0 := ne_of_gt vp.hdXR
          have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
          have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
          simp only [intOfNat_eq_natCast]; push_cast; rw [ValidParams.dBeta_eq_dGamma]; field_simp [hdG, hdX, hm, hn]
        linarith
    have hValBound : (bg.1 : ℝ) / (p.dBeta : ℝ) -
        (gMin : ℝ) / ((p.dBeta : ℝ) * (p.dX : ℝ)) ≤ (val : ℝ) / (p.dS : ℝ) := by
      have hDen : (0 : ℝ) < (p.dS : ℝ) * (p.dBeta : ℝ) * (p.dX : ℝ) :=
        mul_pos (mul_pos vp.hdSR vp.hdBetaR) vp.hdXR
      rw [← mul_le_mul_iff_left₀ hDen]
      have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
      have hdB : (p.dBeta : ℝ) ≠ 0 := ne_of_gt vp.hdBetaR
      have hdX : (p.dX : ℝ) ≠ 0 := ne_of_gt vp.hdXR
      have h1 : ((bg.1 : ℝ) / (p.dBeta : ℝ) -
          (gMin : ℝ) / ((p.dBeta : ℝ) * (p.dX : ℝ))) * ((p.dS : ℝ) * (p.dBeta : ℝ) * (p.dX : ℝ)) =
          (p.dS : ℝ) * ((bg.1 : ℝ) * (p.dX : ℝ) - (gMin : ℝ)) := by
        field_simp [hdB, hdX]
      have h2 : (val : ℝ) / (p.dS : ℝ) * ((p.dS : ℝ) * (p.dBeta : ℝ) * (p.dX : ℝ)) =
          (val : ℝ) * (p.dBeta : ℝ) * (p.dX : ℝ) := by
        field_simp [hdS]
      linarith
    have huLeVal : uOf p.n s j ≤ (val : ℝ) / (p.dS : ℝ) := by linarith
    split
    · refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun k => ?_⟩
      by_cases hkj : k.val = j
      · rw [hkj, listGetD_listSet_eq box j (by rw [hb.hLen]; exact hjLt)]
        have hk0 := hb.hCoord k
        rw [hkj] at hk0
        exact ⟨hk0.1, hk0.2.1, hk0.2.2.1, huLeVal⟩
      · rw [listGetD_listSet_ne box j k.val hkj]
        exact hb.hCoord k
    · exact hb
  | ulM j val =>
    unfold applyAtomicUpdate at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    split at hOk
    · cases hOk
    rename_i hjBad hTightBad
    simp only [Option.some.injEq] at hOk
    subst hOk
    have hjLt : j < p.nm := by
      have := Bool.eq_false_iff.mpr hjBad
      rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
    have hInt : Int.ofNat p.n * val ≤ sumTIntRow p.n j box false none :=
      (intLt_false_iff _ _).mp (Bool.eq_false_iff.mpr hTightBad)
    have hIntR : (p.n : ℝ) * (val : ℝ) ≤ (sumTIntRow p.n j box false none : ℝ) := by
      exact_mod_cast hInt
    rw [sumTIntRow_eq vp j box hb.hLen false none] at hIntR
    have huGeVal : (val : ℝ) / (p.dS : ℝ) ≤ uOf p.n s j := by
      have h1 : (val : ℝ) / (p.dS : ℝ) ≤
          ∑ l : Fin p.nm, tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ) / (p.dS : ℝ) := by
        have hDen : (0 : ℝ) < (p.n : ℝ) * (p.dS : ℝ) := mul_pos vp.hnR vp.hdSR
        rw [← mul_le_mul_iff_left₀ hDen]
        have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
        have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
        have hL : (val : ℝ) / (p.dS : ℝ) * ((p.n : ℝ) * (p.dS : ℝ)) = (p.n : ℝ) * (val : ℝ) := by
          field_simp [hdS]
        have hR : (∑ l : Fin p.nm, tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ) / (p.dS : ℝ)) *
            ((p.n : ℝ) * (p.dS : ℝ)) =
            ∑ l : Fin p.nm, (if (none : Option ℕ) == some l.val then (0 : ℝ)
              else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ)) := by
          rw [sum_mul]
          refine sum_congr rfl fun l _ => ?_
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
          field_simp [hdS]
        simp only [Bool.false_eq_true, ↓reduceIte] at hIntR
        linarith
      refine le_trans h1 ?_
      rw [uOf_eq_sum_nm]
      refine sum_le_sum fun l _ => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hb.hCoord l).1 (vp.tReal_nonneg j l.val)
    split
    · refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun k => ?_⟩
      by_cases hkj : k.val = j
      · rw [hkj, listGetD_listSet_eq box j (by rw [hb.hLen]; exact hjLt)]
        have hk0 := hb.hCoord k
        rw [hkj] at hk0
        exact ⟨hk0.1, hk0.2.1, huGeVal, hk0.2.2.2⟩
      · rw [listGetD_listSet_ne box j k.val hkj]
        exact hb.hCoord k
    · exact hb
  | uhM j val =>
    unfold applyAtomicUpdate at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    split at hOk
    · cases hOk
    rename_i hjBad hTightBad
    simp only [Option.some.injEq] at hOk
    subst hOk
    have hjLt : j < p.nm := by
      have := Bool.eq_false_iff.mpr hjBad
      rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
    have hInt : sumTIntRow p.n j box true none ≤ Int.ofNat p.n * val :=
      (intLt_false_iff _ _).mp (Bool.eq_false_iff.mpr hTightBad)
    have hIntR : (sumTIntRow p.n j box true none : ℝ) ≤ (p.n : ℝ) * (val : ℝ) := by
      exact_mod_cast hInt
    rw [sumTIntRow_eq vp j box hb.hLen true none] at hIntR
    have huLeVal : uOf p.n s j ≤ (val : ℝ) / (p.dS : ℝ) := by
      have h1 : uOf p.n s j ≤
          ∑ l : Fin p.nm, tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).2.1 : ℝ) / (p.dS : ℝ) := by
        rw [uOf_eq_sum_nm]
        refine sum_le_sum fun l _ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hb.hCoord l).2.1 (vp.tReal_nonneg j l.val)
      refine le_trans h1 ?_
      have hDen : (0 : ℝ) < (p.n : ℝ) * (p.dS : ℝ) := mul_pos vp.hnR vp.hdSR
      rw [← mul_le_mul_iff_left₀ hDen]
      have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
      have hL : (∑ l : Fin p.nm, tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).2.1 : ℝ) / (p.dS : ℝ)) *
          ((p.n : ℝ) * (p.dS : ℝ)) =
          ∑ l : Fin p.nm, (if (none : Option ℕ) == some l.val then (0 : ℝ)
            else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).2.1 : ℝ)) := by
        rw [sum_mul]
        refine sum_congr rfl fun l _ => ?_
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
        field_simp [hdS]
      have hR : (val : ℝ) / (p.dS : ℝ) * ((p.n : ℝ) * (p.dS : ℝ)) = (p.n : ℝ) * (val : ℝ) := by
        field_simp [hdS]
      simp only [↓reduceIte] at hIntR
      linarith
    split
    · refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun k => ?_⟩
      by_cases hkj : k.val = j
      · rw [hkj, listGetD_listSet_eq box j (by rw [hb.hLen]; exact hjLt)]
        have hk0 := hb.hCoord k
        rw [hkj] at hk0
        exact ⟨hk0.1, hk0.2.1, hk0.2.2.1, huLeVal⟩
      · rw [listGetD_listSet_ne box j k.val hkj]
        exact hb.hCoord k
    · exact hb
  | shS k val =>
    unfold applyAtomicUpdate at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    split at hOk
    · cases hOk
    rename_i hkBad hTightBad
    simp only [Option.some.injEq] at hOk
    subst hOk
    have hkLt : k < p.nm := by
      have := Bool.eq_false_iff.mpr hkBad
      rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
    let kFin : Fin p.nm := ⟨k, hkLt⟩
    have hInt : Int.ofNat p.dS - sumSLoExcept box k ≤ val :=
      (intLt_false_iff _ _).mp (Bool.eq_false_iff.mpr hTightBad)
    have hIntR : (p.dS : ℝ) - (sumSLoExcept box k : ℝ) ≤ (val : ℝ) := by exact_mod_cast hInt
    rw [sumSLoExcept_eq box hb.hLen k] at hIntR
    have hsLeVal : s kFin ≤ (val : ℝ) / (p.dS : ℝ) := by
      have hSumSplit : s kFin + ∑ l : Fin p.nm, (if l.val == k then 0 else s l) = ∑ l : Fin p.nm, s l := by
        conv_rhs => rw [← Finset.add_sum_erase _ _ (mem_univ kFin)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (mem_univ kFin)]
        have hk0 : (if kFin.val == k then (0 : ℝ) else s kFin) = 0 := by simp [kFin]
        rw [hk0, zero_add]
        refine sum_congr rfl fun l hl => ?_
        have hne : (l.val == k) = false := beq_false_of_ne (fun h => (mem_erase.mp hl).1 (Fin.ext h))
        simp [hne]
      have hLoSum : (∑ l : Fin p.nm, (if l.val == k then (0 : ℝ)
          else ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ))) / (p.dS : ℝ) ≤
          ∑ l : Fin p.nm, (if l.val == k then 0 else s l) := by
        rw [sum_div]
        refine sum_le_sum fun l _ => ?_
        split_ifs
        · simp
        · exact (hb.hCoord l).1
      have hDiv : 1 - (∑ l : Fin p.nm, (if l.val == k then (0 : ℝ)
          else ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ))) / (p.dS : ℝ) ≤ (val : ℝ) / (p.dS : ℝ) := by
        have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
        rw [← mul_le_mul_iff_left₀ vp.hdSR]
        have h1 : (1 - (∑ l : Fin p.nm, (if l.val == k then (0 : ℝ)
            else ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ))) / (p.dS : ℝ)) * (p.dS : ℝ) =
            (p.dS : ℝ) - ∑ l : Fin p.nm, (if l.val == k then (0 : ℝ)
              else ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ)) := by field_simp [hdS]
        have h2 : (val : ℝ) / (p.dS : ℝ) * (p.dS : ℝ) = (val : ℝ) := div_mul_cancel₀ _ hdS
        linarith
      linarith [hc.hs_sum]
    split
    · refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun l => ?_⟩
      by_cases hlk : l.val = k
      · have hlEq : l = kFin := Fin.ext hlk
        subst hlEq
        rw [listGetD_listSet_eq box k (by rw [hb.hLen]; exact hkLt)]
        have hk0 := hb.hCoord kFin
        exact ⟨hk0.1, hsLeVal, hk0.2.2.1, hk0.2.2.2⟩
      · rw [listGetD_listSet_ne box k l.val hlk]
        exact hb.hCoord l
    · exact hb
  | shM k j val =>
    unfold applyAtomicUpdate at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    split at hOk
    · cases hOk
    rename_i hkjBad hTightBad
    simp only [Option.some.injEq] at hOk
    subst hOk
    simp only [Bool.or_eq_true, not_or] at hkjBad
    have hkLt : k < p.nm := by
      have := Bool.eq_false_iff.mpr hkjBad.1
      rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
    have hjLt : j < p.nm := by
      have := Bool.eq_false_iff.mpr hkjBad.2
      rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
    let kFin : Fin p.nm := ⟨k, hkLt⟩
    let jFin : Fin p.nm := ⟨j, hjLt⟩
    have hInt : Int.ofNat p.n * (listGetD box j (0, 0, 0, 0)).2.2.2 -
        sumTIntRow p.n j box false (some k) ≤ tInt p.n j k * val :=
      (intLt_false_iff _ _).mp (Bool.eq_false_iff.mpr hTightBad)
    have hIntR : (p.n : ℝ) * ((listGetD box j (0, 0, 0, 0)).2.2.2 : ℝ) -
        (sumTIntRow p.n j box false (some k) : ℝ) ≤ (tInt p.n j k : ℝ) * (val : ℝ) := by
      exact_mod_cast hInt
    rw [sumTIntRow_eq vp j box hb.hLen false (some k), vp.tInt_cast] at hIntR
    have htPos : 0 < tReal p.n j k := by
      unfold tReal
      refine div_pos ?_ vp.hnR
      have hnm : p.nm = p.n - 1 := rfl
      have h1 : 0 < min (j + 1) (k + 1) := by omega
      have h2 : 0 < p.n - max (j + 1) (k + 1) := by omega
      exact Nat.cast_pos.mpr (Nat.mul_pos h1 h2)
    have hsLeVal : s kFin ≤ (val : ℝ) / (p.dS : ℝ) := by
      have hUsplit : tReal p.n j k * s kFin +
          ∑ l : Fin p.nm, (if some k == some l.val then 0 else tReal p.n j l.val * s l) =
          uOf p.n s j := by
        rw [uOf_eq_sum_nm]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (mem_univ kFin)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (mem_univ kFin)]
        have hk0 : (if some k == some kFin.val then (0 : ℝ) else tReal p.n j kFin.val * s kFin) = 0 := by
          simp [kFin]
        rw [hk0, zero_add]
        refine sum_congr rfl fun l hl => ?_
        have hne : (some k == some l.val) = false :=
          beq_false_of_ne (fun h => (mem_erase.mp hl).1 (Fin.ext (Option.some.inj h).symm))
        simp [hne]
      have hLoSum : (∑ l : Fin p.nm, (if some k == some l.val then (0 : ℝ)
          else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ))) /
          ((p.n : ℝ) * (p.dS : ℝ)) ≤
          ∑ l : Fin p.nm, (if some k == some l.val then 0 else tReal p.n j l.val * s l) := by
        rw [sum_div]
        refine sum_le_sum fun l _ => ?_
        split_ifs
        · simp
        · have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
          have hEq : (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) =
              tReal p.n j l.val * (((listGetD box l.val (0, 0, 0, 0)).1 : ℝ) / (p.dS : ℝ)) := by
            field_simp [hn]
          rw [hEq]
          exact mul_le_mul_of_nonneg_left (hb.hCoord l).1 (vp.tReal_nonneg j l.val)
      have hUhi := (hb.hCoord jFin).2.2.2
      have hDiv : ((listGetD box j (0, 0, 0, 0)).2.2.2 : ℝ) / (p.dS : ℝ) -
          (∑ l : Fin p.nm, (if some k == some l.val then (0 : ℝ)
            else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ))) /
            ((p.n : ℝ) * (p.dS : ℝ)) ≤ tReal p.n j k * ((val : ℝ) / (p.dS : ℝ)) := by
        have hDen : (0 : ℝ) < (p.n : ℝ) * (p.dS : ℝ) := mul_pos vp.hnR vp.hdSR
        rw [← mul_le_mul_iff_left₀ hDen]
        have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
        have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
        have h1 : (((listGetD box j (0, 0, 0, 0)).2.2.2 : ℝ) / (p.dS : ℝ) -
            (∑ l : Fin p.nm, (if some k == some l.val then (0 : ℝ)
              else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ))) /
              ((p.n : ℝ) * (p.dS : ℝ))) * ((p.n : ℝ) * (p.dS : ℝ)) =
            (p.n : ℝ) * ((listGetD box j (0, 0, 0, 0)).2.2.2 : ℝ) -
              ∑ l : Fin p.nm, (if some k == some l.val then (0 : ℝ)
                else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).1 : ℝ)) := by
          field_simp [hn, hdS]
        have h2 : tReal p.n j k * ((val : ℝ) / (p.dS : ℝ)) * ((p.n : ℝ) * (p.dS : ℝ)) =
            (p.n : ℝ) * tReal p.n j k * (val : ℝ) := by
          field_simp [hdS]
        simp only [Bool.false_eq_true, ↓reduceIte] at hIntR
        linarith
      have hMul : tReal p.n j k * s kFin ≤ tReal p.n j k * ((val : ℝ) / (p.dS : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_left hMul htPos
    split
    · refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun l => ?_⟩
      by_cases hlk : l.val = k
      · have hlEq : l = kFin := Fin.ext hlk
        subst hlEq
        rw [listGetD_listSet_eq box k (by rw [hb.hLen]; exact hkLt)]
        have hk0 := hb.hCoord kFin
        exact ⟨hk0.1, hsLeVal, hk0.2.2.1, hk0.2.2.2⟩
      · rw [listGetD_listSet_ne box k l.val hlk]
        exact hb.hCoord l
    · exact hb
  | slM k j val =>
    unfold applyAtomicUpdate at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    split at hOk
    · cases hOk
    rename_i hkjBad hTightBad
    simp only [Option.some.injEq] at hOk
    subst hOk
    simp only [Bool.or_eq_true, not_or] at hkjBad
    have hkLt : k < p.nm := by
      have := Bool.eq_false_iff.mpr hkjBad.1
      rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
    have hjLt : j < p.nm := by
      have := Bool.eq_false_iff.mpr hkjBad.2
      rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
    let kFin : Fin p.nm := ⟨k, hkLt⟩
    let jFin : Fin p.nm := ⟨j, hjLt⟩
    have hInt : tInt p.n j k * val ≤
        Int.ofNat p.n * (listGetD box j (0, 0, 0, 0)).2.2.1 -
          sumTIntRow p.n j box true (some k) :=
      (intLt_false_iff _ _).mp (Bool.eq_false_iff.mpr hTightBad)
    have hIntR : (tInt p.n j k : ℝ) * (val : ℝ) ≤
        (p.n : ℝ) * ((listGetD box j (0, 0, 0, 0)).2.2.1 : ℝ) -
          (sumTIntRow p.n j box true (some k) : ℝ) := by
      exact_mod_cast hInt
    rw [sumTIntRow_eq vp j box hb.hLen true (some k), vp.tInt_cast] at hIntR
    have htPos : 0 < tReal p.n j k := by
      unfold tReal
      refine div_pos ?_ vp.hnR
      have hnm : p.nm = p.n - 1 := rfl
      have h1 : 0 < min (j + 1) (k + 1) := by omega
      have h2 : 0 < p.n - max (j + 1) (k + 1) := by omega
      exact Nat.cast_pos.mpr (Nat.mul_pos h1 h2)
    have hsGeVal : (val : ℝ) / (p.dS : ℝ) ≤ s kFin := by
      have hUsplit : tReal p.n j k * s kFin +
          ∑ l : Fin p.nm, (if some k == some l.val then 0 else tReal p.n j l.val * s l) =
          uOf p.n s j := by
        rw [uOf_eq_sum_nm]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (mem_univ kFin)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (mem_univ kFin)]
        have hk0 : (if some k == some kFin.val then (0 : ℝ) else tReal p.n j kFin.val * s kFin) = 0 := by
          simp [kFin]
        rw [hk0, zero_add]
        refine sum_congr rfl fun l hl => ?_
        have hne : (some k == some l.val) = false :=
          beq_false_of_ne (fun h => (mem_erase.mp hl).1 (Fin.ext (Option.some.inj h).symm))
        simp [hne]
      have hHiSum : ∑ l : Fin p.nm, (if some k == some l.val then 0 else tReal p.n j l.val * s l) ≤
          (∑ l : Fin p.nm, (if some k == some l.val then (0 : ℝ)
            else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).2.1 : ℝ))) /
            ((p.n : ℝ) * (p.dS : ℝ)) := by
        rw [sum_div]
        refine sum_le_sum fun l _ => ?_
        split_ifs
        · simp
        · have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
          have hEq : (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).2.1 : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) =
              tReal p.n j l.val * (((listGetD box l.val (0, 0, 0, 0)).2.1 : ℝ) / (p.dS : ℝ)) := by
            field_simp [hn]
          rw [hEq]
          exact mul_le_mul_of_nonneg_left (hb.hCoord l).2.1 (vp.tReal_nonneg j l.val)
      have hUlo := (hb.hCoord jFin).2.2.1
      have hDiv : tReal p.n j k * ((val : ℝ) / (p.dS : ℝ)) ≤
          ((listGetD box j (0, 0, 0, 0)).2.2.1 : ℝ) / (p.dS : ℝ) -
          (∑ l : Fin p.nm, (if some k == some l.val then (0 : ℝ)
            else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).2.1 : ℝ))) /
            ((p.n : ℝ) * (p.dS : ℝ)) := by
        have hDen : (0 : ℝ) < (p.n : ℝ) * (p.dS : ℝ) := mul_pos vp.hnR vp.hdSR
        rw [← mul_le_mul_iff_left₀ hDen]
        have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
        have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
        have h1 : (((listGetD box j (0, 0, 0, 0)).2.2.1 : ℝ) / (p.dS : ℝ) -
            (∑ l : Fin p.nm, (if some k == some l.val then (0 : ℝ)
              else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).2.1 : ℝ))) /
              ((p.n : ℝ) * (p.dS : ℝ))) * ((p.n : ℝ) * (p.dS : ℝ)) =
            (p.n : ℝ) * ((listGetD box j (0, 0, 0, 0)).2.2.1 : ℝ) -
              ∑ l : Fin p.nm, (if some k == some l.val then (0 : ℝ)
                else (p.n : ℝ) * tReal p.n j l.val * ((listGetD box l.val (0, 0, 0, 0)).2.1 : ℝ)) := by
          field_simp [hn, hdS]
        have h2 : tReal p.n j k * ((val : ℝ) / (p.dS : ℝ)) * ((p.n : ℝ) * (p.dS : ℝ)) =
            (p.n : ℝ) * tReal p.n j k * (val : ℝ) := by
          field_simp [hdS]
        simp only [↓reduceIte] at hIntR
        linarith
      have hMul : tReal p.n j k * ((val : ℝ) / (p.dS : ℝ)) ≤ tReal p.n j k * s kFin := by
        linarith
      exact le_of_mul_le_mul_left hMul htPos
    split
    · refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun l => ?_⟩
      by_cases hlk : l.val = k
      · have hlEq : l = kFin := Fin.ext hlk
        subst hlEq
        rw [listGetD_listSet_eq box k (by rw [hb.hLen]; exact hkLt)]
        have hk0 := hb.hCoord kFin
        exact ⟨hsGeVal, hk0.2.1, hk0.2.2.1, hk0.2.2.2⟩
      · rw [listGetD_listSet_ne box k l.val hlk]
        exact hb.hCoord l
    · exact hb

lemma applyAtomicUpdates_sound {p : CertParams} (vp : ValidParams p)
    {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar)
    {box box' : List BoxEntry} {xLo xHi : ℤ} (hb : InBox p box xLo xHi s xbar)
    (upds : List AtomicUpdate)
    (hOk : applyAtomicUpdates p (buildVoronoiVecs p qs) xLo xHi box upds = some box') :
    InBox p box' xLo xHi s xbar := by
  induction upds generalizing box with
  | nil =>
    simp only [applyAtomicUpdates, Option.some.injEq] at hOk
    subst hOk; exact hb
  | cons u us ih =>
    simp only [applyAtomicUpdates] at hOk
    cases h1 : applyAtomicUpdate p (buildVoronoiVecs p qs) xLo xHi box u with
    | none => rw [h1] at hOk; cases hOk
    | some b1 =>
      rw [h1] at hOk
      exact ih (applyAtomicUpdate_sound vp hc hb u h1) hOk

lemma isBoxEmpty_sound {p : CertParams} (vp : ValidParams p)
    {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar)
    {box : List BoxEntry} {xLo xHi : ℤ} (hb : InBox p box xLo xHi s xbar)
    (hEmp : isBoxEmpty p box xLo xHi = true) : False := by
  unfold isBoxEmpty at hEmp
  split_ifs at hEmp with hx
  · have hlt : xHi < xLo := (intLt_iff xHi xLo).mp hx
    have hltR : (xHi : ℝ) / (p.dX : ℝ) < (xLo : ℝ) / (p.dX : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) vp.hdXR
    linarith [hb.hxLo, hb.hxHi]
  · -- Prove by induction on `b` that `isBoxEmpty.go p b acc = true` contradicts coordinate bounds or ∑ s ≤ 1
    suffices hGo : ∀ (k0 : ℕ) (b : List BoxEntry) (acc : ℤ)
        (hSum : k0 + b.length = p.nm),
        (∀ (i : ℕ) (hi : i < b.length),
          let kFin : Fin p.nm := ⟨k0 + i, by omega⟩
          let (sl, sh, ul, uh) := listGetD b i (0, 0, 0, 0)
          (sl : ℝ) / (p.dS : ℝ) ≤ s kFin ∧ s kFin ≤ (sh : ℝ) / (p.dS : ℝ) ∧
          (ul : ℝ) / (p.dS : ℝ) ≤ uOf p.n s kFin.val ∧ uOf p.n s kFin.val ≤ (uh : ℝ) / (p.dS : ℝ)) →
        (acc : ℝ) / (p.dS : ℝ) ≤ ∑ k : Fin p.nm, (if k.val < k0 then s k else 0) →
        isBoxEmpty.go p b acc = true → False by
      refine hGo 0 box 0 (by rw [zero_add, hb.hLen]) (fun i hi => ?_) (by simp) hEmp
      simpa using hb.hCoord ⟨i, by rw [← hb.hLen]; exact hi⟩
    intro k0 b
    induction b generalizing k0 with
    | nil =>
      intro acc hSum _ hAcc hGo
      simp only [isBoxEmpty.go, intLt_iff] at hGo
      have hk0 : k0 = p.nm := by simp at hSum; omega
      have hgtR : (1 : ℝ) < (acc : ℝ) / (p.dS : ℝ) := by
        rw [one_lt_div vp.hdSR]
        exact_mod_cast hGo
      have hAll : (∑ k : Fin p.nm, if k.val < k0 then s k else 0) = ∑ k : Fin p.nm, s k := by
        refine sum_congr rfl fun k _ => ?_
        have : k.val < k0 := by omega
        simp [this]
      rw [hAll] at hAcc
      linarith [hc.hs_sum]
    | cons e rest ih =>
      intro acc hSum hBnd hAcc hGo
      rcases e with ⟨sl, sh, ul, uh⟩
      simp only [isBoxEmpty.go] at hGo
      have h0 := hBnd 0 (by simp)
      simp only [listGetD, add_zero] at h0
      split_ifs at hGo with hInv
      · simp only [Bool.or_eq_true, intLt_iff] at hInv
        rcases hInv with hS | hU
        · have hlt : (sh : ℝ) / (p.dS : ℝ) < (sl : ℝ) / (p.dS : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hS) vp.hdSR
          linarith [h0.1, h0.2.1]
        · have hlt : (uh : ℝ) / (p.dS : ℝ) < (ul : ℝ) / (p.dS : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hU) vp.hdSR
          linarith [h0.2.2.1, h0.2.2.2]
      · refine ih (k0 + 1) (acc + sl) (by simp at hSum; omega) (fun i hi => ?_) ?_ hGo
        · have hNext := hBnd (i + 1) (by simpa using hi)
          have hIdx : k0 + 1 + i = k0 + (i + 1) := by omega
          simpa only [listGetD, hIdx] using hNext
        · let k0Fin : Fin p.nm := ⟨k0, by simp at hSum; omega⟩
          have hSumStep :
              (∑ k : Fin p.nm, if k.val < k0 + 1 then s k else 0) =
                (∑ k : Fin p.nm, if k.val < k0 then s k else 0) + s k0Fin := by
            rw [← Finset.add_sum_erase _ _ (mem_univ k0Fin)]
            rw [← Finset.add_sum_erase Finset.univ (fun k : Fin p.nm => if k.val < k0 then s k else 0) (mem_univ k0Fin)]
            have ha : (if k0Fin.val < k0 + 1 then s k0Fin else 0) = s k0Fin := by simp [k0Fin]
            have hb0 : (if k0Fin.val < k0 then s k0Fin else 0) = 0 := by simp [k0Fin]
            rw [ha, hb0, zero_add, add_comm]
            congr 1
            refine sum_congr rfl fun k hk => ?_
            have hne : k.val ≠ k0 := fun h => (mem_erase.mp hk).1 (Fin.ext h)
            have hiff : k.val < k0 + 1 ↔ k.val < k0 := by omega
            simp [hiff]
          rw [hSumStep]
          push_cast
          rw [add_div]
          linarith [h0.1]

-- ============================================================================
-- Section 6: Leaf Weak LP Duality & Farkas Infeasibility Soundness
-- ============================================================================

private lemma sumTTerms_shift (n l : ℕ) (xs : List (ℕ × ℤ)) (a b : ℤ) :
    sumTTerms n l xs (a + b) = a + sumTTerms n l xs b := by
  induction xs generalizing b with
  | nil => simp [sumTTerms]
  | cons jc rest ih =>
    rcases jc with ⟨j, c⟩
    simp only [sumTTerms]
    have hEq : a + b + c * tInt n j l = a + (b + c * tInt n j l) := by ring
    rw [hEq, ih]

private lemma sumTTerms_cons_eq (n l j : ℕ) (c : ℤ) (xs : List (ℕ × ℤ)) (acc : ℤ) :
    sumTTerms n l ((j, c) :: xs) acc = c * tInt n j l + sumTTerms n l xs acc := by
  simp only [sumTTerms]
  rw [add_comm acc (c * tInt n j l), sumTTerms_shift]

private lemma sumMatchingIdx_shift (l : ℕ) (xs : List (ℕ × ℤ)) (a b : ℤ) :
    sumMatchingIdx l xs (a + b) = a + sumMatchingIdx l xs b := by
  induction xs generalizing b with
  | nil => simp [sumMatchingIdx]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [sumMatchingIdx]
    split_ifs
    · have hEq : a + b + v = a + (b + v) := by ring
      rw [hEq, ih]
    · exact ih b

private lemma sumMatchingIdx_cons_eq (l k : ℕ) (v : ℤ) (xs : List (ℕ × ℤ)) (acc : ℤ) :
    sumMatchingIdx l ((k, v) :: xs) acc = (if Nat.beq k l then v else 0) + sumMatchingIdx l xs acc := by
  simp only [sumMatchingIdx]
  split_ifs
  · rw [add_comm acc v, sumMatchingIdx_shift]
  · simp

/-- Real conic inequality satisfied by a `LeafAccum` state `(sTerm, tTs, dSTs, dWTs, ybB, ybS, atyX)`. -/
private def LeafAccumValid (p : CertParams) (s : Fin p.nm → ℝ) (xbar : ℝ) (acc : LeafAccum) : Prop :=
  (∑ l : Fin p.nm,
      ((sumMatchingIdx l.val acc.diagS (sumTTerms p.n l.val acc.tTerms acc.simplexTerm) : ℤ) : ℝ) /
        ((p.n : ℝ) * (p.dS : ℝ)) * s l) +
    (∑ l : Fin p.nm,
      ((sumMatchingIdx l.val acc.diagW 0 : ℤ) : ℝ) * (s l * uOf p.n s l.val)) +
    ((acc.atyX : ℝ) / (p.dGamma : ℝ)) * xbar ≤
    (acc.ybBeta : ℝ) / (p.dBeta : ℝ) + (acc.ybS : ℝ) / ((p.dS : ℝ) ^ 2)

private lemma decodeDualAndAccum_go_sound {p : CertParams} (vp : ValidParams p)
    {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar)
    {box : List BoxEntry} {xLo xHi : ℤ} (hb : InBox p box xLo xHi s xbar)
    (ps : List (ℕ × ℤ))
    (hSyntax : ps.all (fun (r, yNum) => Nat.blt r (1 + 5 * p.nm) && intLe 0 yNum) = true)
    (sTerm : ℤ) (tTs dSTs dWTs : List (ℕ × ℤ)) (ybB ybS atyX : ℤ)
    (hInit : LeafAccumValid p s xbar ⟨sTerm, tTs, dSTs, dWTs, ybB, ybS, atyX⟩) :
    LeafAccumValid p s xbar
      (decodeDualAndAccum.go (buildVoronoiVecs p qs) box p.nm (Int.ofNat p.n) p.dBeta
        (Int.ofNat p.dS) (Int.ofNat p.n * Int.ofNat p.dS) ps sTerm tTs dSTs dWTs ybB ybS atyX) := by
  induction ps generalizing sTerm tTs dSTs dWTs ybB ybS atyX with
  | nil =>
    simpa [decodeDualAndAccum.go] using hInit
  | cons py rest ih =>
    rcases py with ⟨r, yNum⟩
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq, intLe_iff] at hSyntax
    have hrLt : r < 1 + 5 * p.nm := hSyntax.1.1
    have hyNN : (0 : ℝ) ≤ (yNum : ℝ) := by exact_mod_cast hSyntax.1.2
    simp only [decodeDualAndAccum.go]
    have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
    have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
    have hdB : (p.dBeta : ℝ) ≠ 0 := ne_of_gt vp.hdBetaR
    have hdG : (p.dGamma : ℝ) ≠ 0 := ne_of_gt vp.hdGammaR
    by_cases hy0 : (yNum == 0) = true
    · simp only [hy0, ↓reduceIte]
      exact ih hSyntax.2 sTerm tTs dSTs dWTs ybB ybS atyX hInit
    simp only [hy0]
    by_cases hr0 : (r == 0) = true
    · simp only [hr0, ↓reduceIte]
      refine ih hSyntax.2 _ _ _ _ _ _ _ ?_
      unfold LeafAccumValid at hInit ⊢
      dsimp only at hInit ⊢
      have hS_shift : ∀ l : Fin p.nm,
          ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs (sTerm + yNum * (Int.ofNat p.n * Int.ofNat p.dS))) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) =
          (yNum : ℝ) +
          ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) := by
        intro l
        rw [add_comm sTerm _, sumTTerms_shift, sumMatchingIdx_shift]
        simp only [intOfNat_eq_natCast]; push_cast; field_simp [hn, hdS]
      have hSumS :
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs (sTerm + yNum * (Int.ofNat p.n * Int.ofNat p.dS))) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) =
          (yNum : ℝ) * (∑ l : Fin p.nm, s l) +
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => by rw [hS_shift l]; ring
      rw [hSumS]
      have hYb : ((ybB + yNum * p.dBeta : ℤ) : ℝ) / (p.dBeta : ℝ) =
          (ybB : ℝ) / (p.dBeta : ℝ) + (yNum : ℝ) := by push_cast; field_simp [hdB]
      rw [hYb]
      have hSimp : (yNum : ℝ) * (∑ l : Fin p.nm, s l) ≤ (yNum : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hc.hs_sum hyNN
      linarith
    simp only [hr0]
    by_cases hr1 : Nat.ble r p.nm = true
    · simp only [hr1, ↓reduceIte]
      have hjLt : r - 1 < p.nm := by
        have hle := Nat.ble_eq.mp hr1
        have hne : r ≠ 0 := fun h => hr0 (by simp [h])
        omega
      let jFin : Fin p.nm := ⟨r - 1, hjLt⟩
      have hVorJ := hc.hvor jFin
      set bg := listGetD (buildVoronoiVecs p qs) (r - 1) (0, 0)
      refine ih hSyntax.2 _ _ _ _ _ _ _ ?_
      unfold LeafAccumValid at hInit ⊢
      dsimp only at hInit ⊢
      have hS_shift : ∀ l : Fin p.nm,
          ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val ((r - 1, yNum * Int.ofNat p.dS) :: tTs) sTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) =
          (yNum : ℝ) * tReal p.n (r - 1) l.val +
          ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) := by
        intro l
        rw [sumTTerms_cons_eq, sumMatchingIdx_shift]
        simp only [intOfNat_eq_natCast]; push_cast; rw [vp.tInt_cast]; field_simp [hn, hdS]
      have hSumS :
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val ((r - 1, yNum * Int.ofNat p.dS) :: tTs) sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) =
          (yNum : ℝ) * uOf p.n s (r - 1) +
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) := by
        rw [uOf_eq_sum_nm, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => by rw [hS_shift l]; ring
      rw [hSumS]
      have hStep : (yNum : ℝ) * (uOf p.n s (r - 1) + (bg.2 : ℝ) / (p.dGamma : ℝ) * xbar) ≤
          (yNum : ℝ) * ((bg.1 : ℝ) / (p.dBeta : ℝ)) :=
        mul_le_mul_of_nonneg_left hVorJ hyNN
      have hYbB : ((ybB + yNum * bg.1 : ℤ) : ℝ) / (p.dBeta : ℝ) =
          (ybB : ℝ) / (p.dBeta : ℝ) + (yNum : ℝ) * ((bg.1 : ℝ) / (p.dBeta : ℝ)) := by push_cast; ring
      have hAty : ((atyX + yNum * bg.2 : ℤ) : ℝ) / (p.dGamma : ℝ) * xbar =
          (atyX : ℝ) / (p.dGamma : ℝ) * xbar + (yNum : ℝ) * ((bg.2 : ℝ) / (p.dGamma : ℝ) * xbar) := by
        push_cast; ring
      rw [hYbB, hAty]; linarith
    simp only [hr1]
    by_cases hr2 : Nat.ble r (2 * p.nm) = true
    · simp only [hr2, ↓reduceIte]
      have hjLt : r - (p.nm + 1) < p.nm := by
        have hgt : p.nm < r := by
          have := Bool.eq_false_iff.mpr hr1
          rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
        have hle := Nat.ble_eq.mp hr2
        omega
      let jFin : Fin p.nm := ⟨r - (p.nm + 1), hjLt⟩
      have huHi := (hb.hCoord jFin).2.2.2
      set uhJ := (listGetD box (r - (p.nm + 1)) (0, 0, 0, 0)).2.2.2
      refine ih hSyntax.2 _ _ _ _ _ _ _ ?_
      unfold LeafAccumValid at hInit ⊢
      dsimp only at hInit ⊢
      have hS_shift : ∀ l : Fin p.nm,
          ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val ((r - (p.nm + 1), yNum * Int.ofNat p.dS) :: tTs) sTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) =
          (yNum : ℝ) * tReal p.n (r - (p.nm + 1)) l.val +
          ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) := by
        intro l
        rw [sumTTerms_cons_eq, sumMatchingIdx_shift]
        simp only [intOfNat_eq_natCast]; push_cast; rw [vp.tInt_cast]; field_simp [hn, hdS]
      have hSumS :
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val ((r - (p.nm + 1), yNum * Int.ofNat p.dS) :: tTs) sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) =
          (yNum : ℝ) * uOf p.n s (r - (p.nm + 1)) +
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) := by
        rw [uOf_eq_sum_nm, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => by rw [hS_shift l]; ring
      rw [hSumS]
      have hYbS : ((ybS + yNum * Int.ofNat p.dS * uhJ : ℤ) : ℝ) / ((p.dS : ℝ) ^ 2) =
          (ybS : ℝ) / ((p.dS : ℝ) ^ 2) + (yNum : ℝ) * ((uhJ : ℝ) / (p.dS : ℝ)) := by
        simp only [intOfNat_eq_natCast]; push_cast; field_simp [hdS]
      rw [hYbS]
      have hStep := mul_le_mul_of_nonneg_left huHi hyNN
      linarith
    simp only [hr2]
    by_cases hr3 : Nat.ble r (3 * p.nm) = true
    · simp only [hr3, ↓reduceIte]
      have hjLt : r - (2 * p.nm + 1) < p.nm := by
        have hgt : 2 * p.nm < r := by
          have := Bool.eq_false_iff.mpr hr2
          rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
        have hle := Nat.ble_eq.mp hr3
        omega
      let jFin : Fin p.nm := ⟨r - (2 * p.nm + 1), hjLt⟩
      have huLo := (hb.hCoord jFin).2.2.1
      set ulJ := (listGetD box (r - (2 * p.nm + 1)) (0, 0, 0, 0)).2.2.1
      refine ih hSyntax.2 _ _ _ _ _ _ _ ?_
      unfold LeafAccumValid at hInit ⊢
      dsimp only at hInit ⊢
      have hS_shift : ∀ l : Fin p.nm,
          ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val ((r - (2 * p.nm + 1), -(yNum * Int.ofNat p.dS)) :: tTs) sTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) =
          -(yNum : ℝ) * tReal p.n (r - (2 * p.nm + 1)) l.val +
          ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) := by
        intro l
        rw [sumTTerms_cons_eq, sumMatchingIdx_shift]
        simp only [intOfNat_eq_natCast]; push_cast; rw [vp.tInt_cast]; field_simp [hn, hdS]
      have hSumS :
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val ((r - (2 * p.nm + 1), -(yNum * Int.ofNat p.dS)) :: tTs) sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) =
          -(yNum : ℝ) * uOf p.n s (r - (2 * p.nm + 1)) +
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) := by
        rw [uOf_eq_sum_nm, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => by rw [hS_shift l]; ring
      rw [hSumS]
      have hYbS : ((ybS - yNum * Int.ofNat p.dS * ulJ : ℤ) : ℝ) / ((p.dS : ℝ) ^ 2) =
          (ybS : ℝ) / ((p.dS : ℝ) ^ 2) - (yNum : ℝ) * ((ulJ : ℝ) / (p.dS : ℝ)) := by
        simp only [intOfNat_eq_natCast]; push_cast; field_simp [hdS]
      rw [hYbS]
      have hStep := mul_le_mul_of_nonneg_left huLo hyNN
      linarith
    simp only [hr3]
    by_cases hr4 : Nat.ble r (4 * p.nm) = true
    · simp only [hr4, ↓reduceIte]
      have hkLt : r - (3 * p.nm + 1) < p.nm := by
        have hgt : 3 * p.nm < r := by
          have := Bool.eq_false_iff.mpr hr3
          rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
        have hle := Nat.ble_eq.mp hr4
        omega
      let kIdx := r - (3 * p.nm + 1)
      let kFin : Fin p.nm := ⟨kIdx, hkLt⟩
      have hkC := hb.hCoord kFin
      set entry := listGetD box kIdx (0, 0, 0, 0)
      have hM1 : s kFin * uOf p.n s kIdx ≤
          (entry.1 : ℝ) / (p.dS : ℝ) * uOf p.n s kIdx +
          (entry.2.2.2 : ℝ) / (p.dS : ℝ) * s kFin -
          (entry.1 : ℝ) / (p.dS : ℝ) * ((entry.2.2.2 : ℝ) / (p.dS : ℝ)) :=
        mccormick_M1 hkC.1 hkC.2.2.2
      refine ih hSyntax.2 _ _ _ _ _ _ _ ?_
      unfold LeafAccumValid at hInit ⊢
      dsimp only at hInit ⊢
      have hTT : ∀ l : Fin p.nm,
          sumTTerms p.n l.val (if entry.1 == 0 then tTs else (kIdx, -(yNum * entry.1)) :: tTs) sTerm =
            -(yNum * entry.1) * tInt p.n kIdx l.val + sumTTerms p.n l.val tTs sTerm := by
        intro l
        by_cases h0 : (entry.1 == 0) = true
        · simp only [h0, ↓reduceIte]
          have he0 : entry.1 = 0 := beq_iff_eq.mp h0
          simp [he0]
        · simp only [h0]
          exact sumTTerms_cons_eq p.n l.val kIdx (-(yNum * entry.1)) tTs sTerm
      have hDS : ∀ l : Fin p.nm, ∀ a : ℤ,
          sumMatchingIdx l.val (if entry.2.2.2 == 0 then dSTs else (kIdx, -(yNum * Int.ofNat p.n * entry.2.2.2)) :: dSTs) a =
            (if Nat.beq kIdx l.val then -(yNum * Int.ofNat p.n * entry.2.2.2) else 0) + sumMatchingIdx l.val dSTs a := by
        intro l a
        by_cases h0 : (entry.2.2.2 == 0) = true
        · simp only [h0, ↓reduceIte]
          have he0 : entry.2.2.2 = 0 := beq_iff_eq.mp h0
          simp [he0]
        · simp only [h0]
          exact sumMatchingIdx_cons_eq l.val kIdx (-(yNum * Int.ofNat p.n * entry.2.2.2)) dSTs a
      have hSumS :
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val (if entry.2.2.2 == 0 then dSTs else (kIdx, -(yNum * Int.ofNat p.n * entry.2.2.2)) :: dSTs)
              (sumTTerms p.n l.val (if entry.1 == 0 then tTs else (kIdx, -(yNum * entry.1)) :: tTs) sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) =
          -(yNum : ℝ) * ((entry.1 : ℝ) / (p.dS : ℝ)) * uOf p.n s kIdx -
          (yNum : ℝ) * ((entry.2.2.2 : ℝ) / (p.dS : ℝ)) * s kFin +
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) := by
        have hDiag : (∑ l : Fin p.nm, (if Nat.beq kIdx l.val then -((yNum : ℝ) * ((entry.2.2.2 : ℝ) / (p.dS : ℝ)) * s l) else 0)) =
            -((yNum : ℝ) * ((entry.2.2.2 : ℝ) / (p.dS : ℝ)) * s kFin) := by
          have hpt : ∀ l : Fin p.nm,
              (if Nat.beq kIdx l.val then -((yNum : ℝ) * ((entry.2.2.2 : ℝ) / (p.dS : ℝ)) * s l) else 0) =
              if l = kFin then -((yNum : ℝ) * ((entry.2.2.2 : ℝ) / (p.dS : ℝ)) * s kFin) else 0 := by
            intro l
            by_cases hlk : l = kFin
            · subst hlk; simp [kFin]
            · have hne : Nat.beq kIdx l.val = false := beq_false_of_ne (fun h => hlk (Fin.ext h.symm))
              simp [hlk, hne]
          simp_rw [hpt]; simp
        rw [uOf_eq_sum_nm, sub_eq_add_neg, ← hDiag, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [hDS l, hTT l, sumMatchingIdx_shift]
        by_cases hbeq : Nat.beq kIdx l.val = true
        · simp only [hbeq, ↓reduceIte, intOfNat_eq_natCast]
          push_cast; rw [vp.tInt_cast]; field_simp [hn, hdS]; ring
        · have hbf : Nat.beq kIdx l.val = false := Bool.eq_false_iff.mpr hbeq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          push_cast; rw [vp.tInt_cast]; field_simp [hn, hdS]; ring
      have hSumW :
          (∑ l : Fin p.nm, ((sumMatchingIdx l.val ((kIdx, yNum) :: dWTs) 0 : ℤ) : ℝ) * (s l * uOf p.n s l.val)) =
          (yNum : ℝ) * (s kFin * uOf p.n s kIdx) +
          (∑ l : Fin p.nm, ((sumMatchingIdx l.val dWTs 0 : ℤ) : ℝ) * (s l * uOf p.n s l.val)) := by
        have hDiag : (∑ l : Fin p.nm, (if Nat.beq kIdx l.val then (yNum : ℝ) * (s l * uOf p.n s l.val) else 0)) =
            (yNum : ℝ) * (s kFin * uOf p.n s kIdx) := by
          have hpt : ∀ l : Fin p.nm,
              (if Nat.beq kIdx l.val then (yNum : ℝ) * (s l * uOf p.n s l.val) else 0) =
              if l = kFin then (yNum : ℝ) * (s kFin * uOf p.n s kIdx) else 0 := by
            intro l
            by_cases hlk : l = kFin
            · subst hlk; simp [kFin]
            · have hne : Nat.beq kIdx l.val = false := beq_false_of_ne (fun h => hlk (Fin.ext h.symm))
              simp [hlk, hne]
          simp_rw [hpt]; simp
        rw [← hDiag, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [sumMatchingIdx_cons_eq]
        split_ifs <;> push_cast <;> ring
      rw [hSumS, hSumW]
      have hYbS : ((ybS - yNum * entry.1 * entry.2.2.2 : ℤ) : ℝ) / ((p.dS : ℝ) ^ 2) =
          (ybS : ℝ) / ((p.dS : ℝ) ^ 2) - (yNum : ℝ) * ((entry.1 : ℝ) / (p.dS : ℝ) * ((entry.2.2.2 : ℝ) / (p.dS : ℝ))) := by
        push_cast; field_simp [hdS]
      rw [hYbS]
      have hStep := mul_le_mul_of_nonneg_left hM1 hyNN
      linarith
    · simp only [hr4]
      have hkLt : r - (4 * p.nm + 1) < p.nm := by
        have hgt : 4 * p.nm < r := by
          have := Bool.eq_false_iff.mpr hr4
          rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at this; cases this
        omega
      let kIdx := r - (4 * p.nm + 1)
      let kFin : Fin p.nm := ⟨kIdx, hkLt⟩
      have hkC := hb.hCoord kFin
      set entry := listGetD box kIdx (0, 0, 0, 0)
      have hM2 : s kFin * uOf p.n s kIdx ≤
          (entry.2.1 : ℝ) / (p.dS : ℝ) * uOf p.n s kIdx +
          (entry.2.2.1 : ℝ) / (p.dS : ℝ) * s kFin -
          (entry.2.1 : ℝ) / (p.dS : ℝ) * ((entry.2.2.1 : ℝ) / (p.dS : ℝ)) :=
        mccormick_M2 hkC.2.1 hkC.2.2.1
      refine ih hSyntax.2 _ _ _ _ _ _ _ ?_
      unfold LeafAccumValid at hInit ⊢
      dsimp only at hInit ⊢
      have hTT : ∀ l : Fin p.nm,
          sumTTerms p.n l.val (if entry.2.1 == 0 then tTs else (kIdx, -(yNum * entry.2.1)) :: tTs) sTerm =
            -(yNum * entry.2.1) * tInt p.n kIdx l.val + sumTTerms p.n l.val tTs sTerm := by
        intro l
        by_cases h0 : (entry.2.1 == 0) = true
        · simp only [h0, ↓reduceIte]
          have he0 : entry.2.1 = 0 := beq_iff_eq.mp h0
          simp [he0]
        · simp only [h0]
          exact sumTTerms_cons_eq p.n l.val kIdx (-(yNum * entry.2.1)) tTs sTerm
      have hDS : ∀ l : Fin p.nm, ∀ a : ℤ,
          sumMatchingIdx l.val (if entry.2.2.1 == 0 then dSTs else (kIdx, -(yNum * Int.ofNat p.n * entry.2.2.1)) :: dSTs) a =
            (if Nat.beq kIdx l.val then -(yNum * Int.ofNat p.n * entry.2.2.1) else 0) + sumMatchingIdx l.val dSTs a := by
        intro l a
        by_cases h0 : (entry.2.2.1 == 0) = true
        · simp only [h0, ↓reduceIte]
          have he0 : entry.2.2.1 = 0 := beq_iff_eq.mp h0
          simp [he0]
        · simp only [h0]
          exact sumMatchingIdx_cons_eq l.val kIdx (-(yNum * Int.ofNat p.n * entry.2.2.1)) dSTs a
      have hSumS :
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val (if entry.2.2.1 == 0 then dSTs else (kIdx, -(yNum * Int.ofNat p.n * entry.2.2.1)) :: dSTs)
              (sumTTerms p.n l.val (if entry.2.1 == 0 then tTs else (kIdx, -(yNum * entry.2.1)) :: tTs) sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) =
          -(yNum : ℝ) * ((entry.2.1 : ℝ) / (p.dS : ℝ)) * uOf p.n s kIdx -
          (yNum : ℝ) * ((entry.2.2.1 : ℝ) / (p.dS : ℝ)) * s kFin +
          (∑ l : Fin p.nm,
            ((sumMatchingIdx l.val dSTs (sumTTerms p.n l.val tTs sTerm) : ℤ) : ℝ) /
              ((p.n : ℝ) * (p.dS : ℝ)) * s l) := by
        have hDiag : (∑ l : Fin p.nm, (if Nat.beq kIdx l.val then -((yNum : ℝ) * ((entry.2.2.1 : ℝ) / (p.dS : ℝ)) * s l) else 0)) =
            -((yNum : ℝ) * ((entry.2.2.1 : ℝ) / (p.dS : ℝ)) * s kFin) := by
          have hpt : ∀ l : Fin p.nm,
              (if Nat.beq kIdx l.val then -((yNum : ℝ) * ((entry.2.2.1 : ℝ) / (p.dS : ℝ)) * s l) else 0) =
              if l = kFin then -((yNum : ℝ) * ((entry.2.2.1 : ℝ) / (p.dS : ℝ)) * s kFin) else 0 := by
            intro l
            by_cases hlk : l = kFin
            · subst hlk; simp [kFin]
            · have hne : Nat.beq kIdx l.val = false := beq_false_of_ne (fun h => hlk (Fin.ext h.symm))
              simp [hlk, hne]
          simp_rw [hpt]; simp
        rw [uOf_eq_sum_nm, sub_eq_add_neg, ← hDiag, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [hDS l, hTT l, sumMatchingIdx_shift]
        by_cases hbeq : Nat.beq kIdx l.val = true
        · simp only [hbeq, ↓reduceIte, intOfNat_eq_natCast]
          push_cast; rw [vp.tInt_cast]; field_simp [hn, hdS]; ring
        · have hbf : Nat.beq kIdx l.val = false := Bool.eq_false_iff.mpr hbeq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          push_cast; rw [vp.tInt_cast]; field_simp [hn, hdS]; ring
      have hSumW :
          (∑ l : Fin p.nm, ((sumMatchingIdx l.val ((kIdx, yNum) :: dWTs) 0 : ℤ) : ℝ) * (s l * uOf p.n s l.val)) =
          (yNum : ℝ) * (s kFin * uOf p.n s kIdx) +
          (∑ l : Fin p.nm, ((sumMatchingIdx l.val dWTs 0 : ℤ) : ℝ) * (s l * uOf p.n s l.val)) := by
        have hDiag : (∑ l : Fin p.nm, (if Nat.beq kIdx l.val then (yNum : ℝ) * (s l * uOf p.n s l.val) else 0)) =
            (yNum : ℝ) * (s kFin * uOf p.n s kIdx) := by
          have hpt : ∀ l : Fin p.nm,
              (if Nat.beq kIdx l.val then (yNum : ℝ) * (s l * uOf p.n s l.val) else 0) =
              if l = kFin then (yNum : ℝ) * (s kFin * uOf p.n s kIdx) else 0 := by
            intro l
            by_cases hlk : l = kFin
            · subst hlk; simp [kFin]
            · have hne : Nat.beq kIdx l.val = false := beq_false_of_ne (fun h => hlk (Fin.ext h.symm))
              simp [hlk, hne]
          simp_rw [hpt]; simp
        rw [← hDiag, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [sumMatchingIdx_cons_eq]
        split_ifs <;> push_cast <;> ring
      rw [hSumS, hSumW]
      have hYbS : ((ybS - yNum * entry.2.1 * entry.2.2.1 : ℤ) : ℝ) / ((p.dS : ℝ) ^ 2) =
          (ybS : ℝ) / ((p.dS : ℝ) ^ 2) - (yNum : ℝ) * ((entry.2.1 : ℝ) / (p.dS : ℝ) * ((entry.2.2.1 : ℝ) / (p.dS : ℝ))) := by
        push_cast; field_simp [hdS]
      rw [hYbS]
      have hStep := mul_le_mul_of_nonneg_left hM2 hyNN
      linarith

private lemma sweepBox_eq (p : CertParams) (isFarkas : Bool) (dY : ℤ) (acc : LeafAccum)
    (l0 : ℕ) (b : List BoxEntry) (accS accW : ℤ) :
    (((checkLeafDual.sweepBox p isFarkas dY acc l0 b accS accW).1 : ℝ) =
      (accS : ℝ) + ∑ i : Fin b.length,
        let col := l0 + i.val
        let e := listGetD b i.val (0, 0, 0, 0)
        let rS := -sumMatchingIdx col acc.diagS (sumTTerms p.n col acc.tTerms acc.simplexTerm)
        ((if intLe 0 rS then rS * e.2.1 else rS * e.1 : ℤ) : ℝ)) ∧
    (((checkLeafDual.sweepBox p isFarkas dY acc l0 b accS accW).2 : ℝ) =
      (accW : ℝ) + ∑ i : Fin b.length,
        let col := l0 + i.val
        let e := listGetD b i.val (0, 0, 0, 0)
        let rW := (if isFarkas then 0 else dY) - sumMatchingIdx col acc.diagW 0
        ((if intLe 0 rW then rW * (e.2.1 * e.2.2.2) else rW * (e.1 * e.2.2.1) : ℤ) : ℝ)) := by
  induction b generalizing l0 accS accW with
  | nil => simp [checkLeafDual.sweepBox]
  | cons e rest ih =>
    rcases e with ⟨sl, sh, ul, uh⟩
    simp only [checkLeafDual.sweepBox, List.length_cons]
    have hRec := ih (l0 + 1)
    constructor
    · rw [(hRec _ _).1, Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ, listGetD]
      have hcongr : ∀ i : Fin rest.length, l0 + 1 + i.val = l0 + (i.val + 1) := fun i => by omega
      simp_rw [hcongr]
      push_cast; ring
    · rw [(hRec _ _).2, Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ, listGetD]
      have hcongr : ∀ i : Fin rest.length, l0 + 1 + i.val = l0 + (i.val + 1) := fun i => by omega
      simp_rw [hcongr]
      push_cast; ring

lemma checkLeafDual_sound {p : CertParams} (vp : ValidParams p)
    {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar)
    {box : List BoxEntry} {xLo xHi : ℤ} (hb : InBox p box xLo xHi s xbar)
    (hNonneg : isBoxValidNonneg box xLo xHi = true)
    (dual : SparseDual) (isFarkas : Bool)
    (hOk : checkLeafDual p (buildVoronoiVecs p qs) box xLo xHi dual isFarkas = true) :
    if isFarkas then False
    else (∑ k : Fin p.nm, s k * uOf p.n s k.val) + alphaReal p * xbar ^ 2 ≤ r2Real p := by
  unfold checkLeafDual at hOk
  dsimp only at hOk
  split at hOk
  · cases hOk
  rename_i hSyn
  have hSyn' : checkDualSyntax dual (1 + 5 * p.nm) = true := by
    cases h : checkDualSyntax dual (1 + 5 * p.nm) <;> simp_all
  simp only [checkDualSyntax, Bool.and_eq_true, Nat.ble_eq] at hSyn'
  have hdYPos : (0 : ℝ) < (Int.ofNat dual.den : ℝ) := by
    have : 1 ≤ dual.den := hSyn'.1
    exact Nat.cast_pos.mpr (by omega)
  -- Extract non-negativity of every box entry
  simp only [isBoxValidNonneg, Bool.and_eq_true, intLe_iff] at hNonneg
  have hBoxNN : ∀ l : Fin p.nm,
      0 ≤ (listGetD box l.val (0, 0, 0, 0)).1 ∧
      0 ≤ (listGetD box l.val (0, 0, 0, 0)).2.2.1 := by
    intro l
    have hl := listAll_getD box _ (0, 0, 0, 0) hNonneg.2 l.val (by rw [hb.hLen]; exact l.isLt)
    simp only [Bool.and_eq_true, intLe_iff] at hl
    exact ⟨hl.1.1.1, hl.1.2⟩
  -- Valid conic inequality on `acc := decodeDualAndAccum ...`
  set acc := decodeDualAndAccum p (buildVoronoiVecs p qs) box dual.pairs
  have hAcc : LeafAccumValid p s xbar acc := by
    unfold acc decodeDualAndAccum
    refine decodeDualAndAccum_go_sound vp hc hb dual.pairs hSyn'.2 0 [] [] [] 0 0 0 ?_
    unfold LeafAccumValid
    simp [sumTTerms, sumMatchingIdx]
  -- Sweep box sums
  set sw := checkLeafDual.sweepBox p isFarkas (Int.ofNat dual.den) acc 0 box 0 0
  have hSw := sweepBox_eq p isFarkas (Int.ofNat dual.den) acc 0 box 0 0
  -- Bound sumSBox / (n * dS^2) from below
  have hSBox :
      (∑ l : Fin p.nm,
        -((sumMatchingIdx l.val acc.diagS (sumTTerms p.n l.val acc.tTerms acc.simplexTerm) : ℤ) : ℝ) /
          ((p.n : ℝ) * (p.dS : ℝ)) * s l) ≤
      (sw.1 : ℝ) / ((p.n : ℝ) * (p.dS : ℝ) ^ 2) := by
    rw [hSw.1, Int.cast_zero, zero_add, sum_div]
    have hBij :
        (∑ i : Fin box.length,
          let col := 0 + i.val
          let e := listGetD box i.val (0, 0, 0, 0)
          let rS := -sumMatchingIdx col acc.diagS (sumTTerms p.n col acc.tTerms acc.simplexTerm)
          ((if intLe 0 rS then rS * e.2.1 else rS * e.1 : ℤ) : ℝ) / ((p.n : ℝ) * (p.dS : ℝ) ^ 2)) =
        (∑ l : Fin p.nm,
          let e := listGetD box l.val (0, 0, 0, 0)
          let rS := -sumMatchingIdx l.val acc.diagS (sumTTerms p.n l.val acc.tTerms acc.simplexTerm)
          ((if intLe 0 rS then rS * e.2.1 else rS * e.1 : ℤ) : ℝ) / ((p.n : ℝ) * (p.dS : ℝ) ^ 2)) :=
      Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hb.hLen]; exact i.isLt⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun l _ => ⟨⟨l.val, by rw [hb.hLen]; exact l.isLt⟩, mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => by simp only [zero_add])
    rw [hBij]
    refine sum_le_sum fun l _ => ?_
    set e := listGetD box l.val (0, 0, 0, 0)
    set rS := -sumMatchingIdx l.val acc.diagS (sumTTerms p.n l.val acc.tTerms acc.simplexTerm)
    have hCoord := hb.hCoord l
    have hEq1 : -((sumMatchingIdx l.val acc.diagS (sumTTerms p.n l.val acc.tTerms acc.simplexTerm) : ℤ) : ℝ) /
        ((p.n : ℝ) * (p.dS : ℝ)) = (rS : ℝ) / ((p.n : ℝ) * (p.dS : ℝ)) := by
      dsimp only [rS]; push_cast; ring
    rw [hEq1]
    by_cases hr : intLe 0 rS = true
    · simp only [hr, ↓reduceIte]
      have hNN : 0 ≤ (rS : ℝ) / ((p.n : ℝ) * (p.dS : ℝ)) :=
        div_nonneg (by exact_mod_cast (intLe_iff 0 rS).mp hr) (mul_nonneg (le_of_lt vp.hnR) (le_of_lt vp.hdSR))
      calc (rS : ℝ) / ((p.n : ℝ) * (p.dS : ℝ)) * s l
          ≤ (rS : ℝ) / ((p.n : ℝ) * (p.dS : ℝ)) * ((e.2.1 : ℝ) / (p.dS : ℝ)) :=
            mul_le_mul_of_nonneg_left hCoord.2.1 hNN
        _ = ((rS * e.2.1 : ℤ) : ℝ) / ((p.n : ℝ) * (p.dS : ℝ) ^ 2) := by push_cast; ring
    · have hrf : intLe 0 rS = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      have hNP : (rS : ℝ) / ((p.n : ℝ) * (p.dS : ℝ)) ≤ 0 := by
        have hlt : rS < 0 := (intLe_false_iff 0 rS).mp hrf
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hlt)
          (mul_nonneg (le_of_lt vp.hnR) (le_of_lt vp.hdSR))
      calc (rS : ℝ) / ((p.n : ℝ) * (p.dS : ℝ)) * s l
          ≤ (rS : ℝ) / ((p.n : ℝ) * (p.dS : ℝ)) * ((e.1 : ℝ) / (p.dS : ℝ)) :=
            mul_le_mul_of_nonpos_left hCoord.1 hNP
        _ = ((rS * e.1 : ℤ) : ℝ) / ((p.n : ℝ) * (p.dS : ℝ) ^ 2) := by push_cast; ring
  -- Bound sumWBox / dS^2 from below using mccormick_box
  have hWBox :
      (∑ l : Fin p.nm,
        (((if isFarkas then (0 : ℤ) else Int.ofNat dual.den) - sumMatchingIdx l.val acc.diagW 0 : ℤ) : ℝ) *
          (s l * uOf p.n s l.val)) ≤
      (sw.2 : ℝ) / ((p.dS : ℝ) ^ 2) := by
    rw [hSw.2, Int.cast_zero, zero_add, sum_div]
    have hBij :
        (∑ i : Fin box.length,
          let col := 0 + i.val
          let e := listGetD box i.val (0, 0, 0, 0)
          let rW := (if isFarkas then 0 else Int.ofNat dual.den) - sumMatchingIdx col acc.diagW 0
          ((if intLe 0 rW then rW * (e.2.1 * e.2.2.2) else rW * (e.1 * e.2.2.1) : ℤ) : ℝ) / ((p.dS : ℝ) ^ 2)) =
        (∑ l : Fin p.nm,
          let e := listGetD box l.val (0, 0, 0, 0)
          let rW := (if isFarkas then 0 else Int.ofNat dual.den) - sumMatchingIdx l.val acc.diagW 0
          ((if intLe 0 rW then rW * (e.2.1 * e.2.2.2) else rW * (e.1 * e.2.2.1) : ℤ) : ℝ) / ((p.dS : ℝ) ^ 2)) :=
      Finset.sum_bij (fun i _ => ⟨i.val, by rw [← hb.hLen]; exact i.isLt⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun l _ => ⟨⟨l.val, by rw [hb.hLen]; exact l.isLt⟩, mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => by simp only [zero_add])
    rw [hBij]
    refine sum_le_sum fun l _ => ?_
    set e := listGetD box l.val (0, 0, 0, 0)
    set rW := (if isFarkas then 0 else Int.ofNat dual.den) - sumMatchingIdx l.val acc.diagW 0
    have hCoord := hb.hCoord l
    have hNNl := hBoxNN l
    have hWBounds := mccormick_box
      (div_nonneg (by exact_mod_cast hNNl.1) (le_of_lt vp.hdSR))
      hCoord.1 hCoord.2.1
      (div_nonneg (by exact_mod_cast hNNl.2) (le_of_lt vp.hdSR))
      hCoord.2.2.1 hCoord.2.2.2
    by_cases hr : intLe 0 rW = true
    · simp only [hr, ↓reduceIte]
      have hNN : (0 : ℝ) ≤ (rW : ℝ) := by exact_mod_cast (intLe_iff 0 rW).mp hr
      calc (rW : ℝ) * (s l * uOf p.n s l.val)
          ≤ (rW : ℝ) * (((e.2.1 : ℝ) / (p.dS : ℝ)) * ((e.2.2.2 : ℝ) / (p.dS : ℝ))) :=
            mul_le_mul_of_nonneg_left hWBounds.2 hNN
        _ = ((rW * (e.2.1 * e.2.2.2) : ℤ) : ℝ) / ((p.dS : ℝ) ^ 2) := by push_cast; ring
    · have hrf : intLe 0 rW = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      have hNP : (rW : ℝ) ≤ 0 := by
        have hlt : rW < 0 := (intLe_false_iff 0 rW).mp hrf
        exact_mod_cast le_of_lt hlt
      calc (rW : ℝ) * (s l * uOf p.n s l.val)
          ≤ (rW : ℝ) * (((e.1 : ℝ) / (p.dS : ℝ)) * ((e.2.2.1 : ℝ) / (p.dS : ℝ))) :=
            mul_le_mul_of_nonpos_left hWBounds.1 hNP
        _ = ((rW * (e.1 * e.2.2.1) : ℤ) : ℝ) / ((p.dS : ℝ) ^ 2) := by push_cast; ring
  -- Bound xTerm / (dGamma * dX^2) from below using quad_secant_ub
  set rX : ℤ := (if isFarkas then 0 else Int.ofNat dual.den * p.alphaNum * Int.ofNat p.m * (xLo + xHi)) - acc.atyX * Int.ofNat p.dX
  set xBox : ℤ := if intLe 0 rX then rX * xHi else rX * xLo
  set xTerm : ℤ := xBox - (if isFarkas then 0 else Int.ofNat dual.den * p.alphaNum * Int.ofNat p.m * xLo * xHi)
  have hXBound :
      (if isFarkas then (0 : ℝ) else (Int.ofNat dual.den : ℝ) * alphaReal p * xbar ^ 2) -
        ((acc.atyX : ℝ) / (p.dGamma : ℝ)) * xbar ≤
      (xTerm : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ) ^ 2) := by
    have hxBoxGe : ((rX : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ))) * xbar ≤
        (xBox : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ) ^ 2) := by
      dsimp only [xBox]
      by_cases hr : intLe 0 rX = true
      · simp only [hr, ↓reduceIte]
        have hNN : 0 ≤ (rX : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ)) :=
          div_nonneg (by exact_mod_cast (intLe_iff 0 rX).mp hr)
            (mul_nonneg (le_of_lt vp.hdGammaR) (le_of_lt vp.hdXR))
        calc ((rX : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ))) * xbar
            ≤ ((rX : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ))) * ((xHi : ℝ) / (p.dX : ℝ)) :=
              mul_le_mul_of_nonneg_left hb.hxHi hNN
          _ = ((rX * xHi : ℤ) : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ) ^ 2) := by push_cast; ring
      · have hrf : intLe 0 rX = false := Bool.eq_false_iff.mpr hr
        simp only [hrf, Bool.false_eq_true, ↓reduceIte]
        have hNP : (rX : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ)) ≤ 0 := by
          have hlt : rX < 0 := (intLe_false_iff 0 rX).mp hrf
          exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hlt)
            (mul_nonneg (le_of_lt vp.hdGammaR) (le_of_lt vp.hdXR))
        calc ((rX : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ))) * xbar
            ≤ ((rX : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ))) * ((xLo : ℝ) / (p.dX : ℝ)) :=
              mul_le_mul_of_nonpos_left hb.hxLo hNP
          _ = ((rX * xLo : ℤ) : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ) ^ 2) := by push_cast; ring
    have hdX : (p.dX : ℝ) ≠ 0 := ne_of_gt vp.hdXR
    have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
    have hcD : (p.cDen : ℝ) ≠ 0 := ne_of_gt vp.hcDenR
    have hAlphaGamma : (p.alphaNum : ℝ) * (p.m : ℝ) / (p.dGamma : ℝ) = alphaReal p := by
      unfold CertParams.dGamma
      rw [← vp.alphaNum_cast]; simp only [intOfNat_eq_natCast]; push_cast; field_simp [hm, hcD]
    cases isFarkas
    · simp only [Bool.false_eq_true, ↓reduceIte] at rX xBox xTerm hxBoxGe ⊢
      have hrXEq : (rX : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ)) =
          (Int.ofNat dual.den : ℝ) * alphaReal p * (((xLo : ℝ) / (p.dX : ℝ)) + ((xHi : ℝ) / (p.dX : ℝ))) -
            (acc.atyX : ℝ) / (p.dGamma : ℝ) := by
        dsimp only [rX]
        rw [← hAlphaGamma]
        have hdG : (p.dGamma : ℝ) ≠ 0 := ne_of_gt vp.hdGammaR
        simp only [Bool.false_eq_true, ↓reduceIte, intOfNat_eq_natCast]; push_cast; field_simp [hdG, hdX]
      have hSubEq : (xTerm : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ) ^ 2) =
          (xBox : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ) ^ 2) -
          (Int.ofNat dual.den : ℝ) * alphaReal p * (((xLo : ℝ) / (p.dX : ℝ)) * ((xHi : ℝ) / (p.dX : ℝ))) := by
        dsimp only [xTerm]
        rw [← hAlphaGamma]
        have hdG : (p.dGamma : ℝ) ≠ 0 := ne_of_gt vp.hdGammaR
        simp only [Bool.false_eq_true, ↓reduceIte, intOfNat_eq_natCast]; push_cast; field_simp [hdG, hdX]
      have hSec := quad_secant_ub vp.halpha hb.hxLo hb.hxHi
      have hSecMul := mul_le_mul_of_nonneg_left hSec (le_of_lt hdYPos)
      rw [hSubEq]
      rw [hrXEq] at hxBoxGe
      linarith
    · simp only [↓reduceIte] at rX xBox xTerm hxBoxGe ⊢
      have hrXEq : (rX : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ)) = -((acc.atyX : ℝ) / (p.dGamma : ℝ)) := by
        dsimp only [rX]
        have hdG : (p.dGamma : ℝ) ≠ 0 := ne_of_gt vp.hdGammaR
        simp only [↓reduceIte, zero_sub, intOfNat_eq_natCast]; push_cast; field_simp [hdG, hdX]
      have hSubEq : (xTerm : ℝ) = (xBox : ℝ) := by dsimp only [xTerm]; simp only [↓reduceIte, sub_zero]
      rw [hSubEq]; rw [hrXEq] at hxBoxGe; linarith
  -- Express totalScaled / S0 = ybBeta/dBeta + ybS/dS^2 + sumWBox/dS^2 + sumSBox/(n*dS^2) + xTerm/(dGamma*dX^2)
  set dS2 : ℤ := Int.ofNat p.dS * Int.ofNat p.dS
  set dX2 : ℤ := Int.ofNat p.dX * Int.ofNat p.dX
  set totalScaled : ℤ :=
    acc.ybBeta * (Int.ofNat p.n * dS2 * dX2) +
    (acc.ybS + sw.2) * (Int.ofNat p.n * p.dBeta * dX2) +
    sw.1 * (p.dBeta * dX2) +
    xTerm * (2 * Int.ofNat p.m * Int.ofNat p.n * Int.ofNat p.n * dS2)
  have hS0Pos : (0 : ℝ) < (p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2 :=
    mul_pos (mul_pos (mul_pos vp.hnR vp.hdBetaR) (sq_pos_of_pos vp.hdSR)) (sq_pos_of_pos vp.hdXR)
  have hTotalDiv :
      (totalScaled : ℝ) / ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2) =
      (acc.ybBeta : ℝ) / (p.dBeta : ℝ) +
      (acc.ybS : ℝ) / ((p.dS : ℝ) ^ 2) +
      (sw.2 : ℝ) / ((p.dS : ℝ) ^ 2) +
      (sw.1 : ℝ) / ((p.n : ℝ) * (p.dS : ℝ) ^ 2) +
      (xTerm : ℝ) / ((p.dGamma : ℝ) * (p.dX : ℝ) ^ 2) := by
    have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
    have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
    have hdB : (p.dBeta : ℝ) ≠ 0 := ne_of_gt vp.hdBetaR
    have hdG : (p.dGamma : ℝ) ≠ 0 := ne_of_gt vp.hdGammaR
    have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
    have hdX : (p.dX : ℝ) ≠ 0 := ne_of_gt vp.hdXR
    dsimp only [totalScaled, dS2, dX2]
    simp only [intOfNat_eq_natCast]
    push_cast
    rw [ValidParams.dBeta_eq_dGamma]
    field_simp [hn, hm, hdB, hdG, hdS, hdX]
    ring
  -- Sum hAcc + hSBox + hWBox + hXBound
  unfold LeafAccumValid at hAcc
  cases isFarkas
  · -- Feasible leaf: isFarkas = false
    simp only [Bool.false_eq_true, ↓reduceIte] at hWBox hXBound hOk ⊢
    have hSumW_split :
        (∑ l : Fin p.nm, (((Int.ofNat dual.den - sumMatchingIdx l.val acc.diagW 0 : ℤ) : ℝ) * (s l * uOf p.n s l.val))) =
        (Int.ofNat dual.den : ℝ) * (∑ l : Fin p.nm, s l * uOf p.n s l.val) -
          (∑ l : Fin p.nm, ((sumMatchingIdx l.val acc.diagW 0 : ℤ) : ℝ) * (s l * uOf p.n s l.val)) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => by push_cast; ring
    have hSumS_neg :
        (∑ l : Fin p.nm,
          -((sumMatchingIdx l.val acc.diagS (sumTTerms p.n l.val acc.tTerms acc.simplexTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) * s l) =
        -(∑ l : Fin p.nm,
          ((sumMatchingIdx l.val acc.diagS (sumTTerms p.n l.val acc.tTerms acc.simplexTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) * s l) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l _ => by ring
    rw [hSumW_split] at hWBox
    rw [hSumS_neg] at hSBox
    have hQ_le_tot :
        (Int.ofNat dual.den : ℝ) * ((∑ k : Fin p.nm, s k * uOf p.n s k.val) + alphaReal p * xbar ^ 2) ≤
        (totalScaled : ℝ) / ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2) := by
      linarith
    have hIntLe : totalScaled * Int.ofNat p.r2Den ≤
        p.r2Num * (Int.ofNat dual.den * Int.ofNat p.n * p.dBeta * dS2 * dX2) := by
      simpa only [totalScaled, sw, acc, xTerm, xBox, rX, dS2, dX2, Bool.false_eq_true, ↓reduceIte] using
        (intLe_iff _ _).mp hOk
    have hTotLeR2 :
        (totalScaled : ℝ) / ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2) ≤
        (Int.ofNat dual.den : ℝ) * r2Real p := by
      have hDen : (0 : ℝ) < (p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2 * (p.r2Den : ℝ) :=
        mul_pos hS0Pos vp.hr2DenR
      rw [← mul_le_mul_iff_left₀ hDen]
      have hr2D : (p.r2Den : ℝ) ≠ 0 := ne_of_gt vp.hr2DenR
      have hS0 : (p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2 ≠ 0 := ne_of_gt hS0Pos
      have hL : (totalScaled : ℝ) / ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2) *
          ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2 * (p.r2Den : ℝ)) =
          ((totalScaled * Int.ofNat p.r2Den : ℤ) : ℝ) := by
        simp only [intOfNat_eq_natCast]; push_cast
        have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
        have hdB : (p.dBeta : ℝ) ≠ 0 := ne_of_gt vp.hdBetaR
        have hdS : (p.dS : ℝ) ≠ 0 := ne_of_gt vp.hdSR
        have hdX : (p.dX : ℝ) ≠ 0 := ne_of_gt vp.hdXR
        field_simp [hn, hdB, hdS, hdX]
      have hR : (Int.ofNat dual.den : ℝ) * r2Real p *
          ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2 * (p.r2Den : ℝ)) =
          ((p.r2Num * (Int.ofNat dual.den * Int.ofNat p.n * p.dBeta * dS2 * dX2) : ℤ) : ℝ) := by
        unfold r2Real; dsimp only [dS2, dX2]; simp only [intOfNat_eq_natCast]; push_cast; field_simp [hr2D]
      rw [hL, hR]
      exact_mod_cast hIntLe
    exact le_of_mul_le_mul_left (le_trans hQ_le_tot hTotLeR2) hdYPos
  · -- Farkas leaf: isFarkas = true
    simp only [↓reduceIte] at hWBox hXBound hOk ⊢
    have hSumW_neg :
        (∑ l : Fin p.nm, (((0 - sumMatchingIdx l.val acc.diagW 0 : ℤ) : ℝ) * (s l * uOf p.n s l.val))) =
        -(∑ l : Fin p.nm, ((sumMatchingIdx l.val acc.diagW 0 : ℤ) : ℝ) * (s l * uOf p.n s l.val)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l _ => by push_cast; ring
    have hSumS_neg :
        (∑ l : Fin p.nm,
          -((sumMatchingIdx l.val acc.diagS (sumTTerms p.n l.val acc.tTerms acc.simplexTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) * s l) =
        -(∑ l : Fin p.nm,
          ((sumMatchingIdx l.val acc.diagS (sumTTerms p.n l.val acc.tTerms acc.simplexTerm) : ℤ) : ℝ) /
            ((p.n : ℝ) * (p.dS : ℝ)) * s l) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l _ => by ring
    rw [hSumW_neg] at hWBox
    rw [hSumS_neg] at hSBox
    have hZeroLe : (0 : ℝ) ≤ (totalScaled : ℝ) / ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2) := by
      linarith
    have hIntLt : totalScaled < 0 := by
      simpa only [totalScaled, sw, acc, xTerm, xBox, rX, dS2, dX2, ↓reduceIte] using (intLt_iff _ _).mp hOk
    have hTotNeg : (totalScaled : ℝ) / ((p.n : ℝ) * (p.dBeta : ℝ) * (p.dS : ℝ) ^ 2 * (p.dX : ℝ) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hIntLt) hS0Pos
    linarith

-- ============================================================================
-- Section 7: Recursive Tree, Interval, Partition, & Complete `verifyCert_sound`
-- ============================================================================

lemma checkTree_sound {p : CertParams} (vp : ValidParams p)
    {qs : List ℤ} {s : Fin p.nm → ℝ} {xbar : ℝ}
    (hc : InCone p qs s xbar)
    (tree : BnbTree) :
    ∀ (box : List BoxEntry) (xLo xHi : ℤ),
      InBox p box xLo xHi s xbar →
      checkTree p (buildVoronoiVecs p qs) box xLo xHi tree = true →
      (∑ k : Fin p.nm, s k * uOf p.n s k.val) + alphaReal p * xbar ^ 2 ≤ r2Real p := by
  induction tree with
  | tighten updates child ih =>
    intro box xLo xHi hb hOk
    simp only [checkTree] at hOk
    cases hUpd : applyAtomicUpdates p (buildVoronoiVecs p qs) xLo xHi box updates with
    | none => rw [hUpd] at hOk; cases hOk
    | some box' =>
      rw [hUpd] at hOk
      exact ih box' xLo xHi (applyAtomicUpdates_sound vp hc hb updates hUpd) hOk
  | splitX mid left right ihL ihR =>
    intro box xLo xHi hb hOk
    simp only [checkTree, Bool.and_eq_true, intLe_iff] at hOk
    rcases split_cover_sound (mid := (mid : ℝ) / (p.dX : ℝ)) hb.hxLo hb.hxHi with hL | hR
    · exact ihL box xLo mid ⟨hb.hLen, hb.hxLo, hL.2, hb.hCoord⟩ hOk.1.2
    · exact ihR box mid xHi ⟨hb.hLen, hR.1, hb.hxHi, hb.hCoord⟩ hOk.2
  | splitS k mid left right ihL ihR =>
    intro box xLo xHi hb hOk
    simp only [checkTree] at hOk
    cases hK : Nat.ble p.nm k with
    | true => rw [hK] at hOk; cases hOk
    | false =>
      rw [hK] at hOk
      have hkLt : k < p.nm := by
        rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at hK; cases hK
      let kFin : Fin p.nm := ⟨k, hkLt⟩
      dsimp only at hOk
      rcases hE : listGetD box k (0, 0, 0, 0) with ⟨sl, sh, ul, uh⟩
      rw [hE] at hOk
      simp only [Bool.and_eq_true, intLe_iff] at hOk
      have hkC := hb.hCoord kFin
      rw [hE] at hkC
      rcases split_cover_sound (mid := (mid : ℝ) / (p.dS : ℝ)) hkC.1 hkC.2.1 with hL | hR
      · refine ihL (listSet box k (sl, mid, ul, uh)) xLo xHi ?_ hOk.1.2
        refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun l => ?_⟩
        by_cases hlk : l.val = k
        · have hlEq : l = kFin := Fin.ext hlk; subst hlEq
          rw [listGetD_listSet_eq box k (by rw [hb.hLen]; exact hkLt)]
          exact ⟨hkC.1, hL.2, hkC.2.2.1, hkC.2.2.2⟩
        · rw [listGetD_listSet_ne box k l.val hlk]; exact hb.hCoord l
      · refine ihR (listSet box k (mid, sh, ul, uh)) xLo xHi ?_ hOk.2
        refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun l => ?_⟩
        by_cases hlk : l.val = k
        · have hlEq : l = kFin := Fin.ext hlk; subst hlEq
          rw [listGetD_listSet_eq box k (by rw [hb.hLen]; exact hkLt)]
          exact ⟨hR.1, hkC.2.1, hkC.2.2.1, hkC.2.2.2⟩
        · rw [listGetD_listSet_ne box k l.val hlk]; exact hb.hCoord l
  | splitU k mid left right ihL ihR =>
    intro box xLo xHi hb hOk
    simp only [checkTree] at hOk
    cases hK : Nat.ble p.nm k with
    | true => rw [hK] at hOk; cases hOk
    | false =>
      rw [hK] at hOk
      have hkLt : k < p.nm := by
        rw [← not_le]; intro hle; rw [Nat.ble_eq.mpr hle] at hK; cases hK
      let kFin : Fin p.nm := ⟨k, hkLt⟩
      dsimp only at hOk
      rcases hE : listGetD box k (0, 0, 0, 0) with ⟨sl, sh, ul, uh⟩
      rw [hE] at hOk
      simp only [Bool.and_eq_true, intLe_iff] at hOk
      have hkC := hb.hCoord kFin
      rw [hE] at hkC
      rcases split_cover_sound (mid := (mid : ℝ) / (p.dS : ℝ)) hkC.2.2.1 hkC.2.2.2 with hL | hR
      · refine ihL (listSet box k (sl, sh, ul, mid)) xLo xHi ?_ hOk.1.2
        refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun l => ?_⟩
        by_cases hlk : l.val = k
        · have hlEq : l = kFin := Fin.ext hlk; subst hlEq
          rw [listGetD_listSet_eq box k (by rw [hb.hLen]; exact hkLt)]
          exact ⟨hkC.1, hkC.2.1, hkC.2.2.1, hL.2⟩
        · rw [listGetD_listSet_ne box k l.val hlk]; exact hb.hCoord l
      · refine ihR (listSet box k (sl, sh, mid, uh)) xLo xHi ?_ hOk.2
        refine ⟨by rw [listSet_length, hb.hLen], hb.hxLo, hb.hxHi, fun l => ?_⟩
        by_cases hlk : l.val = k
        · have hlEq : l = kFin := Fin.ext hlk; subst hlEq
          rw [listGetD_listSet_eq box k (by rw [hb.hLen]; exact hkLt)]
          exact ⟨hkC.1, hkC.2.1, hR.1, hkC.2.2.2⟩
        · rw [listGetD_listSet_ne box k l.val hlk]; exact hb.hCoord l
  | leafInfeasBox =>
    intro box xLo xHi hb hOk
    exact False.elim (isBoxEmpty_sound vp hc hb hOk)
  | leafInfeasFarkas dual =>
    intro box xLo xHi hb hOk
    simp only [checkTree] at hOk
    split_ifs at hOk with hEmp
    · exact False.elim (isBoxEmpty_sound vp hc hb hEmp)
    · simp only [Bool.and_eq_true] at hOk
      have hF := checkLeafDual_sound vp hc hb hOk.1 dual true hOk.2
      simp only [↓reduceIte] at hF
  | leafFeas dual =>
    intro box xLo xHi hb hOk
    simp only [checkTree, Bool.and_eq_true] at hOk
    have hRes := checkLeafDual_sound vp hc hb hOk.1 dual false hOk.2
    simpa only [Bool.false_eq_true, ↓reduceIte] using hRes

/-- Clean contiguous-partition coverage without empty-tail ambiguity. -/
lemma checkPartition_covers {p : CertParams} (vp : ValidParams p)
    (ivs : List IntervalCert) (hPart : checkPartition p ivs = true)
    {xbar : ℝ} (hx0 : 0 ≤ xbar) (hx1 : xbar ≤ 1 / (2 * (p.m : ℝ))) :
    ∃ iv ∈ ivs, (iv.xLo : ℝ) / (p.dX : ℝ) ≤ xbar ∧ xbar ≤ (iv.xHi : ℝ) / (p.dX : ℝ) := by
  unfold checkPartition at hPart
  cases ivs with
  | nil => cases hPart
  | cons hd tl =>
    suffices hGo : ∀ (prev : ℤ) (xs : List IntervalCert),
        xs ≠ [] →
        checkPartition.go p prev xs = true →
        (prev : ℝ) / (p.dX : ℝ) ≤ xbar →
        xbar ≤ 1 / (2 * (p.m : ℝ)) →
        ∃ iv ∈ xs, (iv.xLo : ℝ) / (p.dX : ℝ) ≤ xbar ∧ xbar ≤ (iv.xHi : ℝ) / (p.dX : ℝ) by
      exact hGo 0 (hd :: tl) (List.cons_ne_nil _ _) hPart (by simpa using hx0) hx1
    intro prev xs
    induction xs generalizing prev with
    | nil => intro hne; exact absurd rfl hne
    | cons iv rest ih =>
      intro _ hGo hPrev hEnd
      simp only [checkPartition.go, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGo
      have hxLoEq : iv.xLo = prev := hGo.1.1
      cases rest with
      | nil =>
        simp only [checkPartition.go, beq_iff_eq] at hGo
        have hxHiEq : (iv.xHi : ℝ) / (p.dX : ℝ) = 1 / (2 * (p.m : ℝ)) := by
          have hdX : (p.dX : ℝ) ≠ 0 := ne_of_gt vp.hdXR
          have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
          have hR : (iv.xHi : ℝ) * (2 * (p.m : ℝ)) = (p.dX : ℝ) := by exact_mod_cast hGo.2
          field_simp [hdX, hm]; linarith
        exact ⟨iv, List.mem_cons_self, hxLoEq ▸ hPrev, hxHiEq.symm ▸ hEnd⟩
      | cons iv2 rest2 =>
        by_cases hle : xbar ≤ (iv.xHi : ℝ) / (p.dX : ℝ)
        · exact ⟨iv, List.mem_cons_self, hxLoEq ▸ hPrev, hle⟩
        · have hge : (iv.xHi : ℝ) / (p.dX : ℝ) ≤ xbar := le_of_not_ge hle
          rcases ih iv.xHi (List.cons_ne_nil _ _) hGo.2 hge hEnd with ⟨iv', hMem, hL, hU⟩
          exact ⟨iv', List.mem_cons_of_mem _ hMem, hL, hU⟩

/-- **MAIN END-TO-END COVERING SOUNDNESS THEOREM**:
If `LeanCoverings.verifyCert cert = true`, then EVERY point `x` in the Voronoi cell
`V(0)` of `L_{n,m}(c)` satisfies `Q_c(x) ≤ r2Num / r2Den`! -/
theorem verifyCert_sound (cert : ExactCert) (hOk : verifyCert cert = true) :
    ∀ x : Fin cert.params.n → ℝ,
      IsInVoronoi cert.params.n cert.params.m (cReal cert.params) x →
      Q_c (cReal cert.params) x ≤ r2Real cert.params := by
  simp only [verifyCert, Bool.and_eq_true] at hOk
  have vp := validParams_of_checkParams hOk.1.1
  intro x hxVor
  -- Step 1: Apply Mathlib Voronoi symmetry reduction to get ordered cone point `(s, xbar)`
  rcases voronoi_symmetry_reduction vp.hn (by have := vp.hm; omega) vp.hpd hxVor with
    ⟨s, xbar, hs_nn, hs_sum, ⟨hx0, hx1⟩, hQ_eq, hStepVor⟩
  -- Step 2: Locate the covering sub-interval `iv ∈ cert.intervals` containing `xbar`
  rcases checkPartition_covers vp cert.intervals hOk.1.2 hx0 hx1 with ⟨iv, hIvMem, hxLo, hxHi⟩
  -- Step 3: Extract `checkInterval cert.params iv = true`
  have hIvOk : checkInterval cert.params iv = true :=
    List.all_eq_true.mp hOk.2 iv hIvMem
  unfold checkInterval at hIvOk
  cases hHdr : (iv.xLo < 0 || iv.xLo > iv.xHi || iv.qShifts.length != cert.params.nm) with
  | true => rw [hHdr] at hIvOk; cases hIvOk
  | false =>
    rw [hHdr] at hIvOk
    dsimp only at hIvOk
    have hqLen : iv.qShifts.length = cert.params.nm := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hHdr
      exact hHdr.2
    -- Build `InCone` from `hStepVor`
    have hCone : InCone cert.params iv.qShifts s xbar := by
      refine ⟨hqLen, hs_nn, hs_sum, fun j => ?_⟩
      rw [listGetD_buildVoronoiVecs cert.params iv.qShifts j.val (by rw [hqLen]; exact j.isLt)]
      dsimp only
      set q := listGetD iv.qShifts j.val 0
      rw [vp.gammaNumAt_cast j.val q, vp.betaNumAt_cast j.val (by have := j.isLt; unfold CertParams.nm at this; omega) q]
      simpa only [uOf, tReal, alphaReal] using hStepVor j q
    -- Verify root box and B&B tree
    cases hRoot : verifyAndBuildRootBox cert.params (buildVoronoiVecs cert.params iv.qShifts)
        iv.xLo iv.xHi iv.rootSHi iv.rootSDuals iv.rootUHi iv.rootUDuals with
    | none => rw [hRoot] at hIvOk; cases hIvOk
    | some rootBox =>
      rw [hRoot] at hIvOk
      have hBox := verifyAndBuildRootBox_sound vp hCone hxLo hxHi
        iv.rootSHi iv.rootSDuals iv.rootUHi iv.rootUDuals rootBox hRoot
      have hBound := checkTree_sound vp hCone iv.tree rootBox iv.xLo iv.xHi hBox hIvOk
      rw [hQ_eq]
      exact hBound

-- ============================================================================
-- Section 8: Shortest-Vector (`checkLambda1SqLb`) & Strict Beat Soundness
-- ============================================================================

lemma floorNegDiv_spec (jm n : ℕ) (hn : 0 < n) :
    floorNegDiv jm n * Int.ofNat n ≤ -(Int.ofNat jm) ∧
    -(Int.ofNat jm) < (floorNegDiv jm n + 1) * Int.ofNat n := by
  unfold floorNegDiv
  have hdiv : (jm : ℤ) = (n : ℤ) * ((jm / n : ℕ) : ℤ) + ((jm % n : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod jm n).symm
  have hmod : ((jm % n : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast Nat.mod_lt jm hn
  have hmod0 : (0 : ℤ) ≤ ((jm % n : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (jm % n)
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  simp only [intOfNat_eq_natCast]
  split_ifs with h0
  · have hrem : ((jm % n : ℕ) : ℤ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
    constructor <;> nlinarith
  · have hrem : (0 : ℤ) < ((jm % n : ℕ) : ℤ) := by
      have hne : jm % n ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      exact_mod_cast Nat.pos_of_ne_zero hne
    rw [Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith

lemma checkLambda1SqLb_sound (p : CertParams) (lamNum : ℤ) (lamDen : ℕ)
    (hOk : checkLambda1SqLb p lamNum lamDen = true) :
    ∀ v : Fin p.n → ℝ, IsLatticeVec p.n p.m v → v ≠ 0 →
      (lamNum : ℝ) / (lamDen : ℝ) ≤ Q_c (cReal p) v := by
  unfold checkLambda1SqLb at hOk
  split at hOk
  · cases hOk
  rename_i hBad
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hBad
  have vp := validParams_of_checkParams (by cases h : checkParams p <;> simp_all)
  have hlamDenPos : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBad.2)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  have hOk2 : (lamNum : ℝ) / (lamDen : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hlamDenPos]
    have h : lamNum ≤ 2 * Int.ofNat lamDen := hOk.1.1
    exact_mod_cast h
  have hOkJ0 : (lamNum : ℝ) / (lamDen : ℝ) ≤ (p.n : ℝ) * (1 + (p.n : ℝ) * cReal p) / (p.m : ℝ) ^ 2 := by
    have h : lamNum * Int.ofNat (p.cDen * p.m * p.m) ≤ Int.ofNat lamDen * p.alphaNum := hOk.1.2
    have hR : (lamNum : ℝ) * ((p.cDen : ℝ) * (p.m : ℝ) * (p.m : ℝ)) ≤ (lamDen : ℝ) * (p.alphaNum : ℝ) := by
      exact_mod_cast h
    have hDen : (0 : ℝ) < (lamDen : ℝ) * (p.cDen : ℝ) * (p.m : ℝ) ^ 2 :=
      mul_pos (mul_pos hlamDenPos vp.hcDenR) (sq_pos_of_pos vp.hmR)
    rw [← mul_le_mul_iff_left₀ hDen]
    have hlD : (lamDen : ℝ) ≠ 0 := ne_of_gt hlamDenPos
    have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
    have hc : (p.cDen : ℝ) ≠ 0 := ne_of_gt vp.hcDenR
    have hL : (lamNum : ℝ) / (lamDen : ℝ) * ((lamDen : ℝ) * (p.cDen : ℝ) * (p.m : ℝ) ^ 2) =
        (lamNum : ℝ) * ((p.cDen : ℝ) * (p.m : ℝ) * (p.m : ℝ)) := by field_simp [hlD]
    have hRR : (p.n : ℝ) * (1 + (p.n : ℝ) * cReal p) / (p.m : ℝ) ^ 2 *
        ((lamDen : ℝ) * (p.cDen : ℝ) * (p.m : ℝ) ^ 2) =
        (lamDen : ℝ) * (p.alphaNum : ℝ) := by
      have ha : (p.n : ℝ) * (1 + (p.n : ℝ) * cReal p) = (p.alphaNum : ℝ) / (p.cDen : ℝ) :=
        vp.alphaNum_cast.symm
      rw [ha]; field_simp [hm, hc]
    linarith
  -- Extract step-vector check from `checkLambda1SqLb.checkJ`
  have hCheckJ : ∀ (rem j0 : ℕ),
      checkLambda1SqLb.checkJ p lamNum (Int.ofNat lamDen)
        (Int.ofNat (p.cDen * p.m * p.m * p.n)) rem j0 = true →
      ∀ j : ℕ, j0 ≤ j → j < j0 + rem →
        let q0 := floorNegDiv (j * p.m) p.n
        (∀ q ∈ ([q0, q0 + 1] : List ℤ),
          lamNum * Int.ofNat (p.cDen * p.m * p.m * p.n) ≤
            Int.ofNat lamDen * (Int.ofNat (p.cDen * p.m * p.m * j * (p.n - j)) +
              p.detGNum * (q * Int.ofNat p.n + Int.ofNat (j * p.m)) *
                (q * Int.ofNat p.n + Int.ofNat (j * p.m)))) := by
    intro rem
    induction rem with
    | zero => intro j0 _ j h1 h2; omega
    | succ rem' ih =>
      intro j0 hJ j h1 h2
      simp only [checkLambda1SqLb.checkJ, Bool.and_eq_true, intLe_iff] at hJ
      by_cases hEq : j = j0
      · subst hEq
        intro q0 q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hJ.1.1
        · rcases List.mem_cons.mp hq' with rfl | hq''
          · exact hJ.1.2
          · cases hq''
      · exact ih (j0 + 1) hJ.2 j (by omega) (by omega)
  have hAllJ := hCheckJ p.nm 1 hOk.2
  refine lambda1_sq_lower_bound vp.hn (by have := vp.hm; omega) vp.hpd hOk2 hOkJ0 ?_
  intro j hj1 hjLt
  have hJBounds := hAllJ j hj1 (by unfold CertParams.nm; omega)
  set q0 := floorNegDiv (j * p.m) p.n
  have hqSpec := floorNegDiv_spec (j * p.m) p.n vp.hn0
  have hqL : (q0 : ℝ) ≤ -((j : ℝ) * (p.m : ℝ) / (p.n : ℝ)) := by
    have h1 : (q0 : ℝ) * (p.n : ℝ) ≤ -((j : ℝ) * (p.m : ℝ)) := by
      have h := hqSpec.1
      have hR : (q0 : ℝ) * (p.n : ℝ) ≤ -(((j * p.m : ℕ) : ℝ)) := by exact_mod_cast h
      simpa [Nat.cast_mul] using hR
    rw [← neg_div, le_div_iff₀ vp.hnR]
    exact h1
  have hqU : -((j : ℝ) * (p.m : ℝ) / (p.n : ℝ)) ≤ (q0 : ℝ) + 1 := by
    have h1 : -((j : ℝ) * (p.m : ℝ)) ≤ ((q0 : ℝ) + 1) * (p.n : ℝ) := by
      have h := le_of_lt hqSpec.2
      have hR : -(((j * p.m : ℕ) : ℝ)) ≤ (((q0 + 1 : ℤ) : ℝ) * (p.n : ℝ)) := by exact_mod_cast h
      simpa [Nat.cast_mul, Int.cast_add] using hR
    rw [← neg_div, div_le_iff₀ vp.hnR]
    exact h1
  have hToReal : ∀ q : ℤ,
      lamNum * Int.ofNat (p.cDen * p.m * p.m * p.n) ≤
        Int.ofNat lamDen * (Int.ofNat (p.cDen * p.m * p.m * j * (p.n - j)) +
          p.detGNum * (q * Int.ofNat p.n + Int.ofNat (j * p.m)) *
            (q * Int.ofNat p.n + Int.ofNat (j * p.m))) →
      (lamNum : ℝ) / (lamDen : ℝ) ≤
        (j : ℝ) * ((p.n : ℝ) - (j : ℝ)) / (p.n : ℝ) +
          (p.n : ℝ) * (1 + (p.n : ℝ) * cReal p) * ((q : ℝ) / (p.m : ℝ) + (j : ℝ) / (p.n : ℝ)) ^ 2 := by
    intro q hInt
    have hR : (lamNum : ℝ) * ((p.cDen : ℝ) * (p.m : ℝ) * (p.m : ℝ) * (p.n : ℝ)) ≤
        (lamDen : ℝ) * (((p.cDen : ℝ) * (p.m : ℝ) * (p.m : ℝ) * (j : ℝ) * ((p.n - j : ℕ) : ℝ)) +
          (p.detGNum : ℝ) * ((q : ℝ) * (p.n : ℝ) + (j : ℝ) * (p.m : ℝ)) *
            ((q : ℝ) * (p.n : ℝ) + (j : ℝ) * (p.m : ℝ))) := by exact_mod_cast hInt
    have hSub : ((p.n - j : ℕ) : ℝ) = (p.n : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hjLt)
    rw [hSub] at hR
    have hDen : (0 : ℝ) < (lamDen : ℝ) * (p.cDen : ℝ) * (p.m : ℝ) ^ 2 * (p.n : ℝ) :=
      mul_pos (mul_pos (mul_pos hlamDenPos vp.hcDenR) (sq_pos_of_pos vp.hmR)) vp.hnR
    rw [← mul_le_mul_iff_left₀ hDen]
    have hlD : (lamDen : ℝ) ≠ 0 := ne_of_gt hlamDenPos
    have hc : (p.cDen : ℝ) ≠ 0 := ne_of_gt vp.hcDenR
    have hm : (p.m : ℝ) ≠ 0 := ne_of_gt vp.hmR
    have hn : (p.n : ℝ) ≠ 0 := ne_of_gt vp.hnR
    rw [← vp.detGNum_cast]
    have hL : (lamNum : ℝ) / (lamDen : ℝ) * ((lamDen : ℝ) * (p.cDen : ℝ) * (p.m : ℝ) ^ 2 * (p.n : ℝ)) =
        (lamNum : ℝ) * ((p.cDen : ℝ) * (p.m : ℝ) * (p.m : ℝ) * (p.n : ℝ)) := by field_simp [hlD]
    have hRR : ((j : ℝ) * ((p.n : ℝ) - (j : ℝ)) / (p.n : ℝ) +
          (p.n : ℝ) * ((p.detGNum : ℝ) / (p.cDen : ℝ)) * ((q : ℝ) / (p.m : ℝ) + (j : ℝ) / (p.n : ℝ)) ^ 2) *
          ((lamDen : ℝ) * (p.cDen : ℝ) * (p.m : ℝ) ^ 2 * (p.n : ℝ)) =
        (lamDen : ℝ) * (((p.cDen : ℝ) * (p.m : ℝ) * (p.m : ℝ) * (j : ℝ) * ((p.n : ℝ) - (j : ℝ))) +
          (p.detGNum : ℝ) * ((q : ℝ) * (p.n : ℝ) + (j : ℝ) * (p.m : ℝ)) *
            ((q : ℝ) * (p.n : ℝ) + (j : ℝ) * (p.m : ℝ))) := by
      field_simp [hc, hm, hn]
    linarith
  exact ⟨q0, hqL, hqU,
    hToReal q0 (hJBounds q0 List.mem_cons_self),
    hToReal (q0 + 1) (hJBounds (q0 + 1) (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- Soundness of `checkGammaSqBeat`: certifies strict packing-covering beat over `ℝ`. -/
theorem checkGammaSqBeat_sound (p : CertParams) (lamNum : ℤ) (lamDen : ℕ)
    (baseNum : ℤ) (baseDen : ℕ)
    (hOk : checkGammaSqBeat p lamNum lamDen baseNum baseDen = true)
    {R2 lam1Sq : ℝ} (hR2 : R2 ≤ r2Real p) (hLam : (lamNum : ℝ) / (lamDen : ℝ) ≤ lam1Sq) :
    4 * R2 / lam1Sq < (baseNum : ℝ) / (baseDen : ℝ) := by
  unfold checkGammaSqBeat at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  have vp := validParams_of_checkParams (by
    have hL := hOk.1.2
    unfold checkLambda1SqLb at hL
    split at hL
    · cases hL
    rename_i hBad
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hBad
    cases h : checkParams p <;> simp_all)
  have hlamNPos : (0 : ℝ) < (lamNum : ℝ) := Int.cast_pos.mpr hOk.1.1.1.1
  have hlamDPos : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr (by have := hOk.1.1.1.2; omega)
  have hbaseDPos : (0 : ℝ) < (baseDen : ℝ) := Nat.cast_pos.mpr (by have := hOk.1.1.2; omega)
  have hlamQPos : (0 : ℝ) < (lamNum : ℝ) / (lamDen : ℝ) := div_pos hlamNPos hlamDPos
  have hlam1Pos : (0 : ℝ) < lam1Sq := lt_of_lt_of_le hlamQPos hLam
  have hR2Pos : (0 : ℝ) < r2Real p := div_pos (Int.cast_pos.mpr vp.hr2Num) vp.hr2DenR
  have hMono : 4 * R2 / lam1Sq ≤ 4 * r2Real p / ((lamNum : ℝ) / (lamDen : ℝ)) := by
    rw [div_le_div_iff₀ hlam1Pos hlamQPos]
    have h1 : 4 * R2 ≤ 4 * r2Real p := by linarith
    calc 4 * R2 * ((lamNum : ℝ) / (lamDen : ℝ))
        ≤ 4 * r2Real p * ((lamNum : ℝ) / (lamDen : ℝ)) := mul_le_mul_of_nonneg_right h1 (le_of_lt hlamQPos)
      _ ≤ 4 * r2Real p * lam1Sq := mul_le_mul_of_nonneg_left hLam (by linarith)
  have hStrict : 4 * r2Real p / ((lamNum : ℝ) / (lamDen : ℝ)) < (baseNum : ℝ) / (baseDen : ℝ) := by
    have hInt : 4 * p.r2Num * Int.ofNat lamDen * Int.ofNat baseDen <
        baseNum * Int.ofNat p.r2Den * lamNum := hOk.2
    have hR : 4 * (p.r2Num : ℝ) * (lamDen : ℝ) * (baseDen : ℝ) <
        (baseNum : ℝ) * (p.r2Den : ℝ) * (lamNum : ℝ) := by exact_mod_cast hInt
    have hDen : (0 : ℝ) < (p.r2Den : ℝ) * (lamNum : ℝ) * (baseDen : ℝ) :=
      mul_pos (mul_pos vp.hr2DenR hlamNPos) hbaseDPos
    rw [← mul_lt_mul_iff_left₀ hDen]
    unfold r2Real
    have hr2D : (p.r2Den : ℝ) ≠ 0 := ne_of_gt vp.hr2DenR
    have hlN : (lamNum : ℝ) ≠ 0 := ne_of_gt hlamNPos
    have hlD : (lamDen : ℝ) ≠ 0 := ne_of_gt hlamDPos
    have hbD : (baseDen : ℝ) ≠ 0 := ne_of_gt hbaseDPos
    have hL : 4 * ((p.r2Num : ℝ) / (p.r2Den : ℝ)) / ((lamNum : ℝ) / (lamDen : ℝ)) *
        ((p.r2Den : ℝ) * (lamNum : ℝ) * (baseDen : ℝ)) =
        4 * (p.r2Num : ℝ) * (lamDen : ℝ) * (baseDen : ℝ) := by field_simp [hr2D, hlN, hlD]
    have hRR : (baseNum : ℝ) / (baseDen : ℝ) * ((p.r2Den : ℝ) * (lamNum : ℝ) * (baseDen : ℝ)) =
        (baseNum : ℝ) * (p.r2Den : ℝ) * (lamNum : ℝ) := by field_simp [hbD]
    linarith
  exact lt_of_le_of_lt hMono hStrict

/-- Exact squared covering thickness `Θ(L_{n,m}(c))² = V_n² · (m² / det(G)) · (R²)ⁿ`. -/
noncomputable def thetaSqReal (n m : ℕ) (c R2 : ℝ) : ℝ :=
  if n % 2 = 0 then
    (Real.pi ^ n / ((factNat (n / 2) : ℝ) ^ 2)) * ((m : ℝ) ^ 2 / (gramMatrix n c).det) * R2 ^ n
  else
    ((2 ^ (n + 1) : ℝ) * Real.pi ^ (n - 1) / ((oddDoubleFactNat n : ℝ) ^ 2)) *
      ((m : ℝ) ^ 2 / (gramMatrix n c).det) * R2 ^ n

private lemma factNat_pos (k : ℕ) : 0 < factNat k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

private lemma oddDoubleFactNat_pos (n : ℕ) : 0 < oddDoubleFactNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact Nat.zero_lt_one
    | 1 => exact Nat.zero_lt_one
    | k + 2 => exact Nat.mul_pos (by omega) (ih k (by omega))

/-- Soundness of `checkThetaSqBeat`: certifies strict covering thickness beat over `ℝ`
using Mathlib's `Real.pi_lt_d6` and `det_gramMatrix`. -/
theorem checkThetaSqBeat_sound (p : CertParams) (piNum : ℤ) (piDen : ℕ)
    (baseNum : ℤ) (baseDen : ℕ)
    (hOk : checkThetaSqBeat p piNum piDen baseNum baseDen = true)
    {R2 : ℝ} (hR2_nn : 0 ≤ R2) (hR2 : R2 ≤ r2Real p) :
    thetaSqReal p.n p.m (cReal p) R2 < (baseNum : ℝ) / (baseDen : ℝ) := by
  unfold checkThetaSqBeat at hOk
  split at hOk
  · cases hOk
  rename_i hBad
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, not_or] at hBad
  have vp := validParams_of_checkParams (by cases h : checkParams p <;> simp_all)
  have hpiNPos : (0 : ℝ) < (piNum : ℝ) := Int.cast_pos.mpr (by omega)
  have hpiDPos : (0 : ℝ) < (piDen : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBad.1.1.2)
  have hbaseDPos : (0 : ℝ) < (baseDen : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBad.1.2)
  have hpiGe : (3141593 : ℝ) / 1000000 ≤ (piNum : ℝ) / (piDen : ℝ) := by
    have hPiInt : 3141593 * Int.ofNat piDen ≤ piNum * 1000000 := by
      have hT : intLe (3141593 * Int.ofNat piDen) (piNum * 1000000) = true := by
        cases h : intLe (3141593 * Int.ofNat piDen) (piNum * 1000000) <;> simp_all
      exact (intLe_iff _ _).mp hT
    have hR : (3141593 : ℝ) * (piDen : ℝ) ≤ (piNum : ℝ) * 1000000 := by exact_mod_cast hPiInt
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000) hpiDPos]
    linarith
  have hpiLt : Real.pi < (piNum : ℝ) / (piDen : ℝ) := by
    have h6 : Real.pi < 3141593 / 1000000 := by
      have h := Real.pi_lt_d6; norm_num at h ⊢; exact h
    exact lt_of_lt_of_le h6 hpiGe
  have hR2Pos : 0 < r2Real p := div_pos (Int.cast_pos.mpr vp.hr2Num) vp.hr2DenR
  have hR2Pow : R2 ^ p.n ≤ (r2Real p) ^ p.n := pow_le_pow_left₀ hR2_nn hR2 p.n
  have hCovPos : 0 < (p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det := by
    rw [det_gramMatrix]
    exact div_pos (sq_pos_of_pos vp.hmR) vp.hpd
  have hCovEq : (p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det =
      ((p.m : ℝ) ^ 2 * (p.cDen : ℝ)) / (p.detGNum : ℝ) := by
    rw [det_gramMatrix, ← vp.detGNum_cast]
    have hc : (p.cDen : ℝ) ≠ 0 := ne_of_gt vp.hcDenR
    have hd : (p.detGNum : ℝ) ≠ 0 := ne_of_gt vp.hdetGR
    field_simp [hc, hd]
  unfold thetaSqReal
  split at hOk
  · rename_i hEven
    have hEven' : p.n % 2 = 0 := beq_iff_eq.mp hEven
    simp only [hEven', ↓reduceIte]
    simp only [decide_eq_true_eq] at hOk
    have hfPos : (0 : ℝ) < (factNat (p.n / 2) : ℝ) := Nat.cast_pos.mpr (factNat_pos _)
    have hpiPow : Real.pi ^ p.n < ((piNum : ℝ) / (piDen : ℝ)) ^ p.n :=
      pow_lt_pow_left₀ hpiLt (le_of_lt Real.pi_pos) (by have := vp.hn; omega)
    have h1 : (Real.pi ^ p.n / ((factNat (p.n / 2) : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * R2 ^ p.n ≤
        (Real.pi ^ p.n / ((factNat (p.n / 2) : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * (r2Real p) ^ p.n := by
      gcongr
    have h2 : (Real.pi ^ p.n / ((factNat (p.n / 2) : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * (r2Real p) ^ p.n <
        (((piNum : ℝ) / (piDen : ℝ)) ^ p.n / ((factNat (p.n / 2) : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * (r2Real p) ^ p.n := by
      gcongr
    have h3 : (((piNum : ℝ) / (piDen : ℝ)) ^ p.n / ((factNat (p.n / 2) : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * (r2Real p) ^ p.n <
        (baseNum : ℝ) / (baseDen : ℝ) := by
      rw [hCovEq]
      set lhsDenR : ℝ := (piDen : ℝ) ^ p.n * ((factNat (p.n / 2) : ℝ) * (factNat (p.n / 2) : ℝ)) *
          (p.detGNum : ℝ) * (p.r2Den : ℝ) ^ p.n
      have hLhsDenPos : 0 < lhsDenR :=
        mul_pos (mul_pos (mul_pos (pow_pos hpiDPos p.n) (mul_pos hfPos hfPos)) vp.hdetGR)
          (pow_pos vp.hr2DenR p.n)
      have hDen : 0 < lhsDenR * (baseDen : ℝ) := mul_pos hLhsDenPos hbaseDPos
      rw [← mul_lt_mul_iff_left₀ hDen]
      have hpiD : (piDen : ℝ) ≠ 0 := ne_of_gt hpiDPos
      have hf : (factNat (p.n / 2) : ℝ) ≠ 0 := ne_of_gt hfPos
      have hdG : (p.detGNum : ℝ) ≠ 0 := ne_of_gt vp.hdetGR
      have hr2D : (p.r2Den : ℝ) ≠ 0 := ne_of_gt vp.hr2DenR
      have hbD : (baseDen : ℝ) ≠ 0 := ne_of_gt hbaseDPos
      have hL : ((((piNum : ℝ) / (piDen : ℝ)) ^ p.n / ((factNat (p.n / 2) : ℝ) ^ 2)) *
            (((p.m : ℝ) ^ 2 * (p.cDen : ℝ)) / (p.detGNum : ℝ)) * (r2Real p) ^ p.n) *
            (lhsDenR * (baseDen : ℝ)) =
          (((piNum ^ p.n * Int.ofNat (p.m * p.m * p.cDen) * p.r2Num ^ p.n) * Int.ofNat baseDen : ℤ) : ℝ) := by
        unfold r2Real; dsimp only [lhsDenR]; rw [div_pow, div_pow]; simp only [intOfNat_eq_natCast]; push_cast
        field_simp [hpiD, hf, hdG, hr2D]
      have hR : (baseNum : ℝ) / (baseDen : ℝ) * (lhsDenR * (baseDen : ℝ)) =
          ((baseNum * (Int.ofNat (piDen ^ p.n) * (Int.ofNat (factNat (p.n / 2)) * Int.ofNat (factNat (p.n / 2))) *
            p.detGNum * Int.ofNat (p.r2Den ^ p.n)) : ℤ) : ℝ) := by
        dsimp only [lhsDenR]; simp only [intOfNat_eq_natCast]; push_cast; field_simp [hbD]
      rw [hL, hR]
      exact_mod_cast hOk
    exact lt_of_le_of_lt h1 (lt_trans h2 h3)
  · rename_i hEven
    have hOdd : p.n % 2 ≠ 0 := fun h => hEven (beq_iff_eq.mpr h)
    simp only [hOdd, ↓reduceIte]
    simp only [decide_eq_true_eq] at hOk
    have hdfPos : (0 : ℝ) < (oddDoubleFactNat p.n : ℝ) := Nat.cast_pos.mpr (oddDoubleFactNat_pos _)
    have hpiPow : Real.pi ^ (p.n - 1) < ((piNum : ℝ) / (piDen : ℝ)) ^ (p.n - 1) :=
      pow_lt_pow_left₀ hpiLt (le_of_lt Real.pi_pos) (by have := vp.hn; omega)
    have h1 : (((2 ^ (p.n + 1) : ℝ) * Real.pi ^ (p.n - 1) / ((oddDoubleFactNat p.n : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * R2 ^ p.n) ≤
        (((2 ^ (p.n + 1) : ℝ) * Real.pi ^ (p.n - 1) / ((oddDoubleFactNat p.n : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * (r2Real p) ^ p.n) := by
      gcongr
    have h2 : (((2 ^ (p.n + 1) : ℝ) * Real.pi ^ (p.n - 1) / ((oddDoubleFactNat p.n : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * (r2Real p) ^ p.n) <
        (((2 ^ (p.n + 1) : ℝ) * ((piNum : ℝ) / (piDen : ℝ)) ^ (p.n - 1) / ((oddDoubleFactNat p.n : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * (r2Real p) ^ p.n) := by
      gcongr
    have h3 : (((2 ^ (p.n + 1) : ℝ) * ((piNum : ℝ) / (piDen : ℝ)) ^ (p.n - 1) / ((oddDoubleFactNat p.n : ℝ) ^ 2)) *
          ((p.m : ℝ) ^ 2 / (gramMatrix p.n (cReal p)).det) * (r2Real p) ^ p.n) <
        (baseNum : ℝ) / (baseDen : ℝ) := by
      rw [hCovEq]
      set lhsDenR : ℝ := (piDen : ℝ) ^ (p.n - 1) * ((oddDoubleFactNat p.n : ℝ) * (oddDoubleFactNat p.n : ℝ)) *
          (p.detGNum : ℝ) * (p.r2Den : ℝ) ^ p.n
      have hLhsDenPos : 0 < lhsDenR :=
        mul_pos (mul_pos (mul_pos (pow_pos hpiDPos (p.n - 1)) (mul_pos hdfPos hdfPos)) vp.hdetGR)
          (pow_pos vp.hr2DenR p.n)
      have hDen : 0 < lhsDenR * (baseDen : ℝ) := mul_pos hLhsDenPos hbaseDPos
      rw [← mul_lt_mul_iff_left₀ hDen]
      have hpiD : (piDen : ℝ) ≠ 0 := ne_of_gt hpiDPos
      have hdf : (oddDoubleFactNat p.n : ℝ) ≠ 0 := ne_of_gt hdfPos
      have hdG : (p.detGNum : ℝ) ≠ 0 := ne_of_gt vp.hdetGR
      have hr2D : (p.r2Den : ℝ) ≠ 0 := ne_of_gt vp.hr2DenR
      have hbD : (baseDen : ℝ) ≠ 0 := ne_of_gt hbaseDPos
      have hL : ((((2 ^ (p.n + 1) : ℝ) * ((piNum : ℝ) / (piDen : ℝ)) ^ (p.n - 1) / ((oddDoubleFactNat p.n : ℝ) ^ 2)) *
            (((p.m : ℝ) ^ 2 * (p.cDen : ℝ)) / (p.detGNum : ℝ)) * (r2Real p) ^ p.n)) *
            (lhsDenR * (baseDen : ℝ)) =
          (((Int.ofNat (2 ^ (p.n + 1)) * piNum ^ (p.n - 1) * Int.ofNat (p.m * p.m * p.cDen) * p.r2Num ^ p.n) *
            Int.ofNat baseDen : ℤ) : ℝ) := by
        unfold r2Real; dsimp only [lhsDenR]; rw [div_pow, div_pow]; simp only [intOfNat_eq_natCast]; push_cast
        field_simp [hpiD, hdf, hdG, hr2D]
      have hR : (baseNum : ℝ) / (baseDen : ℝ) * (lhsDenR * (baseDen : ℝ)) =
          ((baseNum * (Int.ofNat (piDen ^ (p.n - 1)) *
            (Int.ofNat (oddDoubleFactNat p.n) * Int.ofNat (oddDoubleFactNat p.n)) *
            p.detGNum * Int.ofNat (p.r2Den ^ p.n)) : ℤ) : ℝ) := by
        dsimp only [lhsDenR]; simp only [intOfNat_eq_natCast]; push_cast; field_simp [hbD]
      rw [hL, hR]
      exact_mod_cast hOk
    exact lt_of_le_of_lt h1 (lt_trans h2 h3)

end LatticeCoverings.OpenCoveringsBridge
