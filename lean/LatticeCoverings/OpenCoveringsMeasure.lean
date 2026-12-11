import Mathlib
import LatticeCoverings.OpenCoverings
import LatticeCoverings.OpenCoveringsBridge

/-!
# Mathlib4 Geometric Boundary Closures: Euclidean Unit-Ball Volume & Lattice Index `[L_{n,m} : ℤⁿ] = m`

Closes the two classical geometric textbook identities connecting the algebraic covering-thickness
formula `thetaSqReal` in `LatticeCoverings.OpenCoveringsBridge` directly to Mathlib4's
Lebesgue measure (`MeasureTheory.volume`) and additive subgroup index (`AddSubgroup.relIndex`):

  1. **Euclidean ball volume identity (`volume_unitBall_sq_eq`, `volume_ball_sqrt_sq_eq`):**
     For every `n : ℕ` with `1 ≤ n`, using Mathlib4's `InnerProductSpace.volume_ball_of_dim_even`
     and `InnerProductSpace.volume_ball_of_dim_odd`:
     `((MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) ^ 2`
     equals `if n % 2 = 0 then Real.pi ^ n / (factNat (n / 2) : ℝ) ^ 2
             else (2 ^ (n + 1) : ℝ) * Real.pi ^ (n - 1) / (oddDoubleFactNat n : ℝ) ^ 2`.
  2. **Lattice index `[L_{n,m} : ℤⁿ] = m` (`LnmSubgroup`, `ZSubgroup`, `LnmQuotientEquivZMod`,
     `ZSubgroup_relIndex_LnmSubgroup`):**
     Defines `LnmSubgroup n m : AddSubgroup (Fin n → ℝ)` (`v ∈ LnmSubgroup n m ↔ IsLatticeVec n m v`)
     and `ZSubgroup n : AddSubgroup (Fin n → ℝ)`, proves `ZSubgroup n ≤ LnmSubgroup n m`,
     constructs an explicit additive group isomorphism
     `(LnmSubgroup n m ⧸ (ZSubgroup n).addSubgroupOf (LnmSubgroup n m)) ≃+ ZMod m`,
     and deduces `(ZSubgroup n).relIndex (LnmSubgroup n m) = m` for all `1 ≤ n`, `1 ≤ m`.
  3. **Direct geometric covering thickness identity (`thetaSqReal_eq_measure_div_covol_sq`,
     `geomTheta_lt_of_thetaSqReal_lt`):**
     Identifies `thetaSqReal n m c R2` directly with
     `((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt R2))).toReal /
        (Real.sqrt (gramMatrix n c).det / ((ZSubgroup n).relIndex (LnmSubgroup n m) : ℝ))) ^ 2`
     and derives the unsquared geometric covering-thickness inequality directly from `thetaSqReal`.

Zero `sorry`, zero `native_decide`, standard Lean/Mathlib axioms
(`[propext, Classical.choice, Quot.sound]`) only.
-/

open MeasureTheory Metric
open scoped Nat

namespace LatticeCoverings.OpenCoveringsMeasure

open LatticeCoverings.OpenCoverings
open LatticeCoverings.OpenCoveringsBridge
open LeanCoverings

-- ============================================================================
-- Section 1: Exact Factorial & Double-Factorial Parity Identities
-- ============================================================================

/-- `LeanCoverings.factNat` agrees with Mathlib's `Nat.factorial`. -/
theorem factNat_eq_factorial (k : ℕ) : factNat k = k ! := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [factNat, Nat.factorial_succ, ih]

/-- `LeanCoverings.oddDoubleFactNat` agrees with Mathlib's `Nat.doubleFactorial` on odd numbers. -/
theorem oddDoubleFactNat_eq_doubleFactorial (k : ℕ) :
    oddDoubleFactNat (2 * k + 1) = (2 * k + 1)‼ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hEq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hEq, oddDoubleFactNat, Nat.doubleFactorial_add_two, ih]

-- ============================================================================
-- Section 2: Euclidean Ball Volume Identities via Mathlib4 `MeasureTheory.volume`
-- ============================================================================

/-- Exact squared Lebesgue volume of the unit Euclidean ball in `ℝⁿ` (`n ≥ 1`),
matching both even and odd branches of `thetaSqReal`. -/
theorem volume_unitBall_sq_eq {n : ℕ} (hn : 1 ≤ n) :
    ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) ^ 2 =
      if n % 2 = 0 then
        Real.pi ^ n / (factNat (n / 2) : ℝ) ^ 2
      else
        (2 ^ (n + 1) : ℝ) * Real.pi ^ (n - 1) / (oddDoubleFactNat n : ℝ) ^ 2 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  by_cases hEven : n % 2 = 0
  · simp only [hEven, ↓reduceIte]
    set k : ℕ := n / 2
    have hn2k : n = 2 * k := by omega
    have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2 * k := hfin.trans hn2k
    have hvol := InnerProductSpace.volume_ball_of_dim_even hk (0 : EuclideanSpace ℝ (Fin n)) 1
    rw [ENNReal.ofReal_one, one_pow, one_mul] at hvol
    have hnn : 0 ≤ Real.pi ^ k / ((k ! : ℕ) : ℝ) :=
      div_nonneg (pow_nonneg Real.pi_pos.le k) (Nat.cast_nonneg _)
    rw [hvol, ENNReal.toReal_ofReal hnn, factNat_eq_factorial k]
    rw [div_pow, ← pow_mul, mul_comm k 2, ← hn2k]
  · simp only [hEven, ↓reduceIte]
    set k : ℕ := n / 2
    have hn2k1 : n = 2 * k + 1 := by omega
    have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2 * k + 1 := hfin.trans hn2k1
    have hvol := InnerProductSpace.volume_ball_of_dim_odd hk (0 : EuclideanSpace ℝ (Fin n)) 1
    rw [ENNReal.ofReal_one, one_pow, one_mul, hfin] at hvol
    have hnn : 0 ≤ Real.pi ^ k * (2 : ℝ) ^ (k + 1) / ((n ‼ : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg (pow_nonneg Real.pi_pos.le k) (pow_nonneg (by norm_num) _))
        (Nat.cast_nonneg _)
    rw [hvol, ENNReal.toReal_ofReal hnn]
    have hdf : oddDoubleFactNat n = n ‼ := by
      rw [hn2k1, oddDoubleFactNat_eq_doubleFactorial k]
    rw [hdf, div_pow, mul_pow, ← pow_mul, ← pow_mul]
    have he1 : (k + 1) * 2 = n + 1 := by omega
    have he2 : k * 2 = n - 1 := by omega
    rw [he1, he2, mul_comm (Real.pi ^ (n - 1)) ((2 : ℝ) ^ (n + 1))]

/-- Exact squared Lebesgue volume of the Euclidean ball of radius `√R2` in `ℝⁿ` (`n ≥ 1`, `R2 ≥ 0`). -/
theorem volume_ball_sqrt_sq_eq {n : ℕ} (hn : 1 ≤ n) {R2 : ℝ} (hR2 : 0 ≤ R2) :
    ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt R2))).toReal) ^ 2 =
      ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) ^ 2 * R2 ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := EuclideanSpace.volume_ball (Fin n) (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt R2)
  have h2 := EuclideanSpace.volume_ball (Fin n) (0 : EuclideanSpace ℝ (Fin n)) 1
  rw [ENNReal.ofReal_one, one_pow, one_mul] at h2
  rw [h1, ← h2, Fintype.card_fin]
  have hrnn : 0 ≤ Real.sqrt R2 := Real.sqrt_nonneg R2
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hrnn]
  rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hR2, mul_comm]

-- ============================================================================
-- Section 3: Lattice Subgroups `ℤⁿ ≤ L_{n,m}` & Exact Index `[L_{n,m} : ℤⁿ] = m`
-- ============================================================================

/-- Additive subgroup `L_{n,m} = ℤⁿ + ℤ · (1/m) · 1` inside `Fin n → ℝ`. -/
def LnmSubgroup (n m : ℕ) : AddSubgroup (Fin n → ℝ) where
  carrier := { v | IsLatticeVec n m v }
  zero_mem' := ⟨fun _ => 0, 0, fun _ => by simp⟩
  add_mem' := by
    rintro v w ⟨zv, qv, hv⟩ ⟨zw, qw, hw⟩
    refine ⟨fun i => zv i + zw i, qv + qw, fun i => ?_⟩
    simp only [Pi.add_apply, hv i, hw i]
    push_cast
    ring
  neg_mem' := by
    intro v hv
    exact isLatticeVec_neg hv

@[simp] theorem mem_LnmSubgroup_iff (n m : ℕ) (v : Fin n → ℝ) :
    v ∈ LnmSubgroup n m ↔ IsLatticeVec n m v := Iff.rfl

/-- Standard integer lattice `ℤⁿ` inside `Fin n → ℝ`. -/
def ZSubgroup (n : ℕ) : AddSubgroup (Fin n → ℝ) where
  carrier := { v | ∃ z : Fin n → ℤ, ∀ i : Fin n, v i = (z i : ℝ) }
  zero_mem' := ⟨fun _ => 0, fun _ => by simp⟩
  add_mem' := by
    rintro v w ⟨zv, hv⟩ ⟨zw, hw⟩
    refine ⟨fun i => zv i + zw i, fun i => ?_⟩
    simp only [Pi.add_apply, hv i, hw i]
    push_cast
    rfl
  neg_mem' := by
    rintro v ⟨z, hv⟩
    refine ⟨fun i => -z i, fun i => ?_⟩
    simp only [Pi.neg_apply, hv i]
    push_cast
    rfl

@[simp] theorem mem_ZSubgroup_iff (n : ℕ) (v : Fin n → ℝ) :
    v ∈ ZSubgroup n ↔ ∃ z : Fin n → ℤ, ∀ i : Fin n, v i = (z i : ℝ) := Iff.rfl

/-- Inclusion of lattices `ℤⁿ ≤ L_{n,m}`. -/
theorem ZSubgroup_le_LnmSubgroup (n m : ℕ) : ZSubgroup n ≤ LnmSubgroup n m := by
  rintro v ⟨z, hv⟩
  exact ⟨z, 0, fun i => by simp [hv i]⟩

/-- Helper: scaling coordinate `0` of `v ∈ L_{n,m}` by `m` yields the exact integer `m * z 0 + q`. -/
private lemma mul_m_coord0_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {z : Fin n → ℤ} {q : ℤ}
    (hv : ∀ i : Fin n, v i = (z i : ℝ) + (q : ℝ) / (m : ℝ)) :
    (m : ℝ) * v ⟨0, hn⟩ = (((m : ℤ) * z ⟨0, hn⟩ + q : ℤ) : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hv ⟨0, hn⟩]
  push_cast
  field_simp [hmR]

/-- Canonical additive homomorphism `L_{n,m} →+ ZMod m` extracting `q mod m` via `⌊m · v₀⌋`. -/
noncomputable def LnmToZMod {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    LnmSubgroup n m →+ ZMod m where
  toFun v := (⌊(m : ℝ) * v.1 ⟨0, hn⟩⌋ : ZMod m)
  map_zero' := by simp
  map_add' v w := by
    rcases v.2 with ⟨zv, qv, hv⟩
    rcases w.2 with ⟨zw, qw, hw⟩
    have hv0 := mul_m_coord0_eq hn hm hv
    have hw0 := mul_m_coord0_eq hn hm hw
    have hvw : (m : ℝ) * (v.1 + w.1) ⟨0, hn⟩ =
        ((((m : ℤ) * zv ⟨0, hn⟩ + qv) + ((m : ℤ) * zw ⟨0, hn⟩ + qw) : ℤ) : ℝ) := by
      simp only [Pi.add_apply, mul_add, hv0, hw0]
      push_cast
      rfl
    change (⌊(m : ℝ) * (v.1 + w.1) ⟨0, hn⟩⌋ : ZMod m) =
      (⌊(m : ℝ) * v.1 ⟨0, hn⟩⌋ : ZMod m) + (⌊(m : ℝ) * w.1 ⟨0, hn⟩⌋ : ZMod m)
    rw [hv0, hw0, hvw, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast, Int.cast_add]

lemma LnmToZMod_apply_witness {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (v : LnmSubgroup n m) {z : Fin n → ℤ} {q : ℤ}
    (hv : ∀ i : Fin n, v.1 i = (z i : ℝ) + (q : ℝ) / (m : ℝ)) :
    LnmToZMod hn hm v = (q : ZMod m) := by
  change (⌊(m : ℝ) * v.1 ⟨0, hn⟩⌋ : ZMod m) = (q : ZMod m)
  rw [mul_m_coord0_eq hn hm hv, Int.floor_intCast]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]

lemma LnmToZMod_surjective {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Function.Surjective (LnmToZMod hn hm) := by
  have : NeZero m := ⟨by omega⟩
  intro a
  let v : Fin n → ℝ := fun _ => (a.val : ℝ) / (m : ℝ)
  have hv : IsLatticeVec n m v := ⟨fun _ => 0, (a.val : ℤ), fun _ => by simp [v]⟩
  refine ⟨⟨v, hv⟩, ?_⟩
  rw [LnmToZMod_apply_witness hn hm ⟨v, hv⟩ (z := fun _ => 0) (q := (a.val : ℤ))
    (fun _ => by simp [v])]
  simp

lemma LnmToZMod_ker_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (LnmToZMod hn hm).ker = (ZSubgroup n).addSubgroupOf (LnmSubgroup n m) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext v
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_ZSubgroup_iff]
  rcases v.2 with ⟨z, q, hv⟩
  rw [LnmToZMod_apply_witness hn hm v hv, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun i => z i + k, fun i => ?_⟩
    rw [hv i]
    push_cast
    field_simp [hmR]
  · rintro ⟨z', hz'⟩
    have h0 := hv ⟨0, hn⟩
    rw [hz' ⟨0, hn⟩] at h0
    have hmul : (m : ℝ) * ((z' ⟨0, hn⟩ : ℝ) - (z ⟨0, hn⟩ : ℝ)) = (q : ℝ) := by
      have : (z' ⟨0, hn⟩ : ℝ) - (z ⟨0, hn⟩ : ℝ) = (q : ℝ) / (m : ℝ) := by linarith
      rw [this]
      field_simp [hmR]
    have hint : ((m : ℤ) * (z' ⟨0, hn⟩ - z ⟨0, hn⟩) : ℤ) = q := by
      exact_mod_cast hmul
    exact ⟨z' ⟨0, hn⟩ - z ⟨0, hn⟩, hint.symm⟩

/-- Explicit additive group isomorphism `L_{n,m} / ℤⁿ ≃+ ZMod m` for all `1 ≤ n` and `1 ≤ m`. -/
noncomputable def LnmQuotientEquivZMod {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (LnmSubgroup n m ⧸ (ZSubgroup n).addSubgroupOf (LnmSubgroup n m)) ≃+ ZMod m :=
  (QuotientAddGroup.quotientAddEquivOfEq (LnmToZMod_ker_eq hn hm).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (LnmToZMod hn hm) (LnmToZMod_surjective hn hm))

/-- Exact lattice index `[L_{n,m} : ℤⁿ] = m` expressed as `AddSubgroup.relIndex`. -/
theorem ZSubgroup_relIndex_LnmSubgroup {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (ZSubgroup n).relIndex (LnmSubgroup n m) = m := by
  have : NeZero m := ⟨by omega⟩
  change Nat.card (LnmSubgroup n m ⧸ (ZSubgroup n).addSubgroupOf (LnmSubgroup n m)) = m
  rw [Nat.card_congr (LnmQuotientEquivZMod hn hm).toEquiv, Nat.card_zmod]

/-- Exact lattice index `[L_{n,m} : ℤⁿ] = m` expressed directly via `Nat.card` of the quotient. -/
theorem card_LnmSubgroup_quotient_ZSubgroup {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nat.card (LnmSubgroup n m ⧸ (ZSubgroup n).addSubgroupOf (LnmSubgroup n m)) = m :=
  ZSubgroup_relIndex_LnmSubgroup hn hm

/-- Exact covolume squared `covol(L_{n,m}(c))² = det(G(c)) / [L_{n,m} : ℤⁿ]² = (1 + n·c) / m²`. -/
theorem covol_sq_Lnm_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (c : ℝ) :
    (gramMatrix n c).det / (((ZSubgroup n).relIndex (LnmSubgroup n m) : ℝ) ^ 2) =
      (1 + (n : ℝ) * c) / (m : ℝ) ^ 2 := by
  rw [det_gramMatrix, ZSubgroup_relIndex_LnmSubgroup hn hm]

-- ============================================================================
-- Section 4: Direct Geometric Covering Thickness Identity & Unsquared Bound
-- ============================================================================

/-- Direct geometric identity connecting `thetaSqReal n m c R2` to Mathlib4's Lebesgue volume of
the Euclidean ball of radius `√R2` divided by the exact lattice covolume
`√(det G(c)) / [L_{n,m} : ℤⁿ]`. -/
theorem thetaSqReal_eq_measure_div_covol_sq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {c R2 : ℝ} (hpd : 0 < 1 + (n : ℝ) * c) (hR2 : 0 ≤ R2) :
    thetaSqReal n m c R2 =
      ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt R2))).toReal /
        (Real.sqrt (gramMatrix n c).det / ((ZSubgroup n).relIndex (LnmSubgroup n m) : ℝ))) ^ 2 := by
  have hdet_pos : 0 < (gramMatrix n c).det := by rw [det_gramMatrix]; exact hpd
  have hdet_ne : (gramMatrix n c).det ≠ 0 := ne_of_gt hdet_pos
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ZSubgroup_relIndex_LnmSubgroup hn hm]
  rw [div_pow, volume_ball_sqrt_sq_eq hn hR2, volume_unitBall_sq_eq hn]
  rw [div_pow, Real.sq_sqrt hdet_pos.le]
  unfold thetaSqReal
  split_ifs <;> field_simp [hdet_ne, hm_ne]

/-- Direct geometric identity connecting `thetaSqReal n m c R2` to
`(volume(ball 0 (√R2)).toReal / (√(det G(c)) / m))²`. -/
theorem thetaSqReal_eq_measure_div_det_div_m_sq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {c R2 : ℝ} (hpd : 0 < 1 + (n : ℝ) * c) (hR2 : 0 ≤ R2) :
    thetaSqReal n m c R2 =
      ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt R2))).toReal /
        (Real.sqrt (gramMatrix n c).det / (m : ℝ))) ^ 2 := by
  rw [thetaSqReal_eq_measure_div_covol_sq hn hm hpd hR2, ZSubgroup_relIndex_LnmSubgroup hn hm]

/-- Unsquared geometric covering-thickness inequality directly from `thetaSqReal n m c R2 < B²`:
`vol(B_n(√R2)) / (√(det G(c)) / [L_{n,m} : ℤⁿ]) < B`. -/
theorem geomTheta_lt_of_thetaSqReal_lt {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {c R2 B : ℝ} (hpd : 0 < 1 + (n : ℝ) * c) (hR2 : 0 ≤ R2) (hB : 0 ≤ B)
    (hLt : thetaSqReal n m c R2 < B ^ 2) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt R2))).toReal /
      (Real.sqrt (gramMatrix n c).det / ((ZSubgroup n).relIndex (LnmSubgroup n m) : ℝ)) < B := by
  rw [thetaSqReal_eq_measure_div_covol_sq hn hm hpd hR2] at hLt
  have hnn : 0 ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt R2))).toReal /
      (Real.sqrt (gramMatrix n c).det / ((ZSubgroup n).relIndex (LnmSubgroup n m) : ℝ)) :=
    div_nonneg ENNReal.toReal_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
  nlinarith

end LatticeCoverings.OpenCoveringsMeasure
