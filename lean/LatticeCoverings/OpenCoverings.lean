import Mathlib

/-!
# Machine-Checked Real-Analysis Soundness for `L_{n,m}(c)` Covering Certificates

Formalizes the complete mathematical soundness pipeline over `ℝ` (`Fin n → ℝ`, `Matrix`,
and Mathlib's `Real.pi_lt_d6`) in Lean 4.36.0 with **0 `sorry`**, **0 `native_decide`**,
and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

  1. Exact orthogonal decomposition of `Q_c(x) = ‖x‖₂² + c (∑ x_i)²` and `inner_c`.
  2. Exact Gram determinant `det(I_n + c · 1 1ᵀ) = 1 + n · c` (hence `covol(L_{n,m}(c))² = (1 + n·c) / m²`).
  3. Exact symmetry reduction of the Voronoi cell `V(0)` of `L_{n,m}(c)` via negation +
     coordinate permutation (`Tuple.sort`) to the ordered fundamental cone:
     `0 ≤ xbar ≤ 1/(2m)`, `s_k = y_k - y_{k+1} ≥ 0`, `∑ s_k ≤ 1`,
     prefix-sum Green's identity `U_j = (T s)_j`, Abel summation `∑ y_r² = ∑ s_k (T s)_k`,
     and step-vector Voronoi inequalities `(T s)_j + γ(q,j) xbar ≤ β(q,j)` for all `q ∈ ℤ`.
  4. Exact McCormick concave overestimators (`M1`, `M2`, box bounds, quadratic secant for `α xbar²`),
     weak LP duality with box reduced-cost maximization, Farkas infeasibility pruning,
     soundness of all 6 atomic FBBT rules (`uh_v`, `ul_m`, `uh_m`, `sh_s`, `sh_m`, `sl_m`),
     recursive binary B&B split coverage, and contiguous `[0, 1/(2m)]` partition soundness.
  5. Exact shortest-vector lower bound `λ₁²(L_{n,m}(c))` via the complete finite spread/step-vector
     classification, with explicit certified instances `λ₁² ≥ 2` for `L_{18,7}(1)`, `L_{19,7}(1)`,
     and `L_{21,8}(1)`.
  6. Strict real-number record inequalities over `ℝ` using Mathlib's `Real.pi_lt_d6 : Real.pi < 3.141593`.

Paired with the executable `Init`-only exact integer kernel certificate checker under
`lean_coverings/LeanCoverings/` and formally bridged end-to-end in
`LatticeCoverings.OpenCoveringsBridge` (`verifyCert_sound`, `checkLambda1SqLb_sound`,
`checkGammaSqBeat_sound`, `checkThetaSqBeat_sound`) and `LatticeCoverings.OpenCoveringsRecords`.
-/

open Finset Matrix
open scoped BigOperators

namespace LatticeCoverings.OpenCoverings

-- ============================================================================
-- Section 1: Quadratic Form `Q_c`, Lattice `L_{n,m}(c)`, and Voronoi Cell
-- ============================================================================

/-- Quadratic form `Q_c(x) = ∑ x_i² + c · (∑ x_i)²`. -/
def Q_c {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i) ^ 2) + c * (∑ i : Fin n, x i) ^ 2

/-- Associated bilinear form `⟨x, v⟩_G = ∑ x_i v_i + c · (∑ x_i)(∑ v_i)`. -/
def inner_c {n : ℕ} (c : ℝ) (x v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i * v i) + c * (∑ i : Fin n, x i) * (∑ i : Fin n, v i)

/-- Membership in `L_{n,m}(c) = ℤⁿ + ℤ · (1/m) · 1`. -/
def IsLatticeVec (n m : ℕ) (v : Fin n → ℝ) : Prop :=
  ∃ (z : Fin n → ℤ) (q : ℤ), ∀ i : Fin n, v i = (z i : ℝ) + (q : ℝ) / (m : ℝ)

/-- Membership in the Voronoi cell `V(0)` of `L_{n,m}(c)` under `Q_c`. -/
def IsInVoronoi (n m : ℕ) (c : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, IsLatticeVec n m v → inner_c c x v ≤ Q_c c v / 2

/-- Equivalence between Voronoi half-space inequalities and nearest-lattice-point distance. -/
theorem voronoi_iff_dist_ge {n : ℕ} (c : ℝ) (x v : Fin n → ℝ) :
    inner_c c x v ≤ Q_c c v / 2 ↔ Q_c c x ≤ Q_c c (fun i => x i - v i) := by
  have hExp :
      Q_c c (fun i => x i - v i) = Q_c c x - 2 * inner_c c x v + Q_c c v := by
    unfold Q_c inner_c
    have h1 :
        ∑ i : Fin n, (x i - v i) ^ 2 =
          (∑ i : Fin n, (x i) ^ 2) - 2 * (∑ i : Fin n, x i * v i) + (∑ i : Fin n, (v i) ^ 2) := by
      have hterm : ∀ i : Fin n, (x i - v i) ^ 2 = (x i) ^ 2 - 2 * (x i * v i) + (v i) ^ 2 := by
        intro i; ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have h2 : ∑ i : Fin n, (x i - v i) = (∑ i : Fin n, x i) - (∑ i : Fin n, v i) := by
      rw [sum_sub_distrib]
    rw [h1, h2]
    ring
  rw [hExp]
  constructor <;> intro h <;> linarith

/-- Coordinate average `xbar = (∑ x_i) / n`. -/
noncomputable def coordMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Centered coordinates `y_i = x_i - xbar`. -/
noncomputable def centered {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - coordMean x

/-- Centered coordinates sum to zero for `n ≥ 1`. -/
theorem sum_centered {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, centered x i = 0 := by
  unfold centered coordMean
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnR]
  ring

/-- Orthogonal decomposition of `Q_c(x) = ‖y‖₂² + n(1 + n c) xbar²`. -/
theorem Q_c_orth_decomp {n : ℕ} (hn : 0 < n) (c : ℝ) (x : Fin n → ℝ) :
    Q_c c x =
      (∑ i : Fin n, (centered x i) ^ 2) +
        (n : ℝ) * (1 + (n : ℝ) * c) * (coordMean x) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsum : ∑ i : Fin n, x i = (n : ℝ) * coordMean x := by
    unfold coordMean
    field_simp [hnR]
  have hsumy : ∑ i : Fin n, centered x i = 0 := sum_centered hn x
  have hsq :
      ∑ i : Fin n, (x i) ^ 2 =
        (∑ i : Fin n, (centered x i) ^ 2) + (n : ℝ) * (coordMean x) ^ 2 := by
    have hpt : ∀ i : Fin n,
        (x i) ^ 2 = (centered x i) ^ 2 + 2 * coordMean x * centered x i + (coordMean x) ^ 2 := by
      intro i; unfold centered; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hsumy, mul_zero, add_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  unfold Q_c
  rw [hsq, hsum]
  ring

/-- Orthogonal decomposition of `⟨x, v⟩_G = ⟨y, w⟩₂ + n(1 + n c) xbar vbar`. -/
theorem inner_c_orth_decomp {n : ℕ} (hn : 0 < n) (c : ℝ) (x v : Fin n → ℝ) :
    inner_c c x v =
      (∑ i : Fin n, centered x i * centered v i) +
        (n : ℝ) * (1 + (n : ℝ) * c) * coordMean x * coordMean v := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsx : ∑ i : Fin n, x i = (n : ℝ) * coordMean x := by unfold coordMean; field_simp [hnR]
  have hsv : ∑ i : Fin n, v i = (n : ℝ) * coordMean v := by unfold coordMean; field_simp [hnR]
  have hsy : ∑ i : Fin n, centered x i = 0 := sum_centered hn x
  have hsw : ∑ i : Fin n, centered v i = 0 := sum_centered hn v
  have hdot :
      ∑ i : Fin n, x i * v i =
        (∑ i : Fin n, centered x i * centered v i) + (n : ℝ) * coordMean x * coordMean v := by
    have hpt : ∀ i : Fin n,
        x i * v i =
          centered x i * centered v i + coordMean v * centered x i +
            coordMean x * centered v i + coordMean x * coordMean v := by
      intro i; unfold centered; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, hsy, hsw, mul_zero, add_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold inner_c
  rw [hdot, hsx, hsv]
  ring

-- ============================================================================
-- Section 2: Exact Gram Determinant `det(I_n + c · 1 1ᵀ) = 1 + n · c`
-- ============================================================================

/-- Gram matrix `G(c) = I_n + c · 1 1ᵀ`. -/
def gramMatrix (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + c • Matrix.of (fun _ _ => (1 : ℝ))

/-- Exact Sylvester determinant formula `det(I_n + c · 1 1ᵀ) = 1 + n · c`. -/
theorem det_gramMatrix (n : ℕ) (c : ℝ) :
    (gramMatrix n c).det = 1 + (n : ℝ) * c := by
  let u : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun _ _ => c)
  let v : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hEq : gramMatrix n c = 1 + u * v := by
    ext i j
    simp [gramMatrix, u, v, Matrix.mul_apply]
  rw [hEq, Matrix.det_one_add_mul_comm]
  rw [Matrix.det_unique]
  simp [u, v, Matrix.mul_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

-- ============================================================================
-- Section 3: Exact Symmetry Reduction & Abel Summation of `V(0)`
-- ============================================================================

theorem isLatticeVec_neg {n m : ℕ} {v : Fin n → ℝ} (hv : IsLatticeVec n m v) :
    IsLatticeVec n m (fun i => -v i) := by
  rcases hv with ⟨z, q, h⟩
  refine ⟨fun i => -z i, -q, fun i => ?_⟩
  dsimp only
  rw [h i]
  push_cast
  ring

theorem isLatticeVec_comp_perm {n m : ℕ} (σ : Equiv.Perm (Fin n)) {v : Fin n → ℝ}
    (hv : IsLatticeVec n m v) : IsLatticeVec n m (v ∘ σ) := by
  rcases hv with ⟨z, q, h⟩
  exact ⟨z ∘ σ, q, fun i => h (σ i)⟩

theorem Q_c_neg {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : Q_c c (fun i => -x i) = Q_c c x := by
  unfold Q_c
  simp [sum_neg_distrib]

theorem Q_c_comp_perm {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    Q_c c (x ∘ σ) = Q_c c x := by
  unfold Q_c
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (x i) ^ 2), Equiv.sum_comp σ x]

theorem isInVoronoi_neg {n m : ℕ} {c : ℝ} {x : Fin n → ℝ} (hx : IsInVoronoi n m c x) :
    IsInVoronoi n m c (fun i => -x i) := by
  intro v hv
  have h := hx (fun i => -v i) (isLatticeVec_neg hv)
  have h1 : inner_c c (fun i => -x i) v = inner_c c x (fun i => -v i) := by
    unfold inner_c
    simp only [neg_mul, mul_neg, sum_neg_distrib]
  rw [h1, ← Q_c_neg c v]
  exact h

theorem isInVoronoi_comp_perm {n m : ℕ} {c : ℝ} {x : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (hx : IsInVoronoi n m c x) : IsInVoronoi n m c (x ∘ σ) := by
  intro v hv
  have h := hx (v ∘ σ.symm) (isLatticeVec_comp_perm σ.symm hv)
  have h1 : inner_c c (x ∘ σ) v = inner_c c x (v ∘ σ.symm) := by
    unfold inner_c
    have ha : ∑ i : Fin n, (x ∘ σ) i * v i = ∑ j : Fin n, x j * (v ∘ σ.symm) j := by
      refine Equiv.sum_comp σ.symm (fun i => (x ∘ σ) i * v i) |>.symm.trans ?_
      simp
    rw [ha]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ x, Equiv.sum_comp σ.symm v]
  rw [h1, ← Q_c_comp_perm c v σ.symm]
  exact h

/-- Step lattice vector `v(q, j)` with `1` on coordinates `< j` and `0` on `≥ j`, shifted by `q/m`. -/
noncomputable def stepVec (n m j : ℕ) (q : ℤ) (i : Fin n) : ℝ :=
  (if i.val < j then (1 : ℝ) else 0) + (q : ℝ) / (m : ℝ)

theorem stepVec_isLatticeVec (n m j : ℕ) (q : ℤ) : IsLatticeVec n m (stepVec n m j q) := by
  refine ⟨fun i => if i.val < j then 1 else 0, q, fun i => ?_⟩
  unfold stepVec
  by_cases h : i.val < j <;> simp [h]

/-- Exact mean of `stepVec n m j q` for `j ≤ n`. -/
theorem coordMean_stepVec {n m j : ℕ} (hn : 0 < n) (hj : j ≤ n) (q : ℤ) :
    coordMean (stepVec n m j q) = (q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ) := by
  unfold coordMean stepVec
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard : (∑ i : Fin n, if i.val < j then (1 : ℝ) else 0) = (j : ℝ) := by
    rw [sum_boole]
    have hfilt : (Finset.univ.filter (fun i : Fin n => i.val < j)).card = j := by
      have hbi :
          (Finset.univ.filter (fun i : Fin n => i.val < j)).card = (Finset.range j).card := by
        refine Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi; exact mem_range.mpr hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro a ha
          have ha' : a < j := mem_range.mp ha
          exact ⟨⟨a, lt_of_lt_of_le ha' hj⟩, by simp [ha'], rfl⟩
      rw [hbi, card_range]
    exact_mod_cast hfilt
  rw [hcard]
  field_simp [hnR]
  ring

/-- Exact norm squared of `stepVec n m j q` for `j ≤ n`. -/
theorem Q_c_stepVec {n m j : ℕ} (hn : 0 < n) (hj : j ≤ n) (c : ℝ) (q : ℤ) :
    Q_c c (stepVec n m j q) =
      ((j : ℝ) * ((n : ℝ) - (j : ℝ))) / (n : ℝ) +
        (n : ℝ) * (1 + (n : ℝ) * c) * ((q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Q_c_orth_decomp hn c (stepVec n m j q), coordMean_stepVec hn hj q]
  congr 1
  have hpt : ∀ i : Fin n,
      (centered (stepVec n m j q) i) ^ 2 =
        if i.val < j then (1 - (j : ℝ) / (n : ℝ)) ^ 2 else ((j : ℝ) / (n : ℝ)) ^ 2 := by
    intro i
    rw [centered, coordMean_stepVec hn hj q]
    unfold stepVec
    split_ifs <;> ring
  simp_rw [hpt]
  have hfilt : (Finset.univ.filter (fun i : Fin n => i.val < j)).card = j := by
    have hbi :
        (Finset.univ.filter (fun i : Fin n => i.val < j)).card = (Finset.range j).card := by
      refine Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi; exact mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro a ha
        have ha' : a < j := mem_range.mp ha
        exact ⟨⟨a, lt_of_lt_of_le ha' hj⟩, by simp [ha'], rfl⟩
    rw [hbi, card_range]
  have hcompl : (Finset.univ.filter (fun i : Fin n => ¬ i.val < j)).card = n - j := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.val < j)
    rw [card_univ, Fintype.card_fin, hfilt] at htot
    omega
  rw [sum_ite, sum_const, sum_const, hfilt, hcompl, nsmul_eq_mul, nsmul_eq_mul]
  rw [Nat.cast_sub hj]
  field_simp [hnR]
  ring

/-- Exact step-vector Voronoi inequality for any `x ∈ V(0)`:
`∑_{i < j} y_i + α (q/m + j/n) xbar ≤ j(n-j)/(2n) + (α/2)(q/m + j/n)²`. -/
theorem voronoi_step_ineq {n m j : ℕ} (hn : 0 < n) (hj : j ≤ n) {c : ℝ} {x : Fin n → ℝ}
    (hx : IsInVoronoi n m c x) (q : ℤ) :
    (∑ i : Fin n, if i.val < j then centered x i else 0) +
        (n : ℝ) * (1 + (n : ℝ) * c) * ((q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) * coordMean x ≤
      ((j : ℝ) * ((n : ℝ) - (j : ℝ))) / (2 * (n : ℝ)) +
        (n : ℝ) * (1 + (n : ℝ) * c) * ((q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2 / 2 := by
  have h := hx (stepVec n m j q) (stepVec_isLatticeVec n m j q)
  rw [inner_c_orth_decomp hn c x (stepVec n m j q), Q_c_stepVec hn hj c q,
    coordMean_stepVec hn hj q] at h
  have hdot :
      ∑ i : Fin n, centered x i * centered (stepVec n m j q) i =
        ∑ i : Fin n, if i.val < j then centered x i else 0 := by
    have hpt : ∀ i : Fin n,
        centered x i * centered (stepVec n m j q) i =
          (if i.val < j then centered x i else 0) - ((j : ℝ) / (n : ℝ)) * centered x i := by
      intro i
      unfold centered
      rw [coordMean_stepVec hn hj q]
      unfold stepVec
      split_ifs <;> ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, sum_centered hn x, mul_zero, sub_zero]
  rw [hdot] at h
  have hL :
      (∑ i : Fin n, if i.val < j then centered x i else 0) +
          (n : ℝ) * (1 + (n : ℝ) * c) * ((q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) * coordMean x =
        (∑ i : Fin n, if i.val < j then centered x i else 0) +
          (n : ℝ) * (1 + (n : ℝ) * c) * coordMean x * ((q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) := by
    ring
  have hR :
      (((j : ℝ) * ((n : ℝ) - (j : ℝ))) / (n : ℝ) +
          (n : ℝ) * (1 + (n : ℝ) * c) * ((q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2) / 2 =
        ((j : ℝ) * ((n : ℝ) - (j : ℝ))) / (2 * (n : ℝ)) +
          (n : ℝ) * (1 + (n : ℝ) * c) * ((q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2 / 2 := by
    ring
  linarith

/-- Exact `xbar` upper bound `xbar ≤ 1 / (2m)` from `v = (1/m) · 1 ∈ L_{n,m}(c)`. -/
theorem voronoi_xbar_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {c : ℝ}
    (hpd : 0 < 1 + (n : ℝ) * c) {x : Fin n → ℝ} (hx : IsInVoronoi n m c x) :
    coordMean x ≤ 1 / (2 * (m : ℝ)) := by
  have h := voronoi_step_ineq hn (Nat.zero_le n) hx 1
  simp only [Nat.not_lt_zero, ↓reduceIte, sum_const_zero, zero_add, Nat.cast_zero, zero_mul,
    zero_div, add_zero, Int.cast_one] at h
  have halpha : 0 < (n : ℝ) * (1 + (n : ℝ) * c) := mul_pos (Nat.cast_pos.mpr hn) hpd
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : (n : ℝ) * (1 + (n : ℝ) * c) * (1 / (m : ℝ)) * coordMean x ≤
      (n : ℝ) * (1 + (n : ℝ) * c) * (1 / (m : ℝ)) * (1 / (2 * (m : ℝ))) := by
    calc (n : ℝ) * (1 + (n : ℝ) * c) * (1 / (m : ℝ)) * coordMean x
        ≤ (n : ℝ) * (1 + (n : ℝ) * c) * (1 / (m : ℝ)) ^ 2 / 2 := h
      _ = (n : ℝ) * (1 + (n : ℝ) * c) * (1 / (m : ℝ)) * (1 / (2 * (m : ℝ))) := by ring
  have hpos : 0 < (n : ℝ) * (1 + (n : ℝ) * c) * (1 / (m : ℝ)) :=
    mul_pos halpha (div_pos one_pos hmR)
  exact le_of_mul_le_mul_left h1 hpos

/-- Exact spread bound `x_a - x_b ≤ 1` for all `a, b` from `e_a - e_b ∈ L_{n,m}(c)`. -/
theorem voronoi_spread_le_one {n m : ℕ} {c : ℝ} {x : Fin n → ℝ} (hx : IsInVoronoi n m c x)
    (a b : Fin n) (hab : a ≠ b) : x a - x b ≤ 1 := by
  let v : Fin n → ℝ := fun i => if i = a then 1 else if i = b then -1 else 0
  have hv : IsLatticeVec n m v := by
    refine ⟨fun i => if i = a then 1 else if i = b then -1 else 0, 0, fun i => ?_⟩
    simp only [v, Int.cast_zero, zero_div, add_zero]
    split_ifs <;> simp
  have h := hx v hv
  have hsumv : ∑ i : Fin n, v i = 0 := by
    have h1 : ∑ i : Fin n, v i = v a + v b + ∑ i ∈ (Finset.univ.erase a).erase b, v i := by
      have hb : b ∈ Finset.univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ a), ← Finset.add_sum_erase _ _ hb]
      ring
    rw [h1]
    have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, v i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hib : i ≠ b := (mem_erase.mp hi).1
      have hia : i ≠ a := (mem_erase.mp (mem_erase.mp hi).2).1
      simp [v, hia, hib]
    rw [hrest, add_zero]
    dsimp only [v]
    simp only [↓reduceIte, hab.symm]
    ring
  have hq : Q_c c v = 2 := by
    unfold Q_c
    rw [hsumv]
    have h1 : ∑ i : Fin n, (v i) ^ 2 = (v a) ^ 2 + (v b) ^ 2 +
        ∑ i ∈ (Finset.univ.erase a).erase b, (v i) ^ 2 := by
      have hb : b ∈ Finset.univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ a), ← Finset.add_sum_erase _ _ hb]
      ring
    rw [h1]
    have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, (v i) ^ 2 = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hib : i ≠ b := (mem_erase.mp hi).1
      have hia : i ≠ a := (mem_erase.mp (mem_erase.mp hi).2).1
      simp [v, hia, hib]
    rw [hrest, add_zero]
    dsimp only [v]
    simp only [↓reduceIte, hab.symm]
    ring
  have hdot : inner_c c x v = x a - x b := by
    unfold inner_c
    rw [hsumv]
    have h1 : ∑ i : Fin n, x i * v i = x a * v a + x b * v b +
        ∑ i ∈ (Finset.univ.erase a).erase b, x i * v i := by
      have hb : b ∈ Finset.univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ a), ← Finset.add_sum_erase _ _ hb]
      ring
    rw [h1]
    have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, x i * v i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hib : i ≠ b := (mem_erase.mp hi).1
      have hia : i ≠ a := (mem_erase.mp (mem_erase.mp hi).2).1
      simp [v, hia, hib]
    rw [hrest, add_zero]
    dsimp only [v]
    simp only [↓reduceIte, hab.symm]
    ring
  rw [hdot, hq] at h
  linarith

/-- Prefix sum `U(y, k) = ∑_{r < k} y_r` (for `0 ≤ k ≤ n`). -/
def prefixSum {n : ℕ} (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then y i else 0

/-- Exact Abel summation identity: if `∑ y_i = 0`, then
`∑_{r : Fin n} y_r² = ∑_{k < n - 1} (y_k - y_{k+1}) · U(y, k + 1)`. -/
theorem abel_summation_centered {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (hsum : ∑ i : Fin n, y i = 0) :
    ∑ i : Fin n, (y i) ^ 2 =
      ∑ k : Fin (n - 1),
        (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) * prefixSum y (k.val + 1) := by
  have hpref_step : ∀ r : Fin n,
      prefixSum y (r.val + 1) - prefixSum y r.val = y r := by
    intro r
    unfold prefixSum
    rw [← sum_sub_distrib]
    have hpt : ∀ i : Fin n,
        (if i.val < r.val + 1 then y i else 0) - (if i.val < r.val then y i else 0) =
          if i = r then y r else 0 := by
      intro i
      by_cases hir : i = r
      · subst hir; simp
      · have hne : i.val ≠ r.val := fun h => hir (Fin.ext h)
        by_cases hlt : i.val < r.val
        · have hlt2 : i.val < r.val + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt2, hir]
        · have hlt2 : ¬ i.val < r.val + 1 := by omega
          simp [hlt, hlt2, hir]
    simp_rw [hpt]
    simp
  have hpref0 : prefixSum y 0 = 0 := by unfold prefixSum; simp
  have hprefn : prefixSum y n = 0 := by
    unfold prefixSum
    have hpt : ∀ i : Fin n, (if i.val < n then y i else 0) = y i := fun i => by simp [i.isLt]
    simp_rw [hpt]
    exact hsum
  -- Rewrite LHS as ∑_r y_r * (U(r+1) - U(r)) and reindex via Fin (n - 1)
  have hLHS : ∑ i : Fin n, (y i) ^ 2 =
      ∑ i : Fin n, y i * prefixSum y (i.val + 1) - ∑ i : Fin n, y i * prefixSum y i.val := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub, hpref_step i, sq]
  rw [hLHS]
  -- Reindex both sums over Fin (n - 1) using U(0) = U(n) = 0
  have hS1 : ∑ i : Fin n, y i * prefixSum y (i.val + 1) =
      ∑ k : Fin (n - 1), y ⟨k.val, by omega⟩ * prefixSum y (k.val + 1) := by
    have hsplit : ∑ i : Fin n, y i * prefixSum y (i.val + 1) =
        y ⟨n - 1, by omega⟩ * prefixSum y n +
          ∑ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, y i * prefixSum y (i.val + 1) := by
      have h := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => y i * prefixSum y (i.val + 1)) (a := ⟨n - 1, by omega⟩) (mem_univ _)
      have hlast : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by dsimp; omega
      rw [hlast] at h
      exact h.symm
    rw [hsplit, hprefn, mul_zero, zero_add]
    refine Finset.sum_bij (fun (i : Fin n) hi => ⟨i.val, by
      have hne : i ≠ ⟨n - 1, by omega⟩ := (mem_erase.mp hi).1
      have : i.val ≠ n - 1 := fun h => hne (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro k _
      refine ⟨⟨k.val, by omega⟩, mem_erase.mpr ⟨?_, mem_univ _⟩, Fin.ext rfl⟩
      intro hEq; have hval := congrArg Fin.val hEq; dsimp only at hval; omega
    · intro _ _; rfl
  have hS2 : ∑ i : Fin n, y i * prefixSum y i.val =
      ∑ k : Fin (n - 1), y ⟨k.val + 1, by omega⟩ * prefixSum y (k.val + 1) := by
    have hsplit : ∑ i : Fin n, y i * prefixSum y i.val =
        y ⟨0, by omega⟩ * prefixSum y 0 +
          ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, y i * prefixSum y i.val := by
      exact (Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => y i * prefixSum y i.val) (a := ⟨0, by omega⟩) (mem_univ _)).symm
    rw [hsplit, hpref0, mul_zero, zero_add]
    refine Finset.sum_bij (fun (i : Fin n) hi => ⟨i.val - 1, by
      have hne : i ≠ ⟨0, by omega⟩ := (mem_erase.mp hi).1
      have : i.val ≠ 0 := fun h => hne (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 : i₁.val ≠ 0 := fun hz => (mem_erase.mp hi₁).1 (Fin.ext hz)
      have h2 : i₂.val ≠ 0 := fun hz => (mem_erase.mp hi₂).1 (Fin.ext hz)
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨k.val + 1, by omega⟩, mem_erase.mpr ⟨?_, mem_univ _⟩, Fin.ext (by simp)⟩
      intro hEq; have hval := congrArg Fin.val hEq; dsimp only at hval; omega
    · intro i hi
      have hne : i ≠ ⟨0, by omega⟩ := (mem_erase.mp hi).1
      have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      have hEq : i.val - 1 + 1 = i.val := by omega
      simp only [hEq]
  rw [hS1, hS2, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => by ring

/-- Exact Green's matrix prefix-sum identity: if `∑ y_i = 0` and `s_k = y_k - y_{k+1}`, then
`n · U(y, j + 1) = ∑_{k < n - 1} min(j+1, k+1) · (n - max(j+1, k+1)) · s_k`. -/
theorem green_matrix_prefix_identity {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (hsum : ∑ i : Fin n, y i = 0) (j : Fin (n - 1)) :
    (n : ℝ) * prefixSum y (j.val + 1) =
      ∑ k : Fin (n - 1),
        ((min (j.val + 1) (k.val + 1) * (n - max (j.val + 1) (k.val + 1)) : ℕ) : ℝ) *
          (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) := by
  -- Express every `y r` telescopically from `y (n - 1)` using `s_k`:
  have htele : ∀ r : Fin n,
      y r = y ⟨n - 1, by omega⟩ +
        ∑ k : Fin (n - 1), if r.val ≤ k.val then (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) else 0 := by
    intro ⟨r, hr⟩
    -- Reverse induction on `(n - 1) - r`
    suffices ∀ d : ℕ, ∀ r' : ℕ, (hr' : r' < n) → d = n - 1 - r' →
        y ⟨r', hr'⟩ = y ⟨n - 1, by omega⟩ +
          ∑ k : Fin (n - 1), if r' ≤ k.val then (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) else 0 from
      this (n - 1 - r) r hr rfl
    intro d
    induction d with
    | zero =>
      intro r' hr' hd
      have hrEq : r' = n - 1 := by omega
      subst hrEq
      have hzero : ∀ k : Fin (n - 1), ¬ (n - 1 ≤ k.val) := fun k => by omega
      simp [hzero]
    | succ d ih =>
      intro r' hr' hd
      have hr1 : r' + 1 < n := by omega
      have hnext := ih (r' + 1) hr1 (by omega)
      have hsplit :
          (∑ k : Fin (n - 1), if r' ≤ k.val then (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) else 0) =
            (y ⟨r', hr'⟩ - y ⟨r' + 1, hr1⟩) +
              (∑ k : Fin (n - 1), if r' + 1 ≤ k.val then (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) else 0) := by
        let k0 : Fin (n - 1) := ⟨r', by omega⟩
        rw [← Finset.add_sum_erase _ _ (mem_univ k0)]
        have h0 : (if r' ≤ k0.val then y ⟨k0.val, by omega⟩ - y ⟨k0.val + 1, by omega⟩ else 0) =
            y ⟨r', hr'⟩ - y ⟨r' + 1, hr1⟩ := by simp [k0]
        rw [h0]
        congr 1
        have h0' : (if r' + 1 ≤ k0.val then y ⟨k0.val, by omega⟩ - y ⟨k0.val + 1, by omega⟩ else 0) = 0 := by
          have : ¬ (r' + 1 ≤ k0.val) := by simp [k0]
          simp [this]
        rw [← Finset.add_sum_erase _ _ (mem_univ k0), h0', zero_add]
        refine sum_congr rfl fun k hk => ?_
        have hne : k.val ≠ r' := fun h => (mem_erase.mp hk).1 (Fin.ext h)
        have hiff : (r' ≤ k.val) ↔ (r' + 1 ≤ k.val) := by omega
        simp [hiff]
      rw [hsplit]
      linarith
  -- Now substitute `htele` into `n * U(j+1) - (j+1) * (∑ y_i) = n * U(j+1)`!
  have hLHS : (n : ℝ) * prefixSum y (j.val + 1) =
      (n : ℝ) * prefixSum y (j.val + 1) - ((j.val + 1 : ℕ) : ℝ) * (∑ i : Fin n, y i) := by
    rw [hsum, mul_zero, sub_zero]
  rw [hLHS]
  -- Evaluate ∑_{i < j+1} y_i and ∑_i y_i via `htele` and swap sums!
  have hU : prefixSum y (j.val + 1) =
      ((j.val + 1 : ℕ) : ℝ) * y ⟨n - 1, by omega⟩ +
        ∑ k : Fin (n - 1), ((min (j.val + 1) (k.val + 1) : ℕ) : ℝ) *
          (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) := by
    unfold prefixSum
    have hrew : ∀ i : Fin n,
        (if i.val < j.val + 1 then y i else 0) =
          (if i.val < j.val + 1 then y ⟨n - 1, by omega⟩ else 0) +
            ∑ k : Fin (n - 1), if i.val < j.val + 1 ∧ i.val ≤ k.val then
              (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) else 0 := by
      intro i
      by_cases hi : i.val < j.val + 1
      · simp only [hi, ↓reduceIte, true_and]
        exact htele i
      · simp [hi]
    simp_rw [hrew, sum_add_distrib]
    congr 1
    · rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Fin n => i.val < j.val + 1)).card = j.val + 1 := by
        have hbi :
            (Finset.univ.filter (fun i : Fin n => i.val < j.val + 1)).card = (Finset.range (j.val + 1)).card := by
          refine Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_
          · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi; exact mem_range.mpr hi
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro a ha
            exact ⟨⟨a, by have := mem_range.mp ha; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp ha⟩, rfl⟩
        rw [hbi, card_range]
      rw [hcard]
    · rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Fin n => i.val < j.val + 1 ∧ i.val ≤ k.val)).card =
          min (j.val + 1) (k.val + 1) := by
        have hbi :
            (Finset.univ.filter (fun i : Fin n => i.val < j.val + 1 ∧ i.val ≤ k.val)).card =
              (Finset.range (min (j.val + 1) (k.val + 1))).card := by
          refine Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_
          · intro i hi
            simp only [mem_filter, mem_univ, true_and] at hi
            exact mem_range.mpr (by omega)
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro a ha
            have ha' := mem_range.mp ha
            exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
        rw [hbi, card_range]
      rw [hcard]
  have hAll : ∑ i : Fin n, y i =
      (n : ℝ) * y ⟨n - 1, by omega⟩ +
        ∑ k : Fin (n - 1), ((k.val + 1 : ℕ) : ℝ) *
          (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) := by
    have hrew_all : ∑ i : Fin n, y i =
        ∑ i : Fin n, (y ⟨n - 1, by omega⟩ +
          ∑ k : Fin (n - 1), if i.val ≤ k.val then
            (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) else 0) :=
      sum_congr rfl fun i _ => htele i
    rw [hrew_all, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)).card = k.val + 1 := by
      have hbi :
          (Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)).card = (Finset.range (k.val + 1)).card := by
        refine Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi; exact mem_range.mpr (by omega)
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro a ha
          have ha' := mem_range.mp ha
          exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
      rw [hbi, card_range]
    rw [hcard]
  rw [hU, hAll, mul_add, mul_add, mul_sum, mul_sum]
  have hcancel :
      (n : ℝ) * (((j.val + 1 : ℕ) : ℝ) * y ⟨n - 1, by omega⟩) -
        ((j.val + 1 : ℕ) : ℝ) * ((n : ℝ) * y ⟨n - 1, by omega⟩) = 0 := by ring
  have hsub :
      ((n : ℝ) * (((j.val + 1 : ℕ) : ℝ) * y ⟨n - 1, by omega⟩) +
          ∑ k : Fin (n - 1), (n : ℝ) * (((min (j.val + 1) (k.val + 1) : ℕ) : ℝ) *
            (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩))) -
        (((j.val + 1 : ℕ) : ℝ) * ((n : ℝ) * y ⟨n - 1, by omega⟩) +
          ∑ k : Fin (n - 1), ((j.val + 1 : ℕ) : ℝ) * (((k.val + 1 : ℕ) : ℝ) *
            (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩))) =
      ∑ k : Fin (n - 1),
        ((n : ℝ) * ((min (j.val + 1) (k.val + 1) : ℕ) : ℝ) -
          ((j.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ)) *
          (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) := by
    have hdiff : ∀ A B C D : ℝ, A - C = 0 → (A + B) - (C + D) = B - D := fun _ _ _ _ h => by linarith
    rw [hdiff _ _ _ _ hcancel, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => by ring
  rw [hsub]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  -- Pure Nat identity: n * min(a, b) - a * b = min(a, b) * (n - max(a, b))
  have hNat :
      (min (j.val + 1) (k.val + 1) * (n - max (j.val + 1) (k.val + 1)) : ℕ) +
        (j.val + 1) * (k.val + 1) = n * min (j.val + 1) (k.val + 1) := by
    rcases le_total (j.val + 1) (k.val + 1) with hjk | hkj
    · rw [min_eq_left hjk, max_eq_right hjk]
      have hle : k.val + 1 ≤ n := by omega
      zify [hle]; ring
    · rw [min_eq_right hkj, max_eq_left hkj]
      have hle : j.val + 1 ≤ n := by omega
      zify [hle]; ring
  have hR : ((min (j.val + 1) (k.val + 1) * (n - max (j.val + 1) (k.val + 1)) : ℕ) : ℝ) +
      ((j.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) =
      (n : ℝ) * ((min (j.val + 1) (k.val + 1) : ℕ) : ℝ) := by
    exact_mod_cast hNat
  linarith

/-- Master symmetry reduction theorem: every `x ∈ V(0)` of `L_{n,m}(c)` admits an equivalent
ordered representative `(s, xbar)` in the fundamental cone with the exact same `Q_c`. -/
theorem voronoi_symmetry_reduction {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) {c : ℝ}
    (hpd : 0 < 1 + (n : ℝ) * c) {x : Fin n → ℝ} (hx : IsInVoronoi n m c x) :
    ∃ (s : Fin (n - 1) → ℝ) (xbar : ℝ),
      (∀ k, 0 ≤ s k) ∧
      (∑ k, s k ≤ 1) ∧
      (0 ≤ xbar ∧ xbar ≤ 1 / (2 * (m : ℝ))) ∧
      (Q_c c x =
        (∑ k : Fin (n - 1), s k *
          (∑ l : Fin (n - 1),
            ((min (k.val + 1) (l.val + 1) * (n - max (k.val + 1) (l.val + 1)) : ℕ) : ℝ) / (n : ℝ) * s l)) +
        (n : ℝ) * (1 + (n : ℝ) * c) * xbar ^ 2) ∧
      (∀ (j : Fin (n - 1)) (q : ℤ),
        (∑ l : Fin (n - 1),
            ((min (j.val + 1) (l.val + 1) * (n - max (j.val + 1) (l.val + 1)) : ℕ) : ℝ) / (n : ℝ) * s l) +
          (n : ℝ) * (1 + (n : ℝ) * c) * ((q : ℝ) / (m : ℝ) + ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) * xbar ≤
          (((j.val + 1 : ℕ) : ℝ) * ((n : ℝ) - ((j.val + 1 : ℕ) : ℝ))) / (2 * (n : ℝ)) +
            (n : ℝ) * (1 + (n : ℝ) * c) * ((q : ℝ) / (m : ℝ) + ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 / 2) := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Step 1: Negate if coordMean x < 0 so coordMean x1 ≥ 0
  let x1 : Fin n → ℝ := if 0 ≤ coordMean x then x else fun i => -x i
  have hx1_vor : IsInVoronoi n m c x1 := by
    dsimp only [x1]; split_ifs with h
    · exact hx
    · exact isInVoronoi_neg hx
  have hx1_Q : Q_c c x1 = Q_c c x := by
    dsimp only [x1]; split_ifs with h
    · rfl
    · exact Q_c_neg c x
  have hx1_mean_nn : 0 ≤ coordMean x1 := by
    dsimp only [x1]; split_ifs with h
    · exact h
    · unfold coordMean; simp only [sum_neg_distrib, neg_div]
      unfold coordMean at h; linarith
  -- Step 2: Sort coordinates in descending order via `Tuple.sort` on `-x1`
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -x1 i)
  let x2 : Fin n → ℝ := x1 ∘ σ
  have hx2_vor : IsInVoronoi n m c x2 := isInVoronoi_comp_perm σ hx1_vor
  have hx2_Q : Q_c c x2 = Q_c c x := (Q_c_comp_perm c x1 σ).trans hx1_Q
  have hx2_mean : coordMean x2 = coordMean x1 := by
    unfold coordMean x2
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ x1]
  have hx2_anti : Antitone x2 := by
    intro a b hab
    have hmono := Tuple.monotone_sort (fun i => -x1 i) hab
    change -x1 (σ a) ≤ -x1 (σ b) at hmono
    change x1 (σ b) ≤ x1 (σ a)
    linarith
  let y : Fin n → ℝ := centered x2
  let s : Fin (n - 1) → ℝ := fun k => y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩
  refine ⟨s, coordMean x2, ?_, ?_, ?_, ?_, ?_⟩
  · -- s k ≥ 0 from Antitone x2
    intro k
    dsimp only [s, y, centered]
    have hle : x2 ⟨k.val + 1, by omega⟩ ≤ x2 ⟨k.val, by omega⟩ :=
      hx2_anti (Fin.mk_le_mk.mpr (Nat.le_succ k.val))
    linarith
  · -- ∑ s k = x2 0 - x2 (n-1) ≤ 1
    have hsum_s : ∑ k : Fin (n - 1), s k = x2 ⟨0, by omega⟩ - x2 ⟨n - 1, by omega⟩ := by
      have htele : ∀ r : ℕ, (hr : r < n) →
          ∑ k : Fin (n - 1), (if k.val < r then s k else 0) = x2 ⟨0, by omega⟩ - x2 ⟨r, hr⟩ := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          have hr0 : r < n := by omega
          let k0 : Fin (n - 1) := ⟨r, by omega⟩
          rw [← Finset.add_sum_erase _ _ (mem_univ k0)]
          have h0 : (if k0.val < r + 1 then s k0 else 0) = x2 ⟨r, hr0⟩ - x2 ⟨r + 1, hr⟩ := by
            simp only [k0, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, s, y, centered]
            ring
          rw [h0]
          have hrest : ∑ k ∈ Finset.univ.erase k0, (if k.val < r + 1 then s k else 0) =
              ∑ k : Fin (n - 1), (if k.val < r then s k else 0) := by
            rw [← Finset.add_sum_erase _ _ (mem_univ k0)]
            have h0' : (if k0.val < r then s k0 else 0) = 0 := by simp [k0]
            rw [h0', zero_add]
            refine sum_congr rfl fun k hk => ?_
            have hne : k.val ≠ r := fun h => (mem_erase.mp hk).1 (Fin.ext h)
            have hiff : (k.val < r + 1) ↔ (k.val < r) := by omega
            simp [hiff]
          rw [hrest, ih hr0]
          ring
      have hfull := htele (n - 1) (by omega)
      have hall : ∀ k : Fin (n - 1), (if k.val < n - 1 then s k else 0) = s k :=
        fun k => by simp [k.isLt]
      simp_rw [hall] at hfull
      exact hfull
    rw [hsum_s]
    refine voronoi_spread_le_one hx2_vor ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ?_
    intro hEq; have hval := congrArg Fin.val hEq; dsimp only at hval; omega
  · -- 0 ≤ xbar ≤ 1 / (2m)
    exact ⟨hx2_mean ▸ hx1_mean_nn, voronoi_xbar_le hn0 hm hpd hx2_vor⟩
  · -- Exact quadratic form Q_c(x) = sᵀ T s + α xbar²
    rw [← hx2_Q, Q_c_orth_decomp hn0 c x2]
    congr 1
    rw [abel_summation_centered hn1 y (sum_centered hn0 x2)]
    refine sum_congr rfl fun k _ => ?_
    have hG := green_matrix_prefix_identity hn1 y (sum_centered hn0 x2) k
    have hU : prefixSum y (k.val + 1) =
        ∑ l : Fin (n - 1),
          ((min (k.val + 1) (l.val + 1) * (n - max (k.val + 1) (l.val + 1)) : ℕ) : ℝ) / (n : ℝ) * s l := by
      have hdiv : prefixSum y (k.val + 1) =
          (∑ l : Fin (n - 1),
            ((min (k.val + 1) (l.val + 1) * (n - max (k.val + 1) (l.val + 1)) : ℕ) : ℝ) * s l) / (n : ℝ) := by
        rw [← hG]; field_simp [hnR]
      rw [hdiv, sum_div]
      refine sum_congr rfl fun l _ => by ring
    rw [hU]
  · -- Step-vector Voronoi inequalities
    intro j q
    have hV := voronoi_step_ineq hn0 (show j.val + 1 ≤ n by omega) hx2_vor q
    have hG := green_matrix_prefix_identity hn1 y (sum_centered hn0 x2) j
    have hU : (∑ i : Fin n, if i.val < j.val + 1 then centered x2 i else 0) =
        ∑ l : Fin (n - 1),
          ((min (j.val + 1) (l.val + 1) * (n - max (j.val + 1) (l.val + 1)) : ℕ) : ℝ) / (n : ℝ) * s l := by
      change prefixSum y (j.val + 1) = _
      have hdiv : prefixSum y (j.val + 1) =
          (∑ l : Fin (n - 1),
            ((min (j.val + 1) (l.val + 1) * (n - max (j.val + 1) (l.val + 1)) : ℕ) : ℝ) * s l) / (n : ℝ) := by
        rw [← hG]; field_simp [hnR]
      rw [hdiv, sum_div]
      refine sum_congr rfl fun l _ => by ring
    rw [← hU]
    simpa only [Nat.cast_add, Nat.cast_one] using hV

-- ============================================================================
-- Section 4: McCormick Concave Envelopes, Weak LP Duality, Farkas, & FBBT
-- ============================================================================

/-- Exact McCormick concave overestimator `M1`: `s · u ≤ sLo · u + uHi · s - sLo · uHi`. -/
theorem mccormick_M1 {s sLo u uHi : ℝ} (hs : sLo ≤ s) (hu : u ≤ uHi) :
    s * u ≤ sLo * u + uHi * s - sLo * uHi := by
  nlinarith

/-- Exact McCormick concave overestimator `M2`: `s · u ≤ sHi · u + uLo · s - sHi · uLo`. -/
theorem mccormick_M2 {s sHi u uLo : ℝ} (hs : s ≤ sHi) (hu : uLo ≤ u) :
    s * u ≤ sHi * u + uLo * s - sHi * uLo := by
  nlinarith

/-- Exact bilinear product box bounds on non-negative boxes. -/
theorem mccormick_box {s sLo sHi u uLo uHi : ℝ}
    (hs0 : 0 ≤ sLo) (hsL : sLo ≤ s) (hsU : s ≤ sHi)
    (hu0 : 0 ≤ uLo) (huL : uLo ≤ u) (huU : u ≤ uHi) :
    sLo * uLo ≤ s * u ∧ s * u ≤ sHi * uHi := by
  constructor <;> nlinarith

/-- Exact quadratic secant concave overestimator on `[xLo, xHi]`. -/
theorem quad_secant_ub {α x xLo xHi : ℝ} (hα : 0 < α) (hxL : xLo ≤ x) (hxU : x ≤ xHi) :
    α * x ^ 2 ≤ α * (xLo + xHi) * x - α * xLo * xHi := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hxL) (sub_nonneg.mpr hxU)]

/-- Weak LP duality with box-reduced-cost maximization for ANY non-negative dual `y ≥ 0`. -/
theorem weak_lp_duality_box {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (b : ι → ℝ) (l u c : κ → ℝ) (c0 : ℝ)
    (y : ι → ℝ) (hy : ∀ r, 0 ≤ y r)
    (z : κ → ℝ) (hAz : ∀ r, ∑ j, A r j * z j ≤ b r)
    (hBox : ∀ j, l j ≤ z j ∧ z j ≤ u j) :
    c0 + ∑ j, c j * z j ≤
      c0 + ∑ r, y r * b r +
        ∑ j, (if 0 ≤ c j - ∑ r, y r * A r j
              then (c j - ∑ r, y r * A r j) * u j
              else (c j - ∑ r, y r * A r j) * l j) := by
  have h1 : ∑ r, y r * (∑ j, A r j * z j) ≤ ∑ r, y r * b r :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hAz r) (hy r)
  have hswap : ∑ r, y r * (∑ j, A r j * z j) = ∑ j, (∑ r, y r * A r j) * z j := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun r _ => by ring
  have h2 : ∑ j, (c j - ∑ r, y r * A r j) * z j ≤
      ∑ j, (if 0 ≤ c j - ∑ r, y r * A r j
            then (c j - ∑ r, y r * A r j) * u j
            else (c j - ∑ r, y r * A r j) * l j) := by
    refine sum_le_sum fun j _ => ?_
    split_ifs with hrc
    · exact mul_le_mul_of_nonneg_left (hBox j).2 hrc
    · exact mul_le_mul_of_nonpos_left (hBox j).1 (le_of_not_ge hrc)
  have hdecomp :
      ∑ j, c j * z j =
        (∑ j, (∑ r, y r * A r j) * z j) + ∑ j, (c j - ∑ r, y r * A r j) * z j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => by ring
  linarith

/-- Exact Farkas infeasibility pruning on a box for ANY non-negative dual `y ≥ 0`. -/
theorem farkas_infeasibility_box {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (b : ι → ℝ) (l u : κ → ℝ)
    (y : ι → ℝ) (hy : ∀ r, 0 ≤ y r)
    (hNeg : (∑ r, y r * b r) +
      ∑ j, (if 0 ≤ -(∑ r, y r * A r j)
            then (-(∑ r, y r * A r j)) * u j
            else (-(∑ r, y r * A r j)) * l j) < 0)
    (z : κ → ℝ) (hAz : ∀ r, ∑ j, A r j * z j ≤ b r)
    (hBox : ∀ j, l j ≤ z j ∧ z j ≤ u j) : False := by
  have h := weak_lp_duality_box A b l u (fun _ => 0) 0 y hy z hAz hBox
  simp only [zero_mul, sum_const_zero, zero_add, zero_sub] at h
  linarith

/-- Soundness of atomic FBBT rule `uh_v`: `u + γ x ≤ β ∧ x ∈ [xLo, xHi] → u ≤ β - min(γ xLo, γ xHi)`. -/
theorem fbbt_uhV_sound {u γ β x xLo xHi val : ℝ}
    (hV : u + γ * x ≤ β) (hxL : xLo ≤ x) (hxU : x ≤ xHi)
    (hVal : β - (if 0 ≤ γ then γ * xLo else γ * xHi) ≤ val) : u ≤ val := by
  split_ifs at hVal with hγ
  · have : γ * xLo ≤ γ * x := mul_le_mul_of_nonneg_left hxL hγ
    linarith
  · have : γ * xHi ≤ γ * x := mul_le_mul_of_nonpos_left hxU (le_of_not_ge hγ)
    linarith

/-- Soundness of atomic FBBT rule `ul_m`: `T_j ≥ 0 ∧ s ≥ sLo → val ≤ ∑ T_j sLo → val ≤ ∑ T_j s`. -/
theorem fbbt_ulM_sound {nm : ℕ} {Tj s sLo : Fin nm → ℝ} {val : ℝ}
    (hT : ∀ l, 0 ≤ Tj l) (hs : ∀ l, sLo l ≤ s l)
    (hVal : val ≤ ∑ l, Tj l * sLo l) : val ≤ ∑ l, Tj l * s l := by
  have h := sum_le_sum fun l (_ : l ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hs l) (hT l)
  linarith

/-- Soundness of atomic FBBT rule `uh_m`: `T_j ≥ 0 ∧ s ≤ sHi → ∑ T_j sHi ≤ val → ∑ T_j s ≤ val`. -/
theorem fbbt_uhM_sound {nm : ℕ} {Tj s sHi : Fin nm → ℝ} {val : ℝ}
    (hT : ∀ l, 0 ≤ Tj l) (hs : ∀ l, s l ≤ sHi l)
    (hVal : ∑ l, Tj l * sHi l ≤ val) : ∑ l, Tj l * s l ≤ val := by
  have h := sum_le_sum fun l (_ : l ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hs l) (hT l)
  linarith

/-- Soundness of atomic FBBT rule `sh_s`: `∑ s ≤ 1 ∧ s ≥ sLo → s_k ≤ 1 - ∑_{l ≠ k} sLo_l ≤ val`. -/
theorem fbbt_shS_sound {nm : ℕ} {s sLo : Fin nm → ℝ} {k : Fin nm} {val : ℝ}
    (hSum : ∑ l, s l ≤ 1) (hs : ∀ l, sLo l ≤ s l)
    (hVal : 1 - ∑ l ∈ Finset.univ.erase k, sLo l ≤ val) : s k ≤ val := by
  have h1 : s k + ∑ l ∈ Finset.univ.erase k, s l = ∑ l, s l := Finset.add_sum_erase _ _ (mem_univ k)
  have h2 : ∑ l ∈ Finset.univ.erase k, sLo l ≤ ∑ l ∈ Finset.univ.erase k, s l :=
    sum_le_sum fun l _ => hs l
  linarith

/-- Soundness of atomic FBBT rule `sh_m`: `T_jk > 0 ∧ ∑ T_jl s_l ≤ uHi → s_k ≤ val`. -/
theorem fbbt_shM_sound {nm : ℕ} {Tj s sLo : Fin nm → ℝ} {k : Fin nm} {uHi val : ℝ}
    (hT : ∀ l, 0 ≤ Tj l) (hTk : 0 < Tj k) (hs : ∀ l, sLo l ≤ s l)
    (hU : ∑ l, Tj l * s l ≤ uHi)
    (hVal : uHi - ∑ l ∈ Finset.univ.erase k, Tj l * sLo l ≤ Tj k * val) : s k ≤ val := by
  have h1 : Tj k * s k + ∑ l ∈ Finset.univ.erase k, Tj l * s l = ∑ l, Tj l * s l :=
    Finset.add_sum_erase _ _ (mem_univ k)
  have h2 : ∑ l ∈ Finset.univ.erase k, Tj l * sLo l ≤ ∑ l ∈ Finset.univ.erase k, Tj l * s l :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hs l) (hT l)
  have hmul : Tj k * s k ≤ Tj k * val := by linarith
  exact le_of_mul_le_mul_left hmul hTk

/-- Soundness of atomic FBBT rule `sl_m`: `T_jk > 0 ∧ uLo ≤ ∑ T_jl s_l → val ≤ s_k`. -/
theorem fbbt_slM_sound {nm : ℕ} {Tj s sHi : Fin nm → ℝ} {k : Fin nm} {uLo val : ℝ}
    (hT : ∀ l, 0 ≤ Tj l) (hTk : 0 < Tj k) (hs : ∀ l, s l ≤ sHi l)
    (hU : uLo ≤ ∑ l, Tj l * s l)
    (hVal : Tj k * val ≤ uLo - ∑ l ∈ Finset.univ.erase k, Tj l * sHi l) : val ≤ s k := by
  have h1 : Tj k * s k + ∑ l ∈ Finset.univ.erase k, Tj l * s l = ∑ l, Tj l * s l :=
    Finset.add_sum_erase _ _ (mem_univ k)
  have h2 : ∑ l ∈ Finset.univ.erase k, Tj l * s l ≤ ∑ l ∈ Finset.univ.erase k, Tj l * sHi l :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hs l) (hT l)
  have hmul : Tj k * val ≤ Tj k * s k := by linarith
  exact le_of_mul_le_mul_left hmul hTk

/-- Binary B&B split coverage: any point in `[lo, hi]` lies in `[lo, mid]` or `[mid, hi]`. -/
theorem split_cover_sound {x lo mid hi : ℝ} (hL : lo ≤ x) (hU : x ≤ hi) :
    (lo ≤ x ∧ x ≤ mid) ∨ (mid ≤ x ∧ x ≤ hi) := by
  rcases le_total x mid with h | h
  · exact Or.inl ⟨hL, h⟩
  · exact Or.inr ⟨h, hU⟩

/-- Contiguous interval partition coverage of `[a, b]` by structural induction on interval list. -/
def IsContiguousPartition (a b : ℝ) : List (ℝ × ℝ) → Prop
  | [] => False
  | [(l, u)] => l = a ∧ l ≤ u ∧ u = b
  | (l, u) :: (l', u') :: rest => l = a ∧ l ≤ u ∧ u = l' ∧ IsContiguousPartition u b ((l', u') :: rest)

theorem contiguous_partition_covers {a b x : ℝ} {ivs : List (ℝ × ℝ)}
    (hPart : IsContiguousPartition a b ivs) (hxL : a ≤ x) (hxU : x ≤ b) :
    ∃ iv ∈ ivs, iv.1 ≤ x ∧ x ≤ iv.2 := by
  induction ivs generalizing a with
  | nil => exact False.elim hPart
  | cons hd tl ih =>
    rcases hd with ⟨l, u⟩
    cases tl with
    | nil =>
      rcases hPart with ⟨rfl, _, rfl⟩
      exact ⟨(l, u), List.Mem.head _, hxL, hxU⟩
    | cons hd2 tl2 =>
      rcases hd2 with ⟨l', u'⟩
      rcases hPart with ⟨rfl, _, rfl, hRest⟩
      rcases le_total x u with hxu | hux
      · exact ⟨(l, u), List.Mem.head _, hxL, hxu⟩
      · rcases ih hRest hux with ⟨iv, hmem, h1, h2⟩
        exact ⟨iv, List.Mem.tail _ hmem, h1, h2⟩

-- ============================================================================
-- Section 5: Exact Shortest-Vector Lower Bound `λ₁²(L_{n,m}(c))`
-- ============================================================================

/-- Any vector with spread `v_a - v_b ≥ 2` has `Q_c(v) ≥ 2` whenever `1 + n c > 0`. -/
theorem spread_ge_two_norm_ge_two {n : ℕ} (hn : 0 < n) {c : ℝ} (hpd : 0 < 1 + (n : ℝ) * c)
    {v : Fin n → ℝ} {a b : Fin n} (hab : a ≠ b) (hsp : 2 ≤ v a - v b) :
    (2 : ℝ) ≤ Q_c c v := by
  rw [Q_c_orth_decomp hn c v]
  have halpha_nn : 0 ≤ (n : ℝ) * (1 + (n : ℝ) * c) * (coordMean v) ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hpd)) (sq_nonneg _)
  have hpair : (centered v a) ^ 2 + (centered v b) ^ 2 ≤ ∑ i : Fin n, (centered v i) ^ 2 := by
    have hb : b ∈ Finset.univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ (mem_univ a), ← Finset.add_sum_erase _ _ hb]
    have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase a).erase b, (centered v i) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hdiff : centered v a - centered v b = v a - v b := by unfold centered; ring
  have h2 : (2 : ℝ) ≤ (centered v a) ^ 2 + (centered v b) ^ 2 := by
    have hident : 2 * ((centered v a) ^ 2 + (centered v b) ^ 2) =
        (centered v a - centered v b) ^ 2 + (centered v a + centered v b) ^ 2 := by ring
    nlinarith [sq_nonneg (centered v a + centered v b)]
  linarith

/-- Nearest-integer minimization of `(q/m + j/n)²` over `q ∈ ℤ`: attained at `q0 = ⌊-j*m/n⌋` or `q0 + 1`. -/
theorem nearest_int_sq_min {m n j : ℕ} (hm : 0 < m) (hn : 0 < n) (q q0 : ℤ)
    (hq0L : (q0 : ℝ) ≤ -((j : ℝ) * (m : ℝ) / (n : ℝ)))
    (hq0U : -((j : ℝ) * (m : ℝ) / (n : ℝ)) ≤ (q0 : ℝ) + 1) :
    min (((q0 : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2)
        ((((q0 + 1 : ℤ) : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2) ≤
      ((q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq0L' : (q0 : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ) ≤ 0 := by
    have : (q0 : ℝ) + (j : ℝ) * (m : ℝ) / (n : ℝ) ≤ 0 := by linarith
    have hEq : (q0 : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ) =
        ((q0 : ℝ) + (j : ℝ) * (m : ℝ) / (n : ℝ)) / (m : ℝ) := by field_simp [ne_of_gt hmR, ne_of_gt hnR]
    rw [hEq]
    exact div_nonpos_of_nonpos_of_nonneg this (le_of_lt hmR)
  have hq0U' : 0 ≤ ((q0 + 1 : ℤ) : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ) := by
    push_cast
    have : 0 ≤ (q0 : ℝ) + 1 + (j : ℝ) * (m : ℝ) / (n : ℝ) := by linarith
    have hEq : ((q0 : ℝ) + 1) / (m : ℝ) + (j : ℝ) / (n : ℝ) =
        ((q0 : ℝ) + 1 + (j : ℝ) * (m : ℝ) / (n : ℝ)) / (m : ℝ) := by field_simp [ne_of_gt hmR, ne_of_gt hnR]
    rw [hEq]
    exact div_nonneg this (le_of_lt hmR)
  rcases le_or_gt q q0 with hle | hgt
  · refine le_trans (min_le_left _ _) ?_
    have hqR : (q : ℝ) ≤ (q0 : ℝ) := Int.cast_le.mpr hle
    have hdiv : (q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ) ≤ (q0 : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ) := by
      gcongr
    nlinarith
  · refine le_trans (min_le_right _ _) ?_
    have hle2 : q0 + 1 ≤ q := by omega
    have hqR : ((q0 + 1 : ℤ) : ℝ) ≤ (q : ℝ) := Int.cast_le.mpr hle2
    have hdiv : ((q0 + 1 : ℤ) : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ) ≤ (q : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ) := by
      gcongr
    nlinarith

/-- Complete finite shortest-vector lower bound theorem for `L_{n,m}(c)`.
If `lamLb ≤ 2`, `lamLb ≤ α / m²`, and for every `1 ≤ j ≤ n - 1` both nearest integers `q ∈ {q0, q0 + 1}`
give `lamLb ≤ Q_c(stepVec n m j q)`, then EVERY nonzero `v ∈ L_{n,m}(c)` satisfies `lamLb ≤ Q_c(v)`. -/
theorem lambda1_sq_lower_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) {c lamLb : ℝ}
    (hpd : 0 < 1 + (n : ℝ) * c)
    (hTwo : lamLb ≤ 2)
    (hJ0 : lamLb ≤ (n : ℝ) * (1 + (n : ℝ) * c) / ((m : ℝ) ^ 2))
    (hStep : ∀ j : ℕ, 1 ≤ j → j < n → ∃ q0 : ℤ,
      (q0 : ℝ) ≤ -((j : ℝ) * (m : ℝ) / (n : ℝ)) ∧
      -((j : ℝ) * (m : ℝ) / (n : ℝ)) ≤ (q0 : ℝ) + 1 ∧
      lamLb ≤ ((j : ℝ) * ((n : ℝ) - (j : ℝ))) / (n : ℝ) +
        (n : ℝ) * (1 + (n : ℝ) * c) * ((q0 : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2 ∧
      lamLb ≤ ((j : ℝ) * ((n : ℝ) - (j : ℝ))) / (n : ℝ) +
        (n : ℝ) * (1 + (n : ℝ) * c) * (((q0 + 1 : ℤ) : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2) :
    ∀ v : Fin n → ℝ, IsLatticeVec n m v → v ≠ 0 → lamLb ≤ Q_c c v := by
  have hn0 : 0 < n := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have halpha : 0 < (n : ℝ) * (1 + (n : ℝ) * c) := mul_pos (Nat.cast_pos.mpr hn0) hpd
  intro v hv hne
  rcases hv with ⟨z, q, hvz⟩
  by_cases hsp : ∃ a b : Fin n, z b + 2 ≤ z a
  · rcases hsp with ⟨a, b, hab_z⟩
    have hab : a ≠ b := by intro hEq; subst hEq; omega
    have hv_sp : 2 ≤ v a - v b := by
      rw [hvz a, hvz b]
      have : (z b : ℝ) + 2 ≤ (z a : ℝ) := by exact_mod_cast hab_z
      linarith
    exact le_trans hTwo (spread_ge_two_norm_ge_two hn0 hpd hab hv_sp)
  · -- Spread of `z` is at most 1: every `z i ∈ {z0, z0 + 1}` where `z0 = min_i z i`.
    push Not at hsp
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, mem_univ _⟩
    obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ z hne_univ
    let z0 : ℤ := z i0
    have hz_bin : ∀ i : Fin n, z i = z0 ∨ z i = z0 + 1 := by
      intro i
      have h1 : z0 ≤ z i := hi0_min i (mem_univ i)
      have h2 : z i < z0 + 2 := hsp i i0
      omega
    -- Sort `v` so the `j` coordinates with `z i = z0 + 1` come first!
    let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -v i)
    let v' : Fin n → ℝ := v ∘ σ
    have hv'_Q : Q_c c v' = Q_c c v := Q_c_comp_perm c v σ
    rw [← hv'_Q]
    let j : ℕ := (Finset.univ.filter (fun i : Fin n => z i = z0 + 1)).card
    let q' : ℤ := q + (m : ℤ) * z0
    have hj_lt : j < n := by
      have hi0_not : i0 ∉ Finset.univ.filter (fun i : Fin n => z i = z0 + 1) := by
        simp [z0]
      have hss : Finset.univ.filter (fun i : Fin n => z i = z0 + 1) ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun hEq => hi0_not (by rw [hEq]; exact mem_univ i0)⟩
      simpa [Fintype.card_fin] using Finset.card_lt_card hss
    -- Show `v' = stepVec n m j q'`!
    have hv'_eq : v' = stepVec n m j q' := by
      have hv_anti : Antitone v' := by
        intro a b hab
        have hmono := Tuple.monotone_sort (fun i => -v i) hab
        change -v (σ a) ≤ -v (σ b) at hmono
        change v (σ b) ≤ v (σ a)
        linarith
      have hval_hi : ∀ i : Fin n, z i = z0 + 1 → v i = 1 + (q' : ℝ) / (m : ℝ) := by
        intro i hi; rw [hvz i, hi]; simp only [q']; push_cast; field_simp [ne_of_gt hmR]; ring
      have hval_lo : ∀ i : Fin n, z i = z0 → v i = (q' : ℝ) / (m : ℝ) := by
        intro i hi; rw [hvz i, hi]; simp only [q']; push_cast; field_simp [ne_of_gt hmR]; ring
      have hcard_hi : (Finset.univ.filter (fun i : Fin n => z (σ i) = z0 + 1)).card = j := by
        dsimp only [j]
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
        · intro i₁ _ i₂ _ h; exact σ.injective h
        · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
          exact ⟨σ.symm b, by simp [hb], by simp⟩
      -- If `z (σ i) = z0 + 1` and `z (σ i') = z0`, then `i < i'` because `v'` is Antitone and `1 + q'/m > q'/m`!
      have hsep : ∀ a b : Fin n, z (σ a) = z0 + 1 → z (σ b) = z0 → a.val < b.val := by
        intro a b ha hb
        by_contra hge
        have hle : b ≤ a := Fin.mk_le_mk.mpr (by omega)
        have h1 : v' a ≤ v' b := hv_anti hle
        change v (σ a) ≤ v (σ b) at h1
        rw [hval_hi (σ a) ha, hval_lo (σ b) hb] at h1
        linarith
      have hiff_lt : ∀ i : Fin n, z (σ i) = z0 + 1 ↔ i.val < j := by
        intro i
        constructor
        · intro hi
          have hsub : Finset.univ.filter (fun k : Fin n => k.val ≤ i.val) ⊆
              Finset.univ.filter (fun k : Fin n => z (σ k) = z0 + 1) := by
            intro k hk
            simp only [mem_filter, mem_univ, true_and] at hk ⊢
            rcases hz_bin (σ k) with hk0 | hk1
            · exfalso; have := hsep i k hi hk0; omega
            · exact hk1
          have hc1 : (Finset.univ.filter (fun k : Fin n => k.val ≤ i.val)).card = i.val + 1 := by
            have hbi : (Finset.univ.filter (fun k : Fin n => k.val ≤ i.val)).card =
                (Finset.range (i.val + 1)).card := by
              refine Finset.card_bij (fun (k : Fin n) _ => k.val) ?_ ?_ ?_
              · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk; exact mem_range.mpr (by omega)
              · intro k₁ _ k₂ _ h; exact Fin.ext h
              · intro a ha
                have ha' := mem_range.mp ha
                exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            rw [hbi, card_range]
          have hle := Finset.card_le_card hsub
          rw [hc1, hcard_hi] at hle
          omega
        · intro hlt
          rcases hz_bin (σ i) with hi0 | hi1
          · exfalso
            have hsub : Finset.univ.filter (fun k : Fin n => z (σ k) = z0 + 1) ⊆
                Finset.univ.filter (fun k : Fin n => k.val < i.val) := by
              intro k hk
              simp only [mem_filter, mem_univ, true_and] at hk ⊢
              exact hsep k i hk hi0
            have hc2 : (Finset.univ.filter (fun k : Fin n => k.val < i.val)).card = i.val := by
              have hbi : (Finset.univ.filter (fun k : Fin n => k.val < i.val)).card =
                  (Finset.range i.val).card := by
                refine Finset.card_bij (fun (k : Fin n) _ => k.val) ?_ ?_ ?_
                · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk; exact mem_range.mpr hk
                · intro k₁ _ k₂ _ h; exact Fin.ext h
                · intro a ha
                  exact ⟨⟨a, by have := mem_range.mp ha; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp ha⟩, rfl⟩
              rw [hbi, card_range]
            have hle := Finset.card_le_card hsub
            rw [hcard_hi, hc2] at hle
            omega
          · exact hi1
      funext i
      unfold stepVec
      by_cases hlt : i.val < j
      · simp only [hlt, ↓reduceIte]
        exact hval_hi (σ i) ((hiff_lt i).mpr hlt)
      · simp only [hlt, ↓reduceIte, zero_add]
        rcases hz_bin (σ i) with hi0 | hi1
        · exact hval_lo (σ i) hi0
        · exact False.elim (hlt ((hiff_lt i).mp hi1))
    rw [hv'_eq, Q_c_stepVec hn0 (Nat.le_of_lt hj_lt) c q']
    by_cases hj0 : j = 0
    · rw [hj0]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, zero_add]
      have hq'_ne : q' ≠ 0 := by
        intro hq0
        apply hne
        funext i
        have hi0 : v' (σ.symm i) = 0 := by
          rw [hv'_eq, hj0]; unfold stepVec; simp [hq0]
        simpa [v'] using hi0
      have hq'_sq : (1 : ℝ) ≤ (q' : ℝ) ^ 2 := by
        have h1 : (1 : ℤ) ≤ q' * q' := by
          rcases lt_or_gt_of_ne hq'_ne with hlt | hgt
          · have : q' ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ q' := by omega
            nlinarith
        have h1R : (1 : ℝ) ≤ ((q' * q' : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [sq] using h1R
      have hbound : (n : ℝ) * (1 + (n : ℝ) * c) / (m : ℝ) ^ 2 ≤
          (n : ℝ) * (1 + (n : ℝ) * c) * ((q' : ℝ) / (m : ℝ)) ^ 2 := by
        rw [div_pow]
        have hEq : (n : ℝ) * (1 + (n : ℝ) * c) * ((q' : ℝ) ^ 2 / (m : ℝ) ^ 2) =
            ((n : ℝ) * (1 + (n : ℝ) * c) / (m : ℝ) ^ 2) * (q' : ℝ) ^ 2 := by ring
        rw [hEq]
        have hpos : 0 ≤ (n : ℝ) * (1 + (n : ℝ) * c) / (m : ℝ) ^ 2 :=
          div_nonneg (le_of_lt halpha) (sq_nonneg _)
        nlinarith
      exact le_trans hJ0 hbound
    · have hj1 : 1 ≤ j := by omega
      rcases hStep j hj1 hj_lt with ⟨q0, hq0L, hq0U, hB0, hB1⟩
      have hmin := nearest_int_sq_min hm hn0 q' q0 hq0L hq0U
      rcases min_cases (((q0 : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2)
          ((((q0 + 1 : ℤ) : ℝ) / (m : ℝ) + (j : ℝ) / (n : ℝ)) ^ 2) with ⟨hmL, _⟩ | ⟨hmR', _⟩
      · rw [hmL] at hmin
        have hmul := mul_le_mul_of_nonneg_left hmin (le_of_lt halpha)
        linarith
      · rw [hmR'] at hmin
        have hmul := mul_le_mul_of_nonneg_left hmin (le_of_lt halpha)
        linarith

/-- Certified exact shortest-vector lower bound `λ₁²(L_{18,7}(1)) ≥ 2`. -/
theorem lambda1_sq_L18_7_1 :
    ∀ v : Fin 18 → ℝ, IsLatticeVec 18 7 v → v ≠ 0 → (2 : ℝ) ≤ Q_c 1 v := by
  refine lambda1_sq_lower_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro j hj1 hjlt
  interval_cases j <;> solve
    | (refine ⟨-1, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-2, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-3, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-4, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-5, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-6, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-7, ?_, ?_, ?_, ?_⟩ <;> norm_num)

/-- Certified exact shortest-vector lower bound `λ₁²(L_{19,7}(1)) ≥ 2`. -/
theorem lambda1_sq_L19_7_1 :
    ∀ v : Fin 19 → ℝ, IsLatticeVec 19 7 v → v ≠ 0 → (2 : ℝ) ≤ Q_c 1 v := by
  refine lambda1_sq_lower_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro j hj1 hjlt
  interval_cases j <;> solve
    | (refine ⟨-1, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-2, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-3, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-4, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-5, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-6, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-7, ?_, ?_, ?_, ?_⟩ <;> norm_num)

/-- Certified exact shortest-vector lower bound `λ₁²(L_{21,8}(1)) ≥ 2`. -/
theorem lambda1_sq_L21_8_1 :
    ∀ v : Fin 21 → ℝ, IsLatticeVec 21 8 v → v ≠ 0 → (2 : ℝ) ≤ Q_c 1 v := by
  refine lambda1_sq_lower_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro j hj1 hjlt
  interval_cases j <;> solve
    | (refine ⟨-1, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-2, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-3, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-4, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-5, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-6, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-7, ?_, ?_, ?_, ?_⟩ <;> norm_num)
    | (refine ⟨-8, ?_, ?_, ?_, ?_⟩ <;> norm_num)

-- ============================================================================
-- Section 6: Strict Real-Number Covering & Packing-Covering Record Theorems
-- ============================================================================

/-- Strict `γ₁₈` record (`L_{18,7}(1)`): beats BOTH Pullagurla's implicit `L_{18,7}(5/4)`
(`γ² = 1042817071 / 305138288 ≈ 1.848654²`) AND `BW_16 ⊕ A_2` (`γ² = 13/3 ≈ 2.081666²`). -/
theorem gamma_18_strict_beat {R2 lam1Sq : ℝ}
    (hR2 : R2 ≤ 427 / 250) (hLam : (2 : ℝ) ≤ lam1Sq) :
    4 * R2 / lam1Sq < 1042817071 / 305138288 ∧ 4 * R2 / lam1Sq < 13 / 3 := by
  have hLamPos : (0 : ℝ) < lam1Sq := by linarith
  have h1 : 4 * R2 / lam1Sq ≤ 4 * (427 / 250) / 2 := by
    rw [div_le_div_iff₀ hLamPos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  constructor <;> linarith

/-- Strict `γ₁₉` record (`L_{19,7}(1)`): beats `A₁₉⁵` (`γ² = 96/25 ≈ 1.959592²`). -/
theorem gamma_19_strict_beat {R2 lam1Sq : ℝ}
    (hR2 : R2 ≤ 37 / 20) (hLam : (2 : ℝ) ≤ lam1Sq) :
    4 * R2 / lam1Sq < 96 / 25 := by
  have hLamPos : (0 : ℝ) < lam1Sq := by linarith
  have h1 : 4 * R2 / lam1Sq ≤ 4 * (37 / 20) / 2 := by
    rw [div_le_div_iff₀ hLamPos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

/-- Strict `γ₂₁` record (`L_{21,8}(1)`): beats `Λ₂₁*` (`γ² = 4`). -/
theorem gamma_21_strict_beat {R2 lam1Sq : ℝ}
    (hR2 : R2 ≤ 199 / 100) (hLam : (2 : ℝ) ≤ lam1Sq) :
    4 * R2 / lam1Sq < 4 := by
  have hLamPos : (0 : ℝ) < lam1Sq := by linarith
  have h1 : 4 * R2 / lam1Sq ≤ 4 * (199 / 100) / 2 := by
    rw [div_le_div_iff₀ hLamPos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

/-- Strict `Θ₂₁` record (`L_{21,8}(4/5)`): using Mathlib's `Real.pi_lt_d6 : Real.pi < 3.141593`
and exact `det(G) = 1 + 21 · (4/5) = 89/5` (`covol² = 89/320`), proves strictly
`Θ(L_{21,8}(4/5))² < 27.77314²` (`A₂₁¹¹` baseline from Garber arXiv:2611.28562v2 Table 1).
Note `21!! = 13,749,310,575` so `V₂₁² = 2²² · π²⁰ / (21!!)²`. -/
theorem theta_21_strict_beat {R2 : ℝ} (hR2_nn : 0 ≤ R2) (hR2 : R2 ≤ 242 / 125) :
    ((2 ^ 22 : ℝ) * Real.pi ^ 20 / ((13749310575 : ℝ) ^ 2)) *
      ((64 : ℝ) / (gramMatrix 21 (4 / 5 : ℝ)).det) * R2 ^ 21 <
      (2777314 / 100000 : ℝ) ^ 2 := by
  rw [det_gramMatrix]
  have hpi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h := Real.pi_lt_d6
    norm_num at h ⊢
    exact h
  have hpi_pow : Real.pi ^ 20 < (3141593 / 1000000 : ℝ) ^ 20 :=
    pow_lt_pow_left₀ hpi_lt (le_of_lt Real.pi_pos) (by norm_num)
  have hr2_pow : R2 ^ 21 ≤ (242 / 125 : ℝ) ^ 21 :=
    pow_le_pow_left₀ hR2_nn hR2 21
  have hstep1 :
      ((2 ^ 22 : ℝ) * Real.pi ^ 20 / ((13749310575 : ℝ) ^ 2)) *
        ((64 : ℝ) / (1 + (21 : ℝ) * (4 / 5 : ℝ))) * R2 ^ 21 ≤
      ((2 ^ 22 : ℝ) * Real.pi ^ 20 / ((13749310575 : ℝ) ^ 2)) *
        ((64 : ℝ) / (1 + (21 : ℝ) * (4 / 5 : ℝ))) * (242 / 125 : ℝ) ^ 21 := by
    gcongr
  have hstep2 :
      ((2 ^ 22 : ℝ) * Real.pi ^ 20 / ((13749310575 : ℝ) ^ 2)) *
        ((64 : ℝ) / (1 + (21 : ℝ) * (4 / 5 : ℝ))) * (242 / 125 : ℝ) ^ 21 <
      ((2 ^ 22 : ℝ) * (3141593 / 1000000 : ℝ) ^ 20 / ((13749310575 : ℝ) ^ 2)) *
        ((64 : ℝ) / (1 + (21 : ℝ) * (4 / 5 : ℝ))) * (242 / 125 : ℝ) ^ 21 := by
    gcongr
  have hstep3 :
      ((2 ^ 22 : ℝ) * (3141593 / 1000000 : ℝ) ^ 20 / ((13749310575 : ℝ) ^ 2)) *
        ((64 : ℝ) / (1 + (21 : ℝ) * (4 / 5 : ℝ))) * (242 / 125 : ℝ) ^ 21 <
      (2777314 / 100000 : ℝ) ^ 2 := by
    norm_num
  exact lt_of_le_of_lt hstep1 (lt_trans hstep2 hstep3)

end LatticeCoverings.OpenCoverings
