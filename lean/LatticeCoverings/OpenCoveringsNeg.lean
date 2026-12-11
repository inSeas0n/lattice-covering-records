import LatticeCoverings.OpenCoverings

/-! NEGATIVE SOUNDNESS CONTROL (NOT part of default build — MUST FAIL COMPILATION!):
Demonstrates that an insufficient covering bound `R^2 = 195/100` on `L_{21,8}(4/5)`
(`Θ_21 ≈ 29.36 > 27.77314`) CANNOT satisfy the `Θ_21` beat inequality, so Lean MUST reject this file! -/

open LatticeCoverings.OpenCoverings

theorem neg_insufficient_theta21_must_fail :
    ((2 ^ 22 : ℝ) * (3141593 / 1000000 : ℝ) ^ 20 / ((13749310575 : ℝ) ^ 2)) *
      ((64 : ℝ) / (gramMatrix 21 (4 / 5 : ℝ)).det) * (195 / 100 : ℝ) ^ 21 <
      (2777314 / 100000 : ℝ) ^ 2 := by
  rw [det_gramMatrix]
  norm_num
