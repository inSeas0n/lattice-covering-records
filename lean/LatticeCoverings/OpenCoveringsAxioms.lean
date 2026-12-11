import LatticeCoverings.OpenCoverings
import LatticeCoverings.OpenCoveringsBridge
import LatticeCoverings.OpenCoveringsMeasure
import LatticeCoverings.OpenCoveringsRecords

/-! Axiom audit for the Mathlib4 real-analysis soundness proofs, the end-to-end
`LeanCoverings.ExactChecker → LatticeCoverings.OpenCoverings` bridge, and ALL 9
single-theorem end-to-end covering & packing-covering record proofs.

Every theorem MUST depend ONLY on standard Lean/Mathlib axioms
(`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorryAx`, ZERO `native_decide`! -/

open LatticeCoverings.OpenCoverings
open LatticeCoverings.OpenCoveringsBridge
open LatticeCoverings.OpenCoveringsMeasure
open LatticeCoverings.OpenCoveringsRecords

-- Core Mathlib4 real-analysis soundness theorems
#print axioms LatticeCoverings.OpenCoverings.voronoi_iff_dist_ge
#print axioms LatticeCoverings.OpenCoverings.Q_c_orth_decomp
#print axioms LatticeCoverings.OpenCoverings.inner_c_orth_decomp
#print axioms LatticeCoverings.OpenCoverings.det_gramMatrix
#print axioms LatticeCoverings.OpenCoverings.abel_summation_centered
#print axioms LatticeCoverings.OpenCoverings.green_matrix_prefix_identity
#print axioms LatticeCoverings.OpenCoverings.voronoi_symmetry_reduction
#print axioms LatticeCoverings.OpenCoverings.mccormick_M1
#print axioms LatticeCoverings.OpenCoverings.mccormick_M2
#print axioms LatticeCoverings.OpenCoverings.mccormick_box
#print axioms LatticeCoverings.OpenCoverings.quad_secant_ub
#print axioms LatticeCoverings.OpenCoverings.weak_lp_duality_box
#print axioms LatticeCoverings.OpenCoverings.farkas_infeasibility_box
#print axioms LatticeCoverings.OpenCoverings.fbbt_uhV_sound
#print axioms LatticeCoverings.OpenCoverings.fbbt_ulM_sound
#print axioms LatticeCoverings.OpenCoverings.fbbt_uhM_sound
#print axioms LatticeCoverings.OpenCoverings.fbbt_shS_sound
#print axioms LatticeCoverings.OpenCoverings.fbbt_shM_sound
#print axioms LatticeCoverings.OpenCoverings.fbbt_slM_sound
#print axioms LatticeCoverings.OpenCoverings.split_cover_sound
#print axioms LatticeCoverings.OpenCoverings.contiguous_partition_covers
#print axioms LatticeCoverings.OpenCoverings.lambda1_sq_lower_bound

-- End-to-end checker-to-ℝ soundness bridge theorems
#print axioms LatticeCoverings.OpenCoveringsBridge.verifyCert_sound
#print axioms LatticeCoverings.OpenCoveringsBridge.checkLambda1SqLb_sound
#print axioms LatticeCoverings.OpenCoveringsBridge.checkGammaSqBeat_sound
#print axioms LatticeCoverings.OpenCoveringsBridge.checkThetaSqBeat_sound

-- Mathlib4 geometric boundary closures (unit-ball volume & lattice index [L_{n,m} : Z^n] = m)
#print axioms LatticeCoverings.OpenCoveringsMeasure.factNat_eq_factorial
#print axioms LatticeCoverings.OpenCoveringsMeasure.oddDoubleFactNat_eq_doubleFactorial
#print axioms LatticeCoverings.OpenCoveringsMeasure.volume_unitBall_sq_eq
#print axioms LatticeCoverings.OpenCoveringsMeasure.volume_ball_sqrt_sq_eq
#print axioms LatticeCoverings.OpenCoveringsMeasure.ZSubgroup_le_LnmSubgroup
#print axioms LatticeCoverings.OpenCoveringsMeasure.LnmQuotientEquivZMod
#print axioms LatticeCoverings.OpenCoveringsMeasure.ZSubgroup_relIndex_LnmSubgroup
#print axioms LatticeCoverings.OpenCoveringsMeasure.card_LnmSubgroup_quotient_ZSubgroup
#print axioms LatticeCoverings.OpenCoveringsMeasure.covol_sq_Lnm_eq
#print axioms LatticeCoverings.OpenCoveringsMeasure.thetaSqReal_eq_measure_div_covol_sq
#print axioms LatticeCoverings.OpenCoveringsMeasure.thetaSqReal_eq_measure_div_det_div_m_sq
#print axioms LatticeCoverings.OpenCoveringsMeasure.geomTheta_lt_of_thetaSqReal_lt

-- All 9 single-theorem end-to-end certified record proofs (8 open world records + 1 control)
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_control_L12_5
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_13
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_13
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_15
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_15
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_18
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_19
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_gamma_21
#print axioms LatticeCoverings.OpenCoveringsRecords.end_to_end_Theta_21
