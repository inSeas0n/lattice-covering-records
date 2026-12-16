# Zero-Float Verification Layers & Repository Architecture

Detailed verification architecture and repository layout offloaded from [`../README.md`](../README.md).

## Three Independent Zero-Float Verification Layers

1. **Bare-Stdlib Exact Rational Python Verifier (`verify_coverings_exact.py`):**
   Uses exclusively `fractions.Fraction` and `int` (zero `float`, `math`, `numpy`, or `scipy`), rejects non-RFC-8259 constants and floating-point tokens, independently checks all 9 exact JSON certificates in [`certs/`](../certs/), verifies parity with `certs/exact_covering_campaign_summary.json`, and checks `SHA256SUMS.txt`.
2. **Pure `Init`-Only Lean 4.36.0 Kernel Checker (`lean_coverings/`):**
   Compiles and executes all 9 exact integer-scaled certificates inside the Lean 4.36.0 kernel with **zero Mathlib imports**, **zero `sorry`**, and **zero `native_decide`**. Audited in [`lean_coverings/CertAxioms.lean`](../lean_coverings/CertAxioms.lean) under `-D warningAsError=true -D warn.sorry=true`, and paired with four failing negative soundness controls (`Neg_Gap.lean`, `Neg_DualSign.lean`, `Neg_TightBound.lean`, `Neg_BadPi.lean`).
3. **End-to-End Lean 4.36.0 + Mathlib4 Real-Analysis Soundness Bridge (`lean/`):**
   Formalizes the entire mathematical reduction over $`\mathbb{R}`$ and connects `LeanCoverings.ExactChecker` directly to all nine world-record theorems:
   - [`lean/LatticeCoverings/OpenCoverings.lean`](../lean/LatticeCoverings/OpenCoverings.lean): orthogonal decomposition, Sylvester determinant $`\det(I_n + c\mathbf{1}\mathbf{1}^\top) = 1 + nc`$, Voronoi symmetry reduction (`voronoi_symmetry_reduction`), McCormick/FBBT/LP/Farkas soundness, and shortest-vector lower bound (`lambda1_sq_lower_bound`).
   - [`lean/LatticeCoverings/OpenCoveringsBridge.lean`](../lean/LatticeCoverings/OpenCoveringsBridge.lean): bridges the executable `Init`-only checker to $`\mathbb{R}`$ (`verifyCert_sound`, `checkLambda1SqLb_sound`, `checkGammaSqBeat_sound`, `checkThetaSqBeat_sound`).
   - [`lean/LatticeCoverings/OpenCoveringsMeasure.lean`](../lean/LatticeCoverings/OpenCoveringsMeasure.lean): closes both textbook geometric boundaries inside Mathlib4 — the Euclidean $`n`$-ball Lebesgue volume formula (`volume_unitBall_sq_eq`, `volume_ball_sqrt_sq_eq`, `thetaSqReal_eq_measure_div_covol_sq`, `geomTheta_lt_of_thetaSqReal_lt`) and the exact additive subgroup index $`[L_{n,m} : \mathbb{Z}^n] = m`$ (`LnmQuotientEquivZMod : L_{n,m} / ℤⁿ ≃+ ZMod m`, `ZSubgroup_relIndex_LnmSubgroup`, `covol_sq_Lnm_eq`).
   - [`lean/LatticeCoverings/OpenCoveringsRecords.lean`](../lean/LatticeCoverings/OpenCoveringsRecords.lean): single-theorem end-to-end proofs (`end_to_end_control_L12_5`, `end_to_end_Theta_13`, `end_to_end_gamma_13`, `end_to_end_Theta_15`, `end_to_end_gamma_15`, `end_to_end_gamma_18`, `end_to_end_gamma_19`, `end_to_end_gamma_21`, `end_to_end_Theta_21`), including direct `MeasureTheory.volume` / `AddSubgroup.relIndex` unsquared covering-thickness bounds on all three $`\Theta`$ records. Audited via [`lean/LatticeCoverings/OpenCoveringsAxioms.lean`](../lean/LatticeCoverings/OpenCoveringsAxioms.lean) (`[propext, Classical.choice, Quot.sound]` only), paired with failing negative control [`lean/LatticeCoverings/OpenCoveringsNeg.lean`](../lean/LatticeCoverings/OpenCoveringsNeg.lean).

## Repository Structure

```text
lattice-covering-records/
├── assets/                     # Dual-theme Camo-safe hero and record-summary SVGs
├── certs/                      # 9 exact-rational JSON certificates + campaign summary (CC0-1.0)
├── lean_coverings/             # Pure Init-only Lean 4.36.0 checker, 9 cert modules, CertAxioms, 4 Neg_* (MIT)
├── lean/                       # Standalone Lean 4.36.0 + Mathlib4 soundness bridge & geometry proofs (MIT)
├── paper/                      # LaTeX preprint manuscript main.tex & references.bib (CC-BY-4.0)
├── tests/                      # Pytest suite with tamper controls & hygiene audits (MIT)
├── verify_coverings_exact.py   # Bare-stdlib zero-float exact rational verifier + SHA-256 checker (MIT)
├── SHA256SUMS.txt              # LF SHA-256 archival manifest over all tracked files
├── CITATION.cff / .zenodo.json / codemeta.json
└── LICENSE / LICENSE-MIT / LICENSE-DATA-CC0 / LICENSE-PAPER-CCBY4
```
