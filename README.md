<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="High-Dimensional Lattice Covering and Packing-Covering Records (v1.0.0: 8 open world records, 12,979 exact rational B&amp;B leaves, Lean 4.36.0 + Mathlib4)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/lattice-covering-records/releases/tag/v1.0.0"><img src="https://img.shields.io/github/v/release/inSeas0n/lattice-covering-records?style=flat-square&color=e5a000&label=Release" alt="Release v1.0.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25109001"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.25109001.svg" alt="DOI 10.5281/zenodo.25109001"></a>
  <a href="https://doi.org/10.5281/zenodo.25109000"><img src="https://img.shields.io/badge/Concept_DOI-10.5281%2Fzenodo.25109000-5c6370?style=flat-square" alt="Concept DOI 10.5281/zenodo.25109000"></a>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/lattice-covering-records/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/lattice-covering-records/ci.yml?branch=main&style=flat-square&label=CI" alt="Verify Lattice Covering Records"></a>
  <a href="https://orcid.org/0009-0007-1081-324X"><img src="https://img.shields.io/badge/ORCID-0009--0007--1081--324X-a6ce39?style=flat-square&logo=orcid&logoColor=white" alt="ORCID"></a>
  <a href="https://jordanendres.com"><img src="https://img.shields.io/badge/Author_Site-jordanendres.com-7472fe?style=flat-square" alt="Author Website"></a>
</p>

<p align="center">
  <a href="LICENSE"><img src="https://img.shields.io/badge/Code-MIT-3085ff?style=flat-square" alt="Code License: MIT"></a>
  <a href="LICENSE-DATA-CC0"><img src="https://img.shields.io/badge/Certificates_%26_Data-CC0--1.0-30b89b?style=flat-square" alt="Data License: CC0-1.0"></a>
  <a href="LICENSE-PAPER-CCBY4"><img src="https://img.shields.io/badge/Preprint-CC--BY--4.0-8b5cf6?style=flat-square" alt="Preprint License: CC-BY-4.0"></a>
</p>

# High-Dimensional Lattice Covering and Packing-Covering Records (`v1.0.0`, `n = 13, 15, 18, 19, 21`)

**Version `v1.0.0` DOI:** [`10.5281/zenodo.25109001`](https://doi.org/10.5281/zenodo.25109001) *(Concept: [`10.5281/zenodo.25109000`](https://doi.org/10.5281/zenodo.25109000))* · **Preprint Source:** [`paper/main.tex`](paper/main.tex) · **Author:** Jordan D. Endres (Independent Researcher · [jordanendres.com](https://jordanendres.com) · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X))

> **Eight machine-checked open world records for lattice covering thickness ($`\Theta_n`$) and packing-covering constant ($`\gamma_n`$) across dimensions $`n \in \{13, 15, 18, 19, 21\}`$**, plus an independent dimension-12 ground-truth control ($`L_{12,5}(79/100)`$), certified with **zero floating-point arithmetic** via exact rational McCormick / FBBT / Neumaier–Shcherbina branch-and-bound proof trees and formally verified end-to-end in **Lean 4.36.0 + Mathlib4** (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/records-chart-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/records-chart-light.svg">
    <img alt="Certified open lattice covering thickness and packing-covering world records versus prior benchmarks and exact rational branch-and-bound tree sizes across 12,979 leaves" src="assets/records-chart-light.svg" width="100%">
  </picture>
</p>

---

## Certified World Records & Control

All nine lattices belong to the rank-one symmetric family $`L_{n,m}(c) = (\mathbb{Z}^n + \mathbb{Z}\cdot\frac{1}{m}\mathbf{1},\ I_n + c\,\mathbf{1}\mathbf{1}^\top)`$ with exact Gram determinant $`\det G(c) = 1 + nc`$, exact subgroup index $`[L_{n,m} : \mathbb{Z}^n] = m`$, and exact covolume squared $`\mathrm{covol}^2 = (1 + nc)/m^2`$.

| Target | Lattice $L_{n,m}(c)$ | Exact $R^2_{\mathrm{cert}}$ | Exact $\lambda_1^2$ | Exact $\mathrm{covol}^2$ | Certified Bound | Prior Best | Prior Reference | B&B Leaves |
|---|---|---:|---:|---:|---:|---:|---|---:|
| Control | $L_{12,5}(79/100)$ | `243/200` | `179/100` | `262/625` | $R^2 \le 1.215$ | `1.209730` *(exact)* | Pullagurla (`decomposition.ai`, Dec 2026) | `979` |
| **$\Theta_{13}$** | **$L_{13,5}(19/20)$** | `2649/2000` | `39/20` | `267/500` | **`7.742992`** | `7.762108` | $L_{13}^c$ (DSV 2008; Garber `arXiv:2611.28562v2` Table 1) | `1,039` |
| **$\gamma_{13}$** | **$L_{13,5}(1)$** | `133/100` | `2` | `14/25` | **`1.630951`** | `1.698416` | Pullagurla Nov 25, 2026 rescaled $A_{14}^5$ proj. ($`\gamma^2 = 75/26`$) | `930` |
| **$\Theta_{15}$** | **$L_{15,6}(13/25)$** | `1423/1000` | `38/25` | `11/45` | **`10.873691`** | `10.911549` | Pullagurla $L_{15,7}(1/2)$ (`decomposition.ai`, 2026-12-07) | `1,652` |
| **$\gamma_{15}$** | **$L_{15,6}(1)$** | `307/200` | `2` | `4/9` | **`1.752142`** | `1.755942` | Pullagurla Dec 2026 $BW_{16}$ min-vec proj. ($`\gamma^2 = 37/12`$) | `236` |
| **$\gamma_{18}$** | **$L_{18,7}(1)$** | `427/250` | `2` | `19/49` | **`1.848243`** | `1.848654` | Pullagurla implicit $L_{18,7}(5/4)$ & $BW_{16} \oplus A_2$ (`2.081666`) | `3,612` |
| **$\gamma_{19}$** | **$L_{19,7}(1)$** | `37/20` | `2` | `20/49` | **`1.923539`** | `1.959592` | $A_{19}^5$ ($`\gamma^2 = 96/25`$) | `482` |
| **$\gamma_{21}$** | **$L_{21,8}(1)$** | `199/100` | `2` | `11/32` | **`1.994994`** | `2.000000` | $\Lambda_{21}^{\ast}$ (`<= 2.0`, Leech dual proj.; $A_{21}^{11}$ `2.044949`) | `856` |
| **$\Theta_{21}$** | **$L_{21,8}(4/5)$** | `242/125` | `9/5` | `89/320` | **`27.222903`** | `27.773140` | $A_{21}^{11}$ (Garber `arXiv:2611.28562v2` Table 1) | `3,193` |

*(Total across all 9 certificates: `67` contiguous $`\bar{x}`$ intervals, `12,979` B&B leaves = `12,037` feasible + `35` box-infeasible + `907` Farkas-infeasible. All $`\Theta_n`$ inequalities use Mathlib4's proved upper bound $`\pi \lt 3141593/1000000`$ (`Real.pi_lt_d6`); conservative rational cutoffs `< 7.762107` and `< 10.911548` are enforced for $`\Theta_{13}`$ and $`\Theta_{15}`$.)*

---

## Three Independent Zero-Float Verification Layers

1. **Bare-Stdlib Exact Rational Python Verifier (`verify_coverings_exact.py`):**
   Uses exclusively `fractions.Fraction` and `int` (zero `float`, `math`, `numpy`, or `scipy`), rejects non-RFC-8259 constants and floating-point tokens, independently checks all 9 exact JSON certificates in [`certs/`](certs/), verifies parity with `certs/exact_covering_campaign_summary.json`, and checks `SHA256SUMS.txt`.
2. **Pure `Init`-Only Lean 4.36.0 Kernel Checker (`lean_coverings/`):**
   Compiles and executes all 9 exact integer-scaled certificates inside the Lean 4.36.0 kernel with **zero Mathlib imports**, **zero `sorry`**, and **zero `native_decide`**. Audited in [`lean_coverings/CertAxioms.lean`](lean_coverings/CertAxioms.lean) under `-D warningAsError=true -D warn.sorry=true`, and paired with four failing negative soundness controls (`Neg_Gap.lean`, `Neg_DualSign.lean`, `Neg_TightBound.lean`, `Neg_BadPi.lean`).
3. **End-to-End Lean 4.36.0 + Mathlib4 Real-Analysis Soundness Bridge (`lean/`):**
   Formalizes the entire mathematical reduction over $\mathbb{R}$ and connects `LeanCoverings.ExactChecker` directly to all nine world-record theorems:
   - [`lean/LatticeCoverings/OpenCoverings.lean`](lean/LatticeCoverings/OpenCoverings.lean): orthogonal decomposition, Sylvester determinant $\det(I_n + c\mathbf{1}\mathbf{1}^\top) = 1 + nc$, Voronoi symmetry reduction (`voronoi_symmetry_reduction`), McCormick/FBBT/LP/Farkas soundness, and shortest-vector lower bound (`lambda1_sq_lower_bound`).
   - [`lean/LatticeCoverings/OpenCoveringsBridge.lean`](lean/LatticeCoverings/OpenCoveringsBridge.lean): bridges the executable `Init`-only checker to $\mathbb{R}$ (`verifyCert_sound`, `checkLambda1SqLb_sound`, `checkGammaSqBeat_sound`, `checkThetaSqBeat_sound`).
   - [`lean/LatticeCoverings/OpenCoveringsMeasure.lean`](lean/LatticeCoverings/OpenCoveringsMeasure.lean): closes both textbook geometric boundaries inside Mathlib4 — the Euclidean $`n`$-ball Lebesgue volume formula (`volume_unitBall_sq_eq`, `volume_ball_sqrt_sq_eq`, `thetaSqReal_eq_measure_div_covol_sq`, `geomTheta_lt_of_thetaSqReal_lt`) and the exact additive subgroup index $[L_{n,m} : \mathbb{Z}^n] = m$ (`LnmQuotientEquivZMod : L_{n,m} / ℤⁿ ≃+ ZMod m`, `ZSubgroup_relIndex_LnmSubgroup`, `covol_sq_Lnm_eq`).
   - [`lean/LatticeCoverings/OpenCoveringsRecords.lean`](lean/LatticeCoverings/OpenCoveringsRecords.lean): single-theorem end-to-end proofs (`end_to_end_control_L12_5`, `end_to_end_Theta_13`, `end_to_end_gamma_13`, `end_to_end_Theta_15`, `end_to_end_gamma_15`, `end_to_end_gamma_18`, `end_to_end_gamma_19`, `end_to_end_gamma_21`, `end_to_end_Theta_21`), including direct `MeasureTheory.volume` / `AddSubgroup.relIndex` unsquared covering-thickness bounds on all three $\Theta$ records. Audited via [`lean/LatticeCoverings/OpenCoveringsAxioms.lean`](lean/LatticeCoverings/OpenCoveringsAxioms.lean) (`[propext, Classical.choice, Quot.sound]` only), paired with failing negative control [`lean/LatticeCoverings/OpenCoveringsNeg.lean`](lean/LatticeCoverings/OpenCoveringsNeg.lean).

---

## Quick Verification

```bash
# 1. Bare-stdlib zero-float Python 3 verifier (zero third-party packages required)
python3 verify_coverings_exact.py --check-sha256

# 2. Full pytest tamper/hygiene suite and ruff lint
pytest tests/ -v
ruff check verify_coverings_exact.py tests/

# 3. Pure Init-only Lean 4.36.0 kernel certificates (zero Mathlib download)
cd lean_coverings
lake build
lake env lean -D warningAsError=true -D warn.sorry=true CertAxioms.lean
! lake env lean Neg_Gap.lean
! lake env lean Neg_DualSign.lean
! lake env lean Neg_TightBound.lean
! lake env lean Neg_BadPi.lean

# 4. Full Lean 4.36.0 + Mathlib4 end-to-end real-analysis bridge
cd ../lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true LatticeCoverings/OpenCoveringsAxioms.lean
! lake env lean LatticeCoverings/OpenCoveringsNeg.lean
```

---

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

---

## Citation & Archival Identifiers

- **Zenodo Version `v1.0.0` DOI:** [`10.5281/zenodo.25109001`](https://doi.org/10.5281/zenodo.25109001)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25109000`](https://doi.org/10.5281/zenodo.25109000)
- **Machine-Readable Metadata:** [`CITATION.cff`](CITATION.cff) · [`codemeta.json`](codemeta.json) · [`.zenodo.json`](.zenodo.json)

```bibtex
@dataset{Endres2026LatticeCoveringRecords,
  author    = {Endres, Jordan D.},
  title     = {Machine-Checked High-Dimensional Lattice Covering and Packing-Covering Records (n = 13, 15, 18, 19, 21) via Exact Rational Branch-and-Bound and Lean 4 + Mathlib4},
  version   = {v1.0.0},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25109001},
  url       = {https://doi.org/10.5281/zenodo.25109001},
  note      = {Concept DOI: 10.5281/zenodo.25109000; ORCID: 0009-0007-1081-324X}
}
```

---

## Licensing & AI Assistance Disclosure

This repository uses hybrid open licensing:
- **Code & Lean proofs (`verify_coverings_exact.py`, `tests/`, `lean_coverings/`, `lean/`):** [`MIT`](LICENSE) ([`LICENSE-MIT`](LICENSE-MIT))
- **Certificates, data & proof witnesses (`certs/`):** [`CC0-1.0`](LICENSE-DATA-CC0)
- **Preprint manuscript (`paper/`):** [`CC-BY-4.0`](LICENSE-PAPER-CCBY4)

**AI Assistance Disclosure:** AI assistance (**Gemini 4 Neon xHigh**) was used during software engineering, branch-and-bound certificate construction, Lean 4 formalization, and manuscript drafting. All mathematical statements, formal proofs, exact rational certificates, and empirical verification outputs remain independently machine-checked and human-verified by Jordan D. Endres.

**Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.
