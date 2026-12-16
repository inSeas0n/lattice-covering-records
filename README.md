<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="High-Dimensional Lattice Covering and Packing-Covering Records (v1.0.0: 8 open world records, 12,979 exact rational B&amp;B leaves, Lean 4.36.0 + Mathlib4)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/lattice-covering-records/releases/tag/v1.0.0"><img src="https://img.shields.io/github/v/release/inSeas0n/lattice-covering-records?style=flat-square&color=e5a000&label=Release" alt="Release v1.0.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25109001"><img src="https://img.shields.io/badge/v1.0.0_DOI-10.5281%2Fzenodo.25109001-e5a000?style=flat-square" alt="v1.0.0 DOI"></a>
  <a href="https://github.com/inSeas0n/lattice-covering-records/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/lattice-covering-records/ci.yml?branch=main&style=flat-square&label=CI" alt="CI Status"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%2F_CC0_%2F_CC--BY--4.0-3085ff?style=flat-square" alt="License: MIT / CC0-1.0 / CC-BY-4.0"></a>
  <a href="https://jordanendres.com/records#lattice-coverings"><img src="https://img.shields.io/badge/Showcase-jordanendres.com-7472fe?style=flat-square" alt="Interactive Showcase"></a>
  <a href="https://jordanendres.com/papers/lattice-covering-records.pdf"><img src="https://img.shields.io/badge/Preprint-8_pp_PDF-8b5cf6?style=flat-square" alt="Preprint PDF"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar I · Geometry](https://jordanendres.com/records) · Related: [`high-d-spherical-coverings`](https://github.com/inSeas0n/high-d-spherical-coverings) · [`lattice-quantizer-records`](https://github.com/inSeas0n/lattice-quantizer-records) · [`grassmannian-records`](https://github.com/inSeas0n/grassmannian-records) · [Agent Index](llms.txt) · [All 16 Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# High-Dimensional Lattice Covering & Packing-Covering Records (`v1.0.0`)

This repository certifies **8 open world records** for lattice covering thickness ($`\Theta_n`$) and packing-covering constant ($`\gamma_n`$) across $`n \in \{13, 15, 18, 19, 21\}`$, plus an independent dimension-12 ground-truth control ($`L_{12,5}(79/100)`$). Every bound is checked with **zero floating-point arithmetic** over `12,979` exact rational branch-and-bound leaves, a `168`-job pure-`Init` Lean 4.36.0 kernel checker, and `47` Mathlib4 theorems (`0 sorry`, `0 native_decide`).

| Target | Lattice $`L_{n,m}(c)`$ | Certified Bound | Prior Best | B&B Leaves |
| :--- | :--- | :---: | :---: | :---: |
| **$`\Theta_{13}`$** | $`L_{13,5}(19/20)`$ | **`7.742992`** | `7.762108` (DSV 2008 / Garber '26) | `1,039` |
| **$`\gamma_{13}`$** | $`L_{13,5}(1)`$ | **`1.630951`** | `1.698416` (Pullagurla Nov '26) | `930` |
| **$`\Theta_{15}`$** | $`L_{15,6}(13/25)`$ | **`10.873691`** | `10.911549` (Pullagurla Dec '26) | `1,652` |
| **$`\gamma_{15}`$** | $`L_{15,6}(1)`$ | **`1.752142`** | `1.755942` (Pullagurla Dec '26) | `236` |
| **$`\gamma_{18}`$** | $`L_{18,7}(1)`$ | **`1.848243`** | `1.848654` (Pullagurla Dec '26) | `3,612` |
| **$`\gamma_{19}`$** | $`L_{19,7}(1)`$ | **`1.923539`** | `1.959592` ($`A_{19}^5`$) | `482` |
| **$`\gamma_{21}`$** | $`L_{21,8}(1)`$ | **`1.994994`** | `2.000000` ($`\Lambda_{21}^{\ast}`$) | `856` |
| **$`\Theta_{21}`$** | $`L_{21,8}(4/5)`$ | **`27.222903`** | `27.773140` ($`A_{21}^{11}`$) | `3,193` |

*(Full table including the `979`-leaf $`L_{12,5}(79/100)`$ control and exact rational $`R^2_{\mathrm{cert}}`$, $`\lambda_1^2`$, and $`\mathrm{covol}^2`$ fractions: [`docs/RECORDS.md`](docs/RECORDS.md).)*

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/records-chart-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/records-chart-light.svg">
    <img alt="Certified open lattice covering thickness and packing-covering world records versus prior benchmarks and exact rational branch-and-bound tree sizes across 12,979 leaves" src="assets/records-chart-light.svg" width="100%">
  </picture>
</p>

## Quickstart & Independent Verification

```bash
# 1. Bare-stdlib zero-float Python 3 verifier (zero third-party packages required)
python3 verify_coverings_exact.py --check-sha256

# 2. Pytest tamper/hygiene suite and ruff lint
pytest tests/ -v && ruff check verify_coverings_exact.py tests/

# 3. Pure Init-only Lean 4.36.0 kernel certificates + 4 failing negative controls (zero Mathlib)
cd lean_coverings && lake build
lake env lean -D warningAsError=true -D warn.sorry=true CertAxioms.lean
for f in Neg_Gap.lean Neg_DualSign.lean Neg_TightBound.lean Neg_BadPi.lean; do ! lake env lean "$f"; done

# 4. Full Lean 4.36.0 + Mathlib4 end-to-end real-analysis bridge
cd ../lean && lake build
lake env lean -D warningAsError=true -D warn.sorry=true LatticeCoverings/OpenCoveringsAxioms.lean
! lake env lean LatticeCoverings/OpenCoveringsNeg.lean
```

## Deep-Dive Documentation

- **[`docs/RECORDS.md`](docs/RECORDS.md)** — Complete 9-row record & control table with exact $`L_{n,m}(c)`$ fractions, prior references, and B&B leaf breakdown (`12,979` leaves across `67` contiguous $`\bar{x}`$ intervals).
- **[`docs/PROOFS.md`](docs/PROOFS.md)** — Three independent zero-float verification layers (Python `Fraction`, pure-`Init` `lean_coverings/`, Mathlib4 real-analysis bridge `lean/`) and full repository tree.
- **[`paper/main.tex`](paper/main.tex) ([8 pp PDF](https://jordanendres.com/papers/lattice-covering-records.pdf))** — Technical monograph with complete proofs and tables (`CC-BY-4.0`).
- **[`llms.txt`](llms.txt) & [`AGENTS.md`](AGENTS.md)** — Machine discovery card (epistemic tiers, DOIs, key paths) and agent verification invariants.
- **Certificates & Proofs:** [`certs/`](certs/) (`9` exact rational JSON trees) · [`lean_coverings/`](lean_coverings/) (`Init`-only) · [`lean/`](lean/) (`Mathlib4`) · [`SHA256SUMS.txt`](SHA256SUMS.txt).

## Citation

**Author:** Jordan D. Endres (Independent Researcher · [jordanendres.com](https://jordanendres.com) · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · `jdendres93@gmail.com`)<br>
**DOIs:** `v1.0.0` [`10.5281/zenodo.25109001`](https://doi.org/10.5281/zenodo.25109001) · Concept [`10.5281/zenodo.25109000`](https://doi.org/10.5281/zenodo.25109000) · Metadata: [`CITATION.cff`](CITATION.cff) · [`codemeta.json`](codemeta.json) · [`.zenodo.json`](.zenodo.json)

<details>
<summary><strong>BibTeX (v1.0.0)</strong></summary>

```bibtex
@dataset{Endres2026LatticeCoveringRecords,
  author       = {Jordan D. Endres},
  title        = {Machine-Checked High-Dimensional Lattice Covering and Packing-Covering Records (n = 13, 15, 18, 19, 21) via Exact Rational Branch-and-Bound and Lean 4 + Mathlib4},
  year         = {2026},
  month        = dec,
  version      = {1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25109001},
  url          = {https://doi.org/10.5281/zenodo.25109001}
}
```

</details>

## Licensing & Disclosures

- **Code & Lean Proofs (`verify_coverings_exact.py`, `tests/`, `lean_coverings/`, `lean/`):** Open-source under [`MIT`](LICENSE) ([`LICENSE-MIT`](LICENSE-MIT)).
- **Certificates & Witnesses (`certs/`, `SHA256SUMS.txt`):** Public domain under [`CC0-1.0`](LICENSE-DATA-CC0).
- **Preprint Manuscript (`paper/`):** [`CC-BY-4.0`](LICENSE-PAPER-CCBY4).

*AI Assistance Disclosure: Research tooling, branch-and-bound certificate scripts, Lean 4 formalizations, and manuscript drafts are developed with AI assistance (**Gemini 4 Neon xHigh**); all mathematical statements, exact rational certificates, and Lean 4.36.0 + Mathlib4 proofs are independently machine-verified and human-reviewed.*

*Affiliation Disclaimer: This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.*
