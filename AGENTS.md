# lattice-covering-records — Agent Build & Verification Invariants
<!-- governance: audience=agent authority=normative lifecycle=current mutation=human-approved -->

- **Primary Verification:** Run `pytest tests/ -v && python3 verify_coverings_exact.py` before committing changes.
- **Lean Kernel Gate (`leanprover/lean4:v4.36.0`):** Run `cd lean_coverings && lake build`; forbid `sorry`, `admit`, `native_decide`, and custom axioms.
- **Archival Checksums & Line Endings:** Keep tracked text files LF-only (`\n`) and regenerate `SHA256SUMS.txt` via `agy-verify.exe publish-audit --write-sha256sums --repo lattice-covering-records`.
- **Zenodo Archival Safety:** Commit README/docs/SVG polish to `main` only; never mint a new release tag unless shipping a versioned scientific or code release.
- **Machine Index:** See `llms.txt` for epistemic tiers, exact paths, and DOI metadata.
