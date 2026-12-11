"""Pytest verification suite for exact rational L_{n,m}(c) covering certificates,
tamper/negative controls, Lean lexical hygiene, and archival metadata invariants."""

from __future__ import annotations

import copy
import json
import re
from pathlib import Path

import pytest

from verify_coverings_exact import (
    CertificateError,
    verify_campaign_summary,
    verify_certificate_dict,
    verify_certificate_file,
    verify_sha256sums,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
CERTS_DIR = REPO_ROOT / "certs"

EXPECTED_CERTS = [
    ("cert_control_L12_5_79_100.json", "control_Theta_12", 979),
    ("cert_Theta_13_L13_5_19_20.json", "Theta_13", 1039),
    ("cert_gamma_13_L13_5_1.json", "gamma_13", 930),
    ("cert_Theta_15_L15_6_13_25.json", "Theta_15", 1652),
    ("cert_gamma_15_L15_6_1.json", "gamma_15", 236),
    ("cert_gamma_18_L18_7_1.json", "gamma_18", 3612),
    ("cert_gamma_19_L19_7_1.json", "gamma_19", 482),
    ("cert_gamma_21_L21_8_1.json", "gamma_21", 856),
    ("cert_Theta_21_L21_8_4_5.json", "Theta_21", 3193),
]


def _load_cert(filename: str) -> dict:
    return json.loads((CERTS_DIR / filename).read_text(encoding="utf-8"))


def _first_feasible_leaf(node: dict) -> dict | None:
    tag = node.get("t")
    if tag == "L":
        return node
    if tag == "T":
        return _first_feasible_leaf(node["c"])
    if tag in ("X", "S", "U"):
        return _first_feasible_leaf(node["l"]) or _first_feasible_leaf(node["r"])
    return None


@pytest.mark.parametrize(("filename", "target", "expected_leaves"), EXPECTED_CERTS)
def test_exact_certificate_verifies(filename: str, target: str, expected_leaves: int) -> None:
    res = verify_certificate_file(CERTS_DIR / filename)
    assert res["verified"] is True
    assert res["zero_float_arithmetic"] is True
    assert res["strict_beat"] is True
    assert res["target"] == target
    assert res["total_leaves"] == expected_leaves


def test_campaign_summary_matches_live_verifications() -> None:
    assert verify_campaign_summary(REPO_ROOT) == 9


def test_sha256sums_manifest_valid() -> None:
    count = verify_sha256sums(REPO_ROOT)
    assert count >= 100


def test_tamper_bad_pi_rejected() -> None:
    cert = copy.deepcopy(_load_cert("cert_Theta_21_L21_8_4_5.json"))
    cert["pi_upper_exact"] = "3141592/1000000"
    with pytest.raises(CertificateError, match="NOT a valid upper bound on pi"):
        verify_certificate_dict(cert)


def test_tamper_partition_gap_rejected() -> None:
    cert = copy.deepcopy(_load_cert("cert_control_L12_5_79_100.json"))
    cert["intervals"][1]["x_lo"] = "999/10000"
    with pytest.raises(CertificateError, match="gap or overlap"):
        verify_certificate_dict(cert)


def test_tamper_negative_dual_sign_rejected() -> None:
    cert = copy.deepcopy(_load_cert("cert_control_L12_5_79_100.json"))
    leaf = None
    for iv in cert["intervals"]:
        leaf = _first_feasible_leaf(iv["tree"])
        if leaf is not None:
            break
    assert leaf is not None
    leaf["y"] = [[0, -1]]
    with pytest.raises(CertificateError, match="negative dual multiplier"):
        verify_certificate_dict(cert)


def test_tamper_tighter_bound_rejected() -> None:
    cert = copy.deepcopy(_load_cert("cert_control_L12_5_79_100.json"))
    cert["R2_bound"] = "1209/1000"
    with pytest.raises(CertificateError, match="leaf dual bound|deep hole"):
        verify_certificate_dict(cert)


def test_tamper_float_literal_rejected() -> None:
    cert = copy.deepcopy(_load_cert("cert_control_L12_5_79_100.json"))
    cert["R2_bound"] = 1.215
    with pytest.raises(CertificateError, match="expected exact rational"):
        verify_certificate_dict(cert)

    cert2 = copy.deepcopy(_load_cert("cert_control_L12_5_79_100.json"))
    cert2["R2_bound"] = "1.215"
    with pytest.raises(CertificateError, match="decimal/scientific notation forbidden"):
        verify_certificate_dict(cert2)


def test_tamper_insufficient_baseline_beat_rejected() -> None:
    cert = copy.deepcopy(_load_cert("cert_gamma_15_L15_6_1.json"))
    cert["baseline_sq_exact"] = "3/1"
    with pytest.raises(CertificateError, match="does NOT strictly beat"):
        verify_certificate_dict(cert)


def test_tamper_sha256_mismatch_rejected(tmp_path: Path) -> None:
    sample = tmp_path / "sample.txt"
    sample.write_text("exact\n", encoding="utf-8", newline="\n")
    sums = tmp_path / "SHA256SUMS.txt"
    sums.write_text(f"{'0' * 64}  sample.txt\n", encoding="utf-8", newline="\n")
    with pytest.raises(CertificateError, match="SHA-256 mismatch"):
        verify_sha256sums(tmp_path, sums)


def test_lean_positive_lexical_hygiene() -> None:
    forbidden = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", re.MULTILINE)
    lean_files = sorted(
        list((REPO_ROOT / "lean_coverings").rglob("*.lean"))
        + list((REPO_ROOT / "lean").rglob("*.lean"))
    )
    checked = 0
    for path in lean_files:
        if ".lake" in path.parts:
            continue
        if path.name.startswith("Neg_") or path.name == "OpenCoveringsNeg.lean":
            continue
        raw = path.read_text(encoding="utf-8")
        # Strip block and line comments before lexical check
        no_block = re.sub(r"/-.*?-/", "", raw, flags=re.DOTALL)
        no_comments = re.sub(r"--[^\n]*", "", no_block)
        m = forbidden.search(no_comments)
        assert m is None, f"Forbidden Lean token {m.group(0)!r} in {path.relative_to(REPO_ROOT)}"
        checked += 1
    assert checked >= 88


def test_metadata_and_identity_hygiene() -> None:
    zenodo = json.loads((REPO_ROOT / ".zenodo.json").read_text(encoding="utf-8"))
    assert zenodo["creators"] == [{"name": "Endres, Jordan D.", "orcid": "0009-0007-1081-324X"}]
    assert "affiliation" not in zenodo["creators"][0]

    codemeta = json.loads((REPO_ROOT / "codemeta.json").read_text(encoding="utf-8"))
    assert codemeta["@context"] == "https://w3id.org/codemeta/3.0"
    assert codemeta["author"][0]["@id"] == "https://orcid.org/0009-0007-1081-324X"
    assert "affiliation" not in codemeta["author"][0]

    cff = (REPO_ROOT / "CITATION.cff").read_text(encoding="utf-8")
    assert "https://orcid.org/0009-0007-1081-324X" in cff
    assert "affiliation:" not in cff

    forbidden = ("analytica" + ".gg", "linked" + "in.com")
    for rel in ("README.md", "CITATION.cff", ".zenodo.json", "codemeta.json", "paper/main.tex"):
        txt = (REPO_ROOT / rel).read_text(encoding="utf-8").lower()
        for pat in forbidden:
            assert pat not in txt
