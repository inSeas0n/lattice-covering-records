#!/usr/bin/env python3
"""Standalone ZERO-FLOAT Exact Rational Verifier for L_{n,m}(c) Covering Certificates.

STRICT ZERO-FLOAT INVARIANT:
  - Imports ONLY Python standard library (`argparse`, `fractions`, `hashlib`, `json`,
    `pathlib`, `sys`, `typing`).
  - ZERO `float`, ZERO `math`, ZERO `numpy`, ZERO `scipy`.
  - Every arithmetic operation in the entire verification pipeline uses exact
    arbitrary-precision `fractions.Fraction` and `int`.

What this verifier independently proves from scratch given exact JSON certificates:
  1. Strict RFC-8259 JSON parsing (rejects NaN / Infinity / -Infinity) and rejects
     all floating-point or scientific-notation tokens in exact rational fields.
  2. Exact positive-definiteness `1 + n*c > 0`, exact covolume squared
     `covol^2 = (1 + n*c) / m^2`, and exact minimum squared norm `lambda_1^2(L_{n,m}(c))`
     via the complete finite step-vector classification.
  3. Contiguous exact rational partition of `[0, 1/(2m)]`:
     `x_lo[0] == 0`, `x_lo[r] <= x_hi[r]`, `x_hi[r] == x_lo[r+1]`, `x_hi[-1] == 1/(2m)`.
  4. Exact weak-LP-duality proofs (`y >= 0`) for every root box upper bound, every
     atomic FBBT bound-tightening witness (`uh_v`, `ul_m`, `uh_m`, `sh_s`, `sh_m`, `sl_m`),
     every gap-free binary split (`X`, `S`, `U`), every feasible McCormick leaf dual
     (`<= R2_bound`), and every infeasible box or Farkas leaf (`< 0`).
  5. Exact rational deep-hole witness feasibility check (`Q_c(witness) <= R2_bound`).
  6. Exact strict rational inequality beating the published world-record baseline:
     - `gamma`: `4 * R2_bound / lambda_1^2 < baseline_sq_exact`.
     - `theta`: squared thickness using exact `pi_upper_exact >= 3141592653589794/10^15`.
  7. Optional `--check-sha256` verification of `SHA256SUMS.txt` over all tracked files.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent


class CertificateError(ValueError):
    """Raised whenever any exact mathematical or archival invariant fails."""


def _reject_non_rfc_constant(val: str) -> Any:
    raise CertificateError(f"Non-RFC-8259 JSON constant rejected: {val}")


def parse_frac(val: Any, *, name: str = "value") -> Fraction:
    """Parse an exact rational string `'p/q'` or int into `Fraction` (rejects floats!)."""
    if isinstance(val, bool):
        raise CertificateError(f"{name}: boolean not allowed as rational")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise CertificateError(f"{name}: empty rational string")
        if "." in s or "e" in s or "E" in s:
            raise CertificateError(f"{name}: decimal/scientific notation forbidden in exact cert: {val!r}")
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise CertificateError(f"{name}: invalid rational {val!r}") from exc
    raise CertificateError(f"{name}: expected exact rational string or int, got {type(val).__name__}")


def parse_int(val: Any, *, name: str = "int") -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise CertificateError(f"{name}: expected exact int, got {type(val).__name__}")
    return val


def build_T_exact(n: int) -> list[list[Fraction]]:
    """Exact rational Green's matrix `T[j][k] = min(j+1, k+1) * (n - max(j+1, k+1)) / n` (0-indexed)."""
    nm = n - 1
    return [
        [Fraction(min(j + 1, k + 1) * (n - max(j + 1, k + 1)), n) for k in range(nm)]
        for j in range(nm)
    ]


def exact_lambda1_sq_zero_float(n: int, m: int, c: Fraction) -> tuple[Fraction, str]:
    """100% zero-float exact minimum squared norm `lambda_1^2(L_{n,m}(c))`.

    Uses the exact finite step-vector reduction:
      - Any nonzero vector with spread >= 2 has norm^2 >= 2 (equality at `e_n - e_1`).
      - For `j = 0`, `q != 0`, minimum is at `q = +-1`, giving `alpha / m^2`.
      - For `1 <= j <= n - 1`, `alpha * (q/m + j/n)^2` is minimized over `q in Z`
        at one of the two integers bracketing `-j*m/n`: `q0 = (-j * m) // n` or `q0 + 1`.
    """
    if n < 2 or m < 1:
        raise CertificateError(f"Invalid parameters: n={n}, m={m}")
    det_g = Fraction(1, 1) + Fraction(n, 1) * c
    if det_g <= 0:
        raise CertificateError(f"Quadratic form not positive definite: 1 + n*c = {det_g}")
    alpha = Fraction(n, 1) * det_g
    best = Fraction(2, 1)
    best_label = "e_n - e_1"

    cand_j0 = alpha * Fraction(1, m * m)
    if cand_j0 < best:
        best = cand_j0
        best_label = "v(q=1,j=0)"

    for j in range(1, n):
        q0 = (-j * m) // n
        for q in (q0, q0 + 1):
            vbar = Fraction(q, m) + Fraction(j, n)
            val = Fraction(j * (n - j), n) + alpha * vbar * vbar
            if val < best:
                best = val
                best_label = f"v(q={q},j={j})"
    return best, best_label


def _parse_sparse_dual(raw: Any, n_rows: int, *, ctx: str) -> list[tuple[int, Fraction]]:
    """Parse `[den, [[row_idx, num], ...]]` into non-negative `[(row_idx, Fraction(num, den)), ...]`."""
    if not isinstance(raw, list) or len(raw) != 2:
        raise CertificateError(f"{ctx}: dual must be [den, pairs]")
    den = parse_int(raw[0], name=f"{ctx}.den")
    if den <= 0:
        raise CertificateError(f"{ctx}: dual denominator must be > 0, got {den}")
    pairs = raw[1]
    if not isinstance(pairs, list):
        raise CertificateError(f"{ctx}: dual pairs must be a list")
    out: list[tuple[int, Fraction]] = []
    seen: set[int] = set()
    for entry in pairs:
        if not isinstance(entry, list) or len(entry) != 2:
            raise CertificateError(f"{ctx}: invalid dual pair {entry!r}")
        r_idx = parse_int(entry[0], name=f"{ctx}.row")
        num = parse_int(entry[1], name=f"{ctx}.num")
        if r_idx < 0 or r_idx >= n_rows:
            raise CertificateError(f"{ctx}: row index {r_idx} out of range [0, {n_rows})")
        if num < 0:
            raise CertificateError(f"{ctx}: negative dual multiplier {num}/{den} on row {r_idx}")
        if r_idx in seen:
            raise CertificateError(f"{ctx}: duplicate row index {r_idx}")
        seen.add(r_idx)
        if num > 0:
            out.append((r_idx, Fraction(num, den)))
    return out


def _verify_root_dual(
    nm: int,
    T: list[list[Fraction]],
    beta: list[Fraction],
    gamma: list[Fraction],
    x_lo: Fraction,
    x_hi: Fraction,
    c_obj: list[Fraction],
    dual_raw: Any,
    claimed_ub: Fraction,
    *,
    ctx: str,
) -> None:
    """Verify `max_{s in [0,1]^nm, x in [x_lo,x_hi], sum s <= 1, Ts + gamma x <= beta} c_obj^T (s, x) <= claimed_ub`."""
    n = nm + 1
    dual = _parse_sparse_dual(dual_raw, n, ctx=ctx)
    ATy = [Fraction(0)] * n
    yb = Fraction(0)
    for r_idx, y_val in dual:
        if r_idx == 0:
            yb += y_val
            for k in range(nm):
                ATy[k] += y_val
        else:
            j = r_idx - 1
            yb += y_val * beta[j]
            Tj = T[j]
            for k in range(nm):
                ATy[k] += y_val * Tj[k]
            ATy[nm] += y_val * gamma[j]

    total = yb
    for k in range(nm):
        rk = c_obj[k] - ATy[k]
        if rk > 0:
            total += rk
    rx = c_obj[nm] - ATy[nm]
    total += rx * x_hi if rx >= 0 else rx * x_lo
    if total > claimed_ub:
        raise CertificateError(f"{ctx}: exact root dual bound {total} > claimed {claimed_ub}")


def _eval_leaf_dual_bound(
    nm: int,
    T: list[list[Fraction]],
    beta: list[Fraction],
    gamma: list[Fraction],
    alpha: Fraction,
    s_lo: list[Fraction],
    s_hi: list[Fraction],
    u_lo: list[Fraction],
    u_hi: list[Fraction],
    x_lo: Fraction,
    x_hi: Fraction,
    dual: list[tuple[int, Fraction]],
    *,
    is_farkas: bool,
) -> Fraction:
    """Exact rational weak-LP-duality / Farkas evaluation over Q (ZERO floats!)."""
    nvar = 2 * nm + 1
    ATy = [Fraction(0)] * nvar
    yb = Fraction(0)

    for r_idx, y_val in dual:
        if r_idx == 0:
            yb += y_val
            for k in range(nm):
                ATy[k] += y_val
        elif r_idx <= nm:
            j = r_idx - 1
            yb += y_val * beta[j]
            Tj = T[j]
            for k in range(nm):
                ATy[k] += y_val * Tj[k]
            ATy[nm] += y_val * gamma[j]
        elif r_idx <= 2 * nm:
            j = r_idx - (nm + 1)
            yb += y_val * u_hi[j]
            Tj = T[j]
            for k in range(nm):
                ATy[k] += y_val * Tj[k]
        elif r_idx <= 3 * nm:
            j = r_idx - (2 * nm + 1)
            yb -= y_val * u_lo[j]
            Tj = T[j]
            for k in range(nm):
                ATy[k] -= y_val * Tj[k]
        elif r_idx <= 4 * nm:
            k = r_idx - (3 * nm + 1)
            slk = s_lo[k]
            uhk = u_hi[k]
            yb -= y_val * slk * uhk
            ATy[nm + 1 + k] += y_val
            ATy[k] -= y_val * uhk
            if slk != 0:
                Tk = T[k]
                ys = y_val * slk
                for col in range(nm):
                    ATy[col] -= ys * Tk[col]
        else:
            k = r_idx - (4 * nm + 1)
            shk = s_hi[k]
            ulk = u_lo[k]
            yb -= y_val * shk * ulk
            ATy[nm + 1 + k] += y_val
            ATy[k] -= y_val * ulk
            if shk != 0:
                Tk = T[k]
                ys = y_val * shk
                for col in range(nm):
                    ATy[col] -= ys * Tk[col]

    total = yb
    if not is_farkas:
        total -= alpha * x_lo * x_hi

    for k in range(nm):
        rk = -ATy[k]
        total += rk * s_hi[k] if rk >= 0 else rk * s_lo[k]

    cx = Fraction(0) if is_farkas else alpha * (x_lo + x_hi)
    rx = cx - ATy[nm]
    total += rx * x_hi if rx >= 0 else rx * x_lo

    cw = Fraction(0) if is_farkas else Fraction(1)
    for k in range(nm):
        rw = cw - ATy[nm + 1 + k]
        if rw >= 0:
            total += rw * (s_hi[k] * u_hi[k])
        else:
            total += rw * (s_lo[k] * u_lo[k])

    return total


def _apply_atomic_tightenings(
    nm: int,
    T: list[list[Fraction]],
    beta: list[Fraction],
    gamma: list[Fraction],
    s_lo: list[Fraction],
    s_hi: list[Fraction],
    u_lo: list[Fraction],
    u_hi: list[Fraction],
    x_lo: Fraction,
    x_hi: Fraction,
    updates: Any,
    *,
    ctx: str,
) -> tuple[list[Fraction], list[Fraction], list[Fraction], list[Fraction]]:
    """Verify and apply a list of atomic exact algebraic bound-tightening witnesses."""
    if not isinstance(updates, list):
        raise CertificateError(f"{ctx}: T updates must be a list")
    sl = list(s_lo)
    sh = list(s_hi)
    ul = list(u_lo)
    uh = list(u_hi)
    for idx_u, upd in enumerate(updates):
        if not isinstance(upd, list) or len(upd) < 3:
            raise CertificateError(f"{ctx}.u[{idx_u}]: invalid update {upd!r}")
        kind = upd[0]
        if kind == "uh_v":
            if len(upd) != 3:
                raise CertificateError(f"{ctx}.u[{idx_u}]: uh_v expects [kind, j, val]")
            j = parse_int(upd[1], name=f"{ctx}.j")
            val = parse_frac(upd[2], name=f"{ctx}.val")
            if not (0 <= j < nm):
                raise CertificateError(f"{ctx}: j={j} out of range")
            gx_min = gamma[j] * x_lo if gamma[j] >= 0 else gamma[j] * x_hi
            rhs = beta[j] - gx_min
            if val < rhs:
                raise CertificateError(f"{ctx}: invalid uh_v tightening {val} < {rhs}")
            uh[j] = min(uh[j], val)
        elif kind == "ul_m":
            if len(upd) != 3:
                raise CertificateError(f"{ctx}.u[{idx_u}]: ul_m expects [kind, j, val]")
            j = parse_int(upd[1], name=f"{ctx}.j")
            val = parse_frac(upd[2], name=f"{ctx}.val")
            if not (0 <= j < nm):
                raise CertificateError(f"{ctx}: j={j} out of range")
            ts_lo = sum((T[j][col] * sl[col] for col in range(nm)), Fraction(0))
            if val > ts_lo:
                raise CertificateError(f"{ctx}: invalid ul_m tightening {val} > {ts_lo}")
            ul[j] = max(ul[j], val)
        elif kind == "uh_m":
            if len(upd) != 3:
                raise CertificateError(f"{ctx}.u[{idx_u}]: uh_m expects [kind, j, val]")
            j = parse_int(upd[1], name=f"{ctx}.j")
            val = parse_frac(upd[2], name=f"{ctx}.val")
            if not (0 <= j < nm):
                raise CertificateError(f"{ctx}: j={j} out of range")
            ts_hi = sum((T[j][col] * sh[col] for col in range(nm)), Fraction(0))
            if val < ts_hi:
                raise CertificateError(f"{ctx}: invalid uh_m tightening {val} < {ts_hi}")
            uh[j] = min(uh[j], val)
        elif kind == "sh_s":
            if len(upd) != 3:
                raise CertificateError(f"{ctx}.u[{idx_u}]: sh_s expects [kind, k, val]")
            k = parse_int(upd[1], name=f"{ctx}.k")
            val = parse_frac(upd[2], name=f"{ctx}.val")
            if not (0 <= k < nm):
                raise CertificateError(f"{ctx}: k={k} out of range")
            rem = Fraction(1) - sum((sl[col] for col in range(nm) if col != k), Fraction(0))
            if val < rem:
                raise CertificateError(f"{ctx}: invalid sh_s tightening {val} < {rem}")
            sh[k] = min(sh[k], val)
        elif kind == "sh_m":
            if len(upd) != 4:
                raise CertificateError(f"{ctx}.u[{idx_u}]: sh_m expects [kind, k, j, val]")
            k = parse_int(upd[1], name=f"{ctx}.k")
            j = parse_int(upd[2], name=f"{ctx}.j")
            val = parse_frac(upd[3], name=f"{ctx}.val")
            if not (0 <= k < nm and 0 <= j < nm):
                raise CertificateError(f"{ctx}: k={k}, j={j} out of range")
            rem = uh[j] - sum((T[j][col] * sl[col] for col in range(nm) if col != k), Fraction(0))
            if T[j][k] * val < rem:
                raise CertificateError(f"{ctx}: invalid sh_m tightening T[{j},{k}]*{val} < {rem}")
            sh[k] = min(sh[k], val)
        elif kind == "sl_m":
            if len(upd) != 4:
                raise CertificateError(f"{ctx}.u[{idx_u}]: sl_m expects [kind, k, j, val]")
            k = parse_int(upd[1], name=f"{ctx}.k")
            j = parse_int(upd[2], name=f"{ctx}.j")
            val = parse_frac(upd[3], name=f"{ctx}.val")
            if not (0 <= k < nm and 0 <= j < nm):
                raise CertificateError(f"{ctx}: k={k}, j={j} out of range")
            rem = ul[j] - sum((T[j][col] * sh[col] for col in range(nm) if col != k), Fraction(0))
            if T[j][k] * val > rem:
                raise CertificateError(f"{ctx}: invalid sl_m tightening T[{j},{k}]*{val} > {rem}")
            sl[k] = max(sl[k], val)
        else:
            raise CertificateError(f"{ctx}.u[{idx_u}]: unknown tightening kind {kind!r}")
    return sl, sh, ul, uh


def _verify_tree(
    node: Any,
    nm: int,
    T: list[list[Fraction]],
    beta: list[Fraction],
    gamma: list[Fraction],
    alpha: Fraction,
    R2_bound: Fraction,
    s_lo: list[Fraction],
    s_hi: list[Fraction],
    u_lo: list[Fraction],
    u_hi: list[Fraction],
    x_lo: Fraction,
    x_hi: Fraction,
    stats: dict[str, Any],
    *,
    ctx: str,
) -> None:
    if not isinstance(node, dict) or "t" not in node:
        raise CertificateError(f"{ctx}: malformed BnbTree node")
    tag = node["t"]
    n_rows = 1 + 5 * nm

    if tag == "T":
        sl2, sh2, ul2, uh2 = _apply_atomic_tightenings(
            nm, T, beta, gamma, s_lo, s_hi, u_lo, u_hi, x_lo, x_hi, node.get("u"), ctx=ctx
        )
        stats["tighten_nodes"] += 1
        _verify_tree(
            node.get("c"), nm, T, beta, gamma, alpha, R2_bound, sl2, sh2, ul2, uh2, x_lo, x_hi, stats, ctx=f"{ctx}.c"
        )
        return

    if tag == "X":
        mid = parse_frac(node.get("m"), name=f"{ctx}.m")
        if not (x_lo <= mid <= x_hi):
            raise CertificateError(f"{ctx}: X split {mid} outside [{x_lo}, {x_hi}]")
        stats["internal_splits"] += 1
        _verify_tree(
            node.get("l"), nm, T, beta, gamma, alpha, R2_bound, s_lo, s_hi, u_lo, u_hi, x_lo, mid, stats, ctx=f"{ctx}.L"
        )
        _verify_tree(
            node.get("r"), nm, T, beta, gamma, alpha, R2_bound, s_lo, s_hi, u_lo, u_hi, mid, x_hi, stats, ctx=f"{ctx}.R"
        )
        return

    if tag == "S":
        k = parse_int(node.get("k"), name=f"{ctx}.k")
        if not (0 <= k < nm):
            raise CertificateError(f"{ctx}: S split k={k} out of range")
        mid = parse_frac(node.get("m"), name=f"{ctx}.m")
        if not (s_lo[k] <= mid <= s_hi[k]):
            raise CertificateError(f"{ctx}: S[{k}] split {mid} outside [{s_lo[k]}, {s_hi[k]}]")
        stats["internal_splits"] += 1
        sh_l = list(s_hi)
        sh_l[k] = mid
        sl_r = list(s_lo)
        sl_r[k] = mid
        _verify_tree(
            node.get("l"), nm, T, beta, gamma, alpha, R2_bound,
            s_lo, sh_l, u_lo, u_hi, x_lo, x_hi, stats, ctx=f"{ctx}.L",
        )
        _verify_tree(
            node.get("r"), nm, T, beta, gamma, alpha, R2_bound,
            sl_r, s_hi, u_lo, u_hi, x_lo, x_hi, stats, ctx=f"{ctx}.R",
        )
        return

    if tag == "U":
        k = parse_int(node.get("k"), name=f"{ctx}.k")
        if not (0 <= k < nm):
            raise CertificateError(f"{ctx}: U split k={k} out of range")
        mid = parse_frac(node.get("m"), name=f"{ctx}.m")
        if not (u_lo[k] <= mid <= u_hi[k]):
            raise CertificateError(f"{ctx}: U[{k}] split {mid} outside [{u_lo[k]}, {u_hi[k]}]")
        stats["internal_splits"] += 1
        uh_l = list(u_hi)
        uh_l[k] = mid
        ul_r = list(u_lo)
        ul_r[k] = mid
        _verify_tree(
            node.get("l"), nm, T, beta, gamma, alpha, R2_bound,
            s_lo, s_hi, u_lo, uh_l, x_lo, x_hi, stats, ctx=f"{ctx}.L",
        )
        _verify_tree(
            node.get("r"), nm, T, beta, gamma, alpha, R2_bound,
            s_lo, s_hi, ul_r, u_hi, x_lo, x_hi, stats, ctx=f"{ctx}.R",
        )
        return

    if tag == "I":
        box_empty = (
            x_lo > x_hi
            or any(s_lo[k] > s_hi[k] for k in range(nm))
            or any(u_lo[k] > u_hi[k] for k in range(nm))
            or sum(s_lo, Fraction(0)) > Fraction(1)
        )
        if box_empty:
            stats["infeasible_box_leaves"] += 1
            return
        if any(s_lo[k] < 0 for k in range(nm)) or any(u_lo[k] < 0 for k in range(nm)) or x_lo < 0:
            raise CertificateError(f"{ctx}: negative box lower bound violates non-negativity invariant")
        if "d" not in node or "y" not in node:
            raise CertificateError(f"{ctx}: infeasible leaf on non-empty box requires Farkas dual")
        dual = _parse_sparse_dual([node["d"], node["y"]], n_rows, ctx=ctx)
        val = _eval_leaf_dual_bound(
            nm, T, beta, gamma, alpha, s_lo, s_hi, u_lo, u_hi, x_lo, x_hi, dual, is_farkas=True
        )
        if val >= 0:
            raise CertificateError(f"{ctx}: Farkas certificate failed: {val} >= 0")
        stats["infeasible_farkas_leaves"] += 1
        return

    if tag == "L":
        if any(s_lo[k] > s_hi[k] for k in range(nm)) or any(u_lo[k] > u_hi[k] for k in range(nm)) or x_lo > x_hi:
            raise CertificateError(f"{ctx}: feasible leaf has inverted box bounds; use tag 'I'")
        if any(s_lo[k] < 0 for k in range(nm)) or any(u_lo[k] < 0 for k in range(nm)) or x_lo < 0:
            raise CertificateError(f"{ctx}: negative box lower bound violates non-negativity invariant")
        dual = _parse_sparse_dual([node.get("d"), node.get("y")], n_rows, ctx=ctx)
        val = _eval_leaf_dual_bound(
            nm, T, beta, gamma, alpha, s_lo, s_hi, u_lo, u_hi, x_lo, x_hi, dual, is_farkas=False
        )
        if val > R2_bound:
            raise CertificateError(f"{ctx}: leaf dual bound {val} > R2_bound {R2_bound}")
        stats["feasible_leaves"] += 1
        if stats["max_leaf_bound"] is None or val > stats["max_leaf_bound"]:
            stats["max_leaf_bound"] = val
        return

    raise CertificateError(f"{ctx}: unknown BnbTree tag {tag!r}")


def _factorial_int(k: int) -> int:
    acc = 1
    for i in range(2, k + 1):
        acc *= i
    return acc


def _double_factorial_odd(n: int) -> int:
    acc = 1
    for i in range(1, n + 1, 2):
        acc *= i
    return acc


def verify_exact_theta_sq_ub(
    n: int,
    m: int,
    c: Fraction,
    R2_bound: Fraction,
    pi_hi: Fraction,
) -> Fraction:
    """Exact rational upper bound on `Theta(L_{n,m}(c))^2` using ONLY exact `Fraction` arithmetic."""
    if pi_hi < Fraction(3141592653589794, 10**15):
        raise CertificateError(f"pi_upper_exact={pi_hi} is NOT a valid upper bound on pi!")
    covol_sq = (Fraction(1) + Fraction(n) * c) / Fraction(m * m)
    if covol_sq <= 0:
        raise CertificateError(f"Invalid covol_sq={covol_sq}")
    r2_pow = R2_bound**n
    if n % 2 == 0:
        k = n // 2
        fact = _factorial_int(k)
        vol_sq = (pi_hi**n) / Fraction(fact * fact)
    else:
        df = _double_factorial_odd(n)
        vol_sq = Fraction(1 << (n + 1), df * df) * (pi_hi ** (n - 1))
    return vol_sq * r2_pow / covol_sq


def verify_certificate_dict(cert: dict[str, Any]) -> dict[str, Any]:
    """Independently verify a complete exact rational L_{n,m}(c) covering certificate (ZERO FLOATS!)."""
    if not isinstance(cert, dict):
        raise CertificateError("Certificate root must be a JSON object")
    if cert.get("schema_version") != "exact_lnm_covering_v1":
        raise CertificateError(f"Unsupported schema_version: {cert.get('schema_version')!r}")

    n = parse_int(cert.get("n"), name="n")
    m = parse_int(cert.get("m"), name="m")
    c = parse_frac(cert.get("c"), name="c")
    R2_bound = parse_frac(cert.get("R2_bound"), name="R2_bound")
    if n < 2 or m < 1 or R2_bound <= 0:
        raise CertificateError(f"Invalid n={n}, m={m}, R2_bound={R2_bound}")

    det_g = Fraction(1) + Fraction(n) * c
    if det_g <= 0:
        raise CertificateError(f"Not positive definite: 1 + n*c = {det_g}")
    alpha = Fraction(n) * det_g
    covol_sq = det_g / Fraction(m * m)
    if "covol_sq_exact" in cert and parse_frac(cert["covol_sq_exact"], name="covol_sq_exact") != covol_sq:
        raise CertificateError("covol_sq_exact mismatch")

    lam1_sq, lam1_lbl = exact_lambda1_sq_zero_float(n, m, c)
    if "lambda1_sq_exact" in cert and parse_frac(cert["lambda1_sq_exact"], name="lambda1_sq_exact") != lam1_sq:
        raise CertificateError(f"lambda1_sq_exact mismatch: cert={cert['lambda1_sq_exact']} vs exact={lam1_sq}")

    nm = n - 1
    T = build_T_exact(n)

    intervals = cert.get("intervals")
    if not isinstance(intervals, list) or len(intervals) == 0:
        raise CertificateError("intervals must be a non-empty list")

    xb_max = Fraction(1, 2 * m)
    prev_hi = Fraction(0)
    stats: dict[str, Any] = {
        "intervals": len(intervals),
        "feasible_leaves": 0,
        "infeasible_box_leaves": 0,
        "infeasible_farkas_leaves": 0,
        "internal_splits": 0,
        "tighten_nodes": 0,
        "max_leaf_bound": None,
    }

    for idx_i, iv in enumerate(intervals):
        ctx = f"iv[{idx_i}]"
        if not isinstance(iv, dict):
            raise CertificateError(f"{ctx}: must be dict")
        x_lo = parse_frac(iv.get("x_lo"), name=f"{ctx}.x_lo")
        x_hi = parse_frac(iv.get("x_hi"), name=f"{ctx}.x_hi")
        if x_lo != prev_hi:
            raise CertificateError(f"{ctx}: gap or overlap in xbar partition: x_lo={x_lo} != prev_hi={prev_hi}")
        if x_lo > x_hi:
            raise CertificateError(f"{ctx}: inverted interval x_lo={x_lo} > x_hi={x_hi}")
        prev_hi = x_hi

        q_shifts_raw = iv.get("q_shifts")
        if not isinstance(q_shifts_raw, list) or len(q_shifts_raw) != nm:
            raise CertificateError(f"{ctx}: q_shifts must have length {nm}")
        q_shifts = [parse_int(q, name=f"{ctx}.q_shifts[{k}]") for k, q in enumerate(q_shifts_raw)]

        beta: list[Fraction] = []
        gamma: list[Fraction] = []
        for k in range(nm):
            j = k + 1
            vbar = Fraction(q_shifts[k], m) + Fraction(j, n)
            gamma.append(alpha * vbar)
            beta.append(Fraction(j * (n - j), 2 * n) + (alpha * vbar * vbar) / 2)

        root_s_hi_raw = iv.get("root_s_hi")
        root_s_duals = iv.get("root_s_duals")
        root_u_hi_raw = iv.get("root_u_hi")
        root_u_duals = iv.get("root_u_duals")
        if not (
            isinstance(root_s_hi_raw, list)
            and len(root_s_hi_raw) == nm
            and isinstance(root_s_duals, list)
            and len(root_s_duals) == nm
            and isinstance(root_u_hi_raw, list)
            and len(root_u_hi_raw) == nm
            and isinstance(root_u_duals, list)
            and len(root_u_duals) == nm
        ):
            raise CertificateError(f"{ctx}: root_s_hi/root_u_hi and duals must have length {nm}")

        root_s_hi: list[Fraction] = []
        root_u_hi: list[Fraction] = []
        for k in range(nm):
            sk_ub = parse_frac(root_s_hi_raw[k], name=f"{ctx}.root_s_hi[{k}]")
            if sk_ub < 0:
                raise CertificateError(f"{ctx}: negative root_s_hi[{k}]={sk_ub}")
            c_sk = [Fraction(1) if i == k else Fraction(0) for i in range(n)]
            _verify_root_dual(nm, T, beta, gamma, x_lo, x_hi, c_sk, root_s_duals[k], sk_ub, ctx=f"{ctx}.root_s[{k}]")
            root_s_hi.append(sk_ub)

            uk_ub = parse_frac(root_u_hi_raw[k], name=f"{ctx}.root_u_hi[{k}]")
            if uk_ub < 0:
                raise CertificateError(f"{ctx}: negative root_u_hi[{k}]={uk_ub}")
            c_uk = [*T[k], Fraction(0)]
            _verify_root_dual(nm, T, beta, gamma, x_lo, x_hi, c_uk, root_u_duals[k], uk_ub, ctx=f"{ctx}.root_u[{k}]")
            root_u_hi.append(uk_ub)

        _verify_tree(
            iv.get("tree"),
            nm,
            T,
            beta,
            gamma,
            alpha,
            R2_bound,
            [Fraction(0)] * nm,
            root_s_hi,
            [Fraction(0)] * nm,
            root_u_hi,
            x_lo,
            x_hi,
            stats,
            ctx=f"{ctx}.tree",
        )

    if prev_hi != xb_max:
        raise CertificateError(f"Partition ends at {prev_hi} != 1/(2m) = {xb_max}")

    witness_R2: Fraction | None = None
    if cert.get("deep_hole_witness") is not None:
        w_raw = cert["deep_hole_witness"]
        if not isinstance(w_raw, list) or len(w_raw) != n:
            raise CertificateError(f"deep_hole_witness must have length {n}")
        w = [parse_frac(v, name=f"witness[{i}]") for i, v in enumerate(w_raw)]
        ws = w[:nm]
        wx = w[nm]
        if any(v < 0 for v in ws) or sum(ws, Fraction(0)) > Fraction(1) or wx < 0 or wx > xb_max:
            raise CertificateError("deep_hole_witness violates fundamental simplex / xbar bounds")
        for j in range(1, n):
            uj = sum((T[j - 1][k] * ws[k] for k in range(nm)), Fraction(0))
            q_center = (-j * m) // n
            for q in range(q_center - 2, q_center + 4):
                vbar = Fraction(q, m) + Fraction(j, n)
                lhs = uj + alpha * vbar * wx
                rhs = Fraction(j * (n - j), 2 * n) + (alpha * vbar * vbar) / 2
                if lhs > rhs:
                    raise CertificateError(f"deep_hole_witness violates Voronoi step v(q={q},j={j}): {lhs} > {rhs}")
        witness_R2 = sum(
            (ws[k] * sum((T[k][col] * ws[col] for col in range(nm)), Fraction(0)) for k in range(nm)),
            Fraction(0),
        )
        witness_R2 += alpha * wx * wx
        if witness_R2 > R2_bound:
            raise CertificateError(f"Soundness violation: feasible deep hole {witness_R2} > R2_bound {R2_bound}")

    metric_kind = cert.get("metric_kind")
    baseline_sq = parse_frac(cert.get("baseline_sq_exact"), name="baseline_sq_exact")
    if metric_kind == "gamma":
        cert_metric_sq = Fraction(4) * R2_bound / lam1_sq
        strict_beat = cert_metric_sq < baseline_sq
        if not strict_beat:
            raise CertificateError(f"gamma^2 bound {cert_metric_sq} does NOT strictly beat baseline^2 {baseline_sq}")
    elif metric_kind == "theta":
        pi_hi = parse_frac(cert.get("pi_upper_exact", "3141593/1000000"), name="pi_upper_exact")
        cert_metric_sq = verify_exact_theta_sq_ub(n, m, c, R2_bound, pi_hi)
        strict_beat = cert_metric_sq < baseline_sq
        if not strict_beat:
            raise CertificateError(f"Theta^2 bound {cert_metric_sq} does NOT strictly beat baseline^2 {baseline_sq}")
    elif metric_kind == "control":
        cert_metric_sq = R2_bound
        strict_beat = R2_bound <= baseline_sq
        if not strict_beat:
            raise CertificateError(f"Control bound {R2_bound} > target {baseline_sq}")
    else:
        raise CertificateError(f"Unknown metric_kind: {metric_kind!r}")

    total_leaves = stats["feasible_leaves"] + stats["infeasible_box_leaves"] + stats["infeasible_farkas_leaves"]
    return {
        "verified": True,
        "zero_float_arithmetic": True,
        "target": cert.get("target"),
        "lattice": f"L_{n},{m}({c})",
        "n": n,
        "m": m,
        "c": f"{c.numerator}/{c.denominator}",
        "R2_bound": f"{R2_bound.numerator}/{R2_bound.denominator}",
        "max_leaf_bound": (
            f"{stats['max_leaf_bound'].numerator}/{stats['max_leaf_bound'].denominator}"
            if stats["max_leaf_bound"] is not None
            else "0/1"
        ),
        "witness_R2": f"{witness_R2.numerator}/{witness_R2.denominator}" if witness_R2 is not None else None,
        "lambda1_sq_exact": f"{lam1_sq.numerator}/{lam1_sq.denominator}",
        "lambda1_vec": lam1_lbl,
        "covol_sq_exact": f"{covol_sq.numerator}/{covol_sq.denominator}",
        "metric_kind": metric_kind,
        "strict_beat": strict_beat,
        "total_leaves": total_leaves,
        "feasible_leaves": stats["feasible_leaves"],
        "infeasible_box_leaves": stats["infeasible_box_leaves"],
        "infeasible_farkas_leaves": stats["infeasible_farkas_leaves"],
        "internal_splits": stats["internal_splits"],
        "tighten_nodes": stats["tighten_nodes"],
        "intervals": stats["intervals"],
    }


def verify_certificate_file(path: Path) -> dict[str, Any]:
    raw = json.loads(path.read_text(encoding="utf-8"), parse_constant=_reject_non_rfc_constant)
    return verify_certificate_dict(raw)


def verify_sha256sums(root: Path = REPO_ROOT, sums_file: Path | None = None) -> int:
    """Verify every SHA-256 entry in `SHA256SUMS.txt` against files under `root`."""
    manifest = sums_file if sums_file is not None else (root / "SHA256SUMS.txt")
    if not manifest.is_file():
        raise CertificateError(f"SHA-256 manifest not found: {manifest}")
    lines = [ln for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if not lines:
        raise CertificateError(f"Empty SHA-256 manifest: {manifest}")
    checked = 0
    for idx, line in enumerate(lines, start=1):
        if "  " not in line:
            raise CertificateError(f"{manifest.name}:{idx}: malformed checksum line: {line!r}")
        expected_hex, rel_path = line.split("  ", 1)
        if len(expected_hex) != 64 or any(ch not in "0123456789abcdef" for ch in expected_hex):
            raise CertificateError(f"{manifest.name}:{idx}: invalid sha256 hex digest: {expected_hex!r}")
        target = root / rel_path
        if not target.is_file():
            raise CertificateError(f"{manifest.name}:{idx}: missing file {rel_path}")
        actual_hex = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual_hex != expected_hex:
            raise CertificateError(
                f"{manifest.name}:{idx}: SHA-256 mismatch for {rel_path} "
                f"(expected {expected_hex}, got {actual_hex})"
            )
        checked += 1
    return checked


def verify_campaign_summary(root: Path = REPO_ROOT, verified_by_name: dict[str, dict[str, Any]] | None = None) -> int:
    """Verify exact parity between `certs/exact_covering_campaign_summary.json` and live verifications."""
    summary_path = root / "certs" / "exact_covering_campaign_summary.json"
    summary_data = json.loads(summary_path.read_text(encoding="utf-8"), parse_constant=_reject_non_rfc_constant)
    entries = summary_data.get("certificates")
    if not isinstance(entries, list) or len(entries) != 9:
        got = len(entries) if isinstance(entries, list) else None
        raise CertificateError(f"Expected 9 entries in {summary_path.name}, got {got}")
    exact_keys = (
        "verified",
        "zero_float_arithmetic",
        "target",
        "lattice",
        "n",
        "m",
        "c",
        "R2_bound",
        "max_leaf_bound",
        "witness_R2",
        "lambda1_sq_exact",
        "lambda1_vec",
        "covol_sq_exact",
        "metric_kind",
        "strict_beat",
        "total_leaves",
        "feasible_leaves",
        "infeasible_box_leaves",
        "infeasible_farkas_leaves",
        "internal_splits",
        "tighten_nodes",
        "intervals",
    )
    for entry in entries:
        rel_file = entry["file"]
        cert_path = root / rel_file
        if verified_by_name is not None and cert_path.name in verified_by_name:
            live = verified_by_name[cert_path.name]
        else:
            live = verify_certificate_file(cert_path)
        recorded = entry["verification"]
        for key in exact_keys:
            if live.get(key) != recorded.get(key):
                raise CertificateError(
                    f"Campaign summary mismatch for {cert_path.name}.{key}: "
                    f"live={live.get(key)!r} != summary={recorded.get(key)!r}"
                )
    return len(entries)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Standalone ZERO-FLOAT exact rational L_{n,m}(c) covering certificate verifier"
    )
    parser.add_argument(
        "cert_paths",
        nargs="*",
        type=Path,
        help="Path(s) to exact certificate JSON files (default: all 9 certs in certs/)",
    )
    parser.add_argument(
        "--check-sha256",
        action="store_true",
        help="Also verify SHA256SUMS.txt over all archived files",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=REPO_ROOT,
        help="Repository root directory (default: directory containing this script)",
    )
    args = parser.parse_args()

    default_mode = len(args.cert_paths) == 0
    cert_paths = sorted((args.root / "certs").glob("cert_*.json")) if default_mode else args.cert_paths
    if not cert_paths:
        print("FAIL: no certificate JSON files found", file=sys.stderr)
        sys.exit(1)

    ok = True
    verified_by_name: dict[str, dict[str, Any]] = {}
    for p in cert_paths:
        try:
            summary = verify_certificate_file(p)
            verified_by_name[p.name] = summary
            print(
                f"PASS {p.name}: {summary['target']} {summary['lattice']} "
                f"R2<={summary['R2_bound']} leaves={summary['total_leaves']} "
                f"(feas={summary['feasible_leaves']}, inf_box={summary['infeasible_box_leaves']}, "
                f"inf_farkas={summary['infeasible_farkas_leaves']}, splits={summary['internal_splits']}, "
                f"tighten={summary['tighten_nodes']}) strict_beat={summary['strict_beat']}"
            )
        except (CertificateError, OSError, ValueError, KeyError) as exc:
            print(f"FAIL {p.name}: {exc}", file=sys.stderr)
            ok = False

    if ok and default_mode:
        try:
            n_entries = verify_campaign_summary(args.root, verified_by_name)
            print(f"PASS exact_covering_campaign_summary.json: {n_entries}/9 certificates matched")
        except (CertificateError, OSError, ValueError, KeyError) as exc:
            print(f"FAIL exact_covering_campaign_summary.json: {exc}", file=sys.stderr)
            ok = False

    if ok and args.check_sha256:
        try:
            n_checked = verify_sha256sums(args.root)
            print(f"PASS SHA256SUMS.txt: {n_checked} files verified")
        except (CertificateError, OSError, ValueError) as exc:
            print(f"FAIL SHA256SUMS.txt: {exc}", file=sys.stderr)
            ok = False

    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
