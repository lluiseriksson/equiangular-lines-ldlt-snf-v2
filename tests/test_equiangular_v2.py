"""Adversarial pytest suite for ARR-2026-2PKV0NF5DW8MTVFF v2."""
from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_equiangular_v2 as V  # noqa: E402


def test_ast_zero_float_gate() -> None:
    audit = V.ast_zero_float_audit(ROOT / "scripts" / "verify_equiangular_v2.py")
    assert audit["ast_nodes"] >= 4000
    assert audit["float_literals"] == 0
    assert audit["float_calls"] == 0
    assert audit["true_divs"] == 0
    assert audit["banned_imports"] == 0


def test_full_verification_suite() -> None:
    rep = V.run_all_suites()
    assert rep["total_assertions"] >= 700
    assert rep["max_r18_nested_in_v19"] == 56


def test_adversarial_switching_snf_invariance_g72() -> None:
    _, heptads, octads, _ = V.build_golay23()
    X276, G276 = V.build_x276_and_g276(heptads)
    O1 = octads[0]
    O2 = next(O for O in octads if (O & O1).bit_count() == 2)
    inter12 = [i for i in range(23) if ((O1 & O2) >> i) & 1]
    a, b = inter12[0], inter12[1]
    u_a = [1 if i == a else (-1 if i == 23 else 0) for i in range(24)]
    u_b = [1 if i == b else (-1 if i == 23 else 0) for i in range(24)]
    u_o1 = [1 if ((O1 >> i) & 1) else 0 for i in range(23)] + [-2]
    u_o2 = [1 if ((O2 >> i) & 1) else 0 for i in range(23)] + [-2]
    idxs = [idx for idx, x in enumerate(X276) if all(sum(u[k] * x[k] for k in range(24)) == 0 for u in (u_a, u_o1, u_b, u_o2))]
    assert len(idxs) == 72
    G72 = [[G276[r][c] for c in idxs] for r in idxs]
    snf0 = V.snf_exact_int(G72)
    assert V.snf_counts(snf0) == [[1, 1], [2, 16], [12, 1], [36, 1]]
    eps = [1 if ((i * 11 + 5) % 7 < 3) else -1 for i in range(72)]
    G72_sw = [[eps[i] * G72[i][j] * eps[j] for j in range(72)] for i in range(72)]
    ok, rk, _ = V.exact_ldlt_q(G72_sw)
    assert ok and rk == 19
    assert V.snf_exact_int(G72_sw) == snf0


def test_adversarial_all_octad_pairs_give_72() -> None:
    _, heptads, octads, _ = V.build_golay23()
    X276, _ = V.build_x276_and_g276(heptads)
    O1 = octads[0]
    u_o1 = [1 if ((O1 >> i) & 1) else 0 for i in range(23)] + [-2]
    tested = 0
    for O2 in octads:
        if (O1 & O2).bit_count() == 2:
            inter = [i for i in range(23) if ((O1 & O2) >> i) & 1]
            a, b = inter[0], inter[1]
            u_a = [1 if i == a else (-1 if i == 23 else 0) for i in range(24)]
            u_b = [1 if i == b else (-1 if i == 23 else 0) for i in range(24)]
            u_o2 = [1 if ((O2 >> i) & 1) else 0 for i in range(23)] + [-2]
            idxs = [idx for idx, x in enumerate(X276) if all(sum(u[k] * x[k] for k in range(24)) == 0 for u in (u_a, u_o1, u_b, u_o2))]
            assert len(idxs) == 72
            tested += 1
    assert tested == 280


def test_adversarial_xtx_dualcode_and_p9_counterexample() -> None:
    _, heptads, octads, _ = V.build_golay23()
    X276, _ = V.build_x276_and_g276(heptads)
    w = [1] * 23 + [-2]
    for i in range(24):
        for j in range(24):
            val = sum(row[i] * row[j] for row in X276)
            assert val == (540 if i == j else 0) - 20 * w[i] * w[j]

    O1 = octads[0]
    O2 = next(O for O in octads if (O & O1).bit_count() == 2)
    inter = [i for i in range(23) if ((O1 & O2) >> i) & 1]
    a, b = inter[0], inter[1]
    funcs = [
        ([1 if i == a else (-1 if i == 23 else 0) for i in range(24)], 3),
        ([1 if ((O1 >> i) & 1) else 0 for i in range(23)] + [-2], 6),
        ([1 if i == b else (-1 if i == 23 else 0) for i in range(24)], 3),
        ([1 if ((O2 >> i) & 1) else 0 for i in range(23)] + [-2], 6),
    ]
    vecs = []
    for u, div in funcs:
        vals = set()
        cw = []
        for row in X276:
            ip = sum(u[k] * row[k] for k in range(24))
            assert ip % div == 0
            qval = ip // div
            vals.add(qval)
            cw.append(qval & 1)
        assert vals == {-1, 0, 1}
        assert sum(cw) == 100
        vecs.append(cw)
    weights = []
    for mask in range(1, 16):
        comb = [0] * 276
        for bit in range(4):
            if (mask >> bit) & 1:
                for idx in range(276):
                    comb[idx] ^= vecs[bit][idx]
        weights.append(sum(comb))
    assert sorted(weights) == [100] * 9 + [112] * 3 + [132] * 3

    # Necessity of non-square p in Theorem 5.1: at p = 9 = 3^2 (h = 5, t = 2, d = 15, alpha = 1/7),
    # triangular graph T(7) realizes 21 > 20 = 2ht lines in R^15 at cosine 1/7.
    edges = [(i, j) for i in range(7) for j in range(i + 1, 7)]
    assert len(edges) == 21
    G21 = [
        [7 if i == j else (-(1 if len(set(edges[i]) & set(edges[j])) == 1 else -1)) for j in range(21)]
        for i in range(21)
    ]
    ok, rk, _ = V.exact_ldlt_q(G21)
    assert ok and rk == 15


def test_adversarial_paley_p29_and_t3_galois() -> None:
    # Verify Paley p=29 (m=30, h=15) at t=2 (60 lines in R^45) and trace gap for t=2..5
    C = V.build_paley_conference(29)
    m, h = 30, 15
    for t in (2, 3, 4, 5):
        gap = (h + 1) * (4 * h * t * t) - (2 * h * t + 1) * (2 * h * t + 1)
        assert gap == 4 * h * t * (t - 1) - 1 and gap > 0
    N = m * 2
    G = [
        [
            (V.Fraction(2 - (C[i][j] + (1 if i == j else 0)), 1), V.Fraction(2, 1))
            if (2 * i + a) == (2 * j + b)
            else (V.Fraction(-(C[i][j] + (1 if i == j else 0)), 1), V.Fraction(0, 1))
            for j in range(m)
            for b in range(2)
        ]
        for i in range(m)
        for a in range(2)
    ]
    ok, rk = V.exact_ldlt_qsqrtp(G, 29)
    assert ok and rk == 45


def test_adversarial_high_param_block_clique_snf() -> None:
    # Verify Theorem 5.2 at (m=6, b=7, q=13, N=42 & 43) outside Suite 5 range
    for singleton in (False, True):
        G = V.build_block_clique_gram(7, 6, singleton=singleton)
        ok, rk, _ = V.exact_ldlt_q(G)
        assert ok and rk == (37 if not singleton else 38)
        snf_g = V.snf_exact_int(G)
        if not singleton:
            g = V.int_gcd(4, 7)
            exp = sorted([1] + [2] * 4 + [2 * g] + [14] * (6 * 5) + [(2 * 49) // g])
        else:
            g1 = V.int_gcd(5, 7)
            exp = sorted([1] + [2] * 5 + [2 * g1] + [14] * (6 * 5) + [(2 * 49 * 6) // g1])
        assert snf_g == exp
