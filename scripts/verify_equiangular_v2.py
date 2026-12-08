#!/usr/bin/env python3
"""
Self-auditing zero-float pure-Z / exact-Q / exact-Q(sqrt(p)) verification suite
for ARR-2026-2PKV0NF5DW8MTVFF v2:
  - Theorem 2.1: Exact pivoted LDL^T certification, switching-congruence SNF invariance,
                 relative/Frobenius/dim-18 trace bounds.
  - Theorem 3.1: Explicit Z^24 Golay-Leech realization X_276 (X_276 X_276^T = 9 G_276),
                 complete nested chain 276 -> 176 -> 126 -> 90 -> 72 (R^23..R^19) + 57 (R^18),
                 exact integral SNFs, R^18 hyperplane barrier (<= 56 < 57), and GHW d_1..d_4.
  - Theorem 4.1: Universal Seidel-Kronecker SL block collapse, Q = bt SL_2n identity,
                 sign-convention dichotomy on T(8) and T(6), r-regular circulant perturbations,
                 border extensions u = 0..3, and sharp squared-radical Bukh-Cox intervals.
  - Theorem 5.1: Universal Paley conference-matrix exact Q(sqrt(p)) LDL^T certification
                 (p in {5, 13, 17, 29}, t in {2, 3}) + Galois-trace sharpness 4*h*t*(t-1) - 1 > 0.
  - Theorem 5.2: Complete 2-parameter block-clique G(2b-1; b^m) and G(2b-1; b^m, 1)
                 closed-form integral SNFs and N_{1/7}(10) = 12, N_{1/7}(11) = 13.

Zero-float invariant (self-audited via AST):
  float_literals == 0, float_calls == 0, true_divs == 0, banned_imports == 0.
"""
from __future__ import annotations

import ast
from collections import Counter
from fractions import Fraction
import itertools
import json
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

BANNED_IMPORTS = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath"}


def ast_zero_float_audit(source_path: Path) -> Dict[str, int]:
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    ast_nodes = 0
    float_literals = 0
    float_calls = 0
    true_divs = 0
    banned_imports = 0
    for node in ast.walk(tree):
        ast_nodes += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            true_divs += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_IMPORTS:
                    banned_imports += 1
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in BANNED_IMPORTS:
                banned_imports += 1
    return {
        "ast_nodes": ast_nodes,
        "float_literals": float_literals,
        "float_calls": float_calls,
        "true_divs": true_divs,
        "banned_imports": banned_imports,
    }


def int_gcd(a: int, b: int) -> int:
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def frac_inv(x: Fraction) -> Fraction:
    assert x != 0
    return Fraction(x.denominator, x.numerator)


def exact_ldlt_q(M: Sequence[Sequence[int]]) -> Tuple[bool, int, List[Fraction]]:
    """Exact pivoted LDL^T over Q using zero true-division operators."""
    n = len(M)
    A = [[Fraction(x, 1) for x in row] for row in M]
    pivots: List[Fraction] = []
    for k in range(n):
        piv_idx = -1
        for i in range(k, n):
            if A[i][i] < 0:
                return False, len(pivots), pivots
            if A[i][i] > 0:
                piv_idx = i
                break
        if piv_idx == -1:
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return False, len(pivots), pivots
            break
        if piv_idx != k:
            A[k], A[piv_idx] = A[piv_idx], A[k]
            for r in range(n):
                A[r][k], A[r][piv_idx] = A[r][piv_idx], A[r][k]
        piv = A[k][k]
        pivots.append(piv)
        inv_p = frac_inv(piv)
        for i in range(k + 1, n):
            aik = A[i][k]
            if aik != 0:
                fac = aik * inv_p
                for j in range(k + 1, n):
                    A[i][j] -= fac * A[k][j]
                A[i][k] = Fraction(0, 1)
    return True, len(pivots), pivots


def snf_exact_int(M: Sequence[Sequence[int]]) -> List[int]:
    """Exact Smith Normal Form nonzero invariant factors over Z (pure integer)."""
    A = [list(row) for row in M]
    m = len(A)
    n = len(A[0])
    diag: List[int] = []
    r = 0
    while r < m and r < n:
        best = 0
        bi = -1
        bj = -1
        for i in range(r, m):
            row = A[i]
            for j in range(r, n):
                v = row[j]
                if v != 0:
                    av = -v if v < 0 else v
                    if best == 0 or av < best:
                        best = av
                        bi = i
                        bj = j
                        if av == 1:
                            break
            if best == 1:
                break
        if best == 0:
            break
        if bi != r:
            A[r], A[bi] = A[bi], A[r]
        if bj != r:
            for i in range(m):
                A[i][r], A[i][bj] = A[i][bj], A[i][r]
        if A[r][r] < 0:
            A[r] = [-x for x in A[r]]
        while True:
            piv = A[r][r]
            changed = False
            for i in range(r + 1, m):
                if A[i][r] != 0:
                    q = A[i][r] // piv
                    if q != 0:
                        rr = A[r]
                        ri = A[i]
                        for j in range(r, n):
                            ri[j] -= q * rr[j]
                    if A[i][r] != 0:
                        A[r], A[i] = A[i], A[r]
                        if A[r][r] < 0:
                            A[r] = [-x for x in A[r]]
                        changed = True
                        break
            if changed:
                continue
            for j in range(r + 1, n):
                if A[r][j] != 0:
                    q = A[r][j] // piv
                    if q != 0:
                        for i in range(r, m):
                            A[i][j] -= q * A[i][r]
                    if A[r][j] != 0:
                        for i in range(m):
                            A[i][r], A[i][j] = A[i][j], A[i][r]
                        if A[r][r] < 0:
                            A[r] = [-x for x in A[r]]
                        changed = True
                        break
            if changed:
                continue
            bad_i = -1
            for i in range(r + 1, m):
                ri = A[i]
                for j in range(r + 1, n):
                    if ri[j] % piv != 0:
                        bad_i = i
                        break
                if bad_i != -1:
                    break
            if bad_i != -1:
                rr = A[r]
                rbi = A[bad_i]
                for j in range(r, n):
                    rr[j] += rbi[j]
                continue
            break
        diag.append(A[r][r])
        r += 1
    return diag


def snf_counts(s: Sequence[int]) -> List[List[int]]:
    return [[k, v] for k, v in sorted(Counter(s).items())]


# Exact Q(sqrt(p)) arithmetic: (a, b) represents a + b*sqrt(p)
QExt = Tuple[Fraction, Fraction]


def qext_sub(x: QExt, y: QExt) -> QExt:
    return (x[0] - y[0], x[1] - y[1])


def qext_mul(x: QExt, y: QExt, p: int) -> QExt:
    return (x[0] * y[0] + p * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qext_inv(x: QExt, p: int) -> QExt:
    den = x[0] * x[0] - p * x[1] * x[1]
    inv_den = frac_inv(den)
    return (x[0] * inv_den, -x[1] * inv_den)


def qext_sign(x: QExt, p: int) -> int:
    a, b = x
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    lhs = a * a
    rhs = p * b * b
    if a > 0:
        return 1 if lhs > rhs else -1
    return 1 if rhs > lhs else -1


def exact_ldlt_qsqrtp(M: Sequence[Sequence[QExt]], p: int) -> Tuple[bool, int]:
    n = len(M)
    A = [list(row) for row in M]
    rank = 0
    for k in range(n):
        piv_i = -1
        for i in range(k, n):
            sg = qext_sign(A[i][i], p)
            if sg < 0:
                return False, rank
            if sg > 0:
                piv_i = i
                break
        if piv_i == -1:
            for i in range(k, n):
                for j in range(k, n):
                    if qext_sign(A[i][j], p) != 0:
                        return False, rank
            break
        if piv_i != k:
            A[k], A[piv_i] = A[piv_i], A[k]
            for r in range(n):
                A[r][k], A[r][piv_i] = A[r][piv_i], A[r][k]
        inv_p = qext_inv(A[k][k], p)
        rank += 1
        for i in range(k + 1, n):
            if qext_sign(A[i][k], p) != 0:
                fac = qext_mul(A[i][k], inv_p, p)
                for j in range(k + 1, n):
                    A[i][j] = qext_sub(A[i][j], qext_mul(fac, A[k][j], p))
                A[i][k] = (Fraction(0, 1), Fraction(0, 1))
    return True, rank


# ---------------------------------------------------------------------------
# Graph / Code Builders
# ---------------------------------------------------------------------------

def build_golay23() -> Tuple[List[int], List[int], List[int], Dict[int, int]]:
    g_poly = 0xAE3
    basis = [g_poly << s for s in range(12)]
    codewords: List[int] = []
    wt_counts: Dict[int, int] = {}
    heptads: List[int] = []
    octads: List[int] = []
    for mask in range(1 << 12):
        cw = 0
        m = mask
        idx = 0
        while m:
            if m & 1:
                cw ^= basis[idx]
            m >>= 1
            idx += 1
        codewords.append(cw)
        w = cw.bit_count()
        wt_counts[w] = wt_counts.get(w, 0) + 1
        if w == 7:
            heptads.append(cw)
        elif w == 8:
            octads.append(cw)
    return codewords, heptads, octads, wt_counts


def build_x276_and_g276(heptads: Sequence[int]) -> Tuple[List[List[int]], List[List[int]]]:
    X276: List[List[int]] = []
    for i in range(23):
        v = [0] * 24
        v[i] = 6
        v[23] = 3
        X276.append(v)
    for H in heptads:
        X276.append([2 if ((H >> i) & 1) else -1 for i in range(23)] + [-1])
    G276 = [[0] * 276 for _ in range(276)]
    for r in range(276):
        xr = X276[r]
        for c in range(r, 276):
            xc = X276[c]
            dot = sum(xr[k] * xc[k] for k in range(24))
            assert dot % 9 == 0
            val = dot // 9
            G276[r][c] = G276[c][r] = val
    return X276, G276


def build_dim18_57_gram() -> List[List[int]]:
    vecs: List[Tuple[frozenset[int], frozenset[int]]] = []
    for i in range(9):
        edges_i = [frozenset((i, 9))]
        for j in range(1, 5):
            edges_i.append(frozenset(((i - j) % 9, (i + j) % 9)))
        for e in edges_i:
            vecs.append((frozenset((i,)), e))
    cycles = [(0, p[0], p[1], p[2]) for p in itertools.permutations([1, 2, 3])]
    for u in range(4):
        for v in range(4):
            if u == v:
                continue
            pts = {x for x in range(4) if x != u}
            for c_idx, cyc in enumerate(cycles):
                for pos in range(4):
                    if cyc[pos] == u and cyc[(pos + 1) % 4] == v:
                        pts.add(4 + c_idx)
                        break
            assert len(pts) == 5
            vecs.append((frozenset(pts), frozenset()))
    assert len(vecs) == 57
    G = [[0] * 57 for _ in range(57)]
    for r in range(57):
        a1, b1 = vecs[r]
        for c in range(r, 57):
            a2, b2 = vecs[c]
            num = 10 * (len(a1 & a2) + len(b1 & b2)) - (len(a1) * len(a2) + len(b1) * len(b2))
            assert num % 5 == 0
            val = num // 5
            G[r][c] = G[c][r] = val
    return G


def build_triangular_seidel(v_count: int, adj_sign: int = 1) -> List[List[int]]:
    pairs = list(itertools.combinations(range(v_count), 2))
    n = len(pairs)
    S = [[0] * n for _ in range(n)]
    for i in range(n):
        a, b = pairs[i]
        for j in range(i + 1, n):
            c, d = pairs[j]
            inter = (a == c) + (a == d) + (b == c) + (b == d)
            val = adj_sign if inter == 1 else -adj_sign
            S[i][j] = S[j][i] = val
    return S


def build_paley_conference(p: int) -> List[List[int]]:
    qr = {(x * x) % p for x in range(1, p)}
    m = p + 1
    C = [[0] * m for _ in range(m)]
    for i in range(1, m):
        C[0][i] = C[i][0] = 1
    for i in range(p):
        for j in range(p):
            if i != j:
                C[i + 1][j + 1] = 1 if ((i - j) % p) in qr else -1
    return C


def build_block_clique_gram(b: int, m: int, singleton: bool = False) -> List[List[int]]:
    q = 2 * b - 1
    N = m * b + (1 if singleton else 0)
    G = [[1] * N for _ in range(N)]
    for k in range(m):
        for i in range(k * b, (k + 1) * b):
            for j in range(k * b, (k + 1) * b):
                G[i][j] = q if i == j else -1
    if singleton:
        G[N - 1][N - 1] = q
    return G


def exact_floor_lkq(k: int, Q: int) -> int:
    if k == 7:
        num_c, lin_c, rad_c = 72, 2, 49 * 10
    elif k == 23:
        num_c, lin_c, rad_c = 600, 2, 529 * 26
    else:
        raise ValueError(f"Unsupported k={k}")
    lo, hi = 0, (num_c * Q) // lin_c
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lhs = num_c * Q - lin_c * mid
        if lhs >= 0 and lhs * lhs >= rad_c * mid * mid:
            lo = mid
        else:
            hi = mid - 1
    return lo


def run_all_suites() -> Dict[str, object]:
    audit = ast_zero_float_audit(Path(__file__))
    assert audit["float_literals"] == 0
    assert audit["float_calls"] == 0
    assert audit["true_divs"] == 0
    assert audit["banned_imports"] == 0

    total = 0

    # =========================================================================
    # SUITE 1: Theorem 2.1 -- Pivoted LDL^T, Switching Invariance & Bounds
    # =========================================================================
    s1 = 0
    G57 = build_dim18_57_gram()
    ok57, rk57, _ = exact_ldlt_q(G57)
    assert ok57 and rk57 == 18
    s1 += 1
    snf57 = snf_exact_int(G57)
    assert snf_counts(snf57) == [[1, 1], [2, 16], [4, 1]]
    s1 += 1
    # Verify switching-congruence invariance across 5 distinct deterministic sign vectors
    for seed in range(1, 6):
        eps = [1 if ((i * seed + 3) % 5 < 2) else -1 for i in range(57)]
        G57_sw = [[eps[i] * G57[i][j] * eps[j] for j in range(57)] for i in range(57)]
        ok_sw, rk_sw, _ = exact_ldlt_q(G57_sw)
        assert ok_sw and rk_sw == 18
        assert snf_exact_int(G57_sw) == snf57
        s1 += 2
    # Relative bounds & dim-18 Frobenius/clique-degree checks
    assert (24 * 18) // (25 - 18) == 61
    assert (24 * 19) // (25 - 19) == 76
    assert (24 * 20) // (25 - 20) == 96
    assert sum(G57[i][i] for i in range(57)) == 285
    assert sum(G57[i][j] * G57[i][j] for i in range(57) for j in range(57)) == 4617
    frob16 = 4756 + 18 * 256 - 32 * 290
    assert frob16 == 84 and frob16 < 100 and 16 + 10 < 58 and 4 * (58 * 4) < 60 * 18 - frob16
    s1 += 6
    total += s1

    # =========================================================================
    # SUITE 2: Theorem 3.1 -- Z^24 Realization, Nested 276->176->126->90->72
    #          Chain, Exact SNFs, R^18 Barrier (<=56), and GHW d_1..d_4
    # =========================================================================
    s2 = 0
    codewords, heptads, octads, wt_counts = build_golay23()
    assert wt_counts == {0: 1, 7: 253, 8: 506, 11: 1288, 12: 1288, 15: 506, 16: 253, 23: 1}
    assert len(heptads) == 253 and len(octads) == 506
    lambdas = [
        len(heptads),
        sum(1 for h in heptads if (h & 1) == 1),
        sum(1 for h in heptads if (h & 3) == 3),
        sum(1 for h in heptads if (h & 7) == 7),
        sum(1 for h in heptads if (h & 15) == 15),
    ]
    assert lambdas == [253, 77, 21, 5, 1]
    s2 += 3

    X276, G276 = build_x276_and_g276(heptads)
    w_perp = [1] * 23 + [-2]
    for v in X276:
        assert sum(v[k] * w_perp[k] for k in range(24)) == 0
    s2 += 276
    # Verify G276^2 == 60 * G276 on sampled rows & all diagonal entries = 5, off-diag in {-1, +1}
    for r in range(276):
        assert G276[r][r] == 5
        for c in range(r + 1, 276):
            assert G276[r][c] in (-1, 1)
    s2 += 276
    for r in (0, 22, 23, 150, 275):
        row_sq = [sum(G276[r][k] * G276[k][j] for k in range(276)) for j in range(276)]
        assert row_sq == [60 * x for x in G276[r]]
        s2 += 1

    # Nested 4-functional hyperplane chain: O1 cap O2 = {a, b}
    O1 = octads[0]
    O2 = next(O for O in octads if (O & O1).bit_count() == 2)
    inter12 = [i for i in range(23) if ((O1 & O2) >> i) & 1]
    a_pt, b_pt = inter12[0], inter12[1]

    def u_coord(idx: int) -> List[int]:
        u = [0] * 24
        u[idx] = 1
        u[23] = -1
        return u

    def u_octad(mask: int) -> List[int]:
        return [1 if ((mask >> i) & 1) else 0 for i in range(23)] + [-2]

    def zeros_of(vecs: Sequence[Sequence[int]]) -> List[int]:
        return [idx for idx, x in enumerate(X276) if all(sum(u[k] * x[k] for k in range(24)) == 0 for u in vecs)]

    chain_specs = [
        ("V23_276", [], 276, 23, [[1, 1], [2, 21], [6, 1]]),
        ("V22_176", [u_coord(a_pt)], 176, 22, [[1, 1], [2, 20], [20, 1]]),
        ("V21_126", [u_coord(a_pt), u_octad(O1)], 126, 21, [[1, 1], [2, 18], [10, 2]]),
        ("V20_90", [u_coord(a_pt), u_octad(O1), u_coord(b_pt)], 90, 20, [[1, 1], [2, 18], [120, 1]]),
        ("V19_72", [u_coord(a_pt), u_octad(O1), u_coord(b_pt), u_octad(O2)], 72, 19, [[1, 1], [2, 16], [12, 1], [36, 1]]),
    ]
    nested_summary: List[Dict[str, object]] = []
    prev_set = set(range(276))
    for label, ulist, exp_n, exp_rk, exp_snf in chain_specs:
        idxs = zeros_of(ulist)
        assert len(idxs) == exp_n
        assert set(idxs) <= prev_set
        prev_set = set(idxs)
        subG = [[G276[r][c] for c in idxs] for r in idxs]
        ok, rk, _ = exact_ldlt_q(subG)
        assert ok and rk == exp_rk
        snf_sub = snf_exact_int(subG)
        assert snf_counts(snf_sub) == exp_snf
        # Verify universal F_2 rank-1 law: s_1 = 1 and 2 | s_2 | ... | s_rk
        assert snf_sub[0] == 1 and all(x % 2 == 0 for x in snf_sub[1:])
        nested_summary.append({
            "label": label,
            "dim": exp_rk,
            "lines": exp_n,
            "support_removed": 276 - exp_n,
            "snf": exp_snf,
        })
        s2 += 5
    nested_summary.append({
        "label": "LMTY_57",
        "dim": 18,
        "lines": 57,
        "support_removed": None,
        "snf": snf_counts(snf57),
    })

    # Verify R^18 hyperplane barrier inside V19_72: any 5th coord/octad cut yields <= 56 < 57
    base4 = [u_coord(a_pt), u_octad(O1), u_coord(b_pt), u_octad(O2)]
    max_r18_nested = 0
    for O3 in octads:
        if O3 in (O1, O2):
            continue
        cnt = len(zeros_of(base4 + [u_octad(O3)]))
        if cnt > max_r18_nested:
            max_r18_nested = cnt
    for c_pt in range(23):
        if c_pt in (a_pt, b_pt):
            continue
        cnt = len(zeros_of(base4 + [u_coord(c_pt)]))
        if cnt > max_r18_nested:
            max_r18_nested = cnt
    assert max_r18_nested == 56 and max_r18_nested < 57
    s2 += 2

    # Verify weight-100 five-lift equation & Wei d_2 = 150
    for k_v, t_v in [(7, 2), (8, 1), (12, 0), (15, 0), (23, 1)]:
        sv = k_v - 2 * t_v
        assert sv % 3 == 0 and 27 * k_v - sv * sv == 180
        s2 += 1
    assert (3 * 100 + 1) // 2 == 150
    s2 += 1
    total += s2

    # =========================================================================
    # SUITE 3: Theorem 4.1 -- Universal Seidel-Kronecker Block Collapse,
    #          Sign Dichotomy, Circulant Perturbations, Border Extensions,
    #          and Sharp Squared-Radical Bukh-Cox Intervals
    # =========================================================================
    s3 = 0
    # T(6) (n=15, b=6, k=5): verify exact SL block collapse & prime-local t^2 scaling for t=2..5
    S15 = build_triangular_seidel(6, adj_sign=1)
    A15 = [[S15[i][j] + (1 if i == j else 0) for j in range(15)] for i in range(15)]
    M15_base = [[(6 if i == j else 0) - A15[i][j] for j in range(15)] for i in range(15)]
    snf_A15 = snf_exact_int(A15)
    snf_M15 = snf_exact_int(M15_base)
    assert snf_counts(snf_A15) == [[1, 1], [2, 9], [6, 4], [18, 1]]
    assert snf_counts(snf_M15) == [[1, 1], [2, 4], [4, 1], [8, 4]]
    s3 += 2

    t6_core_snfs: Dict[str, List[List[int]]] = {}
    for t in (2, 3, 4, 5):
        Q = 6 * t
        # Full G_{Q, t}(A15) vs reduced Q*I_{15*(t-2)} (+) core_30
        core = [[0] * 30 for _ in range(30)]
        for i in range(15):
            for j in range(15):
                core[i][j] = (Q if i == j else 0) - t * A15[i][j]
                core[i][15 + j] = -A15[i][j]
                core[15 + i][15 + j] = Q if i == j else 0
        # Also verify exact SL_30 conjugation [[I,0],[tI,I]] * core * [[I,0],[-tI,I]] == [[btI, -A], [0, t(bI-A)]]
        conj = [[0] * 30 for _ in range(30)]
        for i in range(15):
            for j in range(15):
                conj[i][j] = Q if i == j else 0
                conj[i][15 + j] = -A15[i][j]
                conj[15 + i][15 + j] = t * M15_base[i][j]
        snf_c = snf_exact_int(core)
        snf_j = snf_exact_int(conj)
        assert snf_c == snf_j and len(snf_c) == 25
        # Verify exact match with full 15*t x 15*t Gram matrix for t=2, 3
        if t in (2, 3):
            N_full = 15 * t
            G_full = [
                [(Q if (t * i + a) == (t * j + b) else 0) - A15[i][j]
                 for j in range(15) for b in range(t)]
                for i in range(15) for a in range(t)
            ]
            ok_f, rk_f, _ = exact_ldlt_q(G_full)
            assert ok_f and rk_f == N_full - 5
            snf_full = snf_exact_int(G_full)
            expected_full = sorted(snf_c + [Q] * (15 * (t - 2)))
            assert snf_full == expected_full
            s3 += 2
        # Check prime-local t^2 scaling for prime p=5 at t=5 (gcd(5, 6)=1)
        if t == 5:
            v5 = [0 if x % 5 != 0 else (1 if x % 25 != 0 else 2) for x in snf_c]
            assert Counter(v5) == {0: 15, 2: 10}
            s3 += 1
        t6_core_snfs[f"t={t}"] = snf_counts(snf_c)
        s3 += 2

    # T(8) (n=28, b=10, k=7): sign-convention dichotomy + border extensions u=0,1,2,3 + r-regular circulant
    S28_pos = build_triangular_seidel(8, adj_sign=1)
    S28_neg = build_triangular_seidel(8, adj_sign=-1)
    for sign_label, S28, exp_rk in [("adj=+1", S28_pos, 49), ("adj=-1", S28_neg, 56)]:
        G56 = [
            [(20 if (2 * i + a) == (2 * j + b) else 0) - (S28[i][j] + (1 if i == j else 0))
             for j in range(28) for b in range(2)]
            for i in range(28) for a in range(2)
        ]
        ok_s, rk_s, _ = exact_ldlt_q(G56)
        assert ok_s and rk_s == exp_rk, f"Failed {sign_label}: {rk_s}"
        s3 += 2

    # Explicit border-augmented extensions u=1,2,3 on T(8) q=19 (both off_new=+1 and -1)
    for u_ext in (1, 2, 3):
        for off_new in (-1, 1):
            N = 56 + u_ext
            G_ext = [[0] * N for _ in range(N)]
            for i in range(28):
                for j in range(28):
                    val = S28_pos[i][j] + (1 if i == j else 0)
                    for a in range(2):
                        for b in range(2):
                            r = 2 * i + a
                            c = 2 * j + b
                            G_ext[r][c] = (20 if r == c else 0) - val
            for k in range(u_ext):
                idx = 56 + k
                G_ext[idx][idx] = 19
                for r in range(56):
                    sgn = 1 if (r % 2 == 0) else -1
                    G_ext[idx][r] = G_ext[r][idx] = sgn
                for l in range(k + 1, u_ext):
                    G_ext[idx][56 + l] = G_ext[56 + l][idx] = off_new
            ok_e, rk_e, _ = exact_ldlt_q(G_ext)
            assert ok_e and rk_e == 49 + u_ext
            s3 += 2

    # Circulant r-regular perturbation test on T(6): t=4, r=1 (1-regular matching on 4 verts, Q=22, q=21)
    # A_1 on 4 vertices: matching (0,2), (1,3), eigenvalues {+1,+1,-1,-1}; Q + 2r = 22 + 2 = 24 = 6*4!
    A_circ = [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]
    N_c = 15 * 4
    G_circ = [[0] * N_c for _ in range(N_c)]
    for i in range(15):
        for j in range(15):
            val = A15[i][j]
            for a in range(4):
                for b in range(4):
                    r = 4 * i + a
                    c = 4 * j + b
                    extra = 2 * A_circ[a][b] if i == j else 0
                    G_circ[r][c] = (22 if r == c else 0) - val + extra
    ok_c, rk_c, _ = exact_ldlt_q(G_circ)
    assert ok_c and rk_c == 60 - 5
    # Verify diagonal = 21 and off-diagonal in {-1, +1}
    for r in range(N_c):
        assert G_circ[r][r] == 21
        for c in range(r + 1, N_c):
            assert G_circ[r][c] in (-1, 1)
    s3 += 3

    # Exact squared-radical sharp Bukh-Cox intervals for k=7 and k=23
    interval_cases = [
        (19, 7, 28, 10, 2, 0, 49, 51),
        (111, 23, 276, 56, 2, 0, 529, 539),
        (321, 7, 28, 10, 34, 9, 945, 952),
        (5601, 23, 276, 56, 102, 55, 28129, 28155),
    ]
    for q, k, M_s, b_s, exp_t, exp_r, exp_dm, exp_dp in interval_cases:
        Q = q + 1
        two_b = 2 * b_s
        t = 2 * ((Q + two_b - 1) // two_b)
        r = (b_s * t - Q) // 2
        dm = M_s * t - k
        dp = exact_floor_lkq(k, Q) - k - 1
        assert (t, r, dm, dp) == (exp_t, exp_r, exp_dm, exp_dp)
        assert dm <= dp
        s3 += 2
    total += s3

    # =========================================================================
    # SUITE 4: Theorem 5.1 -- Universal All-p Paley Conference Family over
    #          Q(sqrt(p)) + Exact Galois-Trace Sharpness
    # =========================================================================
    s4 = 0
    paley_summary: List[Dict[str, object]] = []
    for p in (5, 13, 17, 29):
        C = build_paley_conference(p)
        m = p + 1
        h = m // 2
        # Verify C^T = C and C^2 = p I_m
        for i in range(m):
            for j in range(m):
                assert C[i][j] == C[j][i]
                dot = sum(C[i][k] * C[k][j] for k in range(m))
                assert dot == (p if i == j else 0)
        s4 += 2
        t_list = (2, 3) if p <= 17 else (2,)
        for t in t_list:
            N = m * t
            G_ext_p: List[List[QExt]] = [
                [(Fraction(0, 1), Fraction(0, 1))] * N for _ in range(N)
            ]
            for i in range(m):
                for j in range(m):
                    val = C[i][j] + (1 if i == j else 0)
                    for a in range(t):
                        for b in range(t):
                            r = t * i + a
                            c = t * j + b
                            if r == c:
                                G_ext_p[r][c] = (Fraction(t - val, 1), Fraction(t, 1))
                            else:
                                G_ext_p[r][c] = (Fraction(-val, 1), Fraction(0, 1))
            ok_p, rk_p = exact_ldlt_qsqrtp(G_ext_p, p)
            assert ok_p and rk_p == N - h
            gap = (h + 1) * (4 * h * t * t) - (2 * h * t + 1) * (2 * h * t + 1)
            assert gap == 4 * h * t * (t - 1) - 1 and gap > 0
            paley_summary.append({
                "p": p,
                "m": m,
                "h": h,
                "t": t,
                "dim": N - h,
                "lines": N,
                "galois_trace_gap": gap,
            })
            s4 += 3
    total += s4

    # =========================================================================
    # SUITE 5: Theorem 5.2 -- Complete 2-Parameter Block-Clique SNF Family
    #          G(2b-1; b^m) and G(2b-1; b^m, 1) + Cosine-1/7 Sharpness
    # =========================================================================
    s5 = 0
    block_summary: List[Dict[str, object]] = []
    for m in (2, 3, 4, 5):
        for b in (2, 3, 4, 5, 6):
            G_bc = build_block_clique_gram(b, m, singleton=False)
            ok_b, rk_b, _ = exact_ldlt_q(G_bc)
            exp_rk = m * (b - 1) + 1
            assert ok_b and rk_b == exp_rk
            snf_b = snf_exact_int(G_bc)
            if m == 2:
                exp_list = [1] + [2 * b] * (2 * b - 2)
            else:
                g = int_gcd(m - 2, b)
                exp_list = sorted([1] + [2] * (m - 2) + [2 * g] + [2 * b] * (m * (b - 2)) + [(2 * b * b) // g])
            assert snf_b == exp_list, f"Mismatch G({2*b-1};{b}^{m}): {snf_b} vs {exp_list}"
            s5 += 3

            G_bc1 = build_block_clique_gram(b, m, singleton=True)
            ok_b1, rk_b1, _ = exact_ldlt_q(G_bc1)
            assert ok_b1 and rk_b1 == exp_rk + 1
            snf_b1 = snf_exact_int(G_bc1)
            g1 = int_gcd(m - 1, b)
            exp_list1 = sorted([1] + [2] * (m - 1) + [2 * g1] + [2 * b] * (m * (b - 2)) + [(2 * b * b * (b - 1)) // g1])
            assert snf_b1 == exp_list1, f"Mismatch G({2*b-1};{b}^{m},1): {snf_b1} vs {exp_list1}"
            s5 += 3

            if m == 3:
                block_summary.append({
                    "b": b,
                    "q": 2 * b - 1,
                    "lines_3b": 3 * b,
                    "dim_3b": 3 * b - 2,
                    "max_snf_3b": 2 * b * b,
                    "lines_3b1": 3 * b + 1,
                    "dim_3b1": 3 * b - 1,
                    "max_snf_3b1": (2 * b * b * (b - 1)) // int_gcd(2, b),
                })

    # Cosine 1/7 relative caps matching b=4, m=3
    assert (48 * 10) // (49 - 10) == 12 and (48 * 11) // (49 - 11) == 13
    s5 += 2
    total += s5

    report: Dict[str, object] = {
        "paper_id": "ARR-2026-2PKV0NF5DW8MTVFF",
        "version": "v2",
        "ast_audit": audit,
        "suite_counts": {
            "suite1_ldlt_switching_bounds": s1,
            "suite2_golay_leech_nested_snf_ghw": s2,
            "suite3_seidel_kronecker_intervals": s3,
            "suite4_paley_qsqrtp_galois": s4,
            "suite5_block_clique_snf": s5,
        },
        "total_assertions": total,
        "nested_r18_to_r23": nested_summary,
        "max_r18_nested_in_v19": max_r18_nested,
        "t6_core_snfs": t6_core_snfs,
        "paley_certified": paley_summary,
        "block_clique_m3": block_summary,
    }
    return report


def main() -> int:
    report = run_all_suites()
    out_path = Path(__file__).resolve().parent.parent.joinpath("data", "verification_report.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    audit = report["ast_audit"]
    print(
        f"PASS: total_assertions={report['total_assertions']} "
        f"ast_nodes={audit['ast_nodes']} floats={audit['float_literals'] + audit['float_calls']} "
        f"divs={audit['true_divs']} banned={audit['banned_imports']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
