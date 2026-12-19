"""Adversarial pytest suite for equitable-ribbon-schur-maximality."""

import json
from itertools import combinations, permutations
from pathlib import Path
import sys
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import verify_zero_float as vzf


def _des_set(perm):
    return frozenset(i + 1 for i in range(len(perm) - 1) if perm[i] > perm[i + 1])


def _syt_count_by_descent(lam, target_des):
    """Independent brute-force SYT descent-set count for small N <= 7."""
    N = sum(lam)
    # Build cell coordinates in English notation
    cells = [(r, c) for r, rl in enumerate(lam) for c in range(rl)]
    assert len(cells) == N
    cnt = 0
    for vals in permutations(range(1, N + 1)):
        grid = dict(zip(cells, vals))
        ok = True
        for (r, c), v in grid.items():
            if (r, c + 1) in grid and grid[(r, c + 1)] <= v:
                ok = False
                break
            if (r + 1, c) in grid and grid[(r + 1, c)] <= v:
                ok = False
                break
        if not ok:
            continue
        pos = {v: (r, c) for (r, c), v in grid.items()}
        # Standard descent: i+1 appears strictly BELOW (larger row index) i in English notation
        des = frozenset(i for i in range(1, N) if pos[i + 1][0] > pos[i][0])
        if des == target_des:
            cnt += 1
    return cnt


def _partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, max_part), 0, -1):
        for rest in _partitions(n - p, p):
            yield (p,) + rest


def _conjugate(lam):
    if not lam:
        return ()
    return tuple(sum(1 for r in lam if r > c) for c in range(lam[0]))


def _ribbon_transpose(alpha):
    """Transpose of ribbon composition alpha (equivalently complement of Des(alpha) in {1..N-1})."""
    N = sum(alpha)
    des = set()
    acc = 0
    for p in alpha[:-1]:
        acc += p
        des.add(acc)
    comp = sorted(set(range(1, N)) - des)
    pts = [0] + comp + [N]
    return tuple(pts[i + 1] - pts[i] for i in range(len(pts) - 1))


def test_ast_zero_float():
    assert vzf.check_ast_zero_float(ROOT / "verify_zero_float.py") == (0, 0, 0)


def test_ribbon_schur_vs_independent_syt():
    # Cross-check Pieri-based ribbon_schur against brute-force SYT descent counts for all ribbons of size 4, 5
    for alpha in [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 3), (1, 2, 1), (1, 1, 2), (1, 1, 1, 1), (2, 3), (3, 2), (2, 1, 2), (1, 2, 2)]:
        N = sum(alpha)
        des = set()
        acc = 0
        for p in alpha[:-1]:
            acc += p
            des.add(acc)
        des = frozenset(des)
        pieri = vzf.ribbon_schur(alpha)
        brute = {}
        for lam in _partitions(N):
            c = _syt_count_by_descent(lam, des)
            if c:
                brute[lam] = c
        assert pieri == brute, f"Mismatch for {alpha}: {pieri} vs {brute}"


def test_reversal_and_omega_symmetries():
    samples = [(2, 3, 2, 2), (3, 2, 3, 2, 2), (2, 2, 3, 2, 3), (1, 2, 1, 2, 1)]
    for alpha in samples:
        pa = vzf.ribbon_schur(alpha)
        pr = vzf.ribbon_schur(alpha[::-1])
        assert pa == pr
        pt = vzf.ribbon_schur(_ribbon_transpose(alpha))
        omega_pa = {_conjugate(k): v for k, v in pa.items()}
        assert pt == omega_pa


def test_boundary_cases_n0_m0_n1_m1_m2():
    # n=0, m=0
    assert vzf.box_diag_bin(0, 3) == (0, 0, 0)
    assert vzf.box_diag_bin(3, 0) == (1, 1, 1)
    # m=2 endpoint normalization unique max
    for n in range(0, 10):
        assert vzf.bin_to_gap(vzf.box_diag_bin(n, 2)) == (n,)
    # n=1 chain max
    for m in range(1, 10):
        p = vzf.bin_to_profile(vzf.box_diag_bin(1, m))
        assert vzf.rev_eq(p, (m // 2, (m + 1) // 2))


def test_celltr_validity_on_all_small_ribbons_a1_a2_a3():
    # Verify Theorem 3.1 binary translation holds directly in Schur order for a=1,2 (small lengths)
    cache = {}
    for a, ap in [(1, 2), (1, 3), (2, 3)]:
        max_len = 6 if (a, ap) == (2, 3) else 7
        for L in range(3, max_len + 1):
            for bits in range(1 << L):
                w = tuple((bits >> i) & 1 for i in range(L))
                for i in range(L - 1):
                    if w[i] == 1 and w[i + 1] == 0 and vzf.celltr_ok_bin(w[:i], w[i + 2:]):
                        nxt = w[:i] + (0, 1) + w[i + 2:]
                        pw = vzf.ribbon_schur(tuple(ap if b else a for b in w), cache)
                        pn = vzf.ribbon_schur(tuple(ap if b else a for b in nxt), cache)
                        assert vzf.schur_diff_stats(pn, pw)["schur_positive"]


def test_theorem_1_and_2_strict_potential_drop():
    # Explicit non-trivial case of Theorem 1 (n=4, d=2, m=10) and Theorem 2 (m=5, q=2, n=8)
    p = [0, 0, 5, 0, 5]
    psi_prev = sum(abs(sum(p[:k]) - 2 * k) for k in range(1, 5))
    while any(v != 2 for v in p):
        S = [0]
        for v in p:
            S.append(S[-1] + v - 2)
        if min(S) >= 0:
            p = p[::-1]
            S = [0]
            for v in p:
                S.append(S[-1] + v - 2)
        i = S.index(min(S))
        assert vzf.ok_profile_move(p, i)
        p[i - 1] += 1
        p[i] -= 1
        psi_cur = sum(abs(sum(p[:k]) - 2 * k) for k in range(1, 5))
        assert psi_cur == psi_prev - 1
        psi_prev = psi_cur
    assert p == [2, 2, 2, 2, 2]

    x = [4, 0, 4, 0]
    psi_prev = sum(abs(sum(x[:k]) - 2 * k) for k in range(1, 4))
    while any(v != 2 for v in x):
        U = [0]
        for v in x:
            U.append(U[-1] + v - 2)
        if max(U) <= 0:
            x = x[::-1]
            U = [0]
            for v in x:
                U.append(U[-1] + v - 2)
        i = U.index(max(U))
        assert vzf.ok_gap_move(x, i)
        x[i - 1] -= 1
        x[i] += 1
        psi_cur = sum(abs(sum(x[:k]) - 2 * k) for k in range(1, 4))
        assert psi_cur == psi_prev - 1
        psi_prev = psi_cur
    assert x == [2, 2, 2, 2]


def test_results_json_and_6_8_sinks():
    res = json.loads((ROOT / "certificates" / "results.json").read_text(encoding="utf-8"))
    assert res["ast_zero_float"] == [0, 0, 0]
    assert res["proposition_5_census"]["total_pairs"] == 112
    assert res["proposition_5_census"]["unique_sink_pairs"] == 111
    exc = res["proposition_5_census"]["exceptions"]
    assert len(exc) == 1 and exc[0]["n"] == 6 and exc[0]["m"] == 8
    # Verify s1, s3 genuinely have ZERO outgoing strict cell-transfer moves
    for s_str in exc[0]["sinks"]:
        w = tuple(int(c) for c in s_str)
        assert not any(d != w for d in vzf.neighbors_up_bin(w))
    assert res["pieri_direct_checks"]["exception_6_8_a1_a2"]["p_max_minus_s1"]["schur_positive"]
    assert res["pieri_direct_checks"]["exception_6_8_a1_a2"]["p_max_minus_s3"]["schur_positive"]


def test_theorem_3_and_4_exact_multi_step_witnesses():
    # n=3 multi-step reductions for d=0,1,2
    for d in (0, 1, 2):
        assert vzf.ok_profile_move([d, d, d + 1, d + 1], 2)
        assert vzf.ok_profile_move([d, d + 1, d, d + 1], 1)
        assert vzf.ok_profile_move([d, d, d + 1, d + 2], 2)
        assert vzf.ok_profile_move([d, d + 1, d, d + 2], 1)
        assert vzf.ok_profile_move([d + 1, d, d, d + 2], 3)
        assert vzf.ok_profile_move([d + 1, d, d + 1, d + 2], 2)
        assert vzf.ok_profile_move([d + 1, d + 1, d, d + 2], 3)
    # m=5 multi-step reductions for d=0,1,2
    assert vzf.ok_gap_move([1, 1, 0, 0], 2)
    assert vzf.ok_gap_move([1, 0, 1, 0], 1)
    for d in (1, 2):
        assert vzf.ok_gap_move([d + 1, d + 1, d, d], 2)
        assert vzf.ok_gap_move([d + 1, d, d + 1, d], 1)
        assert vzf.ok_gap_move([d, d + 1, d, d - 1], 2)
        assert vzf.ok_gap_move([d, d, d + 1, d - 1], 3)
        assert vzf.ok_gap_move([d + 1, d + 1, d, d - 1], 2)
        assert vzf.ok_gap_move([d + 1, d, d + 1, d - 1], 3)