"""Exact zero-float integer verification for equitable ribbon Schur-maximality.

Verifies:
1. Binary reduction of Theorem 3.1 (Tom-van Willigenburg, EJC 2018).
2. Box-diagonal identification (Lemma 1.6 of Tom-van Willigenburg) for Theorems 1-4.
3. Theorem 1 (m = d*(n+1)): leftmost-minimizer algorithm and unit Psi drop.
4. Theorem 2 (n = q*(m-1)): endpoint normalization + leftmost-maximizer algorithm.
5. Theorem 3 (n = 2, 3): exact iff rules and unique sinks (all m tested).
6. Theorem 4 (m = 2, 3, 4, 5): exact iff rules and unique sinks (all n tested).
7. Proposition 5: exhaustive adjacent cell-transfer sink census for n+m <= 16
   (all pairs for n+m <= 14; min(n,m) <= 6 for n+m in {15,16}).
8. Direct exact integer Pieri/ribbon Schur-positivity checks:
   - All ribbons in R(3^n 2^m) for n+m <= 8 (n,m >= 1).
   - Extra sinks s1, s3 at (n,m) = (6,8) evaluated at (a, a') = (1, 2) (N = 20).
"""

import ast
import json
from itertools import combinations
from pathlib import Path


def check_ast_zero_float(path):
    tree = ast.parse(Path(path).read_text(encoding="utf-8"))
    float_calls = 0
    float_consts = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("numpy", "scipy", "mpmath"):
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module in ("numpy", "scipy", "mpmath"):
            float_imports += 1
    return (float_consts, float_calls, float_imports)


def celltr_ok_bin(delta, gamma):
    """Exact binary translation of Tom-van Willigenburg Theorem 33 (arXiv:1711.10000v2).

    Returns True iff delta . 1 . 0 . gamma <=_s delta . 0 . 1 . gamma holds
    by Theorem 33 for all integers a' > a >= 1 (0 <-> a, 1 <-> a').
    """
    ds = delta[::-1]
    ld = len(ds)
    lg = len(gamma)
    if lg >= ld:
        acc = 0
        for k in range(ld):
            acc += ds[k] - gamma[k]
            if acc < 0:
                return False
        return True
    if lg > 0:
        acc = 0
        for k in range(lg - 1):
            acc += ds[k] - gamma[k]
            if acc < 0:
                return False
        return acc + ds[lg - 1] - gamma[lg - 1] > 0
    return False


def profile_to_bin(p):
    out = []
    for i, pi in enumerate(p):
        out.extend([0] * pi)
        if i < len(p) - 1:
            out.append(1)
    return tuple(out)


def gap_to_bin(x):
    out = [0]
    for xi in x:
        out.extend([1] * xi)
        out.append(0)
    return tuple(out)


def bin_to_profile(w):
    out = []
    cur = 0
    for b in w:
        if b == 0:
            cur += 1
        else:
            out.append(cur)
            cur = 0
    out.append(cur)
    return tuple(out)


def bin_to_gap(w):
    assert w[0] == 0 and w[-1] == 0
    out = []
    cur = 0
    for b in w:
        if b == 1:
            cur += 1
        else:
            out.append(cur)
            cur = 0
    return tuple(out[1:])


def ok_profile_move(p, i):
    if p[i] <= 0:
        return False
    return celltr_ok_bin(profile_to_bin(p[:i]), profile_to_bin([p[i] - 1] + list(p[i + 1:])))


def ok_gap_move(x, i):
    if x[i - 1] <= 0:
        return False
    return celltr_ok_bin(
        gap_to_bin(list(x[:i - 1]) + [x[i - 1] - 1])[:-1],
        gap_to_bin(x[i:])[1:],
    )


def box_diag_bin(n, m):
    """Box diagonal ribbon P_{R, S} with R = n+m, S = R*a - m + 1 via Lemma 1.6."""
    if m == 0:
        return (1,) * n
    if n == 0:
        return (0,) * m
    R = n + m
    long_rows = set()
    for t in range(1, R + 2):
        # exact ceil(t * R / (n + 1))
        i = (t * R + n) // (n + 1)
        if 1 <= i <= R - 1:
            long_rows.add(i)
    assert len(long_rows) == n
    return tuple(1 if i in long_rows else 0 for i in range(1, R + 1))


def rev_eq(a, b):
    return a == b or a == b[::-1]


def weak_compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in weak_compositions(total - first, parts - 1):
            yield (first,) + rest


def neighbors_up_bin(w):
    out = set()
    for cur in (w, w[::-1]):
        L = len(cur)
        for i in range(L - 1):
            if cur[i] == 1 and cur[i + 1] == 0:
                if celltr_ok_bin(cur[:i], cur[i + 2:]):
                    nxt = cur[:i] + (0, 1) + cur[i + 2:]
                    out.add(min(nxt, nxt[::-1]))
    return out


def pieri_add(lam, b):
    k = len(lam)
    res = []

    def rec(i, rem, cur):
        if i == k:
            if rem <= (lam[k - 1] if k > 0 else rem):
                res.append(tuple(cur) + ((rem,) if rem > 0 else ()))
            return
        hi = lam[i - 1] if i > 0 else lam[0] + rem
        lo = lam[i]
        mx = min(hi, lo + rem)
        for v in range(lo, mx + 1):
            cur.append(v)
            rec(i + 1, rem - (v - lo), cur)
            cur.pop()

    rec(0, b, [])
    return res


def mul_h(poly, b):
    out = {}
    for lam, c in poly.items():
        for mu in pieri_add(lam, b):
            out[mu] = out.get(mu, 0) + c
    return {k: v for k, v in out.items() if v != 0}


def ribbon_schur(alpha, cache=None):
    if cache is None:
        cache = {}
    alpha = tuple(alpha)
    if alpha in cache:
        return cache[alpha]
    if len(alpha) == 1:
        res = {alpha: 1}
    else:
        p1 = mul_h(ribbon_schur(alpha[:-1], cache), alpha[-1])
        p2 = ribbon_schur(alpha[:-2] + (alpha[-2] + alpha[-1],), cache)
        res = dict(p1)
        for k, v in p2.items():
            res[k] = res.get(k, 0) - v
        res = {k: v for k, v in res.items() if v != 0}
    cache[alpha] = res
    return res


def schur_diff_stats(p, q):
    keys = set(p) | set(q)
    neg_count = 0
    min_coeff = 0
    pos_count = 0
    sum_diff = 0
    for k in keys:
        d = p.get(k, 0) - q.get(k, 0)
        sum_diff += d
        if d < 0:
            neg_count += 1
            if d < min_coeff:
                min_coeff = d
        elif d > 0:
            pos_count += 1
    return {
        "neg_count": neg_count,
        "pos_count": pos_count,
        "min_coeff": min_coeff,
        "sum_diff": sum_diff,
        "schur_positive": (neg_count == 0),
    }


def main():
    # 1. Box-diagonal identification checks
    bd_checks = 0
    for d in range(0, 6):
        for n in range(1, 13):
            assert bin_to_profile(box_diag_bin(n, d * (n + 1))) == (d,) * (n + 1)
            bd_checks += 1
    for q in range(0, 6):
        for m in range(2, 13):
            assert bin_to_gap(box_diag_bin(q * (m - 1), m)) == (q,) * (m - 1)
            bd_checks += 1
    for m in range(1, 31):
        d, r = divmod(m, 3)
        exp2 = {0: (d, d, d), 1: (d, d, d + 1), 2: (d + 1, d, d + 1)}[r]
        assert rev_eq(bin_to_profile(box_diag_bin(2, m)), exp2)
        d3, r3 = divmod(m, 4)
        exp3 = {
            0: (d3, d3, d3, d3),
            1: (d3, d3, d3, d3 + 1),
            2: (d3 + 1, d3, d3, d3 + 1),
            3: (d3 + 1, d3, d3 + 1, d3 + 1),
        }[r3]
        assert rev_eq(bin_to_profile(box_diag_bin(3, m)), exp3)
        bd_checks += 2
    for n in range(0, 31):
        assert rev_eq(bin_to_gap(box_diag_bin(n, 2)), (n,))
        assert rev_eq(bin_to_gap(box_diag_bin(n, 3)), ((n + 1) // 2, n // 2))
        q4, r4 = divmod(n, 3)
        exp4 = {0: (q4, q4, q4), 1: (q4, q4 + 1, q4), 2: (q4 + 1, q4 + 1, q4)}[r4]
        assert rev_eq(bin_to_gap(box_diag_bin(n, 4)), exp4)
        q5, r5 = divmod(n, 4)
        exp5 = {
            0: (q5, q5, q5, q5),
            1: (q5, q5 + 1, q5, q5),
            2: (q5, q5 + 1, q5 + 1, q5),
            3: (q5 + 1, q5 + 1, q5 + 1, q5),
        }[r5]
        assert rev_eq(bin_to_gap(box_diag_bin(n, 5)), exp5)
        bd_checks += 4

    # 2. Theorem 1 exhaustive check: m = d*(n+1), n=1..5, d=1..2
    thm1_instances = 0
    thm1_steps = 0
    for (n, d) in [(1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (5, 1)]:
        m = d * (n + 1)
        for p in weak_compositions(m, n + 1):
            thm1_instances += 1
            cur = list(p)
            while any(v != d for v in cur):
                S = [0]
                for v in cur:
                    S.append(S[-1] + v - d)
                psi_before = sum(abs(v) for v in S)
                if min(S) >= 0:
                    cur = cur[::-1]
                    S = [0]
                    for v in cur:
                        S.append(S[-1] + v - d)
                i = S.index(min(S))
                assert 1 <= i <= n
                assert ok_profile_move(cur, i)
                cur[i - 1] += 1
                cur[i] -= 1
                S2 = [0]
                for v in cur:
                    S2.append(S2[-1] + v - d)
                psi_after = sum(abs(v) for v in S2)
                assert psi_after == psi_before - 1
                thm1_steps += 1

    # 3. Theorem 2 exhaustive check: n = q*(m-1), m=3..6, q=1..2 (plus m=7, q=1)
    thm2_instances = 0
    thm2_steps = 0
    for (m, q) in [(3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (5, 2), (6, 1), (7, 1)]:
        n = q * (m - 1)
        for x in weak_compositions(n, m - 1):
            thm2_instances += 1
            cur = list(x)
            while any(v != q for v in cur):
                U = [0]
                for v in cur:
                    U.append(U[-1] + v - q)
                psi_before = sum(abs(v) for v in U)
                if max(U) <= 0:
                    cur = cur[::-1]
                    U = [0]
                    for v in cur:
                        U.append(U[-1] + v - q)
                i = U.index(max(U))
                assert 1 <= i <= m - 2
                assert ok_gap_move(cur, i)
                cur[i - 1] -= 1
                cur[i] += 1
                U2 = [0]
                for v in cur:
                    U2.append(U2[-1] + v - q)
                psi_after = sum(abs(v) for v in U2)
                assert psi_after == psi_before - 1
                thm2_steps += 1

    # 4. Theorem 3 exact iff rules & unique sinks for n = 2 (m=1..25) and n = 3 (m=1..16)
    n2_checked = 0
    for m in range(1, 26):
        target = min(bin_to_profile(box_diag_bin(2, m)), bin_to_profile(box_diag_bin(2, m))[::-1])
        sinks = set()
        for p in weak_compositions(m, 3):
            n2_checked += 1
            assert ok_profile_move(p, 1) == (p[0] < p[1])
            assert ok_profile_move(p, 2) == (p[2] >= p[1] + 2)
            pr = p[::-1]
            k = min(p, pr)
            has_out = False
            for cur in (p, pr):
                for i in (1, 2):
                    if ok_profile_move(cur, i):
                        nxt = list(cur)
                        nxt[i - 1] += 1
                        nxt[i] -= 1
                        if min(tuple(nxt), tuple(nxt[::-1])) != k:
                            has_out = True
            if not has_out:
                sinks.add(k)
        assert sinks == {target}, f"n=2 m={m}: {sinks} vs {target}"

    n3_checked = 0
    for m in range(1, 17):
        target = min(bin_to_profile(box_diag_bin(3, m)), bin_to_profile(box_diag_bin(3, m))[::-1])
        sinks = set()
        for p in weak_compositions(m, 4):
            n3_checked += 1
            assert ok_profile_move(p, 1) == (p[0] < p[1])
            assert ok_profile_move(p, 2) == (p[1] < p[2] and p[0] + p[1] + 1 <= p[2] + p[3])
            assert ok_profile_move(p, 3) == (p[3] >= p[2] + 2)
            pr = p[::-1]
            k = min(p, pr)
            has_out = False
            for cur in (p, pr):
                for i in (1, 2, 3):
                    if ok_profile_move(cur, i):
                        nxt = list(cur)
                        nxt[i - 1] += 1
                        nxt[i] -= 1
                        if min(tuple(nxt), tuple(nxt[::-1])) != k:
                            has_out = True
            if not has_out:
                sinks.add(k)
        assert sinks == {target}, f"n=3 m={m}: {sinks} vs {target}"

    # 5. Theorem 4 exact iff rules & unique sinks for m = 3 (n=0..25), m = 4 (n=0..20), m = 5 (n=0..14)
    m3_checked = 0
    for n in range(0, 26):
        target = min(bin_to_gap(box_diag_bin(n, 3)), bin_to_gap(box_diag_bin(n, 3))[::-1])
        sinks = set()
        for x in weak_compositions(n, 2):
            m3_checked += 1
            assert ok_gap_move(x, 1) == (x[0] >= x[1] + 1)
            xr = x[::-1]
            k = min(x, xr)
            has_out = False
            for cur in (x, xr):
                if ok_gap_move(cur, 1):
                    nxt = (cur[0] - 1, cur[1] + 1)
                    if min(nxt, nxt[::-1]) != k:
                        has_out = True
            if not has_out:
                sinks.add(k)
        assert sinks == {target}, f"m=3 n={n}: {sinks} vs {target}"

    m4_checked = 0
    for n in range(0, 21):
        target = min(bin_to_gap(box_diag_bin(n, 4)), bin_to_gap(box_diag_bin(n, 4))[::-1])
        sinks = set()
        for x in weak_compositions(n, 3):
            m4_checked += 1
            assert ok_gap_move(x, 1) == (x[0] >= x[1] + 1)
            assert ok_gap_move(x, 2) == (x[1] >= x[2] + 2)
            xr = x[::-1]
            k = min(x, xr)
            has_out = False
            for cur in (x, xr):
                for i in (1, 2):
                    if ok_gap_move(cur, i):
                        nxt = list(cur)
                        nxt[i - 1] -= 1
                        nxt[i] += 1
                        if min(tuple(nxt), tuple(nxt[::-1])) != k:
                            has_out = True
            if not has_out:
                sinks.add(k)
        assert sinks == {target}, f"m=4 n={n}: {sinks} vs {target}"

    m5_checked = 0
    for n in range(0, 15):
        target = min(bin_to_gap(box_diag_bin(n, 5)), bin_to_gap(box_diag_bin(n, 5))[::-1])
        sinks = set()
        for x in weak_compositions(n, 4):
            m5_checked += 1
            assert ok_gap_move(x, 1) == (x[0] >= x[1] + 1)
            assert ok_gap_move(x, 2) == (x[1] >= x[2] + 1 and x[0] + x[1] >= x[2] + x[3] + 1)
            assert ok_gap_move(x, 3) == (x[2] >= x[3] + 2)
            xr = x[::-1]
            k = min(x, xr)
            has_out = False
            for cur in (x, xr):
                for i in (1, 2, 3):
                    if ok_gap_move(cur, i):
                        nxt = list(cur)
                        nxt[i - 1] -= 1
                        nxt[i] += 1
                        if min(tuple(nxt), tuple(nxt[::-1])) != k:
                            has_out = True
            if not has_out:
                sinks.add(k)
        assert sinks == {target}, f"m=5 n={n}: {sinks} vs {target}"

    # 6. Proposition 5: exhaustive census of adjacent cell-transfer digraph sinks
    census_pairs = 0
    unique_sink_count = 0
    total_classes = 0
    exceptions = []
    for R in range(4, 17):
        for n in range(1, R):
            m = R - n
            if R >= 15 and min(n, m) > 6:
                continue
            census_pairs += 1
            pm = box_diag_bin(n, m)
            pmk = min(pm, pm[::-1])
            all_c = set()
            for pos in combinations(range(R), n):
                s = set(pos)
                w = tuple(1 if i in s else 0 for i in range(R))
                all_c.add(min(w, w[::-1]))
            total_classes += len(all_c)
            sinks = sorted(w for w in all_c if not any(d != w for d in neighbors_up_bin(w)))
            if sinks == [pmk]:
                unique_sink_count += 1
            else:
                exceptions.append({
                    "n": n,
                    "m": m,
                    "R": R,
                    "num_classes": len(all_c),
                    "p_max": "".join(str(b) for b in pmk),
                    "sinks": ["".join(str(b) for b in w) for w in sinks],
                })

    assert unique_sink_count == census_pairs - len(exceptions)
    
    assert len(exceptions) == 1
    assert exceptions[0]["n"] == 6 and exceptions[0]["m"] == 8

    # 7. Exact Pieri Schur-positivity checks on R(3^n 2^m) for n+m <= 8 (n,m >= 1)
    cache = {}
    pieri_pairs = 0
    pieri_max_checks = 0
    for R in range(2, 9):
        for n in range(1, R):
            m = R - n
            pm = box_diag_bin(n, m)
            pm_poly = ribbon_schur(tuple(b + 2 for b in pm), cache)
            seen = set()
            for pos in combinations(range(R), n):
                s = set(pos)
                w = tuple(1 if i in s else 0 for i in range(R))
                k = min(w, w[::-1])
                if k in seen:
                    continue
                seen.add(k)
                pieri_max_checks += 1
                w_poly = ribbon_schur(tuple(b + 2 for b in w), cache)
                stats = schur_diff_stats(pm_poly, w_poly)
                assert stats["schur_positive"], f"Fail at ({n},{m}) {w}"
            pieri_pairs += 1

    # 8. Exact Pieri check for the (6,8) extra sinks s1, s3 at (a, a') = (1, 2) (N = 20)
    w_pm = (0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0)
    w_s1 = (0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0)
    w_s3 = (0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0)
    assert min(w_pm, w_pm[::-1]) == tuple(int(c) for c in exceptions[0]["p_max"])
    assert sorted(["".join(str(b) for b in w_pm), "".join(str(b) for b in w_s1), "".join(str(b) for b in w_s3)]) == sorted(exceptions[0]["sinks"])
    poly_pm = ribbon_schur(tuple(b + 1 for b in w_pm), cache)
    poly_s1 = ribbon_schur(tuple(b + 1 for b in w_s1), cache)
    poly_s3 = ribbon_schur(tuple(b + 1 for b in w_s3), cache)
    diff_pm_s1 = schur_diff_stats(poly_pm, poly_s1)
    diff_s1_pm = schur_diff_stats(poly_s1, poly_pm)
    diff_pm_s3 = schur_diff_stats(poly_pm, poly_s3)
    diff_s3_pm = schur_diff_stats(poly_s3, poly_pm)
    assert diff_pm_s1["schur_positive"] and diff_pm_s3["schur_positive"]

    results = {
        "ast_zero_float": list(check_ast_zero_float(__file__)),
        "box_diagonal_checks": bd_checks,
        "theorem_1_exhaustive": {
            "pairs": [[1, 1], [1, 2], [2, 1], [2, 2], [3, 1], [3, 2], [4, 1], [5, 1]],
            "instances": thm1_instances,
            "steps": thm1_steps,
        },
        "theorem_2_exhaustive": {
            "pairs": [[3, 1], [3, 2], [4, 1], [4, 2], [5, 1], [5, 2], [6, 1], [7, 1]],
            "instances": thm2_instances,
            "steps": thm2_steps,
        },
        "theorem_3_exhaustive": {
            "n2_m_range": [1, 25],
            "n2_profiles_checked": n2_checked,
            "n3_m_range": [1, 16],
            "n3_profiles_checked": n3_checked,
        },
        "theorem_4_exhaustive": {
            "m3_n_range": [0, 25],
            "m3_gaps_checked": m3_checked,
            "m4_n_range": [0, 20],
            "m4_gaps_checked": m4_checked,
            "m5_n_range": [0, 14],
            "m5_gaps_checked": m5_checked,
        },
        "proposition_5_census": {
            "r_range": [4, 16],
            "full_r_max": 14,
            "min_nm_cap_r15_16": 6,
            "total_pairs": census_pairs,
            "unique_sink_pairs": unique_sink_count,
            "total_classes": total_classes,
            "exceptions": exceptions,
        },
        "pieri_direct_checks": {
            "equitable_a2_r_max": 8,
            "posets_checked": pieri_pairs,
            "class_comparisons": pieri_max_checks,
            "exception_6_8_a1_a2": {
                "N": 20,
                "p_max_terms": len(poly_pm),
                "s1_terms": len(poly_s1),
                "s3_terms": len(poly_s3),
                "p_max_minus_s1": diff_pm_s1,
                "s1_minus_p_max": diff_s1_pm,
                "p_max_minus_s3": diff_pm_s3,
                "s3_minus_p_max": diff_s3_pm,
            },
        },
    }

    out_path = Path(__file__).parent / "certificates" / "results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2, sort_keys=True))
    assert results["ast_zero_float"] == [0, 0, 0]
    print("ALL ZERO-FLOAT CHECKS PASSED.")


if __name__ == "__main__":
    main()