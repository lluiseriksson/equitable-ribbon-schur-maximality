"""High-precision (50-dps) mpmath numerical cross-check.

Note: mpmath arithmetic provides an independent high-precision numerical
cross-check of the exact integer computations in verify_zero_float.py; it does
NOT by itself prove exactness of any theorem.
"""

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50


def hook_dim_log(lam):
    """Return f^lambda (number of SYT of shape lam) via exact integer hook product."""
    n = sum(lam)
    num = mp.factorial(n)
    den = mp.mpf(1)
    for r, row_len in enumerate(lam):
        for c in range(row_len):
            below = sum(1 for r2 in range(r + 1, len(lam)) if lam[r2] > c)
            hook = (row_len - c) + below
            den *= hook
    return num / den


def syt_descent_count_approx(alpha):
    """Compute sum_lam c_{alpha, lam} * f^lam using exact Pieri expansion from verify_zero_float."""
    import verify_zero_float as vzf
    poly = vzf.ribbon_schur(alpha)
    total = mp.mpf(0)
    for lam, c in poly.items():
        total += mp.mpf(c) * hook_dim_log(lam)
    return total


def main():
    res = json.loads((Path(__file__).parent / "certificates" / "results.json").read_text(encoding="utf-8"))
    # 1. Cross-check box-diagonal real ceiling formula ceil(t*R/(n+1)) at 50 dps
    bd_max_err = mp.mpf(0)
    bd_count = 0
    for R in range(4, 17):
        for n in range(1, R):
            m = R - n
            eps = mp.mpf(m - 1) / mp.mpf(R)
            one_minus_eps = mp.mpf(1) - eps
            long_fp = set()
            for t in range(1, R + 2):
                raw = mp.mpf(t) / one_minus_eps
                exact_q = (t * R + n) // (n + 1)
                if abs(raw - mp.nint(raw)) < mp.mpf('1e-40'):
                    val = mp.nint(raw)
                else:
                    val = mp.ceil(raw)
                iv = int(val)
                assert iv == exact_q
                if 1 <= iv <= R - 1:
                    long_fp.add(iv)
                bd_max_err = max(bd_max_err, abs(raw - mp.mpf(t * R) / mp.mpf(n + 1)))
            import verify_zero_float as vzf
            exact = {i + 1 for i, b in enumerate(vzf.box_diag_bin(n, m)) if b == 1}
            assert long_fp == exact, f"50-dps mismatch at ({n},{m})"
            bd_count += 1

    # 2. Cross-check hook-length total SYT count of r_alpha for (6,8) at (a,a')=(1,2) (N=20)
    # Note: sum_lam c_{alpha, lam} * f^lam = # of SYT of ribbon shape alpha!
    # Also cross-check via macmahon / binomial identity for smaller N <= 10!
    import verify_zero_float as vzf
    syt_checks = []
    for alpha in [(2, 3, 2, 3, 2), (3, 2, 2, 3, 2), (2, 2, 3, 3, 2)]:
        N = sum(alpha)
        # sum_{S subseteq Des(alpha)} (-1)^{|Des|-|S|} * N! / prod(comp(S)!)
        des = []
        acc = 0
        for part in alpha[:-1]:
            acc += part
            des.append(acc)
        alt = mp.mpf(0)
        for mask in range(1 << len(des)):
            sub = [des[j] for j in range(len(des)) if (mask >> j) & 1]
            pts = [0] + sub + [N]
            denom = mp.mpf(1)
            for j in range(len(pts) - 1):
                denom *= mp.factorial(pts[j + 1] - pts[j])
            sign = -1 if ((len(des) - len(sub)) % 2 == 1) else 1
            alt += sign * (mp.factorial(N) / denom)
        via_schur = syt_descent_count_approx(alpha)
        rel_err = abs(via_schur - alt) / abs(alt)
        assert rel_err < mp.mpf("1e-45"), f"SYT mismatch {alpha}: {rel_err}"
        syt_checks.append({"alpha": list(alpha), "syt_count_approx": int(mp.nint(via_schur)), "rel_err": mp.nstr(rel_err, 6)})

    # 3. Cross-check (6,8) extra sinks s1, s3 at N=20 against exact descent inclusion-exclusion!
    # Note 1 << 13 = 8192 subsets, super fast at 50 dps!
    w_pm = (0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0)
    w_s1 = (0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0)
    w_s3 = (0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0)
    exc_checks = {}
    for name, w in [("p_max", w_pm), ("s1", w_s1), ("s3", w_s3)]:
        alpha = tuple(b + 1 for b in w)
        N = sum(alpha)
        des = []
        acc = 0
        for part in alpha[:-1]:
            acc += part
            des.append(acc)
        alt = mp.mpf(0)
        for mask in range(1 << len(des)):
            sub = [des[j] for j in range(len(des)) if (mask >> j) & 1]
            pts = [0] + sub + [N]
            denom = mp.mpf(1)
            for j in range(len(pts) - 1):
                denom *= mp.factorial(pts[j + 1] - pts[j])
            sign = -1 if ((len(des) - len(sub)) % 2 == 1) else 1
            alt += sign * (mp.factorial(N) / denom)
        via_schur = syt_descent_count_approx(alpha)
        rel_err = abs(via_schur - alt) / abs(alt)
        assert rel_err < mp.mpf("1e-45"), f"N=20 SYT mismatch {name}: {rel_err}"
        exc_checks[name] = {"syt_count": int(mp.nint(via_schur)), "rel_err": mp.nstr(rel_err, 6)}

    out = {
        "dps": 50,
        "box_diagonal_fp_checks": bd_count,
        "box_diagonal_max_err": mp.nstr(bd_max_err, 6),
        "syt_hook_crosschecks": syt_checks,
        "exception_6_8_syt_crosschecks": exc_checks,
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    assert res["ast_zero_float"] == [0, 0, 0]
    print("HIGH-PRECISION NUMERICAL CROSS-CHECK PASSED (50 dps).")


if __name__ == "__main__":
    main()