#!/usr/bin/env python3
"""Verify verbatim parity between paper/main.tex tables, certificates/results.json, and Lean AuditAxioms output."""
import argparse
import json
import re
import sys
from pathlib import Path

AXIOM_MAP = {
    "propext": "p",
    "Classical.choice": "C",
    "Quot.sound": "Q",
}


def parse_census_table(tex: str) -> list[tuple[str, str, str]]:
    m = re.search(r"\\label\{tab:census\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m, "Could not find tab:census"
    rows = []
    for line in m.group(1).splitlines():
        line = line.strip()
        if not line or line.startswith("%"):
            continue
        line = line.rstrip("\\").strip()
        parts = [p.strip() for p in re.split(r"(?<!\\)&", line)]
        assert len(parts) == 3, f"Expected 3 columns in tab:census row, got {parts}"
        rows.append((parts[0], parts[1], parts[2]))
    return rows


def parse_lean_table(tex: str) -> list[tuple[str, str]]:
    m = re.search(r"\\label\{tab:lean\}.*?\\endfoot(.*?)\\end\{longtable\}", tex, re.S)
    assert m, "Could not find tab:lean"
    rows = []
    for line in m.group(1).splitlines():
        line = line.strip()
        if not line or line.startswith("%"):
            continue
        line = re.sub(r"\\\\\s*$", "", line).strip()
        parts = [p.strip() for p in re.split(r"(?<!\\)&", line)]
        assert len(parts) == 3, f"Expected 3 columns in tab:lean row, got {parts}"
        decl = re.sub(r"\\texttt\{([^}]*)\}", r"\1", parts[0]).replace(r"\_", "_")
        ax = re.sub(r"\\texttt\{([^}]*)\}", r"\1", parts[2]).strip()
        rows.append((decl, ax))
    return rows


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--tex", default="paper/main.tex")
    ap.add_argument("--results", default="certificates/results.json")
    ap.add_argument("--axioms-log", default=None)
    args = ap.parse_args()

    tex = Path(args.tex).read_text(encoding="utf-8")
    res = json.loads(Path(args.results).read_text(encoding="utf-8"))

    # 1. Check no stray double/en/em dashes in paper/main.tex
    dashes = re.findall(r"--|\u2014|\u2013", tex)
    assert not dashes, f"Forbidden dashes found in {args.tex}: {dashes[:10]}"
    assert tex.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"
    assert "Lluis Eriksson" in tex, "Author name missing"
    assert "Lluís" not in tex, "Author name must not contain tilde/accent"

    # 2. Check tab:census real cells against certificates/results.json
    crows = parse_census_table(tex)
    assert len(crows) == 11, f"Expected 11 rows in tab:census, got {len(crows)}"
    expected = [
        res["box_diagonal_checks"],
        res["theorem_1_exhaustive"]["steps"],
        res["theorem_2_exhaustive"]["steps"],
        res["theorem_3_exhaustive"]["n2_profiles_checked"],
        res["theorem_3_exhaustive"]["n3_profiles_checked"],
        res["theorem_4_exhaustive"]["m3_gaps_checked"],
        res["theorem_4_exhaustive"]["m4_gaps_checked"],
        res["theorem_4_exhaustive"]["m5_gaps_checked"],
        res["proposition_5_census"]["total_pairs"],
        res["proposition_5_census"]["total_classes"],
        res["pieri_direct_checks"]["class_comparisons"],
    ]
    for (label, count_cell, ver_cell), exp in zip(crows, expected):
        assert int(count_cell) == exp, f"Mismatch in {label}: tex={count_cell} vs json={exp}"
        if "census pairs" in label:
            assert int(ver_cell.split()[0]) == res["proposition_5_census"]["unique_sink_pairs"]
        else:
            assert int(ver_cell) == exp, f"Verified mismatch in {label}: tex={ver_cell} vs json={exp}"

    # Check (6,8) inline Pieri figures verbatim
    exc = res["proposition_5_census"]["exceptions"][0]
    p68 = res["pieri_direct_checks"]["exception_6_8_a1_a2"]
    for tok in [
        exc["p_max"],
        exc["sinks"][1],
        exc["sinks"][2],
        str(p68["p_max_terms"]),
        str(p68["s1_terms"]),
        str(p68["s3_terms"]),
        str(p68["p_max_minus_s1"]["pos_count"]),
        str(p68["p_max_minus_s1"]["sum_diff"]),
        str(p68["s1_minus_p_max"]["min_coeff"]),
        str(p68["p_max_minus_s3"]["pos_count"]),
        str(p68["p_max_minus_s3"]["sum_diff"]),
        str(p68["s3_minus_p_max"]["min_coeff"]),
    ]:
        assert tok in tex, f"Missing exact figure {tok!r} in {args.tex}"

    # 3. Check tab:lean real cells against AuditAxioms output (if supplied)
    lrows = parse_lean_table(tex)
    assert len(lrows) == 45, f"Expected 45 rows in tab:lean, got {len(lrows)}"
    audit_src = Path("lean/AuditAxioms.lean").read_text(encoding="utf-8")
    audit_decls = re.findall(r"#print axioms EquitableRibbons\.(\w+)", audit_src)
    assert [d for d, _ in lrows] == audit_decls, "tab:lean declarations differ from AuditAxioms.lean"

    if args.axioms_log:
        log = Path(args.axioms_log).read_text(encoding="utf-8")
        assert "sorryAx" not in log, "sorryAx found in Lean audit log!"
        blocks = re.findall(r"'EquitableRibbons\.(\w+)' depends on axioms: \[([^\]]*)\]", log)
        assert len(blocks) == 45, f"Expected 45 axiom blocks, got {len(blocks)}"
        allowed = set(AXIOM_MAP.keys())
        for (decl_log, ax_str), (decl_tex, ax_tex) in zip(blocks, lrows):
            assert decl_log == decl_tex, f"Order mismatch: {decl_log} vs {decl_tex}"
            axs = [a.strip() for a in ax_str.split(",") if a.strip()]
            assert set(axs) <= allowed, f"Disallowed axiom in {decl_log}: {axs}"
            abbr = ", ".join(AXIOM_MAP[a] for a in axs)
            assert abbr == ax_tex, f"Axiom mismatch for {decl_log}: tex={ax_tex!r} vs log={abbr!r}"

    print(f"TEX PARITY PASSED: {len(crows)} census rows, {len(lrows)} Lean declarations, 0 dashes.")
    return 0


if __name__ == "__main__":
    sys.exit(main())