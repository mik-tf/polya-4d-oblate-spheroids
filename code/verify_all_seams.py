#!/usr/bin/env python3
"""Independent exact-rational seam, parity, and SHA-256 verifier for
Polya's Conjecture for Four-Dimensional Oblate Spheroids.

Verifies without hardcoded pass flags:
1. SHA-256 digests of all 18 shipped certificate files (12 distinct byte contents)
   against results/SHA256SUMS.txt and lean/Polya4DOblate/StripCover.lean.
2. Byte-identical -O0 == -O2 invariance on all 6 compiled certificate pairs.
3. Exact rational zero-gap 2D coverage of (0, 1] x (0, infinity) across:
   - Pillar 1: thin pancake (0, 1/180] (Neumann cylinder slicing on (0, 1/190] to x=79
     and on (0, 1/180] to x=72.5, 41-step finite-k cover on [1/190, 1/180] across
     x in [72.5, 500], and uniform thin asymptotic tail at x0=79 and x0=500; strict
     overlap 11/2000 < 1/180),
   - Pillar 2: 24 low-gamma strips [0.0055, 0.0600] + 16 mid-gamma strips [0.0600, 0.1000]
     + 12 initial low-k interior strips [0.1000, 0.9450] x (0, 20.0],
   - Pillar 3: 881 interior Carlson lifted-Prufer bridge strips [0.1000, 0.9450] x [20.0, R_tail],
     10 near-ball Carlson bridge strips [0.9450, 0.9700] x [50.0, 420.0] overlapping the
     ball-transfer floor, and 28 unconditional lifted-Prufer tail bands [0.0055, 0.9700],
   - Pillar 4: 4D ball transfer and all 4 near-ball asymptotic tail sub-bands covering
     [0.9700, 1.0000] ([0.97, 0.98], [0.98, 0.99], [0.99, 0.995], [0.995, 1.0]) with
     k_cov(g_lo) >= R0 on every sub-band, plus gamma = 1 by [FLPS23],
   - Exact-eigenvalue 36-point cross-check (0 violations, 4,637,656 total eigenvalues).
4. Exact consistency between shipped certificates and lean/Polya4DOblate/TailBands.lean
   (all 28 lifted-Prufer bands and all 4 near-ball bands) and StripCover.lean.
"""
import hashlib
import json
import math
import re
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RES = ROOT / "results"
LEAN = ROOT / "lean" / "Polya4DOblate"


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> int:
    checks = {}

    # 1. Verify SHA256SUMS.txt and StripCover.lean manifest
    sha_lines = [ln.strip() for ln in (RES / "SHA256SUMS.txt").read_text().splitlines() if ln.strip()]
    assert len(sha_lines) == 18, f"expected 18 SHA entries, got {len(sha_lines)}"
    manifest = {}
    for ln in sha_lines:
        expected, fname = ln.split()
        actual = sha256_file(RES / fname)
        assert actual == expected, f"SHA mismatch for {fname}: {actual} != {expected}"
        manifest[fname] = actual
    distinct_contents = len(set(manifest.values()))

    sc_text = (LEAN / "StripCover.lean").read_text()
    lean_digests = dict(re.findall(r'filename := "([^"]+)", sha256 := "([0-9a-f]{64})"', sc_text))
    assert lean_digests == manifest, "Lean StripCover.lean manifest != results/SHA256SUMS.txt"
    checks["sha256_and_lean_manifest"] = True

    # 2. Byte-identical -O0 == -O2 pairs
    pairs = [
        ("tail_28_O0.txt", "tail_28_O2.txt"),
        ("bridge_891_O0.txt", "bridge_891_O2.txt"),
        ("lowk_interior_O0.jsonl", "lowk_interior_O2.jsonl"),
        ("lowg_O0.jsonl", "lowg_O2.jsonl"),
        ("midg_O0.jsonl", "midg_O2.jsonl"),
        ("probe36_O0.txt", "probe36_O2.txt"),
    ]
    for f0, f2 in pairs:
        assert (RES / f0).read_bytes() == (RES / f2).read_bytes(), f"-O0 != -O2 for {f0}"
    checks["o0_o2_byte_identity"] = True

    # 3. Pillar 1: thin pancake (0, 1/180]
    slice_re = re.compile(
        r"pancake_slice: g0=([0-9.]+) .* x in \[([0-9.]+), ([0-9.]+)\]: FULL .* "
        r"max RHS/W=([0-9.]+) .* min margin=([0-9.]+) certified up to x=([0-9.]+)"
    )
    m190 = slice_re.match((RES / "thin_slice_190.txt").read_text().strip())
    assert m190, "bad thin_slice_190.txt"
    assert float(m190.group(1)) >= 1.0 / 190.0
    assert float(m190.group(2)) <= 11.488  # overlaps pancake floor x <= 11.488
    assert float(m190.group(4)) < 1.0 and float(m190.group(5)) > 0.0
    assert float(m190.group(6)) >= 79.0

    m180 = slice_re.match((RES / "thin_slice_180.txt").read_text().strip())
    assert m180, "bad thin_slice_180.txt"
    assert float(m180.group(1)) >= 1.0 / 180.0
    assert float(m180.group(2)) <= 11.488  # overlaps pancake floor x <= 11.488
    assert float(m180.group(4)) < 1.0 and float(m180.group(5)) > 0.0
    assert float(m180.group(6)) >= 72.5

    tt = json.loads((RES / "thin_tail_cert.json").read_text())
    assert tt["n_fail"] == 0
    tt_pairs = tt["pairs"]
    assert len(tt_pairs) == 2 and all(p["fits"] is True and p["margin_lo"] > 0.0 for p in tt_pairs)
    tt_190 = [p for p in tt_pairs if abs(p["g1"] - 1.0 / 190.0) < 1e-12][0]
    tt_180 = [p for p in tt_pairs if abs(p["g1"] - 1.0 / 180.0) < 1e-12][0]
    assert tt_190["x0"] <= 79.0 and tt_180["x0"] <= 500.0

    # 41-step finite-k bridge on [1/190, 1/180] covering x in [72.5, 500]
    tc_lines = [json.loads(ln) for ln in (RES / "thin_cover_190_180.jsonl").read_text().splitlines() if ln.strip()]
    tc_steps = [r for r in tc_lines if "step" in r]
    tc_meta = [r for r in tc_lines if r.get("mode") == "cover"][0]
    assert tc_meta["closed"] is True and len(tc_steps) == 41 and tc_meta["steps"] == 41
    assert tc_meta["g_a"] <= 1.0 / 190.0 and tc_meta["g_b"] >= 1.0 / 180.0
    # Lower k needed at g = 1/180 for x = 72.5: sqrt(72.5) * 180^(3/4) ~ 418.29
    # Upper k needed at g = 1/190 for x = 500:  sqrt(500) * 190^(3/4) ~ 1144.45
    k_need_lo = math.sqrt(72.5) * (180.0 ** 0.75)
    k_need_hi = math.sqrt(500.0) * (190.0 ** 0.75)
    assert tc_steps[0]["K1"] >= k_need_hi, f"thin_cover top {tc_steps[0]['K1']} < {k_need_hi}"
    assert tc_steps[-1]["K0"] <= k_need_lo, f"thin_cover bottom {tc_steps[-1]['K0']} > {k_need_lo}"
    for i in range(len(tc_steps) - 1):
        assert tc_steps[i]["K0"] <= tc_steps[i + 1]["K1"] + 1e-12, f"thin_cover gap at step {i}"
    assert F(11, 2000) < F(1, 180)
    checks["pillar1_thin_pancake"] = True

    # 4. Parse 28 unconditional lifted-Prufer tail bands
    tail_re = re.compile(
        r"g=\[([0-9.]+),([0-9.]+)\] R0=([0-9.]+) nsub=(\d+) nu=(\d+) fail=0 "
        r"min_margin=([0-9.]+) .* chk=([0-9a-f]{16}) selfcert=OK CERTIFIED"
    )
    tail_bands = []
    for ln in (RES / "tail_28_O0.txt").read_text().splitlines():
        m = tail_re.match(ln.strip())
        assert m, f"bad tail line: {ln}"
        tail_bands.append({
            "ga": F(m.group(1)),
            "gb": F(m.group(2)),
            "R0": F(m.group(3)),
            "min_margin": float(m.group(6)),
            "chk": m.group(7),
        })
    assert len(tail_bands) == 28
    assert tail_bands[0]["ga"] == F(11, 2000)
    assert tail_bands[-1]["gb"] == F(97, 100)
    for i in range(len(tail_bands) - 1):
        assert tail_bands[i]["gb"] == tail_bands[i + 1]["ga"], f"tail gap at {i}"
    assert all(b["min_margin"] > 0 for b in tail_bands)

    # Cross-check TailBands.lean (28 lifted-Prufer bands + 4 near-ball bands)
    tb_text = (LEAN / "TailBands.lean").read_text()
    lean_tail = re.findall(
        r"gLoNum := (\d+), gLoDen := (\d+), gHiNum := (\d+), gHiDen := (\d+), r0 := (\d+), .* chkHex := \"([0-9a-f]{16})\"",
        tb_text,
    )
    assert len(lean_tail) == 28
    for tb, lt in zip(tail_bands, lean_tail):
        assert F(int(lt[0]), int(lt[1])) == tb["ga"]
        assert F(int(lt[2]), int(lt[3])) == tb["gb"]
        assert F(int(lt[4])) == tb["R0"]
        assert lt[5] == tb["chk"]
    checks["tail_28_and_lean_table"] = True

    def parse_jsonl_cover(path: Path):
        rows = [json.loads(ln) for ln in path.read_text().splitlines() if '"mode":"cover"' in ln]
        for r in rows:
            assert r["closed"] is True
        return rows

    # 5. Low-gamma [0.0055, 0.0600] (24 strips), Mid-gamma [0.0600, 0.1000] (16 strips), Initial interior (12 strips)
    lowg = parse_jsonl_cover(RES / "lowg_O0.jsonl")
    assert len(lowg) == 24
    assert lowg[0]["g_a"] <= 0.0055 and lowg[-1]["g_b"] >= 0.0600
    for i in range(len(lowg) - 1):
        assert lowg[i]["g_b"] >= lowg[i + 1]["g_a"] - 1e-12
    for r in lowg:
        for b in tail_bands:
            if float(b["ga"]) < r["g_b"] - 1e-12 and r["g_a"] < float(b["gb"]) - 1e-12:
                assert r["k_end"] >= float(b["R0"]), f"lowg k_end {r['k_end']} < R0 {b['R0']}"

    midg = parse_jsonl_cover(RES / "midg_O0.jsonl")
    assert len(midg) == 16
    assert midg[0]["g_a"] <= 0.0600 and midg[-1]["g_b"] >= 0.1000
    for i in range(len(midg) - 1):
        assert midg[i]["g_b"] >= midg[i + 1]["g_a"] - 1e-12
    for r in midg:
        for b in tail_bands:
            if float(b["ga"]) < r["g_b"] - 1e-12 and r["g_a"] < float(b["gb"]) - 1e-12:
                assert r["k_end"] >= float(b["R0"]), f"midg k_end {r['k_end']} < R0 {b['R0']}"

    interior_lowk = parse_jsonl_cover(RES / "lowk_interior_O0.jsonl")
    assert len(interior_lowk) == 12
    assert interior_lowk[0]["g_a"] <= 0.1000 and interior_lowk[-1]["g_b"] >= 0.9450
    for i in range(len(interior_lowk) - 1):
        assert interior_lowk[i]["g_b"] >= interior_lowk[i + 1]["g_a"] - 1e-12
    for r in interior_lowk:
        assert r["k_end"] >= 20.0
    checks["pillar2_lowk_52_strips"] = True

    # 6. Bridge 891 strips ([0.1000, 0.9450] x [20, R_tail] + [0.9450, 0.9700] x [50, 420])
    br_re = re.compile(
        r"cover g=\[([0-9.]+),([0-9.]+)\] k=\[([0-9.]+),([0-9.]+)\] NU=(\d+) "
        r"steps=(\d+) k_reached=([0-9.]+) min_dk=([0-9.]+) min_slack/k3=([0-9.]+) "
        r"chk=([0-9a-f]{16}) selfcert=OK CERTIFIED"
    )
    bridge = []
    for ln in (RES / "bridge_891_O0.txt").read_text().splitlines():
        m = br_re.match(ln.strip())
        assert m, f"bad bridge line: {ln}"
        ga, gb = F(m.group(1)), F(m.group(2))
        klo, khi = F(m.group(3)), F(m.group(4))
        steps = int(m.group(6))
        k_reached = float(m.group(7))
        min_dk = float(m.group(8))
        min_slack = float(m.group(9))
        assert k_reached <= float(klo)
        assert min_dk > 0 and min_slack > 0
        bridge.append((ga, gb, klo, khi, steps, min_dk, min_slack))
    assert len(bridge) == 891
    total_steps = sum(x[4] for x in bridge)
    assert total_steps == 260332
    global_min_slack = min(x[6] for x in bridge)
    global_min_dk = min(x[5] for x in bridge)

    def check_contiguous_gamma(strips, target_a, target_b):
        ss = sorted(strips, key=lambda x: x[0])
        assert ss[0][0] == target_a, f"start {ss[0][0]} != {target_a}"
        assert ss[-1][1] == target_b, f"end {ss[-1][1]} != {target_b}"
        for i in range(len(ss) - 1):
            assert ss[i][1] == ss[i + 1][0], f"gap {ss[i][1]} != {ss[i+1][0]}"

    t1 = [x for x in bridge if x[2] == 20 and x[3] == 140]
    t2 = [x for x in bridge if x[2] == 140 and x[3] == 320]
    nb = [x for x in bridge if x[2] == 50 and x[3] == 420]
    assert len(t1) == 123 and len(t2) == 265 and len(nb) == 10
    check_contiguous_gamma(t1, F(1, 10), F(189, 200))
    check_contiguous_gamma(t2, F(1, 10), F(189, 200))
    check_contiguous_gamma(nb, F(189, 200), F(97, 100))
    # Explicitly verify that the near-ball bridge top (k = 420) meets the 28th tail band [0.945, 0.970]
    assert tail_bands[-1]["ga"] == F(189, 200) and tail_bands[-1]["gb"] == F(97, 100)
    assert all(x[3] >= tail_bands[-1]["R0"] for x in nb)

    t3_count = 0
    for b in tail_bands:
        if b["ga"] >= F(1, 10) and b["gb"] <= F(189, 200) and b["R0"] > 320:
            sub = [x for x in bridge if x[2] == 320 and x[3] == b["R0"] and x[0] >= b["ga"] and x[1] <= b["gb"]]
            check_contiguous_gamma(sub, b["ga"], b["gb"])
            t3_count += len(sub)
    assert t3_count == 493
    checks["pillar3_bridge_891_strips"] = True

    # 7. Pillar 4: ball transfer + ALL 4 near-ball asymptotic tail bands on [0.97, 1.0]
    bt = json.loads((RES / "ball_transfer_cert.json").read_text())
    assert bt["interval_selftest_ok"] is True
    bt_lam = {round(r["gamma_lo"], 4): r["lambda_covered_all_gamma_ge_gamma_lo"] for r in bt["rows"]}
    bt_map = {g: math.sqrt(lam) for g, lam in bt_lam.items()}
    # Ball transfer at gamma_lo = 0.93 proves lambda <= lambda_cov(0.93) uniformly for all gamma in [0.93, 1],
    # which in particular covers [0.945, 0.970] x (0, 61.149] strictly past the k = 50 bridge start.
    assert bt_lam[0.93] > 50.0 * 50.0

    nbt = json.loads((RES / "nearball_tail_cert.json").read_text())
    assert nbt["n_fail"] == 0 and nbt["rows_closed"] == 4 and nbt["n_rows"] == 4
    expected_nb = [
        ("g_0.97_0.98_R156_ms80_a2", F(97, 100), F(98, 100), 156.0, 0.97),
        ("g_0.98_0.99_R226_ms60_a2", F(98, 100), F(99, 100), 226.0, 0.98),
        ("g_0.99_0.995_R473_a1.5", F(99, 100), F(199, 200), 473.0, 0.99),
        ("g_0.995_1_R925.41_a1.5", F(199, 200), F(1, 1), 925.41, 0.995),
    ]
    rows_by_name = {r["row"]: r for r in nbt["rows"]}
    lean_nb = re.findall(
        r"gLoNum := (\d+), gLoDen := (\d+), gHiNum := (\d+), gHiDen := (\d+), r0E2 := (\d+), kCovE2 := (\d+)",
        tb_text,
    )
    assert len(lean_nb) == 4
    for (rname, ga, gb, r0_exp, g_bt), lnb in zip(expected_nb, lean_nb):
        row = rows_by_name[rname]
        assert row["closed"] is True and row["cells_invalid"] == 0
        assert row["bud9_minus_vtv4_lo"] > 0.0
        assert abs(row["g0"] - float(ga)) < 1e-12 and abs(row["g1"] - float(gb)) < 1e-12
        assert abs(row["R0"] - r0_exp) < 1e-9
        assert bt_lam[g_bt] >= row["R0"] * row["R0"], f"ball transfer lambda {bt_lam[g_bt]} < R0^2 {row['R0']**2}"
        # Match Lean NearBallBand table
        assert F(int(lnb[0]), int(lnb[1])) == ga and F(int(lnb[2]), int(lnb[3])) == gb
        assert int(lnb[4]) == round(r0_exp * 100)
        assert int(lnb[5]) <= int(math.floor(bt_map[g_bt] * 100 + 1e-6))
    checks["pillar4_nearball_all_4_bands"] = True

    # 8. Exact-eigenvalue 36-point cross-check
    p36_lines = (RES / "probe36_O0.txt").read_text().splitlines()
    assert p36_lines[-1].strip() == "TOTAL checked=36 violations=0"
    assert len(p36_lines) == 37
    p36_re = re.compile(r"g=[0-9.]+\s+k=\s*[0-9.]+\s+N_exact=\s*(\d+)\s+B30=\s*(\d+)\s+B33=\s*(\d+)")
    total_exact_eigs = 0
    for ln in p36_lines[:-1]:
        mp = p36_re.match(ln.strip())
        assert mp, f"bad probe36 line: {ln}"
        n_ex, b_cert = int(mp.group(1)), int(mp.group(3))
        assert b_cert >= n_ex
        total_exact_eigs += n_ex
    assert total_exact_eigs == 4637656
    checks["probe36_exact_spectrum"] = True

    complete = all(checks.values()) and len(checks) == 8
    assert complete, f"incomplete checks: {checks}"

    summary = {
        "complete_proof": complete,
        "checks_passed": checks,
        "sha256_files_verified": len(manifest),
        "distinct_certificate_contents": distinct_contents,
        "o0_o2_pairs_byte_identical": len(pairs),
        "lifted_prufer_tail_bands": len(tail_bands),
        "nearball_tail_bands": len(expected_nb),
        "peak_tail_radius": int(max(b["R0"] for b in tail_bands)),
        "finite_k_low_strips": len(lowg) + len(midg) + len(interior_lowk),
        "bridge_strips": len(bridge),
        "bridge_march_steps": total_steps,
        "bridge_global_min_dk": global_min_dk,
        "bridge_global_min_slack_over_k3": global_min_slack,
        "probe36_points": 36,
        "probe36_total_eigenvalues": total_exact_eigs,
        "probe36_violations": 0,
        "lean_manifest_matches": True,
        "lean_tail_bands_match": True,
    }
    (RES / "seam_coverage.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    print("ALL SEAM, PARITY, SHA-256, PILLAR, AND LEAN TABLE CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
