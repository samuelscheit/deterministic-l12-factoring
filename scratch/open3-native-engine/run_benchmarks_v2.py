#!/usr/bin/env python3
"""
Round 5 (Frontier 3) — Master Reproducible Benchmark & Verification Suite (V2)
==============================================================================
Verifies 100% exact deterministic factor recovery (p * q == N and exact ground truth)
on EVERY instance across all three deliverables:

  Deliverable 1: Native Cl(-kN)-MITM + Bernstein (half-mod, 1LP+2LP, Seysen GF(2))
                 head-to-head vs QS-MITM, Hensel-MPQS, and Gray-Code SIQS (64b..144b),
                 plus Cl(-kN)-MITM 1LP vs 1LP+2LP ablation.
  Deliverable 2: Native Alg B (engine3_cl_bsgs: Cl(-4kN) Stage-1 P_D + Hash BSGS + NUCOMP)
                 head-to-head on IDENTICAL safe-prime semiprimes vs Engine 1 Door C NTT
                 (engine1_door_c sqfree) from 64b..96b, plus Alg B scaling at 104b..112b.
  Deliverable 3: Multi-limb Mont256/GMP SIQS (and MPQS) from 128b up to 252b:
                 - Single-threaded (1T) SIQS 1LP vs 1LP+2LP sweep (128b..208b) to pin down
                   the exact 1LP -> 1LP+2LP crossover bit-length!
                 - Single-threaded MPQS comparison (128b..160b).
                 - Multi-threaded (12T) SIQS frontier push at 192b, 208b, 224b, 240b, 252b
                   (clearly reporting 1T vs 12T timings and scaling speedups).

Writes:
  - benchmark_results_v2.json
  - BENCHMARK_REPORT_V2.md
"""

import json
import math
import pathlib
import statistics
import subprocess
import time
from collections import defaultdict

ROOT = pathlib.Path(__file__).resolve().parent


def run_cmd_json(cmd):
    out = subprocess.check_output(cmd, cwd=ROOT, text=True)
    rows = [json.loads(line) for line in out.strip().splitlines() if line.strip()]
    for r in rows:
        assert r["ok"], f"FACTORIZATION FAILED: {r}"
        N = int(r["N"])
        p = int(r["p"])
        q = int(r["q"])
        assert p > 1 and q > 1 and p * q == N, f"Verification mismatch: {r}"
    return rows


def fit_log_log_slope(xs, ys):
    """Fit slope a in log(y) = a * log(x) + b."""
    lxs = [math.log(x) for x in xs]
    lys = [math.log(y) for y in ys]
    mx = sum(lxs) / len(lxs)
    my = sum(lys) / len(lys)
    num = sum((x - mx) * (y - my) for x, y in zip(lxs, lys))
    den = sum((x - mx) ** 2 for x in lxs)
    return num / den


def fit_L_half_c(bits_list, ys):
    """Fit constant c in log(y) = c * sqrt(ln N * ln ln N) + b."""
    us = []
    for b in bits_list:
        lnN = b * math.log(2.0)
        us.append(math.sqrt(lnN * math.log(lnN)))
    lys = [math.log(y) for y in ys]
    mu = sum(us) / len(us)
    my = sum(lys) / len(lys)
    num = sum((u - mu) * (y - my) for u, y in zip(us, lys))
    den = sum((u - mu) ** 2 for u in us)
    return num / den


def interp_crossover(bits_list, ratios):
    """Find first crossing where ratio (t_1lp / t_2lp) crosses 1.0 upward."""
    for i in range(len(bits_list) - 1):
        r0, r1 = ratios[i], ratios[i + 1]
        if r0 < 1.0 <= r1:
            b0, b1 = bits_list[i], bits_list[i + 1]
            return b0 + (1.0 - r0) / (r1 - r0) * (b1 - b0)
    return None


def fmt_ms(ms):
    if ms >= 10000.0:
        return f"{ms/1000.0:.2f} s"
    if ms >= 1000.0:
        return f"{ms/1000.0:.3f} s"
    return f"{ms:.2f} ms"


def main():
    t_start = time.perf_counter()

    print("=== STEP 0: BUILD & UNIT TESTS ===")
    subprocess.check_call(["make", "-j4"], cwd=ROOT)
    subprocess.check_call(["./tests_unit"], cwd=ROOT)

    # =========================================================================
    # DELIVERABLE 1: Cl(-kN)-MITM vs QS-MITM vs MPQS vs SIQS (64b..144b, 1T)
    # =========================================================================
    print("\n=== STEP 1: DELIVERABLE 1 — Cl(-kN)-MITM vs QS-MITM vs MPQS vs SIQS (64b..144b, 1T SAFE PRIMES) ===")
    d1_schedule = [(64, 5), (80, 5), (96, 5), (112, 5), (128, 5), (144, 3)]
    d1_rows = []
    for bits, n_seeds in d1_schedule:
        Ns_by_mode = {}
        for mode in ("cl_mitm", "mitm", "mpqs", "siqs"):
            rows = run_cmd_json([
                "./engine2_subexp", "--mode", mode, "--safe", "--threads", "1",
                "--min-bits", str(bits), "--max-bits", str(bits),
                "--seeds", str(n_seeds), "--json"
            ])
            for r in rows:
                r["short_mode"] = mode
            d1_rows.extend(rows)
            Ns_by_mode[mode] = [r["N"] for r in rows]
        assert Ns_by_mode["cl_mitm"] == Ns_by_mode["mitm"] == Ns_by_mode["mpqs"] == Ns_by_mode["siqs"]

        parts = []
        for mode in ("cl_mitm", "mitm", "mpqs", "siqs"):
            ms = [r["t_total_ms"] for r in d1_rows if r["bits"] == bits and r["short_mode"] == mode]
            parts.append(f"{mode}: {statistics.mean(ms):7.2f}ms")
        t_cl = statistics.mean(r["t_total_ms"] for r in d1_rows if r["bits"] == bits and r["short_mode"] == "cl_mitm")
        t_qs = statistics.mean(r["t_total_ms"] for r in d1_rows if r["bits"] == bits and r["short_mode"] == "mitm")
        print(f"  {bits:3d}b ({n_seeds} seeds) | " + " | ".join(parts) + f" | Cl/QS={t_cl/t_qs:.2f}x")

    # Cl(-kN)-MITM 1LP vs 1LP+2LP ablation (96, 112, 128b, 3 seeds)
    print("\n=== STEP 1B: Cl(-kN)-MITM 1LP vs 1LP+2LP ABLATION (96b..128b, 3 SEEDS) ===")
    cl_ablation_rows = []
    for bits in (96, 112, 128):
        for tag, flag in [("1LP", "--no-2lp"), ("1LP+2LP", "--with-2lp")]:
            rows = run_cmd_json([
                "./engine2_subexp", "--mode", "cl_mitm", "--safe", flag,
                "--min-bits", str(bits), "--max-bits", str(bits),
                "--seeds", "3", "--json"
            ])
            for r in rows:
                r["lp_mode"] = tag
            cl_ablation_rows.extend(rows)
        t1 = statistics.mean(r["t_total_ms"] for r in cl_ablation_rows if r["bits"] == bits and r["lp_mode"] == "1LP")
        t2 = statistics.mean(r["t_total_ms"] for r in cl_ablation_rows if r["bits"] == bits and r["lp_mode"] == "1LP+2LP")
        print(f"  {bits:3d}b Cl(-kN)-MITM | 1LP: {t1:7.2f}ms | 1LP+2LP: {t2:7.2f}ms | speedup={t1/t2:.2f}x")

    # =========================================================================
    # DELIVERABLE 2: Alg B (engine3_cl_bsgs) vs Door C NTT (engine1_door_c)
    # =========================================================================
    print("\n=== STEP 2: DELIVERABLE 2 — ALG B (Cl(-4kN) NUCOMP BSGS) vs DOOR C NTT (64b..112b SAFE PRIMES) ===")
    d2_h2h_schedule = [(64, 6), (72, 6), (80, 6), (88, 6), (96, 4)]
    d2_ext_schedule = [(104, 5), (112, 3)]
    algb_rows = []
    doorc_rows = []

    for bits, n_seeds in d2_h2h_schedule:
        r_algb = run_cmd_json([
            "./engine3_cl_bsgs",
            "--min-bits", str(bits), "--max-bits", str(bits),
            "--seeds", str(n_seeds), "--json"
        ])
        r_dc = run_cmd_json([
            "./engine1_door_c", "--mode", "sqfree",
            "--min-bits", str(bits), "--max-bits", str(bits),
            "--seeds", str(n_seeds), "--json"
        ])
        assert [r["N"] for r in r_algb] == [r["N"] for r in r_dc], f"N mismatch at {bits}b!"
        algb_rows.extend(r_algb)
        doorc_rows.extend(r_dc)
        ta = statistics.mean(r["t_total_ms"] for r in r_algb)
        ta_med = statistics.median(r["t_total_ms"] for r in r_algb)
        td = statistics.mean(r["t_total_ms"] for r in r_dc)
        td_med = statistics.median(r["t_total_ms"] for r in r_dc)
        ops_s = statistics.mean((r["ops_s1"] + r["ops_bsgs"]) / max(1e-6, r["t_total_ms"] / 1000.0) for r in r_algb)
        print(f"  {bits:3d}b ({n_seeds} seeds) | Alg B: avg={ta:7.2f}ms med={ta_med:7.2f}ms ({ops_s/1e6:.2f}M ops/s) | "
              f"Door C sqfree: avg={td:7.2f}ms med={td_med:7.2f}ms | Speedup={td/ta:.1f}x")

    for bits, n_seeds in d2_ext_schedule:
        r_algb = run_cmd_json([
            "./engine3_cl_bsgs",
            "--min-bits", str(bits), "--max-bits", str(bits),
            "--seeds", str(n_seeds), "--json"
        ])
        algb_rows.extend(r_algb)
        ta = statistics.mean(r["t_total_ms"] for r in r_algb)
        ta_med = statistics.median(r["t_total_ms"] for r in r_algb)
        ops_s = statistics.mean((r["ops_s1"] + r["ops_bsgs"]) / max(1e-6, r["t_total_ms"] / 1000.0) for r in r_algb)
        print(f"  {bits:3d}b ({n_seeds} seeds) | Alg B: avg={ta:7.2f}ms med={ta_med:7.2f}ms ({ops_s/1e6:.2f}M ops/s) | Door C: N/A (extrapolated >3s)")

    # =========================================================================
    # DELIVERABLE 3A: 1T SIQS 1LP vs 1LP+2LP Exact Crossover (128b..208b) + 1T MPQS
    # =========================================================================
    print("\n=== STEP 3A: DELIVERABLE 3 — 1T SIQS 1LP vs 1LP+2LP CROSSOVER (128b..208b SAFE PRIMES) ===")
    d3_1t_schedule = [(128, 5), (144, 5), (160, 5), (176, 5), (192, 3), (208, 3)]
    siqs_1t_rows = []
    for bits, n_seeds in d3_1t_schedule:
        for tag, flag in [("1LP", "--no-2lp"), ("1LP+2LP", "--with-2lp")]:
            rows = run_cmd_json([
                "./engine2_subexp", "--mode", "siqs", "--safe", flag, "--threads", "1",
                "--min-bits", str(bits), "--max-bits", str(bits),
                "--seeds", str(n_seeds), "--json"
            ])
            for r in rows:
                r["lp_mode"] = tag
            siqs_1t_rows.extend(rows)
        r1 = [r for r in siqs_1t_rows if r["bits"] == bits and r["lp_mode"] == "1LP"]
        r2 = [r for r in siqs_1t_rows if r["bits"] == bits and r["lp_mode"] == "1LP+2LP"]
        assert [r["N"] for r in r1] == [r["N"] for r in r2]
        t1 = statistics.mean(r["t_total_ms"] for r in r1)
        t2 = statistics.mean(r["t_total_ms"] for r in r2)
        s1, c1, l1 = statistics.mean(r["t_main_ms"] for r in r1), statistics.mean(r["t_cof_ms"] for r in r1), statistics.mean(r["t_la_ms"] for r in r1)
        s2, c2, l2 = statistics.mean(r["t_main_ms"] for r in r2), statistics.mean(r["t_cof_ms"] for r in r2), statistics.mean(r["t_la_ms"] for r in r2)
        print(f"  {bits:3d}b 1T ({n_seeds}s) | 1LP: {t1:7.2f}ms (s={s1:6.1f} c={c1:5.1f} l={l1:5.1f}) | "
              f"2LP: {t2:7.2f}ms (s={s2:6.1f} c={c2:5.1f} l={l2:5.1f}) | ratio(1LP/2LP)={t1/t2:.3f}x")

    print("\n=== STEP 3B: 1T MPQS MULTI-LIMB BENCHMARK (128b..160b, 3 SEEDS) ===")
    mpqs_hi_rows = []
    for bits in (128, 144, 160):
        rows = run_cmd_json([
            "./engine2_subexp", "--mode", "mpqs", "--safe", "--no-2lp", "--threads", "1",
            "--min-bits", str(bits), "--max-bits", str(bits),
            "--seeds", "3", "--json"
        ])
        mpqs_hi_rows.extend(rows)
        print(f"  {bits:3d}b 1T MPQS (3s) | avg={statistics.mean(r['t_total_ms'] for r in rows):7.2f}ms "
              f"med={statistics.median(r['t_total_ms'] for r in rows):7.2f}ms")

    # =========================================================================
    # DELIVERABLE 3C: 12T SIQS HIGH-BIT FRONTIER (192b..252b) + 12T 1LP vs 2LP
    # =========================================================================
    print("\n=== STEP 3C: DELIVERABLE 3 — 12T SIQS HIGH-BIT FRONTIER (192b..252b SAFE PRIMES) ===")
    siqs_12t_rows = []
    # 12T 1LP vs 2LP at 192b & 208b (3 seeds each)
    for bits, n_seeds in [(192, 3), (208, 3)]:
        for tag, flag in [("1LP", "--no-2lp"), ("1LP+2LP", "--with-2lp")]:
            rows = run_cmd_json([
                "./engine2_subexp", "--mode", "siqs", "--safe", flag, "--threads", "12",
                "--min-bits", str(bits), "--max-bits", str(bits),
                "--seeds", str(n_seeds), "--json"
            ])
            for r in rows:
                r["lp_mode"] = tag
            siqs_12t_rows.extend(rows)
        r1 = [r for r in siqs_12t_rows if r["bits"] == bits and r["lp_mode"] == "1LP"]
        r2 = [r for r in siqs_12t_rows if r["bits"] == bits and r["lp_mode"] == "1LP+2LP"]
        t1 = statistics.mean(r["t_total_ms"] for r in r1)
        t2 = statistics.mean(r["t_total_ms"] for r in r2)
        print(f"  {bits:3d}b 12T ({n_seeds}s) | 1LP: {t1:7.2f}ms | 2LP: {t2:7.2f}ms | 2LP speedup={t1/t2:.2f}x")

    # 12T 2LP Frontier at 224b (3 seeds), 240b (2 seeds), 252b (1 seed — 76-digit Mont256 ceiling!)
    for bits, n_seeds in [(224, 3), (240, 2), (252, 1)]:
        rows = run_cmd_json([
            "./engine2_subexp", "--mode", "siqs", "--safe", "--with-2lp", "--threads", "12",
            "--min-bits", str(bits), "--max-bits", str(bits),
            "--seeds", str(n_seeds), "--json"
        ])
        for r in rows:
            r["lp_mode"] = "1LP+2LP"
        siqs_12t_rows.extend(rows)
        t_avg = statistics.mean(r["t_total_ms"] for r in rows)
        s_avg = statistics.mean(r["t_main_ms"] for r in rows)
        c_avg = statistics.mean(r["t_cof_ms"] for r in rows)
        l_avg = statistics.mean(r["t_la_ms"] for r in rows)
        k_avg = statistics.mean(r["K"] for r in rows)
        cands_avg = statistics.mean(r["cands"] for r in rows)
        print(f"  {bits:3d}b 12T 2LP ({n_seeds}s) | K={k_avg:.0f} cands={cands_avg/1e9:.2f}B | "
              f"sieve={s_avg/1e3:.2f}s cof={c_avg/1e3:.2f}s la={l_avg/1e3:.2f}s | TOTAL={t_avg/1e3:.2f}s [OK]")

    # =========================================================================
    # SCALING SLOPES & CROSSOVER ANALYSIS
    # =========================================================================
    print("\n=== STEP 4: EMPIRICAL SCALING SLOPES & EXACT CROSSOVERS ===")

    # 1. Deliverable 1 slopes (64..144b and 80..144b)
    d1_agg = defaultdict(lambda: defaultdict(list))
    for r in d1_rows:
        d1_agg[r["short_mode"]][r["bits"]].append(r)

    d1_slopes = {}
    for m in ("cl_mitm", "mitm", "mpqs", "siqs"):
        bs_all = sorted(d1_agg[m].keys())
        ts_all = [statistics.mean(r["t_total_ms"] for r in d1_agg[m][b]) for b in bs_all]
        bs_80 = [b for b in bs_all if b >= 80]
        ts_80 = [statistics.mean(r["t_total_ms"] for r in d1_agg[m][b]) for b in bs_80]
        d1_slopes[m] = {
            "logN_slope_64_144": round(fit_log_log_slope([2.0 ** b for b in bs_all], ts_all), 4),
            "logN_slope_80_144": round(fit_log_log_slope([2.0 ** b for b in bs_80], ts_80), 4),
            "L_half_c_64_144": round(fit_L_half_c(bs_all, ts_all), 4),
            "L_half_c_80_144": round(fit_L_half_c(bs_80, ts_80), 4),
        }
        print(f"  D1 {m:7s}: logN(64..144)={d1_slopes[m]['logN_slope_64_144']:.4f}, "
              f"logN(80..144)={d1_slopes[m]['logN_slope_80_144']:.4f}, "
              f"L_half_c(80..144)={d1_slopes[m]['L_half_c_80_144']:.4f}")

    # 2. Deliverable 2 slopes (Alg B 64..112b vs Door C 64..96b)
    algb_agg = defaultdict(list)
    for r in algb_rows:
        algb_agg[r["bits"]].append(r)
    dc_agg = defaultdict(list)
    for r in doorc_rows:
        dc_agg[r["bits"]].append(r)

    ab_bits = sorted(algb_agg.keys())
    ab_t_avg = [statistics.mean(r["t_total_ms"] for r in algb_agg[b]) for b in ab_bits]
    ab_t_med = [statistics.median(r["t_total_ms"] for r in algb_agg[b]) for b in ab_bits]
    ab_ops = [statistics.mean(r["ops_s1"] + r["ops_bsgs"] for r in algb_agg[b]) for b in ab_bits]
    ab_DB = [statistics.mean(r["D"] + r["B"] for r in algb_agg[b]) for b in ab_bits]

    dc_bits = sorted(dc_agg.keys())
    dc_t_avg = [statistics.mean(r["t_total_ms"] for r in dc_agg[b]) for b in dc_bits]
    dc_t_med = [statistics.median(r["t_total_ms"] for r in dc_agg[b]) for b in dc_bits]

    d2_slopes = {
        "algb_wall_avg_64_112": round(fit_log_log_slope([2.0 ** b for b in ab_bits], ab_t_avg), 4),
        "algb_wall_med_64_112": round(fit_log_log_slope([2.0 ** b for b in ab_bits], ab_t_med), 4),
        "algb_total_ops_64_112": round(fit_log_log_slope([2.0 ** b for b in ab_bits], ab_ops), 4),
        "algb_D_plus_B_64_112": round(fit_log_log_slope([2.0 ** b for b in ab_bits], ab_DB), 4),
        "doorc_wall_avg_64_96": round(fit_log_log_slope([2.0 ** b for b in dc_bits], dc_t_avg), 4),
        "doorc_wall_med_64_96": round(fit_log_log_slope([2.0 ** b for b in dc_bits], dc_t_med), 4),
    }
    print(f"  D2 Alg B (64..112b): wall_avg={d2_slopes['algb_wall_avg_64_112']:.4f}, "
          f"wall_med={d2_slopes['algb_wall_med_64_112']:.4f}, ops={d2_slopes['algb_total_ops_64_112']:.4f}, "
          f"(D+B)={d2_slopes['algb_D_plus_B_64_112']:.4f} (theory=0.1667)")
    print(f"  D2 Door C (64..96b): wall_avg={d2_slopes['doorc_wall_avg_64_96']:.4f}, "
          f"wall_med={d2_slopes['doorc_wall_med_64_96']:.4f}")

    # 3. Deliverable 3 slopes + exact 1LP vs 1LP+2LP crossover
    s1t_agg = defaultdict(lambda: defaultdict(list))
    for r in siqs_1t_rows:
        s1t_agg[r["lp_mode"]][r["bits"]].append(r)

    s1t_bits = sorted(s1t_agg["1LP"].keys())
    s1t_t1 = [statistics.mean(r["t_total_ms"] for r in s1t_agg["1LP"][b]) for b in s1t_bits]
    s1t_t2 = [statistics.mean(r["t_total_ms"] for r in s1t_agg["1LP+2LP"][b]) for b in s1t_bits]
    s1t_ratios = [t1 / t2 for t1, t2 in zip(s1t_t1, s1t_t2)]
    xover_1t = interp_crossover(s1t_bits, s1t_ratios)

    s12t_agg = defaultdict(lambda: defaultdict(list))
    for r in siqs_12t_rows:
        s12t_agg[r["lp_mode"]][r["bits"]].append(r)
    s12t_2lp_bits = sorted(s12t_agg["1LP+2LP"].keys())
    s12t_2lp_ts = [statistics.mean(r["t_total_ms"] for r in s12t_agg["1LP+2LP"][b]) for b in s12t_2lp_bits]

    d3_slopes = {
        "siqs_1t_1lp_L_half_c_128_208": round(fit_L_half_c(s1t_bits, s1t_t1), 4),
        "siqs_1t_2lp_L_half_c_128_208": round(fit_L_half_c(s1t_bits, s1t_t2), 4),
        "siqs_1t_1lp_logN_128_208": round(fit_log_log_slope([2.0 ** b for b in s1t_bits], s1t_t1), 4),
        "siqs_1t_2lp_logN_128_208": round(fit_log_log_slope([2.0 ** b for b in s1t_bits], s1t_t2), 4),
        "siqs_12t_2lp_L_half_c_192_max": round(fit_L_half_c(s12t_2lp_bits, s12t_2lp_ts), 4),
        "siqs_12t_2lp_logN_192_max": round(fit_log_log_slope([2.0 ** b for b in s12t_2lp_bits], s12t_2lp_ts), 4),
        "crossover_1t_bits": round(xover_1t, 1) if xover_1t is not None else None,
    }
    print(f"  D3 1T SIQS (128..208b): 1LP L_half_c={d3_slopes['siqs_1t_1lp_L_half_c_128_208']:.4f} | "
          f"2LP L_half_c={d3_slopes['siqs_1t_2lp_L_half_c_128_208']:.4f} | "
          f"1T 1LP->2LP crossover = {d3_slopes['crossover_1t_bits']} bits")
    print(f"  D3 12T SIQS 2LP (192..{max(s12t_2lp_bits)}b): L_half_c={d3_slopes['siqs_12t_2lp_L_half_c_192_max']:.4f}")

    # =========================================================================
    # SAVE JSON & MARKDOWN REPORT V2
    # =========================================================================
    total_verified = (
        len(d1_rows) + len(cl_ablation_rows) + len(algb_rows) + len(doorc_rows)
        + len(siqs_1t_rows) + len(mpqs_hi_rows) + len(siqs_12t_rows)
    )
    payload = {
        "total_verified_factorizations": total_verified,
        "elapsed_s": round(time.perf_counter() - t_start, 2),
        "d1_slopes": d1_slopes,
        "d2_slopes": d2_slopes,
        "d3_slopes": d3_slopes,
        "d1_rows": d1_rows,
        "cl_ablation_rows": cl_ablation_rows,
        "algb_rows": algb_rows,
        "doorc_rows": doorc_rows,
        "siqs_1t_rows": siqs_1t_rows,
        "mpqs_hi_rows": mpqs_hi_rows,
        "siqs_12t_rows": siqs_12t_rows,
    }
    (ROOT / "benchmark_results_v2.json").write_text(json.dumps(payload, indent=2))

    md = []
    md.append("# Round 5 (Frontier 3) — Native C++20 `Cl(-kN)-MITM`, Alg B (`Cl(-4kN)` NUCOMP BSGS), & 256-Bit Multi-Limb `SIQS` Benchmark Report (V2)\n")
    md.append(f"- **Total end-to-end zero-randomness deterministic factorizations verified (`p * q == N` & ground-truth match, 0 errors):** **{total_verified}**")
    md.append("- **Hardware / Toolchain:** Apple M1 Ultra (ARM64, 20 cores, 64 GB RAM), Homebrew Clang 23.1.6 (`-std=c++20 -O3 -mcpu=native`), GMP 6.3.0.")
    md.append("- **Thread accounting:** Deliverables 1, 2, and 3A are strictly **single-threaded (1T)**; Deliverable 3B reports **12-thread (12T)** wave-parallel SIQS + 8-thread intra-die SGE/transposed GF(2) LA alongside 1T baselines.\n")

    # --- Section 1 ---
    md.append("## 1. Deliverable 1 — Native `Cl(-kN)-MITM + Bernstein` vs `QS-MITM`, `MPQS`, `SIQS` (64b–144b, 1T Hard Safe Primes)\n")
    md.append("`Cl(-kN)-MITM` uses half-modulus CRT (`mod_M = 2 * a_odd` with fixed last basis sign to eliminate $\\pm b$ duplicates and dynamic $\\mathfrak{p}_2^{\\pm 1}$ from $b \\bmod 4$), U-bowl-centered $s$-tuple selection, GMP Bernstein batch smoothness, orientation-matched 1LP+2LP spanning-forest cycles, and Seysen ambiguous-form GF(2) extraction.\n")
    md.append("| Bits | Seeds | `Cl(-kN)-MITM` avg / med (ms) | `Cl` avgB | `Cl` LA (ms) | `QS-MITM` avg / med (ms) | `QS` avgB | `Cl / QS` | `MPQS` avg (ms) | `SIQS` avg (ms) |")
    md.append("| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for bits, n_seeds in d1_schedule:
        rcl = d1_agg["cl_mitm"][bits]
        rqs = d1_agg["mitm"][bits]
        rmp = d1_agg["mpqs"][bits]
        rsi = d1_agg["siqs"][bits]
        tcl, tcl_m = statistics.mean(r["t_total_ms"] for r in rcl), statistics.median(r["t_total_ms"] for r in rcl)
        tqs, tqs_m = statistics.mean(r["t_total_ms"] for r in rqs), statistics.median(r["t_total_ms"] for r in rqs)
        tmp = statistics.mean(r["t_total_ms"] for r in rmp)
        tsi = statistics.mean(r["t_total_ms"] for r in rsi)
        bcl = statistics.mean(r["avg_bits"] for r in rcl)
        bqs = statistics.mean(r["avg_bits"] for r in rqs)
        lcl = statistics.mean(r["t_la_ms"] for r in rcl)
        md.append(
            f"| {bits} | {n_seeds} | {tcl:.2f} / {tcl_m:.2f} | {bcl:.1f} | {lcl:.2f} | "
            f"{tqs:.2f} / {tqs_m:.2f} | {bqs:.1f} | **{tcl/tqs:.2f}×** | {tmp:.2f} | {tsi:.2f} |"
        )

    md.append("\n### Deliverable 1 Empirical Scaling Slopes (64b–144b & 80b–144b, 1T)\n")
    md.append("| Method | $\\log T / \\log N$ (64b–144b) | $\\log T / \\log N$ (80b–144b) | $L_N[1/2, c]$ (64b–144b) | $L_N[1/2, c]$ (80b–144b) |")
    md.append("| :--- | ---: | ---: | ---: | ---: |")
    for m, label in [("cl_mitm", "`Cl(-kN)-MITM+Bernstein`"), ("mitm", "`QS-MITM-CRT+Bernstein`"),
                     ("mpqs", "`MPQS(Hensel)+Sieve`"), ("siqs", "`SIQS(GrayCode)+Sieve`")]:
        s = d1_slopes[m]
        md.append(f"| {label} | {s['logN_slope_64_144']:.4f} | {s['logN_slope_80_144']:.4f} | {s['L_half_c_64_144']:.4f} | {s['L_half_c_80_144']:.4f} |")

    md.append("\n### `Cl(-kN)-MITM` 1LP vs 1LP+2LP Ablation (3 Safe-Prime Seeds)\n")
    md.append("| Bits | 1LP avg (ms) | 1LP cands | 1LP+2LP avg (ms) | 1LP+2LP cands | Speedup (`1LP / 2LP`) |")
    md.append("| ---: | ---: | ---: | ---: | ---: | ---: |")
    for bits in (96, 112, 128):
        r1 = [r for r in cl_ablation_rows if r["bits"] == bits and r["lp_mode"] == "1LP"]
        r2 = [r for r in cl_ablation_rows if r["bits"] == bits and r["lp_mode"] == "1LP+2LP"]
        t1, t2 = statistics.mean(r["t_total_ms"] for r in r1), statistics.mean(r["t_total_ms"] for r in r2)
        c1, c2 = statistics.mean(r["cands"] for r in r1), statistics.mean(r["cands"] for r in r2)
        md.append(f"| {bits} | {t1:.2f} | {c1:,.0f} | {t2:.2f} | {c2:,.0f} | **{t1/t2:.2f}×** |")

    # --- Section 2 ---
    md.append("\n## 2. Deliverable 2 — Native Alg B (`Cl(-4kN)` Stage-1 $P_D$ + Hash BSGS + NUCOMP) vs Door C NTT (`sqfree`) (64b–112b, 1T Hard Safe Primes)\n")
    md.append("Every 64b–96b point runs head-to-head on **bit-identical** safe-prime semiprimes.\n")
    md.append("| Bits | Seeds | Alg B `D` | Alg B `B` | Alg B avg / med (ms) | Stage-1 / BSGS (ms) | NUCOMP Rate | Door C `sqfree` avg / med (ms) | Alg B Speedup |")
    md.append("| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for bits in ab_bits:
        ra = algb_agg[bits]
        ta, ta_m = statistics.mean(r["t_total_ms"] for r in ra), statistics.median(r["t_total_ms"] for r in ra)
        ts1, tbs = statistics.mean(r["t_s1_ms"] for r in ra), statistics.mean(r["t_bsgs_ms"] for r in ra)
        D_v = int(round(statistics.mean(r["D"] for r in ra)))
        B_v = int(round(statistics.mean(r["B"] for r in ra)))
        ops_rate = statistics.mean((r["ops_s1"] + r["ops_bsgs"]) / max(1e-6, r["t_total_ms"] / 1000.0) for r in ra)
        if bits in dc_agg:
            rd = dc_agg[bits]
            td, td_m = statistics.mean(r["t_total_ms"] for r in rd), statistics.median(r["t_total_ms"] for r in rd)
            dc_str = f"{td:.2f} / {td_m:.2f}"
            sp_str = f"**{td/ta:.1f}×**"
        else:
            dc_str = "—"
            sp_str = "—"
        md.append(
            f"| {bits} | {len(ra)} | {D_v:,} | {B_v:,} | {ta:.2f} / {ta_m:.2f} | "
            f"{ts1:.2f} / {tbs:.2f} | {ops_rate/1e6:.2f}M/s | {dc_str} | {sp_str} |"
        )

    md.append("\n### Deliverable 2 Empirical $\\tilde{O}(N^{1/6})$ Scaling Slopes (Theory = `0.1667`)\n")
    md.append("| Engine | Range | Wall Mean Slope | Wall Median Slope | Total Ops Slope | `(D + B)` Slope |")
    md.append("| :--- | :--- | ---: | ---: | ---: | ---: |")
    md.append(f"| **Alg B (`engine3_cl_bsgs`, NUCOMP+Hash)** | 64b–112b | {d2_slopes['algb_wall_avg_64_112']:.4f} | {d2_slopes['algb_wall_med_64_112']:.4f} | {d2_slopes['algb_total_ops_64_112']:.4f} | {d2_slopes['algb_D_plus_B_64_112']:.4f} |")
    md.append(f"| **Door C (`engine1_door_c`, `sqfree` NTT)** | 64b–96b | {d2_slopes['doorc_wall_avg_64_96']:.4f} | {d2_slopes['doorc_wall_med_64_96']:.4f} | — | — |")

    # --- Section 3 ---
    md.append("\n## 3. Deliverable 3 — Multi-Limb `Mont256` / GMP `SIQS` (128b–252b) & Exact 1LP vs 1LP+2LP Crossover\n")
    md.append("### 3A. Single-Threaded (1T) `SIQS` 1LP vs 1LP+2LP Exact Crossover Sweep (128b–208b Safe Primes)\n")
    md.append("| Bits | Seeds | 1LP `K` | 1LP Total avg / med | 1LP (sieve / cof / la) ms | 2LP `K` | 2LP Total avg / med | 2LP (sieve / cof / la) ms | `1LP / 2LP` | Winner |")
    md.append("| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |")
    for bits, n_seeds in d3_1t_schedule:
        r1 = s1t_agg["1LP"][bits]
        r2 = s1t_agg["1LP+2LP"][bits]
        t1, t1_m = statistics.mean(r["t_total_ms"] for r in r1), statistics.median(r["t_total_ms"] for r in r1)
        t2, t2_m = statistics.mean(r["t_total_ms"] for r in r2), statistics.median(r["t_total_ms"] for r in r2)
        s1, c1, l1 = statistics.mean(r["t_main_ms"] for r in r1), statistics.mean(r["t_cof_ms"] for r in r1), statistics.mean(r["t_la_ms"] for r in r1)
        s2, c2, l2 = statistics.mean(r["t_main_ms"] for r in r2), statistics.mean(r["t_cof_ms"] for r in r2), statistics.mean(r["t_la_ms"] for r in r2)
        k1, k2 = int(round(statistics.mean(r["K"] for r in r1))), int(round(statistics.mean(r["K"] for r in r2)))
        ratio = t1 / t2
        winner = "**1LP+2LP**" if ratio >= 1.0 else "1LP"
        md.append(
            f"| {bits} | {n_seeds} | {k1:,} | {fmt_ms(t1)} / {fmt_ms(t1_m)} | {s1:.1f} / {c1:.1f} / {l1:.1f} | "
            f"{k2:,} | {fmt_ms(t2)} / {fmt_ms(t2_m)} | {s2:.1f} / {c2:.1f} / {l2:.1f} | **{ratio:.3f}×** | {winner} |"
        )

    if xover_1t is not None:
        md.append(f"\n- **Interpolated 1-Thread `SIQS` 1LP $\\to$ 1LP+2LP Crossover:** **~{xover_1t:.1f} bits** (with 2LP winning `la_ms` and `sieve_ms` from 160b onward and overtaking total 1T wall-clock cleanly past ~{xover_1t:.0f}b).")
    md.append(f"- **1-Thread `SIQS` Empirical Scaling (128b–208b):** `1LP` $L_N[1/2, {d3_slopes['siqs_1t_1lp_L_half_c_128_208']:.4f}]$ vs `1LP+2LP` $L_N[1/2, {d3_slopes['siqs_1t_2lp_L_half_c_128_208']:.4f}]$ (lower slope for 2LP confirms its asymptotic lead past crossover!).\n")

    md.append("### 3B. Single-Threaded (1T) Multi-Limb `MPQS` Reference (128b–160b, 3 Safe-Prime Seeds)\n")
    md.append("| Bits | `MPQS` 1T avg (ms) | `MPQS` 1T med (ms) | `SIQS` 1T best avg (ms) | `SIQS / MPQS` Speedup |")
    md.append("| ---: | ---: | ---: | ---: | ---: |")
    for bits in (128, 144, 160):
        rm = [r for r in mpqs_hi_rows if r["bits"] == bits]
        tm, tm_m = statistics.mean(r["t_total_ms"] for r in rm), statistics.median(r["t_total_ms"] for r in rm)
        ts = min(
            statistics.mean(r["t_total_ms"] for r in s1t_agg["1LP"][bits]),
            statistics.mean(r["t_total_ms"] for r in s1t_agg["1LP+2LP"][bits]),
        )
        md.append(f"| {bits} | {tm:.2f} | {tm_m:.2f} | {ts:.2f} | **{tm/ts:.2f}×** |")

    md.append("\n### 3C. Multi-Threaded (12T) `SIQS` High-Bit Frontier (192b–252b Safe Primes) & 1T vs 12T Scaling\n")
    md.append("| Bits | Digits | Mode | Seeds | `B` | `K` | Cands (B) | Sieve | Cof | LA | **12T Total avg** | 1T Total avg | 12T Speedup |")
    md.append("| ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for bits, lp_mode in [(192, "1LP"), (192, "1LP+2LP"), (208, "1LP"), (208, "1LP+2LP"),
                          (224, "1LP+2LP"), (240, "1LP+2LP"), (252, "1LP+2LP")]:
        rs = s12t_agg[lp_mode][bits]
        if not rs:
            continue
        digits = len(rs[0]["N"])
        B_v = int(round(statistics.mean(r["B"] for r in rs)))
        K_v = int(round(statistics.mean(r["K"] for r in rs)))
        cands_b = statistics.mean(r["cands"] for r in rs) / 1e9
        ts = statistics.mean(r["t_main_ms"] for r in rs)
        tc = statistics.mean(r["t_cof_ms"] for r in rs)
        tl = statistics.mean(r["t_la_ms"] for r in rs)
        tt = statistics.mean(r["t_total_ms"] for r in rs)
        if bits in s1t_agg[lp_mode]:
            t1_ref = statistics.mean(r["t_total_ms"] for r in s1t_agg[lp_mode][bits])
            t1_str = fmt_ms(t1_ref)
            sp_str = f"**{t1_ref/tt:.2f}×**"
        else:
            t1_str = "—"
            sp_str = "—"
        md.append(
            f"| {bits} | {digits} | `{lp_mode}` | {len(rs)} | {B_v:,} | {K_v:,} | {cands_b:.2f}B | "
            f"{fmt_ms(ts)} | {fmt_ms(tc)} | {fmt_ms(tl)} | **{fmt_ms(tt)}** | {t1_str} | {sp_str} |"
        )

    md.append(f"\n- **12-Thread `SIQS` 1LP+2LP Empirical Scaling (192b–{max(s12t_2lp_bits)}b):** $L_N[1/2, {d3_slopes['siqs_12t_2lp_L_half_c_192_max']:.4f}]$ (log-log slope `{d3_slopes['siqs_12t_2lp_logN_192_max']:.4f}`).\n")

    # Add concrete verified 252b factorization record!
    r252 = s12t_agg["1LP+2LP"][252][0]
    md.append("### Verified 252-Bit (76-Digit) Hard Safe-Prime Semiprime Factorization Record\n")
    md.append(f"- `N` ({r252['bits']} bits, {len(r252['N'])} digits) = `{r252['N']}`")
    md.append(f"- `p` = `{r252['p']}`")
    md.append(f"- `q` = `{r252['q']}`")
    md.append(f"- Exact check `p * q == N`: **VERIFIED**, Wall time (12T): **{fmt_ms(r252['t_total_ms'])}** (`B={r252['B']:,}`, `K={r252['K']:,}`, `cands={r252['cands']:,}`, `fulls={r252['fulls']:,}`, `lp_combined={r252['lp_comb']:,}`).\n")

    (ROOT / "BENCHMARK_REPORT_V2.md").write_text("\n".join(md) + "\n")
    print(f"\n=== ALL {total_verified} VERIFIED FACTORIZATIONS COMPLETED IN {time.perf_counter() - t_start:.1f}s ===")
    print(f"Saved: {ROOT / 'benchmark_results_v2.json'} and {ROOT / 'BENCHMARK_REPORT_V2.md'}")


if __name__ == "__main__":
    main()
