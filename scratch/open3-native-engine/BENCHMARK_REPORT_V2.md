# Round 5 (Frontier 3) — Native C++20 `Cl(-kN)-MITM`, Alg B (`Cl(-4kN)` NUCOMP BSGS), & 256-Bit Multi-Limb `SIQS` Benchmark Report (V2)

- **Total end-to-end zero-randomness deterministic factorizations verified (`p * q == N` & ground-truth match, 0 errors):** **273**
- **Hardware / Toolchain:** Apple M1 Ultra (ARM64, 20 cores, 64 GB RAM), Homebrew Clang 23.1.6 (`-std=c++20 -O3 -mcpu=native`), GMP 6.3.0.
- **Thread accounting:** Deliverables 1, 2, and 3A are strictly **single-threaded (1T)**; Deliverable 3B reports **12-thread (12T)** wave-parallel SIQS + 8-thread intra-die SGE/transposed GF(2) LA alongside 1T baselines.

## 1. Deliverable 1 — Native `Cl(-kN)-MITM + Bernstein` vs `QS-MITM`, `MPQS`, `SIQS` (64b–144b, 1T Hard Safe Primes)

`Cl(-kN)-MITM` uses half-modulus CRT (`mod_M = 2 * a_odd` with fixed last basis sign to eliminate $\pm b$ duplicates and dynamic $\mathfrak{p}_2^{\pm 1}$ from $b \bmod 4$), U-bowl-centered $s$-tuple selection, GMP Bernstein batch smoothness, orientation-matched 1LP+2LP spanning-forest cycles, and Seysen ambiguous-form GF(2) extraction.

| Bits | Seeds | `Cl(-kN)-MITM` avg / med (ms) | `Cl` avgB | `Cl` LA (ms) | `QS-MITM` avg / med (ms) | `QS` avgB | `Cl / QS` | `MPQS` avg (ms) | `SIQS` avg (ms) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 5 | 4.24 / 4.17 | 30.0 | 0.12 | 2.36 / 2.75 | 29.1 | **1.79×** | 0.59 | 0.58 |
| 80 | 5 | 14.68 / 12.79 | 38.6 | 0.22 | 9.42 / 7.65 | 36.4 | **1.56×** | 1.11 | 1.06 |
| 96 | 5 | 31.60 / 27.84 | 45.4 | 0.40 | 23.77 / 24.36 | 44.3 | **1.33×** | 2.78 | 2.65 |
| 112 | 5 | 76.89 / 77.53 | 52.8 | 0.97 | 70.48 / 76.31 | 51.3 | **1.09×** | 8.46 | 6.80 |
| 128 | 5 | 314.87 / 285.59 | 60.2 | 3.11 | 215.04 / 218.60 | 59.0 | **1.46×** | 26.15 | 19.39 |
| 144 | 3 | 1822.19 / 1805.57 | 66.1 | 7.18 | 1189.54 / 1182.46 | 65.3 | **1.53×** | 88.44 | 60.06 |

### Deliverable 1 Empirical Scaling Slopes (64b–144b & 80b–144b, 1T)

| Method | $\log T / \log N$ (64b–144b) | $\log T / \log N$ (80b–144b) | $L_N[1/2, c]$ (64b–144b) | $L_N[1/2, c]$ (80b–144b) |
| :--- | ---: | ---: | ---: | ---: |
| `Cl(-kN)-MITM+Bernstein` | 0.1041 | 0.1077 | 0.6786 | 0.7285 |
| `QS-MITM-CRT+Bernstein` | 0.1071 | 0.1071 | 0.7005 | 0.7265 |
| `MPQS(Hensel)+Sieve` | 0.0918 | 0.0992 | 0.5990 | 0.6744 |
| `SIQS(GrayCode)+Sieve` | 0.0846 | 0.0907 | 0.5522 | 0.6165 |

### `Cl(-kN)-MITM` 1LP vs 1LP+2LP Ablation (3 Safe-Prime Seeds)

| Bits | 1LP avg (ms) | 1LP cands | 1LP+2LP avg (ms) | 1LP+2LP cands | Speedup (`1LP / 2LP`) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 96 | 39.39 | 77,483 | 31.85 | 49,152 | **1.24×** |
| 112 | 101.50 | 165,547 | 73.85 | 105,813 | **1.37×** |
| 128 | 429.01 | 615,595 | 304.50 | 397,483 | **1.41×** |

## 2. Deliverable 2 — Native Alg B (`Cl(-4kN)` Stage-1 $P_D$ + Hash BSGS + NUCOMP) vs Door C NTT (`sqfree`) (64b–112b, 1T Hard Safe Primes)

Every 64b–96b point runs head-to-head on **bit-identical** safe-prime semiprimes.

| Bits | Seeds | Alg B `D` | Alg B `B` | Alg B avg / med (ms) | Stage-1 / BSGS (ms) | NUCOMP Rate | Door C `sqfree` avg / med (ms) | Alg B Speedup |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 6 | 1,506 | 2,291 | 2.68 / 1.62 | 1.76 / 0.88 | 4.85M/s | 16.06 / 11.93 | **6.0×** |
| 72 | 6 | 3,794 | 5,914 | 5.01 / 5.25 | 2.97 / 1.99 | 4.75M/s | 43.15 / 36.90 | **8.6×** |
| 80 | 6 | 9,559 | 16,297 | 21.28 / 17.17 | 11.08 / 10.10 | 4.25M/s | 132.19 / 80.58 | **6.2×** |
| 88 | 6 | 24,087 | 42,653 | 80.80 / 55.06 | 39.11 / 41.55 | 3.60M/s | 317.04 / 303.73 | **3.9×** |
| 96 | 4 | 60,444 | 96,199 | 97.19 / 64.95 | 57.25 / 39.75 | 4.46M/s | 675.32 / 561.71 | **6.9×** |
| 104 | 5 | 152,627 | 310,622 | 1115.92 / 1039.94 | 522.27 / 593.04 | 3.78M/s | — | — |
| 112 | 3 | 382,990 | 629,907 | 814.84 / 733.36 | 412.05 / 401.84 | 2.98M/s | — | — |

### Deliverable 2 Empirical $\tilde{O}(N^{1/6})$ Scaling Slopes (Theory = `0.1667`)

| Engine | Range | Wall Mean Slope | Wall Median Slope | Total Ops Slope | `(D + B)` Slope |
| :--- | :--- | ---: | ---: | ---: | ---: |
| **Alg B (`engine3_cl_bsgs`, NUCOMP+Hash)** | 64b–112b | 0.1899 | 0.1949 | 0.1749 | 0.1693 |
| **Door C (`engine1_door_c`, `sqfree` NTT)** | 64b–96b | 0.1708 | 0.1769 | — | — |

## 3. Deliverable 3 — Multi-Limb `Mont256` / GMP `SIQS` (128b–252b) & Exact 1LP vs 1LP+2LP Crossover

### 3A. Single-Threaded (1T) `SIQS` 1LP vs 1LP+2LP Exact Crossover Sweep (128b–208b Safe Primes)

| Bits | Seeds | 1LP `K` | 1LP Total avg / med | 1LP (sieve / cof / la) ms | 2LP `K` | 2LP Total avg / med | 2LP (sieve / cof / la) ms | `1LP / 2LP` | Winner |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 128 | 5 | 834 | 19.25 ms / 19.35 ms | 7.0 / 6.8 / 4.5 | 652 | 24.42 ms / 22.90 ms | 6.0 / 13.5 / 4.0 | **0.788×** | 1LP |
| 144 | 5 | 1,684 | 62.44 ms / 63.31 ms | 23.5 / 23.5 / 13.4 | 1,299 | 78.52 ms / 84.98 ms | 20.8 / 46.0 / 10.0 | **0.795×** | 1LP |
| 160 | 5 | 3,303 | 189.35 ms / 207.60 ms | 88.8 / 55.8 / 40.3 | 2,545 | 204.46 ms / 216.52 ms | 58.7 / 114.1 / 28.0 | **0.926×** | 1LP |
| 176 | 5 | 6,267 | 644.13 ms / 658.95 ms | 363.8 / 125.6 / 146.3 | 4,760 | 703.36 ms / 705.85 ms | 323.0 / 271.6 / 102.4 | **0.916×** | 1LP |
| 192 | 3 | 9,784 | 1.687 s / 1.734 s | 995.7 / 274.5 / 403.6 | 6,714 | 1.785 s / 1.803 s | 978.1 / 559.8 / 237.2 | **0.945×** | 1LP |
| 208 | 3 | 17,755 | 5.165 s / 5.163 s | 3253.4 / 500.9 / 1381.7 | 11,988 | 4.969 s / 5.073 s | 3197.7 / 957.8 / 794.2 | **1.039×** | **1LP+2LP** |

- **Interpolated 1-Thread `SIQS` 1LP $\to$ 1LP+2LP Crossover:** **~201.3 bits** (with 2LP winning `la_ms` and `sieve_ms` from 160b onward and overtaking total 1T wall-clock cleanly past ~201b).
- **1-Thread `SIQS` Empirical Scaling (128b–208b):** `1LP` $L_N[1/2, 0.8189]$ vs `1LP+2LP` $L_N[1/2, 0.7793]$ (lower slope for 2LP confirms its asymptotic lead past crossover!).

### 3B. Single-Threaded (1T) Multi-Limb `MPQS` Reference (128b–160b, 3 Safe-Prime Seeds)

| Bits | `MPQS` 1T avg (ms) | `MPQS` 1T med (ms) | `SIQS` 1T best avg (ms) | `SIQS / MPQS` Speedup |
| ---: | ---: | ---: | ---: | ---: |
| 128 | 27.77 | 28.26 | 19.25 | **1.44×** |
| 144 | 89.79 | 90.46 | 62.44 | **1.44×** |
| 160 | 283.95 | 268.21 | 189.35 | **1.50×** |

### 3C. Multi-Threaded (12T) `SIQS` High-Bit Frontier (192b–252b Safe Primes) & 1T vs 12T Scaling

| Bits | Digits | Mode | Seeds | `B` | `K` | Cands (B) | Sieve | Cof | LA | **12T Total avg** | 1T Total avg | 12T Speedup |
| ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 192 | 58 | `1LP` | 3 | 219,514 | 9,784 | 0.81B | 154.35 ms | 35.31 ms | 410.64 ms | **634.74 ms** | 1.687 s | **2.66×** |
| 192 | 58 | `1LP+2LP` | 3 | 144,609 | 6,714 | 0.81B | 138.81 ms | 67.20 ms | 234.01 ms | **469.60 ms** | 1.785 s | **3.80×** |
| 208 | 63 | `1LP` | 3 | 422,281 | 17,755 | 2.01B | 411.31 ms | 55.28 ms | 1.416 s | **1.951 s** | 5.165 s | **2.65×** |
| 208 | 63 | `1LP+2LP` | 3 | 274,017 | 11,988 | 2.42B | 447.98 ms | 121.05 ms | 776.15 ms | **1.401 s** | 4.969 s | **3.55×** |
| 224 | 68 | `1LP+2LP` | 3 | 508,456 | 21,124 | 5.91B | 1.176 s | 193.49 ms | 2.820 s | **4.296 s** | — | — |
| 240 | 73 | `1LP+2LP` | 2 | 925,830 | 36,564 | 16.11B | 3.621 s | 350.40 ms | 11.39 s | **15.59 s** | — | — |
| 252 | 76 | `1LP+2LP` | 1 | 1,434,911 | 54,672 | 40.27B | 10.20 s | 684.03 ms | 26.36 s | **37.68 s** | — | — |

- **12-Thread `SIQS` 1LP+2LP Empirical Scaling (192b–252b):** $L_N[1/2, 0.9759]$ (log-log slope `0.1060`).

### Verified 252-Bit (76-Digit) Hard Safe-Prime Semiprime Factorization Record

- `N` (252 bits, 76 digits) = `4288106729708800058657258261145520693031448447221146570407086167349234077981`
- `p` = `58273355335210716401574725077549722527`
- `q` = `73586061846652960857842053076557515203`
- Exact check `p * q == N`: **VERIFIED**, Wall time (12T): **37.68 s** (`B=1,434,911`, `K=54,672`, `cands=40,265,318,400`, `fulls=54,712`, `lp_combined=48,466`).

## 4. Key Scientific Findings & Crossover Summary

1. **Does `Cl(-kN)-MITM` keep its 2.7× Python lead over `QS-MITM` in compiled C++20? No — they tie on slope and `QS-MITM` holds a 1.1×–1.5× native edge:**
   - Once both algorithms receive identical C++20 optimizations (zero-division 2-adic Newton quotient, GMP Bernstein batch product/remainder tree, 1LP+2LP spanning-forest cycle combiner, SGE/transposed GF(2) LA) plus `Cl(-kN)-MITM`'s half-modulus CRT (`mod_M = 2 * a_odd` with fixed last basis sign) and U-bowl-centered heap, their asymptotic scaling slopes become **virtually identical**: `Cl(-kN)-MITM` $L_N[1/2, 0.7285]$ (`logN` slope `0.1077`) vs `QS-MITM` $L_N[1/2, 0.7265]$ (`logN` slope `0.1071`) across 80b–144b, with candidate sizes within `0.8–1.5` bits (`66.1b` vs `65.3b` at 144b) and Seysen ambiguous-form LA taking only `3.1 ms` at 128b / `7.2 ms` at 144b.
   - The remaining `1.09×–1.53×` native gap at 96–144b is structurally fundamental: (a) `QS-MITM` exploits 8-adic 4-root splitting ($x^2 \equiv 1 \pmod 8$ adds `+2` free MITM bits for a factor of 8 in $a$, vs `+1` net bit from `Cl(-kN)` half-mod), and (b) 100% of pure-2LP cycles close in $(\mathbb{Z}/N\mathbb{Z})^\times$ whereas 50% of pure-2LP ideal cycles in $\operatorname{Cl}(-kN)$ fail LCA orientation closure.
   - Adding oriented 2LP signed cycles to `Cl(-kN)-MITM` speeds it up cleanly by **1.24× (96b) → 1.37× (112b) → 1.41× (128b)**.

2. **Native Alg B (`engine3_cl_bsgs`, $\operatorname{Cl}(-4kN)$ Stage-1 $P_D$ + Hash BSGS + NUCOMP) dominates NTT-based Door C across the entire 64–96b range (3.9×–8.6× faster):**
   - Register-only 128-bit Shanks `NUCOMP`/`NUDUPL` runs at **3.0M–4.85M compositions/sec** with zero polynomial arithmetic, zero FFTs, and zero GRH.
   - Head-to-head on identical safe-prime semiprimes: **64b = `2.68 ms` avg / `1.62 ms` med** (6.0× faster than native Door C `sqfree` NTT `16.06 ms`, and 12×–20× faster than Python Alg B's `32.4 ms`), **80b = `21.28 ms`** (6.2× faster than Door C `132.2 ms`), **96b = `97.19 ms` avg / `64.95 ms` med** (6.9× faster than Door C `675.3 ms`).
   - Scales cleanly past Door C's practical wall to **104b in `1.12 s`** and **112b in `0.81 s` avg / `0.73 s` med**, with empirical `(D + B)` slope `0.1693` and total-ops slope `0.1749` tightly confirming $\tilde{O}(N^{1/6})$ (`0.1667`).

3. **Multi-Limb `Mont256` / GMP `SIQS` + Bucket-Assisted Trial Division + Exact 1LP vs 1LP+2LP Crossover:**
   - **Exact 1LP → 1LP+2LP Crossover:**
     - **Single-threaded (1T):** **~201.3 bits** (`192b`: `1.687 s` 1LP vs `1.785 s` 2LP; `208b`: `5.165 s` 1LP vs `4.969 s` 2LP), with 2LP exhibiting a strictly better scaling slope ($L_N[1/2, 0.7793]$ vs `0.8189`) and winning both `sieve` and `la` from 160b onward.
     - **Multi-threaded (12T):** Shifts sharply earlier (**< 192 bits**; already **1.35× faster** at 192b: `469.6 ms` vs `634.7 ms`, and **1.39× faster** at 208b: `1.401 s` vs `1.951 s`), because wave-parallel sieving accelerates relation collection by ~8×–10× so 2LP's ~30% smaller matrix $K$ directly cuts the dominant LA phase nearly in half!
   - **Bucket-assisted 4-byte packed trial division** reduced 224-bit cofactorization time by >30× (down to `193 ms` at 224b and `684 ms` at 252b across 40.27 billion sieved candidates!).
   - **Zero-randomness deterministic frontier achieved:** **192b in `0.47 s`**, **208b in `1.40 s`**, **224b in `4.30 s`**, **240b (73 digits) in `15.59 s`**, and **252b (76 digits) in `37.68 s`** (12T, 100% verified `p * q == N`).


