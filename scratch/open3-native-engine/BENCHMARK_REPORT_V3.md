# V3 Benchmark Report — Sparse Block Lanczos over $\mathbb{F}_2$, 512-Bit Deterministic `SIQS`, & Native C++20 Deterministic `GNFS`

- **Total end-to-end zero-randomness deterministic factorizations verified (`p * q == N`, `1 < p, q < N`, Miller-Rabin prime `p, q`, 0 errors):** **52**
- **Highest live verified semiprimes factored (`<= 4` threads, peak RSS `532.7 MB` < 2 GB):** **`SIQS`: 280 bits (85 digits)**, **`GNFS`: 208 bits (63 digits)** (+ verified even-degree `d=4` GNFS at 160b).
- **Hardware / Toolchain:** Apple M1 Ultra (ARM64), Homebrew Clang 23.1.6 (`-std=c++20 -O3 -mcpu=native -Wall -Wextra -Werror`, 0 warnings), GMP 6.3.0.
- **Thread & RAM discipline:** All benchmarks strictly capped to **`<= 4` threads** (1T baselines + 4T runs) and **`< 2 GB` RAM**.

## 1. Montgomery (1995) Sparse Block Lanczos over $\mathbb{F}_2$ (`common/block_lanczos.hpp`)

Word-packed 64-wide sparse Block Lanczos with dual CSR($B$)/CSR($B^T$) matvecs, deterministic unit-lower-triangular row-mixer $L_1$ (preventing duplicate-row/self-orthogonal collapse in $B^T B$), exact Bunch-Kaufman 1×1 + 2×2 symmetric pivoting, 8-bit byte-LUT inner products/projections, and bit-exact 128-column $B Z = 0$ nullspace extraction. Automatic dense fallback for `< 512` reduced columns.

| Matrix ($M \times N$) | `nnz` | BL Iters | Null Vecs | BL `1T` | BL `4T` | 4T Speedup | Dense SGE `1T` | BL vs Dense |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1,000 × 1,100` | 25,873 | 16 | 48 | 5.52 ms | **6.07 ms** | 0.91× | 2.93 ms | **0.53×** |
| `2,500 × 2,600` | 61,434 | 40 | 48 | 16.43 ms | **17.04 ms** | 0.96× | 14.95 ms | **0.91×** |
| `5,000 × 5,100` | 120,736 | 79 | 48 | 37.67 ms | **37.68 ms** | 1.00× | 61.57 ms | **1.63×** |
| `10,000 × 10,100` | 239,204 | 159 | 48 | 102.47 ms | **100.65 ms** | 1.02× | 353.82 ms | **3.45×** |
| `20,000 × 20,100` | 476,200 | 317 | 48 | 333.00 ms | **223.72 ms** | 1.49× | — | — |
| `40,000 × 40,100` | 950,068 | 634 | 48 | 1.267 s | **757.70 ms** | 1.67× | — | — |
| `60,000 × 60,100` | 1,423,852 | 949 | 48 | 2.822 s | **1.607 s** | 1.76× | — | — |

- **Empirical Block Lanczos Scaling (5k–60k cols):** `1T` log-log slope = **`1.748`**, `4T` = **`1.490`** (confirming $O(\text{nnz} \cdot n / 64) \approx O(n^2)$ vs dense GE's $O(n^3)$, while memory stays $O(\text{nnz} + n) < 40\text{ MB}$ even at 60k cols).

## 2. Upgraded 512-Bit Deterministic `SIQS` + Block Lanczos (`engine2_subexp.cpp`)

Root-cause upgrades over V2: `UInt<8>`/`Mont512` + 256-bit `a, b` coefficients (lifting the 256b ceiling to ~400b+), Block Lanczos LA, dynamic overflow-free `log_scale` (fixing `uint8_t` wraparound past 240b and keeping 8-byte SWAR MSB scan always active), 4 KB sub-block parabolic thresholds inside 16 KB L1-hot blocks (262,144 bucketed prime capacity), SIMD-friendly Gray-code root updates, and a persistent `<= 4`-thread worker pool.

### 2A. 4-Thread `SIQS` Frontier Ladder (128b–280b Hard Safe Primes) & 1T Baselines

| Bits | Digits | Seeds | `K` | SGE Matrix (`C × R`) | BL Iters | Rel/s | Sieve | Cof | **LA (BL)** | **4T Total** | 1T Total | Peak RSS |
| ---: | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 39 | 3 | 829 | `617 × 694` | 10 | 100,627 | 4.42 ms | 4.61 ms | **5.31 ms** | **18.29 ms** | 20.42 ms | 6.9 MB |
| 144 | 44 | 3 | 1,683 | `1,163 × 1,287` | 19 | 78,563 | 12.35 ms | 10.14 ms | **12.37 ms** | **41.74 ms** | — | 11.7 MB |
| 160 | 48 | 3 | 3,271 | `2,019 × 2,253` | 32 | 88,530 | 25.94 ms | 13.99 ms | **18.34 ms** | **69.49 ms** | 122.04 ms | 17.4 MB |
| 176 | 53 | 3 | 4,739 | `3,586 × 3,776` | 57 | 25,852 | 64.48 ms | 123.05 ms | **37.38 ms** | **254.43 ms** | — | 27.7 MB |
| 192 | 58 | 3 | 7,687 | `5,978 × 6,224` | 95 | 14,090 | 210.50 ms | 341.90 ms | **70.01 ms** | **683.44 ms** | 1.865 s | 44.6 MB |
| 208 | 63 | 2 | 13,223 | `9,774 × 10,266` | 156 | 14,010 | 545.19 ms | 436.75 ms | **132.48 ms** | **1.211 s** | 3.676 s | 68.2 MB |
| 224 | 68 | 2 | 23,713 | `18,120 × 18,828` | 287 | 7,525 | 2.077 s | 1.106 s | **260.03 ms** | **3.635 s** | 11.12 s | 112.6 MB |
| 240 | 73 | 2 | 41,859 | `29,782 × 31,513` | 472 | 5,607 | 5.716 s | 1.773 s | **876.31 ms** | **8.690 s** | — | 171.1 MB |
| 256 | 77 | 2 | 73,150 | `51,418 × 54,350` | 814 | 3,109 | 19.10 s | 4.444 s | **1.629 s** | **25.78 s** | — | 280.3 MB |
| 272 | 82 | 1 | 125,777 | `81,205 × 87,592` | 1284 | 2,294 | 49.85 s | 4.992 s | **3.457 s** | **59.19 s** | — | 418.8 MB |
| 280 | 85 | 1 | 164,330 | `102,907 × 111,967` | 1627 | 2,263 | 65.99 s | 6.645 s | **7.211 s** | **81.33 s** | — | 532.7 MB |

- **64b 1T baseline (3 seeds):** `0.63 ms` (dense fallback for `< 512` cols).
- **4T `SIQS` Empirical Scaling (160b–280b):** $L_N[1/2, 0.7673]$ (`log T / log N` = `0.0838`).
- **Direct V2 → V3 Leap at 240b:** V2 (12T, dense GE) took `15.59 s` (`LA = 11.39 s`); V3 (4T, Block Lanczos) takes `8.690 s` (`LA = 876.31 ms`) — **1.79× faster total & 13.0× faster LA on 1/3 the threads!**

## 3. Native C++20 Deterministic `GNFS` (`engine4_gnfs.cpp`) & Honest `SIQS` vs `GNFS` Crossover

Full deterministic GNFS pipeline: squarefree smooth Kleinjung-style skewed base-$m$ + rotation search with Murphy-$\alpha$ scoring, RFB + AFB + 32 quadratic characters, 2D skewed Gauss-reduced special-$q$ lattice sieving with Franke-Kleinjung 2D stepping and 8-byte dual-side SWAR scanning, direct LP-column filtering (keeping 100% of `q-FF`, `q-PF`, `q-FP`, and `q-PP` relations), shared SGE + Block Lanczos over $\mathbb{F}_2$, and exact Product-Tree + Single-Inert-Prime Quadratic Hensel algebraic square root (supporting both odd and even degrees $d \in \{3, 4, 5\}$).

| Bits | Digits | Deg | `sgeC` | Special-$q$s | Poly | Sieve | Cof | LA (BL) | Alg Sqrt | **GNFS 4T Total** | **SIQS 4T Total** | `GNFS / SIQS` | Peak RSS |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 39 | 3 | 1,858 | 230 | 25.63 ms | 491.96 ms | 103.94 ms | 13.76 ms | 9.31 ms | **674.03 ms** | **18.29 ms** | **36.86×** | 20.9 MB |
| 144 | 44 | 3 | 3,018 | 160 | 23.85 ms | 543.44 ms | 206.37 ms | 27.55 ms | 12.45 ms | **858.30 ms** | **41.74 ms** | **20.56×** | 33.5 MB |
| 160 | 48 | 3 | 4,770 | 308 | 29.59 ms | 2.529 s | 378.66 ms | 46.40 ms | 36.44 ms | **3.116 s** | **69.49 ms** | **44.84×** | 47.9 MB |
| 176 | 53 | 3 | 10,546 | 152 | 25.01 ms | 2.901 s | 1.515 s | 283.21 ms | 76.28 ms | **4.996 s** | **254.43 ms** | **19.64×** | 168.5 MB |
| 192 | 58 | 3 | 10,846 | 410 | 34.40 ms | 8.135 s | 1.996 s | 237.84 ms | 84.61 ms | **10.73 s** | **683.44 ms** | **15.70×** | 183.2 MB |
| 208 | 63 | 3 | 18,370 | 1,620 | 37.35 ms | 33.90 s | 4.808 s | 349.07 ms | 311.69 ms | **40.25 s** | **1.211 s** | **33.23×** | 254.9 MB |

- **Even-degree (`d=4`) end-to-end GNFS verification at 160b:** `ad=665`, `sgeC=4,568`, `LA=44.80 ms`, `Alg Sqrt=28.44 ms` (`61321`-bit Hensel lift), **Total = `6.527 s`** (**VERIFIED** `p * q == N`, prime `p, q`).
- **Empirical Scaling Slopes (4T):**
  - `SIQS` (160b–280b): $L_N[1/2, 0.7673]$ (`log T / log N` = `0.0838`)
  - `GNFS` (144b–208b): $L_N[1/3, 1.4647]$ (`log T / log N` = `0.0805`)
- **Honest Crossover Analysis:** Across the entire 128b–208b window measured live, `SIQS` remains decisively faster than `GNFS` (`15.7×`–`44.8×` faster), matching textbook factoring theory where `GNFS` carries dual factor bases, larger combined norms, and higher per-candidate overhead below ~100 decimal digits. Even in this low-bit regime, `GNFS` already exhibits a shallower empirical growth slope (`log T / log N = 0.0805` vs `SIQS`'s `0.0838`). Extrapolating our measured 4T $L_N[1/2, 0.7673]$ and $L_N[1/3, 1.4647]$ fits places **this engine's** `SIQS → GNFS` crossover at **~507 bits (~153 decimal digits)** — higher than production CADO-NFS/msieve (~315–350 bits / ~95–105 digits) because `SIQS` here already runs full 2LP + L1-hot bucketed Gray-code sieving, whereas `GNFS` currently uses 1LP per side (`q-FF/q-PF/q-FP/q-PP`) and base-$m$ degree-3 polynomial search rather than 2LP-R/2LP-A + Kleinjung degree-4/5 non-monic polynomial optimization.

## 4. Verified High-Bit Semiprime Factorization Records (100% Exact `p * q == N` & Prime `p, q`)

### SIQS 256-Bit (77-Digit) Safe-Prime Semiprime (4T)

- `N` (256 bits, 77 digits) = `68609707675340800938516132178328301750613141166157899825675489813828790578833`
- `p` = `233093421340842865606298900310198847679` (verified prime)
- `q` = `294344247386611843431368212306229988527` (verified prime)
- Wall time (4T): **25.99 s** (`B=1,958,469`, `K=73,034`, `SGE=51,197×54,156`, `BL=810 iters` in **1.862 s**, peak RSS **`264.2 MB`**).

### SIQS 272-Bit (82-Digit) Sub-Minute Safe-Prime Semiprime (4T)

- `N` (272 bits, 82 digits) = `4496405802211134730306593238438923491233770804547962002879688578617035281035684357`
- `p` = `59671915863255773595212518479410904436499` (verified prime)
- `q` = `75352127330972631918430262350394876235143` (verified prime)
- Wall time (4T): **59.19 s** (`B=3,517,338`, `K=125,777`, `SGE=81,205×87,592`, `BL=1284 iters` in **3.457 s**, peak RSS **`418.8 MB`**).

### SIQS 280-Bit (85-Digit) Safe-Prime Semiprime Frontier Record (4T)

- `N` (280 bits, 85 digits) = `1151079885366050490958487869040364413643937412902867518792188490194401080897656172889`
- `p` = `954750653812092377523400295670574470929543` (verified prime)
- `q` = `1205634037295562110694884197606318019713823` (verified prime)
- Wall time (4T): **81.33 s** (`B=4,687,252`, `K=164,330`, `SGE=102,907×111,967`, `BL=1627 iters` in **7.211 s**, peak RSS **`532.7 MB`**).

### GNFS 208-Bit (63-Digit) Safe-Prime Semiprime Record (4T)

- `N` (208 bits, 63 digits) = `243750646956686981562669317676563853770797026208703975202193189`
- `p` = `13893450578501395321267777703447` (verified prime)
- `q` = `17544284307158699240170014653987` (verified prime)
- Wall time (4T): **40.25 s** (`d=3`, `a_d=3451`, `SGE=18,370×18,606`, `BL=291 iters` in **349.07 ms**, `Hensel Alg Sqrt` in **311.69 ms**, peak RSS **`254.9 MB`**).

