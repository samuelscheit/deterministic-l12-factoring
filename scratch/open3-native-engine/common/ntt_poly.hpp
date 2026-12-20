#pragma once

#include "mont128.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

namespace open3 {

// =============================================================================
// 62-bit Lazy-Reduction Montgomery Arithmetic + Bit-Reversal-Free Radix-2 NTT
// =============================================================================

struct Mont64NTT {
    u64 P;
    u64 P2;      // 2 * P
    u64 neg_inv; // -P^(-1) mod 2^64
    u64 r_mod;   // 2^64 mod P
    u64 r2_mod;  // 2^128 mod P
    u64 r3_mod;  // 2^192 mod P
    u64 prim_root;

    // Bit-reversed twiddle tables for DIF forward / DIT inverse NTT
    // fwd_roots[k] (1 <= k < cap/2) holds w_k in Montgomery form (< P)
    std::vector<u64> fwd_roots;
    std::vector<u64> inv_roots;
    size_t max_len = 0;

    Mont64NTT() : P(0), P2(0), neg_inv(0), r_mod(0), r2_mod(0), r3_mod(0), prim_root(0) {}

    Mont64NTT(u64 mod, u64 g) : P(mod), P2(2 * mod), prim_root(g) {
        u64 inv = 1;
        for (int i = 0; i < 6; ++i) inv *= 2ULL - P * inv;
        neg_inv = -inv;
        r_mod = (u64)((u128)(-P) % P);
        r2_mod = (u64)(((u128)r_mod * r_mod) % P);
        r3_mod = (u64)(((u128)r2_mod * r_mod) % P);
        ensure_roots(1024);
    }

    // Reduce arbitrary u64 into [0, 2P) in 2 branchless subtracts (valid since 4P > 2^64 - P)
    inline u64 reduce_u64_to_2P(u64 x) const {
        if (x >= P2) x -= P2;
        if (x >= P2) x -= P2;
        return x;
    }

    // Zero-division conversion of arbitrary u128 a -> (a * 2^64 mod P) in [0, 2P) for ntt_dif!
    inline u64 to_mont_u128_lazy(u128 a) const {
        u64 lo = reduce_u64_to_2P((u64)a);
        u64 hi = (u64)(a >> 64);
        u64 t0 = mul_lazy(lo, r2_mod); // < 2P
        if (hi == 0) return t0;
        u64 t1 = mul_lazy(reduce_u64_to_2P(hi), r3_mod); // < 2P
        u64 s = t0 + t1;
        return s >= P2 ? s - P2 : s;
    }

    // Lazy Montgomery multiplication: inputs a < 4P, b < P => output < 2P
    // Valid since 4P^2 < P * 2^64 whenever P < 2^62.
    inline u64 mul_lazy(u64 a, u64 b) const {
        u128 t = (u128)a * b;
        u64 m = (u64)t * neg_inv;
        return (u64)((t + (u128)m * P) >> 64);
    }

    inline u64 mul(u64 a, u64 b) const {
        u64 u = mul_lazy(a, b);
        return u >= P ? u - P : u;
    }

    inline u64 to_mont(u64 x) const {
        if (x >= P) x %= P;
        return mul(x, r2_mod);
    }

    inline u64 from_mont(u64 x) const {
        u128 t = (u128)x;
        u64 m = (u64)t * neg_inv;
        u64 u = (u64)((t + (u128)m * P) >> 64);
        return u >= P ? u - P : u;
    }

    inline u64 pow_mont(u64 base_m, u64 exp) const {
        u64 res = r_mod;
        while (exp) {
            if (exp & 1) res = mul(res, base_m);
            exp >>= 1;
            if (exp) base_m = mul(base_m, base_m);
        }
        return res;
    }

    void ensure_roots(size_t n) {
        if (n <= max_len) return;
        size_t sz = std::max<size_t>(max_len, 2);
        while (sz < n) sz <<= 1;
        fwd_roots.resize(sz);
        inv_roots.resize(sz);
        // Layout: for stage half-size h (1, 2, 4, ..., sz/2),
        // roots for stage h sit at indices [h .. 2*h - 1] in natural order:
        //   w_h^0, w_h^1, ..., w_h^{h-1}, where w_h is a primitive (2h)-th root of unity!
        // With standard Cooley-Tukey / Gentleman-Sande bit-reversed block ordering:
        // Even cleaner: store per-block roots in bit-reversed order!
        // Let's use the standard bit-reversed block root table (Albrecht/Harvey/AtCoder):
        //   fwd_roots[k] for block k at stage with len = 2*m:
        //   At stage (m), block idx b in [0, n/(2m)) multiplies by w_m^bitrev(b)!
        // Wait: using standard per-stage natural roots WITH Gentleman-Sande DIF:
        //   DIF (len = n down to 2, half = len/2):
        //     for j in 0..half-1:
        //       u = a[i+j], v = a[i+j+half]
        //       a[i+j] = u + v, a[i+j+half] = (u - v) * w_{len}^j
        //   DIT (len = 2 up to n, half = len/2):
        //     for j in 0..half-1:
        //       u = a[i+j], t = a[i+j+half] * w_{len}^{-j}
        //       a[i+j] = u + t, a[i+j+half] = u - t
        // Notice DIF followed by pointwise mul followed by DIT needs ZERO bit-reversal!
        // Proof: DIF outputs X[bitrev(k)], pointwise mul computes X[bitrev(k)]*Y[bitrev(k)],
        // and DIT is the EXACT adjoint/inverse of DIF (each stage reverses DIF's butterfly)!
        u64 g_m = to_mont(prim_root);
        for (size_t h = 1; h < sz; h <<= 1) {
            u64 w = pow_mont(g_m, (P - 1) / (2 * h));
            u64 wi = pow_mont(w, 2 * h - 1);
            u64 cur = r_mod, curi = r_mod;
            for (size_t j = 0; j < h; ++j) {
                fwd_roots[h + j] = cur;
                inv_roots[h + j] = curi;
                cur = mul(cur, w);
                curi = mul(curi, wi);
            }
        }
        max_len = sz;
    }

    // DIF Forward NTT: input in [0, 2P), output in [0, 2P) in bit-reversed order.
    void ntt_dif(u64* a, size_t n) {
        if (n <= 1) return;
        ensure_roots(n);
        const u64 p2 = P2;
        for (size_t half = n >> 1; half >= 1; half >>= 1) {
            const u64* w = fwd_roots.data() + half;
            const size_t step = half << 1;
            for (size_t i = 0; i < n; i += step) {
                u64* __restrict x = a + i;
                u64* __restrict y = a + i + half;
                for (size_t j = 0; j < half; ++j) {
                    u64 u = x[j];
                    u64 v = y[j];
                    u64 s = u + v;
                    if (s >= p2) s -= p2;
                    u64 d = u + p2 - v; // in (0, 4P)
                    x[j] = s;
                    y[j] = mul_lazy(d, w[j]); // in [0, 2P)
                }
            }
        }
    }

    // DIT Inverse NTT: bit-reversed input in [0, 2P), outputs standard-order
    // values in [0, P) already multiplied by 1/n (and converted OUT of Montgomery if desired).
    // If out_standard == true: divides by n AND converts from Mont form (i.e. multiplies by n^{-1} mod P in standard form).
    void intt_dit(u64* a, size_t n, bool out_standard = true) {
        if (n <= 1) {
            if (n == 1) {
                if (out_standard) a[0] = from_mont(a[0]);
                else if (a[0] >= P) a[0] -= P;
            }
            return;
        }
        ensure_roots(n);
        const u64 p2 = P2;
        for (size_t half = 1; half < n; half <<= 1) {
            const u64* wi = inv_roots.data() + half;
            const size_t step = half << 1;
            for (size_t i = 0; i < n; i += step) {
                u64* __restrict x = a + i;
                u64* __restrict y = a + i + half;
                for (size_t j = 0; j < half; ++j) {
                    u64 u = x[j];
                    u64 t = mul_lazy(y[j], wi[j]); // in [0, 2P)
                    u64 s = u + t;
                    if (s >= p2) s -= p2;
                    u64 d = (u >= t) ? (u - t) : (u + p2 - t);
                    x[j] = s;
                    y[j] = d;
                }
            }
        }
        u64 inv_n = modinv_u64((u64)n, P);
        // If input to INTT was in Montgomery form (A_m * B_m * R^{-1} = (AB)_m),
        // multiplying by inv_n (standard) via mul_lazy computes (AB * R) * inv_n * R^{-1} = AB / n (standard)!
        // If out_standard == false, multiply by to_mont(inv_n) to stay in Mont form.
        u64 scale = out_standard ? inv_n : to_mont(inv_n);
        for (size_t i = 0; i < n; ++i) {
            u64 v = mul(a[i], scale);
            a[i] = v;
        }
    }
};

// =============================================================================
// 5-Prime 62-bit NTT Engine + Adaptive Garner CRT Mod N (Exact for ALL N < 2^128)
// =============================================================================

struct PolyEngine {
    static constexpr int MAX_PRIMES = 5;
    static constexpr std::array<u64, MAX_PRIMES> PRIMES = {
        4611685941117976577ULL, // P0 = 0x3fffffee00000001, g=3,  2^33 | P0-1
        4611685692009873409ULL, // P1 = 0x3fffffb400000001, g=19, 2^34 | P1-1
        4611685606110527489ULL, // P2 = 0x3fffffa000000001, g=3,  2^37 | P2-1
        4611685318347718657ULL, // P3 = 0x3fffff5d00000001, g=5,  2^32 | P3-1
        4611685232448372737ULL  // P4 = 0x3fffff4900000001, g=3,  2^32 | P4-1
    };
    static constexpr std::array<u64, MAX_PRIMES> ROOTS = {3, 19, 3, 5, 3};

    Mont128 mont;
    int n_bits;
    std::array<Mont64NTT, MAX_PRIMES> ntts;

    // Precomputed Garner inverses: inv_p[i][j] = P_j^(-1) mod P_i for j < i (in Mont form of P_i)
    u64 inv_p_m[MAX_PRIMES][MAX_PRIMES];
    // Precomputed prefix products in Mont128 form: C_mont[i] = (prod_{j < i} P_j) * R mod N
    u128 C_mont[MAX_PRIMES];

    // Reusable scratch buffers to minimize heap allocations
    std::vector<u64> buf_a[MAX_PRIMES];
    std::vector<u64> buf_b[MAX_PRIMES];
    std::vector<u64> buf_c[MAX_PRIMES];
    std::vector<u128> sb_a, sb_b;

    explicit PolyEngine(const Mont128& m) : mont(m), n_bits(bit_length_u128(m.N)) {
        for (int i = 0; i < MAX_PRIMES; ++i) {
            ntts[i] = Mont64NTT(PRIMES[i], ROOTS[i]);
        }
        for (int i = 0; i < MAX_PRIMES; ++i) {
            for (int j = 0; j < i; ++j) {
                u64 inv = modinv_u64(PRIMES[j] % PRIMES[i], PRIMES[i]);
                inv_p_m[i][j] = ntts[i].to_mont(inv);
            }
        }
        C_mont[0] = mont.r_mod;
        for (int i = 1; i < MAX_PRIMES; ++i) {
            C_mont[i] = mont.mul(C_mont[i - 1], mont.to_mont(PRIMES[i - 1] % mont.N));
        }
    }

    inline int choose_num_primes(size_t min_len) const {
        int max_bits = 2 * n_bits + bit_length_u64(min_len) + 1;
        if (max_bits <= 184) return 3;
        if (max_bits <= 246) return 4;
        return 5;
    }

    inline u128 garner_to_modN(const u64 r[MAX_PRIMES], int k) const {
        u64 v[MAX_PRIMES];
        v[0] = r[0];
        if (k >= 2) {
            // v1 = (r1 - v0) * P0^(-1) mod P1
            u64 P1 = PRIMES[1];
            u64 v0_m1 = v[0] >= P1 ? v[0] - P1 : v[0];
            u64 d = r[1] >= v0_m1 ? (r[1] - v0_m1) : (r[1] + P1 - v0_m1);
            v[1] = ntts[1].mul(d, inv_p_m[1][0]);
        }
        if (k >= 3) {
            u64 P2 = PRIMES[2];
            u64 t = v[0] >= P2 ? v[0] - P2 : v[0];
            u64 d = r[2] >= t ? (r[2] - t) : (r[2] + P2 - t);
            d = ntts[2].mul(d, inv_p_m[2][0]);
            t = v[1] >= P2 ? v[1] - P2 : v[1];
            d = d >= t ? (d - t) : (d + P2 - t);
            v[2] = ntts[2].mul(d, inv_p_m[2][1]);
        }
        if (k >= 4) {
            u64 P3 = PRIMES[3];
            u64 t = v[0] >= P3 ? v[0] - P3 : v[0];
            u64 d = r[3] >= t ? (r[3] - t) : (r[3] + P3 - t);
            d = ntts[3].mul(d, inv_p_m[3][0]);
            t = v[1] >= P3 ? v[1] - P3 : v[1];
            d = d >= t ? (d - t) : (d + P3 - t);
            d = ntts[3].mul(d, inv_p_m[3][1]);
            t = v[2] >= P3 ? v[2] - P3 : v[2];
            d = d >= t ? (d - t) : (d + P3 - t);
            v[3] = ntts[3].mul(d, inv_p_m[3][2]);
        }
        if (k >= 5) {
            u64 P4 = PRIMES[4];
            u64 t = v[0] >= P4 ? v[0] - P4 : v[0];
            u64 d = r[4] >= t ? (r[4] - t) : (r[4] + P4 - t);
            d = ntts[4].mul(d, inv_p_m[4][0]);
            t = v[1] >= P4 ? v[1] - P4 : v[1];
            d = d >= t ? (d - t) : (d + P4 - t);
            d = ntts[4].mul(d, inv_p_m[4][1]);
            t = v[2] >= P4 ? v[2] - P4 : v[2];
            d = d >= t ? (d - t) : (d + P4 - t);
            d = ntts[4].mul(d, inv_p_m[4][2]);
            t = v[3] >= P4 ? v[3] - P4 : v[3];
            d = d >= t ? (d - t) : (d + P4 - t);
            v[4] = ntts[4].mul(d, inv_p_m[4][3]);
        }
        // Reconstruct sum_{i=0}^{k-1} v[i] * prod_{j<i} P_j mod N directly in standard form!
        const u128 N = mont.N;
        u128 acc = (v[0] >= N) ? (v[0] % N) : (u128)v[0];
        for (int i = 1; i < k; ++i) {
            u128 vi = (v[i] >= N) ? (v[i] % N) : (u128)v[i];
            acc = mont.add(acc, mont.mul(vi, C_mont[i]));
        }
        return acc;
    }

    static size_t next_pow2(size_t n) {
        size_t s = 1;
        while (s < n) s <<= 1;
        return s;
    }

    static void poly_trim(std::vector<u128>& a) {
        while (a.size() > 1 && a.back() == 0) a.pop_back();
    }

    // Standard polynomial multiplication in (Z/NZ)[X] (standard [0, N-1] representation)
    std::vector<u128> poly_mul(const std::vector<u128>& a, const std::vector<u128>& b) {
        size_t la = a.size(), lb = b.size();
        if (la == 0 || lb == 0) return {};
        size_t out_len = la + lb - 1;
        std::vector<u128> res(out_len, 0);

        if (std::min(la, lb) <= 40) {
            // Schoolbook in Montgomery domain using reusable scratch buffers (zero temp allocs)
            sb_a.resize(la);
            sb_b.resize(lb);
            for (size_t i = 0; i < la; ++i) sb_a[i] = mont.to_mont(a[i]);
            for (size_t j = 0; j < lb; ++j) sb_b[j] = mont.to_mont(b[j]);
            for (size_t i = 0; i < la; ++i) {
                u128 ai = sb_a[i];
                if (!ai) continue;
                for (size_t j = 0; j < lb; ++j) {
                    res[i + j] = mont.add(res[i + j], mont.mul(ai, sb_b[j]));
                }
            }
            for (size_t i = 0; i < out_len; ++i) res[i] = mont.from_mont(res[i]);
            return res;
        }

        int k = choose_num_primes(std::min(la, lb));
        size_t L = next_pow2(out_len);

        for (int p = 0; p < k; ++p) {
            const u64 P = PRIMES[p];
            auto& ba = buf_a[p];
            auto& bb = buf_b[p];
            ba.assign(L, 0);
            bb.assign(L, 0);
            auto& ntt = ntts[p];
            for (size_t i = 0; i < la; ++i) ba[i] = ntt.to_mont_u128_lazy(a[i]);
            for (size_t i = 0; i < lb; ++i) bb[i] = ntt.to_mont_u128_lazy(b[i]);
            ntt.ntt_dif(ba.data(), L);
            ntt.ntt_dif(bb.data(), L);
            for (size_t i = 0; i < L; ++i) {
                u64 bv = bb[i] >= P ? bb[i] - P : bb[i];
                ba[i] = ntt.mul_lazy(ba[i], bv);
            }
            ntt.intt_dit(ba.data(), L, true);
        }

        u64 r[MAX_PRIMES];
        for (size_t i = 0; i < out_len; ++i) {
            for (int p = 0; p < k; ++p) r[p] = buf_a[p][i];
            res[i] = garner_to_modN(r, k);
        }
        return res;
    }

    // Dual middle-product step for BLS Transposed Multipoint Evaluation:
    // Given Y (length n_u = n_L + n_R), Q_R (length n_R + 1), Q_L (length n_L + 1),
    // computes simultaneously:
    //   out_L[i] = sum_{j=0}^{n_R} Y[i + j] * Q_R[j]  (0 <= i < n_L)
    //   out_R[i] = sum_{j=0}^{n_L} Y[i + j] * Q_L[j]  (0 <= i < n_R)
    // Sharing ONE forward NTT of Y of size next_pow2(n_u) (half-size cyclic NTT!).
    void bls_split_step(
        const std::vector<u128>& Y,
        const std::vector<u128>& Q_R, size_t n_L,
        const std::vector<u128>& Q_L, size_t n_R,
        std::vector<u128>& out_L,
        std::vector<u128>& out_R
    ) {
        const size_t n_u = n_L + n_R;
        assert(Y.size() == n_u);
        assert(Q_R.size() == n_R + 1);
        assert(Q_L.size() == n_L + 1);
        out_L.resize(n_L);
        out_R.resize(n_R);

        if (n_u <= 80) {
            u128 Ym[80], Qm[81];
            for (size_t i = 0; i < n_u; ++i) Ym[i] = mont.to_mont(Y[i]);
            for (size_t j = 0; j <= n_R; ++j) Qm[j] = mont.to_mont(Q_R[j]);
            for (size_t i = 0; i < n_L; ++i) {
                u128 acc = 0;
                for (size_t j = 0; j <= n_R; ++j) acc = mont.add(acc, mont.mul(Ym[i + j], Qm[j]));
                out_L[i] = mont.from_mont(acc);
            }
            for (size_t j = 0; j <= n_L; ++j) Qm[j] = mont.to_mont(Q_L[j]);
            for (size_t i = 0; i < n_R; ++i) {
                u128 acc = 0;
                for (size_t j = 0; j <= n_L; ++j) acc = mont.add(acc, mont.mul(Ym[i + j], Qm[j]));
                out_R[i] = mont.from_mont(acc);
            }
            return;
        }

        int k = choose_num_primes(std::max(n_L, n_R) + 1);
        size_t L = next_pow2(n_u);

        for (int p = 0; p < k; ++p) {
            const u64 P = PRIMES[p];
            auto& ntt = ntts[p];
            auto& by = buf_a[p];
            auto& bqr = buf_b[p];
            auto& bql = buf_c[p];

            by.assign(L, 0);
            for (size_t i = 0; i < n_u; ++i) by[i] = ntt.to_mont_u128_lazy(Y[i]);
            ntt.ntt_dif(by.data(), L);

            // Reversed Q_R of length n_R + 1
            bqr.assign(L, 0);
            for (size_t j = 0; j <= n_R; ++j) bqr[j] = ntt.to_mont_u128_lazy(Q_R[n_R - j]);
            ntt.ntt_dif(bqr.data(), L);
            for (size_t i = 0; i < L; ++i) {
                u64 yv = by[i] >= P ? by[i] - P : by[i];
                bqr[i] = ntt.mul_lazy(bqr[i], yv);
            }
            ntt.intt_dit(bqr.data(), L, true);

            // Reversed Q_L of length n_L + 1
            bql.assign(L, 0);
            for (size_t j = 0; j <= n_L; ++j) bql[j] = ntt.to_mont_u128_lazy(Q_L[n_L - j]);
            ntt.ntt_dif(bql.data(), L);
            for (size_t i = 0; i < L; ++i) {
                u64 yv = by[i] >= P ? by[i] - P : by[i];
                bql[i] = ntt.mul_lazy(bql[i], yv);
            }
            ntt.intt_dit(bql.data(), L, true);
        }

        u64 r[MAX_PRIMES];
        for (size_t i = 0; i < n_L; ++i) {
            for (int p = 0; p < k; ++p) r[p] = buf_b[p][n_R + i];
            out_L[i] = garner_to_modN(r, k);
        }
        for (size_t i = 0; i < n_R; ++i) {
            for (int p = 0; p < k; ++p) r[p] = buf_c[p][n_L + i];
            out_R[i] = garner_to_modN(r, k);
        }
    }

    // Power series inversion: f(t)^(-1) mod t^k where f[0] == 1
    std::vector<u128> poly_inv_mod_tk(const std::vector<u128>& f, size_t k) {
        std::vector<u128> g = {1};
        size_t m = 1;
        while (m < k) {
            size_t m2 = std::min(2 * m, k);
            std::vector<u128> f_sub(f.begin(), f.begin() + std::min(f.size(), m2));
            auto fg = poly_mul(f_sub, g);
            if (fg.size() > m2) fg.resize(m2);
            std::vector<u128> two_minus_fg(fg.size());
            for (size_t i = 0; i < fg.size(); ++i) {
                two_minus_fg[i] = mont.neg(fg[i]);
            }
            two_minus_fg[0] = mont.add(two_minus_fg[0], 2 % mont.N);
            g = poly_mul(g, two_minus_fg);
            if (g.size() > m2) g.resize(m2);
            m = m2;
        }
        g.resize(k, 0);
        return g;
    }

    // Build product polynomial prod_{i=0}^{n-1} (X - roots[i]) mod N
    std::vector<u128> build_product_poly(const std::vector<u128>& roots) {
        size_t n = roots.size();
        if (n == 0) return {1};
        std::vector<std::vector<u128>> level(n);
        for (size_t i = 0; i < n; ++i) {
            level[i] = {mont.neg(roots[i] % mont.N), 1};
        }
        while (level.size() > 1) {
            size_t sz = level.size();
            std::vector<std::vector<u128>> nxt;
            nxt.reserve((sz + 1) / 2);
            for (size_t i = 0; i + 1 < sz; i += 2) {
                nxt.push_back(poly_mul(level[i], level[i + 1]));
            }
            if (sz & 1) nxt.push_back(std::move(level.back()));
            level = std::move(nxt);
        }
        return level[0];
    }

    // Horner evaluation for small point counts / degrees
    std::vector<u128> horner_eval(const std::vector<u128>& F, const std::vector<u128>& pts) {
        size_t nF = F.size();
        std::vector<u128> Fm(nF);
        for (size_t i = 0; i < nF; ++i) Fm[i] = mont.to_mont(F[i]);
        std::vector<u128> out(pts.size());
        for (size_t idx = 0; idx < pts.size(); ++idx) {
            u128 xm = mont.to_mont(pts[idx]);
            u128 acc = 0;
            for (size_t i = nF; i-- > 0;) {
                acc = mont.add(mont.mul(acc, xm), Fm[i]);
            }
            out[idx] = mont.from_mont(acc);
        }
        return out;
    }

    // Single-batch Bostan-Lecerf-Schost (2003) Transposed Multipoint Evaluation
    // Evaluates F(X) at all pts[0..m-1] mod N in O((deg F + m) log^2 m) with ONLY 1 Newton inversion!
    std::vector<u128> bls_eval_batch(const std::vector<u128>& F, const std::vector<u128>& pts) {
        const size_t m = pts.size();
        const size_t nF = F.size();
        if (m == 0) return {};
        if (nF == 0) return std::vector<u128>(m, 0);
        if (m <= 32 || nF <= 32) return horner_eval(F, pts);

        // 1. Build reversed subproduct tree Q_u(t) = prod_{i in u} (1 - x_i * t)
        // Stored as binary heap / recursive flat arrays of size 4*m
        std::vector<std::vector<u128>> Q(4 * m);
        auto build_tree = [&](auto&& self, size_t node, size_t l, size_t r) -> void {
            if (r - l == 1) {
                Q[node] = {1, mont.neg(pts[l] % mont.N)};
                return;
            }
            size_t mid = l + ((r - l) >> 1);
            self(self, node << 1, l, mid);
            self(self, (node << 1) | 1, mid, r);
            Q[node] = poly_mul(Q[node << 1], Q[(node << 1) | 1]);
        };
        build_tree(build_tree, 1, 0, m);

        // 2. Single Newton inversion of Q[1](t) mod t^K where K = max(m, nF - m)
        const size_t k_rem = (nF > m) ? (nF - m) : 0;
        const size_t inv_len = std::max(m, k_rem);
        std::vector<u128> I = poly_inv_mod_tk(Q[1], inv_len);

        // 3. Reduce F mod M_root (where M_root = rev_m(Q[1])) if deg(F) >= m
        std::vector<u128> F_red(m, 0);
        if (nF > m) {
            std::vector<u128> F_rev(k_rem);
            for (size_t i = 0; i < k_rem; ++i) F_rev[i] = F[nF - 1 - i];
            std::vector<u128> I_rem(I.begin(), I.begin() + k_rem);
            auto q_rev = poly_mul(F_rev, I_rem);
            q_rev.resize(k_rem);
            std::vector<u128> q(k_rem);
            for (size_t i = 0; i < k_rem; ++i) q[i] = q_rev[k_rem - 1 - i];
            std::vector<u128> M_root(m + 1);
            for (size_t i = 0; i <= m; ++i) M_root[i] = Q[1][m - i];
            auto qM = poly_mul(q, M_root);
            for (size_t i = 0; i < m; ++i) {
                u128 sub_v = (i < qM.size()) ? qM[i] : 0;
                F_red[i] = mont.sub(F[i], sub_v);
            }
        } else {
            for (size_t i = 0; i < nF; ++i) F_red[i] = F[i];
        }

        // 4. Root transposed projection:
        //    P_root^*[i] = sum_{j=0}^{m-1-i} F_red[i+j] * I[j]
        //                = (rev_{m-1}(F_red) * I[0..m-1])[m-1-i]
        std::vector<u128> F_red_rev(m);
        for (size_t i = 0; i < m; ++i) F_red_rev[i] = F_red[m - 1 - i];
        I.resize(m);
        auto prod_root = poly_mul(F_red_rev, I);
        std::vector<u128> P_root(m);
        for (size_t i = 0; i < m; ++i) P_root[i] = prod_root[m - 1 - i];

        // 5. Top-down BLS middle-product descent (zero divisions!)
        std::vector<u128> out(m);
        auto descend = [&](auto&& self, size_t node, size_t l, size_t r, std::vector<u128>&& Pu) -> void {
            if (r - l == 1) {
                out[l] = Pu[0];
                return;
            }
            size_t mid = l + ((r - l) >> 1);
            size_t n_L = mid - l;
            size_t n_R = r - mid;
            std::vector<u128> PL, PR;
            bls_split_step(Pu, Q[(node << 1) | 1], n_L, Q[node << 1], n_R, PL, PR);
            // Free memory eagerly
            std::vector<u128>().swap(Pu);
            std::vector<u128>().swap(Q[node << 1]);
            std::vector<u128>().swap(Q[(node << 1) | 1]);
            self(self, node << 1, l, mid, std::move(PL));
            self(self, (node << 1) | 1, mid, r, std::move(PR));
        };
        std::vector<u128>().swap(Q[1]);
        descend(descend, 1, 0, m, std::move(P_root));
        return out;
    }

    // Multipoint evaluation with equal-sized chunking when |pts| >> deg(F)
    // Keeping every chunk >= nF avoids the extra poly_rem_monic step completely!
    std::vector<u128> multipoint_eval(const std::vector<u128>& F, const std::vector<u128>& pts) {
        const size_t m = pts.size();
        const size_t nF = F.size();
        if (m == 0) return {};
        if (m <= 32 || nF <= 32) return horner_eval(F, pts);
        const size_t target_chunk = std::max<size_t>(256, 2 * nF);
        if (m <= target_chunk) return bls_eval_batch(F, pts);

        size_t n_chunks = std::max<size_t>(1, m / target_chunk);
        size_t base_sz = m / n_chunks;
        size_t rem = m % n_chunks;
        std::vector<u128> out(m);
        size_t off = 0;
        for (size_t c = 0; c < n_chunks; ++c) {
            size_t cnt = base_sz + (c < rem ? 1 : 0);
            std::vector<u128> sub(pts.begin() + (ptrdiff_t)off, pts.begin() + (ptrdiff_t)(off + cnt));
            auto vals = bls_eval_batch(F, sub);
            std::copy(vals.begin(), vals.end(), out.begin() + (ptrdiff_t)off);
            off += cnt;
        }
        return out;
    }
};

} // namespace open3
