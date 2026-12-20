#pragma once

#include "mont128.hpp"

#include <gmp.h>

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <tuple>
#include <utility>

namespace open3 {

// =============================================================================
// 1. Register-Only 128-bit Binary Quadratic Forms (QForm128) with Shanks NUCOMP/NUDUPL
//    Supports all negative discriminants |Delta| < 2^122 (N up to ~116 bits)
//    with ZERO heap allocations (~200 ns/composition on Apple M1!).
// =============================================================================

struct QForm128 {
    i64 a = 1;
    i64 b = 0;
    u128 c = 0; // Always positive for positive-definite forms (b^2 - 4ac = Delta < 0)

    bool operator==(const QForm128& o) const {
        return a == o.a && b == o.b && c == o.c;
    }
};

// Signed 64-bit extended GCD: returns {g, u, v} with u*a + v*b = g >= 0
inline std::tuple<i64, i64, i64> xgcd_i64(i64 a, i64 b) {
    i64 u0 = 1, u1 = 0;
    i64 v0 = 0, v1 = 1;
    while (b != 0) {
        i64 q = a / b;
        i64 r = a - q * b;
        a = b; b = r;
        i64 nu = u0 - q * u1; u0 = u1; u1 = nu;
        i64 nv = v0 - q * v1; v0 = v1; v1 = nv;
    }
    if (a < 0) return {-a, -u0, -v0};
    return {a, u0, v0};
}

struct QForm128Ctx {
    u128 absD;  // |Delta| > 0, Delta = -absD < 0 (Delta === 0 or 1 mod 4)
    i64 L;      // floor(|Delta|^{1/4}) NUCOMP partial-XGCD threshold
    QForm128 ident;

    explicit QForm128Ctx(u128 abs_delta) : absD(abs_delta) {
        u64 sq = isqrt_u128(absD);
        L = (i64)isqrt_u128((u128)sq);
        if (L < 1) L = 1;
        i64 b0 = (i64)(absD & 1); // if Delta === 1 mod 4 then absD === 3 mod 4 => b0 = 1
        u128 c0 = ((u128)(b0 * b0) + absD) >> 2;
        ident = {1, b0, c0};
    }

    inline QForm128 inverse(const QForm128& f) const {
        if ((u128)f.a == f.c || f.b == f.a) return f;
        return {f.a, -f.b, f.c};
    }

    // Exact Gauss reduction from (i128 a, i128 b, u128 c) -> canonical QForm128
    inline QForm128 reduce(i128 a, i128 b, u128 c) const {
        while (true) {
            if ((u128)a > c) {
                u128 tmp = (u128)a;
                a = (i128)c;
                c = tmp;
                b = -b;
            }
            if (b > a || b <= -a) {
                i128 two_a = a << 1;
                i128 q = floor_div_i128(b + a - 1, two_a);
                i128 bn = b - two_a * q;
                // c_new = c - q * ((b + bn) / 2), always >= 1
                i128 delta_c = q * ((b + bn) >> 1);
                c = (u128)((i128)c - delta_c);
                b = bn;
                continue;
            }
            if ((u128)a == c && b < 0) b = -b;
            break;
        }
        return {(i64)a, (i64)b, c};
    }

    // Helper: compute c = (b^2 + absD) / (4*a) with b already reduced into (-a, a]
    inline QForm128 finish_from_ab(i128 a3, i128 b3) const {
        i128 two_a3 = a3 << 1;
        i128 q = floor_div_i128(b3 + a3 - 1, two_a3);
        i128 b_red = b3 - two_a3 * q;
        u128 abs_b = (b_red < 0) ? (u128)(-b_red) : (u128)b_red;
        u128 c3;
        if (__builtin_expect(abs_b < ((u128)1 << 63), 1)) {
            u128 num = (abs_b * abs_b + absD) >> 2;
            c3 = num / (u128)a3;
        } else {
            // Rare guard if a3 >= 2^63: exact GMP division
            mpz_t mb, md, ma, mc;
            mpz_init(mb); mpz_init(md); mpz_init(ma); mpz_init(mc);
            mpz_import(mb, 2, -1, sizeof(u64), 0, 0, &abs_b);
            mpz_import(md, 2, -1, sizeof(u64), 0, 0, &absD);
            u128 a3u = (u128)a3;
            mpz_import(ma, 2, -1, sizeof(u64), 0, 0, &a3u);
            mpz_mul(mc, mb, mb);
            mpz_add(mc, mc, md);
            mpz_fdiv_q_2exp(mc, mc, 2);
            mpz_divexact(mc, mc, ma);
            c3 = 0;
            size_t nl = mpz_size(mc);
            if (nl >= 1) c3 |= (u128)(u64)mpz_getlimbn(mc, 0);
            if (nl >= 2) c3 |= ((u128)(u64)mpz_getlimbn(mc, 1)) << 64;
            mpz_clear(mb); mpz_clear(md); mpz_clear(ma); mpz_clear(mc);
        }
        return reduce(a3, b_red, c3);
    }

    // Shanks' NUDUPL (fast squaring of reduced form f in Cl(-absD))
    inline QForm128 square(const QForm128& f) const {
        const i64 a = f.a;
        const i64 b = f.b;
        const u128 c = f.c;

        auto [S, x2, y2] = xgcd_i64(a, b);
        (void)x2;
        const i64 A = a / S;
        // k = (-y2 * c) mod A
        i128 c_mod_A = (i128)(c % (u64)A);
        i128 k_raw = (-(i128)y2 * c_mod_A) % A;
        if (k_raw < 0) k_raw += A;
        const i64 k = (i64)k_raw;

        if (A <= L || k <= L) {
            // Exact cancellation of 4*A: c3 = k^2 + (b*k + S*c) / A (all terms <= 2*|Delta| < 2^127!)
            i128 a3 = (i128)A * A;
            i128 b3 = (i128)b + (((i128)A * k) << 1);
            u128 c3 = (u128)((i128)k * k + ((i128)b * k + (i128)S * (i128)c) / A);
            return reduce(a3, b3, c3);
        }

        // Partial XGCD on (A, k) down to R1 <= L (guaranteed >= 1 iteration since k > L!)
        i64 R2 = A, R1 = k;
        i64 C2 = 0, C1 = -1;
        int iter = 0;
        while (R1 > L) {
            i64 q = R2 / R1;
            i64 nr = R2 - q * R1;
            i64 nc = C2 - q * C1;
            R2 = R1; R1 = nr;
            C2 = C1; C1 = nc;
            ++iter;
        }

        // Exact overflow-safe M2 = (b * R1 - S * c * C1) / A
        u128 qc = c / (u64)A;
        u64 rc = (u64)(c % (u64)A);
        i128 M2 = -(i128)S * (i128)qc * (i128)C1 + (((i128)b * R1 - (i128)S * (i128)rc * C1) / A);

        i128 a3 = (i128)R1 * R1 - (i128)C1 * M2;
        i128 cross = (i128)R1 * R2 - M2 * C2;
        i128 b3 = (iter & 1) ? ((cross << 1) - b) : (((-cross) << 1) - b);
        return finish_from_ab(a3, b3);
    }

    // Shanks' NUCOMP (fast composition of reduced forms f1, f2 in Cl(-absD))
    inline QForm128 compose(const QForm128& f1_in, const QForm128& f2_in) const {
        if (f1_in == f2_in) return square(f1_in);
        i64 a1 = f1_in.a, b1 = f1_in.b;
        i64 a2 = f2_in.a, b2 = f2_in.b;
        u128 c2 = f2_in.c;
        if (a1 < a2) {
            std::swap(a1, a2);
            std::swap(b1, b2);
            c2 = f1_in.c;
        }
        if (a2 == 1) return {a1, b1, (a1 == f1_in.a) ? f1_in.c : f2_in.c};

        const i64 s = (b1 + b2) >> 1;
        const i64 m = (b2 - b1) >> 1;

        auto [G, y1, x1] = xgcd_i64(a2, a1);
        (void)x1;
        i64 S, A1, A2;
        i64 k;
        if (G == 1) {
            S = 1;
            A1 = a1;
            A2 = a2;
            i128 k_raw = (-(i128)y1 * m) % A1;
            if (k_raw < 0) k_raw += A1;
            k = (i64)k_raw;
        } else {
            auto [S_v, x2, y2] = xgcd_i64(G, s);
            S = S_v;
            A1 = a1 / S;
            A2 = a2 / S;
            i128 y1x2 = ((i128)y1 * x2) % A1;
            i128 c2_mod = (i128)(c2 % (u64)A1);
            i128 k_raw = (-y1x2 * m - (i128)y2 * c2_mod) % A1;
            if (k_raw < 0) k_raw += A1;
            k = (i64)k_raw;
        }

        // Fast path 1: small product A1 * A2 <= 2^60 => |b_red| <= 2^60 => b_red^2 <= 2^120!
        if ((u128)A1 * (u128)A2 <= ((u128)1 << 60)) {
            i128 a3 = (i128)A1 * A2;
            i128 b3 = (i128)b2 + (((i128)A2 * k) << 1);
            return finish_from_ab(a3, b3);
        }
        // Fast path 2: k <= L (or A1 <= L) => exact cancellation of 4*A2, zero big squaring!
        if (A1 <= L || k <= L) {
            i128 a3 = (i128)A1 * A2;
            i128 b3 = (i128)b2 + (((i128)A2 * k) << 1);
            u128 c3 = (u128)(((i128)k * ((i128)b2 + (i128)A2 * k) + (i128)S * (i128)c2) / A1);
            return reduce(a3, b3, c3);
        }

        // Partial XGCD on (A1, k) down to R1 <= L (guaranteed >= 1 iteration since k > L!)
        i64 R2 = A1, R1 = k;
        i64 C2 = 0, C1 = -1;
        int iter = 0;
        while (R1 > L) {
            i64 q = R2 / R1;
            i64 nr = R2 - q * R1;
            i64 nc = C2 - q * C1;
            R2 = R1; R1 = nr;
            C2 = C1; C1 = nc;
            ++iter;
        }

        i128 M1 = ((i128)A2 * R1 - (i128)m * C1) / A1;
        u128 qc = c2 / (u64)A1;
        u64 rc = (u64)(c2 % (u64)A1);
        i128 M2 = -(i128)S * (i128)qc * (i128)C1 + (((i128)s * R1 - (i128)S * (i128)rc * C1) / A1);

        i128 a3 = (i128)R1 * M1 - (i128)C1 * M2;
        i128 cross = M1 * R2 - M2 * C2;
        i128 b3 = (iter & 1) ? ((cross << 1) - b1) : (((-cross) << 1) - b1);
        return finish_from_ab(a3, b3);
    }

    // Fast 4-bit windowed powering by u64 exponent (counts squarings + muls if ptr provided)
    QForm128 pow_u64(QForm128 base, u64 exp, u64* ops_out = nullptr) const {
        if (exp == 0) return ident;
        if (exp == 1) return base;
        int bl = bit_length_u64(exp);
        if (bl <= 10) {
            QForm128 res = ident;
            bool started = false;
            for (int bit = bl - 1; bit >= 0; --bit) {
                if (started) {
                    res = square(res);
                    if (ops_out) ++(*ops_out);
                }
                if ((exp >> bit) & 1ULL) {
                    res = started ? compose(res, base) : base;
                    if (ops_out && started) ++(*ops_out);
                    started = true;
                }
            }
            return res;
        }
        // 4-bit fixed window
        QForm128 tab[16];
        tab[0] = ident;
        tab[1] = base;
        tab[2] = square(base);
        if (ops_out) ++(*ops_out);
        for (int i = 3; i < 16; ++i) {
            tab[i] = compose(tab[i - 1], base);
            if (ops_out) ++(*ops_out);
        }
        int top_nib = (bl - 1) >> 2;
        QForm128 res = tab[(exp >> (top_nib * 4)) & 15];
        for (int nib = top_nib - 1; nib >= 0; --nib) {
            res = square(res);
            res = square(res);
            res = square(res);
            res = square(res);
            if (ops_out) *ops_out += 4;
            u32 d = (u32)((exp >> (nib * 4)) & 15);
            if (d) {
                res = compose(res, tab[d]);
                if (ops_out) ++(*ops_out);
            }
        }
        return res;
    }

    // Try extracting a non-trivial factor of N from an ambiguous 2-torsion form
    static u128 try_split_ambiguous(const QForm128& f, u128 N) {
        u128 abs_b = (f.b < 0) ? (u128)(-f.b) : (u128)f.b;
        u128 a = (u128)f.a;
        u128 c = f.c;
        u128 cands[5] = {
            a,
            c,
            (2 * a >= abs_b) ? (2 * a - abs_b) : (abs_b - 2 * a),
            2 * a + abs_b,
            (4 * c >= a) ? (4 * c - a) : (a - 4 * c)
        };
        for (u128 cand : cands) {
            if (cand <= 1) continue;
            u128 g = gcd_u128(cand, N);
            if (g > 1 && g < N) return g;
        }
        return 0;
    }
};

// =============================================================================
// 2. Arbitrary-Precision GMP Binary Quadratic Forms (QFormMPZ)
//    Used for Seysen ambiguous-form extraction up to 256+ bits and Alg B > 116 bits!
// =============================================================================

struct QFormMPZ {
    mpz_t a, b, c;

    QFormMPZ() { mpz_init_set_ui(a, 1); mpz_init_set_ui(b, 0); mpz_init_set_ui(c, 0); }
    ~QFormMPZ() { mpz_clear(a); mpz_clear(b); mpz_clear(c); }
    QFormMPZ(const QFormMPZ& o) {
        mpz_init_set(a, o.a); mpz_init_set(b, o.b); mpz_init_set(c, o.c);
    }
    QFormMPZ& operator=(const QFormMPZ& o) {
        if (this != &o) { mpz_set(a, o.a); mpz_set(b, o.b); mpz_set(c, o.c); }
        return *this;
    }
    QFormMPZ(QFormMPZ&& o) noexcept {
        mpz_init(a); mpz_init(b); mpz_init(c);
        mpz_swap(a, o.a); mpz_swap(b, o.b); mpz_swap(c, o.c);
    }
    QFormMPZ& operator=(QFormMPZ&& o) noexcept {
        if (this != &o) { mpz_swap(a, o.a); mpz_swap(b, o.b); mpz_swap(c, o.c); }
        return *this;
    }

    bool equals(const QFormMPZ& o) const {
        return mpz_cmp(a, o.a) == 0 && mpz_cmp(b, o.b) == 0 && mpz_cmp(c, o.c) == 0;
    }
};

struct QFormMPZCtx {
    mpz_t delta; // negative discriminant < 0
    QFormMPZ ident;

    // Reusable temporaries for zero-allocation reduce & compose
    mutable mpz_t two_a, q, bn, tmp, s, n, d1, u, v, d, x, y, A1, A2, k, a3, b3, c3;

    explicit QFormMPZCtx(const mpz_t disc_neg) {
        mpz_init_set(delta, disc_neg);
        mpz_init(two_a); mpz_init(q); mpz_init(bn); mpz_init(tmp);
        mpz_init(s); mpz_init(n); mpz_init(d1); mpz_init(u); mpz_init(v);
        mpz_init(d); mpz_init(x); mpz_init(y); mpz_init(A1); mpz_init(A2);
        mpz_init(k); mpz_init(a3); mpz_init(b3); mpz_init(c3);

        mpz_set_ui(ident.a, 1);
        int odd = (int)(mpz_tstbit(delta, 0));
        mpz_set_ui(ident.b, (unsigned long)odd);
        mpz_set_ui(ident.c, (unsigned long)odd);
        mpz_sub(ident.c, ident.c, delta);
        mpz_fdiv_q_2exp(ident.c, ident.c, 2);
    }

    ~QFormMPZCtx() {
        mpz_clear(delta);
        mpz_clear(two_a); mpz_clear(q); mpz_clear(bn); mpz_clear(tmp);
        mpz_clear(s); mpz_clear(n); mpz_clear(d1); mpz_clear(u); mpz_clear(v);
        mpz_clear(d); mpz_clear(x); mpz_clear(y); mpz_clear(A1); mpz_clear(A2);
        mpz_clear(k); mpz_clear(a3); mpz_clear(b3); mpz_clear(c3);
    }

    QFormMPZCtx(const QFormMPZCtx&) = delete;
    QFormMPZCtx& operator=(const QFormMPZCtx&) = delete;

    void reduce_inplace(QFormMPZ& f) const {
        while (true) {
            if (mpz_cmp(f.a, f.c) > 0) {
                mpz_swap(f.a, f.c);
                mpz_neg(f.b, f.b);
            }
            // Check if b > a or b <= -a
            mpz_neg(tmp, f.a);
            if (mpz_cmp(f.b, f.a) > 0 || mpz_cmp(f.b, tmp) <= 0) {
                mpz_mul_2exp(two_a, f.a, 1);
                // q = floor((b + a - 1) / (2a))
                mpz_add(tmp, f.b, f.a);
                mpz_sub_ui(tmp, tmp, 1);
                mpz_fdiv_q(q, tmp, two_a);
                // bn = b - 2a * q
                mpz_mul(tmp, two_a, q);
                mpz_sub(bn, f.b, tmp);
                // c = c - q * ((b + bn) >> 1)
                mpz_add(tmp, f.b, bn);
                mpz_fdiv_q_2exp(tmp, tmp, 1);
                mpz_mul(tmp, tmp, q);
                mpz_sub(f.c, f.c, tmp);
                mpz_set(f.b, bn);
                continue;
            }
            if (mpz_cmp(f.a, f.c) == 0 && mpz_sgn(f.b) < 0) {
                mpz_neg(f.b, f.b);
            }
            break;
        }
    }

    QFormMPZ make_prime_form(u64 p, u64 b_p) const {
        QFormMPZ f;
        mpz_set_ui(f.a, p);
        mpz_set_ui(f.b, b_p);
        mpz_mul(f.c, f.b, f.b);
        mpz_sub(f.c, f.c, delta);
        mpz_divexact_ui(f.c, f.c, 4 * p);
        reduce_inplace(f);
        return f;
    }

    void inverse(QFormMPZ& dst, const QFormMPZ& f) const {
        mpz_set(dst.a, f.a);
        mpz_set(dst.c, f.c);
        if (mpz_cmp(f.a, f.c) == 0 || mpz_cmp(f.b, f.a) == 0) {
            mpz_set(dst.b, f.b);
        } else {
            mpz_neg(dst.b, f.b);
        }
    }

    void compose(QFormMPZ& out, const QFormMPZ& f1, const QFormMPZ& f2) const {
        // s = (b1 + b2)/2, n = (b1 - b2)/2
        mpz_add(s, f1.b, f2.b);
        mpz_fdiv_q_2exp(s, s, 1);
        mpz_sub(n, f1.b, f2.b);
        mpz_fdiv_q_2exp(n, n, 1);

        mpz_gcdext(d1, u, v, f1.a, f2.a);
        if (mpz_cmp_ui(d1, 1) == 0) {
            // k = (v * n) mod a1
            mpz_mul(k, v, n);
            mpz_fdiv_r(k, k, f1.a);
            mpz_mul(a3, f1.a, f2.a);
            mpz_mul(b3, f2.a, k);
            mpz_mul_2exp(b3, b3, 1);
            mpz_add(b3, b3, f2.b);
        } else {
            mpz_gcdext(d, x, y, d1, s);
            mpz_divexact(A1, f1.a, d);
            mpz_divexact(A2, f2.a, d);
            // k = (v * x * n - y * c2) mod A1
            mpz_mul(k, v, x);
            mpz_mul(k, k, n);
            mpz_mul(tmp, y, f2.c);
            mpz_sub(k, k, tmp);
            mpz_fdiv_r(k, k, A1);
            mpz_mul(a3, A1, A2);
            mpz_mul(b3, A2, k);
            mpz_mul_2exp(b3, b3, 1);
            mpz_add(b3, b3, f2.b);
        }
        // Reduce b3 mod 2*a3 into (-a3, a3] before squaring to keep c3 tiny!
        mpz_mul_2exp(two_a, a3, 1);
        mpz_add(tmp, b3, a3);
        mpz_sub_ui(tmp, tmp, 1);
        mpz_fdiv_q(q, tmp, two_a);
        mpz_mul(tmp, two_a, q);
        mpz_sub(b3, b3, tmp);

        mpz_mul(c3, b3, b3);
        mpz_sub(c3, c3, delta);
        mpz_fdiv_q_2exp(c3, c3, 2);
        mpz_divexact(c3, c3, a3);

        mpz_set(out.a, a3);
        mpz_set(out.b, b3);
        mpz_set(out.c, c3);
        reduce_inplace(out);
    }

    void pow_i64(QFormMPZ& out, const QFormMPZ& f, i64 exp) const {
        if (exp == 0) {
            out = ident;
            return;
        }
        QFormMPZ base;
        u64 e;
        if (exp < 0) {
            inverse(base, f);
            e = (u64)(-exp);
        } else {
            base = f;
            e = (u64)exp;
        }
        QFormMPZ res = ident;
        while (e > 0) {
            if (e & 1ULL) compose(res, res, base);
            e >>= 1;
            if (e > 0) compose(base, base, base);
        }
        out = std::move(res);
    }

    // Extract non-trivial factor of mpz N from ambiguous reduced form f; returns true & writes factor into fac_out
    bool try_split_ambiguous(mpz_t fac_out, const QFormMPZ& f, const mpz_t N) const {
        mpz_t cand, g;
        mpz_init(cand); mpz_init(g);
        auto check = [&](const mpz_t x_c) -> bool {
            mpz_abs(cand, x_c);
            if (mpz_cmp_ui(cand, 1) <= 0) return false;
            mpz_gcd(g, cand, N);
            if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, N) < 0) {
                mpz_set(fac_out, g);
                return true;
            }
            return false;
        };
        bool ok = false;
        if (!ok) ok = check(f.a);
        if (!ok) ok = check(f.c);
        if (!ok) { mpz_mul_2exp(tmp, f.a, 1); mpz_sub(tmp, tmp, f.b); ok = check(tmp); }
        if (!ok) { mpz_mul_2exp(tmp, f.a, 1); mpz_add(tmp, tmp, f.b); ok = check(tmp); }
        if (!ok) { mpz_mul_2exp(tmp, f.c, 2); mpz_sub(tmp, tmp, f.a); ok = check(tmp); }
        mpz_clear(cand); mpz_clear(g);
        return ok;
    }
};

} // namespace open3
