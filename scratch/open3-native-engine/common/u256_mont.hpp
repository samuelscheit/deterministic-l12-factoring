#pragma once

#include "mont128.hpp"

#include <gmp.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

namespace open3 {

// =============================================================================
// 1. Inline 256-bit Unsigned Arithmetic (U256) + 4-Limb CIOS Mont256
//    Supports all odd N < 2^256 (0 heap allocations in inner arithmetic!)
// =============================================================================

struct U256 {
    u64 w[4] = {0, 0, 0, 0}; // little-endian limbs

    static U256 from_u64(u64 x) { return {{x, 0, 0, 0}}; }
    static U256 from_u128(u128 x) { return {{(u64)x, (u64)(x >> 64), 0, 0}}; }

    static U256 from_mpz(const mpz_t src) {
        U256 r;
        size_t nl = mpz_size(src);
        for (size_t i = 0; i < 4 && i < nl; ++i) r.w[i] = (u64)mpz_getlimbn(src, (mp_size_t)i);
        return r;
    }

    void to_mpz(mpz_t dst) const {
        mpz_import(dst, 4, -1, sizeof(u64), 0, 0, w);
    }

    bool operator==(const U256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    bool operator!=(const U256& o) const { return !(*this == o); }
    bool operator<(const U256& o) const {
        for (int i = 3; i >= 0; --i) {
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        }
        return false;
    }

    inline bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    inline bool fits_u64() const { return (w[1] | w[2] | w[3]) == 0; }
    inline bool fits_u128() const { return (w[2] | w[3]) == 0; }
    inline u128 lo128() const { return ((u128)w[1] << 64) | w[0]; }

    inline int bit_length() const {
        for (int i = 3; i >= 0; --i) {
            if (w[i]) return i * 64 + (64 - __builtin_clzll(w[i]));
        }
        return 0;
    }

    inline int ctz() const {
        for (int i = 0; i < 4; ++i) {
            if (w[i]) return i * 64 + __builtin_ctzll(w[i]);
        }
        return 256;
    }

    inline void shr_inplace(int k) {
        if (k <= 0) return;
        if (k >= 256) { w[0] = w[1] = w[2] = w[3] = 0; return; }
        int ws = k >> 6;
        int bs = k & 63;
        if (ws > 0) {
            for (int i = 0; i < 4 - ws; ++i) w[i] = w[i + ws];
            for (int i = 4 - ws; i < 4; ++i) w[i] = 0;
        }
        if (bs > 0) {
            for (int i = 0; i < 3; ++i) {
                w[i] = (w[i] >> bs) | (w[i + 1] << (64 - bs));
            }
            w[3] >>= bs;
        }
    }

    inline bool cmp_ge(const U256& o) const {
        for (int i = 3; i >= 0; --i) {
            if (w[i] != o.w[i]) return w[i] > o.w[i];
        }
        return true;
    }

    static inline U256 add_raw(const U256& a, const U256& b, u64* carry_out = nullptr) {
        U256 r;
        u128 c = 0;
        for (int i = 0; i < 4; ++i) {
            u128 s = (u128)a.w[i] + b.w[i] + c;
            r.w[i] = (u64)s;
            c = s >> 64;
        }
        if (carry_out) *carry_out = (u64)c;
        return r;
    }

    static inline U256 sub_raw(const U256& a, const U256& b, u64* borrow_out = nullptr) {
        U256 r;
        u64 bw = 0;
        for (int i = 0; i < 4; ++i) {
            u128 ai = a.w[i];
            u128 sb = (u128)b.w[i] + bw;
            if (ai >= sb) {
                r.w[i] = (u64)(ai - sb);
                bw = 0;
            } else {
                r.w[i] = (u64)((((u128)1 << 64) + ai) - sb);
                bw = 1;
            }
        }
        if (borrow_out) *borrow_out = bw;
        return r;
    }

    // Fast exact division/remainder by u32 (for multi-limb survivor trial division!)
    inline u32 rem_u32(u32 p) const {
        u64 rem = 0;
        for (int i = 3; i >= 0; --i) {
            if (rem == 0 && w[i] == 0) continue;
            rem = (u64)((((u128)rem << 64) | w[i]) % p);
        }
        return (u32)rem;
    }

    inline u32 div_u32_inplace(u32 p) {
        u64 rem = 0;
        for (int i = 3; i >= 0; --i) {
            if (rem == 0 && w[i] == 0) continue;
            u128 cur = ((u128)rem << 64) | w[i];
            w[i] = (u64)(cur / p);
            rem = (u64)(cur % p);
        }
        return (u32)rem;
    }

    inline u64 hash64() const {
        u64 h = w[0] ^ (w[1] * 0x9e3779b97f4a7c15ULL);
        h ^= (w[2] * 0xbf58476d1ce4e5b9ULL) + (h << 6) + (h >> 2);
        h ^= (w[3] * 0x94d049bb133111ebULL) + (h << 6) + (h >> 2);
        return h;
    }
};

struct U256Hash {
    size_t operator()(const U256& x) const noexcept { return (size_t)x.hash64(); }
};

// Signed 256-bit magnitude + sign helper for fast Q(x) = a*x^2 + 2*b*x + c up to 256-bit N!
struct I256 {
    U256 mag;
    bool neg = false;

    static I256 from_mpz(const mpz_t src) {
        I256 r;
        r.neg = (mpz_sgn(src) < 0);
        r.mag = U256::from_mpz(src);
        if (r.mag.is_zero()) r.neg = false;
        return r;
    }

    static I256 from_u128_mul_u64(u128 a, u64 b, bool is_neg = false) {
        u64 a0 = (u64)a, a1 = (u64)(a >> 64);
        I256 r;
        r.neg = is_neg;
        u128 p0 = (u128)a0 * b;
        r.mag.w[0] = (u64)p0;
        u128 p1 = (u128)a1 * b + (p0 >> 64);
        r.mag.w[1] = (u64)p1;
        r.mag.w[2] = (u64)(p1 >> 64);
        if (r.mag.is_zero()) r.neg = false;
        return r;
    }

    static I256 from_i128_mul_i64(i128 a, i64 b) {
        bool n = (a < 0) ^ (b < 0);
        u128 am = (a < 0) ? (u128)(-a) : (u128)a;
        u64 bm = (b < 0) ? (u64)(-b) : (u64)b;
        return from_u128_mul_u64(am, bm, n);
    }

    static I256 add(const I256& x, const I256& y) {
        I256 r;
        if (x.neg == y.neg) {
            r.mag = U256::add_raw(x.mag, y.mag);
            r.neg = x.neg && !r.mag.is_zero();
        } else if (x.mag.cmp_ge(y.mag)) {
            r.mag = U256::sub_raw(x.mag, y.mag);
            r.neg = x.neg && !r.mag.is_zero();
        } else {
            r.mag = U256::sub_raw(y.mag, x.mag);
            r.neg = y.neg && !r.mag.is_zero();
        }
        return r;
    }
};

// Fast exact evaluation of Q(x) = a*x^2 + 2*b*x + c in 256-bit registers (zero GMP calls!)
// Assumes a < 2^128, |b| < 2^127, |x| < 2^31 (so x^2 < 2^62), |c| < 2^250.
inline I256 eval_Q_i256(u128 a, i128 b, const I256& c, i64 x) {
    u64 x2 = (u64)(x * x);
    I256 t1 = I256::from_u128_mul_u64(a, x2, false);
    I256 t2 = I256::from_i128_mul_i64(b, 2 * x);
    return I256::add(I256::add(t1, t2), c);
}

// =============================================================================
// 2. Full-Range 4-Limb CIOS Montgomery Arithmetic (Mont256, ALL odd N < 2^256)
// =============================================================================

struct Mont256 {
    U256 N;
    u64 n0_inv = 0; // -N^(-1) mod 2^64
    U256 r_mod;     // 2^256 mod N
    U256 r2_mod;    // 2^512 mod N

    Mont256() { N = U256::from_u64(3); }

    explicit Mont256(const U256& mod) : N(mod) {
        u64 inv = 1;
        for (int i = 0; i < 6; ++i) inv *= 2ULL - N.w[0] * inv;
        n0_inv = -inv;

        mpz_t mpN, mpR, mpR2;
        mpz_init(mpN); mpz_init(mpR); mpz_init(mpR2);
        N.to_mpz(mpN);
        mpz_set_ui(mpR, 1);
        mpz_mul_2exp(mpR, mpR, 256);
        mpz_mod(mpR, mpR, mpN);
        r_mod = U256::from_mpz(mpR);
        mpz_mul(mpR2, mpR, mpR);
        mpz_mod(mpR2, mpR2, mpN);
        r2_mod = U256::from_mpz(mpR2);
        mpz_clear(mpN); mpz_clear(mpR); mpz_clear(mpR2);
    }

    inline U256 add(const U256& a, const U256& b) const {
        u64 carry = 0;
        U256 s = U256::add_raw(a, b, &carry);
        if (carry || s.cmp_ge(N)) s = U256::sub_raw(s, N);
        return s;
    }

    inline U256 sub(const U256& a, const U256& b) const {
        if (a.cmp_ge(b)) return U256::sub_raw(a, b);
        return U256::add_raw(a, U256::sub_raw(N, b));
    }

    // 4-limb CIOS Montgomery multiplication: exact for ALL odd N < 2^256!
    inline U256 mul(const U256& a, const U256& b) const {
        u64 t[6] = {0, 0, 0, 0, 0, 0};
        for (int i = 0; i < 4; ++i) {
            u64 bi = b.w[i];
            u64 c = 0;
            for (int j = 0; j < 4; ++j) {
                u128 p = (u128)a.w[j] * bi + t[j] + c;
                t[j] = (u64)p;
                c = (u64)(p >> 64);
            }
            u128 s = (u128)t[4] + c;
            t[4] = (u64)s;
            t[5] = (u64)(s >> 64);

            u64 m = t[0] * n0_inv;
            u128 p0 = (u128)m * N.w[0] + t[0];
            c = (u64)(p0 >> 64);
            for (int j = 1; j < 4; ++j) {
                u128 p = (u128)m * N.w[j] + t[j] + c;
                t[j - 1] = (u64)p;
                c = (u64)(p >> 64);
            }
            s = (u128)t[4] + c;
            t[3] = (u64)s;
            t[4] = t[5] + (u64)(s >> 64);
            t[5] = 0;
        }
        U256 res{{t[0], t[1], t[2], t[3]}};
        if (t[4] || res.cmp_ge(N)) res = U256::sub_raw(res, N);
        return res;
    }

    inline U256 sqr(const U256& a) const { return mul(a, a); }

    inline U256 to_mont(const U256& x) const {
        return mul(x, r2_mod);
    }

    inline U256 from_mont(const U256& x) const {
        return mul(x, U256::from_u64(1));
    }

    inline U256 pow_u64(U256 base_m, u64 exp) const {
        U256 res = r_mod;
        while (exp) {
            if (exp & 1ULL) res = mul(res, base_m);
            exp >>= 1;
            if (exp) base_m = sqr(base_m);
        }
        return res;
    }

    inline U256 pow_u256(U256 base_m, const U256& exp) const {
        U256 res = r_mod;
        int bl = exp.bit_length();
        for (int bit = bl - 1; bit >= 0; --bit) {
            res = sqr(res);
            if ((exp.w[bit >> 6] >> (bit & 63)) & 1ULL) {
                res = mul(res, base_m);
            }
        }
        return res;
    }
};

// =============================================================================
// 3. Deterministic 12-Base Mont256 Miller-Rabin & Safe-Prime Generator (up to 256b)
// =============================================================================

inline bool is_prime_u256(const U256& n) {
    if (n.fits_u64()) return is_prime_u64(n.w[0]);
    if ((n.w[0] & 1ULL) == 0) return false;
    static constexpr u32 small[] = {
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97
    };
    for (u32 p : small) {
        if (n.rem_u32(p) == 0) return false;
    }
    Mont256 mont(n);
    U256 nm1 = U256::sub_raw(n, U256::from_u64(1));
    int s = nm1.ctz();
    U256 d = nm1;
    d.shr_inplace(s);
    const U256 one_m = mont.r_mod;
    const U256 neg_one_m = U256::sub_raw(n, one_m);

    static constexpr u64 bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 a : bases) {
        U256 x = mont.pow_u256(mont.to_mont(U256::from_u64(a)), d);
        if (x == one_m || x == neg_one_m) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mont.sqr(x);
            if (x == neg_one_m) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

inline bool is_prime_mpz_det(const mpz_t n) {
    if (mpz_sgn(n) <= 0) return false;
    if (mpz_sizeinbase(n, 2) <= 256) return is_prime_u256(U256::from_mpz(n));
    return mpz_probab_prime_p(n, 25) > 0;
}

inline void next_prime_mpz(mpz_t out, const mpz_t start) {
    mpz_set(out, start);
    if (mpz_cmp_ui(out, 2) <= 0) { mpz_set_ui(out, 2); return; }
    if (mpz_even_p(out)) mpz_add_ui(out, out, 1);
    while (!is_prime_mpz_det(out)) mpz_add_ui(out, out, 2);
}

// Fast deterministic safe-prime generator: p = 2*r + 1 with both r, p prime
// Pre-filters r mod small primes (r != 0 and 2r+1 != 0 mod q) before MR!
inline void next_safe_prime_mpz(mpz_t out, const mpz_t start) {
    mpz_t r, cand;
    mpz_init(r); mpz_init(cand);
    mpz_fdiv_q_2exp(r, start, 1);
    // Ensure r == 5 (mod 6) so both r and 2r+1 are coprime to 2 and 3!
    u64 r6 = mpz_fdiv_ui(r, 6);
    if (r6 <= 5) mpz_add_ui(r, r, 5 - r6);

    static constexpr u32 sp[] = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97};
    constexpr size_t NSP = sizeof(sp) / sizeof(sp[0]);
    u32 rem[NSP];
    for (size_t i = 0; i < NSP; ++i) rem[i] = (u32)mpz_fdiv_ui(r, sp[i]);

    while (true) {
        bool ok = true;
        for (size_t i = 0; i < NSP; ++i) {
            u32 rm = rem[i];
            if (rm == 0 || (2 * rm + 1) == sp[i]) { ok = false; break; }
        }
        if (ok) {
            mpz_mul_2exp(cand, r, 1);
            mpz_add_ui(cand, cand, 1);
            if (is_prime_mpz_det(r) && is_prime_mpz_det(cand)) {
                mpz_set(out, cand);
                mpz_clear(r); mpz_clear(cand);
                return;
            }
        }
        mpz_add_ui(r, r, 6);
        for (size_t i = 0; i < NSP; ++i) {
            rem[i] += 6;
            if (rem[i] >= sp[i]) rem[i] -= sp[i];
        }
    }
}

// Deterministic balanced semiprime generator of exact `bits` bit-length up to 256 bits!
inline void make_semiprime_mpz(mpz_t p_out, mpz_t q_out, mpz_t N_out, int bits, int seed_idx, bool safe_prime) {
    int half = bits / 2;
    int other = bits - half;
    // Choose multipliers c1, c2 in [1.35, 1.85] with c1 * c2 in [2.1, 3.5] => exact `bits` bits!
    double c1 = 1.37 + 0.017 * seed_idx;
    double c2 = 1.73 + 0.023 * seed_idx;
    if (c1 * c2 >= 3.8) {
        c1 = 1.41 + 0.011 * (seed_idx % 10);
        c2 = 1.63 + 0.013 * (seed_idx % 10);
    }

    auto make_start = [](mpz_t dst, int b_len, double c) {
        // dst = round(c * 2^(b_len - 1)) with 50 bits of mantissa precision
        int shift = std::max(0, b_len - 51);
        u64 mant = (u64)std::llround(c * std::ldexp(1.0, (b_len - 1) - shift));
        mpz_set_ui(dst, mant);
        mpz_mul_2exp(dst, dst, (mp_bitcnt_t)shift);
    };

    mpz_t ps, qs;
    mpz_init(ps); mpz_init(qs);
    make_start(ps, half, c1);
    make_start(qs, other, c2);
    if (safe_prime) {
        next_safe_prime_mpz(p_out, ps);
        next_safe_prime_mpz(q_out, qs);
    } else {
        next_prime_mpz(p_out, ps);
        next_prime_mpz(q_out, qs);
    }
    while (mpz_cmp(p_out, q_out) == 0) {
        mpz_add_ui(qs, q_out, 2);
        if (safe_prime) next_safe_prime_mpz(q_out, qs);
        else next_prime_mpz(q_out, qs);
    }
    if (mpz_cmp(p_out, q_out) > 0) mpz_swap(p_out, q_out);
    mpz_mul(N_out, p_out, q_out);
    mpz_clear(ps); mpz_clear(qs);
}

inline std::string mpz_to_str(const mpz_t x) {
    char* s = mpz_get_str(nullptr, 10, x);
    std::string res(s);
    std::free(s);
    return res;
}

} // namespace open3
