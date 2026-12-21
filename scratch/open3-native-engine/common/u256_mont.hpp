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
// 1. Generic Fixed-Limb Unsigned Arithmetic UInt<NL> (U256 = UInt<4>, U512 = UInt<8>)
//    + NL-Limb CIOS Montgomery Arithmetic MontInt<NL> (Mont256, Mont512)
//    Zero heap allocations in inner arithmetic! Supports odd N up to 2^512 - 1.
// =============================================================================

template <int NL>
struct UInt {
    static constexpr int LIMBS = NL;
    static constexpr int BITS = NL * 64;
    u64 w[NL] = {}; // little-endian limbs

    static UInt from_u64(u64 x) {
        UInt r{};
        r.w[0] = x;
        return r;
    }

    static UInt from_u128(u128 x) {
        UInt r{};
        r.w[0] = (u64)x;
        if constexpr (NL >= 2) r.w[1] = (u64)(x >> 64);
        return r;
    }

    template <int ML>
    static UInt from_uint(const UInt<ML>& src) {
        UInt r{};
        constexpr int K = (NL < ML) ? NL : ML;
        for (int i = 0; i < K; ++i) r.w[i] = src.w[i];
        return r;
    }

    static UInt from_mpz(const mpz_t src) {
        UInt r{};
        size_t nl = mpz_size(src);
        for (int i = 0; i < NL && (size_t)i < nl; ++i) r.w[i] = (u64)mpz_getlimbn(src, (mp_size_t)i);
        return r;
    }

    void to_mpz(mpz_t dst) const {
        mpz_import(dst, NL, -1, sizeof(u64), 0, 0, w);
    }

    bool operator==(const UInt& o) const {
        for (int i = 0; i < NL; ++i) {
            if (w[i] != o.w[i]) return false;
        }
        return true;
    }
    bool operator!=(const UInt& o) const { return !(*this == o); }
    bool operator<(const UInt& o) const {
        for (int i = NL - 1; i >= 0; --i) {
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        }
        return false;
    }

    inline bool is_zero() const {
        u64 acc = 0;
        for (int i = 0; i < NL; ++i) acc |= w[i];
        return acc == 0;
    }

    inline bool fits_u64() const {
        u64 acc = 0;
        for (int i = 1; i < NL; ++i) acc |= w[i];
        return acc == 0;
    }

    inline bool fits_u128() const {
        u64 acc = 0;
        for (int i = 2; i < NL; ++i) acc |= w[i];
        return acc == 0;
    }

    inline u128 lo128() const {
        if constexpr (NL >= 2) return ((u128)w[1] << 64) | w[0];
        else return w[0];
    }

    inline int bit_length() const {
        for (int i = NL - 1; i >= 0; --i) {
            if (w[i]) return i * 64 + (64 - __builtin_clzll(w[i]));
        }
        return 0;
    }

    inline int ctz() const {
        for (int i = 0; i < NL; ++i) {
            if (w[i]) return i * 64 + __builtin_ctzll(w[i]);
        }
        return BITS;
    }

    inline void shr_inplace(int k) {
        if (k <= 0) return;
        if (k >= BITS) {
            for (int i = 0; i < NL; ++i) w[i] = 0;
            return;
        }
        int ws = k >> 6;
        int bs = k & 63;
        if (ws > 0) {
            for (int i = 0; i < NL - ws; ++i) w[i] = w[i + ws];
            for (int i = NL - ws; i < NL; ++i) w[i] = 0;
        }
        if (bs > 0) {
            for (int i = 0; i < NL - 1; ++i) {
                w[i] = (w[i] >> bs) | (w[i + 1] << (64 - bs));
            }
            w[NL - 1] >>= bs;
        }
    }

    inline void shl1_inplace() {
        u64 c = 0;
        for (int i = 0; i < NL; ++i) {
            u64 nc = w[i] >> 63;
            w[i] = (w[i] << 1) | c;
            c = nc;
        }
    }

    inline bool cmp_ge(const UInt& o) const {
        for (int i = NL - 1; i >= 0; --i) {
            if (w[i] != o.w[i]) return w[i] > o.w[i];
        }
        return true;
    }

    static inline UInt add_raw(const UInt& a, const UInt& b, u64* carry_out = nullptr) {
        UInt r{};
        u128 c = 0;
        for (int i = 0; i < NL; ++i) {
            u128 s = (u128)a.w[i] + b.w[i] + c;
            r.w[i] = (u64)s;
            c = s >> 64;
        }
        if (carry_out) *carry_out = (u64)c;
        return r;
    }

    static inline UInt sub_raw(const UInt& a, const UInt& b, u64* borrow_out = nullptr) {
        UInt r{};
        u64 bw = 0;
        for (int i = 0; i < NL; ++i) {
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

    static inline UInt mul_u64(const UInt& a, u64 b) {
        UInt r{};
        u64 c = 0;
        for (int i = 0; i < NL; ++i) {
            u128 p = (u128)a.w[i] * b + c;
            r.w[i] = (u64)p;
            c = (u64)(p >> 64);
        }
        return r;
    }

    inline u32 rem_u32(u32 p) const {
        u64 rem = 0;
        for (int i = NL - 1; i >= 0; --i) {
            if (rem == 0 && w[i] == 0) continue;
            rem = (u64)((((u128)rem << 64) | w[i]) % p);
        }
        return (u32)rem;
    }

    inline u32 div_u32_inplace(u32 p) {
        u64 rem = 0;
        for (int i = NL - 1; i >= 0; --i) {
            if (rem == 0 && w[i] == 0) continue;
            u128 cur = ((u128)rem << 64) | w[i];
            w[i] = (u64)(cur / p);
            rem = (u64)(cur % p);
        }
        return (u32)rem;
    }

    inline u64 hash64() const {
        static constexpr u64 kMix[8] = {
            0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL,
            0x94d049bb133111ebULL, 0xd6e8feb86659fd93ULL,
            0xa0761d6478bd642fULL, 0xe7037ed1a0b428dbULL,
            0x8ebc6af09c88c6e3ULL, 0x589965cc75374cc3ULL
        };
        u64 h = w[0];
        for (int i = 1; i < NL; ++i) {
            h ^= (w[i] * kMix[i & 7]) + (h << 6) + (h >> 2);
        }
        return h;
    }
};

template <int NL>
struct UIntHash {
    size_t operator()(const UInt<NL>& x) const noexcept { return (size_t)x.hash64(); }
};

using U256 = UInt<4>;
using U512 = UInt<8>;
using U256Hash = UIntHash<4>;
using U512Hash = UIntHash<8>;

// Signed 256-bit magnitude + sign helper for fast Q(x) = a*x^2 + 2*b*x + c up to ~400-bit N!
struct I256 {
    U256 mag{};
    bool neg = false;

    static I256 from_u256(const U256& u, bool is_neg = false) {
        return I256{u, is_neg && !u.is_zero()};
    }

    static I256 from_mpz(const mpz_t src) {
        I256 r;
        r.neg = (mpz_sgn(src) < 0);
        r.mag = U256::from_mpz(src);
        if (r.mag.is_zero()) r.neg = false;
        return r;
    }

    void to_mpz(mpz_t dst) const {
        mag.to_mpz(dst);
        if (neg) mpz_neg(dst, dst);
    }

    inline u32 rem_u32(u32 p) const {
        u32 r = mag.rem_u32(p);
        if (!neg || r == 0) return r;
        return p - r;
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

    static I256 from_u256_mul_u64(const U256& a, u64 b, bool is_neg = false) {
        I256 r;
        r.mag = U256::mul_u64(a, b);
        r.neg = is_neg && !r.mag.is_zero();
        return r;
    }

    static I256 from_u256_mul_i64(const U256& a, i64 b) {
        bool n = (b < 0);
        u64 bm = n ? (u64)(-b) : (u64)b;
        return from_u256_mul_u64(a, bm, n);
    }

    static I256 from_i256_mul_i64(const I256& a, i64 b) {
        bool n = a.neg ^ (b < 0);
        u64 bm = (b < 0) ? (u64)(-b) : (u64)b;
        return from_u256_mul_u64(a.mag, bm, n);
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

    static I256 sub(const I256& x, const I256& y) {
        return add(x, I256{y.mag, !y.neg && !y.mag.is_zero()});
    }
};

// Fast exact evaluation of Q(x) = a*x^2 + 2*b*x + c in 256-bit registers (zero GMP calls!)
inline I256 eval_Q_i256(u128 a, i128 b, const I256& c, i64 x) {
    u64 x2 = (u64)(x * x);
    I256 t1 = I256::from_u128_mul_u64(a, x2, false);
    I256 t2 = I256::from_i128_mul_i64(b, 2 * x);
    return I256::add(I256::add(t1, t2), c);
}

// General 256-bit coefficient overload (for SIQS up to ~400-bit N!)
inline I256 eval_Q_i256(const U256& a, const I256& b, const I256& c, i64 x) {
    u64 x2 = (u64)(x * x);
    I256 t1 = I256::from_u256_mul_u64(a, x2, false);
    I256 t2 = I256::from_i256_mul_i64(b, 2 * x);
    return I256::add(I256::add(t1, t2), c);
}

// =============================================================================
// 2. Generic NL-Limb CIOS Montgomery Arithmetic (Mont256, Mont512)
//    Exact for ALL odd N < 2^(64*NL)!
// =============================================================================

template <int NL>
struct MontInt {
    using Int = UInt<NL>;
    Int N{};
    u64 n0_inv = 0; // -N^(-1) mod 2^64
    Int r_mod{};    // 2^(64*NL) mod N
    Int r2_mod{};   // 2^(128*NL) mod N

    MontInt() { N = Int::from_u64(3); }

    explicit MontInt(const Int& mod) : N(mod) {
        u64 inv = 1;
        for (int i = 0; i < 6; ++i) inv *= 2ULL - N.w[0] * inv;
        n0_inv = -inv;

        mpz_t mpN, mpR, mpR2;
        mpz_init(mpN); mpz_init(mpR); mpz_init(mpR2);
        N.to_mpz(mpN);
        mpz_set_ui(mpR, 1);
        mpz_mul_2exp(mpR, mpR, NL * 64);
        mpz_mod(mpR, mpR, mpN);
        r_mod = Int::from_mpz(mpR);
        mpz_mul(mpR2, mpR, mpR);
        mpz_mod(mpR2, mpR2, mpN);
        r2_mod = Int::from_mpz(mpR2);
        mpz_clear(mpN); mpz_clear(mpR); mpz_clear(mpR2);
    }

    inline Int add(const Int& a, const Int& b) const {
        u64 carry = 0;
        Int s = Int::add_raw(a, b, &carry);
        if (carry || s.cmp_ge(N)) s = Int::sub_raw(s, N);
        return s;
    }

    inline Int sub(const Int& a, const Int& b) const {
        if (a.cmp_ge(b)) return Int::sub_raw(a, b);
        return Int::add_raw(a, Int::sub_raw(N, b));
    }

    inline Int mul(const Int& a, const Int& b) const {
        u64 t[NL + 2] = {};
        for (int i = 0; i < NL; ++i) {
            u64 bi = b.w[i];
            u64 c = 0;
            for (int j = 0; j < NL; ++j) {
                u128 p = (u128)a.w[j] * bi + t[j] + c;
                t[j] = (u64)p;
                c = (u64)(p >> 64);
            }
            u128 s = (u128)t[NL] + c;
            t[NL] = (u64)s;
            t[NL + 1] = (u64)(s >> 64);

            u64 m = t[0] * n0_inv;
            u128 p0 = (u128)m * N.w[0] + t[0];
            c = (u64)(p0 >> 64);
            for (int j = 1; j < NL; ++j) {
                u128 p = (u128)m * N.w[j] + t[j] + c;
                t[j - 1] = (u64)p;
                c = (u64)(p >> 64);
            }
            s = (u128)t[NL] + c;
            t[NL - 1] = (u64)s;
            t[NL] = t[NL + 1] + (u64)(s >> 64);
            t[NL + 1] = 0;
        }
        Int res{};
        for (int i = 0; i < NL; ++i) res.w[i] = t[i];
        if (t[NL] || res.cmp_ge(N)) res = Int::sub_raw(res, N);
        return res;
    }

    inline Int sqr(const Int& a) const { return mul(a, a); }
    inline Int to_mont(const Int& x) const { return mul(x, r2_mod); }
    inline Int from_mont(const Int& x) const { return mul(x, Int::from_u64(1)); }

    inline Int pow_u64(Int base_m, u64 exp) const {
        Int res = r_mod;
        while (exp) {
            if (exp & 1ULL) res = mul(res, base_m);
            exp >>= 1;
            if (exp) base_m = sqr(base_m);
        }
        return res;
    }

    inline Int pow_uint(Int base_m, const Int& exp) const {
        Int res = r_mod;
        int bl = exp.bit_length();
        for (int bit = bl - 1; bit >= 0; --bit) {
            res = sqr(res);
            if ((exp.w[bit >> 6] >> (bit & 63)) & 1ULL) {
                res = mul(res, base_m);
            }
        }
        return res;
    }

    inline Int pow_u256(Int base_m, const Int& exp) const {
        return pow_uint(base_m, exp);
    }
};

using Mont256 = MontInt<4>;
using Mont512 = MontInt<8>;

// =============================================================================
// 3. Deterministic 12-Base Miller-Rabin (U256, U512, arbitrary mpz_t)
//    & Safe-Prime / Balanced Semiprime Generator (up to 512+ bits, zero RNG!)
// =============================================================================

template <int NL>
inline bool is_prime_uint(const UInt<NL>& n) {
    if (n.fits_u64()) return is_prime_u64(n.w[0]);
    if ((n.w[0] & 1ULL) == 0) return false;
    static constexpr u32 small[] = {
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97
    };
    for (u32 p : small) {
        if (n.rem_u32(p) == 0) return false;
    }
    MontInt<NL> mont(n);
    UInt<NL> nm1 = UInt<NL>::sub_raw(n, UInt<NL>::from_u64(1));
    int s = nm1.ctz();
    UInt<NL> d = nm1;
    d.shr_inplace(s);
    const UInt<NL> one_m = mont.r_mod;
    const UInt<NL> neg_one_m = UInt<NL>::sub_raw(n, one_m);

    static constexpr u64 bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 a : bases) {
        UInt<NL> x = mont.pow_uint(mont.to_mont(UInt<NL>::from_u64(a)), d);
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

inline bool is_prime_u256(const U256& n) { return is_prime_uint<4>(n); }
inline bool is_prime_u512(const U512& n) { return is_prime_uint<8>(n); }

// 100% deterministic (zero-RNG) Miller-Rabin for arbitrary bit-length mpz_t!
inline bool is_prime_mpz_det(const mpz_t n) {
    if (mpz_sgn(n) <= 0) return false;
    size_t bl = mpz_sizeinbase(n, 2);
    if (bl <= 256) return is_prime_u256(U256::from_mpz(n));
    if (bl <= 512) return is_prime_u512(U512::from_mpz(n));
    if (mpz_even_p(n)) return false;
    static constexpr u32 small[] = {
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97
    };
    for (u32 p : small) {
        if (mpz_fdiv_ui(n, p) == 0) return false;
    }
    mpz_t nm1, d, base, x;
    mpz_init(nm1); mpz_init(d); mpz_init(base); mpz_init(x);
    mpz_sub_ui(nm1, n, 1);
    mp_bitcnt_t s = mpz_scan1(nm1, 0);
    mpz_fdiv_q_2exp(d, nm1, s);
    static constexpr u64 bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    bool ok = true;
    for (u64 a : bases) {
        mpz_set_ui(base, a);
        mpz_powm(x, base, d, n);
        if (mpz_cmp_ui(x, 1) == 0 || mpz_cmp(x, nm1) == 0) continue;
        bool comp = true;
        for (mp_bitcnt_t r = 1; r < s; ++r) {
            mpz_mul(x, x, x);
            mpz_mod(x, x, n);
            if (mpz_cmp(x, nm1) == 0) { comp = false; break; }
        }
        if (comp) { ok = false; break; }
    }
    mpz_clear(nm1); mpz_clear(d); mpz_clear(base); mpz_clear(x);
    return ok;
}

inline void next_prime_mpz(mpz_t out, const mpz_t start) {
    mpz_set(out, start);
    if (mpz_cmp_ui(out, 2) <= 0) { mpz_set_ui(out, 2); return; }
    if (mpz_even_p(out)) mpz_add_ui(out, out, 1);
    while (!is_prime_mpz_det(out)) mpz_add_ui(out, out, 2);
}

// Fast deterministic safe-prime generator: p = 2*r + 1 with both r, p prime
inline void next_safe_prime_mpz(mpz_t out, const mpz_t start) {
    mpz_t r, cand;
    mpz_init(r); mpz_init(cand);
    mpz_fdiv_q_2exp(r, start, 1);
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

// Deterministic balanced semiprime generator of exact `bits` bit-length (arbitrary bits!)
inline void make_semiprime_mpz(mpz_t p_out, mpz_t q_out, mpz_t N_out, int bits, int seed_idx, bool safe_prime) {
    int half = bits / 2;
    int other = bits - half;
    double c1 = 1.37 + 0.017 * seed_idx;
    double c2 = 1.73 + 0.023 * seed_idx;
    if (c1 * c2 >= 3.8) {
        c1 = 1.41 + 0.011 * (seed_idx % 10);
        c2 = 1.63 + 0.013 * (seed_idx % 10);
    }

    auto make_start = [](mpz_t dst, int b_len, double c) {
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
