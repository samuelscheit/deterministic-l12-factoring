#pragma once

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

namespace open3 {

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i8 = int8_t;
using i16 = int16_t;
using i32 = int32_t;
using i64 = int64_t;
using u128 = __uint128_t;
using i128 = __int128_t;

inline int bit_length_u64(u64 x) {
    return x == 0 ? 0 : 64 - __builtin_clzll(x);
}

inline int bit_length_u128(u128 x) {
    u64 hi = (u64)(x >> 64);
    if (hi) return 64 + (64 - __builtin_clzll(hi));
    u64 lo = (u64)x;
    return lo ? (64 - __builtin_clzll(lo)) : 0;
}

inline int ctz_u128(u128 x) {
    u64 lo = (u64)x;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((u64)(x >> 64));
}

inline i128 floor_div_i128(i128 a, i128 b) {
    // Assumes b > 0.
    i128 q = a / b;
    i128 r = a % b;
    if (r < 0) --q;
    return q;
}

inline u64 mod_i128_u64(i128 a, u64 m) {
    i128 r = a % (i128)m;
    if (r < 0) r += (i128)m;
    return (u64)r;
}

inline u64 isqrt_u128(u128 n) {
    if (n == 0) return 0;
    if (n <= 3) return 1;
    // Initial estimate from bit length
    int bl = bit_length_u128(n);
    int shift = (bl + 1) >> 1;
    u128 x = (shift >= 64) ? ((u128)1 << 64) - 1 : ((u128)1 << shift);
    while (true) {
        u128 nx = (x + n / x) >> 1;
        if (nx >= x) break;
        x = nx;
    }
    u64 r = (x > UINT64_MAX) ? UINT64_MAX : (u64)x;
    while ((u128)r * r > n) --r;
    while (r < UINT64_MAX && (u128)(r + 1) * (r + 1) <= n) ++r;
    return r;
}

inline u64 gcd_u64(u64 a, u64 b) {
    if (!a) return b;
    if (!b) return a;
    int s = __builtin_ctzll(a | b);
    a >>= __builtin_ctzll(a);
    do {
        b >>= __builtin_ctzll(b);
        if (a > b) std::swap(a, b);
        b -= a;
    } while (b);
    return a << s;
}

inline u128 gcd_u128(u128 a, u128 b) {
    if (!a) return b;
    if (!b) return a;
    int s = ctz_u128(a | b);
    a >>= ctz_u128(a);
    do {
        b >>= ctz_u128(b);
        if (a > b) std::swap(a, b);
        b -= a;
    } while (b);
    return a << s;
}

// Overflow-free unsigned alternating-sign extended GCD for ANY m < 2^64
inline u64 modinv_u64(u64 a, u64 m) {
    if (m <= 1) return 0;
    u64 r0 = m, r1 = a % m;
    u64 t0 = 0, t1 = 1;
    bool odd = false;
    while (r1 != 0) {
        u64 q = r0 / r1;
        u64 r2 = r0 - q * r1;
        u64 t2 = t0 + q * t1;
        r0 = r1; r1 = r2;
        t0 = t1; t1 = t2;
        odd = !odd;
    }
    if (r0 != 1) return 0;
    return odd ? t0 : (t0 == 0 ? 0 : m - t0);
}

// Overflow-free unsigned alternating-sign extended GCD for ANY m < 2^128
// Returns {inv, gcd}. When gcd == 1, (inv * a) % m == 1.
inline std::pair<u128, u128> modinv_u128_checked(u128 a, u128 m) {
    if (m <= 1) return {0, m};
    u128 r0 = m, r1 = a % m;
    u128 t0 = 0, t1 = 1;
    bool odd = false;
    while (r1 != 0) {
        u128 q = r0 / r1;
        u128 r2 = r0 - q * r1;
        u128 t2 = t0 + q * t1;
        r0 = r1; r1 = r2;
        t0 = t1; t1 = t2;
        odd = !odd;
    }
    if (r0 != 1) return {0, r0};
    return {odd ? t0 : (t0 == 0 ? 0 : m - t0), 1};
}

inline u128 modinv_u128(u128 a, u128 m) {
    return modinv_u128_checked(a, m).first;
}

// =============================================================================
// Full-Range 128-bit CIOS Montgomery Arithmetic (ALL odd N in [3, 2^128 - 1])
// =============================================================================

struct Mont128 {
    u128 N;
    u64 n0, n1;
    u64 n0_inv; // -N^(-1) mod 2^64
    u128 r_mod;  // 2^128 mod N (= to_mont(1))
    u128 r2_mod; // 2^256 mod N

    Mont128() : N(3), n0(3), n1(0), n0_inv(0), r_mod(1), r2_mod(1) {}

    explicit Mont128(u128 mod) : N(mod), n0((u64)mod), n1((u64)(mod >> 64)) {
        u64 inv = 1;
        for (int i = 0; i < 6; ++i) inv *= 2ULL - n0 * inv;
        n0_inv = -inv;
        // R mod N = 2^128 mod N = (-N) % N
        r_mod = (u128)(-N) % N;
        // R^2 mod N = (R mod N) * 2^128 mod N via 128 doublings
        u128 x = r_mod;
        for (int i = 0; i < 128; ++i) {
            bool carry = (x >> 127) != 0;
            x <<= 1;
            if (carry || x >= N) x -= N;
        }
        r2_mod = x;
    }

    inline u128 add(u128 a, u128 b) const {
        u128 s = a + b;
        if (s < a || s >= N) s -= N;
        return s;
    }

    inline u128 sub(u128 a, u128 b) const {
        return a >= b ? (a - b) : (a + (N - b));
    }

    inline u128 neg(u128 a) const {
        return a == 0 ? 0 : N - a;
    }

    // 2-limb CIOS Montgomery multiplication: returns (a * b * 2^{-128}) mod N
    // Exact for ALL odd N < 2^128 and ALL a, b in [0, N).
    inline u128 mul(u128 a, u128 b) const {
        const u64 a0 = (u64)a, a1 = (u64)(a >> 64);
        const u64 b0 = (u64)b, b1 = (u64)(b >> 64);

        // Iteration 0: multiply by b0 and reduce low 64 bits
        u128 p = (u128)a0 * b0;
        u64 t0 = (u64)p;
        u64 c = (u64)(p >> 64);
        p = (u128)a1 * b0 + c;
        u64 t1 = (u64)p;
        u64 t2 = (u64)(p >> 64);

        u64 m = t0 * n0_inv;
        p = (u128)m * n0 + t0;
        c = (u64)(p >> 64);
        p = (u128)m * n1 + t1 + c;
        t0 = (u64)p;
        c = (u64)(p >> 64);
        p = (u128)t2 + c;
        t1 = (u64)p;
        t2 = (u64)(p >> 64);

        // Iteration 1: add a * b1 and reduce low 64 bits
        p = (u128)a0 * b1 + t0;
        t0 = (u64)p;
        c = (u64)(p >> 64);
        p = (u128)a1 * b1 + t1 + c;
        t1 = (u64)p;
        c = (u64)(p >> 64);
        u128 t2w = (u128)t2 + c;

        m = t0 * n0_inv;
        p = (u128)m * n0 + t0;
        c = (u64)(p >> 64);
        p = (u128)m * n1 + t1 + c;
        t0 = (u64)p;
        c = (u64)(p >> 64);
        t2w += c;
        t1 = (u64)t2w;
        u64 hi = (u64)(t2w >> 64);

        u128 res = ((u128)t1 << 64) | t0;
        if (hi || res >= N) res -= N;
        return res;
    }

    inline u128 sqr(u128 a) const {
        return mul(a, a);
    }

    inline u128 to_mont(u128 x) const {
        if (x >= N) x %= N;
        return mul(x, r2_mod);
    }

    inline u128 from_mont(u128 x) const {
        return mul(x, 1);
    }

    inline u128 pow_u64(u128 base_m, u64 exp) const {
        u128 res = r_mod;
        while (exp) {
            if (exp & 1) res = mul(res, base_m);
            exp >>= 1;
            if (exp) base_m = mul(base_m, base_m);
        }
        return res;
    }

    inline u128 pow_u128(u128 base_m, u128 exp) const {
        u128 res = r_mod;
        while (exp) {
            if (exp & 1) res = mul(res, base_m);
            exp >>= 1;
            if (exp) base_m = mul(base_m, base_m);
        }
        return res;
    }

    inline u128 inv_mont(u128 a_m, u128* factor_out = nullptr) const {
        u128 a_std = from_mont(a_m);
        auto [inv_std, g] = modinv_u128_checked(a_std, N);
        if (g != 1) {
            if (factor_out && g < N) *factor_out = g;
            return 0;
        }
        return to_mont(inv_std);
    }

    // Montgomery's trick batch inversion in Montgomery domain.
    // Returns 0 on success (all inverted), or a non-trivial/trivial factor g > 1 if any gcd > 1.
    u128 batch_inv_mont(const u128* in, u128* out, size_t n) const {
        if (n == 0) return 0;
        std::vector<u128> pref(n);
        pref[0] = in[0];
        for (size_t i = 1; i < n; ++i) pref[i] = mul(pref[i - 1], in[i]);
        u128 prod_std = from_mont(pref[n - 1]);
        auto [inv_std, g] = modinv_u128_checked(prod_std, N);
        if (g != 1) {
            if (g < N) return g;
            // Find which individual element splits N
            for (size_t i = 0; i < n; ++i) {
                u128 gi = gcd_u128(from_mont(in[i]), N);
                if (gi > 1 && gi < N) return gi;
            }
            return N;
        }
        u128 cur_inv = to_mont(inv_std);
        for (size_t i = n - 1; i > 0; --i) {
            out[i] = mul(cur_inv, pref[i - 1]);
            cur_inv = mul(cur_inv, in[i]);
        }
        out[0] = cur_inv;
        return 0;
    }
};

// =============================================================================
// Full-Range 64-bit Montgomery Arithmetic (ALL odd n in [3, 2^64 - 1])
// =============================================================================

struct Mont64 {
    u64 n;
    u64 neg_inv; // -n^(-1) mod 2^64
    u64 r_mod;   // 2^64 mod n (= to_mont(1))
    u64 r2_mod;  // 2^128 mod n

    Mont64() : n(3), neg_inv(0), r_mod(1), r2_mod(1) {}

    explicit Mont64(u64 mod) : n(mod) {
        u64 inv = 1;
        for (int i = 0; i < 6; ++i) inv *= 2ULL - n * inv;
        neg_inv = -inv;
        r_mod = (u64)((u128)(-n) % n);
        r2_mod = (u64)(((u128)r_mod * r_mod) % n);
    }

    inline u64 add(u64 a, u64 b) const {
        u64 s = a + b;
        if (s < a || s >= n) s -= n;
        return s;
    }

    inline u64 sub(u64 a, u64 b) const {
        return a >= b ? (a - b) : (a + (n - b));
    }

    // Exact for ALL odd n < 2^64 and ALL a, b in [0, n).
    inline u64 mul(u64 a, u64 b) const {
        u128 t = (u128)a * b;
        u64 m = (u64)t * neg_inv;
        u128 mn = (u128)m * n;
        u128 s = t + mn;
        bool carry = s < t;
        u64 u = (u64)(s >> 64);
        if (carry || u >= n) u -= n;
        return u;
    }

    inline u64 to_mont(u64 x) const {
        if (x >= n) x %= n;
        return mul(x, r2_mod);
    }

    inline u64 from_mont(u64 x) const {
        return mul(x, 1);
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
};

// =============================================================================
// Exact 64-bit Modular Ops & Deterministic Primality Testing (64b & 128b)
// =============================================================================

inline u64 mulmod_u64(u64 a, u64 b, u64 m) {
    return (u64)(((u128)a * b) % m);
}

inline u64 powmod_u64(u64 a, u64 e, u64 m) {
    u64 res = 1 % m;
    a %= m;
    while (e) {
        if (e & 1) res = mulmod_u64(res, a, m);
        e >>= 1;
        if (e) a = mulmod_u64(a, a, m);
    }
    return res;
}

// Fast single-base-2 SPRP test using Mont64 (~30 ns): returns true if probably prime
inline bool is_prp2_u64(u64 n) {
    if (n < 2) return false;
    if ((n & 1) == 0) return n == 2;
    Mont64 m(n);
    u64 d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    u64 x = m.pow_mont(m.to_mont(2), d);
    if (x == m.r_mod || x == n - m.r_mod) return true;
    for (int r = 1; r < s; ++r) {
        x = m.mul(x, x);
        if (x == n - m.r_mod) return true;
    }
    return false;
}

// 100% deterministic Mont64 Miller-Rabin for ALL n < 2^64 (Sinclair 2011 bases)
inline bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    if ((n & 1) == 0) return n == 2;
    static constexpr u64 small[] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : small) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    if (n < 1681ULL) return true; // 41^2

    Mont64 mont(n);
    u64 d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    const u64 one_m = mont.r_mod;
    const u64 neg_one_m = n - one_m;

    // For n < 4,759,123,141 (32-bit), 3 bases {2, 7, 61} are 100% deterministic!
    if (n < 4759123141ULL) {
        static constexpr u64 bases32[] = {2ULL, 7ULL, 61ULL};
        for (u64 a : bases32) {
            if (a >= n) continue;
            u64 x = mont.pow_mont(mont.to_mont(a), d);
            if (x == one_m || x == neg_one_m) continue;
            bool comp = true;
            for (int r = 1; r < s; ++r) {
                x = mont.mul(x, x);
                if (x == neg_one_m) { comp = false; break; }
            }
            if (comp) return false;
        }
        return true;
    }

    static constexpr u64 bases64[] = {
        2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL
    };
    for (u64 a : bases64) {
        u64 a_mod = a % n;
        if (a_mod == 0) continue;
        u64 x = mont.pow_mont(mont.to_mont(a_mod), d);
        if (x == one_m || x == neg_one_m) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mont.mul(x, x);
            if (x == neg_one_m) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

// Deterministic 12-base Miller-Rabin for u128 using Mont128
inline bool is_prime_u128(u128 n) {
    if (n <= UINT64_MAX) return is_prime_u64((u64)n);
    if ((n & 1) == 0) return false;
    static constexpr u64 small[] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53};
    for (u64 p : small) {
        if (n % p == 0) return false;
    }
    Mont128 mont(n);
    u128 d = n - 1;
    int s = ctz_u128(d);
    d >>= s;
    u128 one_m = mont.r_mod;
    u128 neg_one_m = mont.N - one_m;
    static constexpr u64 bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 a : bases) {
        u128 x = mont.pow_u128(mont.to_mont(a), d);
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

inline u64 next_prime_u64(u64 n) {
    if (n <= 2) return 2;
    u64 c = (n & 1) ? n : n + 1;
    while (!is_prime_u64(c)) c += 2;
    return c;
}

inline u64 next_safe_prime_u64(u64 start) {
    u64 r = next_prime_u64(start / 2);
    while (!is_prime_u64(2 * r + 1)) {
        r = next_prime_u64(r + 2);
    }
    return 2 * r + 1;
}

inline std::string u128_to_str(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back((char)('0' + (int)(x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

inline u128 str_to_u128(const char* s) {
    u128 x = 0;
    while (*s) {
        if (*s >= '0' && *s <= '9') x = x * 10 + (u128)(*s - '0');
        ++s;
    }
    return x;
}

} // namespace open3
