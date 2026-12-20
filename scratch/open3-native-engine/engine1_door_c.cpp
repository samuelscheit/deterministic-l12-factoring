#include "common/factor_common.hpp"
#include "common/mont128.hpp"
#include "common/ntt_poly.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace open3;

namespace {

// =============================================================================
// Exact 256-bit helper for recover_from_sum(N, a, b, s) (zero external libs!)
// =============================================================================

struct U256 {
    u64 w[4] = {0, 0, 0, 0}; // little-endian limbs

    static U256 from_u128(u128 x) {
        U256 r;
        r.w[0] = (u64)x;
        r.w[1] = (u64)(x >> 64);
        return r;
    }

    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }

    int bit_length() const {
        for (int i = 3; i >= 0; --i) {
            if (w[i]) return i * 64 + (64 - __builtin_clzll(w[i]));
        }
        return 0;
    }

    int cmp(const U256& o) const {
        for (int i = 3; i >= 0; --i) {
            if (w[i] != o.w[i]) return w[i] < o.w[i] ? -1 : 1;
        }
        return 0;
    }

    static U256 add(const U256& a, const U256& b) {
        U256 r;
        u128 c = 0;
        for (int i = 0; i < 4; ++i) {
            u128 s = (u128)a.w[i] + b.w[i] + c;
            r.w[i] = (u64)s;
            c = s >> 64;
        }
        return r;
    }

    static U256 sub(const U256& a, const U256& b) {
        U256 r;
        u64 borrow = 0;
        for (int i = 0; i < 4; ++i) {
            u128 ai = a.w[i];
            u128 sub_v = (u128)b.w[i] + borrow;
            if (ai >= sub_v) {
                r.w[i] = (u64)(ai - sub_v);
                borrow = 0;
            } else {
                r.w[i] = (u64)((((u128)1 << 64) + ai) - sub_v);
                borrow = 1;
            }
        }
        return r;
    }

    static U256 mul_u128(u128 a, u128 b) {
        u64 a0 = (u64)a, a1 = (u64)(a >> 64);
        u64 b0 = (u64)b, b1 = (u64)(b >> 64);
        U256 r;
        u128 p00 = (u128)a0 * b0;
        u128 p01 = (u128)a0 * b1;
        u128 p10 = (u128)a1 * b0;
        u128 p11 = (u128)a1 * b1;
        r.w[0] = (u64)p00;
        u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10;
        r.w[1] = (u64)mid;
        u128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (u64)p11;
        r.w[2] = (u64)hi;
        r.w[3] = (u64)((hi >> 64) + (p11 >> 64));
        return r;
    }

    static U256 sqr_u128(u128 a) { return mul_u128(a, a); }

    // Binary integer square root for U256 (returns u128 since sqrt(U256) < 2^128)
    static u128 isqrt(const U256& n) {
        if (n.is_zero()) return 0;
        int bl = n.bit_length();
        int bit = (bl - 1) >> 1;
        u128 res = 0;
        for (int b = bit; b >= 0; --b) {
            u128 cand = res | ((u128)1 << b);
            if (sqr_u128(cand).cmp(n) <= 0) res = cand;
        }
        return res;
    }
};

// Solve a*p + b*q = s and p*q = N => a*p^2 - s*p + b*N = 0
std::pair<u128, u128> recover_from_sum(u128 N, i64 a, i64 b, i128 s) {
    u128 abs_s = (s < 0) ? (u128)(-s) : (u128)s;
    U256 s2 = U256::sqr_u128(abs_s);
    u128 four_ab = (u128)(4LL * a * (b < 0 ? -b : b));
    U256 term = U256::mul_u128(four_ab, N);

    U256 disc;
    if (b > 0) {
        if (s2.cmp(term) < 0) return {0, 0};
        disc = U256::sub(s2, term);
    } else {
        disc = U256::add(s2, term);
    }
    u128 rt = U256::isqrt(disc);
    if (U256::sqr_u128(rt).cmp(disc) != 0) return {0, 0};

    i128 rt_s = (i128)rt;
    i128 cands[2] = {s - rt_s, s + rt_s};
    u128 denom = (u128)(2 * a);
    for (i128 num : cands) {
        if (num > 0 && ((u128)num % denom == 0)) {
            u128 p = (u128)num / denom;
            if (p > 1 && p < N && N % p == 0) {
                u128 q = N / p;
                return {std::min(p, q), std::max(p, q)};
            }
        }
    }
    return {0, 0};
}

// =============================================================================
// 1. Prime-Power Factorization & Composite Set Builder
// =============================================================================

struct PrimePow {
    u32 p;
    u8 e;
};

struct DItem {
    u32 d;
    std::vector<PrimePow> facs;
};

enum class DoorCMode { Prime, SqFree, AllOdd };

const char* mode_name(DoorCMode m) {
    switch (m) {
        case DoorCMode::Prime: return "prime";
        case DoorCMode::SqFree: return "sqfree";
        case DoorCMode::AllOdd: return "all_odd";
    }
    return "sqfree";
}

std::vector<DItem> build_composite_set(u32 D, DoorCMode mode, const std::vector<u32>& spf) {
    u32 lo = (D & 1) ? D : D + 1;
    std::vector<DItem> items;
    items.reserve(D / 2 + 16);
    for (u32 d = lo; d <= 2 * D; d += 2) {
        u32 x = d;
        std::vector<PrimePow> facs;
        bool sqfree = true;
        while (x > 1) {
            u32 p = spf[x];
            u8 e = 0;
            while (x % p == 0) { x /= p; ++e; }
            if (e > 1) sqfree = false;
            facs.push_back({p, e});
        }
        if (mode == DoorCMode::Prime) {
            if (facs.size() == 1 && facs[0].e == 1) items.push_back({d, std::move(facs)});
        } else if (mode == DoorCMode::SqFree) {
            if (sqfree) items.push_back({d, std::move(facs)});
        } else {
            items.push_back({d, std::move(facs)});
        }
    }
    // Sort lexicographically by prime factors (smallest prime first) to maximize internal LCM sharing!
    std::sort(items.begin(), items.end(), [](const DItem& a, const DItem& b) {
        size_t n = std::min(a.facs.size(), b.facs.size());
        for (size_t i = 0; i < n; ++i) {
            if (a.facs[i].p != b.facs[i].p) return a.facs[i].p < b.facs[i].p;
        }
        if (a.facs.size() != b.facs.size()) return a.facs.size() < b.facs.size();
        return a.d < b.d;
    });
    return items;
}

// =============================================================================
// 2. Zero-Bigint Prime-Power LCM Exponent Tree with 4-bit Windowed Mont128
// =============================================================================

// 4-bit fixed-window Montgomery exponentiation for 128-bit packed exponent chunks
inline u128 mont_pow_u128_win4(const Mont128& mont, u128 base_m, u128 exp) {
    if (exp == 0) return mont.r_mod;
    int bl = bit_length_u128(exp);
    if (bl <= 20) return mont.pow_u64(base_m, (u64)exp);
    u128 tab[16];
    tab[0] = mont.r_mod;
    tab[1] = base_m;
    for (int i = 2; i < 16; ++i) tab[i] = mont.mul(tab[i - 1], base_m);

    int top_nib = (bl - 1) >> 2;
    u128 res = tab[(exp >> (top_nib * 4)) & 15];
    for (int nib = top_nib - 1; nib >= 0; --nib) {
        res = mont.sqr(res);
        res = mont.sqr(res);
        res = mont.sqr(res);
        res = mont.sqr(res);
        u32 d = (u32)((exp >> (nib * 4)) & 15);
        if (d) res = mont.mul(res, tab[d]);
    }
    return res;
}

inline u64 ipow_u64(u64 p, int e) {
    u64 r = 1;
    for (int i = 0; i < e; ++i) r *= p;
    return r;
}

// Apply exponent = prod (p^e) to x_m by packing prime powers into u128 chunks
inline u128 apply_prime_power_prod(
    const Mont128& mont,
    u128 x_m,
    const std::vector<PrimePow>& exps,
    double& exp_bits_accum
) {
    if (exps.empty()) return x_m;
    u128 chunk = 1;
    static constexpr u128 MAX_U128 = ~(u128)0;
    for (const auto& pe : exps) {
        u64 m = ipow_u64(pe.p, pe.e);
        if (chunk > MAX_U128 / m) {
            exp_bits_accum += (double)bit_length_u128(chunk);
            x_m = mont_pow_u128_win4(mont, x_m, chunk);
            chunk = m;
        } else {
            chunk *= m;
        }
    }
    if (chunk > 1) {
        exp_bits_accum += (double)bit_length_u128(chunk);
        x_m = mont_pow_u128_win4(mont, x_m, chunk);
    }
    return x_m;
}

struct LcmTreeResult {
    u128 Gamma_raw_m;          // base^(L_root) in Mont form
    std::vector<u128> g_list_m; // g_d = base^(L_root / d^2) in Mont form
    double L_root_bits;
    double tree_exp_bits;
};

LcmTreeResult build_lcm_exponent_tree(
    const Mont128& mont,
    u64 base,
    const std::vector<DItem>& items
) {
    const size_t K = items.size();
    assert(K >= 1);

    // Binary tree stored with recursive node index 1..(4*K)
    // We only store edge deltas (left_delta[u], right_delta[u]) during bottom-up build!
    std::vector<std::vector<PrimePow>> left_delta(4 * K);
    std::vector<std::vector<PrimePow>> right_delta(4 * K);

    auto build = [&](auto&& self, size_t u, size_t l, size_t r) -> std::vector<PrimePow> {
        if (r - l == 1) {
            std::vector<PrimePow> v;
            v.reserve(items[l].facs.size());
            for (const auto& pe : items[l].facs) {
                v.push_back({pe.p, (u8)(2 * pe.e)});
            }
            return v;
        }
        size_t mid = l + ((r - l) >> 1);
        auto L = self(self, u << 1, l, mid);
        auto R = self(self, (u << 1) | 1, mid, r);

        std::vector<PrimePow> merged;
        merged.reserve(L.size() + R.size());
        auto& ld = left_delta[u];
        auto& rd = right_delta[u];
        size_t i = 0, j = 0;
        while (i < L.size() && j < R.size()) {
            if (L[i].p < R[j].p) {
                merged.push_back(L[i]);
                rd.push_back(L[i]);
                ++i;
            } else if (L[i].p > R[j].p) {
                merged.push_back(R[j]);
                ld.push_back(R[j]);
                ++j;
            } else {
                u8 mx = std::max(L[i].e, R[j].e);
                merged.push_back({L[i].p, mx});
                if (mx > L[i].e) ld.push_back({L[i].p, (u8)(mx - L[i].e)});
                if (mx > R[j].e) rd.push_back({R[j].p, (u8)(mx - R[j].e)});
                ++i;
                ++j;
            }
        }
        while (i < L.size()) { merged.push_back(L[i]); rd.push_back(L[i]); ++i; }
        while (j < R.size()) { merged.push_back(R[j]); ld.push_back(R[j]); ++j; }
        return merged;
    };

    auto root_exps = build(build, 1, 0, K);

    double L_root_bits = 0.0;
    for (const auto& pe : root_exps) {
        L_root_bits += (double)pe.e * std::log2((double)pe.p);
    }

    double exp_bits = 0.0;
    u128 base_m = mont.to_mont(base);
    u128 Gamma_raw_m = apply_prime_power_prod(mont, base_m, root_exps, exp_bits);

    std::vector<u128> g_list_m(K);
    auto descend = [&](auto&& self, size_t u, size_t l, size_t r, u128 cur_m) -> void {
        if (r - l == 1) {
            g_list_m[l] = cur_m;
            return;
        }
        size_t mid = l + ((r - l) >> 1);
        u128 vL = apply_prime_power_prod(mont, cur_m, left_delta[u], exp_bits);
        u128 vR = apply_prime_power_prod(mont, cur_m, right_delta[u], exp_bits);
        std::vector<PrimePow>().swap(left_delta[u]);
        std::vector<PrimePow>().swap(right_delta[u]);
        self(self, u << 1, l, mid, vL);
        self(self, (u << 1) | 1, mid, r, vR);
    };
    descend(descend, 1, 0, K, base_m);

    return {Gamma_raw_m, std::move(g_list_m), L_root_bits, exp_bits};
}

// =============================================================================
// 3. Odd Coprime Pairs & Half-Root CRT Combiner
// =============================================================================

std::vector<std::pair<i64, i64>> odd_coprime_pairs(int max_sum = 100) {
    std::vector<std::pair<i64, i64>> pairs;
    for (int total = 2; total <= max_sum; total += 2) {
        for (int a = 1; a < total; a += 2) {
            int b = total - a;
            if ((b & 1) && gcd_u64((u64)a, (u64)b) == 1) {
                pairs.push_back({a, b});
                pairs.push_back({a, -b});
            }
        }
    }
    return pairs;
}

// Compute square root of (4 * a * b * N) mod p^(2e) without 128-bit overflow!
inline std::optional<u64> sqrt_4abN_mod_pp(u128 N, i64 a, i64 b, u32 p, u8 e) {
    u64 pk = ipow_u64(p, 2 * e);
    i64 ab4 = 4LL * a * b;
    i64 ab4_rem = ab4 % (i64)pk;
    if (ab4_rem < 0) ab4_rem += (i64)pk;
    u64 a_mod = (u64)(((u128)(u64)ab4_rem * (u64)(N % pk)) % pk);

    i64 r0 = tonelli_shanks_u64(a_mod % p, p);
    if (r0 <= 0) return std::nullopt;
    u64 r = (u64)r0;
    u64 cur_mod = p;
    while (cur_mod < pk) {
        u128 next_w = (u128)cur_mod * cur_mod;
        u64 next_mod = (next_w > pk) ? pk : (u64)next_w;
        u64 a_cur = a_mod % next_mod;
        u64 r2 = (u64)(((u128)r * r) % next_mod);
        u64 diff = (a_cur >= r2) ? (a_cur - r2) : (a_cur + next_mod - r2);
        u64 inv2r = modinv_u64((2 * r) % next_mod, next_mod);
        r = (u64)((r + (u128)diff * inv2r) % next_mod);
        cur_mod = next_mod;
    }
    return r;
}

// =============================================================================
// 4. Main Native Door C O~(N^{1/6}) Factoring Driver
// =============================================================================

struct DoorCResult {
    u128 p = 0;
    u128 q = 0;
    DoorCMode mode = DoorCMode::SqFree;
    u32 D = 0;
    size_t K = 0;
    size_t deg_F = 0;
    size_t eval_pts_total = 0;
    size_t pairs_tried = 0;
    i64 hit_a = 0, hit_b = 0;
    u32 hit_d = 0;
    double L_root_bits = 0.0;
    double tree_exp_bits = 0.0;
    double avg_sqrts_per_d = 0.0;
    double t_tree = 0.0;
    double t_poly = 0.0;
    double t_pts = 0.0;
    double t_eval = 0.0;
    double t_total = 0.0;
    std::string note;
};

DoorCResult factor_door_c(
    u128 N,
    DoorCMode mode,
    double D_scale_override = -1.0,
    double cW_override = -1.0,
    double aspect_bound = 2.2,
    int max_pairs = 120,
    u64 base = 2
) {
    double t0 = now_sec();
    DoorCResult res;
    res.mode = mode;

    if ((N & 1) == 0) {
        res.p = 2; res.q = N / 2; res.t_total = now_sec() - t0; res.note = "even";
        return res;
    }
    u128 g0 = gcd_u128(base, N);
    if (g0 > 1 && g0 < N) {
        res.p = std::min(g0, N / g0); res.q = std::max(g0, N / g0);
        res.t_total = now_sec() - t0; res.note = "gcd_base";
        return res;
    }

    double D_scale = D_scale_override;
    if (D_scale <= 0.0) {
        if (mode == DoorCMode::Prime) D_scale = 0.75;
        else if (mode == DoorCMode::SqFree) D_scale = 0.50;
        else D_scale = 0.48;
    }
    double cW = cW_override;
    if (cW <= 0.0) {
        cW = (mode == DoorCMode::Prime) ? 4.0 : 2.2;
    }

    double N_sixth = std::pow((double)N, 1.0 / 6.0);
    u32 D = (u32)std::max(17.0, std::round(D_scale * N_sixth));
    res.D = D;

    auto spf = sieve_spf(2 * D);
    for (u32 p = 3; p <= 2 * D; p += 2) {
        if (spf[p] == p && N % p == 0) {
            u128 q = N / p;
            res.p = std::min<u128>(p, q); res.q = std::max<u128>(p, q);
            res.t_total = now_sec() - t0; res.note = "small_prime";
            return res;
        }
    }

    auto items = build_composite_set(D, mode, spf);
    const size_t K = items.size();
    res.K = K;

    Mont128 mont(N);

    // Collect unique (p, e) prime powers across items (indexed by compact integer ID)
    // Max p <= 2*D, max e <= 20 => pack key = ((u64)p << 8) | e
    std::vector<std::pair<u32, u8>> unique_pp;
    std::unordered_map<u64, u32> pp_to_id;
    std::vector<std::vector<u32>> item_pp_ids(K);
    for (size_t i = 0; i < K; ++i) {
        item_pp_ids[i].reserve(items[i].facs.size());
        for (const auto& pe : items[i].facs) {
            u64 key = ((u64)pe.p << 8) | pe.e;
            auto it = pp_to_id.find(key);
            u32 id;
            if (it == pp_to_id.end()) {
                id = (u32)unique_pp.size();
                pp_to_id[key] = id;
                unique_pp.push_back({pe.p, pe.e});
            } else {
                id = it->second;
            }
            item_pp_ids[i].push_back(id);
        }
    }
    std::vector<u64> unique_pp_mod(unique_pp.size());
    for (size_t i = 0; i < unique_pp.size(); ++i) {
        unique_pp_mod[i] = ipow_u64(unique_pp[i].first, 2 * unique_pp[i].second);
    }

    // Step 1: Prime-Power LCM Exponent Tree ONCE
    double t_tree0 = now_sec();
    auto lcm_res = build_lcm_exponent_tree(mont, base, items);
    u128 Gamma_raw_m = lcm_res.Gamma_raw_m;
    u128 Gamma_m = Gamma_raw_m;
    for (int i = 0; i < 4; ++i) Gamma_m = mont.sqr(Gamma_m); // ^16
    res.L_root_bits = lcm_res.L_root_bits;
    res.tree_exp_bits = lcm_res.tree_exp_bits;
    res.t_tree = now_sec() - t_tree0;

    // Free Pollard p-1 check on Gamma - 1
    u128 Gamma_std = mont.from_mont(Gamma_m);
    u128 gp = gcd_u128(Gamma_std == 0 ? N - 1 : Gamma_std - 1, N);
    if (gp > 1 && gp < N) {
        res.p = std::min(gp, N / gp); res.q = std::max(gp, N / gp);
        res.t_total = now_sec() - t0; res.note = "p-1_hit";
        return res;
    }
    if (gp == N) {
        for (u128 gm : lcm_res.g_list_m) {
            u128 gs_std = mont.from_mont(gm);
            u128 gs = gcd_u128(gs_std == 0 ? N - 1 : gs_std - 1, N);
            if (gs > 1 && gs < N) {
                res.p = std::min(gs, N / gs); res.q = std::max(gs, N / gs);
                res.t_total = now_sec() - t0; res.note = "p-1_leaf_split";
                return res;
            }
        }
    }

    // Step 2: Prebuild ONE polynomial F(X) = prod_{j=0}^{W-1} (X - Gamma^j) mod N
    double t_poly0 = now_sec();
    u64 sqrtN = isqrt_u128(N) + 1;
    u64 M_min = 16ULL * (u64)D * (u64)D;
    size_t W = std::max<size_t>(16, (size_t)std::ceil((cW * (double)sqrtN) / (double)M_min) + 4);
    res.deg_F = W;

    std::vector<u128> roots_std(W);
    u128 cur_m = mont.r_mod;
    for (size_t j = 0; j < W; ++j) {
        roots_std[j] = mont.from_mont(cur_m);
        cur_m = mont.mul(cur_m, Gamma_m);
    }

    PolyEngine poly_eng(mont);
    auto F = poly_eng.build_product_poly(roots_std);
    res.t_poly = now_sec() - t_poly0;

    u128 factor_direct = 0;
    u128 Gamma_inv_m = mont.inv_mont(Gamma_m, &factor_direct);
    if (factor_direct > 1 && factor_direct < N) {
        res.p = std::min(factor_direct, N / factor_direct);
        res.q = std::max(factor_direct, N / factor_direct);
        res.t_total = now_sec() - t0; res.note = "inv_gamma";
        return res;
    }
    u128 Gamma_raw_inv_m = mont.inv_mont(Gamma_raw_m, &factor_direct);
    if (factor_direct > 1 && factor_direct < N) {
        res.p = std::min(factor_direct, N / factor_direct);
        res.q = std::max(factor_direct, N / factor_direct);
        res.t_total = now_sec() - t0; res.note = "inv_gamma_raw";
        return res;
    }
    u128 Gamma_W_inv_m = mont.pow_u64(Gamma_inv_m, (u64)W);
    std::array<u128, 16> Gamma_raw_inv_pow;
    Gamma_raw_inv_pow[0] = mont.r_mod;
    for (int k = 1; k < 16; ++k) {
        Gamma_raw_inv_pow[k] = mont.mul(Gamma_raw_inv_pow[k - 1], Gamma_raw_inv_m);
    }

    // Precompute mod-16 image table for odd (a, b): ALWAYS size 2!
    u32 N16 = (u32)(N & 15);
    static constexpr u32 odd16[8] = {1, 3, 5, 7, 9, 11, 13, 15};
    u32 inv16[16] = {};
    for (u32 r : odd16) inv16[r] = (u32)modinv_u64(r, 16);
    std::array<std::array<u32, 2>, 256> im16_table{};
    for (u32 a16 : odd16) {
        for (u32 b16 : odd16) {
            u32 seen_mask = 0;
            int cnt = 0;
            u32 vals[2] = {0, 0};
            for (u32 r : odd16) {
                u32 v = (a16 * r + b16 * N16 * inv16[r]) & 15;
                if (!(seen_mask & (1U << v))) {
                    seen_mask |= (1U << v);
                    if (cnt < 2) vals[cnt++] = v;
                }
            }
            if (vals[0] > vals[1]) std::swap(vals[0], vals[1]);
            im16_table[(a16 << 4) | b16] = {vals[0], vals[1]};
        }
    }

    std::vector<u32> inv_d2_mod16(K);
    for (size_t i = 0; i < K; ++i) {
        u32 d2_16 = (u32)(((u64)items[i].d * items[i].d) & 15);
        inv_d2_mod16[i] = inv16[d2_16];
    }

    // Lazy cache for g_d^N, g_d^{-N}, g_d^{-1} (all in Mont form)
    std::vector<u8> has_gN(K, 0);
    std::vector<u128> g_N_m(K, 0);
    std::vector<u128> g_N_inv_m(K, 0);

    // Step 3: Sweep small odd coprime pairs (a, b)
    auto pairs = odd_coprime_pairs(100);
    size_t total_sqrts_generated = 0;
    std::vector<std::optional<u64>> pp_sqrt_cache(unique_pp.size());

    struct HalfRootJob {
        u32 leaf_idx;
        u64 r_half;
        u128 u_m; // g_d^{r_half} in Mont form
    };
    struct EvalMeta {
        u32 d;
        u64 r_crt;
        i64 j_start;
    };

    for (const auto& [a, b] : pairs) {
        if ((int)res.pairs_tried >= max_pairs) break;
        ++res.pairs_tried;

        double t_pts0 = now_sec();
        u32 a16 = (u32)(a & 15);
        u32 b16 = (u32)((b % 16 + 16) & 15);
        const auto im16 = im16_table[(a16 << 4) | b16];

        i128 s_lo, s_hi;
        if (b > 0) {
            // s_lo = 2 * isqrt(a * b * N)
            // Compute cleanly via long double lower margin or exact u128 when possible
            u128 ab = (u128)((u64)a * (u64)b);
            if (N <= ((~(u128)0) / ab)) {
                s_lo = (i128)(2ULL * isqrt_u128(ab * N));
            } else {
                long double est = 2.0L * std::sqrt((long double)ab * (long double)N);
                s_lo = (i128)std::floor(est) - 16;
            }
            double coef = std::max((double)a * aspect_bound + (double)b / aspect_bound,
                                   (double)a / aspect_bound + (double)b * aspect_bound);
            s_hi = (i128)std::ceil(coef * (double)sqrtN) + 16;
        } else {
            double b_abs = (double)(-b);
            s_lo = -(i128)std::ceil(b_abs * aspect_bound * (double)sqrtN) - 16;
            s_hi = (i128)std::ceil((double)a * aspect_bound * (double)sqrtN) + 16;
        }

        // Compute sqrt(4*a*b*N) mod p^(2e) ONCE per unique prime power!
        for (size_t id = 0; id < unique_pp.size(); ++id) {
            pp_sqrt_cache[id] = sqrt_4abN_mod_pp(N, a, b, unique_pp[id].first, unique_pp[id].second);
        }

        // Phase A: CRT combine surviving leaves into complementary half-root pairs (r, d^2 - r)
        std::vector<HalfRootJob> half_jobs;
        half_jobs.reserve(K);
        std::vector<u32> active_leaves;
        std::vector<u32> need_inv_leaves;
        std::vector<u64> crt_roots;

        for (size_t idx = 0; idx < K; ++idx) {
            const auto& pids = item_pp_ids[idx];
            bool ok = true;
            for (u32 id : pids) {
                if (!pp_sqrt_cache[id].has_value()) { ok = false; break; }
            }
            if (!ok) continue;

            // Fix first factor to +r0, take +-r for remaining factors => exactly 2^{t-1} half-roots!
            u64 cur_mod = unique_pp_mod[pids[0]];
            crt_roots.clear();
            crt_roots.push_back(*pp_sqrt_cache[pids[0]]);
            for (size_t f = 1; f < pids.size(); ++f) {
                u32 id = pids[f];
                u64 m2 = unique_pp_mod[id];
                u64 r2_pos = *pp_sqrt_cache[id];
                u64 r2_neg = m2 - r2_pos;
                u64 inv_m1 = modinv_u64(cur_mod % m2, m2);
                size_t old_sz = crt_roots.size();
                crt_roots.resize(old_sz * 2);
                for (size_t c = old_sz; c-- > 0;) {
                    u64 r1 = crt_roots[c];
                    u64 r1_m2 = r1 % m2;
                    u64 d_pos = (r2_pos >= r1_m2) ? (r2_pos - r1_m2) : (r2_pos + m2 - r1_m2);
                    u64 d_neg = (r2_neg >= r1_m2) ? (r2_neg - r1_m2) : (r2_neg + m2 - r1_m2);
                    u64 k_pos = (u64)(((u128)d_pos * inv_m1) % m2);
                    u64 k_neg = (u64)(((u128)d_neg * inv_m1) % m2);
                    crt_roots[2 * c] = r1 + cur_mod * k_pos;
                    crt_roots[2 * c + 1] = r1 + cur_mod * k_neg;
                }
                cur_mod *= m2;
            }

            total_sqrts_generated += crt_roots.size() * 2;
            active_leaves.push_back((u32)idx);
            if (!has_gN[idx]) {
                g_N_m[idx] = mont_pow_u128_win4(mont, lcm_res.g_list_m[idx], N);
                need_inv_leaves.push_back((u32)idx);
            }

            u128 g_d_m = lcm_res.g_list_m[idx];
            for (u64 r_half : crt_roots) {
                u128 u_m = mont.pow_u64(g_d_m, r_half);
                half_jobs.push_back({(u32)idx, r_half, u_m});
            }
        }

        // Batch-invert all newly-computed g_N_m values!
        if (!need_inv_leaves.empty()) {
            std::vector<u128> tmp_in(need_inv_leaves.size()), tmp_out(need_inv_leaves.size());
            for (size_t i = 0; i < need_inv_leaves.size(); ++i) tmp_in[i] = g_N_m[need_inv_leaves[i]];
            u128 gf = mont.batch_inv_mont(tmp_in.data(), tmp_out.data(), tmp_in.size());
            if (gf > 1 && gf < N) {
                res.p = std::min(gf, N / gf); res.q = std::max(gf, N / gf);
                res.hit_a = a; res.hit_b = b; res.t_total = now_sec() - t0; res.note = "batch_inv_gN";
                return res;
            }
            for (size_t i = 0; i < need_inv_leaves.size(); ++i) {
                u32 idx = need_inv_leaves[i];
                g_N_inv_m[idx] = tmp_out[i];
                has_gN[idx] = 1;
            }
        }

        // Precompute g_abN for each active leaf: g_d^a * (g_d^N)^b mod N (tiny powers!)
        std::vector<u128> leaf_g_abN(K, 0);
        for (u32 idx : active_leaves) {
            u128 ga = mont.pow_u64(lcm_res.g_list_m[idx], (u64)a);
            u128 gbN = (b > 0) ? mont.pow_u64(g_N_m[idx], (u64)b)
                               : mont.pow_u64(g_N_inv_m[idx], (u64)(-b));
            leaf_g_abN[idx] = mont.mul(ga, gbN);
        }

        // Batch-invert ALL half-root powers u_m = g_d^{r_half} in ONE Montgomery batch inversion!
        std::vector<u128> u_in(half_jobs.size()), u_inv(half_jobs.size());
        for (size_t i = 0; i < half_jobs.size(); ++i) u_in[i] = half_jobs[i].u_m;
        u128 gf = mont.batch_inv_mont(u_in.data(), u_inv.data(), u_in.size());
        if (gf > 1 && gf < N) {
            res.p = std::min(gf, N / gf); res.q = std::max(gf, N / gf);
            res.hit_a = a; res.hit_b = b; res.t_total = now_sec() - t0; res.note = "batch_inv_u";
            return res;
        }

        // Phase B: Emit evaluation points for both r_half and (d^2 - r_half) and both im16 residues
        std::vector<u128> pts;
        std::vector<EvalMeta> meta;
        pts.reserve(half_jobs.size() * 4);
        meta.reserve(half_jobs.size() * 4);

        for (size_t hi = 0; hi < half_jobs.size(); ++hi) {
            const u32 idx = half_jobs[hi].leaf_idx;
            const u32 d = items[idx].d;
            const u64 d2 = (u64)d * (u64)d;
            const u64 M_d = 16ULL * d2;
            const u32 inv16_d = inv_d2_mod16[idx];
            const u128 g_abN = leaf_g_abN[idx];

            const u64 r_pair[2] = {half_jobs[hi].r_half, d2 - half_jobs[hi].r_half};
            const u128 g_neg_pair[2] = {
                u_inv[hi],
                mont.mul(Gamma_raw_inv_m, half_jobs[hi].u_m)
            };

            for (int rp = 0; rp < 2; ++rp) {
                u64 r_d2 = r_pair[rp];
                u32 r_m16 = (u32)(r_d2 & 15);
                u128 base_half = mont.mul(g_abN, g_neg_pair[rp]);
                for (int ri = 0; ri < 2; ++ri) {
                    u32 k16 = ((im16[ri] + 16U - r_m16) * inv16_d) & 15;
                    u64 r_crt = r_d2 + d2 * k16;
                    i64 j_min = (i64)floor_div_i128(s_lo - (i128)r_crt, (i128)M_d);
                    i64 j_max = (i64)floor_div_i128(s_hi - (i128)r_crt, (i128)M_d) + 1;
                    u128 base_y = mont.mul(base_half, Gamma_raw_inv_pow[k16]);

                    u128 shift_m = (j_min >= 0) ? mont.pow_u64(Gamma_inv_m, (u64)j_min)
                                                : mont.pow_u64(Gamma_m, (u64)(-j_min));
                    for (i64 j_cur = j_min; j_cur <= j_max; j_cur += (i64)W) {
                        pts.push_back(mont.from_mont(mont.mul(base_y, shift_m)));
                        meta.push_back({d, r_crt, j_cur});
                        if (j_cur + (i64)W <= j_max) {
                            shift_m = mont.mul(shift_m, Gamma_W_inv_m);
                        }
                    }
                }
            }
        }
        res.t_pts += now_sec() - t_pts0;
        res.eval_pts_total += pts.size();

        // Phase C: BLS Transposed Multi-Prime NTT Multipoint Evaluation!
        double t_eval0 = now_sec();
        auto vals = poly_eng.multipoint_eval(F, pts);
        res.t_eval += now_sec() - t_eval0;

        for (size_t i = 0; i < vals.size(); ++i) {
            u128 g = gcd_u128(vals[i], N);
            if (g > 1 && g < N) {
                res.p = std::min(g, N / g);
                res.q = std::max(g, N / g);
                res.hit_a = a;
                res.hit_b = b;
                res.hit_d = meta[i].d;
                break;
            } else if (g == N) {
                u128 y_pt = pts[i];
                u64 M_d_h = 16ULL * (u64)meta[i].d * (u64)meta[i].d;
                // First try exact match y_pt == roots_std[dj] (mod N) (common on symmetric pair (1,1))
                for (size_t dj = 0; dj < W; ++dj) {
                    if (y_pt == roots_std[dj]) {
                        i128 s_exact = (i128)meta[i].r_crt + (i128)M_d_h * (i128)(meta[i].j_start + (i64)dj);
                        auto [fp, fq] = recover_from_sum(N, a, b, s_exact);
                        if (fp > 1) {
                            res.p = fp; res.q = fq;
                            res.hit_a = a; res.hit_b = b; res.hit_d = meta[i].d;
                            break;
                        }
                    }
                }
                // Fallback: cross-hit where y_pt == roots_std[dj1] mod p and roots_std[dj2] mod q
                if (res.p == 0) {
                    for (size_t dj = 0; dj < W; ++dj) {
                        u128 diff = mont.sub(y_pt, roots_std[dj]);
                        u128 gd = gcd_u128(diff, N);
                        if (gd > 1 && gd < N) {
                            res.p = std::min(gd, N / gd);
                            res.q = std::max(gd, N / gd);
                            res.hit_a = a; res.hit_b = b; res.hit_d = meta[i].d;
                            break;
                        }
                    }
                }
                if (res.p > 0) break;
            }
        }
        if (res.p > 0) break;
    }

    res.avg_sqrts_per_d = (double)total_sqrts_generated / (double)std::max<size_t>(1, K * res.pairs_tried);
    res.t_total = now_sec() - t0;
    return res;
}

std::pair<u64, u64> make_safe_semiprime(int bits, int seed_idx) {
    int half = bits / 2;
    double c1 = 1.37 + 0.017 * seed_idx;
    double c2 = 1.73 + 0.023 * seed_idx;
    u64 p_start = (u64)std::llround(c1 * (double)(1ULL << (half - 1)));
    u64 q_start = (u64)std::llround(c2 * (double)(1ULL << (bits - half - 1)));
    u64 p = next_safe_prime_u64(p_start);
    u64 q = next_safe_prime_u64(q_start);
    while (p == q) q = next_safe_prime_u64(q + 2);
    return {std::min(p, q), std::max(p, q)};
}

void print_json_row(u128 N, u64 p_exp, u64 q_exp, int bits, int seed, const DoorCResult& r) {
    bool ok = (r.p == p_exp && r.q == q_exp && r.p * r.q == N);
    std::printf(
        "{\"bits\":%d,\"seed\":%d,\"N\":\"%s\",\"p\":\"%llu\",\"q\":\"%llu\","
        "\"mode\":\"%s\",\"ok\":%s,\"D\":%u,\"K\":%zu,\"deg_F\":%zu,"
        "\"pairs\":%zu,\"eval_pts\":%zu,\"hit_a\":%lld,\"hit_b\":%lld,\"hit_d\":%u,"
        "\"L_bits_per_D\":%.4f,\"tree_exp_bits\":%.0f,\"avg_sqrts\":%.4f,"
        "\"t_tree_ms\":%.3f,\"t_poly_ms\":%.3f,\"t_pts_ms\":%.3f,\"t_eval_ms\":%.3f,"
        "\"t_total_ms\":%.3f,\"note\":\"%s\"}\n",
        bits, seed, u128_to_str(N).c_str(),
        (unsigned long long)p_exp, (unsigned long long)q_exp,
        mode_name(r.mode), ok ? "true" : "false",
        r.D, r.K, r.deg_F, r.pairs_tried, r.eval_pts_total,
        (long long)r.hit_a, (long long)r.hit_b, r.hit_d,
        r.D ? (r.L_root_bits / (double)r.D) : 0.0,
        r.tree_exp_bits, r.avg_sqrts_per_d,
        r.t_tree * 1e3, r.t_poly * 1e3, r.t_pts * 1e3, r.t_eval * 1e3,
        r.t_total * 1e3, r.note.c_str()
    );
    std::fflush(stdout);
}

} // namespace

int main(int argc, char** argv) {
    DoorCMode mode = DoorCMode::SqFree;
    double D_scale = -1.0;
    double cW = -1.0;
    int max_pairs = 120;
    bool json_out = false;
    std::string single_N;
    int bench_min = 48, bench_max = 88, bench_step = 4, seeds = 3;
    bool run_all_modes = false;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--mode" && i + 1 < argc) {
            std::string m = argv[++i];
            if (m == "prime") mode = DoorCMode::Prime;
            else if (m == "sqfree") mode = DoorCMode::SqFree;
            else if (m == "all_odd") mode = DoorCMode::AllOdd;
            else if (m == "all") run_all_modes = true;
        } else if (arg == "--D-scale" && i + 1 < argc) {
            D_scale = std::atof(argv[++i]);
        } else if (arg == "--cW" && i + 1 < argc) {
            cW = std::atof(argv[++i]);
        } else if (arg == "--max-pairs" && i + 1 < argc) {
            max_pairs = std::atoi(argv[++i]);
        } else if (arg == "--single" && i + 1 < argc) {
            single_N = argv[++i];
        } else if (arg == "--min-bits" && i + 1 < argc) {
            bench_min = std::atoi(argv[++i]);
        } else if (arg == "--max-bits" && i + 1 < argc) {
            bench_max = std::atoi(argv[++i]);
        } else if (arg == "--step" && i + 1 < argc) {
            bench_step = std::atoi(argv[++i]);
        } else if (arg == "--seeds" && i + 1 < argc) {
            seeds = std::atoi(argv[++i]);
        } else if (arg == "--json") {
            json_out = true;
        }
    }

    if (!single_N.empty()) {
        u128 N = str_to_u128(single_N.c_str());
        auto r = factor_door_c(N, mode, D_scale, cW, 2.2, max_pairs);
        bool ok = (r.p > 1 && r.q > 1 && r.p * r.q == N);
        if (json_out) {
            std::printf(
                "{\"bits\":%d,\"N\":\"%s\",\"mode\":\"%s\",\"ok\":%s,\"p\":\"%s\",\"q\":\"%s\","
                "\"D\":%u,\"K\":%zu,\"deg_F\":%zu,\"pairs\":%zu,\"eval_pts\":%zu,"
                "\"hit_a\":%lld,\"hit_b\":%lld,\"hit_d\":%u,\"L_bits_per_D\":%.4f,"
                "\"t_tree_ms\":%.3f,\"t_poly_ms\":%.3f,\"t_pts_ms\":%.3f,\"t_eval_ms\":%.3f,\"t_total_ms\":%.3f}\n",
                bit_length_u128(N), u128_to_str(N).c_str(), mode_name(r.mode),
                ok ? "true" : "false", u128_to_str(r.p).c_str(), u128_to_str(r.q).c_str(),
                r.D, r.K, r.deg_F, r.pairs_tried, r.eval_pts_total,
                (long long)r.hit_a, (long long)r.hit_b, r.hit_d,
                r.D ? (r.L_root_bits / (double)r.D) : 0.0,
                r.t_tree * 1e3, r.t_poly * 1e3, r.t_pts * 1e3, r.t_eval * 1e3, r.t_total * 1e3
            );
        } else {
            std::printf("N (%db) = %s * %s | mode=%s D=%u K=%zu W=%zu pairs=%zu pts=%zu | "
                        "tree=%.2fms poly=%.2fms pts=%.2fms eval=%.2fms TOTAL=%.2fms [%s]\n",
                        bit_length_u128(N), u128_to_str(r.p).c_str(), u128_to_str(r.q).c_str(),
                        mode_name(r.mode), r.D, r.K, r.deg_F, r.pairs_tried, r.eval_pts_total,
                        r.t_tree * 1e3, r.t_poly * 1e3, r.t_pts * 1e3, r.t_eval * 1e3, r.t_total * 1e3,
                        ok ? "OK" : "FAIL");
        }
        return ok ? 0 : 1;
    }

    std::vector<DoorCMode> modes;
    if (run_all_modes) {
        modes = {DoorCMode::Prime, DoorCMode::SqFree, DoorCMode::AllOdd};
    } else {
        modes = {mode};
    }

    if (!json_out) {
        std::printf("%4s | %4s | %7s | %6s | %6s | %6s | %5s | %7s | %8s | %8s | %8s | %8s | %9s | %s\n",
                    "bits", "seed", "mode", "D", "K", "W", "pairs", "evalPts",
                    "tree_ms", "poly_ms", "pts_ms", "eval_ms", "total_ms", "status");
    }

    int failures = 0;
    for (int bits = bench_min; bits <= bench_max; bits += bench_step) {
        for (int s = 0; s < seeds; ++s) {
            auto [p, q] = make_safe_semiprime(bits, s);
            u128 N = (u128)p * (u128)q;
            int actual_bits = bit_length_u128(N);
            for (DoorCMode m : modes) {
                auto r = factor_door_c(N, m, D_scale, cW, 2.2, max_pairs);
                bool ok = (r.p == p && r.q == q && r.p * r.q == N);
                if (!ok) ++failures;
                if (json_out) {
                    print_json_row(N, p, q, actual_bits, s, r);
                } else {
                    std::printf("%4d | %4d | %7s | %6u | %6zu | %6zu | %5zu | %7zu | %8.2f | %8.2f | %8.2f | %8.2f | %9.2f | %s\n",
                                actual_bits, s, mode_name(m), r.D, r.K, r.deg_F, r.pairs_tried, r.eval_pts_total,
                                r.t_tree * 1e3, r.t_poly * 1e3, r.t_pts * 1e3, r.t_eval * 1e3, r.t_total * 1e3,
                                ok ? "OK" : "FAIL");
                    std::fflush(stdout);
                }
            }
        }
    }
    return failures == 0 ? 0 : 1;
}
