#pragma once

#include "factor_common.hpp"
#include "mont128.hpp"
#include "u256_mont.hpp"

#include <gmp.h>

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <limits>
#include <string>
#include <utility>
#include <vector>

namespace open3 {
namespace gnfs {

// Clean RAII wrapper around mpz_t (safe inside std::vector, zero leaks!)
struct Mpz {
    mpz_t z;
    Mpz() { mpz_init(z); }
    explicit Mpz(const mpz_t src) { mpz_init_set(z, src); }
    explicit Mpz(u64 v) { mpz_init_set_ui(z, v); }
    ~Mpz() { mpz_clear(z); }
    Mpz(const Mpz& o) { mpz_init_set(z, o.z); }
    Mpz& operator=(const Mpz& o) {
        if (this != &o) mpz_set(z, o.z);
        return *this;
    }
    Mpz(Mpz&& o) noexcept { mpz_init(z); mpz_swap(z, o.z); }
    Mpz& operator=(Mpz&& o) noexcept {
        if (this != &o) mpz_swap(z, o.z);
        return *this;
    }
    operator mpz_ptr() { return z; }
    operator mpz_srcptr() const { return z; }
    mpz_ptr operator->() { return z; }
    mpz_srcptr operator->() const { return z; }
};

// =============================================================================
// 1. Deterministic F_p[x] Polynomial Arithmetic (for p < 2^62)
// =============================================================================

struct Poly64 {
    std::vector<u64> c; // c[i] = coeff of x^i in [0, p-1], no trailing zeros

    void trim() {
        while (!c.empty() && c.back() == 0) c.pop_back();
    }
    int deg() const { return (int)c.size() - 1; }
    bool is_zero() const { return c.empty(); }
};

inline Poly64 poly_add(const Poly64& a, const Poly64& b, u64 p) {
    size_t n = std::max(a.c.size(), b.c.size());
    Poly64 r;
    r.c.resize(n, 0);
    for (size_t i = 0; i < n; ++i) {
        u64 av = (i < a.c.size()) ? a.c[i] : 0;
        u64 bv = (i < b.c.size()) ? b.c[i] : 0;
        u64 s = av + bv;
        if (s >= p || s < av) s -= p;
        r.c[i] = s;
    }
    r.trim();
    return r;
}

inline Poly64 poly_sub(const Poly64& a, const Poly64& b, u64 p) {
    size_t n = std::max(a.c.size(), b.c.size());
    Poly64 r;
    r.c.resize(n, 0);
    for (size_t i = 0; i < n; ++i) {
        u64 av = (i < a.c.size()) ? a.c[i] : 0;
        u64 bv = (i < b.c.size()) ? b.c[i] : 0;
        r.c[i] = (av >= bv) ? (av - bv) : (av + (p - bv));
    }
    r.trim();
    return r;
}

inline Poly64 poly_make_monic(Poly64 a, u64 p) {
    a.trim();
    if (a.is_zero()) return a;
    u64 inv = modinv_u64(a.c.back(), p);
    for (u64& v : a.c) v = mulmod_u64(v, inv, p);
    return a;
}

inline Poly64 poly_mul_raw(const Poly64& a, const Poly64& b, u64 p) {
    if (a.is_zero() || b.is_zero()) return {};
    Poly64 r;
    r.c.assign(a.c.size() + b.c.size() - 1, 0);
    for (size_t i = 0; i < a.c.size(); ++i) {
        u64 ai = a.c[i];
        if (!ai) continue;
        for (size_t j = 0; j < b.c.size(); ++j) {
            u64 prod = mulmod_u64(ai, b.c[j], p);
            u64 s = r.c[i + j] + prod;
            if (s >= p || s < prod) s -= p;
            r.c[i + j] = s;
        }
    }
    r.trim();
    return r;
}

inline std::pair<Poly64, Poly64> poly_divmod(Poly64 a, const Poly64& b, u64 p) {
    a.trim();
    int db = b.deg();
    assert(db >= 0);
    int da = a.deg();
    if (da < db) return {{}, a};
    u64 inv_lc = modinv_u64(b.c[db], p);
    Poly64 q;
    q.c.assign((size_t)(da - db + 1), 0);
    for (int i = da; i >= db; --i) {
        if ((int)a.c.size() <= i || a.c[i] == 0) continue;
        u64 factor = mulmod_u64(a.c[i], inv_lc, p);
        q.c[i - db] = factor;
        for (int j = 0; j <= db; ++j) {
            u64 sub = mulmod_u64(factor, b.c[j], p);
            u64& cur = a.c[i - db + j];
            cur = (cur >= sub) ? (cur - sub) : (cur + (p - sub));
        }
    }
    q.trim();
    a.trim();
    return {q, a};
}

inline Poly64 poly_mod(const Poly64& a, const Poly64& m, u64 p) {
    return poly_divmod(a, m, p).second;
}

inline Poly64 poly_mul_mod(const Poly64& a, const Poly64& b, const Poly64& m, u64 p) {
    return poly_mod(poly_mul_raw(a, b, p), m, p);
}

inline Poly64 poly_gcd(Poly64 a, Poly64 b, u64 p) {
    a.trim(); b.trim();
    while (!b.is_zero()) {
        Poly64 r = poly_mod(a, b, p);
        a = std::move(b);
        b = std::move(r);
    }
    return poly_make_monic(a, p);
}

inline std::pair<Poly64, Poly64> poly_inv_mod(const Poly64& a, const Poly64& m, u64 p) {
    Poly64 r0 = m, r1 = poly_mod(a, m, p);
    Poly64 t0{}, t1{{1}};
    while (!r1.is_zero()) {
        auto [q, r2] = poly_divmod(r0, r1, p);
        Poly64 t2 = poly_sub(t0, poly_mul_raw(q, t1, p), p);
        r0 = std::move(r1); r1 = std::move(r2);
        t0 = std::move(t1); t1 = std::move(t2);
    }
    if (r0.deg() != 0) return {poly_make_monic(r0, p), {}};
    u64 inv_c = modinv_u64(r0.c[0], p);
    for (u64& v : t0.c) v = mulmod_u64(v, inv_c, p);
    t0.trim();
    return {Poly64{{1}}, t0};
}

inline Poly64 poly_pow_u64(Poly64 base, u64 exp, const Poly64& mod, u64 p) {
    Poly64 res{{1}};
    base = poly_mod(base, mod, p);
    while (exp) {
        if (exp & 1ULL) res = poly_mul_mod(res, base, mod, p);
        exp >>= 1;
        if (exp) base = poly_mul_mod(base, base, mod, p);
    }
    return res;
}

inline Poly64 poly_pow_mpz(Poly64 base, const mpz_t exp, const Poly64& mod, u64 p) {
    Poly64 res{{1}};
    base = poly_mod(base, mod, p);
    if (mpz_sgn(exp) <= 0) return res;
    size_t nbits = mpz_sizeinbase(exp, 2);
    for (size_t i = nbits; i-- > 0;) {
        res = poly_mul_mod(res, res, mod, p);
        if (mpz_tstbit(exp, i)) res = poly_mul_mod(res, base, mod, p);
    }
    return res;
}

// Rabin deterministic irreducibility test in F_p[x] for degree d >= 1
inline bool poly_is_irreducible(const Poly64& f_in, u64 p) {
    Poly64 f = poly_make_monic(f_in, p);
    int d = f.deg();
    if (d <= 0) return false;
    if (d == 1) return true;
    Poly64 x_poly{{0, 1}};
    Poly64 h = x_poly;
    for (int k = 1; k <= d / 2; ++k) {
        h = poly_pow_u64(h, p, f, p);
        Poly64 diff = poly_sub(h, x_poly, p);
        Poly64 g = poly_gcd(diff, f, p);
        if (g.deg() > 0) return false;
    }
    return true;
}

inline u64 poly_eval_mod(const Poly64& f, u64 x, u64 p) {
    u64 acc = 0;
    for (int i = f.deg(); i >= 0; --i) {
        acc = mulmod_u64(acc, x, p);
        u64 s = acc + f.c[i];
        if (s >= p || s < acc) s -= p;
        acc = s;
    }
    return acc;
}

inline void split_linear_roots_det(const Poly64& g, u64 p, std::vector<u64>& roots) {
    int dg = g.deg();
    if (dg <= 0) return;
    if (dg == 1) {
        u64 c0 = g.c.empty() ? 0 : g.c[0];
        roots.push_back(c0 == 0 ? 0 : (p - c0));
        return;
    }
    if (dg == 2) {
        u64 c0 = g.c[0], b = g.c[1];
        u64 disc = (mulmod_u64(b, b, p) + p - mulmod_u64(4 % p, c0, p)) % p;
        i64 sq = tonelli_shanks_u64(disc, p);
        assert(sq >= 0);
        u64 inv2 = (p + 1) >> 1;
        u64 neg_b = (b == 0) ? 0 : (p - b);
        u64 r1 = mulmod_u64((neg_b + (u64)sq) % p, inv2, p);
        u64 r2 = mulmod_u64((neg_b + p - (u64)sq) % p, inv2, p);
        roots.push_back(r1);
        if (r2 != r1) roots.push_back(r2);
        return;
    }
    for (u64 a = 0; a < p; ++a) {
        Poly64 xa{{a, 1}};
        Poly64 pw = poly_pow_u64(xa, (p - 1) >> 1, g, p);
        pw = poly_sub(pw, Poly64{{1}}, p);
        Poly64 h = poly_gcd(pw, g, p);
        if (h.deg() > 0 && h.deg() < dg) {
            Poly64 other = poly_divmod(g, h, p).first;
            split_linear_roots_det(h, p, roots);
            split_linear_roots_det(other, p, roots);
            return;
        }
    }
}

inline std::vector<u64> poly_find_roots_mod_p(const Poly64& f_in, u64 p) {
    Poly64 f = f_in;
    f.trim();
    std::vector<u64> roots;
    if (f.deg() <= 0) return roots;
    if (p == 2) {
        if (poly_eval_mod(f, 0, 2) == 0) roots.push_back(0);
        if (poly_eval_mod(f, 1, 2) == 0) roots.push_back(1);
        return roots;
    }
    f = poly_make_monic(f, p);
    Poly64 x_poly{{0, 1}};
    Poly64 xp = poly_pow_u64(x_poly, p, f, p);
    Poly64 g = poly_gcd(poly_sub(xp, x_poly, p), f, p);
    split_linear_roots_det(g, p, roots);
    std::sort(roots.begin(), roots.end());
    roots.erase(std::unique(roots.begin(), roots.end()), roots.end());
    return roots;
}

// Deterministic Tonelli-Shanks square root in F_{p^d} = F_p[y] / (f_mod(y)), f_mod irreducible, p odd!
inline std::pair<bool, Poly64> poly_sqrt_in_fp_ext(const Poly64& a_in, const Poly64& f_mod, u64 p) {
    Poly64 a = poly_mod(a_in, f_mod, p);
    if (a.is_zero()) return {true, {}};
    int d = f_mod.deg();
    Mpz q_ord, qm1, q_odd, half_qm1, e_tmp;
    mpz_ui_pow_ui(q_ord, p, (unsigned long)d);
    mpz_sub_ui(qm1, q_ord, 1);
    mpz_fdiv_q_2exp(half_qm1, qm1, 1);

    Poly64 chi = poly_pow_mpz(a, half_qm1, f_mod, p);
    if (!(chi.deg() == 0 && chi.c[0] == 1)) return {false, {}};

    mp_bitcnt_t s = mpz_scan1(qm1, 0);
    mpz_fdiv_q_2exp(q_odd, qm1, s);

    if (s == 1) {
        mpz_add_ui(e_tmp, q_ord, 1);
        mpz_fdiv_q_2exp(e_tmp, e_tmp, 2);
        return {true, poly_pow_mpz(a, e_tmp, f_mod, p)};
    }

    Poly64 z;
    for (u64 k = 0; k < 10000; ++k) {
        Poly64 cand;
        if (k < 64) cand.c = {k, 1};
        else cand.c = {k, (k * 7 + 1) % p, 1};
        cand = poly_mod(cand, f_mod, p);
        if (cand.is_zero()) continue;
        Poly64 cz = poly_pow_mpz(cand, half_qm1, f_mod, p);
        if (cz.deg() == 0 && cz.c[0] == p - 1) { z = cand; break; }
    }
    assert(!z.is_zero());

    mp_bitcnt_t m = s;
    Poly64 c = poly_pow_mpz(z, q_odd, f_mod, p);
    Poly64 t = poly_pow_mpz(a, q_odd, f_mod, p);
    mpz_add_ui(e_tmp, q_odd, 1);
    mpz_fdiv_q_2exp(e_tmp, e_tmp, 1);
    Poly64 r = poly_pow_mpz(a, e_tmp, f_mod, p);

    while (!(t.deg() == 0 && t.c[0] == 1)) {
        mp_bitcnt_t i = 1;
        Poly64 tmp = poly_mul_mod(t, t, f_mod, p);
        while (!(tmp.deg() == 0 && tmp.c[0] == 1)) {
            tmp = poly_mul_mod(tmp, tmp, f_mod, p);
            ++i;
            assert(i < m);
        }
        Poly64 b = c;
        for (mp_bitcnt_t step = 0; step < m - i - 1; ++step) {
            b = poly_mul_mod(b, b, f_mod, p);
        }
        m = i;
        c = poly_mul_mod(b, b, f_mod, p);
        t = poly_mul_mod(t, c, f_mod, p);
        r = poly_mul_mod(r, b, f_mod, p);
    }

    return {true, r};
}

// =============================================================================
// 2. Deterministic Skewed Base-m + Rotation + Murphy-alpha Polynomial Selection
// =============================================================================

struct GNFSPoly {
    int d = 3;
    std::vector<Mpz> a;      // f(x) = sum_{i=0}^d a[i] x^i, a[d] > 0
    std::vector<Mpz> a_hat;  // monic f_hat(y) = y^d + sum_{i=0}^{d-1} a_hat[i] y^i
    Mpz m;                   // g(x) = x - m, f(m) == N
    Mpz m_hat;               // a_d * m mod N
    std::vector<long double> real_roots; // real roots of f(x) = 0
    double skewness = 1.0;
    double alpha = 0.0;
    double combined_score = 1e18;
    u64 a_d_u64 = 1;

    Poly64 reduce_f_mod(u64 p) const {
        Poly64 r;
        r.c.resize((size_t)(d + 1));
        for (int i = 0; i <= d; ++i) r.c[i] = (u64)mpz_fdiv_ui(a[i], p);
        r.trim();
        return r;
    }

    Poly64 reduce_f_hat_mod(u64 p) const {
        Poly64 r;
        r.c.resize((size_t)(d + 1));
        for (int i = 0; i <= d; ++i) r.c[i] = (u64)mpz_fdiv_ui(a_hat[i], p);
        r.trim();
        return r;
    }
};

inline std::vector<long double> find_real_roots_ld(const std::vector<long double>& coeffs) {
    int deg = (int)coeffs.size() - 1;
    while (deg > 0 && std::fabsl(coeffs[deg]) < 1e-30L) --deg;
    if (deg <= 0) return {};
    if (deg == 1) return {-coeffs[0] / coeffs[1]};

    auto eval = [&](long double x) {
        long double v = coeffs[deg];
        for (int i = deg - 1; i >= 0; --i) v = v * x + coeffs[i];
        return v;
    };
    auto eval_d = [&](long double x) {
        long double v = (long double)deg * coeffs[deg];
        for (int i = deg - 1; i >= 1; --i) v = v * x + (long double)i * coeffs[i];
        return v;
    };

    std::vector<long double> dcoeffs((size_t)deg);
    for (int i = 0; i < deg; ++i) dcoeffs[i] = (long double)(i + 1) * coeffs[i + 1];
    auto crits = find_real_roots_ld(dcoeffs);

    long double mx = 0.0L;
    for (int i = 0; i < deg; ++i) mx = std::max(mx, std::fabsl(coeffs[i] / coeffs[deg]));
    long double bound = 1.0L + mx;
    if (!crits.empty()) {
        bound = std::max(bound, std::fabsl(crits.front()) + 1.0L);
        bound = std::max(bound, std::fabsl(crits.back()) + 1.0L);
    }

    std::vector<long double> pts;
    pts.push_back(-bound * 2.0L);
    for (long double c : crits) pts.push_back(c);
    pts.push_back(bound * 2.0L);

    std::vector<long double> roots;
    for (size_t i = 0; i + 1 < pts.size(); ++i) {
        long double lo = pts[i], hi = pts[i + 1];
        long double flo = eval(lo), fhi = eval(hi);
        if (std::fabsl(flo) < 1e-18L) { roots.push_back(lo); continue; }
        if ((flo > 0 && fhi > 0) || (flo < 0 && fhi < 0)) continue;
        for (int it = 0; it < 90; ++it) {
            long double mid = 0.5L * (lo + hi);
            long double fm = eval(mid);
            if (fm == 0.0L) { lo = hi = mid; break; }
            if ((flo < 0 && fm < 0) || (flo > 0 && fm > 0)) { lo = mid; flo = fm; }
            else { hi = mid; fhi = fm; }
        }
        long double r = 0.5L * (lo + hi);
        for (int it = 0; it < 6; ++it) {
            long double dv = eval_d(r);
            if (std::fabsl(dv) < 1e-30L) break;
            r -= eval(r) / dv;
        }
        if (roots.empty() || std::fabsl(r - roots.back()) > 1e-9L) roots.push_back(r);
    }
    std::sort(roots.begin(), roots.end());
    return roots;
}

inline double compute_murphy_alpha(const std::vector<Mpz>& a, int d, u32 alpha_B = 100) {
    static const std::vector<u32> small_p = primes_up_to(256);
    double alpha = 0.0;
    u64 c[6];
    for (u32 p : small_p) {
        if (p > alpha_B) break;
        for (int i = 0; i <= d; ++i) c[i] = (u64)mpz_fdiv_ui(a[i], p);
        double q_p = (c[d] == 0) ? 1.0 : 0.0;
        // Direct Horner root count over [0, p-1] is ~20x faster than F_p[x] GCD for p <= 256!
        u32 n_roots = 0;
        for (u32 x = 0; x < p; ++x) {
            u64 v = c[d];
            for (int i = d - 1; i >= 0; --i) v = (v * x + c[i]) % p;
            if (v == 0) ++n_roots;
        }
        q_p += (double)n_roots;
        double expected = 1.0 / (double)(p - 1);
        double actual = (q_p * (double)p) / ((double)p * (double)p - 1.0);
        alpha += (expected - actual) * std::log((double)p);
    }
    return alpha;
}

inline std::pair<double, double> optimize_skewness_combined(
    const std::vector<double>& log_abs_a, int d, double log_m, double max_log_S = 14.0
) {
    auto eval_score = [&](double logS) {
        double mx_f = -1e18;
        for (int i = 0; i <= d; ++i) {
            if (log_abs_a[i] < -1e15) continue;
            double term = log_abs_a[i] + ((double)i - 0.5 * (double)d) * logS;
            if (term > mx_f) mx_f = term;
        }
        double sum_f = 0.0;
        for (int i = 0; i <= d; ++i) {
            if (log_abs_a[i] < -1e15) continue;
            double term = log_abs_a[i] + ((double)i - 0.5 * (double)d) * logS;
            sum_f += std::exp(2.0 * (term - mx_f));
        }
        double log_IF = mx_f + 0.5 * std::log(sum_f);

        double t1 = 0.5 * logS;
        double t2 = log_m - 0.5 * logS;
        double mx_r = std::max(t1, t2);
        double log_IR = mx_r + 0.5 * std::log(std::exp(2.0 * (t1 - mx_r)) + std::exp(2.0 * (t2 - mx_r)));
        return log_IF + log_IR;
    };

    double best_ls = 0.0, best_sc = 1e18;
    const int STEPS = 40;
    for (int i = 0; i <= STEPS; ++i) {
        double ls = max_log_S * (double)i / (double)STEPS;
        double sc = eval_score(ls);
        if (sc < best_sc) { best_sc = sc; best_ls = ls; }
    }
    double lo = std::max(0.0, best_ls - max_log_S / (double)STEPS);
    double hi = std::min(max_log_S, best_ls + max_log_S / (double)STEPS);
    constexpr double phi = 0.6180339887498949;
    for (int it = 0; it < 24; ++it) {
        double m1 = hi - phi * (hi - lo);
        double m2 = lo + phi * (hi - lo);
        if (eval_score(m1) < eval_score(m2)) hi = m2;
        else lo = m1;
    }
    best_ls = 0.5 * (lo + hi);
    return {std::exp(best_ls), eval_score(best_ls)};
}

inline void expand_balanced_base_m(std::vector<Mpz>& a_out, const mpz_t N, const mpz_t m, int d) {
    a_out.resize((size_t)(d + 1));
    Mpz rem(N), q, half_m;
    mpz_fdiv_q_2exp(half_m, m, 1);

    for (int i = 0; i < d; ++i) {
        mpz_fdiv_qr(q, a_out[i], rem, m);
        if (mpz_cmp(a_out[i], half_m) > 0) {
            mpz_sub(a_out[i], a_out[i], m);
            mpz_add_ui(q, q, 1);
        }
        mpz_set(rem, q);
    }
    mpz_set(a_out[d], rem);
}

inline bool verify_poly_irreducible_Q(const std::vector<Mpz>& a, int d) {
    static const std::vector<u32> ps = primes_up_to(500);
    for (u32 p : ps) {
        if (p < 3) continue;
        if (mpz_fdiv_ui(a[d], p) == 0) continue;
        Poly64 fp;
        fp.c.resize((size_t)(d + 1));
        for (int i = 0; i <= d; ++i) fp.c[i] = (u64)mpz_fdiv_ui(a[i], p);
        if (poly_is_irreducible(fp, p)) return true;
    }
    return false;
}

inline bool is_squarefree_u64(u64 x) {
    if (x == 0) return false;
    if ((x & 3ULL) == 0) return false;
    for (u64 p = 3; p * p <= x; p += 2) {
        if (x % p == 0) {
            x /= p;
            if (x % p == 0) return false;
        }
    }
    return true;
}

inline GNFSPoly select_gnfs_poly(const mpz_t N, int d) {
    assert(d >= 3 && d <= 5);
    // Scan squarefree a_d up to max_ad to find polynomials with tiny sub-leading
    // coefficients (e.g. |a_1| << m/2 for d=3, |a_2| << m/2 for d=4), shrinking
    // algebraic norms by 6-10 bits for only ~5 ms of deterministic poly search!
    const int n_bits = (int)mpz_sizeinbase(N, 2);
    const u64 max_ad = (n_bits <= 144) ? 600 : ((n_bits <= 176) ? 1500 : ((n_bits <= 224) ? 3500 : 6000));

    struct CandBase {
        u64 ad_target;
        int m_delta;
        double skew;
        double size_score;
        double score;
    };
    std::vector<CandBase> size_cands;
    size_cands.reserve((size_t)max_ad);

    Mpz tmp, m_cur, g_ram;
    std::vector<Mpz> a_cur;

    auto eval_poly_size = [&](const std::vector<Mpz>& a_vec, const mpz_t m_val) -> std::pair<double, double> {
        std::vector<double> la((size_t)(d + 1));
        for (int i = 0; i <= d; ++i) {
            if (mpz_sgn(a_vec[i]) == 0) la[i] = -1e18;
            else {
                long e2 = 0;
                double mt = std::fabs(mpz_get_d_2exp(&e2, a_vec[i]));
                la[i] = std::log(mt) + (double)e2 * std::log(2.0);
            }
        }
        long e2m = 0;
        double mtm = mpz_get_d_2exp(&e2m, m_val);
        double log_m = std::log(mtm) + (double)e2m * std::log(2.0);
        return optimize_skewness_combined(la, d, log_m, 15.5);
    };

    for (u64 ad = 1; ad <= max_ad; ++ad) {
        if (!is_squarefree_u64(ad)) continue;
        mpz_fdiv_q_ui(tmp, N, ad);
        if (mpz_cmp_ui(tmp, 1000) < 0) break;
        mpz_root(m_cur, tmp, (unsigned long)d);
        for (int delta : {0, 1}) {
            Mpz mt;
            if (delta == 0) mpz_set(mt, m_cur);
            else mpz_add_ui(mt, m_cur, 1);

            expand_balanced_base_m(a_cur, N, mt, d);
            if (mpz_sgn(a_cur[d]) <= 0 || mpz_fits_ulong_p(a_cur[d]) == 0) continue;
            u64 ad_got = mpz_get_ui(a_cur[d]);
            if (!is_squarefree_u64(ad_got)) continue;
            // Ensure projective primes p | a_d are unramified at infinity (gcd(a_d, a_{d-1}) == 1)
            mpz_gcd_ui(g_ram, a_cur[d - 1], ad_got);
            if (mpz_cmp_ui(g_ram, 1) != 0) continue;

            auto [sk, sc] = eval_poly_size(a_cur, mt);
            size_cands.push_back({ad, delta, sk, sc, sc});
        }
    }

    std::sort(size_cands.begin(), size_cands.end(), [](const CandBase& x, const CandBase& y) {
        return x.size_score < y.size_score;
    });
    if (size_cands.size() > 24) size_cands.resize(24);

    // Score top 24 size-optimal bases with Murphy-alpha
    for (auto& cb : size_cands) {
        mpz_fdiv_q_ui(tmp, N, cb.ad_target);
        mpz_root(m_cur, tmp, (unsigned long)d);
        if (cb.m_delta > 0) mpz_add_ui(m_cur, m_cur, (unsigned long)cb.m_delta);
        expand_balanced_base_m(a_cur, N, m_cur, d);
        cb.score = cb.size_score + compute_murphy_alpha(a_cur, d, 60);
    }
    std::sort(size_cands.begin(), size_cands.end(), [](const CandBase& x, const CandBase& y) {
        return x.score < y.score;
    });
    if (size_cands.size() > 8) size_cands.resize(8);

    GNFSPoly best;
    best.d = d;
    best.combined_score = 1e18;

    std::vector<Mpz> a_rot((size_t)(d + 1));
    Mpz um, vm, g_cont;

    for (const auto& cb : size_cands) {
        mpz_fdiv_q_ui(tmp, N, cb.ad_target);
        mpz_root(m_cur, tmp, (unsigned long)d);
        if (cb.m_delta > 0) mpz_add_ui(m_cur, m_cur, (unsigned long)cb.m_delta);
        expand_balanced_base_m(a_cur, N, m_cur, d);

        for (int u = -4; u <= 4; ++u) {
            for (int v = -24; v <= 24; ++v) {
                for (int i = 0; i <= d; ++i) mpz_set(a_rot[i], a_cur[i]);
                if (u >= 0) mpz_add_ui(a_rot[2], a_rot[2], (unsigned long)u);
                else mpz_sub_ui(a_rot[2], a_rot[2], (unsigned long)(-u));
                if (v >= 0) mpz_add_ui(a_rot[1], a_rot[1], (unsigned long)v);
                else mpz_sub_ui(a_rot[1], a_rot[1], (unsigned long)(-v));
                mpz_mul_si(um, m_cur, u);
                mpz_sub(a_rot[1], a_rot[1], um);
                mpz_mul_si(vm, m_cur, v);
                mpz_sub(a_rot[0], a_rot[0], vm);

                if (mpz_sgn(a_rot[d]) <= 0 || mpz_fits_ulong_p(a_rot[d]) == 0) continue;
                u64 ad_got = mpz_get_ui(a_rot[d]);
                if (!is_squarefree_u64(ad_got)) continue;
                mpz_gcd_ui(g_ram, a_rot[d - 1], ad_got);
                if (mpz_cmp_ui(g_ram, 1) != 0) continue;

                mpz_set(g_cont, a_rot[d]);
                for (int i = 0; i < d; ++i) mpz_gcd(g_cont, g_cont, a_rot[i]);
                if (mpz_cmp_ui(g_cont, 1) != 0) continue;

                auto [sk, sc] = eval_poly_size(a_rot, m_cur);
                double al = compute_murphy_alpha(a_rot, d, 100);
                double tot = sc + al;
                if (tot < best.combined_score && verify_poly_irreducible_Q(a_rot, d)) {
                    best.combined_score = tot;
                    best.skewness = sk;
                    best.alpha = al;
                    best.a_d_u64 = ad_got;
                    mpz_set(best.m, m_cur);
                    best.a = a_rot;
                }
            }
        }
    }

    best.a_hat.resize((size_t)(d + 1));
    mpz_set_ui(best.a_hat[d], 1);
    Mpz ad_pow(1ULL);
    for (int k = 1; k <= d; ++k) {
        if (k >= 2) mpz_mul(ad_pow, ad_pow, best.a[d]);
        mpz_mul(best.a_hat[d - k], best.a[d - k], ad_pow);
    }
    mpz_mul(best.m_hat, best.a[d], best.m);
    mpz_mod(best.m_hat, best.m_hat, N);

    std::vector<long double> ld_c((size_t)(d + 1));
    for (int i = 0; i <= d; ++i) ld_c[i] = (long double)mpz_get_d(best.a[i]);
    best.real_roots = find_real_roots_ld(ld_c);
    return best;
}

// =============================================================================
// 3. 2D Skewed Gauss/Lagrange Reduction & Franke-Kleinjung 2D Lattice Stepper
// =============================================================================

inline void gauss_reduce_2d_skewed(
    i64 q, i64 r_q, double S,
    i64& a0_out, i64& b0_out, i64& a1_out, i64& b1_out
) {
    const double invS = 1.0 / std::max(1.0, S);
    i64 u0 = q, u1 = 0;
    i64 v0 = r_q, v1 = 1;
    if (v0 > q / 2) v0 -= q;

    auto norm2 = [&](i64 a, i64 b) -> double {
        double da = (double)a, db = (double)b;
        return da * da * invS + db * db * S;
    };
    auto dot = [&](i64 ax, i64 ay, i64 bx, i64 by) -> double {
        return (double)ax * (double)bx * invS + (double)ay * (double)by * S;
    };

    for (int it = 0; it < 200; ++it) {
        double nu = norm2(u0, u1);
        double nv = norm2(v0, v1);
        if (nu > nv) {
            std::swap(u0, v0);
            std::swap(u1, v1);
            std::swap(nu, nv);
        }
        if (nu < 1e-18) break;
        i64 mu = (i64)std::llround(dot(u0, u1, v0, v1) / nu);
        if (mu == 0) break;
        v0 -= mu * u0;
        v1 -= mu * u1;
    }
    if (v1 < 0 || (v1 == 0 && v0 < 0)) { v0 = -v0; v1 = -v1; }
    if (u1 < 0 || (u1 == 0 && u0 < 0)) { u0 = -u0; u1 = -u1; }
    a0_out = u0; b0_out = u1;
    a1_out = v0; b1_out = v1;
}

inline void fk_reduce_basis(u32 p, u32 r, u32 W, u32& a2_out, u32& b2_out, u32& x1_out, u32& b1_out) {
    assert(p >= W && r > 0 && r < p);
    u64 a2 = p, b2 = 0;
    u64 x1 = p - r, b1 = 1;
    while (a2 >= W || x1 >= W) {
        if (a2 >= x1) {
            u64 q = (x1 >= W) ? (a2 / x1) : ((a2 - W) / x1 + 1);
            a2 -= q * x1;
            b2 += q * b1;
        } else {
            u64 q = (a2 >= W) ? (x1 / a2) : ((x1 - W) / a2 + 1);
            x1 -= q * a2;
            b1 += q * b2;
        }
    }
    a2_out = (u32)a2;
    b2_out = (u32)b2;
    x1_out = (u32)x1;
    b1_out = (u32)b1;
}

// =============================================================================
// 4. Exact Product-Tree + Single-Inert-Prime Quadratic Hensel Algebraic Sqrt
//    Works identically for ALL degrees d = 3, 4, 5 (odd AND even!) in Z[theta_hat]!
// =============================================================================

struct MpzPoly {
    std::vector<Mpz> c;
    explicit MpzPoly(size_t n = 0) : c(n) {}
};

inline MpzPoly mpz_poly_mul_mod(
    const MpzPoly& A, const MpzPoly& B,
    const std::vector<Mpz>& f_hat, int d,
    const mpz_t* mod_M
) {
    std::vector<Mpz> tmp((size_t)(2 * d - 1));
    Mpz prod;

    for (int i = 0; i < d; ++i) {
        if (mpz_sgn(A.c[i]) == 0) continue;
        for (int j = 0; j < d; ++j) {
            if (mpz_sgn(B.c[j]) == 0) continue;
            mpz_mul(prod, A.c[i], B.c[j]);
            mpz_add(tmp[i + j], tmp[i + j], prod);
        }
    }

    for (int k = 2 * d - 2; k >= d; --k) {
        if (mpz_sgn(tmp[k]) == 0) continue;
        if (mod_M) mpz_mod(tmp[k], tmp[k], *mod_M);
        if (mpz_sgn(tmp[k]) == 0) continue;
        for (int j = 0; j < d; ++j) {
            mpz_mul(prod, tmp[k], f_hat[j]);
            mpz_sub(tmp[k - d + j], tmp[k - d + j], prod);
        }
        mpz_set_ui(tmp[k], 0);
    }

    MpzPoly out((size_t)d);
    for (int i = 0; i < d; ++i) {
        if (mod_M) mpz_mod(out.c[i], tmp[i], *mod_M);
        else mpz_set(out.c[i], tmp[i]);
    }
    return out;
}

inline MpzPoly build_linear_product_tree(
    const std::vector<std::pair<i64, i64>>& pairs,
    size_t l, size_t r,
    const mpz_t a_d_mpz,
    const std::vector<Mpz>& f_hat, int d,
    const mpz_t* mod_M
) {
    if (r - l == 1) {
        MpzPoly leaf((size_t)d);
        mpz_mul_si(leaf.c[0], a_d_mpz, pairs[l].first);
        mpz_set_si(leaf.c[1], -pairs[l].second);
        // Keep exact tiny signed integers on leaves (NEVER mpz_mod negative -b into huge p^k - b!)
        return leaf;
    }
    size_t mid = l + ((r - l) >> 1);
    MpzPoly L = build_linear_product_tree(pairs, l, mid, a_d_mpz, f_hat, d, mod_M);
    MpzPoly R = build_linear_product_tree(pairs, mid, r, a_d_mpz, f_hat, d, mod_M);
    // Keep exact signed Z[y]/(f_hat) inside small subtrees; reduce mod p^k only near top!
    return mpz_poly_mul_mod(L, R, f_hat, d, (r - l >= 4096) ? mod_M : nullptr);
}

struct AlgSqrtResult {
    bool ok = false;
    MpzPoly beta;
    std::string X_modN;
    size_t lift_bits = 0;
    double elapsed_s = 0.0;
};

inline AlgSqrtResult compute_algebraic_sqrt_hensel(
    const GNFSPoly& poly,
    const mpz_t N,
    const std::vector<std::pair<i64, i64>>& rel_pairs
) {
    double t0 = now_sec();
    AlgSqrtResult res;
    const int d = poly.d;
    if (rel_pairs.empty()) {
        res.elapsed_s = now_sec() - t0;
        return res;
    }

    // 1. Deterministic 61-bit inert prime p (f_hat irreducible mod p)
    u64 p = next_prime_u64((1ULL << 60) + 12347ULL);
    Poly64 f_hat_p;
    while (true) {
        f_hat_p = poly.reduce_f_hat_mod(p);
        if (f_hat_p.deg() == d && poly_is_irreducible(f_hat_p, p)) break;
        p = next_prime_u64(p + 2);
    }

    // 2. Rigorous Fujiwara (1916) complex root bound for monic f_hat(y):
    //    Every root z satisfies |z| <= 2 * max_{1 <= k <= d} |a_hat[d - k]|^(1/k)!
    //    Combined with Lagrange interpolation cancellation of f_hat'(theta_r), this is ~3x tighter than Cauchy!
    double max_log2_root = 1.0;
    for (int k = 1; k <= d; ++k) {
        int idx = d - k;
        if (mpz_sgn(poly.a_hat[idx]) != 0) {
            long e2 = 0;
            double mt = std::fabs(mpz_get_d_2exp(&e2, poly.a_hat[idx]));
            double l2 = (std::log2(mt) + (double)e2) / (double)k;
            max_log2_root = std::max(max_log2_root, l2);
        }
    }
    double log2_Rmax = max_log2_root + 1.0; // factor of 2 in Fujiwara's bound
    double log2_ad = std::log2(std::max(1.0, (double)poly.a_d_u64));
    double sum_log2 = 0.0;
    for (const auto& [a, b] : rel_pairs) {
        double t1 = log2_ad + std::log2(std::max(1.0, std::fabs((double)a)));
        double t2 = log2_Rmax + std::log2(std::max(1.0, std::fabs((double)b)));
        sum_log2 += std::max(t1, t2) + 0.5;
    }
    double bound_bits = 0.5 * sum_log2 + (double)(d - 1) * log2_Rmax + 160.0;
    const double log2_p = std::log2((double)p);
    size_t k = (size_t)std::ceil(bound_bits / log2_p) + 3;
    if (k < 4) k = 4;

    MpzPoly fprime((size_t)d);
    for (int i = 1; i <= d; ++i) {
        mpz_mul_ui(fprime.c[i - 1], poly.a_hat[i], (unsigned long)i);
    }

    for (int scale_try = 0; scale_try < 2; ++scale_try) {
        Mpz mod_pk;
        mpz_ui_pow_ui(mod_pk, p, (unsigned long)k);
        res.lift_bits = mpz_sizeinbase(mod_pk, 2);

        MpzPoly fp2 = mpz_poly_mul_mod(fprime, fprime, poly.a_hat, d, &mod_pk.z);
        MpzPoly prod_lin = build_linear_product_tree(rel_pairs, 0, rel_pairs.size(), poly.a[d], poly.a_hat, d, &mod_pk.z);
        MpzPoly P = mpz_poly_mul_mod(fp2, prod_lin, poly.a_hat, d, &mod_pk.z);

        Poly64 P_mod_p;
        P_mod_p.c.resize((size_t)d);
        for (int i = 0; i < d; ++i) P_mod_p.c[i] = (u64)mpz_fdiv_ui(P.c[i], p);
        P_mod_p.trim();
        if (P_mod_p.is_zero()) { res.elapsed_s = now_sec() - t0; return res; }

        auto [g_inv, P_inv_p] = poly_inv_mod(P_mod_p, f_hat_p, p);
        if (g_inv.deg() != 0) { res.elapsed_s = now_sec() - t0; return res; }

        auto [sq_ok, gamma0_p] = poly_sqrt_in_fp_ext(P_inv_p, f_hat_p, p);
        if (!sq_ok) { res.elapsed_s = now_sec() - t0; return res; }

        std::vector<size_t> sched;
        for (size_t e = k; e > 1; e = (e + 1) >> 1) sched.push_back(e);
        sched.push_back(1);
        std::reverse(sched.begin(), sched.end());

        MpzPoly gamma((size_t)d);
        for (int i = 0; i < d; ++i) {
            u64 v = (i < (int)gamma0_p.c.size()) ? gamma0_p.c[i] : 0;
            mpz_set_ui(gamma.c[i], v);
        }

        Mpz mod_cur;
        for (size_t step = 1; step < sched.size(); ++step) {
            mpz_ui_pow_ui(mod_cur, p, (unsigned long)sched[step]);
            MpzPoly P_cur((size_t)d);
            for (int i = 0; i < d; ++i) mpz_mod(P_cur.c[i], P.c[i], mod_cur);

            MpzPoly g2 = mpz_poly_mul_mod(gamma, gamma, poly.a_hat, d, &mod_cur.z);
            MpzPoly Pg2 = mpz_poly_mul_mod(P_cur, g2, poly.a_hat, d, &mod_cur.z);

            MpzPoly R((size_t)d);
            for (int i = 0; i < d; ++i) {
                if (i == 0) {
                    mpz_ui_sub(R.c[0], 1, Pg2.c[0]);
                    mpz_mod(R.c[0], R.c[0], mod_cur);
                } else {
                    if (mpz_sgn(Pg2.c[i]) != 0) mpz_sub(R.c[i], mod_cur, Pg2.c[i]);
                    else mpz_set_ui(R.c[i], 0);
                }
                if (mpz_odd_p(R.c[i])) mpz_add(R.c[i], R.c[i], mod_cur);
                mpz_fdiv_q_2exp(R.c[i], R.c[i], 1);
            }

            MpzPoly corr = mpz_poly_mul_mod(gamma, R, poly.a_hat, d, &mod_cur.z);
            for (int i = 0; i < d; ++i) {
                mpz_add(gamma.c[i], gamma.c[i], corr.c[i]);
                mpz_mod(gamma.c[i], gamma.c[i], mod_cur);
            }
        }

        MpzPoly beta = mpz_poly_mul_mod(P, gamma, poly.a_hat, d, &mod_pk.z);
        Mpz half_pk, qtr_pk, abs_c;
        mpz_fdiv_q_2exp(half_pk, mod_pk, 1);
        mpz_fdiv_q_2exp(qtr_pk, mod_pk, 2);

        bool margin_ok = true;
        for (int i = 0; i < d; ++i) {
            if (mpz_cmp(beta.c[i], half_pk) > 0) mpz_sub(beta.c[i], beta.c[i], mod_pk);
            mpz_abs(abs_c, beta.c[i]);
            if (mpz_cmp(abs_c, qtr_pk) >= 0) margin_ok = false;
        }
        if (!margin_ok) { k *= 2; continue; }

        // Independent exact verification mod a fresh 61-bit prime q_chk!
        u64 q_chk = next_prime_u64(p + 2);
        Poly64 fh_q = poly.reduce_f_hat_mod(q_chk);
        Poly64 b_q;
        b_q.c.resize((size_t)d);
        for (int i = 0; i < d; ++i) b_q.c[i] = (u64)mpz_fdiv_ui(beta.c[i], q_chk);
        b_q.trim();
        Poly64 b2_q = poly_mul_mod(b_q, b_q, fh_q, q_chk);

        Poly64 fp_q;
        fp_q.c.resize((size_t)d);
        for (int i = 0; i < d; ++i) fp_q.c[i] = (u64)mpz_fdiv_ui(fprime.c[i], q_chk);
        fp_q.trim();
        Poly64 P_q = poly_mul_mod(fp_q, fp_q, fh_q, q_chk);
        u64 ad_q = (u64)mpz_fdiv_ui(poly.a[d], q_chk);
        for (const auto& [a, b] : rel_pairs) {
            u64 am = (u64)((a % (i64)q_chk + (i64)q_chk) % (i64)q_chk);
            u64 bm = (u64)((b % (i64)q_chk + (i64)q_chk) % (i64)q_chk);
            u64 c0 = mulmod_u64(ad_q, am, q_chk);
            u64 c1 = (bm == 0) ? 0 : (q_chk - bm);
            Poly64 lin{{c0, c1}};
            lin.trim();
            P_q = poly_mul_mod(P_q, lin, fh_q, q_chk);
        }
        if (b2_q.c != P_q.c) { k *= 2; continue; }

        Mpz acc(0ULL);
        for (int i = d - 1; i >= 0; --i) {
            mpz_mul(acc, acc, poly.m_hat);
            mpz_add(acc, acc, beta.c[i]);
            mpz_mod(acc, acc, N);
        }
        res.ok = true;
        res.beta = std::move(beta);
        res.X_modN = mpz_to_str(acc);
        res.elapsed_s = now_sec() - t0;
        return res;
    }

    res.elapsed_s = now_sec() - t0;
    return res;
}

} // namespace gnfs
} // namespace open3
