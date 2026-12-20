#include "common/factor_common.hpp"
#include "common/mont128.hpp"
#include "common/ntt_poly.hpp"
#include "common/qform.hpp"
#include "common/subexp_stores.hpp"
#include "common/u256_mont.hpp"

#include <gmp.h>

#include <cassert>
#include <cstdio>
#include <iostream>
#include <vector>

using namespace open3;

static void mpz_set_u128_t(mpz_t dst, u128 val) {
    mpz_set_ui(dst, (u64)(val >> 64));
    mpz_mul_2exp(dst, dst, 64);
    mpz_add_ui(dst, dst, (u64)val);
}

static u128 mpz_get_u128_t(const mpz_t src) {
    u64 lo = mpz_size(src) >= 1 ? (u64)mpz_getlimbn(src, 0) : 0;
    u64 hi = mpz_size(src) >= 2 ? (u64)mpz_getlimbn(src, 1) : 0;
    return ((u128)hi << 64) | lo;
}

static void test_mont128() {
    // Test across 32b, 64b, 96b, 126b, 127b, and full 128b odd moduli including 2^128 - 1!
    std::vector<u128> moduli = {
        3,
        1000000007ULL,
        ((u128)1 << 63) - 25,
        ((u128)1 << 64) + 13,
        ((u128)1 << 96) - 17,
        ((u128)1 << 126) + 123456789ULL,
        ((u128)1 << 127) + 987654321ULL,
        (~(u128)0),       // 2^128 - 1 (max possible odd 128-bit!)
        (~(u128)0) - 158  // 2^128 - 159 (largest 128-bit prime!)
    };

    mpz_t mN, mA, mB, mRes, mPow;
    mpz_init(mN); mpz_init(mA); mpz_init(mB); mpz_init(mRes); mpz_init(mPow);

    for (u128 N : moduli) {
        Mont128 mont(N);
        mpz_set_u128_t(mN, N);

        // Deterministic sequence of boundary + pseudo-random values in [0, N)
        std::vector<u128> vals = {0, 1, 2, N - 1, N - 2, N / 2, N / 3};
        u128 state = 0x123456789abcdef1ULL;
        for (int i = 0; i < 40; ++i) {
            state = state * 6364136223846793005ULL + 1442695040888963407ULL;
            u128 hi = state;
            state = state * 6364136223846793005ULL + 1442695040888963407ULL;
            vals.push_back((((u128)hi << 64) | (u64)state) % N);
        }

        for (u128 a : vals) {
            assert(mont.from_mont(mont.to_mont(a)) == a);
            for (u128 b : vals) {
                mpz_set_u128_t(mA, a);
                mpz_set_u128_t(mB, b);

                // add
                mpz_add(mRes, mA, mB);
                mpz_mod(mRes, mRes, mN);
                assert(mont.add(a, b) == mpz_get_u128_t(mRes));

                // sub
                mpz_sub(mRes, mA, mB);
                mpz_mod(mRes, mRes, mN);
                assert(mont.sub(a, b) == mpz_get_u128_t(mRes));

                // mul
                mpz_mul(mRes, mA, mB);
                mpz_mod(mRes, mRes, mN);
                u128 got = mont.from_mont(mont.mul(mont.to_mont(a), mont.to_mont(b)));
                assert(got == mpz_get_u128_t(mRes));
            }
            // pow
            u64 exp = 1234567891011ULL;
            mpz_set_u128_t(mA, a);
            mpz_powm_ui(mPow, mA, exp, mN);
            u128 got_p = mont.from_mont(mont.pow_u64(mont.to_mont(a), exp));
            assert(got_p == mpz_get_u128_t(mPow));

            // modinv
            auto [inv, g] = modinv_u128_checked(a, N);
            if (g == 1) {
                u128 chk = mont.from_mont(mont.mul(mont.to_mont(a), mont.to_mont(inv)));
                assert(chk == 1);
            }
        }

        // batch_inv test
        std::vector<u128> coprimes, invs;
        for (u128 a : vals) {
            if (a > 0 && gcd_u128(a, N) == 1) coprimes.push_back(mont.to_mont(a));
        }
        invs.resize(coprimes.size());
        u128 gf = mont.batch_inv_mont(coprimes.data(), invs.data(), coprimes.size());
        assert(gf == 0);
        for (size_t i = 0; i < coprimes.size(); ++i) {
            assert(mont.from_mont(mont.mul(coprimes[i], invs[i])) == 1);
        }
    }

    // Test isqrt_u128 at boundaries including 2^128 - 1
    std::vector<u128> sq_tests = {0, 1, 2, 3, 4, 8, 9, 15, 16, (~(u128)0), (~(u128)0) - 1, ((u128)1 << 126)};
    for (u128 n : sq_tests) {
        u64 r = isqrt_u128(n);
        assert((u128)r * r <= n);
        assert(r == UINT64_MAX || (u128)(r + 1) * (r + 1) > n);
    }

    mpz_clear(mN); mpz_clear(mA); mpz_clear(mB); mpz_clear(mRes); mpz_clear(mPow);
    std::printf("[PASS] test_mont128 (all moduli from 3 up to 2^128-1)\n");
}

static void test_ntt_and_bls() {
    // Test 3-prime (64b), 4-prime (96b), and 5-prime (126b) regimes!
    std::vector<u128> moduli = {
        (u128)2942052599ULL * 3715147859ULL,                  // 63b (3 primes)
        ((u128)1 << 95) + 12345678901234567ULL,               // 96b (4 primes)
        ((u128)1 << 126) + 9876543210987654321ULL             // 127b (5 primes)
    };

    for (u128 N : moduli) {
        Mont128 mont(N);
        PolyEngine eng(mont);

        auto gen_vec = [&](size_t len, u64 seed) {
            std::vector<u128> v(len);
            u128 st = seed;
            for (size_t i = 0; i < len; ++i) {
                st = st * 6364136223846793005ULL + 1442695040888963407ULL;
                u64 lo = (u64)st;
                st = st * 6364136223846793005ULL + 1442695040888963407ULL;
                v[i] = ((((u128)(u64)st) << 64) | lo) % N;
            }
            return v;
        };

        // 1. Verify poly_mul against naive schoolbook across sizes crossing the NTT cutoff (40)
        for (size_t la : {17, 41, 64, 129, 300}) {
            for (size_t lb : {19, 45, 100, 257}) {
                auto A = gen_vec(la, la * 1000 + lb);
                auto B = gen_vec(lb, la * 777 + lb + 1);
                auto fast = eng.poly_mul(A, B);

                std::vector<u128> naive(la + lb - 1, 0);
                for (size_t i = 0; i < la; ++i) {
                    u128 am = mont.to_mont(A[i]);
                    for (size_t j = 0; j < lb; ++j) {
                        naive[i + j] = mont.add(naive[i + j], mont.from_mont(mont.mul(am, mont.to_mont(B[j]))));
                    }
                }
                assert(fast == naive);
            }
        }

        // 2. Verify BLS Transposed Multipoint Evaluation vs exact Horner for deg(F) < m, == m, > m, >> m, << m
        for (auto [degF, mPts] : std::vector<std::pair<size_t, size_t>>{
                 {50, 50}, {50, 180}, {180, 50}, {257, 130}, {130, 600}}) {
            auto F = gen_vec(degF + 1, degF * 31 + mPts);
            auto pts = gen_vec(mPts, degF * 97 + mPts + 3);
            auto fast_vals = eng.multipoint_eval(F, pts);
            auto exact_vals = eng.horner_eval(F, pts);
            assert(fast_vals == exact_vals);
        }

        // 3. Verify build_product_poly roots evaluate to 0
        auto roots = gen_vec(150, 424242);
        auto P = eng.build_product_poly(roots);
        auto zvals = eng.multipoint_eval(P, roots);
        for (u128 v : zvals) assert(v == 0);
    }
    std::printf("[PASS] test_ntt_and_bls (3-prime, 4-prime, 5-prime NTT + BLS exact vs Horner)\n");
}

static void test_hensel_and_squfof() {
    // Test prime-power Hensel sqrt_mod_prime_power
    for (u64 p : {3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 97ULL, 1009ULL}) {
        for (int k : {1, 2, 3, 4}) {
            u64 pk = 1;
            for (int i = 0; i < k; ++i) pk *= p;
            for (i128 a : {(i128)1, (i128)-4 * 1234567, (i128)4 * 98765432101LL, (i128)17}) {
                auto r = sqrt_mod_prime_power(a, p, k);
                u64 am = mod_i128_u64(a, pk);
                if (am % p == 0 || legendre_u64(am % p, p) != 1) {
                    assert(!r.has_value());
                } else {
                    assert(r.has_value());
                    assert((((u128)(*r) * (*r)) % pk) == am);
                }
            }
        }
    }

    // Test deterministic 2LP SQUFOF + Brent-rho splitter on 200 semiprimes (30b..56b)
    u64 p = next_prime_u64(100000);
    u64 q = next_prime_u64(50000000);
    for (int i = 0; i < 200; ++i) {
        p = next_prime_u64(p + 137);
        q = next_prime_u64(q + 997);
        u64 n = p * q;
        u64 f = split_composite_u64(n);
        assert(f == p || f == q);
    }
    std::printf("[PASS] test_hensel_and_squfof (Hensel p^k roots + 200/200 2LP splits)\n");
}

static void test_relation_store_cycles() {
    // Test exact congruence X^2 === (-1)^s * 2^e2 * prod p_i^e_i (mod N) across 1LP & 2LP cycles!
    u64 p_true = next_safe_prime_u64(1000000000ULL);
    u64 q_true = next_safe_prime_u64(1500000000ULL);
    u128 N = (u128)p_true * q_true;
    Mont128 mont(N);
    auto primes = primes_up_to(200);
    std::vector<u32> odd_p(primes.begin() + 1, primes.end());

    u64 L1 = next_prime_u64(10000);
    u64 L2 = next_prime_u64(L1 + 100);
    u64 L3 = next_prime_u64(L2 + 100);

    RelationStore store(N, odd_p, 100000, 10000000000ULL, true);

    // Helper: create synthetic exact congruence x^2 === rhs * La * Lb (mod N) by setting
    // rhs_total = x^2 mod N isn't easy, instead use exact small squares:
    // Actually pick x = 3 * 5 * L1 * L2? No, x^2 mod N = (3^2 * 5^2 * L1^2 * L2^2) doesn't give single L.
    // Instead construct a = u^2 * L1 * L2 (not a square), or verify mod N with arbitrary known (x, rhs)
    // where x_i^2 = y_i (mod N) is satisfied via modular arithmetic:
    // Pick odd primes p_a = 3, p_b = 5, p_c = 7, and pick x_1 = sqrt? Even simpler:
    // Verify algebraic cycle identity directly:
    // Suppose R1: x1^2 == A1 * L1 * L2, R2: x2^2 == A2 * L2 * L3, R3: x3^2 == A3 * L1 * L3 (mod N).
    // Note (x1*x2*x3 / (L1*L2*L3))^2 === A1*A2*A3 (mod N)!
    // Let's set concrete integers with EXACT congruences using N = 1000000007 * ...?
    // Even better: choose a real x, compute z = x^2 - N! For any x where z = smooth * L1 * L2,
    // x^2 === z (mod N) holds identically!
    // Let's just use the algebraic invariant: define x1 = 1000003, x2 = 2000003, x3 = 3000007,
    // and check that after combining R1(L1, L2), R2(L2, L3), R3(L1, L3), the emitted full relation has
    // final_x == x1 * x2 * x3 * (L1 * L2 * L3)^{-1} mod N AND exact summed exponents!
    u128 x1 = 1234567891ULL, x2 = 2345678917ULL, x3 = 3456789123ULL;
    assert(!store.add_factored_relation(x1, 1, 2, {{0, 1}, {2, 3}}, L1, L2));
    assert(!store.add_factored_relation(x2, 0, 1, {{1, 2}, {2, 1}}, L2, L3));
    assert(store.add_factored_relation(x3, 1, 3, {{0, 2}, {3, 1}}, L1, L3));
    assert(store.fulls.size() == 1);

    const auto& rel = store.fulls[0];
    assert(rel.sign_bit == 0);
    assert(rel.exp2 == 6);
    // Expected exps: {0:3, 1:2, 2:4, 3:1}
    assert(rel.exps.size() == 4);
    assert(rel.exps[0].first == 0 && rel.exps[0].second == 3);
    assert(rel.exps[1].first == 1 && rel.exps[1].second == 2);
    assert(rel.exps[2].first == 2 && rel.exps[2].second == 4);
    assert(rel.exps[3].first == 3 && rel.exps[3].second == 1);

    u128 prod_x = mont.mul(mont.to_mont(x1), mont.mul(mont.to_mont(x2), mont.to_mont(x3)));
    u128 prod_L = mont.mul(mont.to_mont(L1), mont.mul(mont.to_mont(L2), mont.to_mont(L3)));
    u128 exp_x = mont.from_mont(mont.mul(prod_x, mont.inv_mont(prod_L)));
    assert(rel.x_mod == exp_x);

    // Also test 1LP + 2LP + 1LP cycle: (1, L1), (L1, L4), (1, L4)
    u64 L4 = next_prime_u64(L3 + 100);
    u128 x4 = 4567891237ULL, x5 = 5678912341ULL, x6 = 6789123457ULL;
    assert(!store.add_factored_relation(x4, 1, 0, {{0, 1}}, 1, L1));
    assert(!store.add_factored_relation(x5, 0, 1, {{1, 1}}, L1, L4));
    assert(store.add_factored_relation(x6, 1, 2, {{2, 1}}, 1, L4));
    assert(store.fulls.size() == 2);

    const auto& rel2 = store.fulls[1];
    u128 prod_x2 = mont.mul(mont.to_mont(x4), mont.mul(mont.to_mont(x5), mont.to_mont(x6)));
    u128 prod_L2 = mont.mul(mont.to_mont(L1), mont.to_mont(L4));
    u128 exp_x2 = mont.from_mont(mont.mul(prod_x2, mont.inv_mont(prod_L2)));
    assert(rel2.x_mod == exp_x2);

    std::printf("[PASS] test_relation_store_cycles (2LP triangle + 1LP-2LP-1LP cycle exact)\n");
}

static void test_qform_nucomp_and_u256() {
    // 1. Verify exact known class numbers with QForm128Ctx: h(-15)=2, h(-23)=3, h(-31)=3, h(-47)=5, h(-71)=7
    for (auto [D, h_true] : std::vector<std::pair<u64, int>>{{15, 2}, {23, 3}, {31, 3}, {47, 5}, {71, 7}}) {
        QForm128Ctx ctx(D);
        QForm128 f2 = ctx.reduce(2, 1, (1 + D) >> 3);
        QForm128 cur = ctx.ident;
        int ord = 0;
        for (int s = 1; s <= 20; ++s) {
            cur = ctx.compose(cur, f2);
            if (cur == ctx.ident) { ord = s; break; }
        }
        assert(ord == h_true);
    }

    // 2. Verify QForm128 NUCOMP & NUDUPL bit-exact against QFormMPZ across 64b, 88b, and 112b discriminants!
    std::vector<u128> absDs = {
        (u128)4 * 2942052599ULL * 3715147859ULL,                                // 65b (0 mod 4)
        (u128)7 * 2942052599ULL * 3715147859ULL,                                // 66b (3 mod 4 => D === 1 mod 4)
        ((u128)4 * 12345678901247ULL) * 15678901234571ULL,                      // 90b (0 mod 4)
        ((u128)4 * 49359451915981007ULL) * 62329818842809487ULL                 // 114b (0 mod 4)
    };
    for (u128 absD : absDs) {
        if ((absD & 3) == 1 || (absD & 3) == 2) absD = (absD & ~((u128)3)) | 3;
        QForm128Ctx c128(absD);
        mpz_t mpD; mpz_init(mpD);
        mpz_import(mpD, 2, -1, sizeof(u64), 0, 0, &absD);
        mpz_neg(mpD, mpD);
        QFormMPZCtx cmpz(mpD);

        auto to_mpz_form = [&](const QForm128& f) {
            QFormMPZ m;
            mpz_set_si(m.a, f.a);
            mpz_set_si(m.b, f.b);
            mpz_import(m.c, 2, -1, sizeof(u64), 0, 0, &f.c);
            return m;
        };
        auto eq_form = [&](const QForm128& f, const QFormMPZ& m) {
            QFormMPZ fm = to_mpz_form(f);
            return fm.equals(m);
        };

        std::vector<QForm128> pool;
        for (u32 p : primes_up_to(400)) {
            if (p == 2) continue;
            u64 rem = (u64)(absD % p);
            if (rem == 0) continue;
            i64 r = tonelli_shanks_u64(p - rem, p);
            if (r <= 0) continue;
            u64 b_p = ((u64)r & 1ULL) == ((u64)absD & 1ULL) ? (u64)r : (p - (u64)r);
            u128 c_p = ((u128)b_p * b_p + absD) / (4ULL * p);
            pool.push_back(c128.reduce(p, (i64)b_p, c_p));
            if (pool.size() >= 12) break;
        }
        u64 rng = 0xdeadbeefcafebabeULL;
        for (int it = 0; it < 120; ++it) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            QForm128 f1 = pool[(size_t)(rng % pool.size())];
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            QForm128 f2 = pool[(size_t)(rng % pool.size())];

            QForm128 got_c = c128.compose(f1, f2);
            QFormMPZ ref_c;
            cmpz.compose(ref_c, to_mpz_form(f1), to_mpz_form(f2));
            assert(eq_form(got_c, ref_c));

            QForm128 got_s = c128.square(f1);
            QFormMPZ ref_s;
            cmpz.compose(ref_s, to_mpz_form(f1), to_mpz_form(f1));
            assert(eq_form(got_s, ref_s));

            pool.push_back(got_c);
        }
        mpz_clear(mpD);
    }

    // 3. Verify Mont256 against GMP up to 2^256 - 1!
    mpz_t mN, mA, mB, mR;
    mpz_init(mN); mpz_init(mA); mpz_init(mB); mpz_init(mR);
    std::vector<U256> mods256 = {
        U256{{3, 0, 0, 0}},
        U256{{0x123456789abcdef1ULL, 0xfedcba9876543211ULL, 0x0000000000000011ULL, 0}}, // 133b
        U256{{0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL, 0x7fffffffffffffffULL}}, // 255b
        U256{{0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL}}  // 2^256-1!
    };
    for (const U256& N : mods256) {
        Mont256 mont(N);
        N.to_mpz(mN);
        u64 st = 0xabcdef0123456789ULL;
        auto rand_u256 = [&]() {
            U256 x;
            for (int i = 0; i < 4; ++i) { st = st * 6364136223846793005ULL + 1; x.w[i] = st; }
            x.to_mpz(mA); mpz_mod(mA, mA, mN);
            return U256::from_mpz(mA);
        };
        for (int it = 0; it < 40; ++it) {
            U256 a = rand_u256(), b = rand_u256();
            a.to_mpz(mA); b.to_mpz(mB);
            mpz_mul(mR, mA, mB); mpz_mod(mR, mR, mN);
            U256 got = mont.from_mont(mont.mul(mont.to_mont(a), mont.to_mont(b)));
            assert(got == U256::from_mpz(mR));
            // div_u32 check
            u32 p = 997;
            U256 q_copy = a;
            u32 r32 = q_copy.div_u32_inplace(p);
            assert(r32 == mpz_fdiv_ui(mA, p));
            mpz_fdiv_q_ui(mR, mA, p);
            assert(q_copy == U256::from_mpz(mR));
        }
    }
    mpz_clear(mN); mpz_clear(mA); mpz_clear(mB); mpz_clear(mR);

    // 4. Verify GF2SolverSGE exactness on a 2000 x 2040 sparse random-like deterministic GF(2) matrix!
    {
        const size_t n_cols = 2000, n_rows = 2050;
        std::vector<std::vector<u32>> rows(n_rows);
        u64 st = 0x13579bdf2468ace0ULL;
        for (size_t r = 0; r < n_rows; ++r) {
            std::vector<u32> cols;
            for (int j = 0; j < 10; ++j) {
                st = st * 6364136223846793005ULL + 1442695040888963407ULL;
                // Skew toward lower columns (like real SIQS matrices!)
                u32 c = (u32)((j < 4) ? (st % 200) : (st % n_cols));
                cols.push_back(c);
            }
            std::sort(cols.begin(), cols.end());
            std::vector<u32> dedup;
            for (u32 c : cols) {
                if (!dedup.empty() && dedup.back() == c) dedup.pop_back();
                else dedup.push_back(c);
            }
            rows[r] = std::move(dedup);
        }
        auto gres1 = solve_gf2_sge(n_cols, rows, 32, 1);
        auto gres4 = solve_gf2_sge(n_cols, rows, 32, 4);
        assert(gres1.null_vecs.size() >= 20);
        assert(gres1.null_vecs == gres4.null_vecs); // 1T and 4T must be 100% bit-identical!
        for (const auto& nv : gres1.null_vecs) {
            std::vector<u8> parity(n_cols, 0);
            for (u32 ri : nv) for (u32 c : rows[ri]) parity[c] ^= 1;
            for (u8 b : parity) assert(b == 0);
        }
    }

    // 5. Verify ClassGroupRelationStore signed 1LP + 2LP cycle identity in actual Cl(-kN)!
    {
        mpz_t mp_p, mp_q, mp_N, mp_D;
        mpz_init(mp_p); mpz_init(mp_q); mpz_init(mp_N); mpz_init(mp_D);
        make_semiprime_mpz(mp_p, mp_q, mp_N, 64, 0, true);
        u64 k = 1;
        while ((8U - ((k * (u32)(mpz_get_ui(mp_N) & 7)) & 7U)) % 8 != 1) k += 2;
        mpz_mul_ui(mp_D, mp_N, k);
        mpz_neg(mp_D, mp_D);
        QFormMPZCtx qctx(mp_D);
        // Build small splitting base
        std::vector<u32> op, br;
        for (u32 p : primes_up_to(500)) {
            if (p == 2) continue;
            u64 kn = (mpz_fdiv_ui(mp_N, p) * (k % p)) % p;
            if (kn == 0) continue;
            i64 r = tonelli_shanks_u64(p - kn, p);
            if (r <= 0) continue;
            u32 bp = ((u32)r & 1U) ? (u32)r : (p - (u32)r);
            op.push_back(p); br.push_back(bp);
        }
        // Pick two large splitting primes L1, L2 > 500
        std::vector<std::pair<u64, u64>> lps;
        for (u64 L = 1009; lps.size() < 2; L = next_prime_u64(L + 2)) {
            u64 kn = (mpz_fdiv_ui(mp_N, L) * (k % L)) % L;
            if (kn == 0) continue;
            i64 r = tonelli_shanks_u64(L - kn, L);
            if (r > 0) {
                u64 bL = ((u64)r & 1ULL) ? (u64)r : (L - (u64)r);
                lps.push_back({L, bL});
            }
        }
        u64 L1 = lps[0].first, bL1 = lps[0].second;
        u64 L2 = lps[1].first, bL2 = lps[1].second;
        // Build 3 exact forms:
        //   F_1 = p_{L1}, F_2 = p_{L2}, F_12 = p_{L1} * p_{L2}^{-1}
        // Compose with prime forms p_0, p_1, p_2 from FB to test mixed 1LP-2LP-1LP cancellation!
        QFormMPZ f_L1 = qctx.make_prime_form(L1, bL1);
        QFormMPZ f_L2 = qctx.make_prime_form(L2, bL2);
        QFormMPZ f_L2_inv; qctx.inverse(f_L2_inv, f_L2);
        QFormMPZ f_p0 = qctx.make_prime_form(op[0], br[0]);
        QFormMPZ f_p1 = qctx.make_prime_form(op[1], br[1]);
        QFormMPZ f_p2 = qctx.make_prime_form(op[2], br[2]);

        // Test relation algebra directly in ClassGroupRelationStore using exact CRT-constructed b values!
        // Edge 1: [p0] == [(L1, b1)] (1LP)
        // Edge 2: [p1] == [(L1*L2, b2)] where b2 == bL1 (mod L1) and b2 == -bL2 (mod L2) (2LP)
        // Edge 3: [p2] == [(L2, b3)] where b3 == bL2 (mod L2) (1LP)
        // Expected cycle cancellation: (p0) - (p1) - (p2) = [L1] - ([L1]-[L2]) - [L2] = 0!
        ClassGroupRelationStore cgstore(mp_N, mp_D, op, br, true, 100000, 10000000000ULL, true);
        u64 invL1 = modinv_u64(L1 % L2, L2);
        u64 bL2_neg = L2 - bL2;
        u64 k_crt = mulmod_u64((bL2_neg + L2 - (bL1 % L2)) % L2, invL1, L2);
        i128 b_L1L2 = (i128)bL1 + (i128)L1 * k_crt;

        SignedCGVec v1{0, {{0, 1}}}, v2{0, {{1, 1}}}, v3{0, {{2, 1}}};
        assert(!cgstore.add_relation(101, v1, 1, (i128)bL1, L1));
        assert(!cgstore.add_relation(102, v2, 1, b_L1L2, (u128)L1 * L2));
        assert(cgstore.add_relation(103, v3, 1, (i128)bL2, L2));
        assert(cgstore.fulls.size() == 1);
        // Verify coefficients are (p0: +-1, p1: -+1, p2: -+1)!
        const auto& comb = cgstore.fulls[0];
        assert(comb.exps.size() == 3);
        int s0 = comb.exps[0].second; // +1 or -1
        assert(std::abs(s0) == 1);
        assert(comb.exps[1].second == -s0);
        assert(comb.exps[2].second == -s0);

        mpz_clear(mp_p); mpz_clear(mp_q); mpz_clear(mp_N); mpz_clear(mp_D);
    }

    std::printf("[PASS] test_qform_nucomp_and_u256 (QForm128 NUCOMP/NUDUPL 114b, Mont256 2^256-1, SGE 2000x2050, CG 1LP+2LP cycles)\n");
}

int main() {
    test_mont128();
    test_ntt_and_bls();
    test_hensel_and_squfof();
    test_relation_store_cycles();
    test_qform_nucomp_and_u256();
    std::printf("ALL UNIT TESTS PASSED!\n");
    return 0;
}
