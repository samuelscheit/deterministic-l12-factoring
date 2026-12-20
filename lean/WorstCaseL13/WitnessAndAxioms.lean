/-
  WorstCaseL13/WitnessAndAxioms.lean
  ====================================================================
  Pillar 6 of Construction W1-B:
  Concrete Non-Vacuity Witnesses & `#print axioms` Audit.

    1. Concrete QR-Adversary Semiprime `N = 16969 = 71 * 239`:
       - Proves `71` and `239` are odd primes with equal `v₂(70) = v₂(238) = 1`.
       - Proves `2, 3, 5` are ALL quadratic residues mod BOTH `71` and `239`
         (via explicit square-root witnesses).
       - Proves the Möbius target `z₀ = 8169 ∈ (ZMod 16969)ˣ` satisfies
         `(8169 / 71) = +1`, `(8169 / 239) = -1`, `z₀ ^ 1190 = 1`.
       - Instantiates `nonsquarefree_qr_qnr_mobius_splitting` non-vacuously on `N = 16969`,
         and proves concretely `stripTwo 1190 = (1, 595)`, `8169 ^ 595 ≡ 2628 (mod 16969)`,
         and `Nat.gcd (2628 - 1) 16969 = 71` (splitting `16969 = 71 * 239`).

    2. Concrete Non-Squarefree Witness `N = 13583 = 17² * 47`:
       - Proves `17` and `47` are odd primes with `v₂(16) = 4 ≥ 1 = v₂(46)`.
       - Proves `z₀ = 3 ∈ (ZMod 13583)ˣ` satisfies `(3 / 17) = -1`, `(3 / 47) = +1`,
         and `3 ^ 6256 = 1` in `(ZMod 13583)ˣ`.
       - Instantiates `v2_orderOf_prime_pow_eq` and `nonsquarefree_qr_qnr_mobius_splitting`
         non-vacuously on `N = 17² * 47`, and proves concretely `stripTwo 6256 = (4, 391)`,
         `3 ^ 391 ≡ 7474 (mod 13583)`, and `Nat.gcd (7474 - 1) 13583 = 47`!

    3. `#print axioms` audit on EVERY headline theorem across all 6 pillars.
-/
module

public import WorstCaseL13.MobiusOddPart
public import WorstCaseL13.ToeplitzDecoupling
public import WorstCaseL13.GramKernelProjection
public import WorstCaseL13.ChebyshevInterlacing
public import WorstCaseL13.WeilLegendreSplit

@[expose] public section

namespace WorstCaseL13

/-! ### Helper Lemmas for Kernel-Checked Modular Powering & Legendre Symbol Evaluation -/

/-- Fast binary modular exponentiation by structural recursion on `fuel`
    (reduces cleanly in the Lean kernel with zero `native_decide` and no well-founded recursion). -/
def powModFuel (N a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % N
  | fuel + 1, k =>
    if k = 0 then 1 % N
    else
      let half := powModFuel N a fuel (k / 2)
      let sq := (half * half) % N
      if k % 2 = 0 then sq else (sq * (a % N)) % N

theorem powModFuel_spec (N a fuel k : ℕ) (hk : k < 2 ^ fuel) :
    ((powModFuel N a fuel k : ℕ) : ZMod N) = (a : ZMod N) ^ k := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [powModFuel]
  | succ fuel ih =>
    simp only [powModFuel]
    split_ifs with hk0 he
    · subst hk0; simp
    · have hk2 : k / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hk; omega
      have hih := ih (k / 2) hk2
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add]
      congr 1
      omega
    · have hk2 : k / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hk; omega
      have hih := ih (k / 2) hk2
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, ← pow_succ]
      congr 1
      omega

/-- Uniqueness of `stripTwo D` from an explicit `D = 2^s * m` with `Odd m`. -/
theorem stripTwo_eq_of_decomp {D s m : ℕ} (hD : D = 2 ^ s * m) (hm : Odd m) :
    stripTwo D = (s, m) := by
  have hm_pos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  have hD_pos : 0 < D := by rw [hD]; positivity
  have hspec := (stripTwo_spec D hD_pos).1
  have hs : (stripTwo D).1 = s := by
    rw [stripTwo_fst_eq_v2 D hD_pos]
    have h2ne : (2 : ℕ) ^ s ≠ 0 := by positivity
    rw [hD, v2_mul h2ne (by omega), v2_two_pow, v2_of_odd hm, add_zero]
  have hm_eq : (stripTwo D).2 = m := by
    have hmul : 2 ^ s * (stripTwo D).2 = 2 ^ s * m := calc
      2 ^ s * (stripTwo D).2 = 2 ^ (stripTwo D).1 * (stripTwo D).2 := by rw [hs]
      _ = D := hspec.symm
      _ = 2 ^ s * m := hD
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  exact Prod.ext hs hm_eq

/-- Explicit square-root witness certifies `legendreSym p a = 1`. -/
theorem legendreSym_eq_one_of_sq {p : ℕ} [Fact p.Prime] {a : ℤ} {r : ZMod p}
    (ha_ne : (a : ZMod p) ≠ 0) (hr : (a : ZMod p) = r * r) :
    legendreSym p a = 1 := by
  rw [legendreSym.eq_one_iff p ha_ne]
  exact ⟨r, hr⟩

/-- Euler's criterion witness certifies `legendreSym p a = -1` for odd prime `p`. -/
theorem legendreSym_eq_neg_one_of_euler {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) {a : ℤ}
    (heuler : (a : ZMod p) ^ (p / 2) = -1) :
    legendreSym p a = -1 := by
  have hp : Nat.Prime p := Fact.out
  have hcast : ((legendreSym p a : ℤ) : ZMod p) = -1 := by
    rw [legendreSym.eq_pow, heuler]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  rcases quadraticChar_isQuadratic (ZMod p) (a : ZMod p) with h0 | h1 | hm1
  · simp only [legendreSym, h0, Int.cast_zero] at hcast
    have h10 : (1 : ZMod p) = 0 := neg_eq_zero.mp hcast.symm
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
    exact False.elim (one_ne_zero h10)
  · simp only [legendreSym, h1, Int.cast_one] at hcast
    exfalso; apply h2ne
    linear_combination hcast
  · exact hm1

/-! ### 1. Concrete Non-Vacuity Witness 1: QR-Adversary Semiprime `N = 16969 = 71 * 239` -/

theorem prime_71 : Nat.Prime 71 := by norm_num
theorem prime_239 : Nat.Prime 239 := by norm_num

instance : Fact (Nat.Prime 71) := ⟨prime_71⟩
instance : Fact (Nat.Prime 239) := ⟨prime_239⟩

/-- Equal 2-adic valuation of `p - 1` and `q - 1`: `v₂(70) = 1 = v₂(238)`. -/
theorem witness_16969_equal_v2 : v2 (71 - 1) = 1 ∧ v2 (239 - 1) = 1 := by
  constructor
  · have h : (70 : ℕ) = 2 ^ 1 * 35 := by norm_num
    rw [show 71 - 1 = 70 by norm_num, h, v2_mul (by norm_num) (by norm_num),
        v2_two_pow, v2_of_odd (⟨17, by norm_num⟩ : Odd 35)]
  · have h : (238 : ℕ) = 2 ^ 1 * 119 := by norm_num
    rw [show 239 - 1 = 238 by norm_num, h, v2_mul (by norm_num) (by norm_num),
        v2_two_pow, v2_of_odd (⟨59, by norm_num⟩ : Odd 119)]

/-- QR-adversary property on `N = 16969 = 71 * 239`:
    `2, 3, 5` are ALL quadratic residues mod BOTH `71` and `239`! -/
theorem witness_16969_qr_adversary :
    legendreSym 71 2 = 1 ∧ legendreSym 71 3 = 1 ∧ legendreSym 71 5 = 1 ∧
    legendreSym 239 2 = 1 ∧ legendreSym 239 3 = 1 ∧ legendreSym 239 5 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact legendreSym_eq_one_of_sq (r := (12 : ZMod 71)) (by decide) (by decide)
  · exact legendreSym_eq_one_of_sq (r := (28 : ZMod 71)) (by decide) (by decide)
  · exact legendreSym_eq_one_of_sq (r := (17 : ZMod 71)) (by decide) (by decide)
  · exact legendreSym_eq_one_of_sq (r := (99 : ZMod 239)) (by decide) (by decide)
  · exact legendreSym_eq_one_of_sq (r := (106 : ZMod 239)) (by decide) (by decide)
  · exact legendreSym_eq_one_of_sq (r := (31 : ZMod 239)) (by decide) (by decide)

/-- Concrete Möbius target unit `z₀ = 8169 ∈ (ZMod 16969)ˣ`. -/
def z0_16969 : (ZMod 16969)ˣ :=
  ZMod.unitOfCoprime 8169 (by norm_num : Nat.Coprime 8169 16969)

/-- **Non-Vacuity Witness 1 (`N = 16969 = 71 * 239`, `z₀ = 8169`, `E = 1190`):**
    1. Instantiates `nonsquarefree_qr_qnr_mobius_splitting` directly on `(N=16969, p=239, q=71, a=1, b=1, E=1190)`,
       proving the general theorem yields a non-trivial divisor of `16969`.
    2. Certifies the exact concrete split: `stripTwo 1190 = (1, 595)`,
       `8169 ^ 595 ≡ 2628 (mod 16969)`, and `Nat.gcd (2628 - 1) 16969 = 71`. -/
theorem witness_16969_mobius_split :
    (∃ k < (stripTwo 1190).1,
      let x : ZMod 16969 := ((z0_16969 ^ (stripTwo 1190).2) ^ (2 ^ k) : (ZMod 16969)ˣ)
      let g := Nat.gcd (x.val - 1) 16969
      1 < g ∧ g < 16969 ∧ g ∣ 16969) ∧
    (stripTwo 1190 = (1, 595) ∧
      ((z0_16969 ^ 595 : (ZMod 16969)ˣ) : ZMod 16969).val = 2628 ∧
      Nat.gcd (2628 - 1) 16969 = 71) := by
  have hkill : z0_16969 ^ 1190 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, z0_16969, ZMod.coe_unitOfCoprime,
        ← powModFuel_spec 16969 8169 11 1190 (by norm_num)]
    decide
  have hv2_ge : v2 (71 - 1) ≤ v2 (239 - 1) := by
    rw [witness_16969_equal_v2.1, witness_16969_equal_v2.2]
  have h239_dvd : 239 ^ 1 ∣ 16969 := ⟨71, by norm_num⟩
  have h71_dvd : 71 ^ 1 ∣ 16969 := ⟨239, by norm_num⟩
  have hval_239 :
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self 239 (by norm_num : 1 ≠ 0)) h239_dvd)
        (ZMod 239)).toMonoidHom z0_16969).val.val : ℤ) = 43 := by
    change ((ZMod.castHom _ (ZMod 239) (z0_16969 : ZMod 16969)).val : ℤ) = 43
    rw [z0_16969, ZMod.coe_unitOfCoprime, map_natCast]
    decide
  have hval_71 :
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self 71 (by norm_num : 1 ≠ 0)) h71_dvd)
        (ZMod 71)).toMonoidHom z0_16969).val.val : ℤ) = 4 := by
    change ((ZMod.castHom _ (ZMod 71) (z0_16969 : ZMod 16969)).val : ℤ) = 4
    rw [z0_16969, ZMod.coe_unitOfCoprime, map_natCast]
    decide
  have hleg_239 : legendreSym 239
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self 239 (by norm_num : 1 ≠ 0)) h239_dvd)
        (ZMod 239)).toMonoidHom z0_16969).val.val : ℤ) = -1 := by
    rw [hval_239]
    refine legendreSym_eq_neg_one_of_euler (by norm_num) ?_
    change ((43 : ℕ) : ZMod 239) ^ 119 = -1
    rw [← powModFuel_spec 239 43 7 119 (by norm_num)]
    decide
  have hleg_71 : legendreSym 71
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self 71 (by norm_num : 1 ≠ 0)) h71_dvd)
        (ZMod 71)).toMonoidHom z0_16969).val.val : ℤ) = 1 := by
    rw [hval_71]
    exact legendreSym_eq_one_of_sq (r := (2 : ZMod 71)) (by decide) (by decide)
  refine ⟨nonsquarefree_qr_qnr_mobius_splitting (p := 239) (q := 71) (a := 1) (b := 1)
    (by norm_num) (by norm_num) le_rfl le_rfl h239_dvd h71_dvd (by norm_num) (by norm_num)
    hv2_ge z0_16969 hkill hleg_239 hleg_71, ?_, ?_, ?_⟩
  · exact stripTwo_eq_of_decomp (by norm_num) ⟨297, by norm_num⟩
  · rw [Units.val_pow_eq_pow_val, z0_16969, ZMod.coe_unitOfCoprime,
        ← powModFuel_spec 16969 8169 10 595 (by norm_num)]
    decide
  · norm_num

/-! ### 2. Concrete Non-Vacuity Witness 2: Non-Squarefree `N = 13583 = 17² * 47` -/

theorem prime_17 : Nat.Prime 17 := by norm_num
theorem prime_47 : Nat.Prime 47 := by norm_num

instance : Fact (Nat.Prime 17) := ⟨prime_17⟩
instance : Fact (Nat.Prime 47) := ⟨prime_47⟩

theorem witness_13583_v2 : v2 (17 - 1) = 4 ∧ v2 (47 - 1) = 1 := by
  constructor
  · have h : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [show 17 - 1 = 16 by norm_num, h, v2_two_pow]
  · have h : (46 : ℕ) = 2 ^ 1 * 23 := by norm_num
    rw [show 47 - 1 = 46 by norm_num, h, v2_mul (by norm_num) (by norm_num),
        v2_two_pow, v2_of_odd (⟨11, by norm_num⟩ : Odd 23)]

/-- Concrete Möbius target unit `z₀ = 3 ∈ (ZMod 13583)ˣ`. -/
def z0_13583 : (ZMod 13583)ˣ :=
  ZMod.unitOfCoprime 3 (by norm_num : Nat.Coprime 3 13583)

/-- **Non-Vacuity Witness 2 (Non-Squarefree `N = 13583 = 17² * 47`, `z₀ = 3`, `E = 6256`):**
    1. Instantiates `v2_orderOf_prime_pow_eq` on `p = 17, e = 2` (`17² = 289`) and
       `nonsquarefree_qr_qnr_mobius_splitting` on `(N=13583, p=17, q=47, a=2, b=1, E=6256)`.
    2. Certifies the exact concrete split: `stripTwo 6256 = (4, 391)`,
       `3 ^ 391 ≡ 7474 (mod 13583)`, and `Nat.gcd (7474 - 1) 13583 = 47`! -/
theorem witness_13583_nonsquarefree_split :
    (v2 (orderOf (Units.map (ZMod.castHom (⟨47, by norm_num⟩ : 17 ^ 2 ∣ 13583)
        (ZMod (17 ^ 2))).toMonoidHom z0_13583)) =
      v2 (orderOf (Units.map (ZMod.castHom (dvd_pow_self 17 (by norm_num : 2 ≠ 0))
        (ZMod 17)).toMonoidHom
          (Units.map (ZMod.castHom (⟨47, by norm_num⟩ : 17 ^ 2 ∣ 13583)
            (ZMod (17 ^ 2))).toMonoidHom z0_13583)))) ∧
    (∃ k < (stripTwo 6256).1,
      let x : ZMod 13583 := ((z0_13583 ^ (stripTwo 6256).2) ^ (2 ^ k) : (ZMod 13583)ˣ)
      let g := Nat.gcd (x.val - 1) 13583
      1 < g ∧ g < 13583 ∧ g ∣ 13583) ∧
    (stripTwo 6256 = (4, 391) ∧
      ((z0_13583 ^ 391 : (ZMod 13583)ˣ) : ZMod 13583).val = 7474 ∧
      Nat.gcd (7474 - 1) 13583 = 47) := by
  have hkill : z0_13583 ^ 6256 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, z0_13583, ZMod.coe_unitOfCoprime,
        ← powModFuel_spec 13583 3 13 6256 (by norm_num)]
    decide
  have hv2_ge : v2 (47 - 1) ≤ v2 (17 - 1) := by
    rw [witness_13583_v2.1, witness_13583_v2.2]; norm_num
  have h17_dvd : 17 ^ 2 ∣ 13583 := ⟨47, by norm_num⟩
  have h47_dvd : 47 ^ 1 ∣ 13583 := ⟨289, by norm_num⟩
  have hval_17 :
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self 17 (by norm_num : 2 ≠ 0)) h17_dvd)
        (ZMod 17)).toMonoidHom z0_13583).val.val : ℤ) = 3 := by
    change ((ZMod.castHom _ (ZMod 17) (z0_13583 : ZMod 13583)).val : ℤ) = 3
    rw [z0_13583, ZMod.coe_unitOfCoprime, map_natCast]
    decide
  have hval_47 :
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self 47 (by norm_num : 1 ≠ 0)) h47_dvd)
        (ZMod 47)).toMonoidHom z0_13583).val.val : ℤ) = 3 := by
    change ((ZMod.castHom _ (ZMod 47) (z0_13583 : ZMod 13583)).val : ℤ) = 3
    rw [z0_13583, ZMod.coe_unitOfCoprime, map_natCast]
    decide
  have hleg_17 : legendreSym 17
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self 17 (by norm_num : 2 ≠ 0)) h17_dvd)
        (ZMod 17)).toMonoidHom z0_13583).val.val : ℤ) = -1 := by
    rw [hval_17]
    exact legendreSym_eq_neg_one_of_euler (by norm_num) (by decide)
  have hleg_47 : legendreSym 47
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self 47 (by norm_num : 1 ≠ 0)) h47_dvd)
        (ZMod 47)).toMonoidHom z0_13583).val.val : ℤ) = 1 := by
    rw [hval_47]
    exact legendreSym_eq_one_of_sq (r := (12 : ZMod 47)) (by decide) (by decide)
  refine ⟨v2_orderOf_prime_pow_eq prime_17 ⟨8, by norm_num⟩ (by norm_num : 1 ≤ 2) _,
    nonsquarefree_qr_qnr_mobius_splitting (p := 17) (q := 47) (a := 2) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) le_rfl h17_dvd h47_dvd
      (by norm_num) (by norm_num) hv2_ge z0_13583 hkill hleg_17 hleg_47,
    ?_, ?_, ?_⟩
  · exact stripTwo_eq_of_decomp (by norm_num) ⟨195, by norm_num⟩
  · rw [Units.val_pow_eq_pow_val, z0_13583, ZMod.coe_unitOfCoprime,
        ← powModFuel_spec 13583 3 9 391 (by norm_num)]
    decide
  · norm_num

/-! ### 3. `#print axioms` Audit on Every Headline Theorem across all 6 Pillars -/

-- Pillar 1: Möbius Odd-Part Splitting, 2-Sylow Invariance & Non-Monic Cancellation
#print axioms WorstCaseL13.non_monic_one_column_cancellation
#print axioms WorstCaseL13.non_monic_projective_cancellation
#print axioms WorstCaseL13.two_field_ray_class_congruence
#print axioms WorstCaseL13.two_field_harvested_agreement
#print axioms WorstCaseL13.mobius_odd_part_splitting
#print axioms WorstCaseL13.card_ker_units_prime_pow
#print axioms WorstCaseL13.v2_orderOf_prime_pow_eq
#print axioms WorstCaseL13.qr_qnr_v2_order_gt
#print axioms WorstCaseL13.nonsquarefree_qr_qnr_mobius_splitting
#print axioms WorstCaseL13.two_field_b1_end_to_end_splitting

-- Pillar 2: 3-Tap Toeplitz Annihilator & Universal 2-Point Dual-Lattice Decoupling
#print axioms WorstCaseL13.toeplitz3_evalHomog
#print axioms WorstCaseL13.toeplitz3_vanish_left
#print axioms WorstCaseL13.toeplitz3_vanish_right
#print axioms WorstCaseL13.toeplitz3_eval_m
#print axioms WorstCaseL13.universal_two_point_decoupling_mul
#print axioms WorstCaseL13.universal_two_point_decoupling
#print axioms WorstCaseL13.universal_two_point_decoupling_dual_lattice
#print axioms WorstCaseL13.scaled_dual_decoupling
#print axioms WorstCaseL13.toeplitz3_l2Norm_le_linf

-- Pillar 3: Exact Integer Bin-Pair Kernel Projection & Hilbert Duality
#print axioms WorstCaseL13.gram_ker_eq_ker
#print axioms WorstCaseL13.gram_rowspan_eq_rowspan
#print axioms WorstCaseL13.det_gram_pos_of_det_ne_zero
#print axioms WorstCaseL13.int_binpair_kernel_projection
#print axioms WorstCaseL13.int_target_solve_via_gram
#print axioms WorstCaseL13.hilbert_orth_duality
#print axioms WorstCaseL13.centered_outer_loewner_le
#print axioms WorstCaseL13.centered_cauchy_schwarz_loewner_le

-- Pillar 4: Chebyshev + Perturbed Chebyshev Trigonometric Interlacing & Separation
#print axioms WorstCaseL13.chebyshevQPoly_eval_cos
#print axioms WorstCaseL13.chebyshev_Q_extrema_sign
#print axioms WorstCaseL13.chebyshev_Q_root_in_interval
#print axioms WorstCaseL13.chebyshev_Q_d_distinct_roots
#print axioms WorstCaseL13.chebyshev_Q_at_T_root
#print axioms WorstCaseL13.chebyshev_Q_deriv_floor
#print axioms WorstCaseL13.chebyshev_Q_root_separation
#print axioms WorstCaseL13.chebyshev_Q_extremum_separation

-- Pillar 5: Exact Weil Quadratic Character Sum & 4-Legendre-Class Variance Bound
#print axioms WorstCaseL13.weil_linear_pair_sum_zmod
#print axioms WorstCaseL13.weil_linear_pair_sum
#print axioms WorstCaseL13.smoothFourClassCount_sub_exact_bounds
#print axioms WorstCaseL13.four_legendre_class_variance_bound

-- Pillar 6: Concrete Non-Vacuity Witnesses
#print axioms WorstCaseL13.witness_16969_equal_v2
#print axioms WorstCaseL13.witness_16969_qr_adversary
#print axioms WorstCaseL13.witness_16969_mobius_split
#print axioms WorstCaseL13.witness_13583_v2
#print axioms WorstCaseL13.witness_13583_nonsquarefree_split

end WorstCaseL13
