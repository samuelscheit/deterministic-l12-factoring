/-
  Paper4Det/Paper4WitnessAndAxioms.lean
  ====================================================================
  Pillar 6 of Paper #4:
  Concrete Kernel-Checked Non-Vacuity Witnesses (ZERO `native_decide`)
  & Complete `#print axioms` Audit Across All 6 Pillars.

    1. **Adversarial Prime `p = 515761` (`1..36` ALL QRs, `z = 357236` QNR, `37` least QNR):**
       - Proves `Nat.Prime 515761` cleanly via a kernel-checked Lucas primality
         certificate (`g = 37`, `515760 = 2^4 * 3 * 5 * 7 * 307`, zero `native_decide`).
       - Proves `∀ n : ℕ, 1 ≤ n → n ≤ 36 → legendreSym 515761 n = 1` via explicit
         square-root witnesses on primes `2..31` and multiplicativity.
       - Proves `legendreSym 515761 357236 = -1` (the exact QNR returned by Zero-Biquad
         `Aqnr` from `ℚ(√-1)` split prime `p_17`) and `legendreSym 515761 37 = -1`
         via Euler's criterion and structurally recursive `powModFuel`.
    2. **`μ_4 = ⟨i⟩` Witness at `p = 13` (`d_ℓ = -1`, `p ≡ 5 mod 8`):**
       - Proves `legendreSym 13 (-1) = 1`, `(5 : ZMod 13) * 5 = -1`, and
         `legendreSym 13 5 = -1`, certifying why `μ_4 = ⟨i⟩` must be checked!
    3. **Concrete Biquadratic Ring `Biquad23 R` (`R[√2, √3]`) & Kuroda Index-2 Unit Witness:**
       - Equips `Biquad23 R` with `CommRing` and `V4Action` polymorphically over any
         `[CommRing R]`.
       - Instantiates `v4_norm2_collapse` on the Kuroda index-2 unit `u = (√2 + √6)/2`
         in `Biquad23 ℚ` (`u² = 2 + √3 = ε_3`, `N_1(u) = -1`, `N_2(u) = -ε_3`,
         `N_3(u) = 1`, `N_Q(u) = 1`) and on the negative-norm element `β = 1 + √2 + √3`
         (`N_Q(β) = -8`).
       - Instantiates `lambdaE_principal_eq_one` on `Biquad23 (ZMod 73)` where
         `χ(φ(ε_3)) = +1` YET `χ(φ(u)) = -1`, certifying Kuroda unit immunity!
    4. **`#print axioms` audit** on EVERY headline theorem across all 6 pillars.
-/
module

public import Paper4Det.WalshHadamardPositivity
public import Paper4Det.ZeroBiquadNorm2
public import Paper4Det.TelescopingBasisProp
public import Paper4Det.ElementarySmoothShells
public import Paper4Det.DetL23DualCertificates
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic

@[expose] public section

namespace Paper4Det

/-! ### 1. Kernel-Checked Modular Powering, Legendre Criterion & Lucas Primality -/

/-- Fast binary modular exponentiation by structural recursion on `fuel`
    (reduces directly in the Lean kernel with ZERO `native_decide`). -/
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

/-- Explicit `ℕ`-arithmetic square-root witness certifies `legendreSym p a = 1`. -/
theorem legendreSym_eq_one_of_sq_nat {p : ℕ} [Fact p.Prime] {a r : ℕ}
    (ha : a % p ≠ 0) (hr : (r * r) % p = a % p) :
    legendreSym p (a : ℤ) = 1 := by
  rw [legendreSym.eq_one_iff p]
  · refine ⟨(r : ZMod p), ?_⟩
    rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
    exact hr.symm
  · rw [Int.cast_natCast]
    intro h0
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
    exact ha (Nat.mod_eq_zero_of_dvd hdvd)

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

/-- **Lucas Primality Theorem (Self-Contained, Zero `native_decide`):**
    If `2 ≤ p` and `a : (ZMod p)ˣ` satisfies `a ^ (p - 1) = 1` and `a ^ ((p - 1) / q) ≠ 1`
    for every prime `q ∣ p - 1`, then `Nat.Prime p`! -/
theorem prime_of_lucas_witness {p : ℕ} (hp2 : 2 ≤ p) (a : (ZMod p)ˣ)
    (hpow : a ^ (p - 1) = 1)
    (hdiv : ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → a ^ ((p - 1) / q) ≠ 1) :
    Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  have hord_dvd : orderOf a ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hord_eq : orderOf a = p - 1 := by
    by_contra hne
    have hlt : orderOf a < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    rcases hord_dvd with ⟨m, hm⟩
    have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 0 ∨ m = 1 := by omega
      rcases hm1 with rfl | rfl <;> omega
    rcases Nat.exists_prime_and_dvd (by omega : m ≠ 1) with ⟨q, hq_prime, ⟨r, rfl⟩⟩
    have hq_dvd : q ∣ p - 1 := ⟨orderOf a * r, by rw [hm]; ring⟩
    have hdiv_eq : (p - 1) / q = orderOf a * r := by
      have hq_pos : 0 < q := hq_prime.pos
      rw [hm, show orderOf a * (q * r) = q * (orderOf a * r) by ring,
          Nat.mul_div_right _ hq_pos]
    have hkill : a ^ ((p - 1) / q) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hdiv q hq_prime hq_dvd hkill
  have hcard : Fintype.card (ZMod p)ˣ = Nat.totient p := ZMod.card_units_eq_totient p
  have hord_dvd_tot : p - 1 ∣ Nat.totient p := by
    rw [← hord_eq, ← hcard]
    exact orderOf_dvd_card
  have htot_pos : 0 < Nat.totient p := Nat.totient_pos.mpr (by omega)
  have hle1 : p - 1 ≤ Nat.totient p := Nat.le_of_dvd htot_pos hord_dvd_tot
  -- Self-contained primality from `p - 1 ≤ φ(p)`: any proper divisor `1 < d < p` removes both `0` and `d`!
  by_contra hnotprime
  rw [Nat.prime_def_lt'] at hnotprime
  push Not at hnotprime
  rcases hnotprime hp2 with ⟨d, hd2, hdlt, hdvd⟩
  have hsub : (Finset.range p).filter (fun x => p.Coprime x) ⊆ ((Finset.range p).erase 0).erase d := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr hx.1⟩⟩
    · intro hxd; subst hxd
      have hgcd : Nat.gcd p x = x := Nat.gcd_eq_right hdvd
      have h1 : Nat.gcd p x = 1 := hx.2
      omega
    · intro hx0; subst hx0
      have h1 : p = 1 := by simpa using hx.2
      omega
  have hcard_le : Nat.totient p ≤ (((Finset.range p).erase 0).erase d).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have hd_mem : d ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hdlt⟩
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard_le
  omega

/-! ### 2. Concrete Adversarial QNR Witness 1: `p = 515761` (`1..36` ALL QRs, `z = 357236` QNR) -/

/-- Prime factorization completeness for `515760 = 2^4 * 3 * 5 * 7 * 307`. -/
private theorem prime_dvd_515760 {q : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ 515760) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 307 := by
  have hfac : (515760 : ℕ) = 2 ^ 4 * 3 * 5 * 7 * 307 := by norm_num
  rw [hfac] at hdvd
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h307 : Nat.Prime 307 := by norm_num
  rcases hq.dvd_mul.mp hdvd with h1 | h307d
  · rcases hq.dvd_mul.mp h1 with h2' | h7d
    · rcases hq.dvd_mul.mp h2' with h3' | h5d
      · rcases hq.dvd_mul.mp h3' with h4' | h3d
        · left; exact (Nat.prime_dvd_prime_iff_eq hq h2).mp (hq.dvd_of_dvd_pow h4')
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq h3).mp h3d
      · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq h5).mp h5d
    · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq h7).mp h7d
  · right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq h307).mp h307d

private theorem zmod515761_pow_ne_one {a fuel k r : ℕ} (hk : k < 2 ^ fuel)
    (heval : powModFuel 515761 a fuel k = r) (hr1 : r % 515761 ≠ 1) :
    (a : ZMod 515761) ^ k ≠ 1 := by
  rw [← powModFuel_spec 515761 a fuel k hk, heval]
  intro h
  have hmod : r % 515761 = 1 % 515761 := (ZMod.natCast_eq_natCast_iff' r 1 515761).mp h
  exact hr1 (by simpa using hmod)

/-- **Kernel-Checked Primality of `p = 515761`** (Lucas certificate `g = 37`, zero `native_decide`). -/
theorem prime_515761 : Nat.Prime 515761 := by
  let g : (ZMod 515761)ˣ := ZMod.unitOfCoprime 37 (by norm_num : Nat.Coprime 37 515761)
  have hpow : g ^ 515760 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    dsimp only [g]
    rw [ZMod.coe_unitOfCoprime, ← powModFuel_spec 515761 37 19 515760 (by norm_num)]
    have hcalc : powModFuel 515761 37 19 515760 = 1 := rfl
    rw [hcalc, Nat.cast_one]
  refine prime_of_lucas_witness (by norm_num) g hpow ?_
  intro q hq hdvd hkill
  have hval : (37 : ZMod 515761) ^ (515760 / q) = 1 := by
    have := congrArg Units.val hkill
    simpa [g, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using this
  rcases prime_dvd_515760 hq hdvd with rfl | rfl | rfl | rfl | rfl
  · exact zmod515761_pow_ne_one (fuel := 18) (k := 257880) (r := 515760)
      (by norm_num) rfl (by norm_num) hval
  · exact zmod515761_pow_ne_one (fuel := 18) (k := 171920) (r := 490137)
      (by norm_num) rfl (by norm_num) hval
  · exact zmod515761_pow_ne_one (fuel := 17) (k := 103152) (r := 471108)
      (by norm_num) rfl (by norm_num) hval
  · exact zmod515761_pow_ne_one (fuel := 17) (k := 73680) (r := 268998)
      (by norm_num) rfl (by norm_num) hval
  · exact zmod515761_pow_ne_one (fuel := 11) (k := 1680) (r := 239997)
      (by norm_num) rfl (by norm_num) hval

instance : Fact (Nat.Prime 515761) := ⟨prime_515761⟩

/-- Every integer `1 ≤ n ≤ 36` is a quadratic residue mod `515761`! -/
theorem witness_515761_all_1_to_36_qr :
    ∀ n : ℕ, 1 ≤ n → n ≤ 36 → legendreSym 515761 (n : ℤ) = 1 := by
  have h1 : legendreSym 515761 (1 : ℤ) = 1 := legendreSym.at_one 515761
  have h2 : legendreSym 515761 (2 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 189484) (by norm_num) (by norm_num)
  have h3 : legendreSym 515761 (3 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 25824) (by norm_num) (by norm_num)
  have h5 : legendreSym 515761 (5 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 9197) (by norm_num) (by norm_num)
  have h7 : legendreSym 515761 (7 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 179094) (by norm_num) (by norm_num)
  have h11 : legendreSym 515761 (11 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 161906) (by norm_num) (by norm_num)
  have h13 : legendreSym 515761 (13 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 228068) (by norm_num) (by norm_num)
  have h17 : legendreSym 515761 (17 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 119897) (by norm_num) (by norm_num)
  have h19 : legendreSym 515761 (19 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 54206) (by norm_num) (by norm_num)
  have h23 : legendreSym 515761 (23 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 164687) (by norm_num) (by norm_num)
  have h29 : legendreSym 515761 (29 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 116325) (by norm_num) (by norm_num)
  have h31 : legendreSym 515761 (31 : ℤ) = 1 :=
    legendreSym_eq_one_of_sq_nat (r := 181083) (by norm_num) (by norm_num)
  have hmul : ∀ a b : ℤ, legendreSym 515761 a = 1 → legendreSym 515761 b = 1 →
      legendreSym 515761 (a * b) = 1 := fun a b ha hb => by
    rw [legendreSym.mul, ha, hb, mul_one]
  intro n hlo hhi
  interval_cases n
  · exact h1
  · exact h2
  · exact h3
  · exact hmul 2 2 h2 h2
  · exact h5
  · exact hmul 2 3 h2 h3
  · exact h7
  · exact hmul 2 4 h2 (hmul 2 2 h2 h2)
  · exact hmul 3 3 h3 h3
  · exact hmul 2 5 h2 h5
  · exact h11
  · exact hmul 3 4 h3 (hmul 2 2 h2 h2)
  · exact h13
  · exact hmul 2 7 h2 h7
  · exact hmul 3 5 h3 h5
  · exact hmul 4 4 (hmul 2 2 h2 h2) (hmul 2 2 h2 h2)
  · exact h17
  · exact hmul 2 9 h2 (hmul 3 3 h3 h3)
  · exact h19
  · exact hmul 4 5 (hmul 2 2 h2 h2) h5
  · exact hmul 3 7 h3 h7
  · exact hmul 2 11 h2 h11
  · exact h23
  · exact hmul 3 8 h3 (hmul 2 4 h2 (hmul 2 2 h2 h2))
  · exact hmul 5 5 h5 h5
  · exact hmul 2 13 h2 h13
  · exact hmul 3 9 h3 (hmul 3 3 h3 h3)
  · exact hmul 4 7 (hmul 2 2 h2 h2) h7
  · exact h29
  · exact hmul 5 6 h5 (hmul 2 3 h2 h3)
  · exact h31
  · exact hmul 2 16 h2 (hmul 4 4 (hmul 2 2 h2 h2) (hmul 2 2 h2 h2))
  · exact hmul 3 11 h3 h11
  · exact hmul 2 17 h2 h17
  · exact hmul 5 7 h5 h7
  · exact hmul 6 6 (hmul 2 3 h2 h3) (hmul 2 3 h2 h3)

/-- **Adversarial QNR Witness on `p = 515761`:**
    `z = 357236` (the exact QNR discovered by Zero-Biquadratic `Aqnr` via `ℚ(√-1)` split `p_17`)
    and `37` (the least QNR mod `515761`) are BOTH verified QNRs via Euler's criterion! -/
theorem witness_515761_qnr_357236 :
    legendreSym 515761 357236 = -1 ∧ legendreSym 515761 37 = -1 := by
  constructor
  · refine legendreSym_eq_neg_one_of_euler (by norm_num) ?_
    change ((357236 : ℕ) : ZMod 515761) ^ 257880 = -1
    rw [← powModFuel_spec 515761 357236 18 257880 (by norm_num)]
    have hcalc : powModFuel 515761 357236 18 257880 = 515760 := rfl
    rw [hcalc]
    have hneg : ((515760 : ℕ) : ZMod 515761) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact eq_neg_of_add_eq_zero_left hneg
  · refine legendreSym_eq_neg_one_of_euler (by norm_num) ?_
    change ((37 : ℕ) : ZMod 515761) ^ 257880 = -1
    rw [← powModFuel_spec 515761 37 18 257880 (by norm_num)]
    have hcalc : powModFuel 515761 37 18 257880 = 515760 := rfl
    rw [hcalc]
    have hneg : ((515760 : ℕ) : ZMod 515761) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact eq_neg_of_add_eq_zero_left hneg

/-! ### 3. Concrete `μ_4 = ⟨i⟩` Witness at `p = 13` (`d_ℓ = -1`) -/

theorem prime_13 : Nat.Prime 13 := by norm_num

instance : Fact (Nat.Prime 13) := ⟨prime_13⟩

/-- **`μ_4 = ⟨i⟩` Witness at `p = 13`:**
    `-1` is a QR mod `13` (`5² ≡ -1 mod 13`), yet `i ≡ 5 (mod 13)` is a QNR (`(5/13) = -1`),
    certifying `[MAJOR-2]` why checking `μ_4 = ⟨i⟩` on `d_ℓ = -1` is essential! -/
theorem witness_13_mu4 :
    legendreSym 13 (-1) = 1 ∧ ((5 : ZMod 13) * 5 = -1) ∧ legendreSym 13 5 = -1 := by
  refine ⟨?_, by decide, ?_⟩
  · rw [legendreSym.eq_one_iff 13 (by decide)]
    exact ⟨(5 : ZMod 13), by decide⟩
  · exact legendreSym_eq_neg_one_of_euler (by norm_num) (by decide)

/-! ### 4. Concrete Polymorphic Biquadratic Ring `Biquad23 R` (`R[√2, √3]`) & Kuroda Unit -/

/-- The biquadratic ring `R[√2, √3]` with `R`-basis `(1, √2, √3, √6)` over any `CommRing R`. -/
@[ext]
structure Biquad23 (R : Type*) where
  a0 : R
  a1 : R
  a2 : R
  a3 : R

namespace Biquad23

variable {R : Type*} [CommRing R]

instance : Zero (Biquad23 R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Biquad23 R) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Biquad23 R) :=
  ⟨fun x y => ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩⟩
instance : Neg (Biquad23 R) :=
  ⟨fun x => ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩⟩
instance : Sub (Biquad23 R) :=
  ⟨fun x y => ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩⟩
instance : Mul (Biquad23 R) :=
  ⟨fun x y =>
    ⟨x.a0 * y.a0 + 2 * x.a1 * y.a1 + 3 * x.a2 * y.a2 + 6 * x.a3 * y.a3,
     x.a0 * y.a1 + x.a1 * y.a0 + 3 * (x.a2 * y.a3 + x.a3 * y.a2),
     x.a0 * y.a2 + x.a2 * y.a0 + 2 * (x.a1 * y.a3 + x.a3 * y.a1),
     x.a0 * y.a3 + x.a3 * y.a0 + x.a1 * y.a2 + x.a2 * y.a1⟩⟩

@[simp] theorem zero_a0 : (0 : Biquad23 R).a0 = 0 := rfl
@[simp] theorem zero_a1 : (0 : Biquad23 R).a1 = 0 := rfl
@[simp] theorem zero_a2 : (0 : Biquad23 R).a2 = 0 := rfl
@[simp] theorem zero_a3 : (0 : Biquad23 R).a3 = 0 := rfl
@[simp] theorem one_a0 : (1 : Biquad23 R).a0 = 1 := rfl
@[simp] theorem one_a1 : (1 : Biquad23 R).a1 = 0 := rfl
@[simp] theorem one_a2 : (1 : Biquad23 R).a2 = 0 := rfl
@[simp] theorem one_a3 : (1 : Biquad23 R).a3 = 0 := rfl
@[simp] theorem add_a0 (x y : Biquad23 R) : (x + y).a0 = x.a0 + y.a0 := rfl
@[simp] theorem add_a1 (x y : Biquad23 R) : (x + y).a1 = x.a1 + y.a1 := rfl
@[simp] theorem add_a2 (x y : Biquad23 R) : (x + y).a2 = x.a2 + y.a2 := rfl
@[simp] theorem add_a3 (x y : Biquad23 R) : (x + y).a3 = x.a3 + y.a3 := rfl
@[simp] theorem neg_a0 (x : Biquad23 R) : (-x).a0 = -x.a0 := rfl
@[simp] theorem neg_a1 (x : Biquad23 R) : (-x).a1 = -x.a1 := rfl
@[simp] theorem neg_a2 (x : Biquad23 R) : (-x).a2 = -x.a2 := rfl
@[simp] theorem neg_a3 (x : Biquad23 R) : (-x).a3 = -x.a3 := rfl
@[simp] theorem sub_a0 (x y : Biquad23 R) : (x - y).a0 = x.a0 - y.a0 := rfl
@[simp] theorem sub_a1 (x y : Biquad23 R) : (x - y).a1 = x.a1 - y.a1 := rfl
@[simp] theorem sub_a2 (x y : Biquad23 R) : (x - y).a2 = x.a2 - y.a2 := rfl
@[simp] theorem sub_a3 (x y : Biquad23 R) : (x - y).a3 = x.a3 - y.a3 := rfl
@[simp] theorem mul_a0 (x y : Biquad23 R) :
    (x * y).a0 = x.a0 * y.a0 + 2 * x.a1 * y.a1 + 3 * x.a2 * y.a2 + 6 * x.a3 * y.a3 := rfl
@[simp] theorem mul_a1 (x y : Biquad23 R) :
    (x * y).a1 = x.a0 * y.a1 + x.a1 * y.a0 + 3 * (x.a2 * y.a3 + x.a3 * y.a2) := rfl
@[simp] theorem mul_a2 (x y : Biquad23 R) :
    (x * y).a2 = x.a0 * y.a2 + x.a2 * y.a0 + 2 * (x.a1 * y.a3 + x.a3 * y.a1) := rfl
@[simp] theorem mul_a3 (x y : Biquad23 R) :
    (x * y).a3 = x.a0 * y.a3 + x.a3 * y.a0 + x.a1 * y.a2 + x.a2 * y.a1 := rfl

instance : CommRing (Biquad23 R) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring

/-- Galois automorphism `s1` fixing `√2` and negating `√3, √6`. -/
def gal1 : Biquad23 R ≃+* Biquad23 R where
  toFun x := ⟨x.a0, x.a1, -x.a2, -x.a3⟩
  invFun x := ⟨x.a0, x.a1, -x.a2, -x.a3⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_add' x y := by ext <;> simp <;> ring

/-- Galois automorphism `s2` fixing `√3` and negating `√2, √6`. -/
def gal2 : Biquad23 R ≃+* Biquad23 R where
  toFun x := ⟨x.a0, -x.a1, x.a2, -x.a3⟩
  invFun x := ⟨x.a0, -x.a1, x.a2, -x.a3⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_add' x y := by ext <;> simp <;> ring

/-- Galois automorphism `s3` fixing `√6` and negating `√2, √3`. -/
def gal3 : Biquad23 R ≃+* Biquad23 R where
  toFun x := ⟨x.a0, -x.a1, -x.a2, x.a3⟩
  invFun x := ⟨x.a0, -x.a1, -x.a2, x.a3⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_add' x y := by ext <;> simp <;> ring

/-- Concrete Klein four-group `V_4` action on `Biquad23 R`. -/
def v4Action : V4Action (Biquad23 R) where
  s1 := gal1
  s2 := gal2
  s3 := gal3
  s1_invol x := by ext <;> simp [gal1]
  s2_invol x := by ext <;> simp [gal2]
  s3_eq x := by ext <;> simp [gal1, gal2, gal3]
  comm_12 x := by ext <;> simp [gal1, gal2]

end Biquad23

/-- Kuroda index-2 unit `u = (√2 + √6) / 2` in `ℚ[√2, √3]`. -/
def kurodaUnitQ : Biquad23 ℚ := ⟨0, 1 / 2, 0, 1 / 2⟩

/-- Fundamental unit `ε_3 = 2 + √3` of `ℚ(√3)` inside `ℚ[√2, √3]`. -/
def eps3Q : Biquad23 ℚ := ⟨2, 0, 1, 0⟩

/-- Negative-norm element `β = 1 + √2 + √3` in `ℚ[√2, √3]` (`N_{E/ℚ}(β) = -8`). -/
def negNormBetaQ : Biquad23 ℚ := ⟨1, 1, 1, 0⟩

/-- **Concrete `V_4` Norm-2 Collapse Witness on `ℚ[√2, √3]`:**
    1. Kuroda index-2 unit `u = (√2 + √6)/2`: `u² = ε_3 = 2 + √3`, `N_1(u) = -1`,
       `N_2(u) = -ε_3`, `N_3(u) = 1`, `N_Q(u) = 1`, satisfying `v4_norm2_collapse`.
    2. Negative-norm element `β = 1 + √2 + √3`: `N_Q(β) = -8`, satisfying `v4_norm2_collapse`. -/
theorem witness_biquad23_kuroda_and_negnorm :
    kurodaUnitQ ^ 2 = eps3Q ∧
    Biquad23.v4Action.norm1 kurodaUnitQ = -1 ∧
    Biquad23.v4Action.norm2 kurodaUnitQ = -eps3Q ∧
    Biquad23.v4Action.norm3 kurodaUnitQ = 1 ∧
    Biquad23.v4Action.normQ kurodaUnitQ = 1 ∧
    Biquad23.v4Action.norm1 kurodaUnitQ * Biquad23.v4Action.norm2 kurodaUnitQ *
      Biquad23.v4Action.norm3 kurodaUnitQ =
      kurodaUnitQ ^ 2 * Biquad23.v4Action.normQ kurodaUnitQ ∧
    Biquad23.v4Action.normQ negNormBetaQ = ⟨-8, 0, 0, 0⟩ ∧
    Biquad23.v4Action.norm1 negNormBetaQ * Biquad23.v4Action.norm2 negNormBetaQ *
      Biquad23.v4Action.norm3 negNormBetaQ =
      negNormBetaQ ^ 2 * Biquad23.v4Action.normQ negNormBetaQ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Biquad23.v4Action.v4_norm2_collapse kurodaUnitQ, ?_,
    Biquad23.v4Action.v4_norm2_collapse negNormBetaQ⟩
  · ext <;> simp [kurodaUnitQ, eps3Q, sq] <;> norm_num
  · ext <;> simp [Biquad23.v4Action, V4Action.norm1, Biquad23.gal1, kurodaUnitQ]
    norm_num
  · ext <;> simp [Biquad23.v4Action, V4Action.norm2, Biquad23.gal2, kurodaUnitQ, eps3Q] <;> norm_num
  · ext <;> simp [Biquad23.v4Action, V4Action.norm3, Biquad23.gal3, kurodaUnitQ]
    norm_num
  · ext <;> simp [Biquad23.v4Action, V4Action.normQ, Biquad23.gal1, Biquad23.gal2,
      Biquad23.gal3, kurodaUnitQ]
    norm_num
  · ext <;> simp [Biquad23.v4Action, V4Action.normQ, Biquad23.gal1, Biquad23.gal2,
      Biquad23.gal3, negNormBetaQ] <;> norm_num

theorem prime_73 : Nat.Prime 73 := by norm_num
instance : Fact (Nat.Prime 73) := ⟨prime_73⟩

/-- Ring homomorphism `φ_73 : Biquad23 (ZMod 73) →+* ZMod 73` (`√2 ↦ 32, √3 ↦ 21, √6 ↦ 15`). -/
def phi73 : Biquad23 (ZMod 73) →+* ZMod 73 where
  toFun x := x.a0 + 32 * x.a1 + 21 * x.a2 + 15 * x.a3
  map_one' := by decide
  map_mul' x y := by
    simp only [Biquad23.mul_a0, Biquad23.mul_a1, Biquad23.mul_a2, Biquad23.mul_a3]
    have h2 : (32 : ZMod 73) * 32 = 2 := by decide
    have h3 : (21 : ZMod 73) * 21 = 3 := by decide
    have h6 : (15 : ZMod 73) * 15 = 6 := by decide
    have h23 : (32 : ZMod 73) * 21 = 15 := by decide
    have h26 : (32 : ZMod 73) * 15 = 42 := by decide
    have h36 : (21 : ZMod 73) * 15 = 96 := by decide
    linear_combination
      -(x.a1 * y.a1) * h2 - (x.a2 * y.a2) * h3 - (x.a3 * y.a3) * h6
      - (x.a1 * y.a2 + x.a2 * y.a1) * h23
      - (x.a1 * y.a3 + x.a3 * y.a1) * h26
      - (x.a2 * y.a3 + x.a3 * y.a2) * h36
  map_zero' := by decide
  map_add' x y := by
    simp only [Biquad23.add_a0, Biquad23.add_a1, Biquad23.add_a2, Biquad23.add_a3]
    ring

/-- Quadratic character `QuadCharOn (Biquad23 (ZMod 73))` via `legendreSym 73 ∘ φ_73`. -/
def quadChar73 : QuadCharOn (Biquad23 (ZMod 73)) where
  chi x := quadraticChar (ZMod 73) (phi73 x)
  map_mul x y := by rw [map_mul, map_mul]
  map_one := by rw [map_one, map_one]
  sq_eq_one_of_ne x hx := by
    rcases quadraticChar_isQuadratic (ZMod 73) (phi73 x) with h0 | h1 | hm1
    · exact absurd h0 hx
    · rw [h1]; norm_num
    · rw [hm1]; norm_num

/-- **Kuroda Index-2 Unit Immunity Witness at `p = 73`:**
    For `u = (√2 + √6)/2 ∈ Biquad23 (ZMod 73)` (`37 = 2⁻¹ mod 73`):
    `χ(φ_73(u)) = -1` (QNR!) AND `χ(φ_73(ε_3)) = +1` (QR!), YET `lambdaE_principal_eq_one`
    certifies `λ_E(u) = +1` — proving biquadratic unit checks are 100% unnecessary! -/
theorem witness_kuroda_immunity_mod73 :
    let u : Biquad23 (ZMod 73) := ⟨0, 37, 0, 37⟩
    let eps3 : Biquad23 (ZMod 73) := ⟨2, 0, 1, 0⟩
    quadChar73.chi u = -1 ∧
    quadChar73.chi eps3 = 1 ∧
    quadChar73.chi 1 * quadChar73.chi (Biquad23.v4Action.norm1 u) *
      quadChar73.chi (Biquad23.v4Action.norm2 u) *
      quadChar73.chi (Biquad23.v4Action.norm3 u) = 1 := by
  intro u eps3
  have hphi_u : phi73 u = (60 : ZMod 73) := by decide
  have hphi_eps3 : phi73 eps3 = (23 : ZMod 73) := by decide
  have hchi_u : quadChar73.chi u = -1 := by
    change quadraticChar (ZMod 73) (phi73 u) = -1
    rw [hphi_u]
    exact legendreSym_eq_neg_one_of_euler (p := 73) (a := 60) (by norm_num) (by decide)
  have hchi_eps3 : quadChar73.chi eps3 = 1 := by
    change quadraticChar (ZMod 73) (phi73 eps3) = 1
    rw [hphi_eps3]
    exact legendreSym_eq_one_of_sq_nat (p := 73) (a := 23) (r := 60) (by norm_num) (by norm_num)
  have hchi_neg1 : quadChar73.chi (-1) = 1 := by
    change quadraticChar (ZMod 73) (phi73 (-1)) = 1
    rw [map_neg, map_one]
    have hsq : (-1 : ZMod 73) = (27 : ZMod 73) * 27 := by decide
    have hleg : legendreSym 73 (-1) = 1 := by
      rw [legendreSym.eq_one_iff 73 (by decide)]
      exact ⟨27, hsq⟩
    simpa [legendreSym] using hleg
  have hnormQ : Biquad23.v4Action.normQ u = 1 * 1 := by
    ext <;> decide
  refine ⟨hchi_u, hchi_eps3, ?_⟩
  exact lambdaE_principal_eq_one Biquad23.v4Action quadChar73 hchi_neg1 u 1 1
    (Or.inl rfl) hnormQ (by rw [hchi_u]; norm_num) (by rw [quadChar73.map_one]; norm_num)

/-! ### 5. `#print axioms` Audit on Every Headline Theorem Across All 6 Pillars -/

-- Pillar 1: Walsh-Hadamard Positivity & Bochner PSD (Odd `r` 4-term & `r = 2` 8-term BONUS-4A-4)
#print axioms Paper4Det.walsh_orthogonality
#print axioms Paper4Det.walsh_inversion
#print axioms Paper4Det.walsh_parseval
#print axioms Paper4Det.bochner_quadForm_eq
#print axioms Paper4Det.bochner_posSemidef_of_nonneg_wh
#print axioms Paper4Det.bochner_ones_lower_bound
#print axioms Paper4Det.bOdd_eq_four_term_wh
#print axioms Paper4Det.walshTransform_bOdd_nonneg
#print axioms Paper4Det.walshTransform_bOdd_zero_ge_one
#print axioms Paper4Det.odd_prime_wh_positivity
#print axioms Paper4Det.bTwo_eq_eight_term_wh
#print axioms Paper4Det.walshTransform_bTwo_nonneg
#print axioms Paper4Det.walshTransform_bTwo_zero_ge_one
#print axioms Paper4Det.prime_two_wh_positivity

-- Pillar 2: Zero-Biquadratic Norm-2 Collapse, Principal Triviality & `V_4`-Invariance
#print axioms Paper4Det.V4Action.v4_norm2_collapse
#print axioms Paper4Det.lambdaE_principal_sign_law
#print axioms Paper4Det.lambdaE_principal_eq_one
#print axioms Paper4Det.BiquadIdealSystem.lambdaE_v4_invariant
#print axioms Paper4Det.BiquadIdealSystem.unramified_deg2_trivial

-- Pillar 3: Weight-≤2 Hyperplane Basis & Telescoping Weight Induction + Basis Propagation
#print axioms Paper4Det.hyperplane_w2_expansion
#print axioms Paper4Det.hyperplane_w2_generators_mem
#print axioms Paper4Det.telescoping_vanishing_on_W
#print axioms Paper4Det.telescoping_zero_cocycle_on_W
#print axioms Paper4Det.telescoping_complete_additivity

-- Pillar 4: Combinatorial Stars-and-Bars / Bonferroni Shells & Saddle-Point Optima
#print axioms Paper4Det.card_weakCompositions
#print axioms Paper4Det.choose_mul_factorial_ge_pow
#print axioms Paper4Det.choose_real_lower_bound
#print axioms Paper4Det.bonferroni_shell_tail_le_exp
#print axioms Paper4Det.saddle_opt_general
#print axioms Paper4Det.tier4A_I_saddle_opt
#print axioms Paper4Det.tier4A_BHM_saddle_opt
#print axioms Paper4Det.alpha_half_conservation_opt

-- Pillar 5: Exact Rational LP Feasibility, 4-Constraint Dual Sharpness, Tier 5A/5B/7 & Macro/Contraction Duals
#print axioms Paper4Det.tier5_primal_feasible
#print axioms Paper4Det.tier5_dual_identity
#print axioms Paper4Det.tier5_dual_optimality
#print axioms Paper4Det.tier6_grh_contour_shift_feasible
#print axioms Paper4Det.tier5B_conservative_feasible
#print axioms Paper4Det.tier5B_sharpK5_feasible
#print axioms Paper4Det.tier5A_verbatim_LP_feasible
#print axioms Paper4Det.tier7_repaired_Q_certificate
#print axioms Paper4Det.tier7_optimal_4000_over_3
#print axioms Paper4Det.tier7_optimal_attained
#print axioms Paper4Det.macro_theta_bv_dual_identities
#print axioms Paper4Det.macro_theta_two_thirds_dual_bv
#print axioms Paper4Det.macro_theta_two_thirds_dual_grh
#print axioms Paper4Det.contracted_search_dual_kidx
#print axioms Paper4Det.contracted_search_kidx_sharp

-- Pillar 6: Concrete Kernel-Checked Non-Vacuity Witnesses
#print axioms Paper4Det.prime_of_lucas_witness
#print axioms Paper4Det.prime_515761
#print axioms Paper4Det.witness_515761_all_1_to_36_qr
#print axioms Paper4Det.witness_515761_qnr_357236
#print axioms Paper4Det.witness_13_mu4
#print axioms Paper4Det.witness_biquad23_kuroda_and_negnorm
#print axioms Paper4Det.witness_kuroda_immunity_mod73

end Paper4Det
