/-
  WorstCaseL13/WeilLegendreSplit.lean
  ====================================================================
  Pillar 5 of Construction W1-B (Audit 4 Core):
  Exact Weil Quadratic Character Sum over `𝔽_p` & 4-Legendre-Class Variance Bound.

    1. Exact Elementary Weil Linear-Pair Identity (`weil_linear_pair_sum_zmod`,
       `weil_linear_pair_sum`): for every odd prime `p` and `a₁, b₁, a₂, b₂ ∈ ℤ`
       with `p ∤ b₁`, `p ∤ b₂`, and `p ∤ (a₁ * b₂ - a₂ * b₁)`:
         `∑ x : ZMod p, legendreSym p (a₁ - b₁ * x.val) * legendreSym p (a₂ - b₂ * x.val)
            = -legendreSym p (b₁ * b₂)`.
    2. Exact units-restricted single & pair character sum bounds over `(ZMod p)ˣ`:
         `∑ x : (ZMod p)ˣ, χ(a - b x) = -χ(a)`,
         `|∑ x : (ZMod p)ˣ, χ(a₁ - b₁ x) * χ(a₂ - b₂ x)| ≤ 2`.
    3. Exact CRT Factorization & 4-Legendre-Class Variance Bound over `m ∈ (ZMod (p * q))ˣ`:
       For distinct odd primes `p ≠ q`, any finite set `s` of pairs `(a, b) ∈ ℤ × ℤ`
       whose elements satisfy `p ∤ b`, `q ∤ b` and whose distinct pairs satisfy
       `p ∤ (a₁ b₂ - a₂ b₁)` and `q ∤ (a₁ b₂ - a₂ b₁)`, and any target sign class
       `(sp, sq) ∈ {1, -1}²`:
         - The character-smoothed 4-class count `Ñ_{sp, sq}(m)` satisfies:
             `(1 / ((p - 1)(q - 1))) ∑_{m ∈ (ZMod (p*q))ˣ} (Ñ_{sp, sq}(m) - |s|/4)²
                ≤ (3/16) * (3 |s| + 2 |s|² / (p - 1) + 2 |s|² / (q - 1)
                            + 4 |s|² / ((p - 1)(q - 1)))`,
         - Pointwise for EVERY `m ∈ (ZMod (p * q))ˣ`, the true 4-class count `N_{sp, sq}(m)`
           differs from `Ñ_{sp, sq}(m)` by at most `1`:
             `0 ≤ Ñ_{sp, sq}(m) - N_{sp, sq}(m) ≤ 1`,
         - Consequently, the true 4-class fraction `N_{sp, sq}(m) / |s|` concentrates
           around `1/4` with explicit `O(1/|s| + 1/(p-1) + 1/(q-1))` mean-squared error!
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace WorstCaseL13

/-! ### 1. Exact Elementary Weil Quadratic Character Sum over `𝔽_p` -/

/-- Helper: `quadraticChar (ZMod p)` has zero sum over `ZMod p` for every odd prime `p`. -/
theorem quadraticChar_sum_eq_zero {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) :
    ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp_odd
  exact quadraticChar_sum_zero hchar

/-- Helper: for any nonzero `u : ZMod p`, `quadraticChar (ZMod p) u⁻¹ = quadraticChar (ZMod p) u`. -/
theorem quadraticChar_inv_eq {p : ℕ} [Fact p.Prime] (u : ZMod p) :
    quadraticChar (ZMod p) u⁻¹ = quadraticChar (ZMod p) u := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hmul : quadraticChar (ZMod p) u * quadraticChar (ZMod p) u⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hu, map_one]
    have hsq : quadraticChar (ZMod p) u * quadraticChar (ZMod p) u = 1 := by
      have h := quadraticChar_sq_one hu
      simpa [sq] using h
    have hne : quadraticChar (ZMod p) u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsq; norm_num at hsq
    exact mul_left_cancel₀ hne (hmul.trans hsq.symm)

/-- **Exact Weil Quadratic Character Sum Identity over `ZMod p`:**
    For every odd prime `p` and `a₁, b₁, a₂, b₂ : ZMod p` with `b₁ ≠ 0`, `b₂ ≠ 0`,
    and `a₁ * b₂ - a₂ * b₁ ≠ 0`:
      `∑ x : ZMod p, χ(a₁ - b₁ * x) * χ(a₂ - b₂ * x) = -χ(b₁ * b₂)`. -/
theorem weil_linear_pair_sum_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (a₁ b₁ a₂ b₂ : ZMod p)
    (hb₁ : b₁ ≠ 0) (_hb₂ : b₂ ≠ 0) (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (a₁ - b₁ * x) *
      quadraticChar (ZMod p) (a₂ - b₂ * x) =
      -quadraticChar (ZMod p) (b₁ * b₂) := by
  set χ := quadraticChar (ZMod p)
  set Δ : ZMod p := a₁ * b₂ - a₂ * b₁
  -- Step 1: Change of variable `u = a₁ - b₁ * x` (bijection on `ZMod p`)
  let e₁ : ZMod p ≃ ZMod p :=
    { toFun := fun x => a₁ - b₁ * x
      invFun := fun u => b₁⁻¹ * (a₁ - u)
      left_inv := fun x => by field_simp [hb₁]; ring
      right_inv := fun u => by field_simp [hb₁]; ring }
  have hstep1 :
      ∑ x : ZMod p, χ (a₁ - b₁ * x) * χ (a₂ - b₂ * x) =
        ∑ u : ZMod p, χ u * χ (b₁⁻¹ * (b₂ * u - Δ)) := by
    rw [← Equiv.sum_comp e₁.symm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : a₁ - b₁ * e₁.symm u = u := e₁.apply_symm_apply u
    have h2 : a₂ - b₂ * e₁.symm u = b₁⁻¹ * (b₂ * u - Δ) := by
      simp only [e₁, Equiv.coe_fn_symm_mk, Δ]
      field_simp [hb₁]
      ring
    rw [h1, h2]
  rw [hstep1]
  -- Step 2: Drop the `u = 0` term (`χ 0 = 0`) and absorb `χ u = χ u⁻¹`
  have hstep2 :
      ∑ u : ZMod p, χ u * χ (b₁⁻¹ * (b₂ * u - Δ)) =
        ∑ u ∈ Finset.univ.erase (0 : ZMod p), χ (b₁⁻¹ * b₂ - b₁⁻¹ * Δ * u⁻¹) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : χ 0 = 0 := MulChar.map_zero χ
    rw [h0, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu).1
    rw [← quadraticChar_inv_eq u, ← map_mul]
    congr 1
    field_simp [hu_ne, hb₁]
  rw [hstep2]
  -- Step 3: Bijection `u ↦ b₁⁻¹ * b₂ - b₁⁻¹ * Δ * u⁻¹` from `ZMod p \ {0}` onto `ZMod p \ {b₁⁻¹ * b₂}`
  have hcoeff_ne : b₁⁻¹ * Δ ≠ 0 := mul_ne_zero (inv_ne_zero hb₁) hΔ
  have hstep3 :
      ∑ u ∈ Finset.univ.erase (0 : ZMod p), χ (b₁⁻¹ * b₂ - b₁⁻¹ * Δ * u⁻¹) =
        ∑ v ∈ Finset.univ.erase (b₁⁻¹ * b₂), χ v := by
    refine Finset.sum_bij (fun u _ => b₁⁻¹ * b₂ - b₁⁻¹ * Δ * u⁻¹) ?_ ?_ ?_ ?_
    · intro u hu
      have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu).1
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h0 : b₁⁻¹ * Δ * u⁻¹ = 0 := by linear_combination -(heq)
      exact mul_ne_zero hcoeff_ne (inv_ne_zero hu_ne) h0
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : b₁⁻¹ * Δ * u₁⁻¹ = b₁⁻¹ * Δ * u₂⁻¹ := by linear_combination -heq
      have h2 : u₁⁻¹ = u₂⁻¹ := mul_left_cancel₀ hcoeff_ne h1
      exact inv_injective h2
    · intro v hv
      have hv_ne : v ≠ b₁⁻¹ * b₂ := (Finset.mem_erase.mp hv).1
      have hdiff_ne : b₁⁻¹ * b₂ - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv_ne)
      refine ⟨(b₁⁻¹ * Δ) * (b₁⁻¹ * b₂ - v)⁻¹, ?_, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨mul_ne_zero hcoeff_ne (inv_ne_zero hdiff_ne), Finset.mem_univ _⟩
      · field_simp [hcoeff_ne, hdiff_ne]
        ring
    · intro u _; rfl
  rw [hstep3]
  -- Step 4: Complete the sum over `ZMod p` and use `∑ v, χ v = 0` and `χ(b₁⁻¹ * b₂) = χ(b₁ * b₂)`
  have htot := Finset.add_sum_erase Finset.univ (fun v : ZMod p => χ v)
    (Finset.mem_univ (b₁⁻¹ * b₂))
  rw [quadraticChar_sum_eq_zero hp_odd] at htot
  have hsum_eq : ∑ v ∈ Finset.univ.erase (b₁⁻¹ * b₂), χ v = -χ (b₁⁻¹ * b₂) := by
    linarith
  rw [hsum_eq, map_mul, quadraticChar_inv_eq b₁, ← map_mul]

/-- **Exact Weil Quadratic Character Sum Identity in `legendreSym` form:**
    For every odd prime `p` and integers `a₁, b₁, a₂, b₂ : ℤ` with
    `p ∤ b₁`, `p ∤ b₂`, and `p ∤ (a₁ * b₂ - a₂ * b₁)`:
      `∑ x : ZMod p, legendreSym p (a₁ - b₁ * x.val) * legendreSym p (a₂ - b₂ * x.val)
        = -legendreSym p (b₁ * b₂)`. -/
theorem weil_linear_pair_sum {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (a₁ b₁ a₂ b₂ : ℤ)
    (hb₁ : ¬ (p : ℤ) ∣ b₁) (hb₂ : ¬ (p : ℤ) ∣ b₂)
    (hΔ : ¬ (p : ℤ) ∣ (a₁ * b₂ - a₂ * b₁)) :
    ∑ x : ZMod p, legendreSym p (a₁ - b₁ * (x.val : ℤ)) *
      legendreSym p (a₂ - b₂ * (x.val : ℤ)) =
      -legendreSym p (b₁ * b₂) := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hb₁' : (b₁ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hb₂' : (b₂ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hΔ' : (a₁ : ZMod p) * (b₂ : ZMod p) - (a₂ : ZMod p) * (b₁ : ZMod p) ≠ 0 := by
    have hcast : ((a₁ * b₂ - a₂ * b₁ : ℤ) : ZMod p) =
        (a₁ : ZMod p) * (b₂ : ZMod p) - (a₂ : ZMod p) * (b₁ : ZMod p) := by push_cast; rfl
    rw [← hcast]
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := weil_linear_pair_sum_zmod hp_odd (a₁ : ZMod p) (b₁ : ZMod p)
    (a₂ : ZMod p) (b₂ : ZMod p) hb₁' hb₂' hΔ'
  simpa [legendreSym, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using h

/-! ### 2. Units-Restricted Character Sums over `(ZMod p)ˣ` -/

/-- Exact pair sum over `(ZMod p)ˣ`: subtracting the `x = 0` term from `weil_linear_pair_sum_zmod`
    gives `∑ x : (ZMod p)ˣ, χ(a₁ - b₁ x) χ(a₂ - b₂ x) = -χ(b₁ b₂) - χ(a₁ a₂)`. -/
theorem weil_units_pair_sum_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (a₁ b₁ a₂ b₂ : ZMod p)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    ∑ x : (ZMod p)ˣ, quadraticChar (ZMod p) (a₁ - b₁ * (x : ZMod p)) *
      quadraticChar (ZMod p) (a₂ - b₂ * (x : ZMod p)) =
      -quadraticChar (ZMod p) (b₁ * b₂) - quadraticChar (ZMod p) (a₁ * a₂) := by
  have hfull := weil_linear_pair_sum_zmod hp_odd a₁ b₁ a₂ b₂ hb₁ hb₂ hΔ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hfull
  have hbij :
      ∑ x : (ZMod p)ˣ, quadraticChar (ZMod p) (a₁ - b₁ * (x : ZMod p)) *
        quadraticChar (ZMod p) (a₂ - b₂ * (x : ZMod p)) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) (a₁ - b₁ * x) * quadraticChar (ZMod p) (a₂ - b₂ * x) := by
    refine Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p)) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h; exact Units.ext h
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have h0 : quadraticChar (ZMod p) (a₁ - b₁ * 0) * quadraticChar (ZMod p) (a₂ - b₂ * 0) =
      quadraticChar (ZMod p) (a₁ * a₂) := by
    simp [map_mul]
  linarith

/-- Absolute bound `|∑ x : (ZMod p)ˣ, χ(a₁ - b₁ x) χ(a₂ - b₂ x)| ≤ 2`. -/
theorem abs_weil_units_pair_sum_le_two {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (a₁ b₁ a₂ b₂ : ZMod p)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    |((∑ x : (ZMod p)ˣ, quadraticChar (ZMod p) (a₁ - b₁ * (x : ZMod p)) *
        quadraticChar (ZMod p) (a₂ - b₂ * (x : ZMod p)) : ℤ) : ℝ)| ≤ 2 := by
  rw [weil_units_pair_sum_zmod hp_odd a₁ b₁ a₂ b₂ hb₁ hb₂ hΔ]
  have h1 : |(quadraticChar (ZMod p) (b₁ * b₂) : ℝ)| ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) (b₁ * b₂) with h | h | h <;> simp [h]
  have h2 : |(quadraticChar (ZMod p) (a₁ * a₂) : ℝ)| ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) (a₁ * a₂) with h | h | h <;> simp [h]
  push_cast
  have htri := abs_sub (-(quadraticChar (ZMod p) (b₁ * b₂) : ℝ))
    (quadraticChar (ZMod p) (a₁ * a₂) : ℝ)
  rw [abs_neg] at htri
  linarith

/-- Diagonal sum bound over `(ZMod p)ˣ`: `∑ x : (ZMod p)ˣ, χ(a - b x)² ≤ p - 1`. -/
theorem diag_units_sum_le {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    ((∑ x : (ZMod p)ˣ, quadraticChar (ZMod p) (a - b * (x : ZMod p)) *
        quadraticChar (ZMod p) (a - b * (x : ZMod p)) : ℤ) : ℝ) ≤ (p - 1 : ℝ) := by
  have hp : Nat.Prime p := Fact.out
  have hcard : (Fintype.card (ZMod p)ˣ : ℝ) = (p - 1 : ℝ) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [← hcard]
  push_cast
  calc
    ∑ x : (ZMod p)ˣ, ((quadraticChar (ZMod p) (a - b * (x : ZMod p)) : ℝ) *
        (quadraticChar (ZMod p) (a - b * (x : ZMod p)) : ℝ))
        ≤ ∑ _x : (ZMod p)ˣ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rcases quadraticChar_isQuadratic (ZMod p) (a - b * (x : ZMod p)) with h | h | h <;>
            simp [h]
    _ = (Fintype.card (ZMod p)ˣ : ℝ) := by simp

/-! ### 3. CRT Factorization & Exact 4-Legendre-Class Variance Bound over `(ZMod (p * q))ˣ` -/

/-- Explicit CRT unit isomorphism `(ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ` for distinct primes `p ≠ q`. -/
def crtUnitsEquiv {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hpq)).toMulEquiv).trans
    MulEquiv.prodUnits

/-- Single-prime second moment bound over `x : (ZMod p)ˣ`:
    for `S_p(x) = ∑ i ∈ s, χ_p(a_i - b_i x)`:
      `(1 / (p - 1)) ∑_{x ∈ (ZMod p)ˣ} S_p(x)² ≤ |s| + 2 |s|² / (p - 1)`. -/
theorem single_prime_char_sum_second_moment {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (s : Finset (ℤ × ℤ))
    (hb : ∀ ab ∈ s, ¬ (p : ℤ) ∣ ab.2)
    (hΔ : ∀ ab₁ ∈ s, ∀ ab₂ ∈ s, ab₁ ≠ ab₂ → ¬ (p : ℤ) ∣ (ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2)) :
    (∑ x : (ZMod p)ˣ,
      (∑ ab ∈ s, (quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * (x : ZMod p)) : ℝ)) ^ 2) /
      ((p : ℝ) - 1) ≤
      (s.card : ℝ) + 2 * (s.card : ℝ) ^ 2 / ((p : ℝ) - 1) := by
  have hp : Nat.Prime p := Fact.out
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
    linarith
  -- Expand square and exchange order of summation
  have hexp :
      ∑ x : (ZMod p)ˣ,
        (∑ ab ∈ s, (quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * (x : ZMod p)) : ℝ)) ^ 2 =
      ∑ ab₁ ∈ s, ∑ ab₂ ∈ s,
        ((∑ x : (ZMod p)ˣ,
          quadraticChar (ZMod p) ((ab₁.1 : ZMod p) - (ab₁.2 : ZMod p) * (x : ZMod p)) *
          quadraticChar (ZMod p) ((ab₂.1 : ZMod p) - (ab₂.2 : ZMod p) * (x : ZMod p)) : ℤ) : ℝ) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab₂ _ => by push_cast; rfl
  rw [hexp, div_le_iff₀ hp1_pos]
  have hsum_le :
      ∑ ab₁ ∈ s, ∑ ab₂ ∈ s,
        ((∑ x : (ZMod p)ˣ,
          quadraticChar (ZMod p) ((ab₁.1 : ZMod p) - (ab₁.2 : ZMod p) * (x : ZMod p)) *
          quadraticChar (ZMod p) ((ab₂.1 : ZMod p) - (ab₂.2 : ZMod p) * (x : ZMod p)) : ℤ) : ℝ) ≤
      ∑ ab₁ ∈ s, ∑ ab₂ ∈ s, (if ab₁ = ab₂ then ((p : ℝ) - 1) else (2 : ℝ)) := by
    refine Finset.sum_le_sum fun ab₁ h₁ => Finset.sum_le_sum fun ab₂ h₂ => ?_
    by_cases heq : ab₁ = ab₂
    · subst heq
      simp only [↓reduceIte]
      exact diag_units_sum_le (ab₁.1 : ZMod p) (ab₁.2 : ZMod p)
    · simp only [heq, ↓reduceIte]
      have hb₁' : (ab₁.2 : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hb ab₁ h₁
      have hb₂' : (ab₂.2 : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hb ab₂ h₂
      have hΔ' : (ab₁.1 : ZMod p) * (ab₂.2 : ZMod p) - (ab₂.1 : ZMod p) * (ab₁.2 : ZMod p) ≠ 0 := by
        have hcast : ((ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2 : ℤ) : ZMod p) =
            (ab₁.1 : ZMod p) * (ab₂.2 : ZMod p) - (ab₂.1 : ZMod p) * (ab₁.2 : ZMod p) := by
          push_cast; rfl
        rw [← hcast]
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hΔ ab₁ h₁ ab₂ h₂ heq
      exact le_trans (le_abs_self _) (abs_weil_units_pair_sum_le_two hp_odd _ _ _ _ hb₁' hb₂' hΔ')
  have hrhs :
      ∑ ab₁ ∈ s, ∑ ab₂ ∈ s, (if ab₁ = ab₂ then ((p : ℝ) - 1) else (2 : ℝ)) ≤
        ((s.card : ℝ) + 2 * (s.card : ℝ) ^ 2 / ((p : ℝ) - 1)) * ((p : ℝ) - 1) := by
    have h1 : ∀ ab₁ ∈ s, ∑ ab₂ ∈ s, (if ab₁ = ab₂ then ((p : ℝ) - 1) else (2 : ℝ)) ≤
        ((p : ℝ) - 1) + 2 * (s.card : ℝ) := by
      intro ab₁ h₁
      calc ∑ ab₂ ∈ s, (if ab₁ = ab₂ then ((p : ℝ) - 1) else (2 : ℝ))
          ≤ ∑ ab₂ ∈ s, ((if ab₁ = ab₂ then ((p : ℝ) - 1) else 0) + 2) := by
            refine Finset.sum_le_sum fun ab₂ _ => ?_
            split_ifs <;> linarith
        _ = (∑ ab₂ ∈ s, if ab₁ = ab₂ then ((p : ℝ) - 1) else 0) + ∑ _ab₂ ∈ s, (2 : ℝ) :=
            Finset.sum_add_distrib
        _ = ((p : ℝ) - 1) + 2 * (s.card : ℝ) := by
            rw [Finset.sum_ite_eq s ab₁]
            simp [h₁, mul_comm]
    calc ∑ ab₁ ∈ s, ∑ ab₂ ∈ s, (if ab₁ = ab₂ then ((p : ℝ) - 1) else (2 : ℝ))
        ≤ ∑ _ab₁ ∈ s, (((p : ℝ) - 1) + 2 * (s.card : ℝ)) :=
          Finset.sum_le_sum fun ab₁ h₁ => h1 ab₁ h₁
      _ = (s.card : ℝ) * (((p : ℝ) - 1) + 2 * (s.card : ℝ)) := by simp; ring
      _ = ((s.card : ℝ) + 2 * (s.card : ℝ) ^ 2 / ((p : ℝ) - 1)) * ((p : ℝ) - 1) := by
          field_simp [hp1_pos.ne']
  exact le_trans hsum_le hrhs

/-- Cross-prime second moment bound over `(x, y) ∈ (ZMod p)ˣ × (ZMod q)ˣ`:
    for `S_{pq}(x, y) = ∑ i ∈ s, χ_p(a_i - b_i x) * χ_q(a_i - b_i y)`:
      `(1 / ((p - 1)(q - 1))) ∑_{x, y} S_{pq}(x, y)² ≤ |s| + 4 |s|² / ((p - 1)(q - 1))`. -/
theorem cross_prime_char_sum_second_moment {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : p ≠ 2) (hq_odd : q ≠ 2)
    (s : Finset (ℤ × ℤ))
    (hbp : ∀ ab ∈ s, ¬ (p : ℤ) ∣ ab.2)
    (hbq : ∀ ab ∈ s, ¬ (q : ℤ) ∣ ab.2)
    (hΔp : ∀ ab₁ ∈ s, ∀ ab₂ ∈ s, ab₁ ≠ ab₂ → ¬ (p : ℤ) ∣ (ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2))
    (hΔq : ∀ ab₁ ∈ s, ∀ ab₂ ∈ s, ab₁ ≠ ab₂ → ¬ (q : ℤ) ∣ (ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2)) :
    (∑ x : (ZMod p)ˣ, ∑ y : (ZMod q)ˣ,
      (∑ ab ∈ s,
        (quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * (x : ZMod p)) : ℝ) *
        (quadraticChar (ZMod q) ((ab.1 : ZMod q) - (ab.2 : ZMod q) * (y : ZMod q)) : ℝ)) ^ 2) /
      (((p : ℝ) - 1) * ((q : ℝ) - 1)) ≤
      (s.card : ℝ) + 4 * (s.card : ℝ) ^ 2 / (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by
  have hp : Nat.Prime p := Fact.out
  have hq : Nat.Prime q := Fact.out
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le; linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq.two_le; linarith
  have hpq1_pos : (0 : ℝ) < ((p : ℝ) - 1) * ((q : ℝ) - 1) := mul_pos hp1_pos hq1_pos
  -- Factor each `(ab₁, ab₂)` inner sum over `(x, y)` into `Sp(ab₁, ab₂) * Sq(ab₁, ab₂)`
  let Sp : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun ab₁ ab₂ =>
    ((∑ x : (ZMod p)ˣ,
      quadraticChar (ZMod p) ((ab₁.1 : ZMod p) - (ab₁.2 : ZMod p) * (x : ZMod p)) *
      quadraticChar (ZMod p) ((ab₂.1 : ZMod p) - (ab₂.2 : ZMod p) * (x : ZMod p)) : ℤ) : ℝ)
  let Sq : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun ab₁ ab₂ =>
    ((∑ y : (ZMod q)ˣ,
      quadraticChar (ZMod q) ((ab₁.1 : ZMod q) - (ab₁.2 : ZMod q) * (y : ZMod q)) *
      quadraticChar (ZMod q) ((ab₂.1 : ZMod q) - (ab₂.2 : ZMod q) * (y : ZMod q)) : ℤ) : ℝ)
  have hexp :
      ∑ x : (ZMod p)ˣ, ∑ y : (ZMod q)ˣ,
        (∑ ab ∈ s,
          (quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * (x : ZMod p)) : ℝ) *
          (quadraticChar (ZMod q) ((ab.1 : ZMod q) - (ab.2 : ZMod q) * (y : ZMod q)) : ℝ)) ^ 2 =
      ∑ ab₁ ∈ s, ∑ ab₂ ∈ s, Sp ab₁ ab₂ * Sq ab₁ ab₂ := by
    -- Expand `sq`, push sums over `(x, y)` inside `(ab₁, ab₂)`, and factor!
    have hinner : ∀ (x : (ZMod p)ˣ) (y : (ZMod q)ˣ),
        (∑ ab ∈ s,
          (quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * (x : ZMod p)) : ℝ) *
          (quadraticChar (ZMod q) ((ab.1 : ZMod q) - (ab.2 : ZMod q) * (y : ZMod q)) : ℝ)) ^ 2 =
        ∑ ab₁ ∈ s, ∑ ab₂ ∈ s,
          ((quadraticChar (ZMod p) ((ab₁.1 : ZMod p) - (ab₁.2 : ZMod p) * (x : ZMod p)) : ℝ) *
           (quadraticChar (ZMod p) ((ab₂.1 : ZMod p) - (ab₂.2 : ZMod p) * (x : ZMod p)) : ℝ)) *
          ((quadraticChar (ZMod q) ((ab₁.1 : ZMod q) - (ab₁.2 : ZMod q) * (y : ZMod q)) : ℝ) *
           (quadraticChar (ZMod q) ((ab₂.1 : ZMod q) - (ab₂.2 : ZMod q) * (y : ZMod q)) : ℝ)) := by
      intro x y
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab₂ _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    calc
      ∑ y : (ZMod q)ˣ, ∑ x : (ZMod p)ˣ, ∑ ab₁ ∈ s, ∑ ab₂ ∈ s,
          ((quadraticChar (ZMod p) ((ab₁.1 : ZMod p) - (ab₁.2 : ZMod p) * (x : ZMod p)) : ℝ) *
           (quadraticChar (ZMod p) ((ab₂.1 : ZMod p) - (ab₂.2 : ZMod p) * (x : ZMod p)) : ℝ)) *
          ((quadraticChar (ZMod q) ((ab₁.1 : ZMod q) - (ab₁.2 : ZMod q) * (y : ZMod q)) : ℝ) *
           (quadraticChar (ZMod q) ((ab₂.1 : ZMod q) - (ab₂.2 : ZMod q) * (y : ZMod q)) : ℝ))
          = ∑ y : (ZMod q)ˣ, ∑ ab₁ ∈ s, ∑ ab₂ ∈ s,
              Sp ab₁ ab₂ *
              ((quadraticChar (ZMod q) ((ab₁.1 : ZMod q) - (ab₁.2 : ZMod q) * (y : ZMod q)) : ℝ) *
               (quadraticChar (ZMod q) ((ab₂.1 : ZMod q) - (ab₂.2 : ZMod q) * (y : ZMod q)) : ℝ)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ab₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ab₂ _ => ?_
            rw [← Finset.sum_mul]
            simp [Sp]
      _ = ∑ ab₁ ∈ s, ∑ ab₂ ∈ s, Sp ab₁ ab₂ * Sq ab₁ ab₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ab₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ab₂ _ => ?_
            rw [← Finset.mul_sum]
            simp [Sq]
  rw [hexp, div_le_iff₀ hpq1_pos]
  have hterm : ∀ ab₁ ∈ s, ∀ ab₂ ∈ s,
      Sp ab₁ ab₂ * Sq ab₁ ab₂ ≤
        if ab₁ = ab₂ then ((p : ℝ) - 1) * ((q : ℝ) - 1) else (4 : ℝ) := by
    intro ab₁ h₁ ab₂ h₂
    by_cases heq : ab₁ = ab₂
    · subst heq
      simp only [↓reduceIte]
      have hp_nn : 0 ≤ Sp ab₁ ab₁ := by
        simp only [Sp]; push_cast
        exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
      have hq_nn : 0 ≤ Sq ab₁ ab₁ := by
        simp only [Sq]; push_cast
        exact Finset.sum_nonneg fun y _ => mul_self_nonneg _
      have hp_le : Sp ab₁ ab₁ ≤ (p : ℝ) - 1 := diag_units_sum_le (ab₁.1 : ZMod p) (ab₁.2 : ZMod p)
      have hq_le : Sq ab₁ ab₁ ≤ (q : ℝ) - 1 := diag_units_sum_le (ab₁.1 : ZMod q) (ab₁.2 : ZMod q)
      exact mul_le_mul hp_le hq_le hq_nn hp1_pos.le
    · simp only [heq, ↓reduceIte]
      have hbp₁ : (ab₁.2 : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hbp ab₁ h₁
      have hbp₂ : (ab₂.2 : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hbp ab₂ h₂
      have hΔp' : (ab₁.1 : ZMod p) * (ab₂.2 : ZMod p) - (ab₂.1 : ZMod p) * (ab₁.2 : ZMod p) ≠ 0 := by
        have hc : ((ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2 : ℤ) : ZMod p) =
            (ab₁.1 : ZMod p) * (ab₂.2 : ZMod p) - (ab₂.1 : ZMod p) * (ab₁.2 : ZMod p) := by push_cast; rfl
        rw [← hc, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hΔp ab₁ h₁ ab₂ h₂ heq
      have hbq₁ : (ab₁.2 : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hbq ab₁ h₁
      have hbq₂ : (ab₂.2 : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hbq ab₂ h₂
      have hΔq' : (ab₁.1 : ZMod q) * (ab₂.2 : ZMod q) - (ab₂.1 : ZMod q) * (ab₁.2 : ZMod q) ≠ 0 := by
        have hc : ((ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2 : ℤ) : ZMod q) =
            (ab₁.1 : ZMod q) * (ab₂.2 : ZMod q) - (ab₂.1 : ZMod q) * (ab₁.2 : ZMod q) := by push_cast; rfl
        rw [← hc, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hΔq ab₁ h₁ ab₂ h₂ heq
      have hsp := abs_weil_units_pair_sum_le_two hp_odd _ _ _ _ hbp₁ hbp₂ hΔp'
      have hsq := abs_weil_units_pair_sum_le_two hq_odd _ _ _ _ hbq₁ hbq₂ hΔq'
      have hprod : |Sp ab₁ ab₂ * Sq ab₁ ab₂| ≤ 4 := by
        rw [abs_mul]; nlinarith [abs_nonneg (Sp ab₁ ab₂), abs_nonneg (Sq ab₁ ab₂)]
      exact le_trans (le_abs_self _) hprod
  calc
    ∑ ab₁ ∈ s, ∑ ab₂ ∈ s, Sp ab₁ ab₂ * Sq ab₁ ab₂
        ≤ ∑ ab₁ ∈ s, ∑ ab₂ ∈ s, (if ab₁ = ab₂ then ((p : ℝ) - 1) * ((q : ℝ) - 1) else (4 : ℝ)) :=
          Finset.sum_le_sum fun ab₁ h₁ => Finset.sum_le_sum fun ab₂ h₂ => hterm ab₁ h₁ ab₂ h₂
    _ ≤ ∑ _ab₁ ∈ s, ((((p : ℝ) - 1) * ((q : ℝ) - 1)) + 4 * (s.card : ℝ)) := by
          refine Finset.sum_le_sum fun ab₁ h₁ => ?_
          calc ∑ ab₂ ∈ s, (if ab₁ = ab₂ then ((p : ℝ) - 1) * ((q : ℝ) - 1) else (4 : ℝ))
              ≤ ∑ ab₂ ∈ s, ((if ab₁ = ab₂ then ((p : ℝ) - 1) * ((q : ℝ) - 1) else 0) + 4) := by
                refine Finset.sum_le_sum fun ab₂ _ => ?_; split_ifs <;> linarith
            _ = (((p : ℝ) - 1) * ((q : ℝ) - 1)) + 4 * (s.card : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq s ab₁]
                simp [h₁, mul_comm]
    _ = ((s.card : ℝ) + 4 * (s.card : ℝ) ^ 2 / (((p : ℝ) - 1) * ((q : ℝ) - 1))) *
          (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp [hpq1_pos.ne']

/-- Character-smoothed 4-Legendre-class count for sign class `(sp, sq) ∈ {1, -1}²`:
    `Ñ_{sp, sq}(m) = (1/4) ∑_{(a, b) ∈ s} (1 + sp * ((a - b m)/p)) * (1 + sq * ((a - b m)/q))`. -/
noncomputable def smoothFourClassCount {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (s : Finset (ℤ × ℤ)) (sp sq : ℤ) (m : (ZMod (p * q))ˣ) : ℝ :=
  (1 / 4 : ℝ) * ∑ ab ∈ s,
    (1 + (sp : ℝ) * (legendreSym p (ab.1 - ab.2 * (m.val.val : ℤ)) : ℝ)) *
    (1 + (sq : ℝ) * (legendreSym q (ab.1 - ab.2 * (m.val.val : ℤ)) : ℝ))

/-- Exact 4-Legendre-class count for sign class `(sp, sq) ∈ {1, -1}²`:
    `N_{sp, sq}(m) = #{(a, b) ∈ s : ((a - b m)/p) = sp ∧ ((a - b m)/q) = sq}`. -/
noncomputable def exactFourClassCount {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (s : Finset (ℤ × ℤ)) (sp sq : ℤ) (m : (ZMod (p * q))ˣ) : ℝ :=
  ∑ ab ∈ s,
    if legendreSym p (ab.1 - ab.2 * (m.val.val : ℤ)) = sp ∧
       legendreSym q (ab.1 - ab.2 * (m.val.val : ℤ)) = sq then (1 : ℝ) else 0

/-- **Pointwise Zero-Hit Comparison (`0 ≤ Ñ - N ≤ 1` for EVERY `m`):**
    Because distinct pairs `(a₁, b₁) ≠ (a₂, b₂)` in `s` have `p ∤ (a₁ b₂ - a₂ b₁)` and
    `q ∤ (a₁ b₂ - a₂ b₁)`, at most ONE pair in `s` can vanish mod `p` and at most ONE
    can vanish mod `q` for any given `m`, so `0 ≤ Ñ_{sp, sq}(m) - N_{sp, sq}(m) ≤ 1`
    IDENTICALLY for every `m : (ZMod (p * q))ˣ`! -/
theorem smoothFourClassCount_sub_exact_bounds {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (s : Finset (ℤ × ℤ)) (sp sq : ℤ) (hsp : sp = 1 ∨ sp = -1) (hsq : sq = 1 ∨ sq = -1)
    (hΔp : ∀ ab₁ ∈ s, ∀ ab₂ ∈ s, ab₁ ≠ ab₂ → ¬ (p : ℤ) ∣ (ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2))
    (hΔq : ∀ ab₁ ∈ s, ∀ ab₂ ∈ s, ab₁ ≠ ab₂ → ¬ (q : ℤ) ∣ (ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2))
    (m : (ZMod (p * q))ˣ) :
    0 ≤ smoothFourClassCount (p := p) (q := q) s sp sq m -
          exactFourClassCount (p := p) (q := q) s sp sq m ∧
    smoothFourClassCount (p := p) (q := q) s sp sq m -
          exactFourClassCount (p := p) (q := q) s sp sq m ≤ 1 := by
  unfold smoothFourClassCount exactFourClassCount
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Helper: termwise difference is `0` unless `p ∣ (a - b m)` or `q ∣ (a - b m)`, and lies in `[0, 1/2]`
  let lp : ℤ × ℤ → ℤ := fun ab => legendreSym p (ab.1 - ab.2 * (m.val.val : ℤ))
  let lq : ℤ × ℤ → ℤ := fun ab => legendreSym q (ab.1 - ab.2 * (m.val.val : ℤ))
  have hterm_bounds : ∀ ab ∈ s,
      0 ≤ (1 / 4 : ℝ) * ((1 + (sp : ℝ) * (lp ab : ℝ)) * (1 + (sq : ℝ) * (lq ab : ℝ))) -
            (if lp ab = sp ∧ lq ab = sq then (1 : ℝ) else 0) ∧
      (1 / 4 : ℝ) * ((1 + (sp : ℝ) * (lp ab : ℝ)) * (1 + (sq : ℝ) * (lq ab : ℝ))) -
            (if lp ab = sp ∧ lq ab = sq then (1 : ℝ) else 0) ≤
        (if lp ab = 0 then (1 / 2 : ℝ) else 0) + (if lq ab = 0 then (1 / 2 : ℝ) else 0) := by
    intro ab _
    rcases hsp with rfl | rfl <;> rcases hsq with rfl | rfl <;>
      rcases quadraticChar_isQuadratic (ZMod p) ((ab.1 - ab.2 * (m.val.val : ℤ) : ℤ) : ZMod p) with
        hpv | hpv | hpv <;>
      rcases quadraticChar_isQuadratic (ZMod q) ((ab.1 - ab.2 * (m.val.val : ℤ) : ℤ) : ZMod q) with
        hqv | hqv | hqv <;>
      (simp only [lp, lq, legendreSym, hpv, hqv]; norm_num)
  constructor
  · exact Finset.sum_nonneg fun ab hab => (hterm_bounds ab hab).1
  · have hsum_le :
        ∑ ab ∈ s, ((1 / 4 : ℝ) * ((1 + (sp : ℝ) * (lp ab : ℝ)) * (1 + (sq : ℝ) * (lq ab : ℝ))) -
            (if lp ab = sp ∧ lq ab = sq then (1 : ℝ) else 0)) ≤
        (∑ ab ∈ s, if lp ab = 0 then (1 / 2 : ℝ) else 0) +
        (∑ ab ∈ s, if lq ab = 0 then (1 / 2 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ab hab => (hterm_bounds ab hab).2
    -- At most ONE `ab ∈ s` has `lp ab = 0` (else `p ∣ Δ`)
    have hcard_p : (s.filter fun ab => lp ab = 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro ab₁ h₁ ab₂ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      by_contra hne
      have hd₁ : (p : ℤ) ∣ ab₁.1 - ab₁.2 * (m.val.val : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((legendreSym.eq_zero_iff p _).mp h₁.2)
      have hd₂ : (p : ℤ) ∣ ab₂.1 - ab₂.2 * (m.val.val : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((legendreSym.eq_zero_iff p _).mp h₂.2)
      have hΔ_dvd : (p : ℤ) ∣ (ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2) := by
        have hid : ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2 =
            ab₂.2 * (ab₁.1 - ab₁.2 * (m.val.val : ℤ)) -
            ab₁.2 * (ab₂.1 - ab₂.2 * (m.val.val : ℤ)) := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right hd₁ _) (dvd_mul_of_dvd_right hd₂ _)
      exact hΔp ab₁ h₁.1 ab₂ h₂.1 hne hΔ_dvd
    have hcard_q : (s.filter fun ab => lq ab = 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro ab₁ h₁ ab₂ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      by_contra hne
      have hd₁ : (q : ℤ) ∣ ab₁.1 - ab₁.2 * (m.val.val : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ((legendreSym.eq_zero_iff q _).mp h₁.2)
      have hd₂ : (q : ℤ) ∣ ab₂.1 - ab₂.2 * (m.val.val : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ((legendreSym.eq_zero_iff q _).mp h₂.2)
      have hΔ_dvd : (q : ℤ) ∣ (ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2) := by
        have hid : ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2 =
            ab₂.2 * (ab₁.1 - ab₁.2 * (m.val.val : ℤ)) -
            ab₁.2 * (ab₂.1 - ab₂.2 * (m.val.val : ℤ)) := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right hd₁ _) (dvd_mul_of_dvd_right hd₂ _)
      exact hΔq ab₁ h₁.1 ab₂ h₂.1 hne hΔ_dvd
    have hsp_le : (∑ ab ∈ s, if lp ab = 0 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : ((s.filter fun ab => lp ab = 0).card : ℝ) ≤ 1 := by exact_mod_cast hcard_p
      linarith
    have hsq_le : (∑ ab ∈ s, if lq ab = 0 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : ((s.filter fun ab => lq ab = 0).card : ℝ) ≤ 1 := by exact_mod_cast hcard_q
      linarith
    linarith

/-- **Exact 4-Legendre-Class Variance Bound over `m ∈ (ZMod (p * q))ˣ` (Audit 4B Core):**
    For distinct odd primes `p ≠ q`, any finite set `s` of pairs `(a, b) ∈ ℤ × ℤ`
    with `p, q ∤ b` and `p, q ∤ (a₁ b₂ - a₂ b₁)` for distinct pairs, and any
    sign class `(sp, sq) ∈ {1, -1}²`:
      `E_{m ∈ (ZMod (p*q))ˣ}[(Ñ_{sp, sq}(m) - |s|/4)²]
        ≤ (3 / 16) * (3 |s| + 2 |s|² / (p - 1) + 2 |s|² / (q - 1) + 4 |s|² / ((p - 1)(q - 1)))`,
    and for the EXACT count `N_{sp, sq}(m)`:
      `E_{m ∈ (ZMod (p*q))ˣ}[(N_{sp, sq}(m) - |s|/4)²]
        ≤ 2 + (3 / 8) * (3 |s| + 2 |s|² / (p - 1) + 2 |s|² / (q - 1) + 4 |s|² / ((p - 1)(q - 1)))`! -/
theorem four_legendre_class_variance_bound {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (s : Finset (ℤ × ℤ)) (sp sq : ℤ) (hsp : sp = 1 ∨ sp = -1) (hsq : sq = 1 ∨ sq = -1)
    (hbp : ∀ ab ∈ s, ¬ (p : ℤ) ∣ ab.2)
    (hbq : ∀ ab ∈ s, ¬ (q : ℤ) ∣ ab.2)
    (hΔp : ∀ ab₁ ∈ s, ∀ ab₂ ∈ s, ab₁ ≠ ab₂ → ¬ (p : ℤ) ∣ (ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2))
    (hΔq : ∀ ab₁ ∈ s, ∀ ab₂ ∈ s, ab₁ ≠ ab₂ → ¬ (q : ℤ) ∣ (ab₁.1 * ab₂.2 - ab₂.1 * ab₁.2)) :
    let B : ℝ := (s.card : ℝ)
    let V_bound : ℝ := (3 / 16 : ℝ) *
      (3 * B + 2 * B ^ 2 / ((p : ℝ) - 1) + 2 * B ^ 2 / ((q : ℝ) - 1) +
        4 * B ^ 2 / (((p : ℝ) - 1) * ((q : ℝ) - 1)))
    (∑ m : (ZMod (p * q))ˣ,
      (smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2) /
      (((p : ℝ) - 1) * ((q : ℝ) - 1)) ≤ V_bound ∧
    (∑ m : (ZMod (p * q))ˣ,
      (exactFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2) /
      (((p : ℝ) - 1) * ((q : ℝ) - 1)) ≤ 2 * V_bound + 2 := by
  intro B V_bound
  have hp : Nat.Prime p := Fact.out
  have hq : Nat.Prime q := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le; linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq.two_le; linarith
  have hpq1_pos : (0 : ℝ) < ((p : ℝ) - 1) * ((q : ℝ) - 1) := mul_pos hp1_pos hq1_pos
  have hcard_p : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hcard_q : (Fintype.card (ZMod q)ˣ : ℝ) = (q : ℝ) - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  -- Define `Sp, Sq, Spq` on `(ZMod p)ˣ × (ZMod q)ˣ`
  let Sp : (ZMod p)ˣ → ℝ := fun x =>
    ∑ ab ∈ s, (quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * (x : ZMod p)) : ℝ)
  let Sq : (ZMod q)ˣ → ℝ := fun y =>
    ∑ ab ∈ s, (quadraticChar (ZMod q) ((ab.1 : ZMod q) - (ab.2 : ZMod q) * (y : ZMod q)) : ℝ)
  let Spq : (ZMod p)ˣ → (ZMod q)ˣ → ℝ := fun x y =>
    ∑ ab ∈ s,
      (quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * (x : ZMod p)) : ℝ) *
      (quadraticChar (ZMod q) ((ab.1 : ZMod q) - (ab.2 : ZMod q) * (y : ZMod q)) : ℝ)
  -- Express `smoothFourClassCount m - B / 4` via CRT image `(x, y) = crtUnitsEquiv m`
  let e := crtUnitsEquiv hp hq hpq
  have hcrt_proj : ∀ m : (ZMod (p * q))ˣ,
      ((m.val.val : ℤ) : ZMod p) = ((e m).1 : ZMod p) ∧
      ((m.val.val : ℤ) : ZMod q) = ((e m).2 : ZMod q) := by
    intro m
    have hval : (m.val.val : ZMod (p * q)) = (m : ZMod (p * q)) := ZMod.natCast_zmod_val m.val
    have hcr := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hpq)
    have h1 : (ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) (m : ZMod (p * q))).1 =
        ((e m).1 : ZMod p) := rfl
    have h2 : (ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) (m : ZMod (p * q))).2 =
        ((e m).2 : ZMod q) := rfl
    rw [← h1, ← h2, ← hval]
    simp [ZMod.chineseRemainder]
  have hdecomp : ∀ m : (ZMod (p * q))ˣ,
      smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4 =
        (1 / 4 : ℝ) * ((sp : ℝ) * Sp (e m).1 + (sq : ℝ) * Sq (e m).2 +
          (sp : ℝ) * (sq : ℝ) * Spq (e m).1 (e m).2) := by
    intro m
    obtain ⟨hp_m, hq_m⟩ := hcrt_proj m
    unfold smoothFourClassCount
    have hleg_p : ∀ ab ∈ s,
        (legendreSym p (ab.1 - ab.2 * (m.val.val : ℤ)) : ℝ) =
          (quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * ((e m).1 : ZMod p)) : ℝ) := by
      intro ab _
      unfold legendreSym
      rw [Int.cast_sub, Int.cast_mul, hp_m]
    have hleg_q : ∀ ab ∈ s,
        (legendreSym q (ab.1 - ab.2 * (m.val.val : ℤ)) : ℝ) =
          (quadraticChar (ZMod q) ((ab.1 : ZMod q) - (ab.2 : ZMod q) * ((e m).2 : ZMod q)) : ℝ) := by
      intro ab _
      unfold legendreSym
      rw [Int.cast_sub, Int.cast_mul, hq_m]
    have hsum :
        ∑ ab ∈ s,
          (1 + (sp : ℝ) * (legendreSym p (ab.1 - ab.2 * (m.val.val : ℤ)) : ℝ)) *
          (1 + (sq : ℝ) * (legendreSym q (ab.1 - ab.2 * (m.val.val : ℤ)) : ℝ)) =
        B + (sp : ℝ) * Sp (e m).1 + (sq : ℝ) * Sq (e m).2 +
          (sp : ℝ) * (sq : ℝ) * Spq (e m).1 (e m).2 := by
      calc
        ∑ ab ∈ s,
            (1 + (sp : ℝ) * (legendreSym p (ab.1 - ab.2 * (m.val.val : ℤ)) : ℝ)) *
            (1 + (sq : ℝ) * (legendreSym q (ab.1 - ab.2 * (m.val.val : ℤ)) : ℝ))
            = ∑ ab ∈ s,
                ((1 : ℝ) +
                 (sp : ℝ) * (quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * ((e m).1 : ZMod p)) : ℝ) +
                 (sq : ℝ) * (quadraticChar (ZMod q) ((ab.1 : ZMod q) - (ab.2 : ZMod q) * ((e m).2 : ZMod q)) : ℝ) +
                 (sp : ℝ) * (sq : ℝ) *
                   ((quadraticChar (ZMod p) ((ab.1 : ZMod p) - (ab.2 : ZMod p) * ((e m).1 : ZMod p)) : ℝ) *
                    (quadraticChar (ZMod q) ((ab.1 : ZMod q) - (ab.2 : ZMod q) * ((e m).2 : ZMod q)) : ℝ))) := by
              refine Finset.sum_congr rfl fun ab hab => ?_
              rw [hleg_p ab hab, hleg_q ab hab]; ring
        _ = (∑ _ab ∈ s, (1 : ℝ)) +
            (sp : ℝ) * Sp (e m).1 + (sq : ℝ) * Sq (e m).2 +
            (sp : ℝ) * (sq : ℝ) * Spq (e m).1 (e m).2 := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Sp, Sq, Spq]
        _ = B + (sp : ℝ) * Sp (e m).1 + (sq : ℝ) * Sq (e m).2 +
            (sp : ℝ) * (sq : ℝ) * Spq (e m).1 (e m).2 := by simp [B]
    rw [hsum]; ring
  -- Bound the smoothed variance via `(u + v + w)² ≤ 3 (u² + v² + w²)` and CRT sum factorization!
  have hsp_sq : (sp : ℝ) ^ 2 = 1 := by rcases hsp with rfl | rfl <;> norm_num
  have hsq_sq : (sq : ℝ) ^ 2 = 1 := by rcases hsq with rfl | rfl <;> norm_num
  have hsmooth :
      (∑ m : (ZMod (p * q))ˣ,
        (smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2) /
        (((p : ℝ) - 1) * ((q : ℝ) - 1)) ≤ V_bound := by
    have hpt : ∀ m : (ZMod (p * q))ˣ,
        (smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2 ≤
          (3 / 16 : ℝ) * (Sp (e m).1 ^ 2 + Sq (e m).2 ^ 2 + Spq (e m).1 (e m).2 ^ 2) := by
      intro m
      rw [hdecomp m]
      set u := (sp : ℝ) * Sp (e m).1
      set v := (sq : ℝ) * Sq (e m).2
      set w := (sp : ℝ) * (sq : ℝ) * Spq (e m).1 (e m).2
      have hcs3 : (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
        nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
      have hu2 : u ^ 2 = Sp (e m).1 ^ 2 := by simp [u, mul_pow, hsp_sq]
      have hv2 : v ^ 2 = Sq (e m).2 ^ 2 := by simp [v, mul_pow, hsq_sq]
      have hw2 : w ^ 2 = Spq (e m).1 (e m).2 ^ 2 := by simp [w, mul_pow, hsp_sq, hsq_sq]
      rw [hu2, hv2, hw2] at hcs3
      nlinarith
    have hsum_le :
        ∑ m : (ZMod (p * q))ˣ,
          (smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2 ≤
        (3 / 16 : ℝ) *
          (∑ xy : (ZMod p)ˣ × (ZMod q)ˣ, (Sp xy.1 ^ 2 + Sq xy.2 ^ 2 + Spq xy.1 xy.2 ^ 2)) := by
      calc
        ∑ m : (ZMod (p * q))ˣ,
            (smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2
            ≤ ∑ m : (ZMod (p * q))ˣ,
                (3 / 16 : ℝ) * (Sp (e m).1 ^ 2 + Sq (e m).2 ^ 2 + Spq (e m).1 (e m).2 ^ 2) :=
              Finset.sum_le_sum fun m _ => hpt m
        _ = (3 / 16 : ℝ) *
              ∑ m : (ZMod (p * q))ˣ, (Sp (e m).1 ^ 2 + Sq (e m).2 ^ 2 + Spq (e m).1 (e m).2 ^ 2) := by
              rw [← Finset.mul_sum]
        _ = (3 / 16 : ℝ) *
              ∑ xy : (ZMod p)ˣ × (ZMod q)ˣ, (Sp xy.1 ^ 2 + Sq xy.2 ^ 2 + Spq xy.1 xy.2 ^ 2) := by
              congr 1
              exact Equiv.sum_comp e.toEquiv
                (fun xy : (ZMod p)ˣ × (ZMod q)ˣ => Sp xy.1 ^ 2 + Sq xy.2 ^ 2 + Spq xy.1 xy.2 ^ 2)
    have hsplit :
        (∑ xy : (ZMod p)ˣ × (ZMod q)ˣ, (Sp xy.1 ^ 2 + Sq xy.2 ^ 2 + Spq xy.1 xy.2 ^ 2)) /
          (((p : ℝ) - 1) * ((q : ℝ) - 1)) =
        (∑ x : (ZMod p)ˣ, Sp x ^ 2) / ((p : ℝ) - 1) +
        (∑ y : (ZMod q)ˣ, Sq y ^ 2) / ((q : ℝ) - 1) +
        (∑ x : (ZMod p)ˣ, ∑ y : (ZMod q)ˣ, Spq x y ^ 2) / (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by
      simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
      have h1 : (∑ x : (ZMod p)ˣ, ∑ _y : (ZMod q)ˣ, Sp x ^ 2) =
          (∑ x : (ZMod p)ˣ, Sp x ^ 2) * ((q : ℝ) - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_q, ← Finset.mul_sum,
          mul_comm]
      have h2 : (∑ _x : (ZMod p)ˣ, ∑ y : (ZMod q)ˣ, Sq y ^ 2) =
          ((p : ℝ) - 1) * (∑ y : (ZMod q)ˣ, Sq y ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]
      rw [h1, h2]
      field_simp [hp1_pos.ne', hq1_pos.ne']
    have hmp := single_prime_char_sum_second_moment (p := p) hp_odd s hbp hΔp
    have hmq := single_prime_char_sum_second_moment (p := q) hq_odd s hbq hΔq
    have hmpq := cross_prime_char_sum_second_moment (p := p) (q := q) hp_odd hq_odd s hbp hbq hΔp hΔq
    have hdiv := div_le_div_of_nonneg_right hsum_le hpq1_pos.le
    rw [mul_div_assoc, hsplit] at hdiv
    have hsum3 :
        (∑ x : (ZMod p)ˣ, Sp x ^ 2) / ((p : ℝ) - 1) +
        (∑ y : (ZMod q)ˣ, Sq y ^ 2) / ((q : ℝ) - 1) +
        (∑ x : (ZMod p)ˣ, ∑ y : (ZMod q)ˣ, Spq x y ^ 2) / (((p : ℝ) - 1) * ((q : ℝ) - 1)) ≤
        3 * B + 2 * B ^ 2 / ((p : ℝ) - 1) + 2 * B ^ 2 / ((q : ℝ) - 1) +
          4 * B ^ 2 / (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by
      linarith
    have hV : (3 / 16 : ℝ) *
        ((∑ x : (ZMod p)ˣ, Sp x ^ 2) / ((p : ℝ) - 1) +
         (∑ y : (ZMod q)ˣ, Sq y ^ 2) / ((q : ℝ) - 1) +
         (∑ x : (ZMod p)ˣ, ∑ y : (ZMod q)ˣ, Spq x y ^ 2) / (((p : ℝ) - 1) * ((q : ℝ) - 1))) ≤
        V_bound := by
      exact mul_le_mul_of_nonneg_left hsum3 (by norm_num)
    exact le_trans hdiv hV
  -- Bound the exact 4-class variance using `(a - b)² ≤ 2 a² + 2 b²` and `0 ≤ Ñ - N ≤ 1`!
  refine ⟨hsmooth, ?_⟩
  have hcard_pq : (Fintype.card (ZMod (p * q))ˣ : ℝ) = ((p : ℝ) - 1) * ((q : ℝ) - 1) := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Nat.cast_mul, hcard_p, hcard_q]
  have hexact_sum :
      ∑ m : (ZMod (p * q))ˣ,
        (exactFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2 ≤
      2 * (∑ m : (ZMod (p * q))ˣ,
            (smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2) +
      2 * (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by
    calc
      ∑ m : (ZMod (p * q))ˣ,
          (exactFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2
          ≤ ∑ m : (ZMod (p * q))ˣ,
              (2 * (smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2 + 2) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hd := smoothFourClassCount_sub_exact_bounds (p := p) (q := q) s sp sq hsp hsq
              hΔp hΔq m
            set X := smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4
            set Y := smoothFourClassCount (p := p) (q := q) s sp sq m -
              exactFourClassCount (p := p) (q := q) s sp sq m
            have hdiff : exactFourClassCount (p := p) (q := q) s sp sq m - B / 4 = X - Y := by
              simp [X, Y]
            rw [hdiff]
            nlinarith [sq_nonneg (X + Y), hd.1, hd.2]
      _ = 2 * (∑ m : (ZMod (p * q))ˣ,
                (smoothFourClassCount (p := p) (q := q) s sp sq m - B / 4) ^ 2) +
          2 * (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                Finset.card_univ, hcard_pq]
            ring
  have hdiv := div_le_div_of_nonneg_right hexact_sum hpq1_pos.le
  rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hpq1_pos.ne'] at hdiv
  linarith

end WorstCaseL13
