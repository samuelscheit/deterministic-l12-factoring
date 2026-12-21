/-
  PrimeRoot/PhiWindowClosure.lean
  ====================================================================
  Module 5 (Track A6 Pure-Math Extension) of Paper #5 (`PrimeRoot.*`):
  Machine-checked formalization of all five unconditional Track A6 theorems
  closing the boundary `x_0 = φ` and establishing structural rigidity on
  `(1, φ)` for pure `+1`-closed free multiplicative submonoids of `ℝ_{≥ 1}`:

    - Theorem A (`universal_common_atom`):
        For ANY free commutative multiplicative submonoid `N ⊆ ℝ_{≥ 1}` with
        `1 ∈ N` closed under `+1` (ZERO discreteness assumed!) and ANY
        `α ∈ N \ ℕ_{>0}`, there exists an atom `π ∈ P_N` dividing `a + b*α`
        in `N` for ALL `a, b ∈ ℤ_{>0}` (via bivariate linear-form
        Poincaré–Meissner scaling + `horner_semiring_lemma`).

    - Theorem B (`phi_not_mem_of_gap`, `x0_ne_phi`, `x0_lt_phi`):
        If `N ∩ (1, 3 - φ] = ∅`, then `φ ∉ N`. In particular `x_0 ≠ φ`,
        strictly narrowing Open Problem 6.1 from `(1, φ]` to `(1, φ)`.

    - Theorem C (`two_atom_implies_no_nonint_rational`,
        `no_nonint_rational_above_sqrt2`, `z_inv_p_impossibility`,
        `cone_43_32_impossible`):
        Universal root: if `2` is an atom of `N`, then `N ∩ ℚ = ℕ_{>0}`.
        Consequently:
          (i) if `N ∩ (1, √2] = ∅`, then `N ∩ ℚ = ℕ_{>0}`;
          (ii) for EVERY prime `p ∈ ℙ` (both `p = 2` and every odd `p ≥ 3`),
               no free `+1`-closed submonoid `N ⊆ ℤ[1/p] ∩ [1, ∞)` strictly
               contains `ℕ_{>0}`;
          (iii) no free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` (in particular
                `N ⊆ ℤ[1/2, 1/3] ∩ [1, ∞)`) has atoms `4/3` and `3/2`.

    - Theorem D (`sqrt2_atom_case_impossible`,
        `pure_radical_numerator_rigidity`):
        (i) 3-line kill whenever `√2 ∈ N`, `1 + √2 ∈ P_N`, and
            `N ∩ (1, 3√2 - 3] = ∅`;
        (ii) for all `n, a, b ≥ 2` with `gcd(a, b) = 1`, `n^(a/b) ∈ N`
             forces `n^(1/b) ∈ N` with `1 < n^(1/b) < n^(a/b)`, so
             `x_0 ≠ n^(a/b)`.

    - Theorem E (`zero_shifted_atoms`, `square_factorization_law`,
        `infinitely_many_nonint_atoms`, `card_F_ge_five_on_32_phi`,
        `a2_pentagon_identities`, `fractional_part_arc_exclusion`):
        (i) zero shifted atoms `a + b*t` for `a + b*t > 1/(x_0 - 1)`;
        (ii) square-factorization law: `x ∈ N \ ℕ_{>0}`, `π ∈ P_N`,
             `1 + x = π²` implies `π ∣_N (1 + π)`;
        (iii) unconditionally (zero discreteness!), `|P_N \ ℕ_{>0}| = ∞`;
        (iv) for `x_0 ∈ (3/2, φ)`, the fundamental window
             `F = N ∩ [x_0, 1/(x_0 - 1)]` satisfies `|F| ≥ 5`;
        (v) exact `A_2` cluster-algebra / Lyness pentagon cyclic equations
            `1 + x_k = x_{k-1} x_{k+1} (mod 5)` and divisibility transfer;
        (vi) fractional-part arc exclusion `(π - 1)(1 - ε_+) ≤ {rπ} ≤ ε_+`.
-/
module

public import PrimeRoot.BeurlingViro
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PrimeRoot

/-! ### 1. Shared Definitions, Golden-Ratio Identities, and Free-Monoid API -/

/-- `π` is an atom (irreducible element) of a multiplicative subset `N ⊆ ℝ_{≥ 1}`. -/
def IsAtomIn (N : Set ℝ) (π : ℝ) : Prop :=
  π ∈ N ∧ π ≠ 1 ∧ ∀ u ∈ N, ∀ v ∈ N, u * v = π → u = 1 ∨ v = 1

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenPhi : ℝ := (1 + Real.sqrt 5) / 2

private theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private theorem goldenPhi_sq : goldenPhi ^ 2 = goldenPhi + 1 := by
  unfold goldenPhi
  have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  nlinarith

private theorem sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

private theorem sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

private theorem three_sqrt5_lt_seven : 3 * Real.sqrt 5 < 7 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

private theorem three_half_lt_goldenPhi : (3 : ℝ) / 2 < goldenPhi := by
  unfold goldenPhi; linarith [sqrt5_gt_two]

private theorem one_lt_goldenPhi : 1 < goldenPhi := by
  linarith [three_half_lt_goldenPhi]

private theorem goldenPhi_lt_two : goldenPhi < 2 := by
  unfold goldenPhi; linarith [sqrt5_lt_three]

private theorem goldenPhi_pos : 0 < goldenPhi := by
  linarith [one_lt_goldenPhi]

private theorem three_sub_phi_lt_phi : 3 - goldenPhi < goldenPhi := by
  linarith [three_half_lt_goldenPhi]

private theorem one_lt_three_sub_phi : 1 < 3 - goldenPhi := by
  linarith [goldenPhi_lt_two]

private theorem three_sub_phi_sq_gt_phi : goldenPhi < (3 - goldenPhi) ^ 2 := by
  have hsq : goldenPhi ^ 2 = goldenPhi + 1 := goldenPhi_sq
  have h7 : 3 * Real.sqrt 5 < 7 := three_sqrt5_lt_seven
  have h5 : goldenPhi = (1 + Real.sqrt 5) / 2 := rfl
  nlinarith

private theorem one_lt_two_div_phi : 1 < 2 / goldenPhi := by
  rw [one_lt_div goldenPhi_pos]
  exact goldenPhi_lt_two

private theorem two_div_phi_lt_three_sub_phi : 2 / goldenPhi < 3 - goldenPhi := by
  rw [div_lt_iff₀ goldenPhi_pos]
  have hsq : goldenPhi ^ 2 = goldenPhi + 1 := goldenPhi_sq
  have h2 : (2 : ℝ) < Real.sqrt 5 := sqrt5_gt_two
  have h5 : goldenPhi = (1 + Real.sqrt 5) / 2 := rfl
  nlinarith

private theorem sqrt5_eq_two_phi_sub_one : Real.sqrt 5 = 2 * goldenPhi - 1 := by
  unfold goldenPhi; ring

private theorem sqrt5_div_phi_eq : Real.sqrt 5 / goldenPhi = 3 - goldenPhi := by
  rw [div_eq_iff goldenPhi_pos.ne']
  have hsq : goldenPhi ^ 2 = goldenPhi + 1 := goldenPhi_sq
  have hs5 : Real.sqrt 5 = 2 * goldenPhi - 1 := sqrt5_eq_two_phi_sub_one
  nlinarith

private theorem phi_poly_factor (x : ℝ) :
    x ^ 2 - x - 1 = (x - goldenPhi) * (x + (goldenPhi - 1)) := by
  have hsq : goldenPhi ^ 2 = goldenPhi + 1 := goldenPhi_sq
  nlinarith

private theorem mem_nat_of_plus1 {N : Set ℝ}
    (h1 : (1 : ℝ) ∈ N) (hplus1 : ∀ x ∈ N, x + 1 ∈ N) :
    ∀ n : ℕ, 0 < n → (n : ℝ) ∈ N := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simpa using h1
    · simpa [Nat.cast_succ] using hplus1 (k : ℝ) (ih (Nat.pos_of_ne_zero hk))

private theorem add_nat_mem {N : Set ℝ}
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N) {x : ℝ} (hx : x ∈ N) :
    ∀ k : ℕ, x + (k : ℝ) ∈ N := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    convert hplus1 _ ih using 1
    push_cast; ring

private theorem lin_comb_mem {N : Set ℝ}
    (h1 : (1 : ℝ) ∈ N) (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ N) :
    (a : ℝ) + (b : ℝ) * x ∈ N := by
  have hbx : (b : ℝ) * x ∈ N := hmul _ (mem_nat_of_plus1 h1 hplus1 b hb) _ hx
  have := add_nat_mem hplus1 hbx a
  convert this using 1; ring

private theorem not_mem_nat_of_btwn {x : ℝ} {n : ℕ}
    (hlo : (n : ℝ) < x) (hhi : x < (n + 1 : ℕ)) :
    ∀ k : ℕ, (k : ℝ) ≠ x := by
  intro k hk
  rw [← hk] at hlo hhi
  have h1 : n < k := by exact_mod_cast hlo
  have h2 : k < n + 1 := by exact_mod_cast hhi
  omega

/-- Coordinate valuation `v_i(x)` on a free commutative submonoid. -/
private def freeVal {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) (x : realSubmonoid N h1 hmul) : ℕ :=
  (Multiplicative.toAdd (e x)) i

private theorem freeVal_mul {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) (x y : realSubmonoid N h1 hmul) :
    freeVal e i (x * y) = freeVal e i x + freeVal e i y := by
  simp [freeVal, map_mul, toAdd_mul]

private theorem freeVal_one {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) : freeVal e i 1 = 0 := by
  simp [freeVal]

private theorem freeVal_pow {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) (x : realSubmonoid N h1 hmul) (k : ℕ) :
    freeVal e i (x ^ k) = k * freeVal e i x := by
  induction k with
  | zero => simp [freeVal_one]
  | succ k ih => rw [pow_succ, freeVal_mul, ih, Nat.succ_mul]

/-- The canonical basis atom at index `i : I`. -/
private noncomputable def freeAtom {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) : realSubmonoid N h1 hmul :=
  e.symm (Multiplicative.ofAdd (Finsupp.single i 1))

private theorem freeVal_freeAtom_self {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) : freeVal e i (freeAtom e i) = 1 := by
  simp [freeVal, freeAtom]

private theorem freeVal_freeAtom_ne {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {i j : I} (hij : i ≠ j) : freeVal e j (freeAtom e i) = 0 := by
  simp [freeVal, freeAtom, Finsupp.single_eq_of_ne hij.symm]

private theorem freeAtom_isAtom {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) : IsAtomIn N (freeAtom e i).val := by
  refine ⟨(freeAtom e i).property, ?_, ?_⟩
  · intro heq
    have h1' : freeAtom e i = 1 := Subtype.ext heq
    have hv := congr_arg (freeVal e i) h1'
    rw [freeVal_freeAtom_self, freeVal_one] at hv
    exact one_ne_zero hv
  · intro u hu v hv huv
    let mu : realSubmonoid N h1 hmul := ⟨u, hu⟩
    let mv : realSubmonoid N h1 hmul := ⟨v, hv⟩
    have hmul_eq : mu * mv = freeAtom e i := Subtype.ext huv
    have hi : freeVal e i mu + freeVal e i mv = 1 := by
      rw [← freeVal_mul, hmul_eq, freeVal_freeAtom_self]
    have hne : ∀ j : I, i ≠ j → freeVal e j mu + freeVal e j mv = 0 := by
      intro j hij
      rw [← freeVal_mul, hmul_eq, freeVal_freeAtom_ne e hij]
    rcases (by omega : freeVal e i mu = 0 ∨ freeVal e i mv = 0) with h0 | h0
    · left
      have hto0 : Multiplicative.toAdd (e mu) = 0 := by
        ext j
        by_cases hji : i = j
        · subst hji; exact h0
        · have hj := hne j hji; change freeVal e j mu = 0; omega
      have hmu1 : mu = 1 := e.injective (by
        rw [map_one]
        exact Equiv.injective Multiplicative.toAdd (by simpa using hto0))
      exact congr_arg Subtype.val hmu1
    · right
      have hto0 : Multiplicative.toAdd (e mv) = 0 := by
        ext j
        by_cases hji : i = j
        · subst hji; exact h0
        · have hj := hne j hji; change freeVal e j mv = 0; omega
      have hmv1 : mv = 1 := e.injective (by
        rw [map_one]
        exact Equiv.injective Multiplicative.toAdd (by simpa using hto0))
      exact congr_arg Subtype.val hmv1

private theorem exists_idx_of_isAtom {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {π : ℝ} (hπ : IsAtomIn N π) :
    ∃ i : I, freeAtom e i = ⟨π, hπ.1⟩ := by
  classical
  let a : realSubmonoid N h1 hmul := ⟨π, hπ.1⟩
  have ha1 : a ≠ 1 := fun h => hπ.2.1 (congr_arg Subtype.val h)
  have hne0 : Multiplicative.toAdd (e a) ≠ 0 := by
    intro h0
    exact ha1 (e.injective (by
      rw [map_one]
      exact Equiv.injective Multiplicative.toAdd (by simpa using h0)))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne0
  have hi_pos : 1 ≤ (Multiplicative.toAdd (e a)) i :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let f₁ : I →₀ ℕ := Finsupp.single i 1
  let f₂ : I →₀ ℕ := Multiplicative.toAdd (e a) - f₁
  have hf_sum : f₁ + f₂ = Multiplicative.toAdd (e a) := by
    ext j
    simp only [f₁, f₂, add_apply, Finsupp.tsub_apply]
    by_cases hji : i = j
    · subst hji; simp; omega
    · simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
  let u := freeAtom e i
  let v := e.symm (Multiplicative.ofAdd f₂)
  have huv : u * v = a := by
    apply e.injective
    simp only [u, v, freeAtom, map_mul, MulEquiv.apply_symm_apply]
    rw [← ofAdd_add, hf_sum]
    exact Equiv.symm_apply_apply Multiplicative.toAdd (e a)
  have hu1 : u.val ≠ 1 := (freeAtom_isAtom e i).2.1
  rcases hπ.2.2 u.val u.property v.val v.property (congr_arg Subtype.val huv) with hu | hv
  · exact absurd hu hu1
  · refine ⟨i, ?_⟩
    have hv1 : v = 1 := Subtype.ext hv
    rw [hv1, mul_one] at huv
    exact huv

private theorem div_mem_of_freeVal_le {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    (hge1 : ∀ x ∈ N, 1 ≤ x)
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x y : realSubmonoid N h1 hmul}
    (hle : ∀ i : I, freeVal e i x ≤ freeVal e i y) :
    y.val / x.val ∈ N := by
  let q : realSubmonoid N h1 hmul :=
    e.symm (Multiplicative.ofAdd (Multiplicative.toAdd (e y) - Multiplicative.toAdd (e x)))
  have hxq : x * q = y := by
    apply e.injective
    simp only [q, map_mul, MulEquiv.apply_symm_apply]
    apply Equiv.injective Multiplicative.toAdd
    rw [toAdd_mul, toAdd_ofAdd]
    ext i
    simp only [add_apply, Finsupp.tsub_apply]
    exact Nat.add_sub_cancel' (hle i)
  have hxpos : 0 < x.val := lt_of_lt_of_le zero_lt_one (hge1 x.val x.property)
  have hval : x.val * q.val = y.val := congr_arg Subtype.val hxq
  have hdiv : y.val / x.val = q.val := by
    rw [div_eq_iff hxpos.ne']; linarith
  rw [hdiv]
  exact q.property

private theorem div_atom_pow_mem_of_le {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    (hge1 : ∀ x ∈ N, 1 ≤ x)
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) (k : ℕ) {y : realSubmonoid N h1 hmul}
    (hk : k ≤ freeVal e i y) :
    y.val / (freeAtom e i).val ^ k ∈ N := by
  have hle : ∀ j : I, freeVal e j ((freeAtom e i) ^ k) ≤ freeVal e j y := by
    intro j
    rw [freeVal_pow]
    by_cases hij : i = j
    · subst hij; rw [freeVal_freeAtom_self, mul_one]; exact hk
    · rw [freeVal_freeAtom_ne e hij, mul_zero]; exact Nat.zero_le _
  simpa using div_mem_of_freeVal_le hge1 e hle

private theorem dvd_atom_of_freeVal_pos {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    (hge1 : ∀ x ∈ N, 1 ≤ x)
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) {y : realSubmonoid N h1 hmul}
    (hpos : 1 ≤ freeVal e i y) :
    ∃ q ∈ N, (freeAtom e i).val * q = y.val := by
  have hmem := div_atom_pow_mem_of_le hge1 e i 1 hpos
  rw [pow_one] at hmem
  have hpos_a : 0 < (freeAtom e i).val :=
    lt_of_lt_of_le zero_lt_one (hge1 _ (freeAtom e i).property)
  exact ⟨y.val / (freeAtom e i).val, hmem, mul_div_cancel₀ _ hpos_a.ne'⟩

private theorem eq_idx_of_freeVal_pos_atom {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {i j : I} (hpos : 1 ≤ freeVal e j (freeAtom e i)) :
    j = i := by
  by_contra hne
  rw [freeVal_freeAtom_ne e (Ne.symm hne)] at hpos
  omega

private theorem freeAtom_gt_one {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    (hge1 : ∀ x ∈ N, 1 ≤ x)
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (i : I) : 1 < (freeAtom e i).val := by
  have hA := freeAtom_isAtom e i
  exact lt_of_le_of_ne (hge1 _ hA.1) (Ne.symm hA.2.1)

/-! ### 2. Theorem A: Bivariate Poincaré–Meissner & Universal Common-Atom Theorem -/

/-- For every non-integer `α > 1`, there exists an integer quadratic
    `f(X) = q X² - 2 p X + r` with `q ≥ 2`, `p, r ≥ 1`, `p² < q r`, and
    `0 < f(α) < 1`. Proved uniformly for rational and irrational `α` via
    Dirichlet pigeonhole on `{k α} ∈ [0, 1)`. -/
private theorem exists_sub_one_pos_quadratic (α : ℝ)
    (hα1 : 1 < α) (hαN : ∀ n : ℕ, (n : ℝ) ≠ α) :
    ∃ p q r : ℕ, 2 ≤ q ∧ 1 ≤ p ∧ 1 ≤ r ∧ p ^ 2 < q * r ∧
      0 < (q : ℝ) * α ^ 2 - 2 * (p : ℝ) * α + (r : ℝ) ∧
      (q : ℝ) * α ^ 2 - 2 * (p : ℝ) * α + (r : ℝ) < 1 := by
  have hαZ : ∀ z : ℤ, (z : ℝ) ≠ α := by
    intro z hz
    by_cases h0 : 0 ≤ z
    · lift z to ℕ using h0 with n hn
      exact hαN n (by exact_mod_cast hz)
    · have : (z : ℝ) < 0 := by exact_mod_cast (show z < 0 by omega)
      linarith
  set fl : ℤ := ⌊α⌋
  have hfl_lt : (fl : ℝ) < α := lt_of_le_of_ne (Int.floor_le α) (hαZ fl)
  have hfl_gt : α < (fl : ℝ) + 1 := Int.lt_floor_add_one α
  set δ : ℝ := min (α - (fl : ℝ)) ((fl : ℝ) + 1 - α)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_dist : ∀ z : ℤ, δ ≤ |α - (z : ℝ)| := by
    intro z
    by_cases hz : z ≤ fl
    · have hzR : (z : ℝ) ≤ (fl : ℝ) := by exact_mod_cast hz
      have h2 : δ ≤ α - (fl : ℝ) := min_le_left _ _
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hz' : fl + 1 ≤ z := by omega
      have hzR : (fl : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz'
      have h2 : δ ≤ (fl : ℝ) + 1 - α := min_le_right _ _
      rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  set N : ℕ := max N0 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_inv : 1 / (N : ℝ) < δ := by
    have hgt : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 2)
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  let bin : Fin (N + 1) → Fin N := fun k =>
    ⟨Int.toNat ⌊(N : ℝ) * Int.fract ((k.val : ℝ) * α)⌋, by
      have hfr0 : 0 ≤ Int.fract ((k.val : ℝ) * α) := Int.fract_nonneg _
      have hfr1 : Int.fract ((k.val : ℝ) * α) < 1 := Int.fract_lt_one _
      have h0 : (0 : ℝ) ≤ (N : ℝ) * Int.fract ((k.val : ℝ) * α) := mul_nonneg hN_pos.le hfr0
      have hlt : (N : ℝ) * Int.fract ((k.val : ℝ) * α) < (N : ℝ) := by nlinarith
      have hfl0 : 0 ≤ ⌊(N : ℝ) * Int.fract ((k.val : ℝ) * α)⌋ := Int.floor_nonneg.mpr h0
      have hfllt : ⌊(N : ℝ) * Int.fract ((k.val : ℝ) * α)⌋ < (N : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      omega⟩
  obtain ⟨i, j, hij_ne, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  obtain ⟨u, v, huv_lt, hbin_uv⟩ :
      ∃ u v : Fin (N + 1), u.val < v.val ∧ bin u = bin v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with h | h
    · exact ⟨i, j, h, hbin_eq⟩
    · exact ⟨j, i, h, hbin_eq.symm⟩
  let q₀ : ℕ := v.val - u.val
  have hq₀_pos : 1 ≤ q₀ := by change 1 ≤ v.val - u.val; omega
  let p₀Z : ℤ := ⌊(v.val : ℝ) * α⌋ - ⌊(u.val : ℝ) * α⌋
  have hdiff_lt : |(q₀ : ℝ) * α - (p₀Z : ℝ)| < 1 / (N : ℝ) := by
    have hEq : (q₀ : ℝ) * α - (p₀Z : ℝ) =
        Int.fract ((v.val : ℝ) * α) - Int.fract ((u.val : ℝ) * α) := by
      simp only [q₀, p₀Z, Int.fract, Int.cast_sub, Nat.cast_sub (le_of_lt huv_lt)]
      ring
    rw [hEq]
    set bu : ℤ := ⌊(N : ℝ) * Int.fract ((u.val : ℝ) * α)⌋
    set bv : ℤ := ⌊(N : ℝ) * Int.fract ((v.val : ℝ) * α)⌋
    have hbu0 : 0 ≤ bu := Int.floor_nonneg.mpr (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have hbv0 : 0 ≤ bv := Int.floor_nonneg.mpr (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have hbu_eq : bu = bv := by
      have hval : (bin u).val = (bin v).val := congr_arg Fin.val hbin_uv
      change bu.toNat = bv.toNat at hval
      omega
    have hu_lo : (bu : ℝ) ≤ (N : ℝ) * Int.fract ((u.val : ℝ) * α) := Int.floor_le _
    have hu_hi : (N : ℝ) * Int.fract ((u.val : ℝ) * α) < (bu : ℝ) + 1 := Int.lt_floor_add_one _
    have hv_lo : (bu : ℝ) ≤ (N : ℝ) * Int.fract ((v.val : ℝ) * α) := hbu_eq ▸ Int.floor_le _
    have hv_hi : (N : ℝ) * Int.fract ((v.val : ℝ) * α) < (bu : ℝ) + 1 :=
      hbu_eq ▸ Int.lt_floor_add_one _
    rw [abs_lt]
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    constructor
    · rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_right₀ hN_pos]
      have : (N : ℝ) * (-(1 / (N : ℝ)) + Int.fract ((u.val : ℝ) * α)) =
          -1 + (N : ℝ) * Int.fract ((u.val : ℝ) * α) := by field_simp [hN_ne]
      linarith
    · rw [sub_lt_iff_lt_add, ← mul_lt_mul_iff_right₀ hN_pos]
      have : (N : ℝ) * (1 / (N : ℝ) + Int.fract ((u.val : ℝ) * α)) =
          1 + (N : ℝ) * Int.fract ((u.val : ℝ) * α) := by field_simp [hN_ne]
      linarith
  have hp₀_pos : 1 ≤ p₀Z := by
    have h1 : (1 : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hq₀R : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pos
    have hlt := (abs_lt.mp hdiff_lt).2
    have hp0R : (0 : ℝ) < (p₀Z : ℝ) := by nlinarith
    have hp0Z : 0 < p₀Z := by exact_mod_cast hp0R
    omega
  lift p₀Z to ℕ using (by omega) with p₀ hp₀_eq
  have hp₀_nat : 1 ≤ p₀ := by omega
  rw [Int.cast_natCast] at hdiff_lt
  let g : ℕ := Nat.gcd p₀ q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p₀ (by omega)
  let p : ℕ := p₀ / g
  let q : ℕ := q₀ / g
  have hp_mul : p * g = p₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left p₀ q₀)
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right p₀ q₀)
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hp_pos : 1 ≤ p := by
    by_contra h0; push Not at h0
    have hp0 : p = 0 := Nat.lt_one_iff.mp h0
    rw [hp0, zero_mul] at hp_mul; omega
  have hq_pos : 1 ≤ q := by
    by_contra h0; push Not at h0
    have hq0 : q = 0 := Nat.lt_one_iff.mp h0
    rw [hq0, zero_mul] at hq_mul; omega
  have hred_lt : |(q : ℝ) * α - (p : ℝ)| < 1 / (N : ℝ) := by
    have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hgR_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hfact : (q₀ : ℝ) * α - (p₀ : ℝ) = (g : ℝ) * ((q : ℝ) * α - (p : ℝ)) := by
      have hpR : (p₀ : ℝ) = (p : ℝ) * (g : ℝ) := by exact_mod_cast hp_mul.symm
      have hqR : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
      rw [hpR, hqR]; ring
    rw [hfact, abs_mul, abs_of_pos hgR_pos] at hdiff_lt
    have : |(q : ℝ) * α - (p : ℝ)| ≤ (g : ℝ) * |(q : ℝ) * α - (p : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) hgR_ge1
    linarith
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt; push Not at hlt
    have hq1 : q = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) hq_pos
    rw [hq1, Nat.cast_one, one_mul] at hred_lt
    have hdist := hδ_dist (p : ℤ)
    rw [Int.cast_natCast] at hdist
    linarith
  let r : ℕ := p ^ 2 / q + 1
  have hr_pos : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hq_ndvd : ¬ (q ∣ p ^ 2) := by
    intro hdvd
    have hcop2 : Nat.Coprime (p ^ 2) q := hcop.pow_left 2
    have h1 : q ∣ 1 := hcop2.symm.dvd_of_dvd_mul_left (by simpa using hdvd)
    have : q ≤ 1 := Nat.le_of_dvd one_pos h1
    omega
  have hmod_pos : 0 < p ^ 2 % q := Nat.pos_of_ne_zero fun h0 => hq_ndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : p ^ 2 % q < q := Nat.mod_lt _ (by omega)
  have hqr_sub : q * r = p ^ 2 + (q - p ^ 2 % q) := by
    have hdiv := Nat.div_add_mod (p ^ 2) q
    change q * (p ^ 2 / q + 1) = p ^ 2 + (q - p ^ 2 % q)
    rw [mul_add, mul_one]
    omega
  have hdisc : p ^ 2 < q * r := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_mul_f : (q : ℝ) * ((q : ℝ) * α ^ 2 - 2 * (p : ℝ) * α + (r : ℝ)) =
      ((q : ℝ) * α - (p : ℝ)) ^ 2 + ((q * r : ℕ) - (p ^ 2 : ℕ) : ℝ) := by
    push_cast; ring
  have hrem_lo : (1 : ℝ) ≤ ((q * r : ℕ) - (p ^ 2 : ℕ) : ℝ) := by
    have : (p ^ 2 : ℕ) + 1 ≤ q * r := by omega
    have hR : ((p ^ 2 : ℕ) : ℝ) + 1 ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hrem_hi : ((q * r : ℕ) - (p ^ 2 : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
    have : q * r ≤ p ^ 2 + (q - 1) := by omega
    have hR : ((q * r : ℕ) : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) + ((q : ℝ) - 1) := by
      have h1 : (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [h1]; exact_mod_cast this
    linarith
  have hsq_lt_one : ((q : ℝ) * α - (p : ℝ)) ^ 2 < 1 := by
    have hinv_lt1 : 1 / (N : ℝ) < 1 := by
      rw [div_lt_one hN_pos]
      exact_mod_cast (show 1 < N by omega)
    have habs : |(q : ℝ) * α - (p : ℝ)| < 1 := lt_trans hred_lt hinv_lt1
    nlinarith [sq_abs ((q : ℝ) * α - (p : ℝ)), abs_nonneg ((q : ℝ) * α - (p : ℝ))]
  refine ⟨p, q, r, hq_ge2, hp_pos, hr_pos, hdisc, ?_, ?_⟩
  · have hpos : 0 < (q : ℝ) * ((q : ℝ) * α ^ 2 - 2 * (p : ℝ) * α + (r : ℝ)) := by
      rw [hq_mul_f]; nlinarith [sq_nonneg ((q : ℝ) * α - (p : ℝ))]
    exact pos_of_mul_pos_right hpos hqR_pos.le
  · have hlt : (q : ℝ) * ((q : ℝ) * α ^ 2 - 2 * (p : ℝ) * α + (r : ℝ)) < (q : ℝ) * 1 := by
      rw [hq_mul_f]; linarith
    exact lt_of_mul_lt_mul_left hlt hqR_pos.le

/-- Univariate `(1 + X)^m * (q X² - 2 p X + r)` coefficient nonnegativity
    by pure integer square completion (zero real analysis!). -/
private theorem poincare_meissner_unit_coeffs (p q r : ℕ)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hdisc : p ^ 2 < q * r) :
    let m := 4 * q * r * (q + r) + 2 * p + 2
    ∀ k : ℕ, 0 ≤
      (if k = 0 then (r : ℤ)
       else if k = 1 then (r : ℤ) * (m : ℤ) - 2 * (p : ℤ)
       else (q : ℤ) * (Nat.choose m (k - 2) : ℤ) -
            2 * (p : ℤ) * (Nat.choose m (k - 1) : ℤ) +
            (r : ℤ) * (Nat.choose m k : ℤ)) := by
  intro m k
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [one_ne_zero, ↓reduceIte]
      have hm_ge : 2 * p ≤ m := by omega
      have h1 : (2 * p : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge
      have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      nlinarith
    · simp only [hk0, hk1, ↓reduceIte]
      have hk_ge2 : 2 ≤ k := by omega
      by_cases hkm : k ≤ m
      · have hpos_mul : (0 : ℤ) < (k : ℤ) * ((m - k + 2 : ℕ) : ℤ) := by positivity
        have hbin1 : (m.choose (k - 2) : ℤ) * ((m - k + 2 : ℕ) : ℤ) =
            (m.choose (k - 1) : ℤ) * ((k - 1 : ℕ) : ℤ) := by
          have h := Nat.choose_succ_right_eq m (k - 2)
          have h1 : k - 2 + 1 = k - 1 := by omega
          have h2 : m - (k - 2) = m - k + 2 := by omega
          rw [h1, h2] at h
          exact_mod_cast h.symm
        have hbin2 : (m.choose k : ℤ) * (k : ℤ) =
            (m.choose (k - 1) : ℤ) * ((m - k + 1 : ℕ) : ℤ) := by
          have h := Nat.choose_succ_right_eq m (k - 1)
          have h1 : k - 1 + 1 = k := by omega
          have h2 : m - (k - 1) = m - k + 1 := by omega
          rw [h1, h2] at h
          exact_mod_cast h
        set x : ℤ := (k : ℤ)
        set y : ℤ := ((m - k + 2 : ℕ) : ℤ)
        have hxy : x + y = (m : ℤ) + 2 := by simp only [x, y]; omega
        have hkm1 : ((k - 1 : ℕ) : ℤ) = x - 1 := by simp only [x]; omega
        have hmk1 : ((m - k + 1 : ℕ) : ℤ) = y - 1 := by simp only [y]; omega
        have hfactor :
            (k : ℤ) * ((m - k + 2 : ℕ) : ℤ) *
              ((q : ℤ) * (m.choose (k - 2) : ℤ) -
               2 * (p : ℤ) * (m.choose (k - 1) : ℤ) +
               (r : ℤ) * (m.choose k : ℤ)) =
            (m.choose (k - 1) : ℤ) *
              ((q : ℤ) * x * (x - 1) - 2 * (p : ℤ) * x * y + (r : ℤ) * y * (y - 1)) := by
          have h1 : (k : ℤ) * ((m - k + 2 : ℕ) : ℤ) * ((q : ℤ) * (m.choose (k - 2) : ℤ)) =
              (q : ℤ) * x * ((m.choose (k - 2) : ℤ) * ((m - k + 2 : ℕ) : ℤ)) := by
            simp only [x]; ring
          have h2 : (k : ℤ) * ((m - k + 2 : ℕ) : ℤ) * ((r : ℤ) * (m.choose k : ℤ)) =
              (r : ℤ) * y * ((m.choose k : ℤ) * (k : ℤ)) := by
            simp only [y]; ring
          calc (k : ℤ) * ((m - k + 2 : ℕ) : ℤ) *
                ((q : ℤ) * (m.choose (k - 2) : ℤ) -
                 2 * (p : ℤ) * (m.choose (k - 1) : ℤ) +
                 (r : ℤ) * (m.choose k : ℤ))
              = (k : ℤ) * ((m - k + 2 : ℕ) : ℤ) * ((q : ℤ) * (m.choose (k - 2) : ℤ)) -
                2 * (p : ℤ) * x * y * (m.choose (k - 1) : ℤ) +
                (k : ℤ) * ((m - k + 2 : ℕ) : ℤ) * ((r : ℤ) * (m.choose k : ℤ)) := by
                  simp only [x, y]; ring
            _ = (q : ℤ) * x * ((m.choose (k - 1) : ℤ) * (x - 1)) -
                2 * (p : ℤ) * x * y * (m.choose (k - 1) : ℤ) +
                (r : ℤ) * y * ((m.choose (k - 1) : ℤ) * (y - 1)) := by
                  rw [h1, h2, hbin1, hbin2, hkm1, hmk1]
            _ = (m.choose (k - 1) : ℤ) *
                ((q : ℤ) * x * (x - 1) - 2 * (p : ℤ) * x * y + (r : ℤ) * y * (y - 1)) := by
                  ring
        -- Fast linear/explicit integer square completion (zero degree-4 nlinarith!)
        have hbrack : 0 ≤ (q : ℤ) * x * (x - 1) - 2 * (p : ℤ) * x * y + (r : ℤ) * y * (y - 1) := by
          set Δ : ℤ := (q : ℤ) * (r : ℤ) - (p : ℤ) ^ 2
          have hΔ : 1 ≤ Δ := by
            have hdiscZ : (p : ℤ) ^ 2 < (q : ℤ) * (r : ℤ) := by exact_mod_cast hdisc
            omega
          have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
          have hrZ : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
          have hx0 : 0 ≤ x := by simp only [x]; omega
          have hy0 : 0 ≤ y := by simp only [y]; omega
          have hquad_id :
              2 * (q : ℤ) * (r : ℤ) * ((q : ℤ) * x ^ 2 - 2 * (p : ℤ) * x * y + (r : ℤ) * y ^ 2) =
              (r : ℤ) * ((q : ℤ) * x - (p : ℤ) * y) ^ 2 +
              (q : ℤ) * ((r : ℤ) * y - (p : ℤ) * x) ^ 2 +
              Δ * ((r : ℤ) * y ^ 2 + (q : ℤ) * x ^ 2) := by
            simp only [Δ]; ring
          have hsq1 : 0 ≤ (r : ℤ) * ((q : ℤ) * x - (p : ℤ) * y) ^ 2 :=
            mul_nonneg (by omega) (sq_nonneg _)
          have hsq2 : 0 ≤ (q : ℤ) * ((r : ℤ) * y - (p : ℤ) * x) ^ 2 :=
            mul_nonneg (by omega) (sq_nonneg _)
          have hsq3 : x ^ 2 + y ^ 2 ≤ (r : ℤ) * y ^ 2 + (q : ℤ) * x ^ 2 := by
            have h1 : x ^ 2 ≤ (q : ℤ) * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) hqZ
            have h2 : y ^ 2 ≤ (r : ℤ) * y ^ 2 := le_mul_of_one_le_left (sq_nonneg y) hrZ
            linarith
          have hsq4 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
            have : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
            linarith
          have hsq5 : x ^ 2 + y ^ 2 ≤ Δ * ((r : ℤ) * y ^ 2 + (q : ℤ) * x ^ 2) :=
            le_trans hsq3 (le_mul_of_one_le_left (by nlinarith [sq_nonneg x, sq_nonneg y]) hΔ)
          have hquad_lb :
              (x + y) ^ 2 ≤
              4 * (q : ℤ) * (r : ℤ) *
                ((q : ℤ) * x ^ 2 - 2 * (p : ℤ) * x * y + (r : ℤ) * y ^ 2) := by
            have h2id : 4 * (q : ℤ) * (r : ℤ) *
                ((q : ℤ) * x ^ 2 - 2 * (p : ℤ) * x * y + (r : ℤ) * y ^ 2) =
                2 * (2 * (q : ℤ) * (r : ℤ) *
                  ((q : ℤ) * x ^ 2 - 2 * (p : ℤ) * x * y + (r : ℤ) * y ^ 2)) := by ring
            rw [h2id, hquad_id]
            linarith
          have hlin_ub : (q : ℤ) * x + (r : ℤ) * y ≤ ((q : ℤ) + (r : ℤ)) * (x + y) := by
            have h1 : 0 ≤ (q : ℤ) * y := mul_nonneg (by omega) hy0
            have h2 : 0 ≤ (r : ℤ) * x := mul_nonneg (by omega) hx0
            linarith
          have hxy_ge : 4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) + (r : ℤ)) ≤ x + y := by
            rw [hxy]
            have : 4 * q * r * (q + r) ≤ m := by omega
            have hR : (4 * q * r * (q + r) : ℤ) ≤ (m : ℤ) := by exact_mod_cast this
            linarith
          have h4qr_pos : (0 : ℤ) < 4 * (q : ℤ) * (r : ℤ) := by positivity
          have hlin1 : 4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) * x + (r : ℤ) * y) ≤
              4 * (q : ℤ) * (r : ℤ) * (((q : ℤ) + (r : ℤ)) * (x + y)) :=
            mul_le_mul_of_nonneg_left hlin_ub h4qr_pos.le
          have hlin2 : 4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) + (r : ℤ)) * (x + y) ≤ (x + y) * (x + y) :=
            mul_le_mul_of_nonneg_right hxy_ge (by omega)
          have hmul_nn :
              0 ≤ 4 * (q : ℤ) * (r : ℤ) *
                ((q : ℤ) * x * (x - 1) - 2 * (p : ℤ) * x * y + (r : ℤ) * y * (y - 1)) := by
            have hsplit :
                (q : ℤ) * x * (x - 1) - 2 * (p : ℤ) * x * y + (r : ℤ) * y * (y - 1) =
                ((q : ℤ) * x ^ 2 - 2 * (p : ℤ) * x * y + (r : ℤ) * y ^ 2) -
                ((q : ℤ) * x + (r : ℤ) * y) := by ring
            rw [hsplit, mul_sub]
            have hsq_xy : (x + y) * (x + y) = (x + y) ^ 2 := (sq (x + y)).symm
            have hassoc : 4 * (q : ℤ) * (r : ℤ) * (((q : ℤ) + (r : ℤ)) * (x + y)) =
                4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) + (r : ℤ)) * (x + y) := by ring
            linarith
          exact nonneg_of_mul_nonneg_right hmul_nn h4qr_pos
        have hprod_nn : 0 ≤ (k : ℤ) * ((m - k + 2 : ℕ) : ℤ) *
            ((q : ℤ) * (m.choose (k - 2) : ℤ) -
             2 * (p : ℤ) * (m.choose (k - 1) : ℤ) +
             (r : ℤ) * (m.choose k : ℤ)) := by
          rw [hfactor]
          exact mul_nonneg (Nat.cast_nonneg _) hbrack
        exact nonneg_of_mul_nonneg_right hprod_nn hpos_mul
      · by_cases hkm1 : k = m + 1
        · subst hkm1
          have h1 : m + 1 - 2 = m - 1 := by omega
          have h2 : m + 1 - 1 = m := by omega
          rw [h1, h2, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : m < m + 1)]
          have hcm1 : m.choose (m - 1) = m := by
            rw [← Nat.choose_symm (by omega : m - 1 ≤ m),
                show m - (m - 1) = 1 by omega, Nat.choose_one_right]
          rw [hcm1]
          have hm_ge : 2 * p ≤ m := by omega
          have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
          have hmZ : (2 * p : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge
          push_cast
          nlinarith
        · by_cases hkm2 : k = m + 2
          · subst hkm2
            have h1 : m + 2 - 2 = m := by omega
            have h2 : m + 2 - 1 = m + 1 := by omega
            rw [h1, h2, Nat.choose_self,
                Nat.choose_eq_zero_of_lt (by omega : m < m + 1),
                Nat.choose_eq_zero_of_lt (by omega : m < m + 2)]
            simp
          · have hlt1 : m < k - 2 := by omega
            have hlt2 : m < k - 1 := by omega
            have hlt3 : m < k := by omega
            rw [Nat.choose_eq_zero_of_lt hlt1,
                Nat.choose_eq_zero_of_lt hlt2,
                Nat.choose_eq_zero_of_lt hlt3]
            simp

private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem poly_eval₂_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (x : ℝ) :
    Polynomial.eval₂ (Nat.castRingHom ℝ) x (∑ i ∈ s, f i) =
    ∑ i ∈ s, Polynomial.eval₂ (Nat.castRingHom ℝ) x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval₂_add, ih]

/-- **Bivariate Linear-Form Poincaré–Meissner Positivity Lemma:**
    For any positive-definite integer quadratic `f(X) = q X² - 2 p X + r`
    (`q, r ≥ 1`, `p² < q r`) and ANY `a, b ∈ ℕ_{>0}`, there exists `m ≥ 1`
    and a nonzero `P ∈ ℕ[X]` such that `(a + b x)^m * f(x) = P(x)` for all `x : ℝ`. -/
theorem bivariate_poincare_meissner (p q r a b : ℕ)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hdisc : p ^ 2 < q * r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ P : Polynomial ℕ, P ≠ 0 ∧
      ∀ x : ℝ,
        ((a : ℝ) + (b : ℝ) * x) ^ m * ((q : ℝ) * x ^ 2 - 2 * (p : ℝ) * x + (r : ℝ)) =
        Polynomial.eval₂ (Nat.castRingHom ℝ) x P := by
  set p' : ℕ := p * a * b
  set q' : ℕ := q * a ^ 2
  set r' : ℕ := r * b ^ 2
  have hq' : 1 ≤ q' := Nat.mul_pos hq (pow_pos ha 2)
  have hr' : 1 ≤ r' := Nat.mul_pos hr (pow_pos hb 2)
  have hdisc' : p' ^ 2 < q' * r' := by
    have h1 : p' ^ 2 = (a * b) ^ 2 * p ^ 2 := by simp only [p']; ring
    have h2 : q' * r' = (a * b) ^ 2 * (q * r) := by simp only [q', r']; ring
    have hab_pos : 0 < (a * b) ^ 2 := by positivity
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_left hdisc hab_pos
  set m : ℕ := 4 * q' * r' * (q' + r') + 2 * p' + 2
  have hm_ge2 : 2 ≤ m := by omega
  have hunit := poincare_meissner_unit_coeffs p' q' r' hq' hr' hdisc'
  let dZ : ℕ → ℤ := fun k =>
    if k = 0 then (r : ℤ) * (a : ℤ) ^ m
    else if k = 1 then
      (r : ℤ) * (m : ℤ) * (a : ℤ) ^ (m - 1) * (b : ℤ) - 2 * (p : ℤ) * (a : ℤ) ^ m
    else if k ≤ m then
      (q : ℤ) * (m.choose (k - 2) : ℤ) * (a : ℤ) ^ (m - (k - 2)) * (b : ℤ) ^ (k - 2) -
      2 * (p : ℤ) * (m.choose (k - 1) : ℤ) * (a : ℤ) ^ (m - (k - 1)) * (b : ℤ) ^ (k - 1) +
      (r : ℤ) * (m.choose k : ℤ) * (a : ℤ) ^ (m - k) * (b : ℤ) ^ k
    else if k = m + 1 then
      (q : ℤ) * (m : ℤ) * (a : ℤ) * (b : ℤ) ^ (m - 1) - 2 * (p : ℤ) * (b : ℤ) ^ m
    else if k = m + 2 then (q : ℤ) * (b : ℤ) ^ m
    else 0
  have haZ_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (show 0 < a by omega)
  have hbZ_pos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (show 0 < b by omega)
  have hdZ_nn : ∀ k : ℕ, 0 ≤ dZ k := by
    intro k
    have hk := hunit k
    by_cases hk0 : k = 0
    · subst hk0; simp only [dZ, ↓reduceIte]; positivity
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [dZ, one_ne_zero, ↓reduceIte]
        simp only [one_ne_zero, ↓reduceIte] at hk
        have hEq : (b : ℤ) * ((r : ℤ) * (m : ℤ) * (a : ℤ) ^ (m - 1) * (b : ℤ) -
            2 * (p : ℤ) * (a : ℤ) ^ m) =
            (a : ℤ) ^ (m - 1) * ((r' : ℤ) * (m : ℤ) - 2 * (p' : ℤ)) := by
          have ham : (a : ℤ) ^ m = (a : ℤ) ^ (m - 1) * (a : ℤ) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          rw [ham]; simp only [p', r']; push_cast; ring
        have hnn : 0 ≤ (b : ℤ) * ((r : ℤ) * (m : ℤ) * (a : ℤ) ^ (m - 1) * (b : ℤ) -
            2 * (p : ℤ) * (a : ℤ) ^ m) := by
          rw [hEq]; exact mul_nonneg (pow_nonneg haZ_pos.le _) hk
        exact nonneg_of_mul_nonneg_right hnn hbZ_pos
      · by_cases hkm : k ≤ m
        · simp only [dZ, hk0, hk1, hkm, ↓reduceIte]
          simp only [hk0, hk1, ↓reduceIte] at hk
          have hEq :
              (q : ℤ) * (m.choose (k - 2) : ℤ) * (a : ℤ) ^ (m - (k - 2)) * (b : ℤ) ^ (k - 2) -
              2 * (p : ℤ) * (m.choose (k - 1) : ℤ) * (a : ℤ) ^ (m - (k - 1)) * (b : ℤ) ^ (k - 1) +
              (r : ℤ) * (m.choose k : ℤ) * (a : ℤ) ^ (m - k) * (b : ℤ) ^ k =
              (a : ℤ) ^ (m - k) * (b : ℤ) ^ (k - 2) *
                ((q' : ℤ) * (m.choose (k - 2) : ℤ) -
                 2 * (p' : ℤ) * (m.choose (k - 1) : ℤ) +
                 (r' : ℤ) * (m.choose k : ℤ)) := by
            have ha2 : (a : ℤ) ^ (m - (k - 2)) = (a : ℤ) ^ (m - k) * (a : ℤ) ^ 2 := by
              rw [← pow_add]; congr 1; omega
            have ha1 : (a : ℤ) ^ (m - (k - 1)) = (a : ℤ) ^ (m - k) * (a : ℤ) := by
              rw [← pow_succ]; congr 1; omega
            have hb1 : (b : ℤ) ^ (k - 1) = (b : ℤ) ^ (k - 2) * (b : ℤ) := by
              rw [← pow_succ]; congr 1; omega
            have hb2 : (b : ℤ) ^ k = (b : ℤ) ^ (k - 2) * (b : ℤ) ^ 2 := by
              rw [← pow_add]; congr 1; omega
            rw [ha2, ha1, hb1, hb2]
            simp only [p', q', r']; push_cast; ring
          rw [hEq]
          exact mul_nonneg (mul_nonneg (pow_nonneg haZ_pos.le _) (pow_nonneg hbZ_pos.le _)) hk
        · by_cases hkm1 : k = m + 1
          · subst hkm1
            simp only [dZ, show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega,
              show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
            simp only [show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega, ↓reduceIte] at hk
            have h1 : m + 1 - 2 = m - 1 := by omega
            have h2 : m + 1 - 1 = m := by omega
            rw [h1, h2, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : m < m + 1)] at hk
            have hcm1 : m.choose (m - 1) = m := by
              rw [← Nat.choose_symm (by omega : m - 1 ≤ m),
                  show m - (m - 1) = 1 by omega, Nat.choose_one_right]
            rw [hcm1, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero] at hk
            have hEq : (a : ℤ) * ((q : ℤ) * (m : ℤ) * (a : ℤ) * (b : ℤ) ^ (m - 1) -
                2 * (p : ℤ) * (b : ℤ) ^ m) =
                (b : ℤ) ^ (m - 1) * ((q' : ℤ) * (m : ℤ) - 2 * (p' : ℤ)) := by
              have hbm : (b : ℤ) ^ m = (b : ℤ) ^ (m - 1) * (b : ℤ) := by
                conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
              rw [hbm]; simp only [p', q']; push_cast; ring
            have hnn : 0 ≤ (a : ℤ) * ((q : ℤ) * (m : ℤ) * (a : ℤ) * (b : ℤ) ^ (m - 1) -
                2 * (p : ℤ) * (b : ℤ) ^ m) := by
              rw [hEq]; exact mul_nonneg (pow_nonneg hbZ_pos.le _) hk
            exact nonneg_of_mul_nonneg_right hnn haZ_pos
          · by_cases hkm2 : k = m + 2
            · subst hkm2
              simp only [dZ, show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega,
                show ¬ (m + 2 ≤ m) by omega, show m + 2 ≠ m + 1 by omega, ↓reduceIte]
              positivity
            · simp only [dZ, hk0, hk1, hkm, hkm1, hkm2, ↓reduceIte]; rfl
  let P : Polynomial ℕ := ∑ k ∈ Finset.range (m + 3), Polynomial.monomial k (dZ k).toNat
  refine ⟨m, by omega, P, ?_, ?_⟩
  · intro hP0
    have hcoeff0 : P.coeff 0 = 0 := by rw [hP0]; simp
    have hcalc : P.coeff 0 = (dZ 0).toNat := by
      simp only [P, poly_coeff_sum, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [hcalc] at hcoeff0
    have hd0 : 0 < dZ 0 := by simp only [dZ, ↓reduceIte]; positivity
    omega
  · intro x
    have heval : Polynomial.eval₂ (Nat.castRingHom ℝ) x P =
        ∑ k ∈ Finset.range (m + 3), (dZ k : ℝ) * x ^ k := by
      simp only [P, poly_eval₂_sum, Polynomial.eval₂_monomial]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnn := hdZ_nn k
      have hcast : (((dZ k).toNat : ℕ) : ℝ) = (dZ k : ℝ) := by
        have h1 : ((dZ k).toNat : ℤ) = dZ k := Int.toNat_of_nonneg hnn
        exact_mod_cast h1
      simpa using congr_arg (· * x ^ k) hcast
    rw [heval]
    let term : ℕ → ℝ := fun j => (m.choose j : ℝ) * (a : ℝ) ^ (m - j) * ((b : ℝ) * x) ^ j
    have hbinom : ((a : ℝ) + (b : ℝ) * x) ^ m = ∑ j ∈ Finset.range (m + 1), term j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [term]; ring
    rw [hbinom]
    have hsplit : (∑ j ∈ Finset.range (m + 1), term j) *
        ((q : ℝ) * x ^ 2 - 2 * (p : ℝ) * x + (r : ℝ)) =
        (∑ j ∈ Finset.range (m + 1), (q : ℝ) * term j * x ^ 2) -
        (∑ j ∈ Finset.range (m + 1), 2 * (p : ℝ) * term j * x) +
        (∑ j ∈ Finset.range (m + 1), (r : ℝ) * term j) := by
      rw [mul_add, mul_sub, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    let f₂ : ℕ → ℝ := fun k =>
      if 2 ≤ k ∧ k ≤ m + 2 then (q : ℝ) * term (k - 2) * x ^ 2 else 0
    let f₁ : ℕ → ℝ := fun k =>
      if 1 ≤ k ∧ k ≤ m + 1 then 2 * (p : ℝ) * term (k - 1) * x else 0
    let f₀ : ℕ → ℝ := fun k =>
      if k ≤ m then (r : ℝ) * term k else 0
    have hsum2 : ∑ j ∈ Finset.range (m + 1), (q : ℝ) * term j * x ^ 2 =
        ∑ k ∈ Finset.range (m + 3), f₂ k := by
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ hEq; simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
      · intro j hj; refine ⟨j + 2, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro _ _; rfl
    have hsum1 : ∑ j ∈ Finset.range (m + 1), 2 * (p : ℝ) * term j * x =
        ∑ k ∈ Finset.range (m + 3), f₁ k := by
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ hEq; simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
      · intro j hj; refine ⟨j + 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro _ _; rfl
    have hsum0 : ∑ j ∈ Finset.range (m + 1), (r : ℝ) * term j =
        ∑ k ∈ Finset.range (m + 3), f₀ k := by
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ => k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro _ _ _ _ h; exact h
      · intro j hj; refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro _ _; rfl
    rw [hsum2, hsum1, hsum0, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < m + 3 := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [f₂, f₁, f₀, dZ, term, Nat.choose_zero_right, Nat.sub_zero, pow_zero,
        Nat.cast_one, one_mul, mul_one, show ¬ (2 ≤ 0 ∧ 0 ≤ m + 2) by omega,
        show ¬ (1 ≤ 0 ∧ 0 ≤ m + 1) by omega, show 0 ≤ m by omega, ↓reduceIte]
      push_cast; ring
    · by_cases hk1 : k = 1
      · subst hk1
        have h11 : 1 - 1 = 0 := rfl
        simp only [f₂, f₁, f₀, dZ, term, one_ne_zero, h11, Nat.choose_zero_right,
          Nat.choose_one_right, Nat.sub_zero, pow_zero, pow_one, Nat.cast_one,
          show ¬ (2 ≤ 1 ∧ 1 ≤ m + 2) by omega,
          show (1 ≤ 1 ∧ 1 ≤ m + 1) by omega,
          show (1 ≤ m) by omega, and_self, ↓reduceIte]
        push_cast; ring
      · by_cases hkm : k ≤ m
        · simp only [f₂, f₁, f₀, dZ, term, hk0, hk1, hkm,
            show (2 ≤ k ∧ k ≤ m + 2) by omega,
            show (1 ≤ k ∧ k ≤ m + 1) by omega, ↓reduceIte]
          rw [mul_pow, mul_pow, mul_pow]
          have hx2 : x ^ (k - 2) * x ^ 2 = x ^ k := by rw [← pow_add]; congr 1; omega
          have hx1 : x ^ (k - 1) * x = x ^ k := by rw [← pow_succ]; congr 1; omega
          push_cast
          calc (q : ℝ) * ((m.choose (k - 2) : ℝ) * (a : ℝ) ^ (m - (k - 2)) *
                ((b : ℝ) ^ (k - 2) * x ^ (k - 2))) * x ^ 2 -
                2 * (p : ℝ) * ((m.choose (k - 1) : ℝ) * (a : ℝ) ^ (m - (k - 1)) *
                ((b : ℝ) ^ (k - 1) * x ^ (k - 1))) * x +
                (r : ℝ) * ((m.choose k : ℝ) * (a : ℝ) ^ (m - k) * ((b : ℝ) ^ k * x ^ k))
              = (q : ℝ) * (m.choose (k - 2) : ℝ) * (a : ℝ) ^ (m - (k - 2)) * (b : ℝ) ^ (k - 2) *
                  (x ^ (k - 2) * x ^ 2) -
                2 * (p : ℝ) * (m.choose (k - 1) : ℝ) * (a : ℝ) ^ (m - (k - 1)) * (b : ℝ) ^ (k - 1) *
                  (x ^ (k - 1) * x) +
                (r : ℝ) * (m.choose k : ℝ) * (a : ℝ) ^ (m - k) * (b : ℝ) ^ k * x ^ k := by ring
            _ = _ := by rw [hx2, hx1]; ring
        · by_cases hkm1 : k = m + 1
          · subst hkm1
            have h1 : m + 1 - 2 = m - 1 := by omega
            have h2 : m + 1 - 1 = m := by omega
            have hcm1 : m.choose (m - 1) = m := by
              rw [← Nat.choose_symm (by omega : m - 1 ≤ m),
                  show m - (m - 1) = 1 by omega, Nat.choose_one_right]
            simp only [f₂, f₁, f₀, dZ, term,
              show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega,
              show ¬ (m + 1 ≤ m) by omega,
              show (2 ≤ m + 1 ∧ m + 1 ≤ m + 2) by omega,
              show (1 ≤ m + 1 ∧ m + 1 ≤ m + 1) by omega, ↓reduceIte,
              h1, h2, hcm1, Nat.choose_self, Nat.sub_self, show m - (m - 1) = 1 by omega,
              pow_zero, pow_one, Nat.cast_one]
            rw [mul_pow, mul_pow]
            have hx2 : x ^ (m - 1) * x ^ 2 = x ^ (m + 1) := by
              rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
            have hx1 : x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
            push_cast
            calc (q : ℝ) * ((m : ℝ) * (a : ℝ) * ((b : ℝ) ^ (m - 1) * x ^ (m - 1))) * x ^ 2 -
                  2 * (p : ℝ) * (1 * 1 * ((b : ℝ) ^ m * x ^ m)) * x + 0
                = (q : ℝ) * (m : ℝ) * (a : ℝ) * (b : ℝ) ^ (m - 1) * (x ^ (m - 1) * x ^ 2) -
                  2 * (p : ℝ) * (b : ℝ) ^ m * (x ^ m * x) := by ring
              _ = _ := by rw [hx2, hx1]; ring
          · have hkm2 : k = m + 2 := by omega
            subst hkm2
            have h1 : m + 2 - 2 = m := by omega
            simp only [f₂, f₁, f₀, dZ, term,
              show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega,
              show ¬ (m + 2 ≤ m) by omega, show m + 2 ≠ m + 1 by omega,
              show (2 ≤ m + 2 ∧ m + 2 ≤ m + 2) by omega,
              show ¬ (1 ≤ m + 2 ∧ m + 2 ≤ m + 1) by omega, ↓reduceIte,
              h1, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one]
            rw [mul_pow]
            have hx2 : x ^ m * x ^ 2 = x ^ (m + 2) := (pow_add x m 2).symm
            push_cast
            calc (q : ℝ) * (1 * 1 * ((b : ℝ) ^ m * x ^ m)) * x ^ 2 - 0 + 0
                = (q : ℝ) * (b : ℝ) ^ m * (x ^ m * x ^ 2) := by ring
              _ = _ := by rw [hx2]

/-- Core indexed form of Theorem A. -/
private theorem universal_common_atom_idx (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {α : ℝ} (hα : α ∈ N) (hαN : ∀ n : ℕ, (n : ℝ) ≠ α) :
    ∃ i : I, ∀ (a b : ℕ) (ha : 0 < a) (hb : 0 < b),
      1 ≤ freeVal e i ⟨(a : ℝ) + (b : ℝ) * α, lin_comb_mem h1 hmul hplus1 ha hb hα⟩ := by
  have hα1 : 1 < α := lt_of_le_of_ne (hge1 α hα) (fun heq => hαN 1 (by simpa using heq))
  obtain ⟨p, q, r, hq2, hp1, hr1, hdisc, hf_pos, hf_lt1⟩ :=
    exists_sub_one_pos_quadratic α hα1 hαN
  obtain ⟨m₀, hm₀1, P₀, hP₀_ne, hP₀_eq⟩ :=
    bivariate_poincare_meissner p q r 1 1 (by omega) hr1 hdisc (by norm_num) (by norm_num)
  have hP₀_mem : Polynomial.eval₂ (Nat.castRingHom ℝ) α P₀ ∈ N :=
    horner_semiring_lemma N h1 hmul hplus1 hα hP₀_ne
  let M := realSubmonoid N h1 hmul
  have h1α_mem : 1 + α ∈ N := by
    convert lin_comb_mem h1 hmul hplus1 (a := 1) (b := 1) (by norm_num) (by norm_num) hα using 1
    norm_num
  let x₀ : M := ⟨1 + α, h1α_mem⟩
  let y₀ : M := ⟨Polynomial.eval₂ (Nat.castRingHom ℝ) α P₀, hP₀_mem⟩
  have hnot_le : ¬ ∀ i : I, freeVal e i (x₀ ^ m₀) ≤ freeVal e i y₀ := by
    intro hle
    have hdiv_mem : y₀.val / (x₀ ^ m₀).val ∈ N := div_mem_of_freeVal_le hge1 e hle
    have hval_eq : y₀.val / (x₀ ^ m₀).val = (q : ℝ) * α ^ 2 - 2 * (p : ℝ) * α + (r : ℝ) := by
      have hx0_pos : (0 : ℝ) < (1 + α) ^ m₀ := by positivity
      have hpow : (x₀ ^ m₀).val = (1 + α) ^ m₀ := by simp [x₀]
      rw [hpow]
      have hP0 := hP₀_eq α
      simp only [Nat.cast_one, one_mul] at hP0
      have hy0 : y₀.val = (1 + α) ^ m₀ * ((q : ℝ) * α ^ 2 - 2 * (p : ℝ) * α + (r : ℝ)) :=
        hP0.symm
      rw [hy0, mul_div_cancel_left₀ _ hx0_pos.ne']
    rw [hval_eq] at hdiv_mem
    linarith [hge1 _ hdiv_mem]
  push Not at hnot_le
  obtain ⟨i, hi_lt⟩ := hnot_le
  rw [freeVal_pow] at hi_lt
  refine ⟨i, fun a b ha hb => ?_⟩
  obtain ⟨m, hm1, P, hP_ne, hP_eq⟩ :=
    bivariate_poincare_meissner p q r a b (by omega) hr1 hdisc ha hb
  have hP_mem : Polynomial.eval₂ (Nat.castRingHom ℝ) α P ∈ N :=
    horner_semiring_lemma N h1 hmul hplus1 hα hP_ne
  let xab : M := ⟨(a : ℝ) + (b : ℝ) * α, lin_comb_mem h1 hmul hplus1 ha hb hα⟩
  let yP : M := ⟨Polynomial.eval₂ (Nat.castRingHom ℝ) α P, hP_mem⟩
  have hcross : xab ^ m * y₀ = x₀ ^ m₀ * yP := by
    apply Subtype.ext
    change ((a : ℝ) + (b : ℝ) * α) ^ m * Polynomial.eval₂ (Nat.castRingHom ℝ) α P₀ =
      (1 + α) ^ m₀ * Polynomial.eval₂ (Nat.castRingHom ℝ) α P
    have h1' := hP₀_eq α
    simp only [Nat.cast_one, one_mul] at h1'
    rw [← h1', ← hP_eq α]
    ring
  have hv := congr_arg (freeVal e i) hcross
  rw [freeVal_mul, freeVal_mul, freeVal_pow, freeVal_pow] at hv
  by_contra h0
  change ¬ 1 ≤ freeVal e i xab at h0
  have hv0 : freeVal e i xab = 0 := by omega
  rw [hv0, mul_zero, zero_add] at hv
  omega

/-- **Theorem A (`universal_common_atom`):**
    For ANY free commutative multiplicative submonoid `N ⊆ ℝ_{≥ 1}` with
    `1 ∈ N` closed under `x ↦ x + 1` (with ZERO discreteness or local
    finiteness assumed!) and ANY `α ∈ N \ ℕ_{>0}`, there exists an atom
    `π ∈ P_N` dividing `a + b * α` in `N` for ALL `a, b ∈ ℤ_{>0}`. -/
theorem universal_common_atom (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {α : ℝ} (hα : α ∈ N) (hαN : ∀ n : ℕ, (n : ℝ) ≠ α) :
    ∃ π ∈ N, IsAtomIn N π ∧
      ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, π * q = (a : ℝ) + (b : ℝ) * α := by
  obtain ⟨i, hi⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hα hαN
  refine ⟨(freeAtom e i).val, (freeAtom e i).property, freeAtom_isAtom e i, fun a b ha hb => ?_⟩
  exact dvd_atom_of_freeVal_pos hge1 e i (hi a b ha hb)

/-! ### 3. Theorem B: Complete Elimination of the Boundary `x_0 = φ` -/

/-- **Theorem B1 (`phi_not_mem_of_gap`):**
    For any free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}`, if `N ∩ (1, 3 - φ] = ∅`,
    then `φ ∉ N`. Zero assumption that `N ⊆ ℤ[φ]`! -/
theorem phi_not_mem_of_gap (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hgap : ∀ x ∈ N, 1 < x → 3 - goldenPhi < x) :
    goldenPhi ∉ N := by
  intro hφ
  let M := realSubmonoid N h1 hmul
  have hsq : goldenPhi ^ 2 = goldenPhi + 1 := goldenPhi_sq
  have hφ_not_nat : ∀ n : ℕ, (n : ℝ) ≠ goldenPhi :=
    not_mem_nat_of_btwn (n := 1) (by simpa using one_lt_goldenPhi)
      (by simpa using goldenPhi_lt_two)
  have hφ_atom : IsAtomIn N goldenPhi := by
    refine ⟨hφ, (ne_of_gt one_lt_goldenPhi), fun u hu v hv huv => ?_⟩
    by_contra hneither
    push Not at hneither
    have hu1 : 1 < u := lt_of_le_of_ne (hge1 u hu) (Ne.symm hneither.1)
    have hv1 : 1 < v := lt_of_le_of_ne (hge1 v hv) (Ne.symm hneither.2)
    have hug : 3 - goldenPhi < u := hgap u hu hu1
    have hvg : 3 - goldenPhi < v := hgap v hv hv1
    have hprod : (3 - goldenPhi) ^ 2 < u * v := by
      have hpos : 0 < 3 - goldenPhi := by linarith [one_lt_three_sub_phi]
      nlinarith
    linarith [three_sub_phi_sq_gt_phi]
  obtain ⟨iφ, hiφ⟩ := exists_idx_of_isAtom e hφ_atom
  have hφ_val : (freeAtom e iφ).val = goldenPhi := congr_arg Subtype.val hiφ
  let mφ : M := ⟨goldenPhi, hφ⟩
  have hvφ_φ : freeVal e iφ mφ = 1 := by
    rw [show mφ = freeAtom e iφ from hiφ.symm, freeVal_freeAtom_self]
  -- Step 1: Common atom for α = φ is φ itself (via 1 + φ = φ²)
  obtain ⟨i₁, hi₁⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hφ hφ_not_nat
  have hi₁_eq : i₁ = iφ := by
    have h11 := hi₁ 1 1 (by norm_num) (by norm_num)
    have heq : (⟨((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * goldenPhi,
        lin_comb_mem h1 hmul hplus1 (by norm_num) (by norm_num) hφ⟩ : M) = mφ ^ 2 := by
      apply Subtype.ext; change ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * goldenPhi = goldenPhi ^ 2
      push_cast; linarith
    rw [heq, freeVal_pow] at h11
    have hpos : 1 ≤ freeVal e i₁ (freeAtom e iφ) := by
      rw [hiφ]; change 1 ≤ freeVal e i₁ mφ; omega
    exact eq_idx_of_freeVal_pos_atom e hpos
  subst hi₁_eq
  -- 2 + φ = φ * √5 ⇒ √5 ∈ N; 3 + φ = φ * (3φ - 2) ⇒ 3φ - 2, 3φ - 1 ∈ N
  have hs5_mem : Real.sqrt 5 ∈ N := by
    have h21 := hi₁ 2 1 (by norm_num) (by norm_num)
    have hdiv := div_atom_pow_mem_of_le hge1 e i₁ 1 h21
    rw [pow_one, hφ_val] at hdiv
    have hEq : (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * goldenPhi) / goldenPhi = Real.sqrt 5 := by
      rw [div_eq_iff goldenPhi_pos.ne']
      have hs5 : Real.sqrt 5 = 2 * goldenPhi - 1 := sqrt5_eq_two_phi_sub_one
      push_cast; nlinarith
    rwa [hEq] at hdiv
  have h3φ2_mem : 3 * goldenPhi - 2 ∈ N := by
    have h31 := hi₁ 3 1 (by norm_num) (by norm_num)
    have hdiv := div_atom_pow_mem_of_le hge1 e i₁ 1 h31
    rw [pow_one, hφ_val] at hdiv
    have hEq : (((3 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * goldenPhi) / goldenPhi = 3 * goldenPhi - 2 := by
      rw [div_eq_iff goldenPhi_pos.ne']
      push_cast; nlinarith
    rwa [hEq] at hdiv
  have h3φ1_mem : 3 * goldenPhi - 1 ∈ N := by
    convert hplus1 _ h3φ2_mem using 1; ring
  have h2_mem : (2 : ℝ) ∈ N := by simpa using mem_nat_of_plus1 h1 hplus1 2 (by norm_num)
  have hv2 : freeVal e i₁ ⟨2, h2_mem⟩ = 0 := by
    by_contra hne
    have hdiv := div_atom_pow_mem_of_le hge1 e i₁ 1 (by omega : 1 ≤ freeVal e i₁ ⟨2, h2_mem⟩)
    rw [pow_one, hφ_val] at hdiv
    have hgt := hgap _ hdiv one_lt_two_div_phi
    linarith [two_div_phi_lt_three_sub_phi]
  have hvs5 : freeVal e i₁ ⟨Real.sqrt 5, hs5_mem⟩ = 0 := by
    by_contra hne
    have hdiv := div_atom_pow_mem_of_le hge1 e i₁ 1
      (by omega : 1 ≤ freeVal e i₁ ⟨Real.sqrt 5, hs5_mem⟩)
    rw [pow_one, hφ_val, sqrt5_div_phi_eq] at hdiv
    have hgt := hgap _ hdiv one_lt_three_sub_phi
    linarith
  -- Step 2: Common atom for α = √5 is ALSO φ (via 2 + √5 = φ³)
  have hs5_not_nat : ∀ n : ℕ, (n : ℝ) ≠ Real.sqrt 5 :=
    not_mem_nat_of_btwn (n := 2) (by simpa using sqrt5_gt_two) (by simpa using sqrt5_lt_three)
  obtain ⟨i₂, hi₂⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hs5_mem hs5_not_nat
  have hi₂_eq : i₂ = i₁ := by
    have h21 := hi₂ 2 1 (by norm_num) (by norm_num)
    have heq : (⟨((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * Real.sqrt 5,
        lin_comb_mem h1 hmul hplus1 (by norm_num) (by norm_num) hs5_mem⟩ : M) = mφ ^ 3 := by
      apply Subtype.ext
      change ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * Real.sqrt 5 = goldenPhi ^ 3
      have hs5 := sqrt5_eq_two_phi_sub_one
      push_cast; nlinarith
    rw [heq, freeVal_pow] at h21
    have hpos : 1 ≤ freeVal e i₂ (freeAtom e i₁) := by
      rw [hiφ]; change 1 ≤ freeVal e i₂ mφ; omega
    exact eq_idx_of_freeVal_pos_atom e hpos
  subst hi₂_eq
  -- At (1, 3): 1 + 3√5 = 2 * (3φ - 1) ⇒ v_φ(3φ - 1) ≥ 1 ⇒ 4 - φ, 5 - φ ∈ N
  have h13 := hi₂ 1 3 (by norm_num) (by norm_num)
  have h13_eq : (⟨((1 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * Real.sqrt 5,
      lin_comb_mem h1 hmul hplus1 (by norm_num) (by norm_num) hs5_mem⟩ : M) =
      ⟨2, h2_mem⟩ * ⟨3 * goldenPhi - 1, h3φ1_mem⟩ := by
    apply Subtype.ext
    change ((1 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * Real.sqrt 5 = 2 * (3 * goldenPhi - 1)
    push_cast; linarith [sqrt5_eq_two_phi_sub_one]
  rw [h13_eq, freeVal_mul, hv2, zero_add] at h13
  have h4φ_mem : 4 - goldenPhi ∈ N := by
    have hdiv := div_atom_pow_mem_of_le hge1 e i₂ 1 h13
    rw [pow_one, hφ_val] at hdiv
    have hEq : (3 * goldenPhi - 1) / goldenPhi = 4 - goldenPhi := by
      rw [div_eq_iff goldenPhi_pos.ne']; nlinarith
    rwa [hEq] at hdiv
  have h5φ_mem : 5 - goldenPhi ∈ N := by
    convert hplus1 _ h4φ_mem using 1; ring
  -- Step 3: φ² * ((4 - φ)(5 - φ) + 1) = 2 * (7 + 3φ) ⇒ v_φ(7 + 3φ) ≥ 2
  have h22_mem : (4 - goldenPhi) * (5 - goldenPhi) + 1 ∈ N :=
    hplus1 _ (hmul _ h4φ_mem _ h5φ_mem)
  have h73_mem : ((7 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * goldenPhi ∈ N :=
    lin_comb_mem h1 hmul hplus1 (by norm_num) (by norm_num) hφ
  have hstep3 : mφ ^ 2 * ⟨(4 - goldenPhi) * (5 - goldenPhi) + 1, h22_mem⟩ =
      ⟨2, h2_mem⟩ * ⟨((7 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * goldenPhi, h73_mem⟩ := by
    apply Subtype.ext
    change goldenPhi ^ 2 * ((4 - goldenPhi) * (5 - goldenPhi) + 1) =
      2 * (((7 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * goldenPhi)
    push_cast; nlinarith
  have hv73 : 2 ≤ freeVal e i₂ ⟨((7 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * goldenPhi, h73_mem⟩ := by
    have hv := congr_arg (freeVal e i₂) hstep3
    rw [freeVal_mul, freeVal_mul, freeVal_pow, hvφ_φ, hv2] at hv
    omega
  -- Step 4: u = (7 + 3φ)/φ² ∈ N ⇒ φ² * (u + 1) = 2² * φ * √5 ⇒ 2 ≤ 1!
  have hu_mem : (((7 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * goldenPhi) / goldenPhi ^ 2 ∈ N := by
    have hdiv := div_atom_pow_mem_of_le hge1 e i₂ 2 hv73
    simpa [hφ_val] using hdiv
  have hu1_mem : (((7 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * goldenPhi) / goldenPhi ^ 2 + 1 ∈ N :=
    hplus1 _ hu_mem
  have hstep4 : mφ ^ 2 * ⟨(((7 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * goldenPhi) / goldenPhi ^ 2 + 1, hu1_mem⟩ =
      ⟨2, h2_mem⟩ ^ 2 * mφ * ⟨Real.sqrt 5, hs5_mem⟩ := by
    apply Subtype.ext
    change goldenPhi ^ 2 * ((((7 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * goldenPhi) / goldenPhi ^ 2 + 1) =
      2 ^ 2 * goldenPhi * Real.sqrt 5
    have hφ2_ne : goldenPhi ^ 2 ≠ 0 := pow_ne_zero 2 goldenPhi_pos.ne'
    rw [mul_add, mul_div_cancel₀ _ hφ2_ne, mul_one]
    have hs5 := sqrt5_eq_two_phi_sub_one
    push_cast; nlinarith
  have hv4 := congr_arg (freeVal e i₂) hstep4
  rw [freeVal_mul, freeVal_mul, freeVal_mul, freeVal_pow, freeVal_pow, hvφ_φ, hv2, hvs5] at hv4
  omega

/-- **Theorem B2 (`x0_ne_phi`):**
    If `x₀ = min(N \ {1})` in a free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}`,
    then `x₀ ≠ φ`. -/
theorem x0_ne_phi (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ N) (hmin : ∀ x ∈ N, 1 < x → x₀ ≤ x) :
    x₀ ≠ goldenPhi := by
  intro heq
  subst heq
  exact phi_not_mem_of_gap N h1 hge1 hmul hplus1 e
    (fun x hx hx1 => lt_of_lt_of_le three_sub_phi_lt_phi (hmin x hx hx1)) hx₀

/-- **Theorem B3 (`x0_lt_phi`):**
    Any minimum-admitting free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` strictly
    containing `ℕ_{>0}` satisfies `x₀ < φ`, strictly narrowing Open Problem 6.1
    from `(1, φ]` to `(1, φ)`. -/
theorem x0_lt_phi (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ N) (hx₀1 : 1 < x₀) (hmin : ∀ x ∈ N, 1 < x → x₀ ≤ x)
    (hmin_nonint : x₀ = 2 → ∃ α ∈ N, (∀ n : ℕ, (n : ℝ) ≠ α) ∧
      ∀ y ∈ N, (∀ n : ℕ, (n : ℝ) ≠ y) → α ≤ y) :
    x₀ < goldenPhi := by
  have h2_mem : (2 : ℝ) ∈ N := by simpa using mem_nat_of_plus1 h1 hplus1 2 (by norm_num)
  have hx₀_le2 : x₀ ≤ 2 := hmin 2 h2_mem (by norm_num)
  by_contra hge
  push Not at hge
  have hgt : goldenPhi < x₀ :=
    lt_of_le_of_ne hge (Ne.symm (x0_ne_phi N h1 hge1 hmul hplus1 e hx₀ hmin))
  obtain ⟨α, hαN_mem, hα_not_nat, hπ_atom, hratio_lt⟩ :
      ∃ α ∈ N, (∀ n : ℕ, (n : ℝ) ≠ α) ∧
        IsAtomIn N (1 + α) ∧ (2 + α) / (1 + α) < x₀ := by
    by_cases hx2 : x₀ = 2
    · obtain ⟨α, hαM, hαNN, hαmin⟩ := hmin_nonint hx2
      have hα_gt2 : 2 < α := by
        have hα1 : 1 < α := lt_of_le_of_ne (hge1 α hαM) (fun h => hαNN 1 (by simpa using h))
        have hge2 : 2 ≤ α := hx2 ▸ hmin α hαM hα1
        exact lt_of_le_of_ne hge2 (fun h => hαNN 2 (by simpa using h))
      refine ⟨α, hαM, hαNN, ?_, ?_⟩
      · refine ⟨by simpa [add_comm] using hplus1 α hαM, by linarith, fun u hu v hv huv => ?_⟩
        by_contra hneither; push Not at hneither
        have hu1 : 1 < u := lt_of_le_of_ne (hge1 u hu) (Ne.symm hneither.1)
        have hv1 : 1 < v := lt_of_le_of_ne (hge1 v hv) (Ne.symm hneither.2)
        have hu2 : 2 ≤ u := hx2 ▸ hmin u hu hu1
        have hv2 : 2 ≤ v := hx2 ▸ hmin v hv hv1
        by_cases huN : ∃ n : ℕ, (n : ℝ) = u
        · by_cases hvN : ∃ m : ℕ, (m : ℝ) = v
          · rcases huN with ⟨n, rfl⟩; rcases hvN with ⟨m, rfl⟩
            have hnm : 1 ≤ n * m := by
              have : (1 : ℝ) < (n : ℝ) * (m : ℝ) := by linarith
              have : 1 < n * m := by exact_mod_cast this
              omega
            exact hαNN (n * m - 1) (by rw [Nat.cast_sub hnm]; push_cast; linarith)
          · push Not at hvN
            have hvα : α ≤ v := hαmin v hv hvN
            nlinarith
        · push Not at huN
          have huα : α ≤ u := hαmin u hu huN
          nlinarith
      · rw [hx2, div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + α)]
        linarith
    · have hx_lt2 : x₀ < 2 := lt_of_le_of_ne hx₀_le2 hx2
      have hx_not_nat : ∀ n : ℕ, (n : ℝ) ≠ x₀ :=
        not_mem_nat_of_btwn (n := 1) (by simpa using hx₀1) (by simpa using hx_lt2)
      refine ⟨x₀, hx₀, hx_not_nat, ?_, ?_⟩
      · refine ⟨by simpa [add_comm] using hplus1 x₀ hx₀, by linarith, fun u hu v hv huv => ?_⟩
        by_contra hneither; push Not at hneither
        have hu1 : 1 < u := lt_of_le_of_ne (hge1 u hu) (Ne.symm hneither.1)
        have hv1 : 1 < v := lt_of_le_of_ne (hge1 v hv) (Ne.symm hneither.2)
        have hu0 : x₀ ≤ u := hmin u hu hu1
        have hv0 : x₀ ≤ v := hmin v hv hv1
        have hsq_gt : 1 + x₀ < x₀ ^ 2 := by
          have hf := phi_poly_factor x₀
          have h1' : 0 < x₀ - goldenPhi := by linarith
          have h2' : 0 < x₀ + (goldenPhi - 1) := by linarith [one_lt_goldenPhi]
          nlinarith
        nlinarith
      · rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + x₀)]
        have hsq_gt : 1 + x₀ < x₀ ^ 2 := by
          have hf := phi_poly_factor x₀
          have h1' : 0 < x₀ - goldenPhi := by linarith
          have h2' : 0 < x₀ + (goldenPhi - 1) := by linarith [one_lt_goldenPhi]
          nlinarith
        nlinarith
  obtain ⟨iπ, hiπ⟩ := exists_idx_of_isAtom e hπ_atom
  have hπ_val : (freeAtom e iπ).val = 1 + α := congr_arg Subtype.val hiπ
  obtain ⟨i, hi⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hαN_mem hα_not_nat
  have hi_eq : i = iπ := by
    have h11 := hi 1 1 (by norm_num) (by norm_num)
    have hEq : (⟨((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * α,
        lin_comb_mem h1 hmul hplus1 (by norm_num) (by norm_num) hαN_mem⟩ :
        realSubmonoid N h1 hmul) = freeAtom e iπ := by
      apply Subtype.ext; rw [hπ_val]; push_cast; ring
    rw [hEq] at h11
    exact eq_idx_of_freeVal_pos_atom e h11
  subst hi_eq
  have h21 := hi 2 1 (by norm_num) (by norm_num)
  have hdiv := div_atom_pow_mem_of_le hge1 e i 1 h21
  rw [pow_one, hπ_val] at hdiv
  have hdiv_eq : (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * α) / (1 + α) = (2 + α) / (1 + α) := by
    push_cast; ring
  rw [hdiv_eq] at hdiv
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (hge1 α hαN_mem)
  have hgt1 : 1 < (2 + α) / (1 + α) := by
    rw [one_lt_div (by linarith)]; linarith
  linarith [hmin _ hdiv hgt1]

/-! ### 4. Theorem C: Rational Exclusion, All `ℤ[1/p]`, and Cone `⟨4/3, 3/2⟩` -/

/-- Universal 7-step 2-adic chain contradiction for any completely additive
    function `f : ℕ → ℕ` with `2^{f(p)} < p`, `f(3), f(5) ≥ 1`, and
    `a ≤ f(n) → a ≤ f(n + 2^a)`. -/
private theorem seven_step_two_adic_contradiction (f : ℕ → ℕ)
    (hf_mul : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b)
    (hf_ub : ∀ p ∈ ({3, 5, 7, 11, 13, 37} : Finset ℕ), 2 ^ (f p) < p)
    (hf3_pos : 1 ≤ f 3) (hf5_pos : 1 ≤ f 5)
    (hrule : ∀ n a : ℕ, 0 < n → 1 ≤ a → a ≤ f n → a ≤ f (n + 2 ^ a)) :
    False := by
  have hf_pow : ∀ (p r : ℕ), 0 < p → f (p ^ r) = r * f p := by
    intro p r hp
    induction r with
    | zero =>
      have h1 := hf_mul 1 1 one_pos one_pos
      simp only [mul_one] at h1
      have : f 1 = 0 := by omega
      simpa using this
    | succ t ih =>
      rw [pow_succ, hf_mul (p ^ t) p (pow_pos hp t) hp, ih, Nat.succ_mul]
  have hu3 : 2 ^ f 3 < 3 := hf_ub 3 (by decide)
  have hu5 : 2 ^ f 5 < 5 := hf_ub 5 (by decide)
  have hu7 : 2 ^ f 7 < 7 := hf_ub 7 (by decide)
  have hu11 : 2 ^ f 11 < 11 := hf_ub 11 (by decide)
  have hu13 : 2 ^ f 13 < 13 := hf_ub 13 (by decide)
  have hu37 : 2 ^ f 37 < 37 := hf_ub 37 (by decide)
  have hfp3 : f 3 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ f 3 := by omega
    have : 4 ≤ 2 ^ f 3 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hge2)
    omega
  have hle7 : f 7 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have : 8 ≤ 2 ^ f 7 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hgt)
    omega
  have hle11 : f 11 ≤ 3 := by
    by_contra hgt; push Not at hgt
    have : 16 ≤ 2 ^ f 11 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hgt)
    omega
  have hle13 : f 13 ≤ 3 := by
    by_contra hgt; push Not at hgt
    have : 16 ≤ 2 ^ f 13 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hgt)
    omega
  have hle37 : f 37 ≤ 5 := by
    by_contra hgt; push Not at hgt
    have : 64 ≤ 2 ^ f 37 := le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hgt)
    omega
  have hfp5 : f 5 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ f 5 := by omega
    have h125 : 6 ≤ f (5 ^ 3) := by rw [hf_pow 5 3 (by norm_num)]; omega
    have h189 := hrule (5 ^ 3) 6 (by norm_num) (by norm_num) h125
    rw [show 5 ^ 3 + 2 ^ 6 = 3 ^ 3 * 7 by norm_num,
        hf_mul (3 ^ 3) 7 (by norm_num) (by norm_num), hf_pow 3 3 (by norm_num), hfp3] at h189
    omega
  have hfp7 : f 7 = 2 := by
    have h27 : 3 ≤ f (3 ^ 3) := by rw [hf_pow 3 3 (by norm_num), hfp3]
    have h35 := hrule (3 ^ 3) 3 (by norm_num) (by norm_num) h27
    rw [show 3 ^ 3 + 2 ^ 3 = 5 * 7 by norm_num,
        hf_mul 5 7 (by norm_num) (by norm_num), hfp5] at h35
    omega
  have hfp13 : f 13 = 3 := by
    have h49 : 4 ≤ f (7 ^ 2) := by rw [hf_pow 7 2 (by norm_num), hfp7]
    have h65 := hrule (7 ^ 2) 4 (by norm_num) (by norm_num) h49
    rw [show 7 ^ 2 + 2 ^ 4 = 5 * 13 by norm_num,
        hf_mul 5 13 (by norm_num) (by norm_num), hfp5] at h65
    omega
  have hfp11 : f 11 = 3 := by
    have h39 : 4 ≤ f (3 * 13) := by
      rw [hf_mul 3 13 (by norm_num) (by norm_num), hfp3, hfp13]
    have h55 := hrule (3 * 13) 4 (by norm_num) (by norm_num) h39
    rw [show 3 * 13 + 2 ^ 4 = 5 * 11 by norm_num,
        hf_mul 5 11 (by norm_num) (by norm_num), hfp5] at h55
    omega
  have hfp37 : f 37 = 5 := by
    have h121 : 6 ≤ f (11 ^ 2) := by rw [hf_pow 11 2 (by norm_num), hfp11]
    have h185 := hrule (11 ^ 2) 6 (by norm_num) (by norm_num) h121
    rw [show 11 ^ 2 + 2 ^ 6 = 5 * 37 by norm_num,
        hf_mul 5 37 (by norm_num) (by norm_num), hfp5] at h185
    omega
  have h111 : 6 ≤ f (3 * 37) := by
    rw [hf_mul 3 37 (by norm_num) (by norm_num), hfp3, hfp37]
  have h175 := hrule (3 * 37) 6 (by norm_num) (by norm_num) h111
  rw [show 3 * 37 + 2 ^ 6 = 5 ^ 2 * 7 by norm_num,
      hf_mul (5 ^ 2) 7 (by norm_num) (by norm_num), hf_pow 5 2 (by norm_num), hfp5, hfp7] at h175
  omega

/-- Universal Rational-Divisor Lemma (from Theorem A):
    If `N ⊆ ℝ_{≥ 1}` is a free `+1`-closed submonoid containing a non-integer
    rational `q ∈ (N ∩ ℚ) \ ℕ_{>0}`, then a SINGLE basis atom `i : I`
    divides EVERY integer `k ≥ 2` in `N`! -/
private theorem rational_common_atom_divides_all_ge_two (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {q : ℚ} (hqN : (q : ℝ) ∈ N) (hq_not_nat : ∀ n : ℕ, (n : ℝ) ≠ (q : ℝ)) :
    ∃ i : I, ∀ (k : ℕ) (hk : 2 ≤ k),
      1 ≤ freeVal e i ⟨(k : ℝ), mem_nat_of_plus1 h1 hplus1 k (by omega)⟩ := by
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := hge1 _ hqN
  have hq_pos : 0 < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq_ge1)
  have hm_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq_pos.ne')
  have hd_pos : 0 < q.den := q.den_pos
  have hq_eq : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_pos.le
    have hnumZ : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nn
    have hnumR : (q.num : ℝ) = (q.num.natAbs : ℝ) :=
      ((Int.cast_natCast q.num.natAbs).symm.trans (congrArg (Int.cast : ℤ → ℝ) hnumZ)).symm
    rw [Rat.cast_def, hnumR]
  obtain ⟨i, hi⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hqN hq_not_nat
  refine ⟨i, fun k hk => ?_⟩
  set m := q.num.natAbs
  set d := q.den
  set r := m + 1
  have hkr_gt : m < k ^ r := by
    have h2 : 2 ^ r ≤ k ^ r := Nat.pow_le_pow_left hk r
    have hlt : m < 2 ^ r := lt_trans (by omega : m < m + 1) Nat.lt_two_pow_self
    omega
  have ha_pos : 0 < k ^ r - m := by omega
  have hab := hi (k ^ r - m) d ha_pos hd_pos
  have heq : (⟨((k ^ r - m : ℕ) : ℝ) + (d : ℝ) * (q : ℝ),
      lin_comb_mem h1 hmul hplus1 ha_pos hd_pos hqN⟩ : realSubmonoid N h1 hmul) =
      ⟨(k : ℝ), mem_nat_of_plus1 h1 hplus1 k (by omega)⟩ ^ r := by
    apply Subtype.ext
    change ((k ^ r - m : ℕ) : ℝ) + (d : ℝ) * (q : ℝ) = (k : ℝ) ^ r
    rw [hq_eq, Nat.cast_sub (le_of_lt hkr_gt)]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    rw [mul_div_cancel₀ _ hdR]
    push_cast; ring
  rw [heq, freeVal_pow] at hab
  by_contra h0
  have hv0 : freeVal e i ⟨(k : ℝ), mem_nat_of_plus1 h1 hplus1 k (by omega)⟩ = 0 := by omega
  rw [hv0, mul_zero] at hab
  omega

/-- **Universal Root for Theorem C (`two_atom_implies_no_nonint_rational`):**
    In ANY free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` in which `2` is an atom,
    `N ∩ ℚ = ℕ_{>0}` unconditionally (unifying rational exclusion above `√2`
    and `ℤ[1/p]` impossibility for ALL primes `p ∈ ℙ`!). -/
theorem two_atom_implies_no_nonint_rational (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (h2_atom : IsAtomIn N 2) :
    ∀ q : ℚ, (q : ℝ) ∈ N → ∃ n : ℕ, 0 < n ∧ (n : ℝ) = (q : ℝ) := by
  intro q hqN
  by_contra hno
  have hq_not_nat : ∀ n : ℕ, (n : ℝ) ≠ (q : ℝ) := by
    intro n hnq
    by_cases hn0 : n = 0
    · subst hn0; simp at hnq; linarith [hge1 _ hqN]
    · exact hno ⟨n, Nat.pos_of_ne_zero hn0, hnq⟩
  obtain ⟨i₂, hi₂⟩ := exists_idx_of_isAtom e h2_atom
  have h2_val : (freeAtom e i₂).val = 2 := congr_arg Subtype.val hi₂
  obtain ⟨i, hi⟩ := rational_common_atom_divides_all_ge_two N h1 hge1 hmul hplus1 e hqN hq_not_nat
  have hi_eq : i = i₂ := by
    have h2pos := hi 2 (by norm_num)
    have heq : (⟨((2 : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 2 (by norm_num)⟩ :
        realSubmonoid N h1 hmul) = freeAtom e i₂ := Subtype.ext (by simp [h2_val])
    rw [heq] at h2pos
    exact eq_idx_of_freeVal_pos_atom e h2pos
  subst hi_eq
  let f : ℕ → ℕ := fun n =>
    if hn : 0 < n then freeVal e i ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n hn⟩ else 0
  have hf_mul : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b := by
    intro a b ha hb
    have hab : 0 < a * b := Nat.mul_pos ha hb
    simp only [f, ha, hb, hab, ↓reduceDIte]
    have hEq : (⟨((a * b : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 (a * b) hab⟩ :
        realSubmonoid N h1 hmul) =
        ⟨(a : ℝ), mem_nat_of_plus1 h1 hplus1 a ha⟩ *
        ⟨(b : ℝ), mem_nat_of_plus1 h1 hplus1 b hb⟩ := by
      apply Subtype.ext; push_cast; rfl
    rw [hEq, freeVal_mul]
  have hf_ub : ∀ p ∈ ({3, 5, 7, 11, 13, 37} : Finset ℕ), 2 ^ f p < p := by
    intro p hp
    have hp_odd : p % 2 = 1 ∧ 0 < p := by
      fin_cases hp <;> decide
    have hfp : f p = freeVal e i ⟨(p : ℝ), mem_nat_of_plus1 h1 hplus1 p hp_odd.2⟩ := by
      simp only [f, hp_odd.2, ↓reduceDIte]
    have hdiv := div_atom_pow_mem_of_le hge1 e i (f p) (le_of_eq hfp)
    rw [h2_val] at hdiv
    have hle : (2 : ℝ) ^ (f p) ≤ (p : ℝ) := (one_le_div (by positivity)).mp (hge1 _ hdiv)
    have hleN : 2 ^ (f p) ≤ p := by exact_mod_cast hle
    have hne : 2 ^ (f p) ≠ p := by
      intro heq
      by_cases h0 : f p = 0
      · rw [h0, pow_zero] at heq
        fin_cases hp <;> omega
      · have h2d : 2 ∣ p := heq ▸ dvd_pow_self 2 h0
        omega
    omega
  have hf3 : 1 ≤ f 3 := by
    simp only [f, show 0 < 3 by norm_num, ↓reduceDIte]
    exact hi 3 (by norm_num)
  have hf5 : 1 ≤ f 5 := by
    simp only [f, show 0 < 5 by norm_num, ↓reduceDIte]
    exact hi 5 (by norm_num)
  have hrule : ∀ n a : ℕ, 0 < n → 1 ≤ a → a ≤ f n → a ≤ f (n + 2 ^ a) := by
    intro n a hn ha1 hle
    simp only [f, hn, ↓reduceDIte] at hle
    have hdiv := div_atom_pow_mem_of_le hge1 e i a hle
    rw [h2_val] at hdiv
    have hplus := hplus1 _ hdiv
    have hEq : (n : ℝ) / (2 : ℝ) ^ a + 1 = ((n + 2 ^ a : ℕ) : ℝ) / (2 : ℝ) ^ a := by
      have h20 : (2 : ℝ) ^ a ≠ 0 := by positivity
      push_cast; field_simp [h20]
    rw [hEq] at hplus
    have hn' : 0 < n + 2 ^ a := by positivity
    simp only [f, hn', ↓reduceDIte]
    have hmul_eq : (freeAtom e i) ^ a * ⟨((n + 2 ^ a : ℕ) : ℝ) / (2 : ℝ) ^ a, hplus⟩ =
        ⟨((n + 2 ^ a : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 (n + 2 ^ a) hn'⟩ := by
      apply Subtype.ext
      change (freeAtom e i).val ^ a * (((n + 2 ^ a : ℕ) : ℝ) / (2 : ℝ) ^ a) = _
      rw [h2_val]
      have h20 : (2 : ℝ) ^ a ≠ 0 := by positivity
      exact mul_div_cancel₀ _ h20
    have hv := congr_arg (freeVal e i) hmul_eq
    rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_self, mul_one] at hv
    omega
  exact seven_step_two_adic_contradiction f hf_mul hf_ub hf3 hf5 hrule

/-- **Theorem C1 (`no_nonint_rational_above_sqrt2`):**
    If `N ⊆ ℝ_{≥ 1}` is a free `+1`-closed submonoid with `N ∩ (1, √2] = ∅`,
    then `N ∩ ℚ = ℕ_{>0}`. -/
theorem no_nonint_rational_above_sqrt2 (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hgap : ∀ x ∈ N, 1 < x → Real.sqrt 2 < x) :
    ∀ q : ℚ, (q : ℝ) ∈ N → ∃ n : ℕ, 0 < n ∧ (n : ℝ) = (q : ℝ) := by
  have h2_atom : IsAtomIn N 2 := by
    refine ⟨by simpa using mem_nat_of_plus1 h1 hplus1 2 (by norm_num), by norm_num,
      fun u hu v hv huv => ?_⟩
    by_contra hneither; push Not at hneither
    have hu1 : 1 < u := lt_of_le_of_ne (hge1 u hu) (Ne.symm hneither.1)
    have hv1 : 1 < v := lt_of_le_of_ne (hge1 v hv) (Ne.symm hneither.2)
    have hug : Real.sqrt 2 < u := hgap u hu hu1
    have hvg : Real.sqrt 2 < v := hgap v hv hv1
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  exact two_atom_implies_no_nonint_rational N h1 hge1 hmul hplus1 e h2_atom

private theorem exists_coprime_mul_prime_pow (p : ℕ) (hp : Nat.Prime p) (n : ℕ) (hn : 0 < n) :
    ∃ k m : ℕ, ¬ (p ∣ m) ∧ 0 < m ∧ n = p ^ k * m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : p ∣ n
    · have hq_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      have hq_lt : n / p < n := Nat.div_lt_self hn hp.one_lt
      obtain ⟨k, m, hnd, hm_pos, heq⟩ := ih (n / p) hq_lt hq_pos
      refine ⟨k + 1, m, hnd, hm_pos, ?_⟩
      calc n = p * (n / p) := (Nat.mul_div_cancel' hd).symm
        _ = p * (p ^ k * m) := by rw [heq]
        _ = p ^ (k + 1) * m := by rw [pow_succ']; ring
    · exact ⟨0, n, hd, hn, by simp⟩

/-- **Theorem C2 (`z_inv_p_impossibility`):**
    For EVERY prime `p ∈ ℙ` (both `p = 2` and every odd prime `p ≥ 3`),
    no free `+1`-closed submonoid `N ⊆ ℤ[1/p] ∩ [1, ∞)` strictly contains `ℕ_{>0}`. -/
theorem z_inv_p_impossibility (p : ℕ) (hp : Nat.Prime p)
    (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    (hpadic : ∀ x ∈ N, ∃ m k : ℕ, 0 < m ∧ x = (m : ℝ) / (p : ℝ) ^ k)
    (hstrict : ∃ x ∈ N, ∀ n : ℕ, (n : ℝ) ≠ x)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)) :
    False := by
  by_cases hp2 : p = 2
  · subst hp2
    exact two_adic_free_monoid_plus1_impossible N h1 hge1 hmul hplus1 hpadic hstrict e
  · have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hrep : ∀ x ∈ N, ∃ (m : ℕ) (z : ℤ), ¬ (p ∣ m) ∧ 0 < m ∧ x = (m : ℝ) * (p : ℝ) ^ z := by
      intro x hx
      obtain ⟨n, k, hn_pos, rfl⟩ := hpadic x hx
      obtain ⟨j, m, hnd, hm_pos, rfl⟩ := exists_coprime_mul_prime_pow p hp n hn_pos
      refine ⟨m, (j : ℤ) - (k : ℤ), hnd, hm_pos, ?_⟩
      rw [zpow_sub₀ hp_posR.ne', zpow_natCast, zpow_natCast]
      push_cast; ring
    have h2_atom : IsAtomIn N 2 := by
      refine ⟨by simpa using mem_nat_of_plus1 h1 hplus1 2 (by norm_num), by norm_num,
        fun u hu v hv huv => ?_⟩
      obtain ⟨m₁, z₁, hnd1, hm1, rfl⟩ := hrep u hu
      obtain ⟨m₂, z₂, hnd2, hm2, rfl⟩ := hrep v hv
      have hprod : ((m₁ * m₂ : ℕ) : ℝ) * (p : ℝ) ^ (z₁ + z₂) = (2 : ℝ) := by
        rw [zpow_add₀ hp_posR.ne']; push_cast; linarith
      have hz_sum : z₁ + z₂ = 0 := by
        by_contra hne
        by_cases hpos : 0 < z₁ + z₂
        · lift (z₁ + z₂) to ℕ using (by omega) with t ht
          rw [zpow_natCast] at hprod
          have hN : m₁ * m₂ * p ^ t = 2 := by exact_mod_cast hprod
          have hp_dvd2 : p ∣ 2 := by
            rw [← hN]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
          have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd2
          omega
        · lift (-(z₁ + z₂)) to ℕ using (by omega) with t ht
          have h1' : (p : ℝ) ^ (z₁ + z₂) = ((p : ℝ) ^ t)⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg, show -(t : ℤ) = z₁ + z₂ by omega]
          rw [h1'] at hprod
          have hpt0 : (p : ℝ) ^ t ≠ 0 := by positivity
          have hN : m₁ * m₂ = 2 * p ^ t := by
            have : ((m₁ * m₂ : ℕ) : ℝ) = ((2 * p ^ t : ℕ) : ℝ) := by
              push_cast at hprod ⊢; field_simp [hpt0] at hprod ⊢; linarith
            exact_mod_cast this
          have hp_dvd : p ∣ m₁ * m₂ := by
            rw [hN]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
          rcases hp.dvd_mul.mp hp_dvd with h | h
          · exact hnd1 h
          · exact hnd2 h
      rw [hz_sum, zpow_zero, mul_one] at hprod
      have hm_prod : m₁ * m₂ = 2 := by exact_mod_cast hprod
      have hcases : (m₁ = 1 ∧ m₂ = 2) ∨ (m₁ = 2 ∧ m₂ = 1) := by
        rcases Nat.prime_two.eq_one_or_self_of_dvd m₁ ⟨m₂, hm_prod.symm⟩ with rfl | rfl
        · left; exact ⟨rfl, by omega⟩
        · right; exact ⟨rfl, by omega⟩
      have hzero_of_one : ∀ (z w : ℤ), z + w = 0 →
          (1 : ℝ) ≤ (p : ℝ) ^ z → (1 : ℝ) ≤ 2 * (p : ℝ) ^ w → z = 0 := by
        intro z w hzw hz1 hw1
        have hz_nn : 0 ≤ z := by
          by_contra hlt; push Not at hlt
          lift (-z) to ℕ using (by omega) with t ht
          have h1' : (p : ℝ) ^ z = ((p : ℝ) ^ t)⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg, show -(t : ℤ) = z by omega]
          rw [h1'] at hz1
          have hgt : (1 : ℝ) < (p : ℝ) ^ t := by
            exact_mod_cast one_lt_pow₀ hp.one_lt (by omega : t ≠ 0)
          linarith [inv_lt_one_of_one_lt₀ hgt]
        lift z to ℕ using hz_nn with t ht
        have hw_eq : (p : ℝ) ^ w = ((p : ℝ) ^ t)⁻¹ := by
          rw [← zpow_natCast, ← zpow_neg, show -(t : ℤ) = w by omega]
        rw [hw_eq] at hw1
        have hpt_pos : (0 : ℝ) < (p : ℝ) ^ t := by positivity
        have hle2 : (p : ℝ) ^ t ≤ 2 := by
          have : 1 * (p : ℝ) ^ t ≤ 2 * ((p : ℝ) ^ t)⁻¹ * (p : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right hw1 hpt_pos.le
          field_simp [hpt_pos.ne'] at this; linarith
        have hle2N : p ^ t ≤ 2 := by exact_mod_cast hle2
        have ht0 : t = 0 := by
          by_contra htne
          have : p ≤ p ^ t := le_self_pow₀ (by omega) htne
          omega
        omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hz1 : z₁ = 0 := hzero_of_one z₁ z₂ hz_sum (by simpa using hge1 _ hu)
          (by simpa using hge1 _ hv)
        left; rw [hz1]; simp
      · have hz2 : z₂ = 0 := hzero_of_one z₂ z₁ (by omega) (by simpa using hge1 _ hv)
          (by simpa using hge1 _ hu)
        right; rw [hz2]; simp
    rcases hstrict with ⟨x, hxN, hx_not_nat⟩
    obtain ⟨m, k, _, rfl⟩ := hpadic x hxN
    let q : ℚ := (m : ℚ) / (p : ℚ) ^ k
    have hqR : (q : ℝ) = (m : ℝ) / (p : ℝ) ^ k := by simp [q]
    obtain ⟨n, _, hnq⟩ := two_atom_implies_no_nonint_rational N h1 hge1 hmul hplus1 e h2_atom q
      (hqR.symm ▸ hxN)
    exact hx_not_nat n (hqR ▸ hnq)

/-- **Theorem C3 (`cone_43_32_impossible`):**
    No free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` (in particular, no
    `N ⊆ ℤ[1/2, 1/3] ∩ [1, ∞)`) can have atoms `a = 4/3` and `b = 3/2`.
    Formalizes all three small-prime branches `(x₅, y₅) ∈ {(1, 2), (1, 3), (2, 2)}`. -/
theorem cone_43_32_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ha_atom : IsAtomIn N (4 / 3 : ℝ))
    (hb_atom : IsAtomIn N (3 / 2 : ℝ)) :
    False := by
  let M := realSubmonoid N h1 hmul
  obtain ⟨ia, hia⟩ := exists_idx_of_isAtom e ha_atom
  obtain ⟨ib, hib⟩ := exists_idx_of_isAtom e hb_atom
  have ha_val : (freeAtom e ia).val = 4 / 3 := congr_arg Subtype.val hia
  have hb_val : (freeAtom e ib).val = 3 / 2 := congr_arg Subtype.val hib
  have hab_ne : ia ≠ ib := by
    intro h; rw [h, hb_val] at ha_val; norm_num at ha_val
  let X : ℕ → ℕ := fun n =>
    if hn : 0 < n then freeVal e ia ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n hn⟩ else 0
  let Y : ℕ → ℕ := fun n =>
    if hn : 0 < n then freeVal e ib ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n hn⟩ else 0
  have hX_mul : ∀ m n : ℕ, 0 < m → 0 < n → X (m * n) = X m + X n := by
    intro m n hm hn
    have hmn := Nat.mul_pos hm hn
    simp only [X, hm, hn, hmn, ↓reduceDIte]
    have hEq : (⟨((m * n : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 (m * n) hmn⟩ : M) =
        ⟨(m : ℝ), mem_nat_of_plus1 h1 hplus1 m hm⟩ *
        ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n hn⟩ := Subtype.ext (by push_cast; rfl)
    rw [hEq, freeVal_mul]
  have hY_mul : ∀ m n : ℕ, 0 < m → 0 < n → Y (m * n) = Y m + Y n := by
    intro m n hm hn
    have hmn := Nat.mul_pos hm hn
    simp only [Y, hm, hn, hmn, ↓reduceDIte]
    have hEq : (⟨((m * n : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 (m * n) hmn⟩ : M) =
        ⟨(m : ℝ), mem_nat_of_plus1 h1 hplus1 m hm⟩ *
        ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n hn⟩ := Subtype.ext (by push_cast; rfl)
    rw [hEq, freeVal_mul]
  have h2_eq : (⟨((2 : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 2 (by norm_num)⟩ : M) =
      freeAtom e ia * freeAtom e ib := by
    apply Subtype.ext; change ((2 : ℕ) : ℝ) = (freeAtom e ia).val * (freeAtom e ib).val
    rw [ha_val, hb_val]; norm_num
  have h3_eq : (⟨((3 : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 3 (by norm_num)⟩ : M) =
      freeAtom e ia * (freeAtom e ib) ^ 2 := by
    apply Subtype.ext; change ((3 : ℕ) : ℝ) = (freeAtom e ia).val * (freeAtom e ib).val ^ 2
    rw [ha_val, hb_val]; norm_num
  have hX2 : X 2 = 1 := by
    simp only [X, show 0 < 2 by norm_num, ↓reduceDIte]
    rw [h2_eq, freeVal_mul, freeVal_freeAtom_self, freeVal_freeAtom_ne e hab_ne.symm]
  have hY2 : Y 2 = 1 := by
    simp only [Y, show 0 < 2 by norm_num, ↓reduceDIte]
    rw [h2_eq, freeVal_mul, freeVal_freeAtom_ne e hab_ne, freeVal_freeAtom_self]
  have hX3 : X 3 = 1 := by
    simp only [X, show 0 < 3 by norm_num, ↓reduceDIte]
    rw [h3_eq, freeVal_mul, freeVal_pow, freeVal_freeAtom_self, freeVal_freeAtom_ne e hab_ne.symm]
  have hY3 : Y 3 = 2 := by
    simp only [Y, show 0 < 3 by norm_num, ↓reduceDIte]
    rw [h3_eq, freeVal_mul, freeVal_pow, freeVal_freeAtom_ne e hab_ne, freeVal_freeAtom_self]
  have hmem_iff : ∀ (m A B : ℕ) (hm : 0 < m),
      ((m : ℝ) / ((2 : ℝ) ^ A * (3 : ℝ) ^ B) ∈ N) ↔
        (A + B ≤ X m ∧ A + 2 * B ≤ Y m) := by
    intro m A B hm
    let mM : M := ⟨(m : ℝ), mem_nat_of_plus1 h1 hplus1 m hm⟩
    let dM : M := (freeAtom e ia) ^ (A + B) * (freeAtom e ib) ^ (A + 2 * B)
    have hd_val : dM.val = (2 : ℝ) ^ A * (3 : ℝ) ^ B := by
      have h23 : dM = (freeAtom e ia * freeAtom e ib) ^ A *
          (freeAtom e ia * (freeAtom e ib) ^ 2) ^ B := by
        simp only [dM, mul_pow, ← pow_mul]
        rw [show (freeAtom e ia) ^ A * (freeAtom e ib) ^ A *
            ((freeAtom e ia) ^ B * (freeAtom e ib) ^ (2 * B)) =
            (freeAtom e ia) ^ (A + B) * (freeAtom e ib) ^ (A + 2 * B) by
          rw [pow_add, pow_add]; ac_rfl]
      rw [h23, ← h2_eq, ← h3_eq]
      simp
    have hd_pos : (0 : ℝ) < (2 : ℝ) ^ A * (3 : ℝ) ^ B := by positivity
    constructor
    · intro hdiv
      have hprod : dM * ⟨(m : ℝ) / ((2 : ℝ) ^ A * (3 : ℝ) ^ B), hdiv⟩ = mM := by
        apply Subtype.ext
        change dM.val * ((m : ℝ) / ((2 : ℝ) ^ A * (3 : ℝ) ^ B)) = (m : ℝ)
        rw [hd_val, mul_div_cancel₀ _ hd_pos.ne']
      have hva := congr_arg (freeVal e ia) hprod
      have hvb := congr_arg (freeVal e ib) hprod
      rw [freeVal_mul, freeVal_mul, freeVal_pow, freeVal_pow,
          freeVal_freeAtom_self, freeVal_freeAtom_ne e hab_ne.symm] at hva
      rw [freeVal_mul, freeVal_mul, freeVal_pow, freeVal_pow,
          freeVal_freeAtom_ne e hab_ne, freeVal_freeAtom_self] at hvb
      simp only [X, Y, hm, ↓reduceDIte]
      exact ⟨by change A + B ≤ freeVal e ia mM; omega,
             by change A + 2 * B ≤ freeVal e ib mM; omega⟩
    · rintro ⟨hXle, hYle⟩
      simp only [X, Y, hm, ↓reduceDIte] at hXle hYle
      have hle_all : ∀ j : I, freeVal e j dM ≤ freeVal e j mM := by
        intro j
        rw [freeVal_mul, freeVal_pow, freeVal_pow]
        by_cases hja : ia = j
        · subst hja
          rw [freeVal_freeAtom_self, freeVal_freeAtom_ne e hab_ne.symm]
          simpa [mM] using hXle
        · by_cases hjb : ib = j
          · subst hjb
            rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_self]
            simpa [mM] using hYle
          · rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_ne e hjb]
            simp
      have hdiv := div_mem_of_freeVal_le hge1 e hle_all
      simpa [hd_val, mM] using hdiv
  have hshift : ∀ (m A B : ℕ), 0 < m → A + B ≤ X m → A + 2 * B ≤ Y m →
      A + B ≤ X (m + 2 ^ A * 3 ^ B) ∧ A + 2 * B ≤ Y (m + 2 ^ A * 3 ^ B) := by
    intro m A B hm hXle hYle
    have hmem := (hmem_iff m A B hm).mpr ⟨hXle, hYle⟩
    have hplus := hplus1 _ hmem
    have hEq : (m : ℝ) / ((2 : ℝ) ^ A * (3 : ℝ) ^ B) + 1 =
        ((m + 2 ^ A * 3 ^ B : ℕ) : ℝ) / ((2 : ℝ) ^ A * (3 : ℝ) ^ B) := by
      have hd0 : (2 : ℝ) ^ A * (3 : ℝ) ^ B ≠ 0 := by positivity
      push_cast; field_simp [hd0]
    rw [hEq] at hplus
    exact (hmem_iff (m + 2 ^ A * 3 ^ B) A B (by positivity)).mp hplus
  have hub : ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      (4 / 3 : ℝ) ^ (X p) * (3 / 2 : ℝ) ^ (Y p) < (p : ℝ) := by
    intro p hp hp5
    let mP : M := ⟨(p : ℝ), mem_nat_of_plus1 h1 hplus1 p hp.pos⟩
    let dP : M := (freeAtom e ia) ^ (X p) * (freeAtom e ib) ^ (Y p)
    have hle_all : ∀ j : I, freeVal e j dP ≤ freeVal e j mP := by
      intro j
      rw [freeVal_mul, freeVal_pow, freeVal_pow]
      by_cases hja : ia = j
      · subst hja
        rw [freeVal_freeAtom_self, freeVal_freeAtom_ne e hab_ne.symm]
        simp [X, hp.pos, mP]
      · by_cases hjb : ib = j
        · subst hjb
          rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_self]
          simp [Y, hp.pos, mP]
        · rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_ne e hjb]
          simp
    have hdiv := div_mem_of_freeVal_le hge1 e hle_all
    have hdP_val : dP.val = (4 / 3 : ℝ) ^ (X p) * (3 / 2 : ℝ) ^ (Y p) := by
      simp [dP, ha_val, hb_val]
    rw [hdP_val] at hdiv
    have hle : (4 / 3 : ℝ) ^ (X p) * (3 / 2 : ℝ) ^ (Y p) ≤ (p : ℝ) :=
      (one_le_div (by positivity)).mp (hge1 _ hdiv)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hclear : (4 : ℝ) ^ (X p) * (3 : ℝ) ^ (Y p) = (p : ℝ) * (3 : ℝ) ^ (X p) * (2 : ℝ) ^ (Y p) := by
      have h30 : (3 : ℝ) ^ (X p) ≠ 0 := by positivity
      have h20 : (2 : ℝ) ^ (Y p) ≠ 0 := by positivity
      rw [div_pow, div_pow] at heq
      field_simp [h30, h20] at heq ⊢
      linarith
    have hnat : 4 ^ (X p) * 3 ^ (Y p) = p * 3 ^ (X p) * 2 ^ (Y p) := by exact_mod_cast hclear
    have hp_dvd : p ∣ 4 ^ (X p) * 3 ^ (Y p) := ⟨3 ^ (X p) * 2 ^ (Y p), by linarith⟩
    rcases hp.dvd_mul.mp hp_dvd with h4 | h3
    · have h4' := hp.dvd_of_dvd_pow h4
      have : p ≤ 4 := Nat.le_of_dvd (by norm_num) h4'
      omega
    · have h3' := hp.dvd_of_dvd_pow h3
      have : p ≤ 3 := Nat.le_of_dvd (by norm_num) h3'
      omega
  have h25_9 : (25 : ℝ) / ((2 : ℝ) ^ 0 * (3 : ℝ) ^ 2) ∈ N := by
    have h := hplus1 _ (hmul _ ha_atom.1 _ ha_atom.1)
    convert h using 1; norm_num
  have hXY25 := (hmem_iff 25 0 2 (by norm_num)).mp h25_9
  have hX25 : X 25 = 2 * X 5 := by
    rw [show (25 : ℕ) = 5 * 5 by norm_num, hX_mul 5 5 (by norm_num) (by norm_num)]; omega
  have hY25 : Y 25 = 2 * Y 5 := by
    rw [show (25 : ℕ) = 5 * 5 by norm_num, hY_mul 5 5 (by norm_num) (by norm_num)]; omega
  have hX5_ge1 : 1 ≤ X 5 := by omega
  have hY5_ge2 : 2 ≤ Y 5 := by omega
  have hub5 := hub 5 (by decide) (by norm_num)
  have hX5_le2 : X 5 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have h1' : (4 / 3 : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ (X 5) := pow_le_pow_right₀ (by norm_num) hgt
    have h2' : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ (Y 5) := pow_le_pow_right₀ (by norm_num) hY5_ge2
    nlinarith
  have h7_3 : (7 : ℝ) / ((2 : ℝ) ^ 0 * (3 : ℝ) ^ 1) ∈ N := by
    convert hplus1 _ ha_atom.1 using 1; norm_num
  have hY7_ge2 : 2 ≤ Y 7 := ((hmem_iff 7 0 1 (by norm_num)).mp h7_3).2
  have h91_27 : (91 : ℝ) / ((2 : ℝ) ^ 0 * (3 : ℝ) ^ 3) ∈ N := by
    have h := hplus1 _ (hmul _ (hmul _ ha_atom.1 _ ha_atom.1) _ ha_atom.1)
    convert h using 1; norm_num
  have hY91 : 6 ≤ Y 7 + Y 13 := by
    have h := ((hmem_iff 91 0 3 (by norm_num)).mp h91_27).2
    rw [show (91 : ℕ) = 7 * 13 by norm_num, hY_mul 7 13 (by norm_num) (by norm_num)] at h
    omega
  rcases (by omega : X 5 = 1 ∨ X 5 = 2) with hX5_1 | hX5_2
  · have h34 := (hshift 25 0 2 (by norm_num) hXY25.1 hXY25.2).2
    rw [show 25 + 2 ^ 0 * 3 ^ 2 = 2 * 17 by norm_num,
        hY_mul 2 17 (by norm_num) (by norm_num), hY2] at h34
    have hY17_ge3 : 3 ≤ Y 17 := by omega
    have hX17_le2 : X 17 ≤ 2 := by
      by_contra hgt; push Not at hgt
      have h25_8 := (hshift 17 3 0 (by norm_num) (by omega) (by omega)).1
      rw [show 17 + 2 ^ 3 * 3 ^ 0 = 25 by norm_num, hX25] at h25_8
      omega
    have h35_8 : (35 : ℝ) / ((2 : ℝ) ^ 3 * (3 : ℝ) ^ 0) ∈ N := by
      have h := hplus1 _ (hmul _ (hmul _ hb_atom.1 _ hb_atom.1) _ hb_atom.1)
      convert h using 1; norm_num
    have hX35 := ((hmem_iff 35 3 0 (by norm_num)).mp h35_8).1
    rw [show (35 : ℕ) = 5 * 7 by norm_num, hX_mul 5 7 (by norm_num) (by norm_num)] at hX35
    have hX7_ge2 : 2 ≤ X 7 := by omega
    have hX7_eq2 : X 7 = 2 := by
      by_contra hne
      have hX35_ge4 : 4 ≤ X 35 := by
        rw [show (35 : ℕ) = 5 * 7 by norm_num, hX_mul 5 7 (by norm_num) (by norm_num)]; omega
      have hY35_ge4 : 4 ≤ Y 35 := by
        rw [show (35 : ℕ) = 5 * 7 by norm_num, hY_mul 5 7 (by norm_num) (by norm_num)]; omega
      have h51 := (hshift 35 4 0 (by norm_num) (by omega) (by omega)).1
      rw [show 35 + 2 ^ 4 * 3 ^ 0 = 3 * 17 by norm_num,
          hX_mul 3 17 (by norm_num) (by norm_num), hX3] at h51
      omega
    have hY7_eq2 : Y 7 = 2 := by
      by_contra hne
      have hX49 : X 49 = 4 := by
        rw [show (49 : ℕ) = 7 * 7 by norm_num, hX_mul 7 7 (by norm_num) (by norm_num)]; omega
      have hY49 : 6 ≤ Y 49 := by
        rw [show (49 : ℕ) = 7 * 7 by norm_num, hY_mul 7 7 (by norm_num) (by norm_num)]; omega
      have h85 := (hshift 49 2 2 (by norm_num) (by omega) (by omega)).1
      rw [show 49 + 2 ^ 2 * 3 ^ 2 = 5 * 17 by norm_num,
          hX_mul 5 17 (by norm_num) (by norm_num)] at h85
      omega
    have hX49 : X 49 = 4 := by
      rw [show (49 : ℕ) = 7 * 7 by norm_num, hX_mul 7 7 (by norm_num) (by norm_num)]; omega
    have hY49 : Y 49 = 4 := by
      rw [show (49 : ℕ) = 7 * 7 by norm_num, hY_mul 7 7 (by norm_num) (by norm_num)]; omega
    have h65 := (hshift 49 4 0 (by norm_num) (by omega) (by omega)).1
    rw [show 49 + 2 ^ 4 * 3 ^ 0 = 5 * 13 by norm_num,
        hX_mul 5 13 (by norm_num) (by norm_num)] at h65
    have hX13_ge3 : 3 ≤ X 13 := by omega
    have hY13_le3 : Y 13 ≤ 3 := by
      by_contra hgt; push Not at hgt
      have h25_12 := (hshift 13 2 1 (by norm_num) (by omega) (by omega)).1
      rw [show 13 + 2 ^ 2 * 3 ^ 1 = 25 by norm_num, hX25] at h25_12
      omega
    omega
  · have hY5_eq2 : Y 5 = 2 := by
      by_contra hne
      have hge3 : 3 ≤ Y 5 := by omega
      have h1' : (4 / 3 : ℝ) ^ 2 = (4 / 3 : ℝ) ^ (X 5) := by rw [hX5_2]
      have h2' : (3 / 2 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ (Y 5) := pow_le_pow_right₀ (by norm_num) hge3
      nlinarith
    have hX125 : X 125 = 6 := by
      rw [show (125 : ℕ) = 5 * (5 * 5) by norm_num,
          hX_mul 5 (5 * 5) (by norm_num) (by norm_num),
          hX_mul 5 5 (by norm_num) (by norm_num), hX5_2]
    have hY125 : Y 125 = 6 := by
      rw [show (125 : ℕ) = 5 * (5 * 5) by norm_num,
          hY_mul 5 (5 * 5) (by norm_num) (by norm_num),
          hY_mul 5 5 (by norm_num) (by norm_num), hY5_eq2]
    have h189 := (hshift 125 6 0 (by norm_num) (by omega) (by omega)).1
    rw [show 125 + 2 ^ 6 * 3 ^ 0 = 3 * (3 * (3 * 7)) by norm_num,
        hX_mul 3 _ (by norm_num) (by norm_num),
        hX_mul 3 _ (by norm_num) (by norm_num),
        hX_mul 3 7 (by norm_num) (by norm_num), hX3] at h189
    have hX7_ge3 : 3 ≤ X 7 := by omega
    have hub7 := hub 7 (by decide) (by norm_num)
    have hY7_eq2 : Y 7 = 2 := by
      by_contra hne
      have hge3 : 3 ≤ Y 7 := by omega
      have h1' : (4 / 3 : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ (X 7) := pow_le_pow_right₀ (by norm_num) hX7_ge3
      have h2' : (3 / 2 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ (Y 7) := pow_le_pow_right₀ (by norm_num) hge3
      nlinarith
    have hX7_eq3 : X 7 = 3 := by
      by_contra hne
      have hge4 : 4 ≤ X 7 := by omega
      have h1' : (4 / 3 : ℝ) ^ 4 ≤ (4 / 3 : ℝ) ^ (X 7) := pow_le_pow_right₀ (by norm_num) hge4
      have h2' : (3 / 2 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ (Y 7) := by rw [hY7_eq2]
      nlinarith
    have hX105 : X 105 = 6 := by
      rw [show (105 : ℕ) = 3 * (5 * 7) by norm_num,
          hX_mul 3 _ (by norm_num) (by norm_num),
          hX_mul 5 7 (by norm_num) (by norm_num), hX3, hX5_2, hX7_eq3]
    have hY105 : Y 105 = 6 := by
      rw [show (105 : ℕ) = 3 * (5 * 7) by norm_num,
          hY_mul 3 _ (by norm_num) (by norm_num),
          hY_mul 5 7 (by norm_num) (by norm_num), hY3, hY5_eq2, hY7_eq2]
    have h169 := (hshift 105 6 0 (by norm_num) (by omega) (by omega)).1
    rw [show 105 + 2 ^ 6 * 3 ^ 0 = 13 * 13 by norm_num,
        hX_mul 13 13 (by norm_num) (by norm_num)] at h169
    have hX13_ge3 : 3 ≤ X 13 := by omega
    have hY13_ge4 : 4 ≤ Y 13 := by omega
    have hX169 : 6 ≤ X 169 := by
      rw [show (169 : ℕ) = 13 * 13 by norm_num, hX_mul 13 13 (by norm_num) (by norm_num)]; omega
    have hY169 : 8 ≤ Y 169 := by
      rw [show (169 : ℕ) = 13 * 13 by norm_num, hY_mul 13 13 (by norm_num) (by norm_num)]; omega
    have h250 := (hshift 169 0 4 (by norm_num) (by omega) (by omega)).2
    rw [show 169 + 2 ^ 0 * 3 ^ 4 = 2 * 125 by norm_num,
        hY_mul 2 125 (by norm_num) (by norm_num), hY2, hY125] at h250
    omega

/-! ### 5. Theorem D: `√2` Atom-Case Kill & Pure-Radical Numerator Rigidity -/

/-- **Theorem D1 (`sqrt2_atom_case_impossible`):**
    3-line unconditional kill: if `√2 ∈ N`, `1 + √2 ∈ P_N`, and
    `N ∩ (1, 3√2 - 3] = ∅`, contradiction via
    `(1 + 2√2)² + (1 + √2)² = 2 · 3 · √2 · (1 + √2)`. -/
theorem sqrt2_atom_case_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hs2_mem : Real.sqrt 2 ∈ N)
    (heps_atom : IsAtomIn N (1 + Real.sqrt 2))
    (hgap : ∀ x ∈ N, 1 < x → 3 * Real.sqrt 2 - 3 < x) :
    False := by
  let M := realSubmonoid N h1 hmul
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by have h0 := Real.sqrt_nonneg 2; nlinarith
  have hs2_lt2 : Real.sqrt 2 < 2 := by have h0 := Real.sqrt_nonneg 2; nlinarith
  have hs2_not_nat : ∀ n : ℕ, (n : ℝ) ≠ Real.sqrt 2 :=
    not_mem_nat_of_btwn (n := 1) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨iε, hiε⟩ := exists_idx_of_isAtom e heps_atom
  have hε_val : (freeAtom e iε).val = 1 + Real.sqrt 2 := congr_arg Subtype.val hiε
  obtain ⟨i, hi⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hs2_mem hs2_not_nat
  have hi_eq : i = iε := by
    have h11 := hi 1 1 (by norm_num) (by norm_num)
    have hEq : (⟨((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * Real.sqrt 2,
        lin_comb_mem h1 hmul hplus1 (by norm_num) (by norm_num) hs2_mem⟩ : M) =
        freeAtom e iε := by
      apply Subtype.ext; rw [hε_val]; push_cast; ring
    rw [hEq] at h11
    exact eq_idx_of_freeVal_pos_atom e h11
  subst hi_eq
  have hv_s2 : freeVal e i ⟨Real.sqrt 2, hs2_mem⟩ = 0 := by
    by_contra hne
    have hdiv := div_atom_pow_mem_of_le hge1 e i 1
      (by omega : 1 ≤ freeVal e i ⟨Real.sqrt 2, hs2_mem⟩)
    rw [pow_one, hε_val] at hdiv
    have hlt : Real.sqrt 2 / (1 + Real.sqrt 2) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith [hge1 _ hdiv]
  have h2_mem : (2 : ℝ) ∈ N := by simpa using mem_nat_of_plus1 h1 hplus1 2 (by norm_num)
  have hv_2 : freeVal e i ⟨2, h2_mem⟩ = 0 := by
    have hEq : (⟨2, h2_mem⟩ : M) = ⟨Real.sqrt 2, hs2_mem⟩ ^ 2 := by
      apply Subtype.ext; change (2 : ℝ) = Real.sqrt 2 ^ 2; linarith
    rw [hEq, freeVal_pow, hv_s2, mul_zero]
  have h3_mem : (3 : ℝ) ∈ N := by simpa using mem_nat_of_plus1 h1 hplus1 3 (by norm_num)
  have hv_3 : freeVal e i ⟨3, h3_mem⟩ = 0 := by
    by_contra hne
    have hdiv := div_atom_pow_mem_of_le hge1 e i 1
      (by omega : 1 ≤ freeVal e i ⟨3, h3_mem⟩)
    rw [pow_one, hε_val] at hdiv
    have hEq : (3 : ℝ) / (1 + Real.sqrt 2) = 3 * Real.sqrt 2 - 3 := by
      rw [div_eq_iff (by linarith : (1 + Real.sqrt 2 : ℝ) ≠ 0)]; nlinarith
    rw [hEq] at hdiv
    have hgt1 : 1 < 3 * Real.sqrt 2 - 3 := by nlinarith [Real.sqrt_nonneg 2]
    linarith [hgap _ hdiv hgt1]
  have h12 := hi 1 2 (by norm_num) (by norm_num)
  have hu_mem : (((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * Real.sqrt 2) / (1 + Real.sqrt 2) ∈ N := by
    have hdiv := div_atom_pow_mem_of_le hge1 e i 1 h12
    simpa [hε_val] using hdiv
  have hu2_mem : ((((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * Real.sqrt 2) / (1 + Real.sqrt 2)) ^ 2 + 1 ∈ N := by
    have hsq := hmul _ hu_mem _ hu_mem
    rw [sq]; exact hplus1 _ hsq
  have hkill : (freeAtom e i) ^ 2 *
      ⟨((((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * Real.sqrt 2) / (1 + Real.sqrt 2)) ^ 2 + 1, hu2_mem⟩ =
      ⟨2, h2_mem⟩ * ⟨3, h3_mem⟩ * ⟨Real.sqrt 2, hs2_mem⟩ * freeAtom e i := by
    apply Subtype.ext
    change (freeAtom e i).val ^ 2 *
      (((((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * Real.sqrt 2) / (1 + Real.sqrt 2)) ^ 2 + 1) =
      2 * 3 * Real.sqrt 2 * (freeAtom e i).val
    rw [hε_val]
    have hε0 : (1 + Real.sqrt 2 : ℝ) ≠ 0 := by linarith
    rw [div_pow, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hε0), mul_one]
    push_cast; nlinarith
  have hv := congr_arg (freeVal e i) hkill
  rw [freeVal_mul, freeVal_mul, freeVal_mul, freeVal_mul, freeVal_pow,
      freeVal_freeAtom_self, hv_2, hv_3, hv_s2] at hv
  omega

/-- **Theorem D2 (`pure_radical_numerator_rigidity`):**
    For any free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` and any integers
    `n, a, b ≥ 2` with `gcd(a, b) = 1`, if `n^(a/b) ∈ N` then `n^(1/b) ∈ N`
    with `1 < n^(1/b) < n^(a/b)`; in particular `x₀ ≠ n^(a/b)`. -/
theorem pure_radical_numerator_rigidity (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (n a b : ℕ) (hn : 2 ≤ n) (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hmem : (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) ∈ N) :
    (n : ℝ) ^ ((1 : ℝ) / (b : ℝ)) ∈ N ∧
    1 < (n : ℝ) ^ ((1 : ℝ) / (b : ℝ)) ∧
    (n : ℝ) ^ ((1 : ℝ) / (b : ℝ)) < (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) := by
  let M := realSubmonoid N h1 hmul
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  let xM : M := ⟨(n : ℝ) ^ ((a : ℝ) / (b : ℝ)), hmem⟩
  let nM : M := ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n (by omega)⟩
  have hpow_eq : xM ^ b = nM ^ a := by
    apply Subtype.ext
    change ((n : ℝ) ^ ((a : ℝ) / (b : ℝ))) ^ b = (n : ℝ) ^ a
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((a : ℝ) / (b : ℝ))) b,
        ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hb_ne, Real.rpow_natCast]
  have hdvd_v : ∀ i : I, b ∣ freeVal e i nM := by
    intro i
    have hv := congr_arg (freeVal e i) hpow_eq
    rw [freeVal_pow, freeVal_pow] at hv
    exact hcop.symm.dvd_of_dvd_mul_left ⟨freeVal e i xM, hv.symm⟩
  let f : I →₀ ℕ := (Multiplicative.toAdd (e nM)).mapRange (fun k => k / b) (Nat.zero_div b)
  let yM : M := e.symm (Multiplicative.ofAdd f)
  have hy_pow : yM ^ b = nM := by
    apply e.injective
    apply Equiv.injective Multiplicative.toAdd
    ext i
    have hvy : freeVal e i yM = f i := by simp [freeVal, yM]
    have hv : freeVal e i (yM ^ b) = freeVal e i nM := by
      rw [freeVal_pow, hvy]
      simp only [f, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hdvd_v i)
    exact hv
  have hy_val : yM.val = (n : ℝ) ^ ((1 : ℝ) / (b : ℝ)) := by
    have hyb : yM.val ^ b = (n : ℝ) := congr_arg Subtype.val hy_pow
    have hy_nn : 0 ≤ yM.val := le_trans zero_le_one (hge1 yM.val yM.property)
    calc yM.val = (yM.val ^ (b : ℝ)) ^ ((1 : ℝ) / (b : ℝ)) := by
          rw [← Real.rpow_mul hy_nn, mul_one_div_cancel hb_ne, Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) / (b : ℝ)) := by rw [Real.rpow_natCast, hyb]
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h1b_pos : (0 : ℝ) < 1 / (b : ℝ) := by positivity
  have h1b_lt : (1 : ℝ) / (b : ℝ) < (a : ℝ) / (b : ℝ) := by
    rw [div_lt_div_iff_of_pos_right (by exact_mod_cast (show 0 < b by omega) : (0 : ℝ) < (b : ℝ))]
    exact_mod_cast (show 1 < a by omega)
  exact ⟨hy_val ▸ yM.property,
    Real.one_lt_rpow hn_gt1 h1b_pos,
    Real.rpow_lt_rpow_of_exponent_lt hn_gt1 h1b_lt⟩

/-! ### 6. Theorem E: Structural Laws on `(1, φ)`, `|F| ≥ 5`, `A₂` Pentagon & Arc Exclusion -/

/-- **Theorem E1 (`zero_shifted_atoms`):**
    If `N ⊆ ℝ_{≥ 1}` is a free `+1`-closed submonoid with `N ∩ (1, x₀) = ∅`
    (`x₀ > 1`), then for EVERY `t ∈ N \ ℕ_{>0}` and `a, b ∈ ℕ_{>0}` with
    `a + b * t > 1 / (x₀ - 1)`, the element `a + b * t` is composite in `N`. -/
theorem zero_shifted_atoms (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x₀ : ℝ} (hx₀1 : 1 < x₀) (hgap : ∀ x ∈ N, 1 < x → x₀ ≤ x)
    {t : ℝ} (ht : t ∈ N) (htN : ∀ n : ℕ, (n : ℝ) ≠ t)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlarge : 1 / (x₀ - 1) < (a : ℝ) + (b : ℝ) * t) :
    ∃ u ∈ N, ∃ v ∈ N, 1 < u ∧ 1 < v ∧ u * v = (a : ℝ) + (b : ℝ) * t := by
  have hab_mem : (a : ℝ) + (b : ℝ) * t ∈ N := lin_comb_mem h1 hmul hplus1 ha hb ht
  have hab_gt1 : 1 < (a : ℝ) + (b : ℝ) * t := by
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have htR : (1 : ℝ) ≤ t := hge1 t ht
    nlinarith
  have hnot_atom : ¬ IsAtomIn N ((a : ℝ) + (b : ℝ) * t) := by
    intro hatom
    obtain ⟨iπ, hiπ⟩ := exists_idx_of_isAtom e hatom
    have hπ_val : (freeAtom e iπ).val = (a : ℝ) + (b : ℝ) * t := congr_arg Subtype.val hiπ
    obtain ⟨i, hi⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e ht htN
    have hi_eq : i = iπ := by
      have hab1 := hi a b ha hb
      have hEq : (⟨(a : ℝ) + (b : ℝ) * t, hab_mem⟩ : realSubmonoid N h1 hmul) =
          freeAtom e iπ := Subtype.ext hπ_val.symm
      rw [hEq] at hab1
      exact eq_idx_of_freeVal_pos_atom e hab1
    subst hi_eq
    have hnext := hi (a + 1) b (by omega) hb
    have hdiv := div_atom_pow_mem_of_le hge1 e i 1 hnext
    rw [pow_one, hπ_val] at hdiv
    have hEq : (((a + 1 : ℕ) : ℝ) + (b : ℝ) * t) / ((a : ℝ) + (b : ℝ) * t) =
        1 + 1 / ((a : ℝ) + (b : ℝ) * t) := by
      have h0 : ((a : ℝ) + (b : ℝ) * t) ≠ 0 := by linarith
      push_cast; field_simp [h0]; ring
    rw [hEq] at hdiv
    have hgt1 : 1 < 1 + 1 / ((a : ℝ) + (b : ℝ) * t) := by
      have : 0 < 1 / ((a : ℝ) + (b : ℝ) * t) := by positivity
      linarith
    have hx0_le := hgap _ hdiv hgt1
    have h1' : x₀ - 1 ≤ 1 / ((a : ℝ) + (b : ℝ) * t) := by linarith
    have h2' : ((a : ℝ) + (b : ℝ) * t) * (x₀ - 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1' (by linarith : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) * t)
      rwa [mul_one_div_cancel (by linarith : (a : ℝ) + (b : ℝ) * t ≠ 0)] at this
    have h3' : 1 < ((a : ℝ) + (b : ℝ) * t) * (x₀ - 1) := by
      have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < x₀ - 1)).mp hlarge
      linarith
    linarith
  unfold IsAtomIn at hnot_atom
  push Not at hnot_atom
  obtain ⟨u, hu, v, hv, huv, hu1, hv1⟩ := hnot_atom hab_mem (ne_of_gt hab_gt1)
  exact ⟨u, hu, v, hv, lt_of_le_of_ne (hge1 u hu) (Ne.symm hu1),
    lt_of_le_of_ne (hge1 v hv) (Ne.symm hv1), huv⟩

/-- **Theorem E2 (`square_factorization_law`):**
    In ANY free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` (zero discreteness!),
    if `x ∈ N \ ℕ_{>0}` and `π ∈ P_N` satisfy `1 + x = π²`, then `π ∣_N (1 + π)`. -/
theorem square_factorization_law (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x π : ℝ} (hx : x ∈ N) (hxN : ∀ n : ℕ, (n : ℝ) ≠ x)
    (hπ : IsAtomIn N π) (hsq : 1 + x = π ^ 2) :
    ∃ q ∈ N, π * q = 1 + π := by
  let M := realSubmonoid N h1 hmul
  obtain ⟨iπ, hiπ⟩ := exists_idx_of_isAtom e hπ
  have hπ_val : (freeAtom e iπ).val = π := congr_arg Subtype.val hiπ
  have hπ_pos : 0 < π := lt_of_lt_of_le zero_lt_one (hge1 π hπ.1)
  obtain ⟨i, hi⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hx hxN
  have hi_eq : i = iπ := by
    have h11 := hi 1 1 (by norm_num) (by norm_num)
    have hEq : (⟨((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * x,
        lin_comb_mem h1 hmul hplus1 (by norm_num) (by norm_num) hx⟩ : M) =
        (freeAtom e iπ) ^ 2 := by
      apply Subtype.ext
      change ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * x = (freeAtom e iπ).val ^ 2
      rw [hπ_val]; push_cast; linarith
    rw [hEq, freeVal_pow] at h11
    exact eq_idx_of_freeVal_pos_atom e (by omega)
  subst hi_eq
  have h21 := hi 2 1 (by norm_num) (by norm_num)
  have hdiv := div_atom_pow_mem_of_le hge1 e i 1 h21
  rw [pow_one, hπ_val] at hdiv
  have hdiv_eq : (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * x) / π = (1 + π ^ 2) / π := by
    push_cast; congr 1; linarith
  rw [hdiv_eq] at hdiv
  have hplus2 : (1 + π ^ 2) / π + 2 ∈ N := by
    simpa [Nat.cast_ofNat] using add_nat_mem hplus1 hdiv 2
  have hsq_eq : (1 + π ^ 2) / π + 2 = (1 + π) ^ 2 / π := by
    field_simp [hπ_pos.ne']; ring
  rw [hsq_eq] at hplus2
  have h1π_mem : 1 + π ∈ N := by simpa [add_comm] using hplus1 π hπ.1
  have hprod : freeAtom e i * ⟨(1 + π) ^ 2 / π, hplus2⟩ = ⟨1 + π, h1π_mem⟩ ^ 2 := by
    apply Subtype.ext
    change (freeAtom e i).val * ((1 + π) ^ 2 / π) = (1 + π) ^ 2
    rw [hπ_val, mul_div_cancel₀ _ hπ_pos.ne']
  have hv := congr_arg (freeVal e i) hprod
  rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_self] at hv
  have hpos : 1 ≤ freeVal e i ⟨1 + π, h1π_mem⟩ := by omega
  simpa [hπ_val] using dvd_atom_of_freeVal_pos hge1 e i hpos

private theorem exists_pow_two_gt_poly (A c k : ℕ) :
    ∃ t : ℕ, A * (t + c) ^ k < 2 ^ t := by
  set B : ℕ := max (A * 2 ^ c) 1
  set s : ℕ := max (B * (k + 1) ^ k) (c + 1)
  set v : ℕ := (k + 1) * s
  have hv_ge : c ≤ v := by
    have : s ≤ (k + 1) * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  refine ⟨v - c, ?_⟩
  have hvc : v - c + c = v := Nat.sub_add_cancel hv_ge
  rw [hvc]
  have hs_lt : s < 2 ^ s := Nat.lt_two_pow_self
  have hpow_le : s ^ k ≤ (2 ^ s) ^ k := Nat.pow_le_pow_left (le_of_lt hs_lt) k
  have hB_le : B * (k + 1) ^ k ≤ s := le_max_left _ _
  have hBv : B * v ^ k < 2 ^ v := by
    have hv_eq : v ^ k = (k + 1) ^ k * s ^ k := mul_pow (k + 1) s k
    have h2v : 2 ^ v = 2 ^ s * (2 ^ s) ^ k := by
      rw [show v = s + s * k by simp only [v]; ring, pow_add, pow_mul]
    rw [hv_eq, ← mul_assoc, h2v]
    have h1' : B * (k + 1) ^ k < 2 ^ s := lt_of_le_of_lt hB_le hs_lt
    have hpos : 0 < (2 ^ s) ^ k := by positivity
    calc B * (k + 1) ^ k * s ^ k
        ≤ B * (k + 1) ^ k * (2 ^ s) ^ k := Nat.mul_le_mul_left _ hpow_le
      _ < 2 ^ s * (2 ^ s) ^ k := Nat.mul_lt_mul_of_pos_right h1' hpos
  have hA2c : A * 2 ^ c ≤ B := le_max_left _ _
  have h2vc : 2 ^ v = 2 ^ (v - c) * 2 ^ c := by rw [← pow_add, hvc]
  have hmul_lt : A * v ^ k * 2 ^ c < 2 ^ (v - c) * 2 ^ c := by
    calc A * v ^ k * 2 ^ c = A * 2 ^ c * v ^ k := by ring
      _ ≤ B * v ^ k := Nat.mul_le_mul_right _ hA2c
      _ < 2 ^ v := hBv
      _ = 2 ^ (v - c) * 2 ^ c := h2vc
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

private theorem finsupp_sum_apply {ι α : Type*} (s : Finset ι) (g : ι → (α →₀ ℕ)) (j : α) :
    (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (f : ι → ℕ) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private theorem real_finset_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem real_finset_single_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  have hrest : 1 ≤ ∏ i ∈ s.erase a, f i :=
    real_finset_one_le_prod (s.erase a) f fun i hi => hf i (Finset.mem_of_mem_erase hi)
  have hfa : 0 ≤ f a := le_trans zero_le_one (hf a ha)
  nlinarith

private theorem prod_freeAtom_pow_eq {N : Set ℝ} {h1 : (1 : ℝ) ∈ N}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (x : realSubmonoid N h1 hmul) :
    ∏ i ∈ (Multiplicative.toAdd (e x)).support, (freeAtom e i) ^ (freeVal e i x) = x := by
  apply e.injective
  apply Equiv.injective Multiplicative.toAdd
  rw [map_prod, toAdd_prod]
  have hterm : ∀ i : I,
      Multiplicative.toAdd (e ((freeAtom e i) ^ (freeVal e i x))) =
      Finsupp.single i ((Multiplicative.toAdd (e x)) i) := by
    intro i
    rw [map_pow, toAdd_pow]
    simp [freeAtom, freeVal]
  simp_rw [hterm]
  exact Finsupp.sum_single (Multiplicative.toAdd (e x))

/-- **Theorem E3 (`infinitely_many_nonint_atoms`):**
    For ANY free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` strictly containing `ℕ_{>0}`
    (ZERO discreteness assumed!), the set `P_N \ ℕ_{>0}` of non-integer atoms is infinite! -/
theorem infinitely_many_nonint_atoms (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hstrict : ∃ α ∈ N, ∀ n : ℕ, (n : ℝ) ≠ α) :
    {π : ℝ | IsAtomIn N π ∧ ∀ n : ℕ, (n : ℝ) ≠ π}.Infinite := by
  classical
  let M := realSubmonoid N h1 hmul
  intro hfin
  let Sset : Set I := {i : I | ∀ n : ℕ, (n : ℝ) ≠ (freeAtom e i).val}
  have hinj : Function.Injective (fun i : I => (freeAtom e i).val) := by
    intro i j hij
    have heq : freeAtom e i = freeAtom e j := Subtype.ext hij
    have hv := congr_arg (freeVal e i) heq
    rw [freeVal_freeAtom_self] at hv
    by_contra hne
    rw [freeVal_freeAtom_ne e (Ne.symm hne)] at hv
    exact one_ne_zero hv
  have hSfin : Sset.Finite :=
    (hfin.preimage (Set.injOn_of_injective hinj)).subset (fun i hi => ⟨freeAtom_isAtom e i, hi⟩)
  let S : Finset I := hSfin.toFinset
  have hmemS : ∀ i : I, i ∈ S ↔ ∀ n : ℕ, (n : ℝ) ≠ (freeAtom e i).val := by
    intro i; simp [S, Sset]
  have hnat_of_disj : ∀ x : M, Disjoint (Multiplicative.toAdd (e x)).support S →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) = x.val := by
    intro x hdisj
    have hprod := prod_freeAtom_pow_eq e x
    have hval : x.val = ∏ i ∈ (Multiplicative.toAdd (e x)).support,
        (freeAtom e i).val ^ (freeVal e i x) := by
      have := congr_arg Subtype.val hprod.symm
      simpa using this
    have hnat_i : ∀ i ∈ (Multiplicative.toAdd (e x)).support,
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) = (freeAtom e i).val := by
      intro i hi
      have hnotS : i ∉ S := Finset.disjoint_left.mp hdisj hi
      rw [hmemS] at hnotS
      push Not at hnotS
      obtain ⟨m, hm⟩ := hnotS
      have hm_pos : 0 < m := by
        by_contra h0
        have : m = 0 := by omega
        subst this; simp at hm; linarith [freeAtom_gt_one hge1 e i]
      exact ⟨m, hm_pos, hm⟩
    choose fn hfn_pos hfn_eq using hnat_i
    refine ⟨∏ i ∈ (Multiplicative.toAdd (e x)).support.attach,
        (fn i.1 i.2) ^ (freeVal e i.1 x), ?_, ?_⟩
    · exact Finset.prod_pos fun i _ => pow_pos (hfn_pos i.1 i.2) _
    · rw [hval, Nat.cast_prod]
      symm
      rw [← Finset.prod_attach]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.cast_pow, hfn_eq i.1 i.2]
  -- Shared S-splitting factorization for any element x : M
  have hsplit_S : ∀ x : M, ∃ n : ℕ, 0 < n ∧
      x.val = (n : ℝ) * ∏ i ∈ S, (freeAtom e i).val ^ (freeVal e i x) := by
    intro x
    let f_off : I →₀ ℕ := (Multiplicative.toAdd (e x)).filter (fun i => i ∉ S)
    let x_off : M := e.symm (Multiplicative.ofAdd f_off)
    have hdisj_off : Disjoint (Multiplicative.toAdd (e x_off)).support S := by
      rw [Finset.disjoint_left]
      intro i hi hiS
      have hmem_f : i ∈ f_off.support := by simpa [x_off] using hi
      exact (Finsupp.mem_support_iff.mp hmem_f) (by simp [f_off, hiS])
    obtain ⟨n, hn_pos, hn_eq⟩ := hnat_of_disj x_off hdisj_off
    have hfact : x = x_off * ∏ i ∈ S, (freeAtom e i) ^ (freeVal e i x) := by
      apply e.injective
      apply Equiv.injective Multiplicative.toAdd
      rw [map_mul, toAdd_mul, map_prod, toAdd_prod]
      ext j
      rw [add_apply, finsupp_sum_apply]
      have h1' : (Multiplicative.toAdd (e x_off)) j =
          if j ∉ S then (Multiplicative.toAdd (e x)) j else 0 := by
        simp [x_off, f_off, Finsupp.filter_apply]
      have h2' : ∑ i ∈ S, (Multiplicative.toAdd (e ((freeAtom e i) ^ (freeVal e i x)))) j =
          if j ∈ S then (Multiplicative.toAdd (e x)) j else 0 := by
        have hterm : ∀ i ∈ S, (Multiplicative.toAdd (e ((freeAtom e i) ^ (freeVal e i x)))) j =
            if i = j then (Multiplicative.toAdd (e x)) i else 0 := by
          intro i _
          change freeVal e j ((freeAtom e i) ^ (freeVal e i x)) = _
          rw [freeVal_pow]
          by_cases hij : i = j
          · subst hij; rw [freeVal_freeAtom_self, mul_one]; simp [freeVal]
          · rw [freeVal_freeAtom_ne e hij, mul_zero]; simp [hij]
        rw [Finset.sum_congr rfl hterm]
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro h; exact absurd hjS h
        · simp only [hjS, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hij : i ≠ j := fun h => hjS (h ▸ hi)
          simp [hij]
      rw [h1', h2']
      by_cases hjS : j ∈ S <;> simp [hjS]
    refine ⟨n, hn_pos, ?_⟩
    have := congr_arg Subtype.val hfact
    simpa [hn_eq] using this
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rcases hstrict with ⟨α, hαN, hα_not_nat⟩
    have hdisj : Disjoint (Multiplicative.toAdd (e ⟨α, hαN⟩)).support S := by
      rw [hempty]; exact Finset.disjoint_empty_right _
    obtain ⟨n, _, hnq⟩ := hnat_of_disj ⟨α, hαN⟩ hdisj
    exact hα_not_nat n hnq
  by_cases hirr : ∃ i₀ ∈ S, ∀ q : ℚ, (q : ℝ) ≠ (freeAtom e i₀).val
  · -- Case 1: Irrational atom in S ⇒ counting contradiction 2^t ≤ C * r^k * (t + c₀ + 1)^k
    obtain ⟨i₀, _, hi₀_irr⟩ := hirr
    set α : ℝ := (freeAtom e i₀).val
    have hα_mem : α ∈ N := (freeAtom e i₀).property
    have hα_gt1 : 1 < α := freeAtom_gt_one hge1 e i₀
    have hS_img_ne : (S.image (fun i => (freeAtom e i).val)).Nonempty := hS_ne.image _
    set δ : ℝ := (S.image (fun i => (freeAtom e i).val)).min' hS_img_ne
    have hδ_gt1 : 1 < δ := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem _ hS_img_ne)
      change 1 < (S.image (fun i => (freeAtom e i).val)).min' hS_img_ne
      rw [← hj]; exact freeAtom_gt_one hge1 e j
    have hδ_le : ∀ i ∈ S, δ ≤ (freeAtom e i).val := fun i hi =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
    obtain ⟨r0, hr0⟩ := exists_nat_gt (1 / (δ - 1))
    set r : ℕ := max r0 1
    have hδr_ge2 : (2 : ℝ) ≤ δ ^ r := by
      have h1' : 1 + (r : ℝ) * (δ - 1) ≤ (1 + (δ - 1)) ^ r :=
        one_add_mul_le_pow (by linarith) r
      have h1'' : (1 + (δ - 1)) ^ r = δ ^ r := by ring
      have h2' : 1 < (r : ℝ) * (δ - 1) := by
        have hgt : 1 / (δ - 1) < (r : ℝ) :=
          lt_of_lt_of_le hr0 (by exact_mod_cast le_max_left r0 1)
        exact (div_lt_iff₀ (by linarith)).mp hgt
      linarith
    set C : ℕ := Nat.ceil (1 + α)
    have h1α_leC : 1 + α ≤ (C : ℝ) := Nat.le_ceil (1 + α)
    set c₀ : ℕ := C
    have hC_le_pow : C ≤ 2 ^ c₀ := le_of_lt Nat.lt_two_pow_self
    set k : ℕ := S.card
    obtain ⟨t, ht_big⟩ := exists_pow_two_gt_poly (C * r ^ k) (c₀ + 1) k
    set Msz : ℕ := 2 ^ t
    set E : ℕ := r * (t + c₀ + 1)
    set X : ℝ := (Msz : ℝ) * (1 + α)
    have hX_lt_δE : X < δ ^ E := by
      have h1' : X ≤ (2 ^ (t + c₀) : ℝ) := by
        calc X = (2 ^ t : ℝ) * (1 + α) := by simp [X, Msz]
          _ ≤ (2 ^ t : ℝ) * (C : ℝ) := mul_le_mul_of_nonneg_left h1α_leC (by positivity)
          _ ≤ (2 ^ t : ℝ) * (2 ^ c₀ : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hC_le_pow) (by positivity)
          _ = (2 ^ (t + c₀) : ℝ) := by rw [pow_add]
      have h2' : (2 ^ (t + c₀) : ℝ) < (2 ^ (t + c₀ + 1) : ℝ) := by
        rw [pow_succ]; linarith [show (0 : ℝ) < 2 ^ (t + c₀) by positivity]
      have h3' : (2 ^ (t + c₀ + 1) : ℝ) ≤ δ ^ E := by
        calc (2 ^ (t + c₀ + 1) : ℝ) ≤ (δ ^ r) ^ (t + c₀ + 1) :=
              pow_le_pow_left₀ (by norm_num) hδr_ge2 _
          _ = δ ^ E := by rw [← pow_mul]
      linarith
    let L : Finset (ℕ × ℕ) := Finset.Icc 1 Msz ×ˢ Finset.Icc 1 Msz
    let Rfin : Finset (ℕ × (S → Fin E)) :=
      Finset.Icc 1 (C * Msz) ×ˢ (Finset.univ : Finset (S → Fin E))
    let φL : ℕ × ℕ → ℝ := fun ab => (ab.1 : ℝ) + (ab.2 : ℝ) * α
    let φR : ℕ × (S → Fin E) → ℝ := fun nf =>
      (nf.1 : ℝ) * ∏ i ∈ S.attach, (freeAtom e i.1).val ^ (nf.2 i).val
    have hφL_inj : Set.InjOn φL L := by
      intro p₁ _ p₂ _ hEq
      simp only [φL] at hEq
      have hb_eq : p₁.2 = p₂.2 := by
        by_contra hne
        let q : ℚ := ((p₂.1 : ℚ) - (p₁.1 : ℚ)) / ((p₁.2 : ℚ) - (p₂.2 : ℚ))
        have hden : ((p₁.2 : ℝ) - (p₂.2 : ℝ)) ≠ 0 := by
          intro h0; apply hne
          have : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by linarith
          exact_mod_cast this
        have hq : (q : ℝ) = α := by
          simp only [q, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
          rw [div_eq_iff hden]; linarith
        exact hi₀_irr q hq
      have ha_eq : p₁.1 = p₂.1 := by
        rw [hb_eq] at hEq
        have : (p₁.1 : ℝ) = (p₂.1 : ℝ) := by linarith
        exact_mod_cast this
      exact Prod.ext ha_eq hb_eq
    have hsub : L.image φL ⊆ Rfin.image φR := by
      intro y hy
      obtain ⟨ab, habL, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_product.mp habL with ⟨haM, hbM⟩
      have ha1 : 1 ≤ ab.1 := (Finset.mem_Icc.mp haM).1
      have ha_le : ab.1 ≤ Msz := (Finset.mem_Icc.mp haM).2
      have hb1 : 1 ≤ ab.2 := (Finset.mem_Icc.mp hbM).1
      have hb_le : ab.2 ≤ Msz := (Finset.mem_Icc.mp hbM).2
      have hyN : φL ab ∈ N := lin_comb_mem h1 hmul hplus1 (by omega) (by omega) hα_mem
      have hy_leX : φL ab ≤ X := by
        have h1' : (ab.1 : ℝ) ≤ (Msz : ℝ) := by exact_mod_cast ha_le
        have h2' : (ab.2 : ℝ) ≤ (Msz : ℝ) := by exact_mod_cast hb_le
        simp only [φL, X]; nlinarith
      let yM : M := ⟨φL ab, hyN⟩
      obtain ⟨ny, hny_pos, hval_fact⟩ := hsplit_S yM
      change φL ab = (ny : ℝ) * ∏ i ∈ S, (freeAtom e i).val ^ (freeVal e i yM) at hval_fact
      have hprod_ge1 : (1 : ℝ) ≤ ∏ i ∈ S, (freeAtom e i).val ^ (freeVal e i yM) :=
        real_finset_one_le_prod S _ fun i _ => one_le_pow₀ (le_of_lt (freeAtom_gt_one hge1 e i))
      have hny_le : ny ≤ C * Msz := by
        have hnyR : (ny : ℝ) ≤ X := by nlinarith
        have hX_le : X ≤ ((C * Msz : ℕ) : ℝ) := by
          simp only [X, Nat.cast_mul]; nlinarith
        exact_mod_cast le_trans hnyR hX_le
      have hv_lt_E : ∀ i : S, freeVal e i.1 yM < E := by
        intro i
        by_contra hge; push Not at hge
        have hδE_le : δ ^ E ≤ (freeAtom e i.1).val ^ (freeVal e i.1 yM) :=
          le_trans (pow_le_pow_right₀ hδ_gt1.le hge)
            (pow_le_pow_left₀ (by linarith) (hδ_le i.1 i.2) _)
        have hsingle : (freeAtom e i.1).val ^ (freeVal e i.1 yM) ≤
            ∏ j ∈ S, (freeAtom e j).val ^ (freeVal e j yM) :=
          real_finset_single_le_prod S _
            (fun j _ => one_le_pow₀ (le_of_lt (freeAtom_gt_one hge1 e j))) i.2
        have hny1 : (1 : ℝ) ≤ (ny : ℝ) := by exact_mod_cast hny_pos
        nlinarith
      refine Finset.mem_image.mpr ⟨(ny, fun i => ⟨freeVal e i.1 yM, hv_lt_E i⟩), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hny_pos, hny_le⟩, Finset.mem_univ _⟩
      · simp only [φR]
        rw [hval_fact]
        congr 1
        exact Finset.prod_attach S (fun i => (freeAtom e i).val ^ (freeVal e i yM))
    have hcard_le : (L.image φL).card ≤ (Rfin.image φR).card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hφL_inj] at hcard_le
    have hLcard : L.card = Msz * Msz := by simp [L]
    have hRcard : (Rfin.image φR).card ≤ C * Msz * E ^ k := by
      calc (Rfin.image φR).card ≤ Rfin.card := Finset.card_image_le
        _ = (Finset.Icc 1 (C * Msz)).card * (Finset.univ : Finset (S → Fin E)).card :=
            Finset.card_product _ _
        _ = C * Msz * E ^ k := by simp [k]
    rw [hLcard] at hcard_le
    have hbound : Msz * Msz ≤ C * Msz * E ^ k := le_trans hcard_le hRcard
    have hMsz_pos : 0 < Msz := by positivity
    have hcancel : Msz ≤ C * E ^ k :=
      Nat.le_of_mul_le_mul_right (by linarith : Msz * Msz ≤ (C * E ^ k) * Msz) hMsz_pos
    have hEk : C * E ^ k = C * r ^ k * (t + (c₀ + 1)) ^ k := by
      simp only [E, mul_pow]; ring
    rw [hEk] at hcancel
    have : 2 ^ t ≤ C * r ^ k * (t + (c₀ + 1)) ^ k := hcancel
    omega
  · -- Case 2: Every atom in S is rational ⇒ all primes p > Pbad are atoms, contradicting Theorem A!
    push Not at hirr
    choose qS hqS using hirr
    obtain ⟨i₀, hi₀S⟩ := hS_ne
    obtain ⟨j_star, hj_star⟩ := rational_common_atom_divides_all_ge_two N h1 hge1 hmul hplus1 e
      (q := qS i₀ hi₀S) (by rw [hqS i₀ hi₀S]; exact (freeAtom e i₀).property)
      (by rw [hqS i₀ hi₀S]; exact (hmemS i₀).mp hi₀S)
    set Pbad : ℕ := ∏ i ∈ S.attach, ((qS i.1 i.2).num.natAbs * (qS i.1 i.2).den)
    have hq_pos : ∀ (i : I) (hi : i ∈ S), 0 < qS i hi := fun i hi => by
      have h1' : (1 : ℝ) < (qS i hi : ℝ) := by rw [hqS i hi]; exact freeAtom_gt_one hge1 e i
      exact_mod_cast lt_trans zero_lt_one h1'
    have hPbad_pos : 0 < Pbad := Finset.prod_pos fun i _ =>
      Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (hq_pos i.1 i.2).ne')) (qS i.1 i.2).den_pos
    have hprime_atom : ∀ p : ℕ, Nat.Prime p → Pbad < p → IsAtomIn N (p : ℝ) := by
      intro p hp hp_gt
      let pM : M := ⟨(p : ℝ), mem_nat_of_plus1 h1 hplus1 p hp.pos⟩
      have hv_zero : ∀ i ∈ S, freeVal e i pM = 0 := by
        obtain ⟨n, hn_pos, hval_fact'⟩ := hsplit_S pM
        have hval_fact : (p : ℝ) = (n : ℝ) * ∏ i ∈ S.attach,
            ((qS i.1 i.2).num.natAbs : ℝ) ^ (freeVal e i.1 pM) /
            ((qS i.1 i.2).den : ℝ) ^ (freeVal e i.1 pM) := by
          have h1' : (p : ℝ) = (n : ℝ) * ∏ i ∈ S, (freeAtom e i).val ^ (freeVal e i pM) :=
            hval_fact'
          rw [h1', ← Finset.prod_attach S]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← hqS i.1 i.2, Rat.cast_def, div_pow]
          have hnn : 0 ≤ (qS i.1 i.2).num := Rat.num_nonneg.mpr (hq_pos i.1 i.2).le
          have hnumZ : ((qS i.1 i.2).num.natAbs : ℤ) = (qS i.1 i.2).num :=
            Int.natAbs_of_nonneg hnn
          have hnumR : ((qS i.1 i.2).num : ℝ) = ((qS i.1 i.2).num.natAbs : ℝ) :=
            ((Int.cast_natCast _).symm.trans (congrArg (Int.cast : ℤ → ℝ) hnumZ)).symm
          rw [hnumR]
        set A : ℕ := ∏ i ∈ S.attach, (qS i.1 i.2).num.natAbs ^ (freeVal e i.1 pM)
        set B : ℕ := ∏ i ∈ S.attach, (qS i.1 i.2).den ^ (freeVal e i.1 pM)
        have hB_pos : 0 < B := Finset.prod_pos fun i _ => pow_pos (qS i.1 i.2).den_pos _
        have hpB_eq : p * B = n * A := by
          have hR : (p : ℝ) * (B : ℝ) = (n : ℝ) * (A : ℝ) := by
            rw [hval_fact, Finset.prod_div_distrib]
            have hBR : (B : ℝ) = ∏ i ∈ S.attach, ((qS i.1 i.2).den : ℝ) ^ (freeVal e i.1 pM) := by
              simp [B]
            have hAR : (A : ℝ) = ∏ i ∈ S.attach, ((qS i.1 i.2).num.natAbs : ℝ) ^ (freeVal e i.1 pM) := by
              simp [A]
            rw [← hAR, ← hBR]
            have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB_pos.ne'
            field_simp [hB0]
          exact_mod_cast hR
        have hp_ndvd_A : ¬ (p ∣ A) := by
          intro hdvd
          obtain ⟨i, _, hi_dvd⟩ := prime_dvd_finset_prod hp S.attach _ hdvd
          have hbase := hp.dvd_of_dvd_pow hi_dvd
          have hnum_pos : 0 < (qS i.1 i.2).num.natAbs :=
            Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (hq_pos i.1 i.2).ne')
          have hle_Pbad : (qS i.1 i.2).num.natAbs ≤ Pbad := by
            have hd1 : (qS i.1 i.2).num.natAbs ∣ (qS i.1 i.2).num.natAbs * (qS i.1 i.2).den :=
              dvd_mul_right _ _
            have hd2 : (qS i.1 i.2).num.natAbs * (qS i.1 i.2).den ∣ Pbad :=
              Finset.dvd_prod_of_mem _ (Finset.mem_attach _ i)
            exact Nat.le_of_dvd hPbad_pos (dvd_trans hd1 hd2)
          have hle_num : p ≤ (qS i.1 i.2).num.natAbs := Nat.le_of_dvd hnum_pos hbase
          omega
        have hp_dvd_n : p ∣ n := (hp.dvd_mul.mp ⟨B, hpB_eq.symm⟩).resolve_right hp_ndvd_A
        have hp_le_n : p ≤ n := Nat.le_of_dvd hn_pos hp_dvd_n
        intro i hiS
        by_contra hne
        have hv_pos : 1 ≤ freeVal e i pM := by omega
        have hgt1 : 1 < (freeAtom e i).val ^ (freeVal e i pM) :=
          one_lt_pow₀ (freeAtom_gt_one hge1 e i) (by omega)
        have hprod_gt1 : 1 < ∏ j ∈ S, (freeAtom e j).val ^ (freeVal e j pM) :=
          lt_of_lt_of_le hgt1 (real_finset_single_le_prod S _
            (fun j _ => one_le_pow₀ (le_of_lt (freeAtom_gt_one hge1 e j))) hiS)
        have hn_ge_p : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp_le_n
        have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hval_p : (p : ℝ) = (n : ℝ) * ∏ j ∈ S, (freeAtom e j).val ^ (freeVal e j pM) :=
          hval_fact'
        nlinarith
      refine ⟨pM.property, by exact_mod_cast hp.ne_one, fun u hu v hv huv => ?_⟩
      let uM : M := ⟨u, hu⟩
      let vM : M := ⟨v, hv⟩
      have huvM : uM * vM = pM := Subtype.ext huv
      have hdisj_u : Disjoint (Multiplicative.toAdd (e uM)).support S := by
        rw [Finset.disjoint_left]
        intro i hi hiS
        have h0 := hv_zero i hiS
        rw [← huvM, freeVal_mul] at h0
        have hpos : 0 < freeVal e i uM := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        omega
      have hdisj_v : Disjoint (Multiplicative.toAdd (e vM)).support S := by
        rw [Finset.disjoint_left]
        intro i hi hiS
        have h0 := hv_zero i hiS
        rw [← huvM, freeVal_mul] at h0
        have hpos : 0 < freeVal e i vM := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        omega
      obtain ⟨nu, _, hnu⟩ := hnat_of_disj uM hdisj_u
      obtain ⟨nv, _, hnv⟩ := hnat_of_disj vM hdisj_v
      have hprodN : nu * nv = p := by
        have : ((nu * nv : ℕ) : ℝ) = (p : ℝ) := by push_cast; rw [hnu, hnv]; exact huv
        exact_mod_cast this
      rcases hp.eq_one_or_self_of_dvd nu ⟨nv, hprodN.symm⟩ with rfl | rfl
      · left; change ((1 : ℕ) : ℝ) = u at hnu; simpa using hnu.symm
      · right
        have hnv1 : nv = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hprodN)
        rw [hnv1] at hnv; change ((1 : ℕ) : ℝ) = v at hnv; simpa using hnv.symm
    obtain ⟨p₁, hp₁_gt, hp₁⟩ := Nat.exists_infinite_primes (Pbad + 1)
    obtain ⟨p₂, hp₂_gt, hp₂⟩ := Nat.exists_infinite_primes (p₁ + 1)
    obtain ⟨i₁, hi₁⟩ := exists_idx_of_isAtom e (hprime_atom p₁ hp₁ (by omega))
    obtain ⟨i₂, hi₂⟩ := exists_idx_of_isAtom e (hprime_atom p₂ hp₂ (by omega))
    have hj1 : j_star = i₁ := by
      have hpos := hj_star p₁ hp₁.two_le
      have hEq : (⟨(p₁ : ℝ), mem_nat_of_plus1 h1 hplus1 p₁ hp₁.pos⟩ : M) = freeAtom e i₁ :=
        hi₁.symm
      rw [hEq] at hpos
      exact eq_idx_of_freeVal_pos_atom e hpos
    have hj2 : j_star = i₂ := by
      have hpos := hj_star p₂ hp₂.two_le
      have hEq : (⟨(p₂ : ℝ), mem_nat_of_plus1 h1 hplus1 p₂ hp₂.pos⟩ : M) = freeAtom e i₂ :=
        hi₂.symm
      rw [hEq] at hpos
      exact eq_idx_of_freeVal_pos_atom e hpos
    have hsame : (p₁ : ℝ) = (p₂ : ℝ) := by
      have h1' : (freeAtom e i₁).val = (p₁ : ℝ) := congr_arg Subtype.val hi₁
      have h2' : (freeAtom e i₂).val = (p₂ : ℝ) := congr_arg Subtype.val hi₂
      rw [← h1', ← h2', ← hj1, hj2]
    have hp_eq : p₁ = p₂ := by exact_mod_cast hsame
    omega

private lemma fin4_valid_pair (x y : Fin 4)
    (hle : x ≤ y) (h00 : ¬ (x = 0 ∧ y = 0)) (h33 : ¬ (x = 3 ∧ y = 3)) :
    (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨
    (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨
    (x = 2 ∧ y = 2) ∨ (x = 2 ∧ y = 3) := by
  fin_cases x <;> fin_cases y <;>
  · first
    | exact absurd hle (by decide)
    | exact absurd ⟨rfl, rfl⟩ h00
    | exact absurd ⟨rfl, rfl⟩ h33
    | simp

/-- Helper: algebraic elimination of all `4`-element fundamental windows `F`. -/
private theorem no_four_element_window
    (t : Fin 4 → ℝ) (ht_mono : StrictMono t)
    (ht_pos : ∀ k, 1 < t k) (ht_ne_phi : ∀ k, t k ≠ goldenPhi)
    (ht0_lt : t 0 < goldenPhi)
    (a b : Fin 4 → Fin 4)
    (hab : ∀ k, a k ≤ b k)
    (hfac : ∀ k, 1 + t k = t (a k) * t (b k))
    (hsq_law : ∀ m p : Fin 4, a m = p → b m = p → a p = p ∨ b p = p) :
    False := by
  have hlt_iff : ∀ k, t k < goldenPhi ↔ t k * t k < 1 + t k := fun k => by
    have hf := phi_poly_factor (t k)
    have hpos : 0 < t k + (goldenPhi - 1) := by linarith [ht_pos k, one_lt_goldenPhi]
    constructor <;> intro h <;> nlinarith
  have hgt_iff : ∀ k, goldenPhi < t k ↔ 1 + t k < t k * t k := fun k => by
    have hf := phi_poly_factor (t k)
    have hpos : 0 < t k + (goldenPhi - 1) := by linarith [ht_pos k, one_lt_goldenPhi]
    constructor <;> intro h <;> nlinarith
  have hprod_lt : ∀ i j : Fin 4, i < j → t (a i) * t (b i) < t (a j) * t (b j) := fun i j hij => by
    rw [← hfac i, ← hfac j]; linarith [ht_mono hij]
  have hself_gt : ∀ i j k : Fin 4, 1 + t i = t i * t j → i < k →
      t (a k) * t (b k) < t k * t j := fun i j k hij hik => by
    rw [← hfac k]
    have hi_pos : 0 < t i := by linarith [ht_pos i]
    have hk_gt : t i < t k := ht_mono hik
    nlinarith
  have hself_lt : ∀ i j k : Fin 4, 1 + t i = t i * t j → k < i →
      t k * t j < t (a k) * t (b k) := fun i j k hij hki => by
    rw [← hfac k]
    have hk_pos : 0 < t k := by linarith [ht_pos k]
    have hk_lt : t k < t i := ht_mono hki
    nlinarith
  have hno_sq : ∀ m p : Fin 4, a p ≠ p → b p ≠ p → ¬ (a m = p ∧ b m = p) := by
    intro m p ha' hb' ⟨h1', h2'⟩
    rcases hsq_law m p h1' h2' with h | h
    · exact ha' h
    · exact hb' h
  have hmul_le : ∀ i i' j j' : Fin 4, i ≤ i' → j ≤ j' → t i * t j ≤ t i' * t j' := by
    intro i i' j j' hi hj
    exact mul_le_mul (ht_mono.monotone hi) (ht_mono.monotone hj)
      (by linarith [ht_pos j]) (by linarith [ht_pos i'])
  have hpoly_kill : ∀ k : Fin 4, t k ^ 2 - t k - 1 = 0 → False := by
    intro k h0
    have hf := phi_poly_factor (t k)
    have hpos : 0 < t k + (goldenPhi - 1) := by linarith [ht_pos k, one_lt_goldenPhi]
    exact ht_ne_phi k (by nlinarith)
  -- Kill the 4 algebraic survivors via exact polynomial identities forcing t_k² - t_k - 1 = 0!
  have hkill_case1 :
      ¬ (a 0 = 0 ∧ b 0 = 1 ∧ a 1 = 0 ∧ b 1 = 2 ∧ a 2 = 0 ∧ b 2 = 3 ∧ a 3 = 1 ∧ b 3 = 2) := by
    rintro ⟨ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3⟩
    have e0 := hfac 0; rw [ha0, hb0] at e0
    have e1 := hfac 1; rw [ha1, hb1] at e1
    have e2 := hfac 2; rw [ha2, hb2] at e2
    have e3 := hfac 3; rw [ha3, hb3] at e3
    have h0ne : t 0 ≠ 0 := by linarith [ht_pos 0]
    have ht1 : t 1 = (1 + t 0) / t 0 := by rw [eq_div_iff h0ne]; linarith
    have ht2 : t 2 = (1 + t 1) / t 0 := by rw [eq_div_iff h0ne]; linarith
    have ht3 : t 3 = (1 + t 2) / t 0 := by rw [eq_div_iff h0ne]; linarith
    rw [ht3, ht2, ht1] at e3
    field_simp [h0ne] at e3
    have hpoly : t 0 * (t 0 ^ 2 - t 0 - 1) = 0 := by linarith
    exact hpoly_kill 0 ((mul_eq_zero.mp hpoly).resolve_left h0ne)
  have hkill_case2 :
      ¬ (a 0 = 0 ∧ b 0 = 2 ∧ a 1 = 0 ∧ b 1 = 3 ∧ a 2 = 1 ∧ b 2 = 2 ∧ a 3 = 2 ∧ b 3 = 2) := by
    rintro ⟨ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3⟩
    have e0 := hfac 0; rw [ha0, hb0] at e0
    have e1 := hfac 1; rw [ha1, hb1] at e1
    have e2 := hfac 2; rw [ha2, hb2] at e2
    have e3 := hfac 3; rw [ha3, hb3] at e3
    have h2ne : t 2 ≠ 0 := by linarith [ht_pos 2]
    have h2m1 : t 2 - 1 ≠ 0 := by linarith [ht_pos 2]
    have ht0 : t 0 = 1 / (t 2 - 1) := by rw [eq_div_iff h2m1]; linarith
    have ht1 : t 1 = (1 + t 2) / t 2 := by rw [eq_div_iff h2ne]; linarith
    have ht3 : t 3 = t 2 ^ 2 - 1 := by linarith
    rw [ht0, ht1, ht3] at e1
    field_simp [h2ne, h2m1] at e1
    have hpoly : (t 2 - 1) * (t 2 ^ 2 - t 2 - 1) = 0 := by linarith
    exact hpoly_kill 2 ((mul_eq_zero.mp hpoly).resolve_left h2m1)
  have hkill_case3 :
      ¬ (a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 1 ∧ b 1 = 2 ∧ a 2 = 0 ∧ b 2 = 3 ∧ a 3 = 1 ∧ b 3 = 3) := by
    rintro ⟨ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3⟩
    have e0 := hfac 0; rw [ha0, hb0] at e0
    have e1 := hfac 1; rw [ha1, hb1] at e1
    have e2 := hfac 2; rw [ha2, hb2] at e2
    have e3 := hfac 3; rw [ha3, hb3] at e3
    have h1ne : t 1 ≠ 0 := by linarith [ht_pos 1]
    have h1m1 : t 1 - 1 ≠ 0 := by linarith [ht_pos 1]
    have ht0 : t 0 = t 1 ^ 2 - 1 := by linarith
    have ht2 : t 2 = (1 + t 1) / t 1 := by rw [eq_div_iff h1ne]; linarith
    have ht3 : t 3 = 1 / (t 1 - 1) := by rw [eq_div_iff h1m1]; linarith
    rw [ht0, ht2, ht3] at e2
    field_simp [h1ne, h1m1] at e2
    have hpoly : (t 1 - 1) * (t 1 ^ 2 - t 1 - 1) = 0 := by linarith
    exact hpoly_kill 1 ((mul_eq_zero.mp hpoly).resolve_left h1m1)
  have hkill_case4 :
      ¬ (a 0 = 1 ∧ b 0 = 2 ∧ a 1 = 0 ∧ b 1 = 3 ∧ a 2 = 1 ∧ b 2 = 3 ∧ a 3 = 2 ∧ b 3 = 3) := by
    rintro ⟨ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3⟩
    have e0 := hfac 0; rw [ha0, hb0] at e0
    have e1 := hfac 1; rw [ha1, hb1] at e1
    have e2 := hfac 2; rw [ha2, hb2] at e2
    have e3 := hfac 3; rw [ha3, hb3] at e3
    have h3ne : t 3 ≠ 0 := by linarith [ht_pos 3]
    have ht2 : t 2 = (1 + t 3) / t 3 := by rw [eq_div_iff h3ne]; linarith
    have ht1 : t 1 = (1 + t 2) / t 3 := by rw [eq_div_iff h3ne]; linarith
    have ht0 : t 0 = (1 + t 1) / t 3 := by rw [eq_div_iff h3ne]; linarith
    rw [ht0, ht1, ht2] at e0
    field_simp [h3ne] at e0
    have hpoly : t 3 * (t 3 ^ 2 - t 3 - 1) = 0 := by linarith
    exact hpoly_kill 3 ((mul_eq_zero.mp hpoly).resolve_left h3ne)
  -- t 3 > φ ALWAYS
  have ht3_gt : goldenPhi < t 3 := by
    rw [hgt_iff 3]
    have hle : 1 + t 3 ≤ t 3 * t 3 := by
      have := hmul_le (a 3) 3 (b 3) 3 (Fin.le_last _) (Fin.le_last _)
      linarith [hfac 3]
    refine lt_of_le_of_ne hle fun heq => hpoly_kill 3 (by linarith)
  -- No (0, 0) or (3, 3) anywhere
  have hno00 : ∀ k, ¬ (a k = 0 ∧ b k = 0) := by
    intro k ⟨ha, hb⟩
    have h1' := (hlt_iff 0).mp ht0_lt
    have h2' := hfac k; rw [ha, hb] at h2'
    have h3' : t 0 ≤ t k := ht_mono.monotone (Fin.zero_le k)
    linarith
  have hno33 : ∀ k, ¬ (a k = 3 ∧ b k = 3) := by
    intro k ⟨ha, hb⟩
    rcases hsq_law k 3 ha hb with ha3 | hb3
    · have hle3 := hab 3; rw [ha3] at hle3
      have h33 : b 3 = 3 := le_antisymm (Fin.le_last _) hle3
      have e3 := hfac 3; rw [ha3, h33] at e3
      linarith [(hgt_iff 3).mp ht3_gt]
    · have ha3_lt : a 3 < 3 := lt_of_le_of_ne (Fin.le_last _) fun h => by
        have e3 := hfac 3; rw [h, hb3] at e3; linarith [(hgt_iff 3).mp ht3_gt]
      have h1' : t (a 3) * t 3 < t 3 * t 3 :=
        mul_lt_mul_of_pos_right (ht_mono ha3_lt) (by linarith [ht_pos 3])
      have e3 := hfac 3; rw [hb3] at e3
      have ek := hfac k; rw [ha, hb] at ek
      have hle : t k ≤ t 3 := ht_mono.monotone (Fin.le_last k)
      linarith
  -- Every (a k, b k) is one of the 8 valid pairs!
  have hpair8 : ∀ k : Fin 4,
      (a k = 0 ∧ b k = 1) ∨ (a k = 0 ∧ b k = 2) ∨ (a k = 0 ∧ b k = 3) ∨
      (a k = 1 ∧ b k = 1) ∨ (a k = 1 ∧ b k = 2) ∨ (a k = 1 ∧ b k = 3) ∨
      (a k = 2 ∧ b k = 2) ∨ (a k = 2 ∧ b k = 3) :=
    fun k => fin4_valid_pair (a k) (b k) (hab k) (hno00 k) (hno33 k)
  have hbad : ∀ {i i' j j' : Fin 4}, i ≤ i' → j ≤ j' → t i' * t j' < t i * t j → False :=
    fun hi hj h => not_lt_of_ge (hmul_le _ _ _ _ hi hj) h
  -- Four structural helpers forcing Cases 1–4
  have hfrom_01_02 : a 0 = 0 → b 0 = 1 → a 1 = 0 → b 1 = 2 → False := by
    intro ha0 hb0 ha1 hb1
    have hself0 : 1 + t 0 = t 0 * t 1 := by rw [hfac 0, ha0, hb0]
    have hlt2 : t (a 2) * t (b 2) < t 2 * t 1 := hself_gt 0 1 2 hself0 (by decide)
    have hlt3 : t (a 3) * t (b 3) < t 3 * t 1 := hself_gt 0 1 3 hself0 (by decide)
    have h12_lt : t 0 * t 2 < t (a 2) * t (b 2) := by
      have h := hprod_lt 1 2 (by decide); rwa [ha1, hb1] at h
    have ha2b2 : a 2 = 0 ∧ b 2 = 3 := by
      rcases hpair8 2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ |
                           ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · rw [ha2, hb2] at h12_lt; linarith [hmul_le 0 0 1 2 (by decide) (by decide)]
      · rw [ha2, hb2] at h12_lt; linarith
      · exact ⟨ha2, hb2⟩
      · exact absurd ⟨ha2, hb2⟩ (hno_sq 2 1 (by rw [ha1]; decide) (by rw [hb1]; decide))
      · rw [ha2, hb2] at hlt2; linarith
      · rw [ha2, hb2] at hlt2; linarith [hmul_le 1 1 2 3 (by decide) (by decide)]
      · rw [ha2, hb2] at hlt2; linarith [hmul_le 1 2 2 2 (by decide) (by decide)]
      · rw [ha2, hb2] at hlt2; linarith [hmul_le 1 2 2 3 (by decide) (by decide)]
    have h23_lt : t 0 * t 3 < t (a 3) * t (b 3) := by
      have h := hprod_lt 2 3 (by decide); rwa [ha2b2.1, ha2b2.2] at h
    have ha3b3 : a 3 = 1 ∧ b 3 = 2 := by
      rcases hpair8 3 with ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ |
                           ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
      · rw [ha3, hb3] at h23_lt; linarith [hmul_le 0 0 1 3 (by decide) (by decide)]
      · rw [ha3, hb3] at h23_lt; linarith [hmul_le 0 0 2 3 (by decide) (by decide)]
      · rw [ha3, hb3] at h23_lt; linarith
      · exact absurd ⟨ha3, hb3⟩ (hno_sq 3 1 (by rw [ha1]; decide) (by rw [hb1]; decide))
      · exact ⟨ha3, hb3⟩
      · rw [ha3, hb3] at hlt3; linarith
      · exact absurd ⟨ha3, hb3⟩ (hno_sq 3 2 (by rw [ha2b2.1]; decide) (by rw [ha2b2.2]; decide))
      · rw [ha3, hb3] at hlt3; linarith [hmul_le 1 2 3 3 (by decide) (by decide)]
    exact hkill_case1 ⟨ha0, hb0, ha1, hb1, ha2b2.1, ha2b2.2, ha3b3.1, ha3b3.2⟩
  have hfrom_13_23 : a 2 = 1 → b 2 = 3 → a 3 = 2 → b 3 = 3 → False := by
    intro ha2 hb2 ha3 hb3
    have hself3 : 1 + t 3 = t 3 * t 2 := by rw [hfac 3, ha3, hb3]; ring
    have hgt1 : t 1 * t 2 < t (a 1) * t (b 1) := hself_lt 3 2 1 hself3 (by decide)
    have hgt0 : t 0 * t 2 < t (a 0) * t (b 0) := hself_lt 3 2 0 hself3 (by decide)
    have h12_lt : t (a 1) * t (b 1) < t 1 * t 3 := by
      have h := hprod_lt 1 2 (by decide); rwa [ha2, hb2] at h
    have ha1b1 : a 1 = 0 ∧ b 1 = 3 := by
      rcases hpair8 1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ |
                           ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · rw [ha1, hb1] at hgt1; linarith [hmul_le 0 1 1 2 (by decide) (by decide)]
      · rw [ha1, hb1] at hgt1; linarith [hmul_le 0 1 2 2 (by decide) (by decide)]
      · exact ⟨ha1, hb1⟩
      · rw [ha1, hb1] at hgt1; linarith [hmul_le 1 1 1 2 (by decide) (by decide)]
      · rw [ha1, hb1] at hgt1; linarith
      · rw [ha1, hb1] at h12_lt; linarith
      · exact absurd ⟨ha1, hb1⟩ (hno_sq 1 2 (by rw [ha2]; decide) (by rw [hb2]; decide))
      · rw [ha1, hb1] at h12_lt; linarith [hmul_le 1 2 3 3 (by decide) (by decide)]
    have h01_lt : t (a 0) * t (b 0) < t 0 * t 3 := by
      have h := hprod_lt 0 1 (by decide); rwa [ha1b1.1, ha1b1.2] at h
    have ha0b0 : a 0 = 1 ∧ b 0 = 2 := by
      rcases hpair8 0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ |
                           ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · rw [ha0, hb0] at hgt0; linarith [hmul_le 0 0 1 2 (by decide) (by decide)]
      · rw [ha0, hb0] at hgt0; linarith
      · rw [ha0, hb0] at h01_lt; linarith
      · exact absurd ⟨ha0, hb0⟩ (hno_sq 0 1 (by rw [ha1b1.1]; decide) (by rw [ha1b1.2]; decide))
      · exact ⟨ha0, hb0⟩
      · rw [ha0, hb0] at h01_lt; linarith [hmul_le 0 1 3 3 (by decide) (by decide)]
      · exact absurd ⟨ha0, hb0⟩ (hno_sq 0 2 (by rw [ha2]; decide) (by rw [hb2]; decide))
      · rw [ha0, hb0] at h01_lt; linarith [hmul_le 0 2 3 3 (by decide) (by decide)]
    exact hkill_case4 ⟨ha0b0.1, ha0b0.2, ha1b1.1, ha1b1.2, ha2, hb2, ha3, hb3⟩
  have hfrom_03_12 : a 1 = 0 → b 1 = 3 → a 2 = 1 → b 2 = 2 → False := by
    intro ha1 hb1 ha2 hb2
    have hself2 : 1 + t 2 = t 2 * t 1 := by rw [hfac 2, ha2, hb2]; ring
    have hlt3 : t (a 3) * t (b 3) < t 3 * t 1 := hself_gt 2 1 3 hself2 (by decide)
    have hgt0 : t 0 * t 1 < t (a 0) * t (b 0) := hself_lt 2 1 0 hself2 (by decide)
    have h23_lt : t 1 * t 2 < t (a 3) * t (b 3) := by
      have h := hprod_lt 2 3 (by decide); rwa [ha2, hb2] at h
    have h01_lt : t (a 0) * t (b 0) < t 0 * t 3 := by
      have h := hprod_lt 0 1 (by decide); rwa [ha1, hb1] at h
    have h02_lt : t (a 0) * t (b 0) < t 1 * t 2 := by
      have h := hprod_lt 0 2 (by decide); rwa [ha2, hb2] at h
    have h13_lt : t 0 * t 3 < t (a 3) * t (b 3) := by
      have h := hprod_lt 1 3 (by decide); rwa [ha1, hb1] at h
    have ha3b3 : a 3 = 2 ∧ b 3 = 2 := by
      rcases hpair8 3 with ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ |
                           ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
      · rw [ha3, hb3] at h23_lt; linarith [hmul_le 0 1 1 2 (by decide) (by decide)]
      · rw [ha3, hb3] at h23_lt; linarith [hmul_le 0 1 2 2 (by decide) (by decide)]
      · rw [ha3, hb3] at h13_lt; linarith
      · exact absurd ⟨ha3, hb3⟩ (hno_sq 3 1 (by rw [ha1]; decide) (by rw [hb1]; decide))
      · rw [ha3, hb3] at h23_lt; linarith
      · rw [ha3, hb3] at hlt3; linarith
      · exact ⟨ha3, hb3⟩
      · rw [ha3, hb3] at hlt3; linarith [hmul_le 1 2 3 3 (by decide) (by decide)]
    have ha0b0 : a 0 = 0 ∧ b 0 = 2 := by
      rcases hpair8 0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ |
                           ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · rw [ha0, hb0] at hgt0; linarith
      · exact ⟨ha0, hb0⟩
      · rw [ha0, hb0] at h01_lt; linarith
      · exact absurd ⟨ha0, hb0⟩ (hno_sq 0 1 (by rw [ha1]; decide) (by rw [hb1]; decide))
      · rw [ha0, hb0] at h02_lt; linarith
      · rw [ha0, hb0] at h02_lt; linarith [hmul_le 1 1 2 3 (by decide) (by decide)]
      · rw [ha0, hb0] at h02_lt; linarith [hmul_le 1 2 2 2 (by decide) (by decide)]
      · rw [ha0, hb0] at h02_lt; linarith [hmul_le 1 2 2 3 (by decide) (by decide)]
    exact hkill_case2 ⟨ha0b0.1, ha0b0.2, ha1, hb1, ha2, hb2, ha3b3.1, ha3b3.2⟩
  have hfrom_12_03 : a 1 = 1 → b 1 = 2 → a 2 = 0 → b 2 = 3 → False := by
    intro ha1 hb1 ha2 hb2
    have hself1 : 1 + t 1 = t 1 * t 2 := by rw [hfac 1, ha1, hb1]
    have hgt0 : t 0 * t 2 < t (a 0) * t (b 0) := hself_lt 1 2 0 hself1 (by decide)
    have hlt3 : t (a 3) * t (b 3) < t 3 * t 2 := hself_gt 1 2 3 hself1 (by decide)
    have h01_lt : t (a 0) * t (b 0) < t 1 * t 2 := by
      have h := hprod_lt 0 1 (by decide); rwa [ha1, hb1] at h
    have h02_lt : t (a 0) * t (b 0) < t 0 * t 3 := by
      have h := hprod_lt 0 2 (by decide); rwa [ha2, hb2] at h
    have h23_lt : t 0 * t 3 < t (a 3) * t (b 3) := by
      have h := hprod_lt 2 3 (by decide); rwa [ha2, hb2] at h
    have h13_lt : t 1 * t 2 < t (a 3) * t (b 3) := by
      have h := hprod_lt 1 3 (by decide); rwa [ha1, hb1] at h
    have ha0b0 : a 0 = 1 ∧ b 0 = 1 := by
      rcases hpair8 0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ |
                           ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      · rw [ha0, hb0] at hgt0; linarith [hmul_le 0 0 1 2 (by decide) (by decide)]
      · rw [ha0, hb0] at hgt0; linarith
      · rw [ha0, hb0] at h02_lt; linarith
      · exact ⟨ha0, hb0⟩
      · rw [ha0, hb0] at h01_lt; linarith
      · rw [ha0, hb0] at h01_lt; linarith [hmul_le 1 1 2 3 (by decide) (by decide)]
      · exact absurd ⟨ha0, hb0⟩ (hno_sq 0 2 (by rw [ha2]; decide) (by rw [hb2]; decide))
      · rw [ha0, hb0] at h01_lt; linarith [hmul_le 1 2 2 3 (by decide) (by decide)]
    have ha3b3 : a 3 = 1 ∧ b 3 = 3 := by
      rcases hpair8 3 with ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ |
                           ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
      · rw [ha3, hb3] at h13_lt; linarith [hmul_le 0 1 1 2 (by decide) (by decide)]
      · rw [ha3, hb3] at h13_lt; linarith [hmul_le 0 1 2 2 (by decide) (by decide)]
      · rw [ha3, hb3] at h23_lt; linarith
      · rw [ha3, hb3] at h13_lt; linarith [hmul_le 1 1 1 2 (by decide) (by decide)]
      · rw [ha3, hb3] at h13_lt; linarith
      · exact ⟨ha3, hb3⟩
      · exact absurd ⟨ha3, hb3⟩ (hno_sq 3 2 (by rw [ha2]; decide) (by rw [hb2]; decide))
      · rw [ha3, hb3] at hlt3; linarith
    exact hkill_case3 ⟨ha0b0.1, ha0b0.2, ha1, hb1, ha2, hb2, ha3b3.1, ha3b3.2⟩
  -- Shared closure helpers for (a 1, b 1) = (0, 2) and (a 2, b 2) = (1, 3)
  have hkill_a1_02 : a 1 = 0 → b 1 = 2 → False := by
    intro ha1 hb1
    have h01_lt : t (a 0) * t (b 0) < t 0 * t 2 := by
      have h := hprod_lt 0 1 (by decide); rwa [ha1, hb1] at h
    rcases hpair8 0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ |
                         ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
    · exact hfrom_01_02 ha0 hb0 ha1 hb1
    · rw [ha0, hb0] at h01_lt; linarith
    · rw [ha0, hb0] at h01_lt; linarith [hmul_le 0 0 2 3 (by decide) (by decide)]
    · exact absurd ⟨ha0, hb0⟩ (hno_sq 0 1 (by rw [ha1]; decide) (by rw [hb1]; decide))
    · rw [ha0, hb0] at h01_lt; linarith [hmul_le 0 1 2 2 (by decide) (by decide)]
    · rw [ha0, hb0] at h01_lt; linarith [hmul_le 0 1 2 3 (by decide) (by decide)]
    · rw [ha0, hb0] at h01_lt; linarith [hmul_le 0 2 2 2 (by decide) (by decide)]
    · rw [ha0, hb0] at h01_lt; linarith [hmul_le 0 2 2 3 (by decide) (by decide)]
  have hkill_a2_13 : a 2 = 1 → b 2 = 3 → False := by
    intro ha2 hb2
    have h23_lt : t 1 * t 3 < t (a 3) * t (b 3) := by
      have h := hprod_lt 2 3 (by decide); rwa [ha2, hb2] at h
    rcases hpair8 3 with ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ |
                         ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
    · rw [ha3, hb3] at h23_lt; linarith [hmul_le 0 1 1 3 (by decide) (by decide)]
    · rw [ha3, hb3] at h23_lt; linarith [hmul_le 0 1 2 3 (by decide) (by decide)]
    · rw [ha3, hb3] at h23_lt; linarith [hmul_le 0 1 3 3 (by decide) (by decide)]
    · rw [ha3, hb3] at h23_lt; linarith [hmul_le 1 1 1 3 (by decide) (by decide)]
    · rw [ha3, hb3] at h23_lt; linarith [hmul_le 1 1 2 3 (by decide) (by decide)]
    · rw [ha3, hb3] at h23_lt; linarith
    · exact absurd ⟨ha3, hb3⟩ (hno_sq 3 2 (by rw [ha2]; decide) (by rw [hb2]; decide))
    · exact hfrom_13_23 ha2 hb2 ha3 hb3
  -- Split on the 3 positions of φ relative to t 1 < t 2!
  rcases lt_or_gt_of_ne (ht_ne_phi 1) with ht1_lt | ht1_gt
  · rcases lt_or_gt_of_ne (ht_ne_phi 2) with ht2_lt | ht2_gt
    · -- s = 3: t 0 < t 1 < t 2 < φ < t 3
      have h2_sq : t 2 * t 2 < t (a 2) * t (b 2) := by rw [← hfac 2]; exact (hlt_iff 2).mp ht2_lt
      have h23_lt := hprod_lt 2 3 (by decide)
      rcases hpair8 2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ |
                           ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · rw [ha2, hb2] at h2_sq; exact hbad (by decide) (by decide) h2_sq
      · rw [ha2, hb2] at h2_sq; exact hbad (by decide) (by decide) h2_sq
      · -- (a 2, b 2) = (0, 3)
        rw [ha2, hb2] at h23_lt
        rcases hpair8 3 with ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ |
                             ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
        · rw [ha3, hb3] at h23_lt; exact hbad (by decide) (by decide) h23_lt
        · rw [ha3, hb3] at h23_lt; exact hbad (by decide) (by decide) h23_lt
        · rw [ha3, hb3] at h23_lt; exact lt_irrefl _ h23_lt
        · rw [ha3, hb3] at h23_lt; rw [ha2, hb2] at h2_sq
          exact hbad (by decide) (by decide) (lt_trans h2_sq h23_lt)
        · rw [ha3, hb3] at h23_lt; rw [ha2, hb2] at h2_sq
          exact hbad (by decide) (by decide) (lt_trans h2_sq h23_lt)
        · -- (a 3, b 3) = (1, 3): inspect (a 1, b 1)!
          have h1_sq : t 1 * t 1 < t (a 1) * t (b 1) := by rw [← hfac 1]; exact (hlt_iff 1).mp ht1_lt
          have h12_lt : t (a 1) * t (b 1) < t 0 * t 3 := by
            have h := hprod_lt 1 2 (by decide); rwa [ha2, hb2] at h
          rcases hpair8 1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ |
                               ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
          · rw [ha1, hb1] at h1_sq; exact hbad (by decide) (by decide) h1_sq
          · exact hkill_a1_02 ha1 hb1
          · rw [ha1, hb1] at h12_lt; exact lt_irrefl _ h12_lt
          · rw [ha1, hb1] at h1_sq; exact lt_irrefl _ h1_sq
          · exact hfrom_12_03 ha1 hb1 ha2 hb2
          · rw [ha1, hb1] at h12_lt; exact hbad (by decide) (by decide) h12_lt
          · exact absurd ⟨ha1, hb1⟩ (hno_sq 1 2 (by rw [ha2]; decide) (by rw [hb2]; decide))
          · rw [ha1, hb1] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · exact absurd ⟨ha3, hb3⟩ (hno_sq 3 2 (by rw [ha2]; decide) (by rw [hb2]; decide))
        · -- (a 3, b 3) = (2, 3): self-endpoint at (3, 2) kills (a 1, b 1)!
          have hself3 : 1 + t 3 = t 3 * t 2 := by rw [hfac 3, ha3, hb3]; ring
          have hgt1 : t 1 * t 2 < t (a 1) * t (b 1) := hself_lt 3 2 1 hself3 (by decide)
          have h12_lt : t (a 1) * t (b 1) < t 0 * t 3 := by
            have h := hprod_lt 1 2 (by decide); rwa [ha2, hb2] at h
          rcases hpair8 1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ |
                               ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
          · rw [ha1, hb1] at hgt1; exact hbad (by decide) (by decide) hgt1
          · rw [ha1, hb1] at hgt1; exact hbad (by decide) (by decide) hgt1
          · rw [ha1, hb1] at h12_lt; exact lt_irrefl _ h12_lt
          · rw [ha1, hb1] at hgt1; exact hbad (by decide) (by decide) hgt1
          · rw [ha1, hb1] at hgt1; exact lt_irrefl _ hgt1
          · rw [ha1, hb1] at h12_lt; exact hbad (by decide) (by decide) h12_lt
          · exact absurd ⟨ha1, hb1⟩ (hno_sq 1 2 (by rw [ha2]; decide) (by rw [hb2]; decide))
          · rw [ha1, hb1] at h12_lt; exact hbad (by decide) (by decide) h12_lt
      · rw [ha2, hb2] at h2_sq; exact hbad (by decide) (by decide) h2_sq
      · rw [ha2, hb2] at h2_sq; exact hbad (by decide) (by decide) h2_sq
      · exact hkill_a2_13 ha2 hb2
      · rw [ha2, hb2] at h2_sq; exact lt_irrefl _ h2_sq
      · rw [ha2, hb2] at h23_lt
        rcases hpair8 3 with ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ |
                             ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
        all_goals (rw [ha3, hb3] at h23_lt; exact hbad (by decide) (by decide) h23_lt)
    · -- s = 2: t 0 < t 1 < φ < t 2 < t 3
      have h1_sq : t 1 * t 1 < t (a 1) * t (b 1) := by rw [← hfac 1]; exact (hlt_iff 1).mp ht1_lt
      have h2_sq : t (a 2) * t (b 2) < t 2 * t 2 := by rw [← hfac 2]; exact (hgt_iff 2).mp ht2_gt
      have h12_lt := hprod_lt 1 2 (by decide)
      rcases hpair8 1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ |
                           ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · rw [ha1, hb1] at h1_sq; exact hbad (by decide) (by decide) h1_sq
      · exact hkill_a1_02 ha1 hb1
      · -- (a 1, b 1) = (0, 3): inspect (a 2, b 2)!
        rw [ha1, hb1] at h12_lt
        rcases hpair8 2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ |
                             ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · rw [ha2, hb2] at h12_lt; exact lt_irrefl _ h12_lt
        · exact absurd ⟨ha2, hb2⟩ (hno_sq 2 1 (by rw [ha1]; decide) (by rw [hb1]; decide))
        · exact hfrom_03_12 ha1 hb1 ha2 hb2
        · exact hkill_a2_13 ha2 hb2
        · rw [ha2, hb2] at h2_sq; exact lt_irrefl _ h2_sq
        · rw [ha2, hb2] at h2_sq; exact hbad (by decide) (by decide) h2_sq
      · rw [ha1, hb1] at h1_sq; exact lt_irrefl _ h1_sq
      · -- (a 1, b 1) = (1, 2): inspect (a 2, b 2)!
        rw [ha1, hb1] at h12_lt
        rcases hpair8 2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ |
                             ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · exact hfrom_12_03 ha1 hb1 ha2 hb2
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · rw [ha2, hb2] at h12_lt; exact lt_irrefl _ h12_lt
        · exact hkill_a2_13 ha2 hb2
        · rw [ha2, hb2] at h2_sq; exact lt_irrefl _ h2_sq
        · rw [ha2, hb2] at h2_sq; exact hbad (by decide) (by decide) h2_sq
      · -- (a 1, b 1) = (1, 3): contradicts h12_lt & h2_sq!
        rw [ha1, hb1] at h12_lt
        rcases hpair8 2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ |
                             ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
        · rw [ha2, hb2] at h12_lt; exact lt_irrefl _ h12_lt
        · rw [ha2, hb2] at h2_sq; exact lt_irrefl _ h2_sq
        · rw [ha2, hb2] at h2_sq; exact hbad (by decide) (by decide) h2_sq
      · rw [ha1, hb1] at h12_lt; exact lt_asymm h12_lt h2_sq
      · rw [ha1, hb1] at h12_lt; exact hbad (by decide) (by decide) (lt_trans h12_lt h2_sq)
  · -- s = 1: t 0 < φ < t 1 < t 2 < t 3
    have ht2_gt : goldenPhi < t 2 := lt_trans ht1_gt (ht_mono (by decide))
    have h1_sq : t (a 1) * t (b 1) < t 1 * t 1 := by rw [← hfac 1]; exact (hgt_iff 1).mp ht1_gt
    have h2_sq : t (a 2) * t (b 2) < t 2 * t 2 := by rw [← hfac 2]; exact (hgt_iff 2).mp ht2_gt
    have h01_lt := hprod_lt 0 1 (by decide)
    rcases hpair8 1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ |
                         ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · rw [ha1, hb1] at h01_lt
      rcases hpair8 0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ |
                           ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      all_goals (rw [ha0, hb0] at h01_lt; exact hbad (by decide) (by decide) h01_lt)
    · exact hkill_a1_02 ha1 hb1
    · -- (a 1, b 1) = (0, 3): inspect (a 2, b 2)!
      have h12_lt : t 0 * t 3 < t (a 2) * t (b 2) := by
        have h := hprod_lt 1 2 (by decide); rwa [ha1, hb1] at h
      rcases hpair8 2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ |
                           ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
      · rw [ha2, hb2] at h12_lt; exact hbad (by decide) (by decide) h12_lt
      · rw [ha2, hb2] at h12_lt; exact lt_irrefl _ h12_lt
      · exact absurd ⟨ha2, hb2⟩ (hno_sq 2 1 (by rw [ha1]; decide) (by rw [hb1]; decide))
      · exact hfrom_03_12 ha1 hb1 ha2 hb2
      · exact hkill_a2_13 ha2 hb2
      · rw [ha2, hb2] at h2_sq; exact lt_irrefl _ h2_sq
      · rw [ha2, hb2] at h2_sq; exact hbad (by decide) (by decide) h2_sq
    · rw [ha1, hb1] at h1_sq; exact lt_irrefl _ h1_sq
    · rw [ha1, hb1] at h1_sq; exact hbad (by decide) (by decide) h1_sq
    · rw [ha1, hb1] at h1_sq; exact hbad (by decide) (by decide) h1_sq
    · rw [ha1, hb1] at h1_sq; exact hbad (by decide) (by decide) h1_sq
    · rw [ha1, hb1] at h1_sq; exact hbad (by decide) (by decide) h1_sq

/-- **Theorem E4 (`card_F_ge_five_on_32_phi`):**
    For any free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` with `x₀ = min(N \ {1})`
    satisfying `3/2 < x₀ < φ`, the fundamental window
    `F := {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}` contains at least `5` distinct
    elements (hence `5 ≤ F.ncard` whenever `F` is finite). -/
theorem card_F_ge_five_on_32_phi (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ N) (hx₀_lo : (3 : ℝ) / 2 < x₀) (hx₀_hi : x₀ < goldenPhi)
    (hmin : ∀ x ∈ N, 1 < x → x₀ ≤ x) :
    let F : Set ℝ := {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}
    (∃ s : Finset ℝ, s.card = 5 ∧ (↑s : Set ℝ) ⊆ F) ∧ (F.Finite → 5 ≤ F.ncard) := by
  classical
  dsimp only
  set F : Set ℝ := {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}
  have h5_of_not_le4 : ¬ (F.Finite ∧ F.ncard ≤ 4) →
      (∃ s : Finset ℝ, s.card = 5 ∧ (↑s : Set ℝ) ⊆ F) ∧ (F.Finite → 5 ≤ F.ncard) := by
    intro hnot
    constructor
    · by_cases hfin : F.Finite
      · have hge5 : 5 ≤ F.ncard := by
          by_contra hlt; exact hnot ⟨hfin, by omega⟩
        have hcard : 5 ≤ hfin.toFinset.card := by
          rwa [Set.ncard_eq_toFinset_card F hfin] at hge5
        obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
        refine ⟨s, hs_card, fun x hx => ?_⟩
        exact hfin.mem_toFinset.mp (hs_sub hx)
      · obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hfin 5
        exact ⟨s, hs_card, hs_sub⟩
    · intro hfin
      by_contra hlt; exact hnot ⟨hfin, by omega⟩
  apply h5_of_not_le4
  rintro ⟨hfin, hle4⟩
  have hx₀1 : 1 < x₀ := by linarith
  have hinv_lt2 : 1 / (x₀ - 1) < 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < x₀ - 1)]; linarith
  have hx₀_le_inv : x₀ ≤ 1 / (x₀ - 1) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < x₀ - 1)]
    have hf := phi_poly_factor x₀
    have hpos : 0 < x₀ + (goldenPhi - 1) := by linarith [one_lt_goldenPhi]
    nlinarith
  have hx₀F : x₀ ∈ F := ⟨hx₀, le_refl x₀, hx₀_le_inv⟩
  have hphi_not_mem : goldenPhi ∉ N :=
    phi_not_mem_of_gap N h1 hge1 hmul hplus1 e
      (fun x hx hx1 => lt_of_lt_of_le (by linarith [three_half_lt_goldenPhi]) (hmin x hx hx1))
  have hF_atom : ∀ t ∈ F, IsAtomIn N t := by
    rintro t ⟨htN, ht_lo, ht_hi⟩
    refine ⟨htN, by linarith, fun u hu v hv huv => ?_⟩
    by_contra hneither; push Not at hneither
    have hu1 : 1 < u := lt_of_le_of_ne (hge1 u hu) (Ne.symm hneither.1)
    have hv1 : 1 < v := lt_of_le_of_ne (hge1 v hv) (Ne.symm hneither.2)
    have hu0 : x₀ ≤ u := hmin u hu hu1
    have hv0 : x₀ ≤ v := hmin v hv hv1
    nlinarith
  have hF_closure : ∀ t ∈ F, ∃ u ∈ F, ∃ v ∈ F, u ≤ v ∧ 1 + t = u * v := by
    rintro t ⟨htN, ht_lo, ht_hi⟩
    have ht_not_nat : ∀ n : ℕ, (n : ℝ) ≠ t :=
      not_mem_nat_of_btwn (n := 1) (by push_cast; linarith) (by push_cast; linarith)
    have hlarge : 1 / (x₀ - 1) < (1 : ℕ) + (1 : ℕ) * t := by push_cast; linarith
    obtain ⟨u, huN, v, hvN, hu1, hv1, huv⟩ := zero_shifted_atoms N h1 hge1 hmul hplus1 e
      hx₀1 hmin htN ht_not_nat (a := 1) (b := 1) (by norm_num) (by norm_num) hlarge
    have huv' : 1 + t = u * v := by push_cast at huv; linarith
    have hu0 : x₀ ≤ u := hmin u huN hu1
    have hv0 : x₀ ≤ v := hmin v hvN hv1
    have h1t_le : 1 + t ≤ x₀ / (x₀ - 1) := by
      have h1' : 1 + 1 / (x₀ - 1) = x₀ / (x₀ - 1) := by
        field_simp [(by linarith : x₀ - 1 ≠ 0)]; ring
      linarith
    have hu_hi : u ≤ 1 / (x₀ - 1) := by
      have : u * x₀ ≤ (1 / (x₀ - 1)) * x₀ := by
        have h1' : u * x₀ ≤ x₀ / (x₀ - 1) := by nlinarith
        calc u * x₀ ≤ x₀ / (x₀ - 1) := h1'
          _ = (1 / (x₀ - 1)) * x₀ := by ring
      exact le_of_mul_le_mul_right this (by linarith)
    have hv_hi : v ≤ 1 / (x₀ - 1) := by
      have : x₀ * v ≤ x₀ * (1 / (x₀ - 1)) := by
        have h1' : x₀ * v ≤ x₀ / (x₀ - 1) := by nlinarith
        calc x₀ * v ≤ x₀ / (x₀ - 1) := h1'
          _ = x₀ * (1 / (x₀ - 1)) := by ring
      exact le_of_mul_le_mul_left this (by linarith)
    rcases le_total u v with hle | hle
    · exact ⟨u, ⟨huN, hu0, hu_hi⟩, v, ⟨hvN, hv0, hv_hi⟩, hle, huv'⟩
    · exact ⟨v, ⟨hvN, hv0, hv_hi⟩, u, ⟨huN, hu0, hu_hi⟩, hle, by linarith⟩
  let sF : Finset ℝ := hfin.toFinset
  have hcard_le4 : sF.card ≤ 4 := by rwa [Set.ncard_eq_toFinset_card F hfin] at hle4
  have hcard_pos : 1 ≤ sF.card := by
    have : x₀ ∈ sF := hfin.mem_toFinset.mpr hx₀F
    exact Finset.card_pos.mpr ⟨x₀, this⟩
  generalize hn_eq : sF.card = n at hcard_le4 hcard_pos
  let emb : Fin n ↪o ℝ := sF.orderEmbOfFin hn_eq
  have hemb_mem : ∀ k : Fin n, emb k ∈ F := fun k =>
    hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem sF hn_eq k)
  have hmem_range : ∀ x ∈ F, ∃ k : Fin n, emb k = x := by
    intro x hx
    have hx_sF : x ∈ (↑sF : Set ℝ) := hfin.mem_toFinset.mpr hx
    rw [← Finset.range_orderEmbOfFin sF hn_eq] at hx_sF
    exact hx_sF
  have hemb0 : emb ⟨0, hcard_pos⟩ = x₀ := by
    obtain ⟨k, hk⟩ := hmem_range x₀ hx₀F
    have hle1 : emb ⟨0, hcard_pos⟩ ≤ emb k := emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val))
    have hle2 : x₀ ≤ emb ⟨0, hcard_pos⟩ := (hemb_mem ⟨0, hcard_pos⟩).2.1
    linarith
  have hfac_ex : ∀ k : Fin n, ∃ ab : Fin n × Fin n,
      ab.1 ≤ ab.2 ∧ 1 + emb k = emb ab.1 * emb ab.2 := by
    intro k
    obtain ⟨u, huF, v, hvF, huv_le, huv_eq⟩ := hF_closure (emb k) (hemb_mem k)
    obtain ⟨ia, hia⟩ := hmem_range u huF
    obtain ⟨ib, hib⟩ := hmem_range v hvF
    refine ⟨(ia, ib), ?_, by rw [hia, hib]; exact huv_eq⟩
    exact emb.le_iff_le.mp (by rw [hia, hib]; exact huv_le)
  choose ab hab_le hab_eq using hfac_ex
  let a : Fin n → Fin n := fun k => (ab k).1
  let b : Fin n → Fin n := fun k => (ab k).2
  have hsq_idx : ∀ m p : Fin n, a m = p → b m = p → a p = p ∨ b p = p := by
    intro m p ham hbm
    have hmF := hemb_mem m
    have hpF := hemb_mem p
    have hm_not_nat : ∀ k : ℕ, (k : ℝ) ≠ emb m :=
      not_mem_nat_of_btwn (n := 1) (by push_cast; linarith [hmF.2.1]) (by push_cast; linarith [hmF.2.2])
    have hsq : 1 + emb m = (emb p) ^ 2 := by
      have := hab_eq m; simp only [a, b] at ham hbm; rw [ham, hbm] at this; linarith
    obtain ⟨q, hqN, hq_eq⟩ := square_factorization_law N h1 hge1 hmul hplus1 e
      hmF.1 hm_not_nat (hF_atom _ hpF) hsq
    obtain ⟨ip, hip⟩ := exists_idx_of_isAtom e (hF_atom _ hpF)
    obtain ⟨iap, hiap⟩ := exists_idx_of_isAtom e (hF_atom _ (hemb_mem (a p)))
    obtain ⟨ibp, hibp⟩ := exists_idx_of_isAtom e (hF_atom _ (hemb_mem (b p)))
    let M := realSubmonoid N h1 hmul
    have hprod : freeAtom e ip * ⟨q, hqN⟩ = freeAtom e iap * freeAtom e ibp := by
      apply Subtype.ext
      change (freeAtom e ip).val * q = (freeAtom e iap).val * (freeAtom e ibp).val
      rw [congr_arg Subtype.val hip, congr_arg Subtype.val hiap, congr_arg Subtype.val hibp,
          hq_eq, hab_eq p]
    have hv := congr_arg (freeVal e ip) hprod
    rw [freeVal_mul, freeVal_mul, freeVal_freeAtom_self] at hv
    by_cases h1' : iap = ip
    · left
      have hval : emb (a p) = emb p := by
        have hA := congr_arg Subtype.val (h1' ▸ hiap)
        have hB := congr_arg Subtype.val hip
        linarith
      exact emb.injective hval
    · by_cases h2' : ibp = ip
      · right
        have hval : emb (b p) = emb p := by
          have hA := congr_arg Subtype.val (h2' ▸ hibp)
          have hB := congr_arg Subtype.val hip
          linarith
        exact emb.injective hval
      · rw [freeVal_freeAtom_ne e h1', freeVal_freeAtom_ne e h2'] at hv; omega
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · -- n = 1
    have hemb0' : emb 0 = x₀ := hemb0
    have e0 := hab_eq 0
    have ha0 : a 0 = 0 := Fin.eq_zero (a 0)
    have hb0 : b 0 = 0 := Fin.eq_zero (b 0)
    change 1 + emb 0 = emb (a 0) * emb (b 0) at e0
    rw [ha0, hb0, hemb0'] at e0
    have hf := phi_poly_factor x₀
    have hpos : 0 < x₀ + (goldenPhi - 1) := by linarith [one_lt_goldenPhi]
    nlinarith
  · -- n = 2
    have hemb0' : emb 0 = x₀ := hemb0
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    have hne_phi : ∀ k : Fin 2, emb k ≠ goldenPhi := fun k hk => hphi_not_mem (hk ▸ (hemb_mem k).1)
    have hno00 : ∀ k : Fin 2, ¬ (a k = 0 ∧ b k = 0) := by
      intro k ⟨ha, hb⟩
      have ek : 1 + emb k = emb (a k) * emb (b k) := hab_eq k
      rw [ha, hb, hemb0'] at ek
      have hle : x₀ ≤ emb k := (hemb_mem k).2.1
      have hf := phi_poly_factor x₀
      have hpos : 0 < x₀ + (goldenPhi - 1) := by linarith [one_lt_goldenPhi]
      nlinarith
    have hno11 : ∀ k : Fin 2, ¬ (a k = 1 ∧ b k = 1) := by
      intro k ⟨ha, hb⟩
      rcases hsq_idx k 1 ha hb with ha1 | hb1
      · have hle1 := hab_le 1; change a 1 ≤ b 1 at hle1; rw [ha1] at hle1
        have hb1' : b 1 = 1 := le_antisymm (Fin.le_last _) hle1
        have e1 : 1 + emb 1 = emb (a 1) * emb (b 1) := hab_eq 1
        rw [ha1, hb1'] at e1
        have hf := phi_poly_factor (emb 1)
        have hpos : 0 < emb 1 + (goldenPhi - 1) := by linarith [(hemb_mem 1).2.1, one_lt_goldenPhi]
        exact hne_phi 1 (by nlinarith)
      · have ha1_lt : a 1 < 1 := lt_of_le_of_ne (Fin.le_last _) fun h => by
          have e1 : 1 + emb 1 = emb (a 1) * emb (b 1) := hab_eq 1
          rw [h, hb1] at e1
          have hf := phi_poly_factor (emb 1)
          have hpos : 0 < emb 1 + (goldenPhi - 1) := by linarith [(hemb_mem 1).2.1, one_lt_goldenPhi]
          exact hne_phi 1 (by nlinarith)
        have h1' : emb (a 1) * emb 1 < emb 1 * emb 1 :=
          mul_lt_mul_of_pos_right (emb.strictMono ha1_lt) (by linarith [(hemb_mem 1).2.1])
        have e1 : 1 + emb 1 = emb (a 1) * emb (b 1) := hab_eq 1
        have ek : 1 + emb k = emb (a k) * emb (b k) := hab_eq k
        rw [hb1] at e1; rw [ha, hb] at ek
        have hle : emb k ≤ emb 1 := emb.monotone (Fin.le_last k)
        linarith
    have h01 : ∀ k : Fin 2, a k = 0 ∧ b k = 1 := by
      intro k
      have hle : a k ≤ b k := hab_le k
      rcases hfin2 (a k) with ha | ha <;> rcases hfin2 (b k) with hb | hb
      · exact absurd ⟨ha, hb⟩ (hno00 k)
      · exact ⟨ha, hb⟩
      · rw [ha, hb] at hle; norm_num at hle
      · exact absurd ⟨ha, hb⟩ (hno11 k)
    have e0 : 1 + emb 0 = emb (a 0) * emb (b 0) := hab_eq 0
    have e1 : 1 + emb 1 = emb (a 1) * emb (b 1) := hab_eq 1
    rw [(h01 0).1, (h01 0).2] at e0
    rw [(h01 1).1, (h01 1).2] at e1
    linarith [emb.strictMono (by decide : (0 : Fin 2) < 1)]
  · -- n = 3
    have hemb0' : emb 0 = x₀ := hemb0
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
    have hne_phi : ∀ k : Fin 3, emb k ≠ goldenPhi := fun k hk => hphi_not_mem (hk ▸ (hemb_mem k).1)
    have hno00 : ∀ k : Fin 3, ¬ (a k = 0 ∧ b k = 0) := by
      intro k ⟨ha, hb⟩
      have ek : 1 + emb k = emb (a k) * emb (b k) := hab_eq k
      rw [ha, hb, hemb0'] at ek
      have hle : x₀ ≤ emb k := (hemb_mem k).2.1
      have hf := phi_poly_factor x₀
      have hpos : 0 < x₀ + (goldenPhi - 1) := by linarith [one_lt_goldenPhi]
      nlinarith
    have hno22 : ∀ k : Fin 3, ¬ (a k = 2 ∧ b k = 2) := by
      intro k ⟨ha, hb⟩
      rcases hsq_idx k 2 ha hb with ha2 | hb2
      · have hle2 := hab_le 2; change a 2 ≤ b 2 at hle2; rw [ha2] at hle2
        have hb2' : b 2 = 2 := le_antisymm (Fin.le_last _) hle2
        have e2 : 1 + emb 2 = emb (a 2) * emb (b 2) := hab_eq 2
        rw [ha2, hb2'] at e2
        have hf := phi_poly_factor (emb 2)
        have hpos : 0 < emb 2 + (goldenPhi - 1) := by linarith [(hemb_mem 2).2.1, one_lt_goldenPhi]
        exact hne_phi 2 (by nlinarith)
      · have ha2_lt : a 2 < 2 := lt_of_le_of_ne (Fin.le_last _) fun h => by
          have e2 : 1 + emb 2 = emb (a 2) * emb (b 2) := hab_eq 2
          rw [h, hb2] at e2
          have hf := phi_poly_factor (emb 2)
          have hpos : 0 < emb 2 + (goldenPhi - 1) := by linarith [(hemb_mem 2).2.1, one_lt_goldenPhi]
          exact hne_phi 2 (by nlinarith)
        have h1' : emb (a 2) * emb 2 < emb 2 * emb 2 :=
          mul_lt_mul_of_pos_right (emb.strictMono ha2_lt) (by linarith [(hemb_mem 2).2.1])
        have e2 : 1 + emb 2 = emb (a 2) * emb (b 2) := hab_eq 2
        have ek : 1 + emb k = emb (a k) * emb (b k) := hab_eq k
        rw [hb2] at e2; rw [ha, hb] at ek
        have hle : emb k ≤ emb 2 := emb.monotone (Fin.le_last k)
        linarith
    have hno11_at1 : ¬ (a 1 = 1 ∧ b 1 = 1) := by
      rintro ⟨ha1, hb1⟩
      have e1 : 1 + emb 1 = emb (a 1) * emb (b 1) := hab_eq 1
      rw [ha1, hb1] at e1
      have hf := phi_poly_factor (emb 1)
      have hpos : 0 < emb 1 + (goldenPhi - 1) := by linarith [(hemb_mem 1).2.1, one_lt_goldenPhi]
      exact hne_phi 1 (by nlinarith)
    have hpair4 : ∀ k : Fin 3,
        (a k = 0 ∧ b k = 1) ∨ (a k = 0 ∧ b k = 2) ∨ (a k = 1 ∧ b k = 1) ∨ (a k = 1 ∧ b k = 2) := by
      intro k
      have hle : a k ≤ b k := hab_le k
      have h00 := hno00 k
      have h22 := hno22 k
      rcases hfin3 (a k) with ha | ha | ha <;> rcases hfin3 (b k) with hb | hb | hb <;>
      · rw [ha, hb] at hle h00 h22
        first
        | exact absurd hle (by decide)
        | exact absurd ⟨rfl, rfl⟩ h00
        | exact absurd ⟨rfl, rfl⟩ h22
        | simp [ha, hb]
    have h01_lt : emb (a 0) * emb (b 0) < emb (a 1) * emb (b 1) := by
      have e0 : 1 + emb 0 = emb (a 0) * emb (b 0) := hab_eq 0
      have e1 : 1 + emb 1 = emb (a 1) * emb (b 1) := hab_eq 1
      linarith [emb.strictMono (by decide : (0 : Fin 3) < 1)]
    have h12_lt : emb (a 1) * emb (b 1) < emb (a 2) * emb (b 2) := by
      have e1 : 1 + emb 1 = emb (a 1) * emb (b 1) := hab_eq 1
      have e2 : 1 + emb 2 = emb (a 2) * emb (b 2) := hab_eq 2
      linarith [emb.strictMono (by decide : (1 : Fin 3) < 2)]
    have hmul_le3 : ∀ i i' j j' : Fin 3, i ≤ i' → j ≤ j' → emb i * emb j ≤ emb i' * emb j' := by
      intro i i' j j' hi hj
      exact mul_le_mul (emb.monotone hi) (emb.monotone hj)
        (by linarith [(hemb_mem j).2.1]) (by linarith [(hemb_mem i').2.1])
    rcases hpair4 1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · rw [ha1, hb1] at h01_lt
      rcases hpair4 0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
      all_goals (have hle' := hmul_le3 0 (a 0) 1 (b 0) (by simp [ha0]) (by simp [hb0]); linarith)
    · rw [ha1, hb1] at h01_lt h12_lt
      rcases hpair4 2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · rw [ha2, hb2] at h12_lt; linarith [hmul_le3 0 0 1 2 (by decide) (by decide)]
      · rw [ha2, hb2] at h12_lt; linarith
      · rcases hsq_idx 2 1 ha2 hb2 with h | h <;> simp only [ha1, hb1] at h <;> exact absurd h (by decide)
      · rcases hpair4 0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
        · have e0 : 1 + emb 0 = emb (a 0) * emb (b 0) := hab_eq 0
          have e2 : 1 + emb 2 = emb (a 2) * emb (b 2) := hab_eq 2
          rw [ha0, hb0] at e0; rw [ha2, hb2] at e2
          have h02 : emb 0 < emb 2 := emb.strictMono (by decide)
          have h0p : 0 < emb 0 := by linarith [(hemb_mem 0).2.1]
          nlinarith
        · rw [ha0, hb0] at h01_lt; linarith
        · rcases hsq_idx 0 1 ha0 hb0 with h | h <;> simp only [ha1, hb1] at h <;> exact absurd h (by decide)
        · rw [ha0, hb0] at h01_lt; linarith [hmul_le3 0 1 2 2 (by decide) (by decide)]
    · exact absurd ⟨ha1, hb1⟩ hno11_at1
    · rw [ha1, hb1] at h12_lt
      rcases hpair4 2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      all_goals (have hle' := hmul_le3 (a 2) 1 (b 2) 2 (by simp [ha2]) (by simp [hb2]); linarith)
  · -- n = 4
    exact no_four_element_window (fun k => emb k) emb.strictMono
      (fun k => by linarith [(hemb_mem k).2.1])
      (fun k hk => hphi_not_mem (hk ▸ (hemb_mem k).1))
      (hemb0.symm ▸ hx₀_hi) a b hab_le hab_eq hsq_idx

/-- **Theorem E5 (`a2_pentagon_identities`):**
    Exact `A₂` cluster-algebra / Lyness pentagon realization of `|F| = 5`:
    for any `x₀, x₄ > 0`, defining `x₁ = (1 + x₀)/x₄`, `x₂ = (1 + x₀ + x₄)/(x₀ x₄)`,
    `x₃ = (1 + x₄)/x₀` yields:
      - all five cyclic equations `1 + x_k = x_{k-1} x_{k+1} (mod 5)`;
      - the exact `A₂` divisibility-transfer law
        `1 + (k + 1) x₀ + x₄ = x₀ ((k + 1) + x₃)` for all `k : ℕ`;
      - and an explicit realization `(x₀, x₄) = (79/50, 8/5)` whose five distinct
        values all lie inside `[x_m, 1/(x_m - 1)] ⊂ (3/2, 2)`. -/
theorem a2_pentagon_identities :
    (∀ x₀ x₄ : ℝ, 0 < x₀ → 0 < x₄ →
      let x₁ := (1 + x₀) / x₄
      let x₂ := (1 + x₀ + x₄) / (x₀ * x₄)
      let x₃ := (1 + x₄) / x₀
      1 + x₀ = x₄ * x₁ ∧
      1 + x₁ = x₀ * x₂ ∧
      1 + x₂ = x₁ * x₃ ∧
      1 + x₃ = x₂ * x₄ ∧
      1 + x₄ = x₃ * x₀ ∧
      ∀ k : ℕ, 1 + ((k + 1 : ℕ) : ℝ) * x₀ + x₄ = x₀ * (((k + 1 : ℕ) : ℝ) + x₃)) ∧
    (let x₀ : ℝ := 79 / 50
     let x₄ : ℝ := 8 / 5
     let x₁ := (1 + x₀) / x₄
     let x₂ := (1 + x₀ + x₄) / (x₀ * x₄)
     let x₃ := (1 + x₄) / x₀
     (3 : ℝ) / 2 < x₀ ∧ x₀ < x₄ ∧ x₄ < x₁ ∧ x₁ < x₃ ∧ x₃ < x₂ ∧
     x₂ < 1 / (x₀ - 1) ∧ 1 / (x₀ - 1) < 2) := by
  constructor
  · intro x₀ x₄ hx₀ hx₄
    dsimp only
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hx₄0 : x₄ ≠ 0 := hx₄.ne'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hx₄0]
    · field_simp [hx₀0, hx₄0]; ring
    · field_simp [hx₀0, hx₄0]; ring
    · field_simp [hx₀0, hx₄0]; ring
    · field_simp [hx₀0]
    · intro k; field_simp [hx₀0]; ring
  · dsimp only
    norm_num

/-- **Theorem E6 (`fractional_part_arc_exclusion`):**
    For any free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` and any cutoff `B > 1`:
    if `t_* ∈ N \ ℕ_{>0}` attains `ε_+ = {t_*} ∈ (0, 1)` maximal among all
    non-integers `y ∈ N ∩ [1, B]`, and `π ∈ P_N` is its universal common atom
    from Theorem A, then for EVERY integer `r ∈ ℕ` with `⌊t_*⌋ + 2 ≤ ⌊r π⌋`
    and `r ≤ B`:
      `(π - 1)(1 - ε_+) ≤ {r π} ≤ ε_+`
    (excluding a forbidden arc of exact length `π(1 - ε_+)` in `ℝ / ℤ`).
    Moreover, if `x₀ > 1`, `π ≥ x₀`, `t_* ≤ B`, and `B = C * x₀ / (x₀ - 1)`,
    the number of consecutive integers `r` satisfying these bounds is `> C - 3`. -/
theorem fractional_part_arc_exclusion (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {B t_star : ℝ} (ht_mem : t_star ∈ N) (ht_not_nat : ∀ n : ℕ, (n : ℝ) ≠ t_star)
    (ht_leB : t_star ≤ B)
    (hmax : ∀ y ∈ N, (∀ n : ℕ, (n : ℝ) ≠ y) → y ≤ B → Int.fract y ≤ Int.fract t_star) :
    ∃ π ∈ N, IsAtomIn N π ∧
      (∀ r : ℕ, ⌊t_star⌋ + 2 ≤ ⌊(r : ℝ) * π⌋ → (r : ℝ) ≤ B →
        (π - 1) * (1 - Int.fract t_star) ≤ Int.fract ((r : ℝ) * π) ∧
        Int.fract ((r : ℝ) * π) ≤ Int.fract t_star) ∧
      (∀ x₀ C : ℝ, 1 < x₀ → x₀ ≤ π → B = C * x₀ / (x₀ - 1) →
        C - 3 < (((Finset.Icc (Int.toNat ⌈((⌊t_star⌋ : ℝ) + 2) / π⌉) (Int.toNat ⌊B⌋)).card : ℕ) : ℝ)) := by
  obtain ⟨π, hπN, hπ_atom, hπ_dvd⟩ :=
    universal_common_atom N h1 hge1 hmul hplus1 e ht_mem ht_not_nat
  have hπ_gt1 : 1 < π := lt_of_le_of_ne (hge1 π hπN) (Ne.symm hπ_atom.2.1)
  have hπ_pos : 0 < π := by linarith
  set ε : ℝ := Int.fract t_star
  have hε_pos : 0 < ε := by
    have h0 : 0 ≤ ε := Int.fract_nonneg t_star
    refine lt_of_le_of_ne h0 fun heq => ?_
    have hfl_nn : 0 ≤ ⌊t_star⌋ := Int.floor_nonneg.mpr (le_trans zero_le_one (hge1 t_star ht_mem))
    have ht_eq : t_star = (⌊t_star⌋ : ℝ) := by
      have : Int.fract t_star = t_star - ⌊t_star⌋ := rfl
      linarith
    lift ⌊t_star⌋ to ℕ using hfl_nn with m hm
    exact ht_not_nat m (by exact_mod_cast ht_eq.symm)
  have hε_lt1 : ε < 1 := Int.fract_lt_one t_star
  have hfl_nn : 0 ≤ ⌊t_star⌋ := Int.floor_nonneg.mpr (le_trans zero_le_one (hge1 t_star ht_mem))
  have ht_decomp : t_star = (⌊t_star⌋ : ℝ) + ε := (Int.floor_add_fract t_star).symm
  have hT_mem : ∀ k : ℕ, 0 < k → ((k : ℝ) + t_star) / π ∈ N := by
    intro k hk
    obtain ⟨q, hqN, hq_eq⟩ := hπ_dvd k 1 hk (by norm_num)
    have hq_val : ((k : ℝ) + t_star) / π = q := by
      rw [div_eq_iff hπ_pos.ne']; push_cast at hq_eq; linarith
    rwa [hq_val]
  refine ⟨π, hπN, hπ_atom, ?_, ?_⟩
  · intro r hr_lo hr_hi
    have hfl_r_nn : 0 ≤ ⌊(r : ℝ) * π⌋ := Int.floor_nonneg.mpr (by positivity)
    set fr : ℝ := Int.fract ((r : ℝ) * π)
    have hfr_nn : 0 ≤ fr := Int.fract_nonneg _
    have hfr_lt1 : fr < 1 := Int.fract_lt_one _
    have hrπ_decomp : (⌊(r : ℝ) * π⌋ : ℝ) = (r : ℝ) * π - fr := by
      have h := Int.floor_add_fract ((r : ℝ) * π); linarith
    have hr_ge1 : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0; simp at hr_lo; omega
    constructor
    · by_contra hlt; push Not at hlt
      set k'Z : ℤ := ⌊(r : ℝ) * π⌋ - 1 - ⌊t_star⌋
      have hk'Z_pos : 1 ≤ k'Z := by omega
      lift k'Z to ℕ using (by omega) with k' hk'
      have hTk'N : ((k' : ℝ) + t_star) / π ∈ N := hT_mem k' (by omega)
      have hk'R : (k' : ℝ) = (⌊(r : ℝ) * π⌋ : ℝ) - 1 - (⌊t_star⌋ : ℝ) := by
        have h1' : (k' : ℤ) = ⌊(r : ℝ) * π⌋ - 1 - ⌊t_star⌋ := hk'
        exact_mod_cast h1'
      have hTk'_eq : ((k' : ℝ) + t_star) / π = (r : ℝ) - (1 - ε + fr) / π := by
        have hnum : (k' : ℝ) + t_star = (r : ℝ) * π - (1 - ε + fr) := by linarith
        rw [hnum]; field_simp [hπ_pos.ne']
      have hdelta_pos : 0 < (1 - ε + fr) / π := div_pos (by linarith) hπ_pos
      have hdelta_lt : (1 - ε + fr) / π < 1 - ε := by rw [div_lt_iff₀ hπ_pos]; nlinarith
      have hTk'_gt : ((r - 1 : ℕ) : ℝ) < ((k' : ℝ) + t_star) / π := by
        rw [hTk'_eq, Nat.cast_sub hr_ge1]; push_cast; linarith
      have hTk'_lt : ((k' : ℝ) + t_star) / π < (r : ℝ) := by rw [hTk'_eq]; linarith
      have hTk'_not_nat : ∀ n : ℕ, (n : ℝ) ≠ ((k' : ℝ) + t_star) / π :=
        not_mem_nat_of_btwn (n := r - 1) hTk'_gt (by
          have : (r - 1 + 1 : ℕ) = r := by omega
          simpa [this] using hTk'_lt)
      have hTk'_leB : ((k' : ℝ) + t_star) / π ≤ B := le_trans hTk'_lt.le hr_hi
      have hfl_Tk' : ⌊((k' : ℝ) + t_star) / π⌋ = (r - 1 : ℤ) := by
        rw [Int.floor_eq_iff, hTk'_eq]; push_cast; constructor <;> linarith
      have hfract_gt : ε < Int.fract (((k' : ℝ) + t_star) / π) := by
        rw [Int.fract, hfl_Tk', hTk'_eq]; push_cast; linarith
      linarith [hmax _ hTk'N hTk'_not_nat hTk'_leB]
    · by_contra hgt; push Not at hgt
      set kZ : ℤ := ⌊(r : ℝ) * π⌋ - ⌊t_star⌋
      have hkZ_pos : 1 ≤ kZ := by omega
      lift kZ to ℕ using (by omega) with k hk
      have hTkN : ((k : ℝ) + t_star) / π ∈ N := hT_mem k (by omega)
      have hkR : (k : ℝ) = (⌊(r : ℝ) * π⌋ : ℝ) - (⌊t_star⌋ : ℝ) := by
        have h1' : (k : ℤ) = ⌊(r : ℝ) * π⌋ - ⌊t_star⌋ := hk
        exact_mod_cast h1'
      have hTk_eq : ((k : ℝ) + t_star) / π = (r : ℝ) - (fr - ε) / π := by
        have hnum : (k : ℝ) + t_star = (r : ℝ) * π - (fr - ε) := by linarith
        rw [hnum]; field_simp [hπ_pos.ne']
      have hdelta_pos : 0 < (fr - ε) / π := div_pos (by linarith) hπ_pos
      have hdelta_lt : (fr - ε) / π < 1 - ε := by rw [div_lt_iff₀ hπ_pos]; nlinarith
      have hTk_gt : ((r - 1 : ℕ) : ℝ) < ((k : ℝ) + t_star) / π := by
        rw [hTk_eq, Nat.cast_sub hr_ge1]; push_cast; linarith
      have hTk_lt : ((k : ℝ) + t_star) / π < (r : ℝ) := by rw [hTk_eq]; linarith
      have hTk_not_nat : ∀ n : ℕ, (n : ℝ) ≠ ((k : ℝ) + t_star) / π :=
        not_mem_nat_of_btwn (n := r - 1) hTk_gt (by
          have : (r - 1 + 1 : ℕ) = r := by omega
          simpa [this] using hTk_lt)
      have hTk_leB : ((k : ℝ) + t_star) / π ≤ B := le_trans hTk_lt.le hr_hi
      have hfl_Tk : ⌊((k : ℝ) + t_star) / π⌋ = (r - 1 : ℤ) := by
        rw [Int.floor_eq_iff, hTk_eq]; push_cast; constructor <;> linarith
      have hfract_gt : ε < Int.fract (((k : ℝ) + t_star) / π) := by
        rw [Int.fract, hfl_Tk, hTk_eq]; push_cast; linarith
      linarith [hmax _ hTkN hTk_not_nat hTk_leB]
  · intro x₀ C hx₀1 hx₀π hB_eq
    have hB_ge1 : 1 ≤ B := le_trans (hge1 t_star ht_mem) ht_leB
    have hB_pos : 0 < B := by linarith
    set rminZ : ℤ := ⌈((⌊t_star⌋ : ℝ) + 2) / π⌉
    set rmaxZ : ℤ := ⌊B⌋
    have hrmin_nn : 0 ≤ rminZ := Int.ceil_nonneg (by
      have : (0 : ℝ) ≤ (⌊t_star⌋ : ℝ) := by exact_mod_cast hfl_nn
      positivity)
    have hrmax_nn : 0 ≤ rmaxZ := Int.floor_nonneg.mpr hB_pos.le
    have hrmin_lt : (rminZ : ℝ) < (B + 2) / π + 1 := by
      have h1' : (rminZ : ℝ) < ((⌊t_star⌋ : ℝ) + 2) / π + 1 := Int.ceil_lt_add_one _
      have h2' : (⌊t_star⌋ : ℝ) ≤ B := le_trans (Int.floor_le t_star) ht_leB
      have h3' : ((⌊t_star⌋ : ℝ) + 2) / π ≤ (B + 2) / π :=
        div_le_div_of_nonneg_right (by linarith) hπ_pos.le
      linarith
    have hrmax_gt : B - 1 < (rmaxZ : ℝ) := Int.sub_one_lt_floor B
    have hB_sub : C ≤ B - B / π := by
      have h1' : B / π ≤ B / x₀ := div_le_div_of_nonneg_left hB_pos.le (by linarith) hx₀π
      have h2' : B - B / x₀ = C := by
        rw [hB_eq]
        field_simp [(by linarith : x₀ ≠ 0), (by linarith : x₀ - 1 ≠ 0)]
      linarith
    have h2π_lt2 : 2 / π < 2 := by rw [div_lt_iff₀ hπ_pos]; linarith
    have hdiff_gt : C - 3 < (rmaxZ : ℝ) - (rminZ : ℝ) + 1 := by
      have hsplit : (B + 2) / π = B / π + 2 / π := add_div B 2 π
      linarith
    have hcard_ge : (rmaxZ : ℝ) - (rminZ : ℝ) + 1 ≤
        (((Finset.Icc rminZ.toNat rmaxZ.toNat).card : ℕ) : ℝ) := by
      rw [Nat.card_Icc]
      by_cases hle : rminZ.toNat ≤ rmaxZ.toNat + 1
      · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        have h1' : (rminZ.toNat : ℝ) = (rminZ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hrmin_nn
        have h2' : (rmaxZ.toNat : ℝ) = (rmaxZ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hrmax_nn
        linarith
      · have hlt : rmaxZ.toNat + 1 < rminZ.toNat := by omega
        have h1' : (rminZ.toNat : ℝ) = (rminZ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hrmin_nn
        have h2' : (rmaxZ.toNat : ℝ) = (rmaxZ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hrmax_nn
        have h3' : (rmaxZ : ℝ) + 1 < (rminZ : ℝ) := by
          rw [← h1', ← h2']; exact_mod_cast hlt
        have h4' : (0 : ℝ) ≤ (((rmaxZ.toNat + 1 - rminZ.toNat : ℕ) : ℝ)) := Nat.cast_nonneg _
        linarith
    linarith

end PrimeRoot
