/-
  AlmostAllL12/MainTheorem.lean
  ====================================
  Exact formal statement of Theorem 1.1 (Unconditional, Effective, Almost-All
  Deterministic L_N[1/2] Integer Factorization) using:
    - Mathlib's `Turing.FinTM2` / `Turing.TM2ComputableInTime` for the
      deterministic bit-complexity bound `≤ L_N[1/2, C]`;
    - Mathlib's `ClassGroup (NumberField.RingOfIntegers K)` bridged to
      reduced binary quadratic forms `PosDefBQF (-kN)` for factor extraction;
    - `PublishedInputs` isolating strictly the external Section 2 literature theorems.
-/
import AlmostAllL12.Basic
import AlmostAllL12.TM2Complexity
import AlmostAllL12.ClassGroupBridge
import AlmostAllL12.PublishedInputs

open scoped BigOperators

namespace AlmostAllL12

/-- **Exact statement of Theorem 1.1** (Unconditional, Effective, Almost-All
    Deterministic `L_N[1/2]` Integer Factorization) relative to the published
    Section 2 literature inputs `pub : PublishedInputs`:

    There exists a deterministic `FinTM2` Turing machine `alg` and an absolute
    constant `C > 0` such that:
    (a) On every odd integer `N ≥ 3`, `alg` halts in at most `L_N[1/2, C]`
        TM steps and any output `some d` is a non-trivial divisor `1 < d < N` of `N`.
    (b) For every `A ≥ 1`, there exist `X₀ ≥ 3` and `K > 0` such that for all `X ≥ X₀`,
        the fraction of odd balanced semiprimes `N ∈ S₂(X)` on which `alg` returns
        `none` (`Fail`) is at most `K · (ln X)^(-A)`. -/
def MainTheoremStatement : Prop :=
  ∃ (alg : DeterministicFactoringTM) (C : ℝ), 0 < C ∧
    alg.RunsInL12 C ∧
    alg.IsSound ∧
    ∀ A : ℝ, 1 ≤ A →
      ∃ (X₀ : ℝ) (K : ℝ), 3 ≤ X₀ ∧ 0 < K ∧
        ∀ X : ℝ, X₀ ≤ X →
          (((S2 X).filter fun N => alg.run N = none).card : ℝ) / ((S2 X).card : ℝ) ≤
            K * (Real.log X) ^ (-A)

/-- **Conditional statement of Theorem 1.1 relative to `PublishedInputs`:**
    The explicit Section 2 external literature bundle implies `MainTheoremStatement`. -/
def MainTheoremFromPublishedInputs : Prop :=
  PublishedInputs → MainTheoremStatement

/-- Exact 2-adic valuation and odd part stripping: `D = 2^(stripTwo D).1 * (stripTwo D).2`
    with `Odd (stripTwo D).2` for every `D > 0`. -/
def stripTwo : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      let res := stripTwo ((n + 1) / 2)
      (res.1 + 1, res.2)
    else
      (0, n + 1)
termination_by n => n

theorem stripTwo_spec (D : ℕ) (hD : 0 < D) :
    D = 2 ^ (stripTwo D).1 * (stripTwo D).2 ∧ Odd (stripTwo D).2 := by
  match D with
  | 0 => omega
  | n + 1 =>
    rw [stripTwo]
    by_cases heven : (n + 1) % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hpos : 0 < (n + 1) / 2 := by omega
      have ih := stripTwo_spec ((n + 1) / 2) hpos
      refine ⟨?_, ih.2⟩
      have hdiv : n + 1 = 2 * ((n + 1) / 2) := by omega
      rw [pow_succ', mul_assoc, ← ih.1]
      exact hdiv
    · simp only [heven, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      exact Nat.odd_iff.mpr (by omega)
termination_by D

/-- **Theorem 6.3 (Factor-Blind Odd-Part Ideal Powering directly in Mathlib's
    `ClassGroup (NumberField.RingOfIntegers K)`):**
    Given a `QuadraticClassGroupData k p q` whose class group splits as `Cl[2] × Cl_odd`
    with odd exponent `h_odd`, and a splitting seed class `c = c₂ * c_odd` with
    `c₂ ∈ {classP, classQ}` and `c^D = 1` (`D > 0`):
    1. `c^(D_odd) = c₂ ∈ {classP, classQ}`, and
    2. Evaluating `Nat.gcd v (p * q)` over the four candidates
       `{a, 4c - a, |2a - b|, 2a + b}` of the reduced form `toReducedBQF (c^D_odd)`
       yields a **non-trivial divisor** `1 < d < p * q` with `d ∣ p * q`! -/
theorem odd_part_powering_splits_in_classGroup
    {k p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (CG : QuadraticClassGroupData k p q)
    (h_odd : ℕ) (hh_odd : Odd h_odd)
    (c c₂ c_odd : ClassGroup (NumberField.RingOfIntegers CG.K))
    (hc_eq : c = c₂ * c_odd)
    (hc₂_split : c₂ = CG.classP ∨ c₂ = CG.classQ)
    (hc_odd_ann : c_odd ^ h_odd = 1)
    (D : ℕ) (hD : 0 < D)
    (hkill : c ^ D = 1) :
    let D_odd := (stripTwo D).2
    c ^ D_odd = c₂ ∧
    ∃ v ∈ (CG.toReducedBQF (c ^ D_odd)).splittingCandidates,
      let d := Nat.gcd v (p * q)
      1 < d ∧ d < p * q ∧ d ∣ (p * q) := by
  obtain ⟨hD_fac, hD_odd⟩ := stripTwo_spec D hD
  set v := (stripTwo D).1
  set D_odd := (stripTwo D).2
  have hc₂_sq : c₂ ^ 2 = 1 := by
    rcases hc₂_split with rfl | rfl
    · exact CG.hclassP_sq
    · exact CG.hclassQ_sq
  have hc₂_odd : c₂ ^ D_odd = c₂ := by
    rcases hD_odd with ⟨m, hm⟩
    rw [hm, pow_add, pow_mul, hc₂_sq, one_pow, one_mul, pow_one]
  -- Show c_odd ^ D_odd = 1 using gcd(2^v, h_odd) = 1
  have hc_odd_D : c_odd ^ D = 1 := by
    have h1 : (c₂ * c_odd) ^ D = 1 := hc_eq ▸ hkill
    rw [mul_pow] at h1
    -- Raise both sides to the 2nd power to kill c₂
    have h2 : (c₂ ^ D * c_odd ^ D) ^ 2 = 1 := by rw [h1, one_pow]
    rw [mul_pow, ← pow_mul, mul_comm D 2, pow_mul, hc₂_sq, one_pow, one_mul] at h2
    -- Now (c_odd ^ D) ^ 2 = 1 and (c_odd ^ D) ^ h_odd = 1 with h_odd odd
    have h3 : (c_odd ^ D) ^ h_odd = 1 := by
      rw [← pow_mul, mul_comm D h_odd, pow_mul, hc_odd_ann, one_pow]
    rcases hh_odd with ⟨t, ht⟩
    rw [ht, pow_add, pow_mul, h2, one_pow, one_mul, pow_one] at h3
    exact h3
  have hc_odd_Dodd : c_odd ^ D_odd = 1 := by
    have hpow : (c_odd ^ D_odd) ^ (2 ^ v) = 1 := by
      rw [← pow_mul, mul_comm D_odd (2 ^ v), ← hD_fac]
      exact hc_odd_D
    have hodd_pow : (c_odd ^ D_odd) ^ h_odd = 1 := by
      rw [← pow_mul, mul_comm D_odd h_odd, pow_mul, hc_odd_ann, one_pow]
    -- Induct on v: x^(2^v) = 1 and x^h_odd = 1 with Odd h_odd implies x = 1
    have hcancel : ∀ n : ℕ, ∀ x : ClassGroup (NumberField.RingOfIntegers CG.K),
        x ^ (2 ^ n) = 1 → x ^ h_odd = 1 → x = 1 := by
      intro n
      induction n with
      | zero =>
        intro x hx _
        simpa using hx
      | succ m ih =>
        intro x hx hxh
        have hx2 : (x ^ (2 ^ m)) ^ 2 = 1 := by
          rw [← pow_mul, ← pow_succ]
          exact hx
        have hx2_odd : (x ^ (2 ^ m)) ^ h_odd = 1 := by
          rw [← pow_mul, mul_comm (2 ^ m) h_odd, pow_mul, hxh, one_pow]
        have hxm : x ^ (2 ^ m) = 1 := by
          rcases hh_odd with ⟨t, ht⟩
          rw [ht, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one] at hx2_odd
          exact hx2_odd
        exact ih x hxm hxh
    exact hcancel v (c_odd ^ D_odd) hpow hodd_pow
  have hpow_eq : c ^ D_odd = c₂ := by
    rw [hc_eq, mul_pow, hc₂_odd, hc_odd_Dodd, mul_one]
  refine ⟨hpow_eq, ?_⟩
  rw [hpow_eq]
  rcases hc₂_split with rfl | rfl
  · exact PosDefBQF.ambiguous_splits_semiprime hp hq
      (CG.toReducedBQF CG.classP)
      (let ⟨v, hv, h1, h2⟩ := CG.hclassP_sep; ⟨v, hv, Or.inl ⟨h1, h2⟩⟩)
  · exact PosDefBQF.ambiguous_splits_semiprime hp hq
      (CG.toReducedBQF CG.classQ)
      (let ⟨v, hv, h1, h2⟩ := CG.hclassQ_sep; ⟨v, hv, Or.inr ⟨h1, h2⟩⟩)

/-- Uniqueness of the odd part in `2^a * m = 2^b * n` for odd `m, n`. -/
lemma odd_part_unique : ∀ {a b m n : ℕ}, Odd m → Odd n → 2 ^ a * m = 2 ^ b * n → m = n := by
  intro a
  induction a with
  | zero =>
    intro b m n hm hn h
    cases b with
    | zero => simpa using h
    | succ b' =>
      exfalso
      rcases hm with ⟨k, rfl⟩
      have heven : 2 ∣ 2 * k + 1 := by
        refine ⟨2 ^ b' * n, ?_⟩
        rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
        exact h
      omega
  | succ a' ih =>
    intro b m n hm hn h
    cases b with
    | zero =>
      exfalso
      rcases hn with ⟨k, rfl⟩
      have heven : 2 ∣ 2 * k + 1 := by
        refine ⟨2 ^ a' * m, ?_⟩
        rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
        exact h.symm
      omega
    | succ b' =>
      have h' : 2 ^ a' * m = 2 ^ b' * n := by
        rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h
      exact ih hm hn h'

/-- Stripping powers of `2` is invariant under multiplication by `2^k`. -/
theorem stripTwo_mul_pow_two (k D : ℕ) (hD : 0 < D) :
    (stripTwo (2 ^ k * D)).2 = (stripTwo D).2 := by
  have hpos : 0 < 2 ^ k * D := Nat.mul_pos (Nat.pow_pos (by omega)) hD
  obtain ⟨h1, hodd1⟩ := stripTwo_spec (2 ^ k * D) hpos
  obtain ⟨h2, hodd2⟩ := stripTwo_spec D hD
  have heq : 2 ^ (stripTwo (2 ^ k * D)).1 * (stripTwo (2 ^ k * D)).2 =
      2 ^ (k + (stripTwo D).1) * (stripTwo D).2 := by
    calc 2 ^ (stripTwo (2 ^ k * D)).1 * (stripTwo (2 ^ k * D)).2
        = 2 ^ k * D := h1.symm
      _ = 2 ^ k * (2 ^ (stripTwo D).1 * (stripTwo D).2) := congrArg (2 ^ k * ·) h2
      _ = 2 ^ (k + (stripTwo D).1) * (stripTwo D).2 := by rw [pow_add, mul_assoc]
  exact odd_part_unique hodd1 hodd2 heq

/-- **Adversarial Parity-Killed Sublattice Immunity (`2^k · Λ_rel`):**
    Multiplying the annihilator `D` by any `2^k` (e.g. scaling every row of the
    relation matrix `R` by `2^k` so `R ≡ 0 (mod 2)` identically) leaves
    `D_odd = (stripTwo (2^k * D)).2` unchanged and recovers the exact same
    2-torsion splitting class `c₂` and nontrivial divisor `1 < d < p * q`. -/
theorem odd_part_powering_adversarial_even_scaling
    {k p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (CG : QuadraticClassGroupData k p q)
    (h_odd : ℕ) (hh_odd : Odd h_odd)
    (c c₂ c_odd : ClassGroup (NumberField.RingOfIntegers CG.K))
    (hc_eq : c = c₂ * c_odd)
    (hc₂_split : c₂ = CG.classP ∨ c₂ = CG.classQ)
    (hc_odd_ann : c_odd ^ h_odd = 1)
    (D s : ℕ) (hD : 0 < D) (hkill : c ^ D = 1) :
    let D_adv := 2 ^ s * D
    (stripTwo D_adv).2 = (stripTwo D).2 ∧
    c ^ (stripTwo D_adv).2 = c₂ ∧
    ∃ v ∈ (CG.toReducedBQF (c ^ (stripTwo D_adv).2)).splittingCandidates,
      let d := Nat.gcd v (p * q)
      1 < d ∧ d < p * q ∧ d ∣ (p * q) := by
  have hpos : 0 < 2 ^ s * D := Nat.mul_pos (Nat.pow_pos (by omega)) hD
  have hkill_adv : c ^ (2 ^ s * D) = 1 := by
    rw [mul_comm, pow_mul, hkill, one_pow]
  have hstrip := stripTwo_mul_pow_two s D hD
  have hmain := odd_part_powering_splits_in_classGroup hp hq CG h_odd hh_odd
    c c₂ c_odd hc_eq hc₂_split hc_odd_ann (2 ^ s * D) hpos hkill_adv
  exact ⟨hstrip, hmain.1, hmain.2⟩

end AlmostAllL12
