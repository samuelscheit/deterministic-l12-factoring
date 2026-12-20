/-
  AlmostAllL12/SeedSelection.lean
  ======================================
  Formalization of the algebraic & combinatorial core of Section 3
  (Deterministic Multiplier and Splitting-Seed Selection, Theorem 3.1 / `thm:seed`):
    1. Rédei 4-rank = 0 target pair `(u*, v*) ∈ {0, 1}²` for every `(a, b) ∈ {0, 1}²`
       satisfying `(a * v* + b * u* + u* * v*) % 2 = 1`.
    2. Exact 4-term Jacobi-symbol indicator identity and the 3-character-sum pigeonhole
       bound (Step 2 of `thm:seed`): if no `k ∈ K` hits `(u*, v*)`, then at least one of
       `S₁ = ∑ J(p* | k)`, `S₂ = ∑ J(q* | k)`, `S₃ = ∑ J(p* q* | k)` has `|S_j| ≥ |K| / 3`.
    3. Exact 8-character splitting-seed indicator expansion (Step 3 / eq. (3.6) of `thm:seed`):
       for any prime weight `w : ℕ → ℝ` (`w ≥ 0`),
         `W(L_valid) ≥ (1/4) W(P_seed) - (1/4) ∑_{∅ ≠ I ⊆ {1, 2, 3}} |∑ w_ℓ χ_I(ℓ)|`.
-/
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import AlmostAllL12.Basic

open scoped BigOperators

namespace AlmostAllL12

-- =============================================================================
-- 1. Step 2 of Theorem 3.1: Rédei Target Pair & 3-Character-Sum Pigeonhole Bound
-- =============================================================================

/-- Explicit target pair `(u*, v*) ∈ {0, 1}²` making `a·v* + b·u* + u*·v* ≡ 1 (mod 2)`
    (Step 2 of Theorem 3.1). -/
def redeiTargetPair (a b : ℕ) : ℕ × ℕ :=
  if a % 2 = 0 ∧ b % 2 = 0 then (1, 1)
  else if a % 2 = 1 ∧ b % 2 = 0 then (0, 1)
  else (1, 0)

theorem redeiTargetPair_spec (a b : ℕ) :
    let uv := redeiTargetPair a b
    (uv.1 = 0 ∨ uv.1 = 1) ∧ (uv.2 = 0 ∨ uv.2 = 1) ∧
    (a * uv.2 + b * uv.1 + uv.1 * uv.2) % 2 = 1 := by
  unfold redeiTargetPair
  split_ifs <;> omega

/-- **Step 2 Character-Sum Pigeonhole Bound (`thm:seed`):**
    Let `K` be any finite set of candidate multipliers, let `χ₁, χ₂ : ℕ → ℝ` take
    values in `{-1, +1}` on `K` (modeling `J(p* | k)` and `J(q* | k)`), and let
    `ε₁, ε₂ ∈ {-1, +1}` be the target signs `(-1)^(u*), (-1)^(v*)`.
    If NO `k ∈ K` simultaneously achieves `χ₁ k = ε₁` and `χ₂ k = ε₂`, then at least
    one of the three character sums `∑ χ₁`, `∑ χ₂`, `∑ χ₁ χ₂` has magnitude
    at least `(1 / 3) * K.card`. -/
theorem multiplier_three_char_sum_pigeonhole
    (K : Finset ℕ) (χ₁ χ₂ : ℕ → ℝ) (ε₁ ε₂ : ℝ)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hχ₁ : ∀ k ∈ K, χ₁ k = 1 ∨ χ₁ k = -1)
    (hχ₂ : ∀ k ∈ K, χ₂ k = 1 ∨ χ₂ k = -1)
    (hnone : ∀ k ∈ K, ¬ (χ₁ k = ε₁ ∧ χ₂ k = ε₂)) :
    (K.card : ℝ) / 3 ≤ |∑ k ∈ K, χ₁ k| ∨
    (K.card : ℝ) / 3 ≤ |∑ k ∈ K, χ₂ k| ∨
    (K.card : ℝ) / 3 ≤ |∑ k ∈ K, χ₁ k * χ₂ k| := by
  -- For every k ∈ K, (1 + ε₁ χ₁ k) * (1 + ε₂ χ₂ k) = 0
  have hprod_zero : ∀ k ∈ K,
      1 + ε₁ * χ₁ k + ε₂ * χ₂ k + (ε₁ * ε₂) * (χ₁ k * χ₂ k) = 0 := by
    intro k hk
    have h1 := hχ₁ k hk
    have h2 := hχ₂ k hk
    have hno := hnone k hk
    have hfac : 1 + ε₁ * χ₁ k + ε₂ * χ₂ k + (ε₁ * ε₂) * (χ₁ k * χ₂ k) =
        (1 + ε₁ * χ₁ k) * (1 + ε₂ * χ₂ k) := by ring
    rw [hfac]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      first
      | (exfalso; exact hno ⟨h1, h2⟩)
      | (rw [h1, h2]; norm_num)
  have hsum_zero :
      (K.card : ℝ) + ε₁ * (∑ k ∈ K, χ₁ k) + ε₂ * (∑ k ∈ K, χ₂ k) +
      (ε₁ * ε₂) * (∑ k ∈ K, χ₁ k * χ₂ k) = 0 := by
    have h0 : ∑ k ∈ K, (1 + ε₁ * χ₁ k + ε₂ * χ₂ k + (ε₁ * ε₂) * (χ₁ k * χ₂ k)) = 0 :=
      Finset.sum_eq_zero hprod_zero
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum] at h0
    exact h0
  have hε₁_abs : |ε₁| = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hε₂_abs : |ε₂| = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  have htri : (K.card : ℝ) ≤
      |∑ k ∈ K, χ₁ k| + |∑ k ∈ K, χ₂ k| + |∑ k ∈ K, χ₁ k * χ₂ k| := by
    have heq : (K.card : ℝ) =
        -(ε₁ * (∑ k ∈ K, χ₁ k)) + -(ε₂ * (∑ k ∈ K, χ₂ k)) +
        -((ε₁ * ε₂) * (∑ k ∈ K, χ₁ k * χ₂ k)) := by linarith
    have h1 : -(ε₁ * (∑ k ∈ K, χ₁ k)) ≤ |∑ k ∈ K, χ₁ k| := by
      have := neg_le_abs (ε₁ * ∑ k ∈ K, χ₁ k)
      rwa [abs_mul, hε₁_abs, one_mul] at this
    have h2 : -(ε₂ * (∑ k ∈ K, χ₂ k)) ≤ |∑ k ∈ K, χ₂ k| := by
      have := neg_le_abs (ε₂ * ∑ k ∈ K, χ₂ k)
      rwa [abs_mul, hε₂_abs, one_mul] at this
    have h3 : -((ε₁ * ε₂) * (∑ k ∈ K, χ₁ k * χ₂ k)) ≤ |∑ k ∈ K, χ₁ k * χ₂ k| := by
      have := neg_le_abs ((ε₁ * ε₂) * ∑ k ∈ K, χ₁ k * χ₂ k)
      rwa [abs_mul, abs_mul, hε₁_abs, hε₂_abs, one_mul, one_mul] at this
    linarith
  by_contra hcontra
  push Not at hcontra
  linarith

-- =============================================================================
-- 2. Step 3 of Theorem 3.1: Exact 8-Character Splitting-Seed Decomposition (eq. (3.6))
-- =============================================================================

/-- Exact indicator for a prime `ℓ` achieving one of two distinct target sign pairs
    `(s₁, t₁) ≠ (s₂, t₂)` in `{-1, +1}²` for `(χ₁, χ₂)` AND splitting (`χ₃ = χ₁ * χ₂`):
    expanded in the 8 multiplicative characters `1, χ₁, χ₂, χ₃, χ₁χ₂, χ₁χ₃, χ₂χ₃, χ₁χ₂χ₃`,
    the constant term is `1/4` and every non-trivial character has coefficient in
    `{-1/4, 0, +1/4}` (Step 3 / eq. (3.6) of the paper). -/
theorem splitting_seed_eight_char_lower_bound
    (P : Finset ℕ) (w χ₁ χ₂ χ₃ : ℕ → ℝ)
    (hχ₁ : ∀ ℓ ∈ P, χ₁ ℓ = 1 ∨ χ₁ ℓ = -1)
    (hχ₂ : ∀ ℓ ∈ P, χ₂ ℓ = 1 ∨ χ₂ ℓ = -1)
    (hχ₃ : ∀ ℓ ∈ P, χ₃ ℓ = 1 ∨ χ₃ ℓ = -1)
    (s₁ t₁ s₂ t₂ : ℝ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (ht₁ : t₁ = 1 ∨ t₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) (ht₂ : t₂ = 1 ∨ t₂ = -1)
    (hne : (s₁, t₁) ≠ (s₂, t₂)) :
    letI := Classical.decPred fun ℓ : ℕ =>
      ((χ₁ ℓ = s₁ ∧ χ₂ ℓ = t₁) ∨ (χ₁ ℓ = s₂ ∧ χ₂ ℓ = t₂)) ∧ χ₃ ℓ = χ₁ ℓ * χ₂ ℓ
    let L_valid := P.filter fun ℓ =>
      ((χ₁ ℓ = s₁ ∧ χ₂ ℓ = t₁) ∨ (χ₁ ℓ = s₂ ∧ χ₂ ℓ = t₂)) ∧ χ₃ ℓ = χ₁ ℓ * χ₂ ℓ
    (1 / 4 : ℝ) * (∑ ℓ ∈ P, w ℓ) -
      (1 / 4 : ℝ) * (
        |∑ ℓ ∈ P, w ℓ * χ₁ ℓ| +
        |∑ ℓ ∈ P, w ℓ * χ₂ ℓ| +
        |∑ ℓ ∈ P, w ℓ * χ₃ ℓ| +
        |∑ ℓ ∈ P, w ℓ * (χ₁ ℓ * χ₂ ℓ)| +
        |∑ ℓ ∈ P, w ℓ * (χ₁ ℓ * χ₃ ℓ)| +
        |∑ ℓ ∈ P, w ℓ * (χ₂ ℓ * χ₃ ℓ)| +
        |∑ ℓ ∈ P, w ℓ * (χ₁ ℓ * χ₂ ℓ * χ₃ ℓ)|) ≤
      ∑ ℓ ∈ L_valid, w ℓ := by
  intro L_valid
  -- Pointwise exact indicator expansion for each ℓ ∈ P:
  -- ind_valid(ℓ) = ((1 + s₁ χ₁)(1 + t₁ χ₂)/4 + (1 + s₂ χ₁)(1 + t₂ χ₂)/4) * (1 + χ₁ χ₂ χ₃)/2
  -- Expand using χ₁² = χ₂² = χ₃² = 1:
  let c₁ : ℝ := (s₁ + s₂) / 8
  let c₂ : ℝ := (t₁ + t₂) / 8
  let c₃ : ℝ := (s₁ * t₁ + s₂ * t₂) / 8
  let c₁₂ : ℝ := (s₁ * t₁ + s₂ * t₂) / 8
  let c₁₃ : ℝ := (t₁ + t₂) / 8
  let c₂₃ : ℝ := (s₁ + s₂) / 8
  let c₁₂₃ : ℝ := (1 / 4 : ℝ)
  have hpoint : ∀ ℓ ∈ P,
      (if ((χ₁ ℓ = s₁ ∧ χ₂ ℓ = t₁) ∨ (χ₁ ℓ = s₂ ∧ χ₂ ℓ = t₂)) ∧ χ₃ ℓ = χ₁ ℓ * χ₂ ℓ
        then w ℓ else 0) =
      w ℓ * ((1 / 4 : ℝ) +
        c₁ * χ₁ ℓ + c₂ * χ₂ ℓ + c₃ * χ₃ ℓ +
        c₁₂ * (χ₁ ℓ * χ₂ ℓ) + c₁₃ * (χ₁ ℓ * χ₃ ℓ) + c₂₃ * (χ₂ ℓ * χ₃ ℓ) +
        c₁₂₃ * (χ₁ ℓ * χ₂ ℓ * χ₃ ℓ)) := by
    intro ℓ hℓ
    have h1 := hχ₁ ℓ hℓ
    have h2 := hχ₂ ℓ hℓ
    have h3 := hχ₃ ℓ hℓ
    -- Both sides equal w ℓ * (((1 + s₁ χ₁)(1 + t₁ χ₂) + (1 + s₂ χ₁)(1 + t₂ χ₂)) * (1 + χ₁ χ₂ χ₃) / 8)
    have hpoly :
        (1 / 4 : ℝ) +
        c₁ * χ₁ ℓ + c₂ * χ₂ ℓ + c₃ * χ₃ ℓ +
        c₁₂ * (χ₁ ℓ * χ₂ ℓ) + c₁₃ * (χ₁ ℓ * χ₃ ℓ) + c₂₃ * (χ₂ ℓ * χ₃ ℓ) +
        c₁₂₃ * (χ₁ ℓ * χ₂ ℓ * χ₃ ℓ) =
        ((1 + s₁ * χ₁ ℓ) * (1 + t₁ * χ₂ ℓ) + (1 + s₂ * χ₁ ℓ) * (1 + t₂ * χ₂ ℓ)) *
          (1 + χ₁ ℓ * χ₂ ℓ * χ₃ ℓ) / 8 := by
      have hsq1 : χ₁ ℓ ^ 2 = 1 := by rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
      have hsq2 : χ₂ ℓ ^ 2 = 1 := by rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
      simp only [c₁, c₂, c₃, c₁₂, c₁₃, c₂₃, c₁₂₃]
      linear_combination
        -((s₁ + s₂) * χ₂ ℓ * χ₃ ℓ / 8) * hsq1 -
        ((t₁ + t₂) * χ₁ ℓ * χ₃ ℓ / 8) * hsq2 -
        ((s₁ * t₁ + s₂ * t₂) * χ₃ ℓ / 8) * (χ₂ ℓ ^ 2 * hsq1 + hsq2)
    rw [hpoly]
    -- Check all ±1 cases
    have hne' : ¬ (s₁ = s₂ ∧ t₁ = t₂) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    rcases hs₁ with rfl | rfl <;> rcases ht₁ with rfl | rfl <;>
      rcases hs₂ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;>
      first
      | (exfalso; exact hne' ⟨rfl, rfl⟩)
      | (rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
          rw [h1, h2, h3] <;> norm_num)
  -- Sum the pointwise identity over P
  have hsum_eq : ∑ ℓ ∈ L_valid, w ℓ =
      (1 / 4 : ℝ) * (∑ ℓ ∈ P, w ℓ) +
      c₁ * (∑ ℓ ∈ P, w ℓ * χ₁ ℓ) +
      c₂ * (∑ ℓ ∈ P, w ℓ * χ₂ ℓ) +
      c₃ * (∑ ℓ ∈ P, w ℓ * χ₃ ℓ) +
      c₁₂ * (∑ ℓ ∈ P, w ℓ * (χ₁ ℓ * χ₂ ℓ)) +
      c₁₃ * (∑ ℓ ∈ P, w ℓ * (χ₁ ℓ * χ₃ ℓ)) +
      c₂₃ * (∑ ℓ ∈ P, w ℓ * (χ₂ ℓ * χ₃ ℓ)) +
      c₁₂₃ * (∑ ℓ ∈ P, w ℓ * (χ₁ ℓ * χ₂ ℓ * χ₃ ℓ)) := by
    dsimp only [L_valid]
    rw [Finset.sum_filter]
    trans (∑ ℓ ∈ P, w ℓ * ((1 / 4 : ℝ) +
      c₁ * χ₁ ℓ + c₂ * χ₂ ℓ + c₃ * χ₃ ℓ +
      c₁₂ * (χ₁ ℓ * χ₂ ℓ) + c₁₃ * (χ₁ ℓ * χ₃ ℓ) + c₂₃ * (χ₂ ℓ * χ₃ ℓ) +
      c₁₂₃ * (χ₁ ℓ * χ₂ ℓ * χ₃ ℓ)))
    · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      convert hpoint ℓ hℓ
    simp only [mul_add, Finset.sum_add_distrib]
    have hpull : ∀ (c : ℝ) (f : ℕ → ℝ),
        ∑ ℓ ∈ P, w ℓ * (c * f ℓ) = c * ∑ ℓ ∈ P, w ℓ * f ℓ := by
      intro c f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    rw [← Finset.sum_mul, mul_comm (∑ ℓ ∈ P, w ℓ),
      hpull c₁, hpull c₂, hpull c₃, hpull c₁₂, hpull c₁₃, hpull c₂₃, hpull c₁₂₃]
  -- Bound |c_I| ≤ 1/4 for every non-empty I
  have hc₁ : |c₁| ≤ 1 / 4 := by
    simp only [c₁]; rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
  have hc₂ : |c₂| ≤ 1 / 4 := by
    simp only [c₂]; rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> norm_num
  have hc₃ : |c₃| ≤ 1 / 4 := by
    simp only [c₃]
    rcases hs₁ with rfl | rfl <;> rcases ht₁ with rfl | rfl <;>
      rcases hs₂ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> norm_num
  have hc₁₂ : |c₁₂| ≤ 1 / 4 := hc₃
  have hc₁₃ : |c₁₃| ≤ 1 / 4 := hc₂
  have hc₂₃ : |c₂₃| ≤ 1 / 4 := hc₁
  have hc₁₂₃ : |c₁₂₃| ≤ 1 / 4 := by simp only [c₁₂₃]; norm_num
  have hterm : ∀ (c S : ℝ), |c| ≤ 1 / 4 → -(1 / 4 : ℝ) * |S| ≤ c * S := by
    intro c S hc
    have h1 : -(c * S) ≤ |c * S| := neg_le_abs _
    have h2 : |c * S| ≤ (1 / 4 : ℝ) * |S| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg S)
    linarith
  have ht1 := hterm c₁ (∑ ℓ ∈ P, w ℓ * χ₁ ℓ) hc₁
  have ht2 := hterm c₂ (∑ ℓ ∈ P, w ℓ * χ₂ ℓ) hc₂
  have ht3 := hterm c₃ (∑ ℓ ∈ P, w ℓ * χ₃ ℓ) hc₃
  have ht12 := hterm c₁₂ (∑ ℓ ∈ P, w ℓ * (χ₁ ℓ * χ₂ ℓ)) hc₁₂
  have ht13 := hterm c₁₃ (∑ ℓ ∈ P, w ℓ * (χ₁ ℓ * χ₃ ℓ)) hc₁₃
  have ht23 := hterm c₂₃ (∑ ℓ ∈ P, w ℓ * (χ₂ ℓ * χ₃ ℓ)) hc₂₃
  have ht123 := hterm c₁₂₃ (∑ ℓ ∈ P, w ℓ * (χ₁ ℓ * χ₂ ℓ * χ₃ ℓ)) hc₁₂₃
  rw [hsum_eq]
  linarith

end AlmostAllL12
