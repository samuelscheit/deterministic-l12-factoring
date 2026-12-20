/-
  AlmostAllL12/ThreeZoneCircle.lean
  ========================================
  Formalization of the analytic & probabilistic inequalities of Section 5
  (Three-Zone Circle Method & Events E_1, ..., E_5):
    1. Finite Markov inequality on `Finset` (used in `lem:pp-tail`, `thm:seed`, `thm:E1-E5`).
    2. `M² → W_tot²` factor-base pair variance collapse (Theorem 5.6).
    3. Zone-2 Hölder `(3/2, 3)` exact cancellation identity (`prop:three-zone` Zone 2):
       every factor of `m₁`, `4^(ω(m₁))`, `Ψ(Y/m₁, B)²`, and `X` cancels identically!
    4. Union-bound & `[X, 2X] → S₂(X)` density transfer (`thm:E1-E5` & `thm:seed`).
       (Zone-3 minor-arc Parseval reduction lives in `CircleMethodAssembly.lean`.)
-/
import Mathlib.Analysis.MeanInequalitiesPow
import AlmostAllL12.Basic

open scoped BigOperators

namespace AlmostAllL12

-- =============================================================================
-- 1. Finite Markov Inequality & Density Transfer `[X, 2X] → S₂(X)`
-- =============================================================================

/-- **Finite Markov Inequality on `Finset`:**
    For any `f : α → ℝ` non-negative on `S` and any threshold `θ > 0`,
      `((S.filter (fun x => θ ≤ f x)).card : ℝ) ≤ (∑ x ∈ S, f x) / θ`. -/
theorem finset_markov_le {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) {θ : ℝ} (hθ : 0 < θ) :
    letI := Classical.decPred fun x => θ ≤ f x
    ((S.filter fun x => θ ≤ f x).card : ℝ) ≤ (∑ x ∈ S, f x) / θ := by
  let := Classical.decPred fun x => θ ≤ f x
  rw [le_div_iff₀ hθ]
  calc ((S.filter fun x => θ ≤ f x).card : ℝ) * θ
      = ∑ _x ∈ S.filter (fun x => θ ≤ f x), θ := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S.filter (fun x => θ ≤ f x), f x := by
          refine Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ S, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun x hx _ => hf x hx)

/-- **Density transfer from `[X, 2X]` to `S₂(X)`:**
    If `E ⊆ Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊` has cardinality at most `B`, then the fraction of
    `S₂(X)` lying in `E` is at most `B / |S₂(X)|`. -/
theorem density_transfer_S2 (X : ℝ) (E : Finset ℕ) (B : ℝ)
    (hE_card : (E.card : ℝ) ≤ B) (hS2_pos : 0 < (S2 X).card) :
    (((S2 X).filter fun N => N ∈ E).card : ℝ) / ((S2 X).card : ℝ) ≤ B / ((S2 X).card : ℝ) := by
  have hsub : ((S2 X).filter fun N => N ∈ E) ⊆ E := fun N hN => (Finset.mem_filter.mp hN).2
  have hle : (((S2 X).filter fun N => N ∈ E).card : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact div_le_div_of_nonneg_right (le_trans hle hE_card) (by positivity)

-- =============================================================================
-- 2. Factor-Base Pair Variance Collapse `M² → W_tot²`
-- =============================================================================

/-- **Variance Collapse (`M² → W_tot²`):**
    Summing `c · w_p · w_q` over all pairs `(p, q) ∈ F × F` equals `c · (∑_{p ∈ F} w_p)²`,
    independent of `|F| = M`. -/
theorem variance_collapse_pairs {α : Type*} (F : Finset α) (w : α → ℝ) (c : ℝ) :
    ∑ p ∈ F, ∑ q ∈ F, c * (w p * w q) = c * (∑ p ∈ F, w p) ^ 2 := by
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

/-- **Triple Collapse for Event E_3 (`∑_q (∑_{p, p'} c · w_q² w_p w_p')^(1/2) = √c · W_tot²`):** -/
theorem variance_collapse_event_E3 {α : Type*} (F : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ F, 0 ≤ w p) {c : ℝ} (hc : 0 ≤ c) :
    ∑ q ∈ F, Real.sqrt (∑ p ∈ F, ∑ p' ∈ F, c * (w q ^ 2 * (w p * w p'))) =
      Real.sqrt c * (∑ p ∈ F, w p) ^ 2 := by
  have hW_nn : 0 ≤ ∑ p ∈ F, w p := Finset.sum_nonneg hw
  have hinner : ∀ q ∈ F,
      Real.sqrt (∑ p ∈ F, ∑ p' ∈ F, c * (w q ^ 2 * (w p * w p'))) =
      Real.sqrt c * (w q * ∑ p ∈ F, w p) := by
    intro q hq
    have hsum : ∑ p ∈ F, ∑ p' ∈ F, c * (w q ^ 2 * (w p * w p')) =
        c * (w q * ∑ p ∈ F, w p) ^ 2 := by
      have h1 : ∀ p ∈ F, ∑ p' ∈ F, c * (w q ^ 2 * (w p * w p')) =
          (c * w q ^ 2) * (w p * ∑ p' ∈ F, w p') := by
        intro p _
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hsum, Real.sqrt_mul hc, Real.sqrt_sq (mul_nonneg (hw q hq) hW_nn)]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq]

-- =============================================================================
-- 3. Zone-2 Hölder `(3/2, 3)` Exact Algebraic Cancellation (Proposition 5.4)
-- =============================================================================

/-- **Zone-2 Exact Cancellation Identity (`prop:three-zone` Zone 2):**
    Pairing Harper's `L³` restriction estimate `I_F ≤ C_F · Ψ³ / (Y / m₁)` with the
    Zone-2 `L⁶` Gauss-sum integral `I_G ≤ C_G · (2^ω / m₁)⁶ · (m₁ / L₀²) · E_tail`
    via Hölder `(3/2, 3)` (`I_M2 ≤ I_F^(2/3) · I_G^(1/3)`), and dividing by
    `Target := 4^ω · Ψ² / (k² · m₁ · X)` with `Y = 2 k X` and `L₀² ≥ (1/16) k X`,
    **every factor of `m₁`, `4^ω`, `Ψ²`, and `X` cancels identically**, leaving
      `I_M2 / Target ≤ C_F^(2/3) · C_G^(1/3) · 2^(2/3) · k · E_tail^(1/3)`. -/
theorem zone2_holder_exact_cancellation
    {Ψ Y m₁ L₀ k X E_tail C_F C_G I_M2 I_F I_G : ℝ} {ω : ℕ}
    (hΨ : 0 < Ψ) (hY : 0 < Y) (hm₁ : 0 < m₁) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hX : 0 < X) (hE : 0 ≤ E_tail)
    (hCF : 0 < C_F) (hCG : 0 < C_G)
    (hIF_nn : 0 ≤ I_F) (hIG_nn : 0 ≤ I_G)
    (hY_eq : Y = 2 * k * X)
    (hL₀_lb : (1 / 16 : ℝ) * k * X ≤ L₀ ^ 2)
    (hHolder : I_M2 ≤ I_F ^ (2 / 3 : ℝ) * I_G ^ (1 / 3 : ℝ))
    (hHarperL3 : I_F ≤ C_F * Ψ ^ 3 / (Y / m₁))
    (hGaussL6 : I_G ≤ C_G * ((2 : ℝ) ^ ω / m₁) ^ 6 * (m₁ / L₀ ^ 2) * E_tail) :
    let Target := (4 : ℝ) ^ ω * Ψ ^ 2 / (k ^ 2 * m₁ * X)
    I_M2 / Target ≤
      C_F ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) *
        k * E_tail ^ (1 / 3 : ℝ) := by
  intro Target
  have hT_pos : 0 < Target := by positivity
  -- Bound I_F^(2/3) and I_G^(1/3) monotonically
  have hIF_pow : I_F ^ (2 / 3 : ℝ) ≤ (C_F * Ψ ^ 3 / (Y / m₁)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hIF_nn hHarperL3 (by norm_num)
  have hIG_pow : I_G ^ (1 / 3 : ℝ) ≤
      (C_G * ((2 : ℝ) ^ ω / m₁) ^ 6 * (m₁ / L₀ ^ 2) * E_tail) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hIG_nn hGaussL6 (by norm_num)
  have hM2_le : I_M2 ≤
      (C_F * Ψ ^ 3 / (Y / m₁)) ^ (2 / 3 : ℝ) *
      (C_G * ((2 : ℝ) ^ ω / m₁) ^ 6 * (m₁ / L₀ ^ 2) * E_tail) ^ (1 / 3 : ℝ) :=
    le_trans hHolder (mul_le_mul hIF_pow hIG_pow (by positivity) (by positivity))
  -- Exact algebraic simplification of the RHS product:
  -- Note (C_F * Ψ^3 / (Y / m₁))^(2/3) * (C_G * (2^ω / m₁)^6 * (m₁ / L₀^2) * E_tail)^(1/3)
  -- = C_F^(2/3) * C_G^(1/3) * (4^ω * Ψ^2 / (m₁ * Y^(2/3) * (L₀^2)^(1/3))) * E_tail^(1/3)
  have h4ω : (4 : ℝ) ^ ω = ((2 : ℝ) ^ ω) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  -- Cube both sides of the exact identity for the positive core factors!
  have hprod_eq :
      (C_F * Ψ ^ 3 / (Y / m₁)) ^ (2 / 3 : ℝ) *
      (C_G * ((2 : ℝ) ^ ω / m₁) ^ 6 * (m₁ / L₀ ^ 2) * E_tail) ^ (1 / 3 : ℝ) =
      C_F ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ) *
        ((4 : ℝ) ^ ω * Ψ ^ 2 / (m₁ * Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ))) *
        E_tail ^ (1 / 3 : ℝ) := by
    have hL_nn : 0 ≤ (C_F * Ψ ^ 3 / (Y / m₁)) ^ (2 / 3 : ℝ) *
        (C_G * ((2 : ℝ) ^ ω / m₁) ^ 6 * (m₁ / L₀ ^ 2) * E_tail) ^ (1 / 3 : ℝ) := by positivity
    have hR_nn : 0 ≤ C_F ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ) *
        ((4 : ℝ) ^ ω * Ψ ^ 2 / (m₁ * Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ))) *
        E_tail ^ (1 / 3 : ℝ) := by positivity
    -- Prove equality by raising both non-negative sides to the 3rd power
    have hcube :
        ((C_F * Ψ ^ 3 / (Y / m₁)) ^ (2 / 3 : ℝ) *
         (C_G * ((2 : ℝ) ^ ω / m₁) ^ 6 * (m₁ / L₀ ^ 2) * E_tail) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) =
        (C_F ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ) *
         ((4 : ℝ) ^ ω * Ψ ^ 2 / (m₁ * Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ))) *
         E_tail ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
      have hpow23 : ∀ x : ℝ, 0 ≤ x → (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ 2 := by
        intro x hx
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        norm_num
      have hpow13 : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
        intro x hx
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        norm_num
      simp only [mul_pow, div_pow]
      rw [hpow23 _ (by positivity), hpow13 _ (by positivity),
        hpow23 C_F hCF.le, hpow13 C_G hCG.le,
        hpow23 Y hY.le, hpow13 (L₀ ^ 2) (by positivity), hpow13 E_tail hE, h4ω]
      field_simp [hY.ne', hm₁.ne', hL₀.ne']
    exact (pow_left_inj₀ hL_nn hR_nn (by norm_num : (3 : ℕ) ≠ 0)).mp hcube
  -- Now bound Y^(2/3) * (L₀^2)^(1/3) ≥ (2 k X)^(2/3) * ((1/16) k X)^(1/3) = (1/2)^(2/3) * k * X
  have hYL_lb : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * k * X ≤ Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ) := by
    have hL_pow : ((1 / 16 : ℝ) * k * X) ^ (1 / 3 : ℝ) ≤ (L₀ ^ 2) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hL₀_lb (by norm_num)
    have hprod_lb : (2 * k * X) ^ (2 / 3 : ℝ) * ((1 / 16 : ℝ) * k * X) ^ (1 / 3 : ℝ) ≤
        Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ) := by
      rw [hY_eq]
      exact mul_le_mul_of_nonneg_left hL_pow (by positivity)
    have hexact : (2 * k * X) ^ (2 / 3 : ℝ) * ((1 / 16 : ℝ) * k * X) ^ (1 / 3 : ℝ) =
        (2 : ℝ) ^ (-(2 / 3 : ℝ)) * k * X := by
      have hL_nn : 0 ≤ (2 * k * X) ^ (2 / 3 : ℝ) * ((1 / 16 : ℝ) * k * X) ^ (1 / 3 : ℝ) := by
        positivity
      have hR_nn : 0 ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) * k * X := by positivity
      apply (pow_left_inj₀ hL_nn hR_nn (by norm_num : (3 : ℕ) ≠ 0)).mp
      have hpow23 : ∀ x : ℝ, 0 ≤ x → (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ 2 := by
        intro x hx; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
      have hpow13 : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
        intro x hx; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
      have hpowneg : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) = (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      simp only [mul_pow]
      rw [hpow23 _ (by positivity), hpow13 _ (by positivity), hpowneg]
      ring
    linarith
  -- Divide by Target = 4^ω * Ψ^2 / (k^2 * m₁ * X): every factor of 4^ω, Ψ^2, m₁, X cancels!
  have hdiv :
      ((4 : ℝ) ^ ω * Ψ ^ 2 / (m₁ * Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ))) / Target ≤
      (2 : ℝ) ^ (2 / 3 : ℝ) * k := by
    have hdenom_pos : 0 < Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ) := by positivity
    have hfrac :
        ((4 : ℝ) ^ ω * Ψ ^ 2 / (m₁ * Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ))) / Target =
        k ^ 2 * X / (Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ)) := by
      simp only [Target]
      have h4_ne : ((4 : ℝ) ^ ω) ≠ 0 := by positivity
      field_simp [h4_ne, hΨ.ne', hm₁.ne', hk.ne', hX.ne', hdenom_pos.ne']
    rw [hfrac, div_le_iff₀ hdenom_pos]
    have h2mul : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    calc k ^ 2 * X
        = (2 : ℝ) ^ (2 / 3 : ℝ) * k * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * k * X) := by
            calc k ^ 2 * X = 1 * (k ^ 2 * X) := (one_mul _).symm
              _ = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (k ^ 2 * X) := by rw [h2mul]
              _ = (2 : ℝ) ^ (2 / 3 : ℝ) * k * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * k * X) := by ring
      _ ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * k * (Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hYL_lb (by positivity)
  calc I_M2 / Target
      ≤ (C_F ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ) *
          ((4 : ℝ) ^ ω * Ψ ^ 2 / (m₁ * Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ))) *
          E_tail ^ (1 / 3 : ℝ)) / Target := by
            rw [← hprod_eq]
            exact div_le_div_of_nonneg_right hM2_le hT_pos.le
    _ = C_F ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ) *
          (((4 : ℝ) ^ ω * Ψ ^ 2 / (m₁ * Y ^ (2 / 3 : ℝ) * (L₀ ^ 2) ^ (1 / 3 : ℝ))) / Target) *
          E_tail ^ (1 / 3 : ℝ) := by ring
    _ ≤ C_F ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ) * k) *
          E_tail ^ (1 / 3 : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ C_F ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ))
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C_F ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) *
          k * E_tail ^ (1 / 3 : ℝ) := by ring

end AlmostAllL12
