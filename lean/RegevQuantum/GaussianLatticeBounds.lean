/-
  RegevQuantum/GaussianLatticeBounds.lean
  ====================================================================
  Pillar 2 of Paper #6:
  Discrete Gaussian Positivity, L^1 Markov Expectation Decoupling,
  Injective Binomial Small-Order Tail (Lemma 3.8), L^1 Geometric Tail
  (Proposition 3.14), and Banaszczyk Covering-Radius-to-λ_{d+r} Transfer.

    1. **1D Discrete Gaussian Sums (`gaussDual`, `gaussPrimal`):**
       - Elementary summability, strict positivity `0 < gaussDual s θ`,
         universal peak bound `gaussPrimal s θ ≤ gaussPrimal s 0`, and
         explicit off-zero decay `gaussDual s θ / s ≤ 3 * exp(-π (s / Ω₀)²)`
         for `1 / Ω₀ ≤ |θ| ≤ 1 / 2` (`2 ≤ Ω₀ ≤ s`).
    2. **Exact `L^1` Markov Expectation Decoupling (Worst-Case Fixed `x`):**
       - `expect_prod_eq_pow_expect`: exact `d`-fold independence factorization.
       - `l1_markov_decoupling_prob` & `l1_markov_decoupling_exists`: direct `L^1`
         Markov on nonnegative `G_{χ,s} > 0` with arbitrary worst-case fixed
         adjoined weights `0 ≤ w_x χ ≤ C_x` (zero Cauchy-Schwarz squaring!).
       - `sublattice_trivial_of_nontrivial_sum_lt_one`: exact coset/subgroup
         triviality deduction.
    3. **Exact Injective Binomial Small-Order Tail (Lemma 3.8):**
       - `injective_binomial_tail_le`: deterministic bound
         `≤ (w₀ + |U| * η)^k - w₀^k` for any injective character-evaluation map `Φ`.
    4. **Exact `L^1` Geometric Tail (Proposition 3.14):**
       - `l1_geom_tail_eq`: `∑' m, exp(-(1 - β)(m + m₀)) = exp(-(1-β)m₀)/(1 - exp(-(1-β)))`.
    5. **Banaszczyk Covering-Radius-to-`λ_{d+r}` Transfer:**
       - `covering_radius_to_span_top`: `∀ u, ∃ v ∈ L, ‖v - u‖ < R` implies
         `Submodule.span ℝ {v ∈ L | ‖v‖ < 2 * R} = ⊤` in `EuclideanSpace ℝ (Fin n)`.
       - `covering_radius_to_linIndep_short_vectors`: extracts `n` linearly
         independent vectors in `L` of Euclidean norm `< 2 * R` (and `< 2 * M * R`
         after scaling by `M_*`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators RealInnerProductSpace

namespace RegevQuantum

/-! ### 1. 1D Discrete Gaussian Sums: Summability, Strict Positivity & Off-Zero Decay -/

/-- Auxiliary summability of shifted integer Gaussians `k ↦ exp(-c * (k - θ)^2)` for `c > 0`. -/
theorem summable_int_exp_neg_sq {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    Summable (fun k : ℤ => Real.exp (-c * ((k : ℝ) - θ) ^ 2)) := by
  have hr_nn : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hgeom_nat : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one hr_nn hr_lt
  have hgeom_int : Summable (fun k : ℤ => (Real.exp (-c)) ^ k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hgeom_nat, by simpa using hgeom_nat⟩
  let M : ℕ := 2 * (Nat.ceil |θ| + 1)
  have hdom : ∀ k : ℤ, M ≤ k.natAbs →
      Real.exp (-c * ((k : ℝ) - θ) ^ 2) ≤ (Real.exp (-c)) ^ k.natAbs := by
    intro k hk
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hθ_le : |θ| ≤ (Nat.ceil |θ| : ℝ) := Nat.le_ceil |θ|
    have hk_ge : (2 * (Nat.ceil |θ| + 1) : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk
    have habs_k : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hdiff_ge : (k.natAbs : ℝ) - |θ| ≤ |(k : ℝ) - θ| := by
      have h1 := abs_sub_abs_le_abs_sub (k : ℝ) θ
      rw [habs_k] at h1
      exact h1
    have hhalf_ge : (k.natAbs : ℝ) / 2 ≤ |(k : ℝ) - θ| := by linarith
    have hge_one : 1 ≤ |(k : ℝ) - θ| := by linarith
    have hsq_ge : (k.natAbs : ℝ) ≤ ((k : ℝ) - θ) ^ 2 := by
      have hsq : |(k : ℝ) - θ| ^ 2 = ((k : ℝ) - θ) ^ 2 := sq_abs _
      rw [← hsq]
      nlinarith
    nlinarith
  -- Compare with `hgeom_int` outside the finite set `|k| < M`!
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hco : ∀ k : ℤ, k ∉ S →
      ‖Real.exp (-c * ((k : ℝ) - θ) ^ 2)‖ ≤ (Real.exp (-c)) ^ k.natAbs := by
    intro k hk
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply hdom
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk
    omega
  exact Summable.of_norm_bounded_eventually (g := fun k : ℤ => (Real.exp (-c)) ^ k.natAbs)
    hgeom_int (Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun k hk => by
      by_contra hnotS
      exact hk (hco k hnotS)))

/-- 1D Poisson-dual Discrete Gaussian weight `G_{χ, s}(b) = s ∑_{k ∈ ℤ} exp(-π s² (k - θ)²)`. -/
noncomputable def gaussDual (s θ : ℝ) : ℝ :=
  s * ∑' k : ℤ, Real.exp (-Real.pi * (s * ((k : ℝ) - θ)) ^ 2)

/-- 1D Primal Discrete Gaussian cosine sum `∑_{z ∈ ℤ} exp(-π z² / s²) cos(2π θ z)`. -/
noncomputable def gaussPrimal (s θ : ℝ) : ℝ :=
  ∑' z : ℤ, Real.exp (-Real.pi * (z : ℝ) ^ 2 / s ^ 2) * Real.cos (2 * Real.pi * θ * (z : ℝ))

/-- Summability of the dual Gaussian series for `s > 0`. -/
theorem summable_gaussDual_terms {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * (s * ((k : ℝ) - θ)) ^ 2)) := by
  have hrew : (fun k : ℤ => Real.exp (-Real.pi * (s * ((k : ℝ) - θ)) ^ 2)) =
      (fun k : ℤ => Real.exp (-(Real.pi * s ^ 2) * ((k : ℝ) - θ) ^ 2)) := by
    funext k; congr 1; ring
  rw [hrew]
  exact summable_int_exp_neg_sq (mul_pos Real.pi_pos (sq_pos_of_pos hs)) θ

/-- **Strict Positivity of the Discrete Gaussian Weight (`G_{χ, s}(b) > 0`):**
    The key property enabling direct `L^1` Markov decoupling without Cauchy-Schwarz squaring. -/
theorem gaussDual_pos {s : ℝ} (hs : 0 < s) (θ : ℝ) : 0 < gaussDual s θ := by
  unfold gaussDual
  apply mul_pos hs
  have hsum := summable_gaussDual_terms hs θ
  have hle : Real.exp (-Real.pi * (s * ((0 : ℤ) - θ)) ^ 2) ≤
      ∑' k : ℤ, Real.exp (-Real.pi * (s * ((k : ℝ) - θ)) ^ 2) :=
    hsum.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- **Universal Peak Bound (`G_{χ, s}(b) ≤ G_{1, s}(1)`):**
    Allows worst-case fixed adjoined elements `x_1, …, x_r` to be bounded uniformly by `G_0(s)^r`. -/
theorem gaussPrimal_le_zero {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    gaussPrimal s θ ≤ gaussPrimal s 0 := by
  unfold gaussPrimal
  have hsum0 : Summable (fun z : ℤ => Real.exp (-Real.pi * (z : ℝ) ^ 2 / s ^ 2)) := by
    have hrew : (fun z : ℤ => Real.exp (-Real.pi * (z : ℝ) ^ 2 / s ^ 2)) =
        (fun z : ℤ => Real.exp (-(Real.pi / s ^ 2) * ((z : ℝ) - 0) ^ 2)) := by
      funext z; congr 1; ring
    rw [hrew]
    exact summable_int_exp_neg_sq (div_pos Real.pi_pos (sq_pos_of_pos hs)) 0
  have hsum_θ : Summable (fun z : ℤ =>
      Real.exp (-Real.pi * (z : ℝ) ^ 2 / s ^ 2) * Real.cos (2 * Real.pi * θ * (z : ℝ))) := by
    refine Summable.of_norm_bounded hsum0 fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos : |Real.cos (2 * Real.pi * θ * (z : ℝ))| ≤ 1 := Real.abs_cos_le_one _
    nlinarith [Real.exp_pos (-Real.pi * (z : ℝ) ^ 2 / s ^ 2)]
  have hsum0' : Summable (fun z : ℤ =>
      Real.exp (-Real.pi * (z : ℝ) ^ 2 / s ^ 2) * Real.cos (2 * Real.pi * 0 * (z : ℝ))) := by
    simpa using hsum0
  refine hsum_θ.tsum_le_tsum (fun z => ?_) hsum0'
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
  have hcos : Real.cos (2 * Real.pi * θ * (z : ℝ)) ≤ 1 := Real.cos_le_one _
  nlinarith [Real.exp_pos (-Real.pi * (z : ℝ) ^ 2 / s ^ 2)]

/-- Evenness `gaussDual s (-θ) = gaussDual s θ`. -/
theorem gaussDual_neg (s θ : ℝ) : gaussDual s (-θ) = gaussDual s θ := by
  unfold gaussDual
  congr 1
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  congr 1
  funext k
  congr 1
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring

/-- Split a summable `ℤ`-indexed series into its nonnegative (`n : ℕ`) and strictly negative
    (`-(n + 1 : ℤ)`) parts. -/
private theorem tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-(n + 1 : ℤ))) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun k => match k with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun k => by cases k <;> rfl }
  have he : Summable (f ∘ e) := hf.comp_injective e.injective
  rw [← e.tsum_eq f]
  have h1 : Summable (fun n : ℕ => f (e (Sum.inl n))) := he.comp_injective Sum.inl_injective
  have h2 : Summable (fun n : ℕ => f (e (Sum.inr n))) := he.comp_injective Sum.inr_injective
  rw [h1.tsum_sum h2]
  rfl

/-- **Explicit Small-Order Gaussian Decay (`G_{χ, s}(b)/s ≤ 3 exp(-π (s / Ω₀)²)`):**
    Whenever `2 ≤ Ω₀ ≤ s` and `1 / Ω₀ ≤ |θ| ≤ 1 / 2`, the normalized dual Gaussian
    weight decays as `≤ 3 * exp(-π (s / Ω₀)²)`. -/
theorem gaussDual_off_zero_le {s Ω₀ θ : ℝ} (hΩ : 2 ≤ Ω₀) (hsΩ : Ω₀ ≤ s)
    (hlo : 1 / Ω₀ ≤ |θ|) (hhi : |θ| ≤ 1 / 2) :
    gaussDual s θ / s ≤ 3 * Real.exp (-Real.pi * (s / Ω₀) ^ 2) := by
  have hs : 0 < s := by linarith
  have hΩ_pos : 0 < Ω₀ := by linarith
  -- By evenness, reduce to `0 ≤ θ`.
  wlog hθ0 : 0 ≤ θ generalizing θ
  · have hneg := this (θ := -θ) (by simpa using hlo) (by simpa using hhi) (by linarith)
    simpa [gaussDual_neg] using hneg
  rw [abs_of_nonneg hθ0] at hlo hhi
  unfold gaussDual
  rw [mul_div_cancel_left₀ _ hs.ne']
  set E : ℝ := Real.exp (-Real.pi * (s / Ω₀) ^ 2)
  set r : ℝ := Real.exp (-Real.pi * s ^ 2)
  have hE_pos : 0 < E := Real.exp_pos _
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 / 4 := by
    have h4 : (2 : ℝ) ≤ s := by linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have harg : -Real.pi * s ^ 2 ≤ -2 := by nlinarith
    have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    exact (Real.exp_le_exp.mpr harg).trans hexp2
  have hsum := summable_gaussDual_terms hs θ
  rw [tsum_int_split hsum]
  have hsum_pos_nat : Summable (fun n : ℕ => Real.exp (-Real.pi * (s * ((n : ℝ) - θ)) ^ 2)) :=
    hsum.comp_injective Nat.cast_injective
  have hsum_neg_nat : Summable (fun n : ℕ => Real.exp (-Real.pi * (s * (((-(n + 1 : ℤ) : ℤ) : ℝ) - θ)) ^ 2)) :=
    hsum.comp_injective (fun a b h => by omega)
  have hgeom : Summable (fun n : ℕ => E * r ^ n) :=
    (summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left E
  have hpos_split :
      ∑' n : ℕ, Real.exp (-Real.pi * (s * ((n : ℝ) - θ)) ^ 2) ≤ E + ∑' n : ℕ, E * r ^ n := by
    rw [hsum_pos_nat.tsum_eq_zero_add]
    have h0 : Real.exp (-Real.pi * (s * ((0 : ℕ) - θ)) ^ 2) ≤ E := by
      apply Real.exp_le_exp.mpr
      have hsq : (s / Ω₀) ^ 2 ≤ (s * ((0 : ℕ) - θ)) ^ 2 := by
        have h1 : s / Ω₀ ≤ s * θ := by
          rw [div_eq_mul_inv]
          have hlo' : Ω₀⁻¹ ≤ θ := by simpa [one_div] using hlo
          nlinarith
        nlinarith [div_pos hs hΩ_pos]
      nlinarith [Real.pi_pos]
    have htail :
        ∑' n : ℕ, Real.exp (-Real.pi * (s * (((n + 1 : ℕ) : ℝ) - θ)) ^ 2) ≤ ∑' n : ℕ, E * r ^ n := by
      refine (hsum_pos_nat.comp_injective Nat.succ_injective).tsum_le_tsum (fun n => ?_) hgeom
      rw [show E * r ^ n = Real.exp (-Real.pi * (s / Ω₀) ^ 2 + (n : ℝ) * (-Real.pi * s ^ 2)) by
        rw [Real.exp_add, Real.exp_natCast_mul]]
      apply Real.exp_le_exp.mpr
      have h1 : (1 / Ω₀) ^ 2 + (n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) - θ) ^ 2 := by
        have hinv : 1 / Ω₀ ≤ 1 / 2 := by
          rw [one_div_le_one_div hΩ_pos (by norm_num)]
          exact hΩ
        have hinv_pos : 0 < 1 / Ω₀ := div_pos zero_lt_one hΩ_pos
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast
        nlinarith [sq_nonneg (n : ℝ), sq_nonneg (1 / 2 - θ)]
      have h2 : (s / Ω₀) ^ 2 + (n : ℝ) * s ^ 2 ≤ (s * (((n + 1 : ℕ) : ℝ) - θ)) ^ 2 := by
        have : (s / Ω₀) ^ 2 + (n : ℝ) * s ^ 2 = s ^ 2 * ((1 / Ω₀) ^ 2 + (n : ℝ)) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      nlinarith [Real.pi_pos]
    linarith
  have hneg_bound :
      ∑' n : ℕ, Real.exp (-Real.pi * (s * (((-(n + 1 : ℤ) : ℤ) : ℝ) - θ)) ^ 2) ≤
        ∑' n : ℕ, (E * r ^ (n + 1)) := by
    have hgeom_shift : Summable (fun n : ℕ => E * r ^ (n + 1)) :=
      hgeom.comp_injective Nat.succ_injective
    refine hsum_neg_nat.tsum_le_tsum (fun n => ?_) hgeom_shift
    rw [show E * r ^ (n + 1) =
        Real.exp (-Real.pi * (s / Ω₀) ^ 2 + ((n + 1 : ℕ) : ℝ) * (-Real.pi * s ^ 2)) by
      rw [Real.exp_add, Real.exp_natCast_mul]]
    apply Real.exp_le_exp.mpr
    have h1 : (1 / Ω₀) ^ 2 + ((n + 1 : ℕ) : ℝ) ≤ (((-(n + 1 : ℤ) : ℤ) : ℝ) - θ) ^ 2 := by
      have hinv_pos : 0 < 1 / Ω₀ := div_pos zero_lt_one hΩ_pos
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      nlinarith [sq_nonneg (n : ℝ), sq_nonneg θ]
    have h2 : (s / Ω₀) ^ 2 + ((n + 1 : ℕ) : ℝ) * s ^ 2 ≤
        (s * (((-(n + 1 : ℤ) : ℤ) : ℝ) - θ)) ^ 2 := by
      have : (s / Ω₀) ^ 2 + ((n + 1 : ℕ) : ℝ) * s ^ 2 =
          s ^ 2 * ((1 / Ω₀) ^ 2 + ((n + 1 : ℕ) : ℝ)) := by ring
      rw [this, mul_pow]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
    nlinarith [Real.pi_pos]
  have hgeom_val : ∑' n : ℕ, E * r ^ n = E / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith), div_eq_mul_inv]
  have hgeom_shift_val : ∑' n : ℕ, E * r ^ (n + 1) = E * r / (1 - r) := by
    have hrew : (fun n : ℕ => E * r ^ (n + 1)) = (fun n : ℕ => (E * r) * r ^ n) := by
      funext n; rw [pow_succ']; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith), div_eq_mul_inv]
  have hneg_tsum :
      ∑' n : ℕ, Real.exp (-Real.pi * (s * (((-(n + 1 : ℤ) : ℤ) : ℝ) - θ)) ^ 2) ≤ E * r / (1 - r) :=
    hneg_bound.trans_eq hgeom_shift_val
  have htot : E + E / (1 - r) + E * r / (1 - r) ≤ 3 * E := by
    have h1mr : 3 / 4 ≤ 1 - r := by linarith
    have h1mr_pos : 0 < 1 - r := by linarith
    have hfrac : (1 + r) / (1 - r) ≤ 2 := by
      rw [div_le_iff₀ h1mr_pos]
      linarith
    have hcomb : E + E / (1 - r) + E * r / (1 - r) = E * (1 + (1 + r) / (1 - r)) := by
      field_simp [h1mr_pos.ne']; ring
    rw [hcomb]
    nlinarith
  have hpos_tsum : ∑' n : ℕ, Real.exp (-Real.pi * (s * (((n : ℤ) : ℝ) - θ)) ^ 2) ≤ E + E / (1 - r) := by
    simpa [Int.cast_natCast] using hpos_split.trans_eq (by rw [hgeom_val])
  linarith

/-! ### 2. Exact `L^1` Markov Expectation Decoupling (Worst-Case Fixed Adjoined `x`) -/

/-- Exact `d`-fold independence factorization of product expectations over `Fin d → P`. -/
theorem expect_prod_eq_pow_expect {α : Type*} (P : Finset α) (d : ℕ) (f : α → ℝ) :
    (∑ b : Fin d → P, ∏ i : Fin d, f (b i)) / (P.card : ℝ) ^ d =
      ((∑ p ∈ P, f p) / (P.card : ℝ)) ^ d := by
  rw [div_pow]
  congr 1
  have h1 : (∑ p ∈ P, f p) = ∑ p : P, f p := (Finset.sum_coe_sort P f).symm
  rw [h1, Fintype.sum_pow]

/-- **Exact `L^1` Markov Expectation Decoupling (Worst-Case Fixed `x`, Zero Squaring):**
    For nonnegative coordinate factors `g χ p ≥ 0` and arbitrary worst-case fixed adjoined
    weights `0 ≤ w_x χ ≤ C_x`, if the `L^1` expected sum satisfies
      `∑ χ ∈ S, C_x * (E_{p ∈ P}[g χ p])^d < δ * τ`,
    then the failure fraction over `b ∈ P^d` is strictly `< δ`. -/
theorem l1_markov_decoupling_prob {α ι : Type*} (P : Finset α) (hP : P.Nonempty)
    (d : ℕ) (S : Finset ι) (g : ι → α → ℝ) (hg : ∀ χ ∈ S, ∀ p ∈ P, 0 ≤ g χ p)
    (w_x : ι → ℝ) {C_x τ δ : ℝ}
    (hwx : ∀ χ ∈ S, 0 ≤ w_x χ ∧ w_x χ ≤ C_x)
    (hτ : 0 < τ)
    (hexp : ∑ χ ∈ S, C_x * ((∑ p ∈ P, g χ p) / (P.card : ℝ)) ^ d < δ * τ) :
    let bad := (Finset.univ : Finset (Fin d → P)).filter
      fun b => τ ≤ ∑ χ ∈ S, w_x χ * ∏ i : Fin d, g χ (b i)
    (bad.card : ℝ) / (P.card : ℝ) ^ d < δ := by
  intro bad
  have hPd_pos : (0 : ℝ) < (P.card : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hP.card_pos) d
  have hsum_le :
      (bad.card : ℝ) * τ ≤ ∑ b : Fin d → P, ∑ χ ∈ S, w_x χ * ∏ i : Fin d, g χ (b i) := by
    calc
      (bad.card : ℝ) * τ = ∑ _b ∈ bad, τ := by simp
      _ ≤ ∑ b ∈ bad, ∑ χ ∈ S, w_x χ * ∏ i : Fin d, g χ (b i) := by
          refine Finset.sum_le_sum fun b hb => ?_
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact hb
      _ ≤ ∑ b : Fin d → P, ∑ χ ∈ S, w_x χ * ∏ i : Fin d, g χ (b i) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun b => Finset.sum_nonneg fun χ hχ => ?_
          exact mul_nonneg (hwx χ hχ).1 (Finset.prod_nonneg fun i _ => hg χ hχ (b i) (b i).2)
  have hswap :
      (∑ b : Fin d → P, ∑ χ ∈ S, w_x χ * ∏ i : Fin d, g χ (b i)) / (P.card : ℝ) ^ d ≤
      ∑ χ ∈ S, C_x * ((∑ p ∈ P, g χ p) / (P.card : ℝ)) ^ d := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_le_sum fun χ hχ => ?_
    rw [← Finset.mul_sum, mul_div_assoc, expect_prod_eq_pow_expect]
    have hpow_nn : 0 ≤ ((∑ p ∈ P, g χ p) / (P.card : ℝ)) ^ d := by
      refine pow_nonneg (div_nonneg (Finset.sum_nonneg fun p hp => hg χ hχ p hp) (Nat.cast_nonneg _)) d
    exact mul_le_mul_of_nonneg_right (hwx χ hχ).2 hpow_nn
  have hdiv_le : ((bad.card : ℝ) / (P.card : ℝ) ^ d) * τ ≤
      ∑ χ ∈ S, C_x * ((∑ p ∈ P, g χ p) / (P.card : ℝ)) ^ d := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hsum_le hPd_pos.le).trans hswap
  have hstrict : ((bad.card : ℝ) / (P.card : ℝ) ^ d) * τ < δ * τ :=
    lt_of_le_of_lt hdiv_le hexp
  exact lt_of_mul_lt_mul_right hstrict hτ.le

/-- Existence corollary of `l1_markov_decoupling_prob` whenever `δ ≤ 1`. -/
theorem l1_markov_decoupling_exists {α ι : Type*} (P : Finset α) (hP : P.Nonempty)
    (d : ℕ) (S : Finset ι) (g : ι → α → ℝ) (hg : ∀ χ ∈ S, ∀ p ∈ P, 0 ≤ g χ p)
    (w_x : ι → ℝ) {C_x τ δ : ℝ}
    (hwx : ∀ χ ∈ S, 0 ≤ w_x χ ∧ w_x χ ≤ C_x)
    (hτ : 0 < τ) (hδ : δ ≤ 1)
    (hexp : ∑ χ ∈ S, C_x * ((∑ p ∈ P, g χ p) / (P.card : ℝ)) ^ d < δ * τ) :
    ∃ b : Fin d → P, ∑ χ ∈ S, w_x χ * ∏ i : Fin d, g χ (b i) < τ := by
  classical
  have hprob := l1_markov_decoupling_prob P hP d S g hg w_x hwx hτ hexp
  have hPd_pos : (0 : ℝ) < (P.card : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hP.card_pos) d
  set bad := (Finset.univ : Finset (Fin d → P)).filter
    fun b => τ ≤ ∑ χ ∈ S, w_x χ * ∏ i : Fin d, g χ (b i)
  have hlt1 : (bad.card : ℝ) < (P.card : ℝ) ^ d := by
    have : (bad.card : ℝ) / (P.card : ℝ) ^ d < 1 := lt_of_lt_of_le hprob hδ
    exact (div_lt_one hPd_pos).mp this
  have hcard_lt : bad.card < (Finset.univ : Finset (Fin d → P)).card := by
    have hcard_univ : ((Finset.univ : Finset (Fin d → P)).card : ℝ) = (P.card : ℝ) ^ d := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      simp
    exact_mod_cast (hcard_univ ▸ hlt1)
  have hne : (Finset.univ \ bad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin d → P)) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
    exact not_le_of_gt hcard_lt (Finset.card_le_card hsub)
  obtain ⟨b, hb⟩ := hne
  simp only [bad, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le] at hb
  exact ⟨b, hb⟩

/-- **Exact Coset-Triviality Deduction:**
    If nonnegative weights `T χ ≥ 0` satisfy `1 ≤ T χ` on `H_perp ⊆ G_hat` (`e ∈ H_perp`)
    and `∑ χ ∈ G_hat.erase e, T χ < 1`, then `H_perp = {e}`. -/
theorem sublattice_trivial_of_nontrivial_sum_lt_one {ι : Type*} [DecidableEq ι]
    (G_hat H_perp : Finset ι) (e : ι) (hsub : H_perp ⊆ G_hat) (he : e ∈ H_perp)
    (T : ι → ℝ) (hT_nn : ∀ χ ∈ G_hat, 0 ≤ T χ) (hT_H : ∀ χ ∈ H_perp, 1 ≤ T χ)
    (hsum : ∑ χ ∈ G_hat.erase e, T χ < 1) :
    H_perp = {e} := by
  ext χ
  simp only [Finset.mem_singleton]
  constructor
  · intro hχ
    by_contra hne
    have hmem : χ ∈ G_hat.erase e := Finset.mem_erase.mpr ⟨hne, hsub hχ⟩
    have hle : T χ ≤ ∑ ψ ∈ G_hat.erase e, T ψ :=
      Finset.single_le_sum (fun ψ hψ => hT_nn ψ (Finset.mem_of_mem_erase hψ)) hmem
    linarith [hT_H χ hχ]
  · rintro rfl; exact he

/-! ### 3. Exact Injective Binomial Small-Order Tail (Lemma 3.8) -/

/-- **Exact Deterministic Injective Binomial Small-Order Tail (Lemma 3.8):**
    For any finite set `S_small` mapped injectively by `Φ : ι → (Fin k → Option β)`
    into tuples with non-`none` entries inside `U : Finset β` and never hitting the
    all-`none` tuple, with nonnegative weights `w none = w₀` and `w (some b) ≤ η` (`b ∈ U`):
      `∑ χ ∈ S_small, ∏ i : Fin k, w (Φ χ i) ≤ (w₀ + |U| * η)^k - w₀^k`. -/
theorem injective_binomial_tail_le {ι β : Type*} [DecidableEq β]
    (S_small : Finset ι) (U : Finset β) (k : ℕ)
    (Φ : ι → Fin k → Option β)
    (hΦ_inj : Set.InjOn Φ S_small)
    (hΦ_mem : ∀ χ ∈ S_small, ∀ i : Fin k, ∀ b : β, Φ χ i = some b → b ∈ U)
    (hΦ_ne : ∀ χ ∈ S_small, ∃ i : Fin k, Φ χ i ≠ none)
    (w : Option β → ℝ) {w₀ η : ℝ} (hw₀ : 0 ≤ w₀) (hη : 0 ≤ η)
    (hwnone : w none = w₀)
    (hwsome : ∀ b ∈ U, 0 ≤ w (some b) ∧ w (some b) ≤ η) :
    ∑ χ ∈ S_small, ∏ i : Fin k, w (Φ χ i) ≤ (w₀ + (U.card : ℝ) * η) ^ k - w₀ ^ k := by
  classical
  -- Lift `Φ` to `Φ' : ι → (Fin k → Option U)` on `S_small` and bound each term by `w_ub`.
  let w_ub : Option U → ℝ := fun o => match o with | none => w₀ | some _ => η
  have hw_ub_nn : ∀ o : Option U, 0 ≤ w_ub o := by
    intro o; cases o <;> simp [w_ub, hw₀, hη]
  let liftOpt (b : Option β) : Option U :=
    match b with
    | none => none
    | some x => if hx : x ∈ U then some ⟨x, hx⟩ else none
  let Φ' : ι → Fin k → Option U := fun χ i => liftOpt (Φ χ i)
  have hΦ'_inj : Set.InjOn Φ' S_small := by
    intro χ₁ h₁ χ₂ h₂ heq
    apply hΦ_inj h₁ h₂
    funext i
    have hi := congrFun heq i
    dsimp only [Φ', liftOpt] at hi
    cases h1 : Φ χ₁ i with
    | none =>
      cases h2 : Φ χ₂ i with
      | none => rfl
      | some b₂ =>
        have hb₂ := hΦ_mem χ₂ h₂ i b₂ h2
        simp [h1, h2, hb₂] at hi
    | some b₁ =>
      have hb₁ := hΦ_mem χ₁ h₁ i b₁ h1
      cases h2 : Φ χ₂ i with
      | none => simp [h1, h2, hb₁] at hi
      | some b₂ =>
        have hb₂ := hΦ_mem χ₂ h₂ i b₂ h2
        simp [h1, h2, hb₁, hb₂] at hi
        rw [hi]
  let allNone : Fin k → Option U := fun _ => none
  have hΦ'_ne_allNone : ∀ χ ∈ S_small, Φ' χ ≠ allNone := by
    intro χ hχ heq
    obtain ⟨i, hi⟩ := hΦ_ne χ hχ
    have hhi := congrFun heq i
    cases h1 : Φ χ i with
    | none => exact hi h1
    | some b =>
      have hb := hΦ_mem χ hχ i b h1
      simp [Φ', liftOpt, allNone, h1, hb] at hhi
  have hterm_le : ∀ χ ∈ S_small, ∏ i : Fin k, w (Φ χ i) ≤ ∏ i : Fin k, w_ub (Φ' χ i) := by
    intro χ hχ
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · cases h1 : Φ χ i with
      | none => rw [hwnone]; exact hw₀
      | some b => exact (hwsome b (hΦ_mem χ hχ i b h1)).1
    · dsimp only [Φ', liftOpt]
      cases h1 : Φ χ i with
      | none => simp [w_ub, hwnone]
      | some b =>
        have hb := hΦ_mem χ hχ i b h1
        simp [w_ub, hb, (hwsome b hb).2]
  have hsum_le_img :
      ∑ χ ∈ S_small, ∏ i : Fin k, w (Φ χ i) ≤
      ∑ f ∈ S_small.image Φ', ∏ i : Fin k, w_ub (f i) := by
    calc
      ∑ χ ∈ S_small, ∏ i : Fin k, w (Φ χ i)
          ≤ ∑ χ ∈ S_small, ∏ i : Fin k, w_ub (Φ' χ i) := Finset.sum_le_sum hterm_le
      _ = ∑ f ∈ S_small.image Φ', ∏ i : Fin k, w_ub (f i) :=
          (Finset.sum_image (f := fun f : Fin k → Option U => ∏ i : Fin k, w_ub (f i))
            (fun a ha b hb h => hΦ'_inj ha hb h)).symm
  have himg_sub : S_small.image Φ' ⊆ (Finset.univ : Finset (Fin k → Option U)).erase allNone := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨χ, hχ, rfl⟩
    exact Finset.mem_erase.mpr ⟨hΦ'_ne_allNone χ hχ, Finset.mem_univ _⟩
  have hsum_erase :
      ∑ f ∈ (Finset.univ : Finset (Fin k → Option U)).erase allNone, ∏ i : Fin k, w_ub (f i) =
      (w₀ + (U.card : ℝ) * η) ^ k - w₀ ^ k := by
    have hall : (∑ f : Fin k → Option U, ∏ i : Fin k, w_ub (f i)) =
        (w₀ + (U.card : ℝ) * η) ^ k := by
      rw [← Fintype.sum_pow]
      congr 1
      rw [Fintype.sum_option]
      simp [w_ub]
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin k → Option U)))
      (f := fun f => ∏ i : Fin k, w_ub (f i)) (a := allNone) (Finset.mem_univ _)
    have hallNone_val : (∏ i : Fin k, w_ub (allNone i)) = w₀ ^ k := by
      simp [allNone, w_ub]
    linarith
  calc
    ∑ χ ∈ S_small, ∏ i : Fin k, w (Φ χ i)
        ≤ ∑ f ∈ S_small.image Φ', ∏ i : Fin k, w_ub (f i) := hsum_le_img
    _ ≤ ∑ f ∈ (Finset.univ : Finset (Fin k → Option U)).erase allNone, ∏ i : Fin k, w_ub (f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun f _ _ =>
          Finset.prod_nonneg fun i _ => hw_ub_nn (f i))
    _ = (w₀ + (U.card : ℝ) * η) ^ k - w₀ ^ k := hsum_erase

/-! ### 4. Exact `L^1` Geometric Tail (Proposition 3.14) -/

/-- **Exact `L^1` Geometric Tail (Proposition 3.14):**
    For any `β < 1` and `m₀ : ℕ`,
      `∑' m : ℕ, exp(-(1 - β)(m + m₀)) = exp(-(1 - β) m₀) / (1 - exp(-(1 - β)))`. -/
theorem l1_geom_tail_eq {β : ℝ} (hβ : β < 1) (m₀ : ℕ) :
    ∑' m : ℕ, Real.exp (-(1 - β) * ((m + m₀ : ℕ) : ℝ)) =
      Real.exp (-(1 - β) * (m₀ : ℝ)) / (1 - Real.exp (-(1 - β))) := by
  have hr_pos : 0 < Real.exp (-(1 - β)) := Real.exp_pos _
  have hr_lt : Real.exp (-(1 - β)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hrew : (fun m : ℕ => Real.exp (-(1 - β) * ((m + m₀ : ℕ) : ℝ))) =
      (fun m : ℕ => Real.exp (-(1 - β) * (m₀ : ℝ)) * (Real.exp (-(1 - β))) ^ m) := by
    funext m
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, div_eq_mul_inv]

/-! ### 5. Banaszczyk Covering-Radius-to-`λ_{d+r}` Transfer (Zero Discreteness Needed!) -/

/-- **Banaszczyk Covering-Radius-to-`λ_n` Transfer:**
    In `EuclideanSpace ℝ (Fin n)`, if every point `u` lies within strict distance `< R`
    of a set `L` (in particular, `μ(L) < R`, e.g. `R = √(d+r) · s` from Banaszczyk Lemma 1.5),
    then `{v ∈ L | ‖v‖ < 2 * R}` spans the entire space `ℝ^n` (`λ_n(L) < 2 * R`). -/
theorem covering_radius_to_span_top {n : ℕ} (L : Set (EuclideanSpace ℝ (Fin n)))
    {R : ℝ} (hR : 0 < R)
    (hcov : ∀ u : EuclideanSpace ℝ (Fin n), ∃ v ∈ L, ‖v - u‖ < R) :
    Submodule.span ℝ {v ∈ L | ‖v‖ < 2 * R} = ⊤ := by
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {v ∈ L | ‖v‖ < 2 * R}
  by_contra hne
  have horth_ne : Vᗮ ≠ ⊥ := by
    intro hbot
    exact hne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨w, hwV, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let e : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have he_orth : e ∈ Vᗮ := Submodule.smul_mem Vᗮ ‖w‖⁻¹ hwV
  have he_norm : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ hwnorm_pos.ne']
  let u : EuclideanSpace ℝ (Fin n) := R • e
  have hu_orth : u ∈ Vᗮ := Submodule.smul_mem Vᗮ R he_orth
  have hu_norm : ‖u‖ = R := by
    simp [u, norm_smul, abs_of_pos hR, he_norm]
  obtain ⟨v, hvL, hv_dist⟩ := hcov u
  have hv_norm : ‖v‖ < 2 * R := by
    have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      simpa [sub_add_cancel] using norm_add_le (v - u) u
    linarith
  have hvV : v ∈ V := Submodule.subset_span ⟨hvL, hv_norm⟩
  have hinner : ⟪v, u⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hvV hu_orth
  have hpyth : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, hinner]
    ring
  have hlt_sq : ‖v - u‖ ^ 2 < R ^ 2 := by
    nlinarith [norm_nonneg (v - u)]
  rw [hpyth, hu_norm] at hlt_sq
  nlinarith [sq_nonneg ‖v‖]

/-- **Short Linearly Independent Basis Extraction + `M_*`-Scaling:**
    Under the same covering-radius hypothesis `∀ u, ∃ v ∈ L, ‖v - u‖ < R` and any
    scaling factor `M > 0`, there exist `n` linearly independent vectors `w : Fin n → ℝ^n`
    of the form `M • v_i` (`v_i ∈ L`) with `‖w i‖ < 2 * M * R` for all `i : Fin n`. -/
theorem covering_radius_to_linIndep_short_vectors {n : ℕ}
    (L : Set (EuclideanSpace ℝ (Fin n)))
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hcov : ∀ u : EuclideanSpace ℝ (Fin n), ∃ v ∈ L, ‖v - u‖ < R) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin n),
      LinearIndependent ℝ (fun i => M • v i) ∧
      (∀ i : Fin n, v i ∈ L ∧ ‖M • v i‖ < 2 * M * R) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun i => Fin.elim0 i, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  · have hspan : Submodule.span ℝ {v ∈ L | ‖v‖ < 2 * R} = ⊤ :=
      covering_radius_to_span_top L hR hcov
    have hbasis_exists := exists_linearIndependent ℝ {v ∈ L | ‖v‖ < 2 * R}
    rcases hbasis_exists with ⟨s, hs_sub, hs_span, hs_li⟩
    rw [hspan] at hs_span
    let b := Module.Basis.mk hs_li (by rw [Subtype.range_coe]; exact le_of_eq hs_span.symm)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    have hfr := Module.finrank_eq_nat_card_basis b
    have hcard : Nat.card s = n := by
      simpa [hfin] using hfr.symm
    have hfin_s : Finite s := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype s := Fintype.ofFinite s
    have hcard' : Fintype.card s = n := by rwa [← Nat.card_eq_fintype_card]
    let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard').symm
    let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => (e i : EuclideanSpace ℝ (Fin n))
    have hv_li : LinearIndependent ℝ v := hs_li.comp e e.injective
    have hMv_li : LinearIndependent ℝ (fun i => M • v i) := by
      have hscale : (fun i => M • v i) = (fun x => M • x) ∘ v := rfl
      rw [hscale]
      exact hv_li.map' (LinearMap.lsmul ℝ _ M) (by
        rw [LinearMap.ker_eq_bot]
        intro x y hxy
        exact smul_right_injective _ hM.ne' hxy)
    refine ⟨v, hMv_li, fun i => ?_⟩
    have hmem : v i ∈ {x ∈ L | ‖x‖ < 2 * R} := hs_sub (e i).2
    refine ⟨hmem.1, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hM.le]
    nlinarith [hmem.2]

end RegevQuantum
