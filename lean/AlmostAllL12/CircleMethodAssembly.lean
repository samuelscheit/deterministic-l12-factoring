/-
  AlmostAllL12/CircleMethodAssembly.lean
  ======================================
  Analytic Three-Zone Circle Method assembly connecting `PublishedInputs` to
  Events E_1..E_5 and `end_to_end_semiprime_splitting`:

    1. Exact orthogonality of `e(k · θ) = exp(2πi k θ)` on `[0, 1]` and
       Parseval's identity for arbitrary finite trigonometric polynomials and
       smooth exponential sums `smoothExpSum x y a θ`.
    2. Three-Zone integral splitting on `[0, 1]`.
    3. Zone-2 `L^(3/2) · L^3` integral Hölder inequality directly invoking
       `PublishedInputs.harperL3` and composing with `zone2_holder_exact_cancellation`.
    4. Zone-3 minor-arc Parseval bound using `parseval_smoothExpSum`.
    5. Events E_1..E_5 Markov union bound and `[X, 2X] → S₂(X)` density transfer.
    6. Master theorem `almost_all_semiprime_splitting_from_published_inputs`:
       composes `PublishedInputs.gaussRedei.hredei_split`, the exceptional-set bound,
       and `end_to_end_semiprime_splitting` to certify deterministic nontrivial
       semiprime splitting `1 < d < p * q ∧ d ∣ p * q` for all `N ∈ S₂(X)` outside
       an exceptional set of relative density `≤ K · (ln X)^(-A)`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AlmostAllL12.PublishedInputs
import AlmostAllL12.CRTAndGauss
import AlmostAllL12.EndToEndSplitting

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace AlmostAllL12

-- =============================================================================
-- 1. Orthogonality of `e(k θ)` on `[0, 1]` and Exact Parseval Identity
-- =============================================================================

/-- **Orthogonality of additive characters on `[0, 1]`:**
    `∫ θ in 0..1, e(k · θ) = 1` if `k = 0`, and `0` for every nonzero `k : ℤ`. -/
theorem integral_eAdd_int_mul (k : ℤ) :
    (∫ θ in (0 : ℝ)..1, eAdd ((k : ℝ) * θ)) = if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eAdd]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, or_self, false_or]
      exact hk
    have hfun : (fun θ : ℝ => eAdd ((k : ℝ) * θ)) = (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) := by
      funext θ
      unfold eAdd
      congr 1
      simp only [c, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring
    rw [hfun, integral_exp_mul_complex hc_ne]
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      simp only [c, Complex.ofReal_one, mul_one]
      have harg : 2 * ↑Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [h1, h0, sub_self, zero_div]

/-- Continuity of `θ ↦ eAdd (r * θ)` on `ℝ`. -/
lemma continuous_eAdd_mul (r : ℝ) : Continuous (fun θ : ℝ => eAdd (r * θ)) := by
  unfold eAdd
  fun_prop

/-- **Exact Parseval Identity on `[0, 1]` for any finite trigonometric polynomial:**
    `∫ θ in 0..1, ‖∑ n ∈ S, c n * e(n · θ)‖² = ∑ n ∈ S, ‖c n‖²`. -/
theorem parseval_trig_poly (S : Finset ℤ) (c : ℤ → ℂ) :
    (∫ θ in (0 : ℝ)..1, ‖∑ n ∈ S, c n * eAdd ((n : ℝ) * θ)‖ ^ 2) =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hconj_e : ∀ x : ℝ, conj (eAdd x) = eAdd (-x) := fun x => by
    unfold eAdd
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  -- Expand ‖F(θ)‖² as the real part of ∑_{n,m} c n * conj(c m) * e((n - m) θ)
  have hexpand : ∀ θ : ℝ,
      ‖∑ n ∈ S, c n * eAdd ((n : ℝ) * θ)‖ ^ 2 =
        (∑ n ∈ S, ∑ m ∈ S, c n * conj (c m) * eAdd (((n - m : ℤ) : ℝ) * θ)).re := by
    intro θ
    set F : ℂ := ∑ n ∈ S, c n * eAdd ((n : ℝ) * θ)
    have hnorm : ‖F‖ ^ 2 = (F * conj F).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [hnorm]
    apply congrArg Complex.re
    dsimp only [F]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hconj_e]
    have hexp_sub : eAdd ((n : ℝ) * θ) * eAdd (-((m : ℝ) * θ)) =
        eAdd (((n - m : ℤ) : ℝ) * θ) := by
      rw [← eAdd_add]
      congr 1
      push_cast
      ring
    calc c n * eAdd ((n : ℝ) * θ) * (conj (c m) * eAdd (-((m : ℝ) * θ)))
        = c n * conj (c m) * (eAdd ((n : ℝ) * θ) * eAdd (-((m : ℝ) * θ))) := by ring
      _ = c n * conj (c m) * eAdd (((n - m : ℤ) : ℝ) * θ) := by rw [hexp_sub]
  simp_rw [hexpand]
  have hint_sum_int : ∀ (T : Finset ℤ) (F : ℤ → ℝ → ℂ),
      (∀ i ∈ T, IntervalIntegrable (F i) volume 0 1) →
      IntervalIntegrable (fun θ => ∑ i ∈ T, F i θ) volume 0 1 := by
    intro T F hF
    induction T using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      simp_rw [Finset.sum_cons]
      exact (hF x (Finset.mem_cons_self _ _)).add
        (ih fun i hi => hF i (Finset.mem_cons_of_mem hi))
  have hint_sum : ∀ (T : Finset ℤ) (F : ℤ → ℝ → ℂ),
      (∀ i ∈ T, IntervalIntegrable (F i) volume 0 1) →
      (∫ θ in (0 : ℝ)..1, ∑ i ∈ T, F i θ) = ∑ i ∈ T, ∫ θ in (0 : ℝ)..1, F i θ := by
    intro T F hF
    induction T using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      simp_rw [Finset.sum_cons]
      have hx_int : IntervalIntegrable (F x) volume 0 1 := hF x (Finset.mem_cons_self _ _)
      have hs_int : IntervalIntegrable (fun θ => ∑ i ∈ s, F i θ) volume 0 1 :=
        hint_sum_int s F fun i hi => hF i (Finset.mem_cons_of_mem hi)
      rw [intervalIntegral.integral_add hx_int hs_int,
        ih fun i hi => hF i (Finset.mem_cons_of_mem hi)]
  have hint_term : ∀ n ∈ S, ∀ m ∈ S,
      IntervalIntegrable (fun θ : ℝ => c n * conj (c m) * eAdd (((n - m : ℤ) : ℝ) * θ))
        volume 0 1 := fun n _ m _ =>
    (continuous_const.mul (continuous_eAdd_mul _)).intervalIntegrable 0 1
  have hint_inner : ∀ n ∈ S,
      IntervalIntegrable (fun θ : ℝ => ∑ m ∈ S, c n * conj (c m) * eAdd (((n - m : ℤ) : ℝ) * θ))
        volume 0 1 := fun n hn =>
    hint_sum_int S _ fun m hm => hint_term n hn m hm
  have hint_total :
      IntervalIntegrable
        (fun θ : ℝ => ∑ n ∈ S, ∑ m ∈ S, c n * conj (c m) * eAdd (((n - m : ℤ) : ℝ) * θ))
        volume 0 1 :=
    hint_sum_int S _ fun n hn => hint_inner n hn
  -- Pull Complex.re outside the integral via Complex.reCLM
  have hre_int :
      (∫ θ in (0 : ℝ)..1,
        (∑ n ∈ S, ∑ m ∈ S, c n * conj (c m) * eAdd (((n - m : ℤ) : ℝ) * θ)).re) =
      (∫ θ in (0 : ℝ)..1,
        ∑ n ∈ S, ∑ m ∈ S, c n * conj (c m) * eAdd (((n - m : ℤ) : ℝ) * θ)).re := by
    simpa [Complex.reCLM_apply] using
      (Complex.reCLM.intervalIntegral_comp_comm hint_total)
  rw [hre_int]
  -- Evaluate the complex integral term by term using orthogonality
  have hc_int :
      (∫ θ in (0 : ℝ)..1,
        ∑ n ∈ S, ∑ m ∈ S, c n * conj (c m) * eAdd (((n - m : ℤ) : ℝ) * θ)) =
      ∑ n ∈ S, (c n * conj (c n)) := by
    rw [hint_sum S _ hint_inner]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hint_sum S _ (fun m hm => hint_term n hn m hm)]
    have hterm_eval : ∀ m ∈ S,
        (∫ θ in (0 : ℝ)..1, c n * conj (c m) * eAdd (((n - m : ℤ) : ℝ) * θ)) =
          if m = n then c n * conj (c n) else 0 := by
      intro m _
      rw [intervalIntegral.integral_const_mul, integral_eAdd_int_mul (n - m)]
      by_cases hmn : m = n
      · subst hmn; simp
      · have hsub : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
        simp [hmn, hsub]
    rw [Finset.sum_congr rfl hterm_eval]
    simp [hn]
  rw [hc_int, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- **Exact Parseval Identity for Smooth Exponential Sums (`smoothExpSum`):**
    `∫ θ in 0..1, ‖smoothExpSum x y a θ‖² = ∑ n ∈ smoothSetUpTo x y, ‖a n‖²`. -/
theorem parseval_smoothExpSum (x y : ℝ) (a : ℕ → ℂ) :
    (∫ θ in (0 : ℝ)..1, ‖smoothExpSum x y a θ‖ ^ 2) =
      ∑ n ∈ smoothSetUpTo x y, ‖a n‖ ^ 2 := by
  set S : Finset ℤ := (smoothSetUpTo x y).image (fun n : ℕ => (n : ℤ))
  let c : ℤ → ℂ := fun z => if 0 ≤ z then a z.toNat else 0
  have hsum_eq : ∀ θ : ℝ, smoothExpSum x y a θ = ∑ z ∈ S, c z * eAdd ((z : ℝ) * θ) := by
    intro θ
    unfold smoothExpSum
    dsimp only [S]
    rw [Finset.sum_image (fun i _ j _ h => Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [c]
  simp_rw [hsum_eq]
  rw [parseval_trig_poly S c]
  dsimp only [S]
  rw [Finset.sum_image (fun i _ j _ h => Nat.cast_injective h)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [c]

-- =============================================================================
-- 2. Three-Zone Partition Integral Splitting on `[0, 1]`
-- =============================================================================

/-- **Three-Zone Partition Integral Split (`prop:three-zone`):**
    For any three nonnegative partition weights `w₁ + w₂ + w₃ = 1` on `[0, 1]`
    (e.g. indicator functions of `𝔐₁`, `𝔐₂`, `𝔪`), the Parseval integral splits
    additively across the three zones. -/
theorem three_zone_integral_split (h w₁ w₂ w₃ : ℝ → ℝ)
    (hpart : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, w₁ θ + w₂ θ + w₃ θ = 1)
    (hi₁ : IntervalIntegrable (fun θ => h θ * w₁ θ) volume 0 1)
    (hi₂ : IntervalIntegrable (fun θ => h θ * w₂ θ) volume 0 1)
    (hi₃ : IntervalIntegrable (fun θ => h θ * w₃ θ) volume 0 1) :
    (∫ θ in (0 : ℝ)..1, h θ) =
      (∫ θ in (0 : ℝ)..1, h θ * w₁ θ) +
      (∫ θ in (0 : ℝ)..1, h θ * w₂ θ) +
      (∫ θ in (0 : ℝ)..1, h θ * w₃ θ) := by
  have heq : Set.EqOn h (fun θ => h θ * w₁ θ + h θ * w₂ θ + h θ * w₃ θ) (Set.uIcc 0 1) := by
    intro θ hθ
    calc h θ = h θ * 1 := (mul_one _).symm
      _ = h θ * (w₁ θ + w₂ θ + w₃ θ) := by rw [hpart θ hθ]
      _ = h θ * w₁ θ + h θ * w₂ θ + h θ * w₃ θ := by ring
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_add (hi₁.add hi₂) hi₃,
    intervalIntegral.integral_add hi₁ hi₂]

-- =============================================================================
-- 3. Zone-2 `L^(3/2) · L^3` Integral Hölder Bound from `HarperL3RestrictionInput`
-- =============================================================================

/-- Continuity of `θ ↦ smoothExpSum x y a θ` on `ℝ`. -/
lemma continuous_smoothExpSum (x y : ℝ) (a : ℕ → ℂ) :
    Continuous (fun θ : ℝ => smoothExpSum x y a θ) := by
  unfold smoothExpSum eAdd
  fun_prop

/-- **Zone-2 Integral Hölder `(3/2, 3)` Bound directly from `PublishedInputs.harperL3`:**
    Pairs `HarperL3RestrictionInput.hL3` with Mathlib's `integral_mul_le_Lp_mul_Lq_of_nonneg`
    at conjugate exponents `(p, q) = (3/2, 3)` on `[0, 1]` to bound the Zone-2
    Parseval integral by `(C_L3 · Ψ³ / x)^(2/3) · (∫ ‖G₂‖⁶)^(1/3)`. -/
theorem zone2_integral_holder_from_harperL3
    (H3 : HarperL3RestrictionInput)
    (x y : ℝ) (a : ℕ → ℂ)
    (hx : 100 ≤ x) (hy1 : (Real.log x) ^ H3.C_res ≤ y)
    (hy2 : y ≤ x ^ (1 / (Real.log (Real.log x)) ^ 2))
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (G₂ : ℝ → ℂ)
    (hG₂_memLp : MemLp (fun θ => ‖G₂ θ‖ ^ 2) 3 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ θ in (0 : ℝ)..1, ‖smoothExpSum x y a θ‖ ^ 2 * ‖G₂ θ‖ ^ 2) ≤
      (H3.C_L3 * (smoothPsi x y : ℝ) ^ (3 : ℕ) / x) ^ (2 / 3 : ℝ) *
        (∫ θ in (0 : ℝ)..1, ‖G₂ θ‖ ^ (6 : ℕ)) ^ (1 / 3 : ℝ) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hIoc_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let f : ℝ → ℝ := fun θ => ‖smoothExpSum x y a θ‖ ^ 2
  let g : ℝ → ℝ := fun θ => ‖G₂ θ‖ ^ 2
  have hf_cont : Continuous f := (continuous_smoothExpSum x y a).norm.pow 2
  have hf_mem : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
    refine MemLp.of_bound hf_cont.aestronglyMeasurable C ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun θ hθ => hC θ (Set.Ioc_subset_Icc_self hθ)
  have hg_mem : MemLp g (ENNReal.ofReal (3 : ℝ)) μ := by
    have h3 : ENNReal.ofReal (3 : ℝ) = (3 : ENNReal) := by norm_num
    rw [h3]
    exact hG₂_memLp
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf_nn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun θ => sq_nonneg _
  have hg_nn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun θ => sq_nonneg _
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hg_nn hf_mem hg_mem
  -- Simplify f^(3/2) = ‖F‖^3 and g^3 = ‖G₂‖^6
  have hf_pow : ∀ θ : ℝ, f θ ^ (3 / 2 : ℝ) = ‖smoothExpSum x y a θ‖ ^ (3 : ℕ) := by
    intro θ
    dsimp only [f]
    rw [← Real.rpow_natCast ‖smoothExpSum x y a θ‖ 2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖smoothExpSum x y a θ‖ 3]
    norm_num
  have hg_pow : ∀ θ : ℝ, g θ ^ (3 : ℝ) = ‖G₂ θ‖ ^ (6 : ℕ) := by
    intro θ
    dsimp only [g]
    rw [← Real.rpow_natCast ‖G₂ θ‖ 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast ‖G₂ θ‖ 6]
    norm_num
  have h1_div : (1 : ℝ) / (3 / 2 : ℝ) = (2 / 3 : ℝ) := by norm_num
  -- Rewrite interval integrals as integrals over μ = volume.restrict (Ioc 0 1)
  have hLHS : (∫ θ in (0 : ℝ)..1, ‖smoothExpSum x y a θ‖ ^ 2 * ‖G₂ θ‖ ^ 2) =
      ∫ θ, f θ * g θ ∂μ :=
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  have hF_int : (∫ θ, f θ ^ (3 / 2 : ℝ) ∂μ) =
      ∫ θ in (0 : ℝ)..1, ‖smoothExpSum x y a θ‖ ^ (3 : ℕ) := by
    simp_rw [hf_pow]
    exact (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  have hG_int : (∫ θ, g θ ^ (3 : ℝ) ∂μ) =
      ∫ θ in (0 : ℝ)..1, ‖G₂ θ‖ ^ (6 : ℕ) := by
    simp_rw [hg_pow]
    exact (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hLHS]
  rw [h1_div, hF_int, hG_int] at hHolder
  -- Apply Harper's L^3 restriction estimate H3.hL3
  have hL3 := H3.hL3 x y a hx hy1 hy2 ha
  have hF_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖smoothExpSum x y a θ‖ ^ (3 : ℕ) :=
    intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun θ _ => by positivity
  have hG_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖G₂ θ‖ ^ (6 : ℕ) :=
    intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun θ _ => by positivity
  have hL3_pow := Real.rpow_le_rpow hF_nn hL3 (by norm_num : (0 : ℝ) ≤ 2 / 3)
  exact le_trans hHolder (mul_le_mul_of_nonneg_right hL3_pow (Real.rpow_nonneg hG_nn _))

/-- **Full Zone-2 Ratio Bound from `PublishedInputs.harperL3`:**
    Composes `zone2_integral_holder_from_harperL3` with `zone2_holder_exact_cancellation`
    to prove that every factor of `m₁`, `4^ω`, `Ψ²`, and `X` cancels identically. -/
theorem zone2_full_ratio_bound_from_harperL3
    (H3 : HarperL3RestrictionInput)
    {Y m₁ L₀ k X E_tail C_G : ℝ} {ω : ℕ}
    (y : ℝ) (a : ℕ → ℂ) (G₂ : ℝ → ℂ)
    (hG₂_memLp : MemLp (fun θ => ‖G₂ θ‖ ^ 2) 3 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hY : 0 < Y) (hm₁ : 0 < m₁) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hX : 0 < X) (hE : 0 ≤ E_tail) (hCG : 0 < C_G)
    (hY_eq : Y = 2 * k * X)
    (hL₀_lb : (1 / 16 : ℝ) * k * X ≤ L₀ ^ 2)
    (hΨ_pos : 0 < (smoothPsi (Y / m₁) y : ℝ))
    (hx_ge : 100 ≤ Y / m₁) (hy1 : (Real.log (Y / m₁)) ^ H3.C_res ≤ y)
    (hy2 : y ≤ (Y / m₁) ^ (1 / (Real.log (Real.log (Y / m₁))) ^ 2))
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (hGaussL6 : (∫ θ in (0 : ℝ)..1, ‖G₂ θ‖ ^ (6 : ℕ)) ≤
      C_G * ((2 : ℝ) ^ ω / m₁) ^ 6 * (m₁ / L₀ ^ 2) * E_tail) :
    let Ψ := (smoothPsi (Y / m₁) y : ℝ)
    let Target := (4 : ℝ) ^ ω * Ψ ^ 2 / (k ^ 2 * m₁ * X)
    (∫ θ in (0 : ℝ)..1, ‖smoothExpSum (Y / m₁) y a θ‖ ^ 2 * ‖G₂ θ‖ ^ 2) / Target ≤
      H3.C_L3 ^ (2 / 3 : ℝ) * C_G ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) *
        k * E_tail ^ (1 / 3 : ℝ) := by
  have hHolder := zone2_integral_holder_from_harperL3 H3 (Y / m₁) y a hx_ge hy1 hy2 ha G₂ hG₂_memLp
  have hIG_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖G₂ θ‖ ^ (6 : ℕ) :=
    intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun θ _ => by positivity
  have hCL3_pos : 0 < H3.C_L3 := H3.hC_L3_pos
  -- Note hHolder already uses the H3.hL3 upper bound on I_F; pass I_F = H3.C_L3 * Ψ^3 / (Y/m₁)
  exact zone2_holder_exact_cancellation
    hΨ_pos hY hm₁ hL₀ hk hX hE hCL3_pos hCG
    (by positivity) hIG_nn hY_eq hL₀_lb hHolder le_rfl hGaussL6

-- =============================================================================
-- 4. Zone-3 Minor-Arc Parseval Bound
-- =============================================================================

/-- **Zone-3 Minor-Arc Parseval Bound (`prop:three-zone` Zone 3):**
    If `‖G₃ θ‖ ≤ B_min` on `[0, 1]`, then by `parseval_smoothExpSum`,
      `∫ θ in 0..1, ‖smoothExpSum x y a θ‖² · ‖G₃ θ‖² ≤ B_min² · ∑_{n ∈ smoothSetUpTo x y} ‖a n‖²`. -/
theorem zone3_minor_arc_parseval_bound
    (x y B_min : ℝ) (_hB_nn : 0 ≤ B_min)
    (a : ℕ → ℂ) (G₃ : ℝ → ℂ)
    (hG₃_meas : AEStronglyMeasurable G₃ (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hG₃_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖G₃ θ‖ ≤ B_min) :
    (∫ θ in (0 : ℝ)..1, ‖smoothExpSum x y a θ‖ ^ 2 * ‖G₃ θ‖ ^ 2) ≤
      B_min ^ 2 * ∑ n ∈ smoothSetUpTo x y, ‖a n‖ ^ 2 := by
  have hi_rhs : IntervalIntegrable
      (fun θ => B_min ^ 2 * ‖smoothExpSum x y a θ‖ ^ 2) volume 0 1 :=
    (continuous_const.mul ((continuous_smoothExpSum x y a).norm.pow 2)).intervalIntegrable 0 1
  have hi_lhs : IntervalIntegrable
      (fun θ => ‖smoothExpSum x y a θ‖ ^ 2 * ‖G₃ θ‖ ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi_rhs ⊢
    refine hi_rhs.mono' (((continuous_smoothExpSum x y a).norm.pow 2).aestronglyMeasurable.mul
      (hG₃_meas.norm.pow 2)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun θ hθ => ?_
    have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hθ
    have h1 : ‖G₃ θ‖ ^ 2 ≤ B_min ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hG₃_bound θ hθ_Icc) 2
    have h2 : 0 ≤ ‖smoothExpSum x y a θ‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg h2 (sq_nonneg _))]
    nlinarith
  have hmono : (∫ θ in (0 : ℝ)..1, ‖smoothExpSum x y a θ‖ ^ 2 * ‖G₃ θ‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..1, B_min ^ 2 * ‖smoothExpSum x y a θ‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi_lhs hi_rhs ?_
    intro θ hθ
    have h1 : ‖G₃ θ‖ ^ 2 ≤ B_min ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hG₃_bound θ hθ) 2
    have h2 : 0 ≤ ‖smoothExpSum x y a θ‖ ^ 2 := sq_nonneg _
    nlinarith
  rw [intervalIntegral.integral_const_mul, parseval_smoothExpSum] at hmono
  exact hmono

-- =============================================================================
-- 5. Events E_1..E_5 Markov Union Bound & Density Transfer to `S₂(X)`
-- =============================================================================

/-- **Events `E₁..E₅` Exceptional-Set Bound on `S₂(X)` (Theorem 5.6):**
    Given five non-negative error observables `f₁, ..., f₅ : ℕ → ℝ` on the dyadic
    interval `I_X = [⌈X⌉₊, ⌊2X⌋₊]` with positive thresholds `θ₁, ..., θ₅` and
    first-moment bounds `∑_{N ∈ I_X} f_i(N) ≤ θ_i · B_i`, the union of the five
    exceptional sets `⋃_{i=1}^5 {N ∈ I_X : θ_i ≤ f_i(N)}` captures at most a
    `(∑ B_i) / |S₂(X)|` fraction of odd balanced semiprimes `N ∈ S₂(X)`. -/
theorem events_E1_to_E5_exceptional_set_bound
    (X : ℝ) (f : Fin 5 → ℕ → ℝ) (θ B : Fin 5 → ℝ)
    (hS2_pos : 0 < (S2 X).card)
    (hS2_sub : S2 X ⊆ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊)
    (hf_nn : ∀ i : Fin 5, ∀ N ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, 0 ≤ f i N)
    (hθ_pos : ∀ i : Fin 5, 0 < θ i)
    (hmoment : ∀ i : Fin 5,
      (∑ N ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, f i N) ≤ θ i * B i) :
    letI := Classical.decPred fun N => ∃ i : Fin 5, θ i ≤ f i N
    (((S2 X).filter fun N => ∃ i : Fin 5, θ i ≤ f i N).card : ℝ) / ((S2 X).card : ℝ) ≤
      (∑ i : Fin 5, B i) / ((S2 X).card : ℝ) := by
  let := Classical.decPred fun N => ∃ i : Fin 5, θ i ≤ f i N
  let : ∀ i : Fin 5, DecidablePred (fun N => θ i ≤ f i N) := fun _ => Classical.decPred _
  set IX := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  set E_union : Finset ℕ := Finset.univ.biUnion fun i : Fin 5 => IX.filter fun N => θ i ≤ f i N
  have hE_card : (E_union.card : ℝ) ≤ ∑ i : Fin 5, B i := by
    have hcard_le : E_union.card ≤ ∑ i : Fin 5, (IX.filter fun N => θ i ≤ f i N).card :=
      Finset.card_biUnion_le
    have hcast : (E_union.card : ℝ) ≤ ∑ i : Fin 5, ((IX.filter fun N => θ i ≤ f i N).card : ℝ) := by
      exact_mod_cast hcard_le
    refine le_trans hcast (Finset.sum_le_sum fun i _ => ?_)
    have hmk := finset_markov_le IX (f i) (hf_nn i) (hθ_pos i)
    have hdiv : (∑ N ∈ IX, f i N) / θ i ≤ B i := by
      rw [div_le_iff₀ (hθ_pos i)]
      linarith [hmoment i]
    exact le_trans hmk hdiv
  have hsub : ((S2 X).filter fun N => ∃ i : Fin 5, θ i ≤ f i N) ⊆
      ((S2 X).filter fun N => N ∈ E_union) := by
    intro N hN
    rcases Finset.mem_filter.mp hN with ⟨hNS2, ⟨i, hi⟩⟩
    refine Finset.mem_filter.mpr ⟨hNS2, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hS2_sub hNS2, hi⟩⟩
  have hle : (((S2 X).filter fun N => ∃ i : Fin 5, θ i ≤ f i N).card : ℝ) / ((S2 X).card : ℝ) ≤
      (((S2 X).filter fun N => N ∈ E_union).card : ℝ) / ((S2 X).card : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hle (density_transfer_S2 X E_union (∑ i : Fin 5, B i) hE_card hS2_pos)

-- =============================================================================
-- 6. Master Almost-All Deterministic Splitting Theorem from `PublishedInputs`
-- =============================================================================

/-- Per-semiprime harvested instance packaged for `N ∈ S₂(X)`: a balanced factorization
    `N = p * q`, an odd prime multiplier `k` with `kN ≡ 3 (mod 4)` and Rédei 4-rank = 0,
    and the harvested relation matrix in `ClassGroup (NumberField.RingOfIntegers CG.K)`. -/
structure SemiprimeHarvestData (PI : PublishedInputs) (N : ℕ) where
  p : ℕ
  q : ℕ
  k : ℕ
  hp : Nat.Prime p
  hq : Nat.Prime q
  hk : Nat.Prime k
  hpo : Odd p
  hqo : Odd q
  hko : Odd k
  hkp : k ≠ p
  hkq : k ≠ q
  hpq : p ≠ q
  hN_eq : N = p * q
  hmod : (k * (p * q)) % 4 = 3
  hredei_det :
    let a := (1 - jacobiSym (primeDiscr p) q) / 2
    let b := (1 - jacobiSym (primeDiscr q) p) / 2
    let uk := (1 - jacobiSym (primeDiscr p) k) / 2
    let vk := (1 - jacobiSym (primeDiscr q) k) / 2
    (a * vk + b * uk + uk * vk) % 2 = 1
  numRows : ℕ
  M : ℕ
  /-- Factor-base ideal classes in `ClassGroup (𝓞 K)` from `PI.gaussRedei`. -/
  g : Fin M → ClassGroup
    (NumberField.RingOfIntegers
      (PI.gaussRedei.classGroup k p q hk hp hq hko hpo hqo hkp hkq hpq hmod).K)
  R_int : Fin numRows → Fin M → ℤ
  touch : Fin numRows → Fin M → Bool
  htouch_covers : ∀ i j, touch i j = false → R_int i j = 0
  hrows_are_relations : ∀ i : Fin numRows, ∏ j : Fin M, (g j) ^ (R_int i j) = 1
  d : Fin M → ℚ
  w : Fin M → ℚ
  hd_nz : ∀ j, d j ≠ 0
  hw_pos : ∀ j, 0 < w j
  S₀ : Finset (Fin M)
  L_valid : Finset (Fin M)
  c_diag : ℚ
  θ_peel : ℚ
  ε_H : ℚ
  ε_q : Fin M → ℚ
  hθ_pos : 0 < θ_peel
  hεH_nn : 0 ≤ ε_H
  hεq_nn : ∀ j, 0 ≤ ε_q j
  M_model : Fin M → Fin M → ℝ
  Δ_Coff : Fin M → Fin M → ℝ
  C_M : ℝ
  ε_C : ℝ
  hCM_nn : 0 ≤ C_M
  hεC_nn : 0 ≤ ε_C

/-- **Algorithmic Odd-Part Powering Splitting Witness:**
    Given harvested data `H : SemiprimeHarvestData PI N`, certifies that the harvested
    relation matrix `H.R_int` yields a valid splitting seed `ℓ₀ ∈ H.L_valid`, a positive
    integer annihilator `D > 0` with `H.R_intᵀ w_int = D e_{ℓ₀}`, and a candidate `v` of
    the reduced ambiguous form `CG.toReducedBQF ((H.g ℓ₀) ^ (stripTwo D).2)` whose
    `Nat.gcd v N` is a non-trivial divisor `1 < d_div < N ∧ d_div ∣ N`.
    Unlike a bare existential `∃ d, 1 < d ∧ d < N ∧ d ∣ N` (which holds tautologically
    for every `N ∈ S₂(X)`), this witness genuinely records algorithmic extraction. -/
def SplitsViaOddPartPowering (PI : PublishedInputs) {N : ℕ}
    (H : SemiprimeHarvestData PI N) : Prop :=
  let CG := PI.gaussRedei.classGroup H.k H.p H.q H.hk H.hp H.hq H.hko H.hpo H.hqo
    H.hkp H.hkq H.hpq H.hmod
  ∃ (ℓ₀ : Fin H.M) (D : ℕ) (w_int : Fin H.numRows → ℤ) (d_div : ℕ),
    ℓ₀ ∈ H.L_valid ∧ 0 < D ∧
    (∀ j : Fin H.M, ∑ i : Fin H.numRows, w_int i * H.R_int i j =
      if j = ℓ₀ then (D : ℤ) else 0) ∧
    (∃ v ∈ (CG.toReducedBQF ((H.g ℓ₀) ^ (stripTwo D).2)).splittingCandidates,
      d_div = Nat.gcd v N) ∧
    1 < d_div ∧ d_div < N ∧ d_div ∣ N

/-- **Master Almost-All Deterministic Semiprime Splitting Theorem from `PublishedInputs`:**
    Given `PI : PublishedInputs` and any dyadic scale `X` where:
      - Events `E₁..E₅` hold outside the Markov exceptional set `⋃_{i=1}^5 {θ_i ≤ f_i(N)}`
        with total first-moment bound `∑ B_i ≤ K_A · |S₂(X)| · (ln X)^(-A)`, and
      - Every good `N ∈ S₂(X)` (satisfying `∀ i, f i N < θ i`) produces harvested data
        `harvest N = some H` satisfying the seed-projection, Event `E₅` peeling, Frobenius,
        and spectral hypotheses of `end_to_end_semiprime_splitting`,
    then:
      1. Every good `N ∈ S₂(X)` yields an explicit `SplitsViaOddPartPowering PI H` witness
         via `PI.gaussRedei.hredei_split` and `end_to_end_semiprime_splitting`; and
      2. The fraction of semiprimes `N ∈ S₂(X)` lacking such a harvested odd-part powering
         splitting witness is at most `K_A · (ln X)^(-A)`. -/
theorem almost_all_semiprime_splitting_from_published_inputs
    (PI : PublishedInputs)
    (X A K_A : ℝ)
    (hS2_pos : 0 < (S2 X).card)
    (hS2_sub : S2 X ⊆ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊)
    (f : Fin 5 → ℕ → ℝ) (θ B : Fin 5 → ℝ)
    (hf_nn : ∀ i : Fin 5, ∀ N ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, 0 ≤ f i N)
    (hθ_pos : ∀ i : Fin 5, 0 < θ i)
    (hmoment : ∀ i : Fin 5,
      (∑ N ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, f i N) ≤ θ i * B i)
    (hB_bound : (∑ i : Fin 5, B i) ≤ K_A * ((S2 X).card : ℝ) * (Real.log X) ^ (-A))
    (harvest : ∀ N : ℕ, Option (SemiprimeHarvestData PI N))
    -- Good-event implications (Events E₁..E₅ hold when ∀ i, f i N < θ i)
    (hgood_conds : ∀ N ∈ S2 X,
      (∀ i : Fin 5, f i N < θ i) →
      ∃ H : SemiprimeHarvestData PI N, harvest N = some H ∧
        let CG := PI.gaussRedei.classGroup H.k H.p H.q H.hk H.hp H.hq H.hko H.hpo H.hqo
          H.hkp H.hkq H.hpq H.hmod
        let A_mat : Fin H.numRows → Fin H.M → ℚ := fun i j => (H.R_int i j : ℚ) * H.d j
        let L_mat : Fin H.M → Fin H.M → ℚ := fun m₁ m₂ => P_qQ A_mat H.touch m₂ m₁ m₁
        let S_final := peelIterQ H.S₀ (diagLossPeelQ H.S₀ L_mat H.θ_peel) H.M
        -- (1) Valid seeds project onto {classP, classQ} (excluding 1 and classK)
        (∀ ℓ ∈ H.L_valid, ∀ c₂ c_odd : ClassGroup (NumberField.RingOfIntegers CG.K),
          H.g ℓ = c₂ * c_odd →
          (c₂ = 1 ∨ c₂ = CG.classP ∨ c₂ = CG.classQ ∨ c₂ = CG.classK) →
          (∃ h_odd : ℕ, Odd h_odd ∧ c_odd ^ h_odd = 1) →
          c₂ = CG.classP ∨ c₂ = CG.classQ) ∧
        -- (2) Good diagonal lower bound outside S₀
        (∀ j ∉ H.S₀, H.c_diag ≤ H_fullQ A_mat j j) ∧
        -- (3) Event E₅ co-occurrence decomposition & Frobenius bound
        (∀ p q : Fin H.M, p ≠ q →
          (P_qQ A_mat H.touch q p p : ℝ) ≤
            Real.sqrt ((H.w q : ℝ) / (H.w p : ℝ)) * (H.M_model p q + H.Δ_Coff p q)) ∧
        (∀ p q : Fin H.M, p ≠ q →
          H.M_model p q ≤ H.C_M * Real.sqrt ((H.w p : ℝ) * (H.w q : ℝ))) ∧
        (∑ p : Fin H.M, ∑ q : Fin H.M, (H.Δ_Coff p q) ^ 2 ≤ H.ε_C ^ 2) ∧
        (H.C_M * ((10 / 9 : ℝ) * (maskWeightQ H.w H.S₀ : ℝ)) ≤ (H.θ_peel : ℝ) / 2) ∧
        (40 * H.ε_C ^ 2 ≤ (H.θ_peel : ℝ) ^ 2) ∧
        -- (4) Event E₁ valid seed mass survives peeling
        ((10 / 9 : ℚ) * maskWeightQ H.w H.S₀ < maskWeightQ H.w H.L_valid) ∧
        -- (5) Events E₂, E₃ Frobenius bounds & spectral margin
        (frobSqOnQ S_finalᶜ (offDiagQ (H_fullQ A_mat)) ≤ H.ε_H ^ 2) ∧
        (∀ m ∈ S_final, frobSqOnQ S_finalᶜ (offDiagQ (P_qQ A_mat H.touch m)) ≤ (H.ε_q m) ^ 2) ∧
        (H.θ_peel + H.ε_H + ∑ m ∈ S_final, H.ε_q m < H.c_diag)) :
    letI := Classical.decPred fun N =>
      ¬ (∃ H : SemiprimeHarvestData PI N, harvest N = some H ∧ SplitsViaOddPartPowering PI H)
    -- Every good N ∈ S₂(X) deterministically produces an odd-part powering splitting witness
    (∀ N ∈ S2 X, (∀ i : Fin 5, f i N < θ i) →
      ∃ H : SemiprimeHarvestData PI N, harvest N = some H ∧ SplitsViaOddPartPowering PI H) ∧
    -- And the overall algorithmic failure fraction on S₂(X) is ≤ K_A · (ln X)^(-A)
    (((S2 X).filter fun N =>
        ¬ (∃ H : SemiprimeHarvestData PI N,
            harvest N = some H ∧ SplitsViaOddPartPowering PI H)).card : ℝ) /
      ((S2 X).card : ℝ) ≤ K_A * (Real.log X) ^ (-A) := by
  let := Classical.decPred fun N =>
    ¬ (∃ H : SemiprimeHarvestData PI N, harvest N = some H ∧ SplitsViaOddPartPowering PI H)
  let := Classical.decPred fun N => ∃ i : Fin 5, θ i ≤ f i N
  -- Part 1: Every good N ∈ S₂(X) produces a full SplitsViaOddPartPowering witness
  have hsplit_good : ∀ N ∈ S2 X, (∀ i : Fin 5, f i N < θ i) →
      ∃ H : SemiprimeHarvestData PI N, harvest N = some H ∧ SplitsViaOddPartPowering PI H := by
    intro N hN hgood
    obtain ⟨H, hH_eq, hvalid_proj, hdiag, hE5_decomp, hE5_model, hE5_frob, hE5_model_margin,
      hE5_frob_margin, hmass, hfrobH, hfrobq, hmargin⟩ := hgood_conds N hN hgood
    set CG := PI.gaussRedei.classGroup H.k H.p H.q H.hk H.hp H.hq H.hko H.hpo H.hqo
      H.hkp H.hkq H.hpq H.hmod
    -- Invoke PublishedInputs.gaussRedei.hredei_split to obtain h_odd and the Cl[2] × Cl_odd split!
    obtain ⟨h_odd, hh_odd, hdecomp_all⟩ :=
      PI.gaussRedei.hredei_split H.k H.p H.q H.hk H.hp H.hq H.hko H.hpo H.hqo
        H.hkp H.hkq H.hpq H.hmod H.hredei_det
    choose g₂ g_odd hg_eq hg₂_cases hg_odd_ann using fun j => hdecomp_all (H.g j)
    have hvalid_splits : ∀ ℓ ∈ H.L_valid, g₂ ℓ = CG.classP ∨ g₂ ℓ = CG.classQ := fun ℓ hℓ =>
      hvalid_proj ℓ hℓ (g₂ ℓ) (g_odd ℓ) (hg_eq ℓ) (hg₂_cases ℓ) ⟨h_odd, hh_odd, hg_odd_ann ℓ⟩
    obtain ⟨ℓ₀, D, w_int, d_div, hℓ₀, hD_pos, hsolve, hv_cand, hd1, hd2, hdvd⟩ :=
      end_to_end_semiprime_splitting H.hp H.hq CG h_odd hh_odd
        H.g g₂ g_odd hg_eq hg_odd_ann
        H.R_int H.touch H.htouch_covers H.hrows_are_relations
        H.d H.w H.hd_nz H.hw_pos H.S₀ H.L_valid hvalid_splits
        H.c_diag H.θ_peel H.ε_H H.ε_q H.hθ_pos hdiag H.hεH_nn H.hεq_nn
        H.M_model H.Δ_Coff H.C_M H.ε_C H.hCM_nn H.hεC_nn
        hE5_decomp hE5_model hE5_frob hE5_model_margin hE5_frob_margin
        hmass hfrobH hfrobq hmargin
    refine ⟨H, hH_eq, ℓ₀, D, w_int, d_div, hℓ₀, hD_pos, hsolve, ?_, ?_, ?_, ?_⟩
    · simpa [H.hN_eq] using hv_cand
    · exact hd1
    · simpa [H.hN_eq] using hd2
    · simpa [H.hN_eq] using hdvd
  refine ⟨hsplit_good, ?_⟩
  -- Part 2: Failing semiprimes are contained in the Events E₁..E₅ exceptional set
  have hsub : ((S2 X).filter fun N =>
      ¬ (∃ H : SemiprimeHarvestData PI N, harvest N = some H ∧ SplitsViaOddPartPowering PI H)) ⊆
      ((S2 X).filter fun N => ∃ i : Fin 5, θ i ≤ f i N) := by
    intro N hN
    rcases Finset.mem_filter.mp hN with ⟨hNS2, hfail⟩
    refine Finset.mem_filter.mpr ⟨hNS2, ?_⟩
    by_contra hnot
    push Not at hnot
    exact hfail (hsplit_good N hNS2 hnot)
  have hcard_le :
      (((S2 X).filter fun N =>
          ¬ (∃ H : SemiprimeHarvestData PI N,
              harvest N = some H ∧ SplitsViaOddPartPowering PI H)).card : ℝ) / ((S2 X).card : ℝ) ≤
      (((S2 X).filter fun N => ∃ i : Fin 5, θ i ≤ f i N).card : ℝ) / ((S2 X).card : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card hsub
  have hexc := events_E1_to_E5_exceptional_set_bound X f θ B hS2_pos hS2_sub hf_nn hθ_pos hmoment
  have hS2R : (0 : ℝ) < ((S2 X).card : ℝ) := Nat.cast_pos.mpr hS2_pos
  have hfinal : (∑ i : Fin 5, B i) / ((S2 X).card : ℝ) ≤ K_A * (Real.log X) ^ (-A) := by
    rw [div_le_iff₀ hS2R]
    linarith [hB_bound]
  exact le_trans (le_trans hcard_le hexc) hfinal

end AlmostAllL12
