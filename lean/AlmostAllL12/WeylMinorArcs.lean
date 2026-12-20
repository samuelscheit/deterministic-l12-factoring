/-
  AlmostAllL12/WeylMinorArcs.lean
  ======================================
  Formalization of the remaining Section 4 analytic bounds:
    1. Lemma 4.3 (`lem:fejer`) Pointwise Lower Bound (non-vacuous at integers `distToInt t = 0`):
         `(if distToInt t = 0 then 1 else min 1 (1 / (J * distToInt t)) ^ 2) ≤ dyadicFejer J t`
       for all `J ≥ 2`, `t ∈ ℝ`, plus exact Fourier expansion `dyadicFejer_eq_fourier_sum`.
    2. Lemma 4.2 (`lem:fourier-repl`) Discrete Fourier Inversion & Replacement on `Fin L₀` (`ZMod L₀`):
         `f n = ∑ ξ, f̂(ξ) e(ξ n / L₀)` and `‖E_{v ~ ν}[f v] - f̂(0)‖ ≤ δ · ∑_{ξ ≠ 0} ‖f̂(ξ)‖`.
    3. Theorem 4.4 (`thm:weyl-minor`) Bilinear Weyl Cauchy–Schwarz Reduction:
         `‖S_ν(γ, η)‖² ≤ E_{v₂, v₂' ~ ν}[‖E_{v₁ ~ ν}[e(2 γ (v₂ - v₂') v₁)]‖]`.
    4. Theorem 4.4 Second Step (Cauchy–Schwarz + Exact Dyadic Fejér Fourier Expansion):
         `(E_{v₂, v₂' ~ ν}[min(1, 1/(J ‖2γ(v₂ - v₂')‖))])² ≤ ∑_{|j| < 2^M} c_j ‖E_{v₂ ~ ν}[e(2jγ v₂)]‖²`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import AlmostAllL12.Harvester
import AlmostAllL12.CRTAndGauss

open scoped BigOperators ComplexConjugate

namespace AlmostAllL12

-- =============================================================================
-- 1. Exact Dirichlet Norm Identity & Pointwise Dyadic Fejér Lower Bound (Lemma 4.3)
-- =============================================================================

/-- Exact norm of `1 - e(x)`: `‖1 - eAdd x‖ = 2 * |Real.sin (Real.pi * x)|`. -/
lemma norm_one_sub_eAdd (x : ℝ) :
    ‖(1 : ℂ) - eAdd x‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hsq : ‖(1 : ℂ) - eAdd x‖ ^ 2 = (2 * |Real.sin (Real.pi * x)|) ^ 2 := by
    unfold eAdd
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hexp : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_add, zero_sub]
    have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul']
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    have hpyth : Real.sin (2 * Real.pi * x) ^ 2 + Real.cos (2 * Real.pi * x) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    rw [mul_pow, sq_abs]
    nlinarith
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- Closed-form Dirichlet sum norm: for `0 < u ≤ 1/2`,
    `‖∑ k ∈ Finset.range K, eAdd (k * u)‖ = |Real.sin (Real.pi * K * u)| / Real.sin (Real.pi * u)`. -/
lemma norm_dirichlet_eAdd (K : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    ‖∑ k ∈ Finset.range K, eAdd ((k : ℝ) * u)‖ =
      |Real.sin (Real.pi * (K : ℝ) * u)| / Real.sin (Real.pi * u) := by
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hgeom : (∑ k ∈ Finset.range K, eAdd ((k : ℝ) * u)) * (1 - eAdd u) =
      1 - eAdd ((K : ℝ) * u) := by
    have hpow : ∑ k ∈ Finset.range K, eAdd ((k : ℝ) * u) = ∑ k ∈ Finset.range K, (eAdd u) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold eAdd
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    have hpowK : (eAdd u) ^ K = eAdd ((K : ℝ) * u) := by
      unfold eAdd
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    rw [hpow, ← hpowK]
    have hg := geom_sum_mul (eAdd u) K
    linear_combination -hg
  have hnorm_eq := congrArg norm hgeom
  rw [norm_mul, norm_one_sub_eAdd, norm_one_sub_eAdd, abs_of_pos hsin_pos] at hnorm_eq
  rw [eq_div_iff hsin_pos.ne']
  have hmul : Real.pi * ((K : ℝ) * u) = Real.pi * (K : ℝ) * u := by ring
  rw [hmul] at hnorm_eq
  linarith

/-- `fejerKernel K` is invariant under integer shifts and negation, hence depends only on
    `distToInt t = |t - round t|`. -/
lemma fejerKernel_eq_distToInt (K : ℕ) (t : ℝ) :
    fejerKernel K t = fejerKernel K (distToInt t) := by
  have hnorm : ‖∑ k ∈ Finset.range K, eAdd ((k : ℝ) * t)‖ =
      ‖∑ k ∈ Finset.range K, eAdd ((k : ℝ) * distToInt t)‖ := by
    have hshift : ‖∑ k ∈ Finset.range K, eAdd ((k : ℝ) * t)‖ =
        ‖∑ k ∈ Finset.range K, eAdd ((k : ℝ) * (t - (round t : ℝ)))‖ := by
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (k : ℝ) * t = (k : ℝ) * (t - (round t : ℝ)) + (((k : ℤ) * round t : ℤ) : ℝ) := by
        push_cast; ring
      rw [h1, eAdd_add_int]
    rw [hshift]
    unfold distToInt
    by_cases h0 : 0 ≤ t - (round t : ℝ)
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg (lt_of_not_ge h0)]
      have hconj : (∑ k ∈ Finset.range K, eAdd ((k : ℝ) * -(t - (round t : ℝ)))) =
          conj (∑ k ∈ Finset.range K, eAdd ((k : ℝ) * (t - (round t : ℝ)))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold eAdd
        rw [← Complex.exp_conj]
        congr 1
        simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj, RCLike.norm_conj]
  unfold fejerKernel
  rw [hnorm]

/-- **Lemma 4.3 Pointwise Lower Bound (`eq:fejer-bounds`):**
    For every integer `J ≥ 2` and every `t ∈ ℝ`,
      `(if distToInt t = 0 then 1 else min 1 (1 / (J * distToInt t)) ^ 2) ≤ dyadicFejer J t`.
    In particular, at integers (`distToInt t = 0`), this genuinely certifies `1 ≤ dyadicFejer J t`
    (avoiding Lean's `1 / 0 = 0` junk-value convention). -/
theorem dyadicFejer_pointwise_lower_bound (J : ℕ) (hJ : 2 ≤ J) (t : ℝ) :
    (if distToInt t = 0 then (1 : ℝ) else min (1 : ℝ) (1 / ((J : ℝ) * distToInt t)) ^ 2) ≤
      dyadicFejer J t := by
  set M := Nat.clog 2 J
  set u := distToInt t
  have hu0 : 0 ≤ u := distToInt_nonneg t
  have hu_half : u ≤ 1 / 2 := distToInt_le_half t
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have h2M_ge : (J : ℝ) ≤ (2 : ℝ) ^ M := by
    have : J ≤ 2 ^ M := Nat.le_pow_clog (by norm_num) J
    exact_mod_cast this
  have hsingle : ∀ m ∈ Finset.range (M + 1),
      (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) * ((2 : ℝ) ^ m * fejerKernel (2 ^ m) u) ≤
      dyadicFejer J t := by
    intro m hm
    unfold dyadicFejer
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hrewrite : ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ k * fejerKernel (2 ^ k) t =
        ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ k * fejerKernel (2 ^ k) u :=
      Finset.sum_congr rfl fun k _ => by rw [fejerKernel_eq_distToInt]
    rw [hrewrite]
    exact Finset.single_le_sum (f := fun k => (2 : ℝ) ^ k * fejerKernel (2 ^ k) u)
      (fun k _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _)) hm
  -- Case 0: u = 0 (at integers, LHS = 1, proving 1 ≤ dyadicFejer J t non-vacuously)
  by_cases hu_zero : u = 0
  · simp only [hu_zero, ↓reduceIte]
    have hM_mem : M ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_self M)
    have hF0 : fejerKernel (2 ^ M) u = (2 : ℝ) ^ M := by
      rw [hu_zero]
      unfold fejerKernel
      have hne : (2 ^ M : ℕ) ≠ 0 := by positivity
      simp only [hne, ↓reduceIte, mul_zero, eAdd, Complex.ofReal_zero, Complex.exp_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      push_cast; field_simp [hpos.ne']
    have h1 := hsingle M hM_mem
    rw [hF0] at h1
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hsq : (J : ℝ) ^ 2 ≤ ((2 : ℝ) ^ M) ^ 2 := pow_le_pow_left₀ hJpos.le h2M_ge 2
    have hge1 : 1 ≤ (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) * ((2 : ℝ) ^ M * (2 : ℝ) ^ M) := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      nlinarith
    linarith
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
  simp only [hu_zero, ↓reduceIte]
  -- Case 1: 0 < u ≤ 1 / (2 * 2^M)
  by_cases hcase1 : u ≤ 1 / (2 * (2 : ℝ) ^ M)
  · have hM_mem : M ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_self M)
    have h1 := hsingle M hM_mem
    have hθ_le : Real.pi * (2 : ℝ) ^ M * u ≤ Real.pi / 2 := by
      have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have hprod : (2 : ℝ) ^ M * u ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hcase1 h2M_pos.le
        have hr : (2 : ℝ) ^ M * (1 / (2 * (2 : ℝ) ^ M)) = 1 / 2 := by field_simp [h2M_pos.ne']
        linarith
      nlinarith [Real.pi_pos]
    have hsin_lb : 2 * (2 : ℝ) ^ M * u ≤ Real.sin (Real.pi * (2 : ℝ) ^ M * u) := by
      have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * (2 : ℝ) ^ M * u) hθ_le
      have hlhs : 2 / Real.pi * (Real.pi * (2 : ℝ) ^ M * u) = 2 * (2 : ℝ) ^ M * u := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hsin_ub : Real.sin (Real.pi * u) ≤ Real.pi * u := Real.sin_le (by positivity)
    have hsin_pos : 0 < Real.sin (Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hF_lb : (4 / Real.pi ^ 2) * (2 : ℝ) ^ M ≤ fejerKernel (2 ^ M) u := by
      unfold fejerKernel
      have hne : (2 ^ M : ℕ) ≠ 0 := by positivity
      simp only [hne, ↓reduceIte]
      rw [norm_dirichlet_eAdd (2 ^ M) hu_pos hu_half]
      push_cast
      have habs : |Real.sin (Real.pi * (2 : ℝ) ^ M * u)| = Real.sin (Real.pi * (2 : ℝ) ^ M * u) :=
        abs_of_nonneg (le_trans (by positivity) hsin_lb)
      rw [habs]
      have hratio : 2 * (2 : ℝ) ^ M / Real.pi ≤
          Real.sin (Real.pi * (2 : ℝ) ^ M * u) / Real.sin (Real.pi * u) := by
        calc 2 * (2 : ℝ) ^ M / Real.pi
            = (2 * (2 : ℝ) ^ M * u) / (Real.pi * u) := by field_simp [Real.pi_ne_zero, hu_pos.ne']
          _ ≤ Real.sin (Real.pi * (2 : ℝ) ^ M * u) / (Real.pi * u) :=
                div_le_div_of_nonneg_right hsin_lb (by positivity)
          _ ≤ Real.sin (Real.pi * (2 : ℝ) ^ M * u) / Real.sin (Real.pi * u) :=
                div_le_div_of_nonneg_left (le_trans (by positivity) hsin_lb) hsin_pos hsin_ub
      have hsq : (2 * (2 : ℝ) ^ M / Real.pi) ^ 2 ≤
          (Real.sin (Real.pi * (2 : ℝ) ^ M * u) / Real.sin (Real.pi * u)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hratio 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 : ℝ) ^ M)
      have hlhs : 1 / (2 : ℝ) ^ M * (2 * (2 : ℝ) ^ M / Real.pi) ^ 2 = (4 / Real.pi ^ 2) * (2 : ℝ) ^ M := by
        have h2M_ne : ((2 : ℝ) ^ M) ≠ 0 := by positivity
        field_simp [h2M_ne, Real.pi_ne_zero]
        ring
      linarith
    have hmin : min (1 : ℝ) (1 / ((J : ℝ) * u)) ^ 2 ≤ 1 := by
      have hm1 : min (1 : ℝ) (1 / ((J : ℝ) * u)) ≤ 1 := min_le_left _ _
      have hm0 : 0 ≤ min (1 : ℝ) (1 / ((J : ℝ) * u)) := le_min (by norm_num) (by positivity)
      nlinarith
    have hsqJ : (J : ℝ) ^ 2 ≤ ((2 : ℝ) ^ M) ^ 2 := pow_le_pow_left₀ hJpos.le h2M_ge 2
    have hge16 : 1 ≤ (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) * ((2 : ℝ) ^ M * ((4 / Real.pi ^ 2) * (2 : ℝ) ^ M)) := by
      have heq : (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) * ((2 : ℝ) ^ M * ((4 / Real.pi ^ 2) * (2 : ℝ) ^ M)) =
          16 * ((2 : ℝ) ^ M) ^ 2 / (J : ℝ) ^ 2 := by
        field_simp [Real.pi_ne_zero, hJpos.ne']; ring
      rw [heq, one_le_div (by positivity)]
      nlinarith [sq_nonneg (J : ℝ)]
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hF_lb (by positivity : 0 ≤ (2 : ℝ) ^ M))
      (by positivity : 0 ≤ 4 * Real.pi ^ 2 / (J : ℝ) ^ 2)
    have hfin : 1 ≤ dyadicFejer J t := le_trans hge16 (le_trans hstep h1)
    exact le_trans hmin hfin
  -- Case 2: 1/4 < u ≤ 1/2
  by_cases hcase2 : 1 / 4 < u
  · have h0_mem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
    have h1 := hsingle 0 h0_mem
    have hF1 : fejerKernel (2 ^ 0) u = 1 := by
      unfold fejerKernel
      simp [eAdd]
    rw [hF1, pow_zero, one_mul] at h1
    have hmin : min (1 : ℝ) (1 / ((J : ℝ) * u)) ^ 2 ≤ (1 / ((J : ℝ) * u)) ^ 2 := by
      have hm1 : min (1 : ℝ) (1 / ((J : ℝ) * u)) ≤ 1 / ((J : ℝ) * u) := min_le_right _ _
      have hm0 : 0 ≤ min (1 : ℝ) (1 / ((J : ℝ) * u)) := le_min (by norm_num) (by positivity)
      exact pow_le_pow_left₀ hm0 hm1 2
    have hpi : 16 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hu_sq : (1 / 16 : ℝ) ≤ u ^ 2 := by nlinarith
    have hinv : (1 / ((J : ℝ) * u)) ^ 2 ≤ 4 * Real.pi ^ 2 / (J : ℝ) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h16u : 1 ≤ 4 * Real.pi ^ 2 * u ^ 2 := by nlinarith
      nlinarith [sq_nonneg (J : ℝ)]
    linarith
  -- Case 3: 1 / (2 * 2^M) < u ≤ 1/4
  · push Not at hcase1 hcase2
    -- Choose m ∈ {1, ..., M} as the smallest m with 1 / (4 * u) < 2^m
    have hex : ∃ m : ℕ, 1 / (4 * u) < (2 : ℝ) ^ m := by
      refine ⟨M, ?_⟩
      have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have h1 : 1 < 2 * (2 : ℝ) ^ M * u := by
        have := mul_lt_mul_of_pos_left hcase1 (by positivity : 0 < 2 * (2 : ℝ) ^ M)
        have hl : 2 * (2 : ℝ) ^ M * (1 / (2 * (2 : ℝ) ^ M)) = 1 := by field_simp [h2M_pos.ne']
        linarith
      rw [div_lt_iff₀ (by positivity)]
      linarith
    classical
    let m := Nat.find hex
    have hm_spec : 1 / (4 * u) < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_le_M : m ≤ M := by
      apply Nat.find_min'
      have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have h1 : 1 < 2 * (2 : ℝ) ^ M * u := by
        have := mul_lt_mul_of_pos_left hcase1 (by positivity : 0 < 2 * (2 : ℝ) ^ M)
        have hl : 2 * (2 : ℝ) ^ M * (1 / (2 * (2 : ℝ) ^ M)) = 1 := by field_simp [h2M_pos.ne']
        linarith
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm_spec
      rw [div_lt_iff₀ (by positivity)] at hm_spec
      linarith
    have hm_prev : (2 : ℝ) ^ (m - 1) ≤ 1 / (4 * u) := by
      have hnot := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
      linarith
    have hm_ub : (2 : ℝ) ^ m ≤ 1 / (2 * u) := by
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        symm; rw [← pow_succ', Nat.sub_add_cancel hm_pos]
      have h2 : 2 * (1 / (4 * u)) = 1 / (2 * u) := by field_simp [hu_pos.ne']; ring
      linarith
    -- So π/4 < π * 2^m * u ≤ π/2, giving sin(π * 2^m * u) ≥ sin(π/4) = √2/2
    have hθ_lo : Real.pi / 4 < Real.pi * (2 : ℝ) ^ m * u := by
      have h1 : 1 / 4 < (2 : ℝ) ^ m * u := by
        rw [div_lt_iff₀ (by positivity)] at hm_spec
        linarith
      nlinarith [Real.pi_pos]
    have hθ_hi : Real.pi * (2 : ℝ) ^ m * u ≤ Real.pi / 2 := by
      have h1 : (2 : ℝ) ^ m * u ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hm_ub hu_pos.le
        have hr : 1 / (2 * u) * u = 1 / 2 := by field_simp [hu_pos.ne']
        linarith
      nlinarith [Real.pi_pos]
    have hsin_lb : Real.sqrt 2 / 2 ≤ Real.sin (Real.pi * (2 : ℝ) ^ m * u) := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hθ_hi hθ_lo.le
    have hsin_sq_lb : (1 / 2 : ℝ) ≤ Real.sin (Real.pi * (2 : ℝ) ^ m * u) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hsin_lb 2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at h
      linarith
    have hsin_ub : Real.sin (Real.pi * u) ≤ Real.pi * u := Real.sin_le (by positivity)
    have hsin_pos : 0 < Real.sin (Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hF_lb : 1 / (2 * Real.pi ^ 2 * (2 : ℝ) ^ m * u ^ 2) ≤ fejerKernel (2 ^ m) u := by
      unfold fejerKernel
      have hne : (2 ^ m : ℕ) ≠ 0 := by positivity
      simp only [hne, ↓reduceIte]
      rw [norm_dirichlet_eAdd (2 ^ m) hu_pos hu_half]
      push_cast
      rw [div_pow, sq_abs]
      have hden_sq : Real.sin (Real.pi * u) ^ 2 ≤ (Real.pi * u) ^ 2 :=
        pow_le_pow_left₀ hsin_pos.le hsin_ub 2
      have hratio : (1 / 2 : ℝ) / (Real.pi * u) ^ 2 ≤
          Real.sin (Real.pi * (2 : ℝ) ^ m * u) ^ 2 / Real.sin (Real.pi * u) ^ 2 := by
        calc (1 / 2 : ℝ) / (Real.pi * u) ^ 2
            ≤ Real.sin (Real.pi * (2 : ℝ) ^ m * u) ^ 2 / (Real.pi * u) ^ 2 :=
                div_le_div_of_nonneg_right hsin_sq_lb (by positivity)
          _ ≤ Real.sin (Real.pi * (2 : ℝ) ^ m * u) ^ 2 / Real.sin (Real.pi * u) ^ 2 :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_sq
      have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 1 / (2 : ℝ) ^ m)
      have hlhs : 1 / (2 : ℝ) ^ m * ((1 / 2 : ℝ) / (Real.pi * u) ^ 2) =
          1 / (2 * Real.pi ^ 2 * (2 : ℝ) ^ m * u ^ 2) := by
        have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
        field_simp [h2m_ne, Real.pi_ne_zero, hu_pos.ne']
      linarith
    have hm_mem : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le_M)
    have h1 := hsingle m hm_mem
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hF_lb (by positivity : 0 ≤ (2 : ℝ) ^ m))
      (by positivity : 0 ≤ 4 * Real.pi ^ 2 / (J : ℝ) ^ 2)
    have hsimp : (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) *
        ((2 : ℝ) ^ m * (1 / (2 * Real.pi ^ 2 * (2 : ℝ) ^ m * u ^ 2))) =
        2 / ((J : ℝ) * u) ^ 2 := by
      have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
      field_simp [h2m_ne, Real.pi_ne_zero, hJpos.ne', hu_pos.ne']
      ring
    have hmin : min (1 : ℝ) (1 / ((J : ℝ) * u)) ^ 2 ≤ 2 / ((J : ℝ) * u) ^ 2 := by
      have hm1 : min (1 : ℝ) (1 / ((J : ℝ) * u)) ≤ 1 / ((J : ℝ) * u) := min_le_right _ _
      have hm0 : 0 ≤ min (1 : ℝ) (1 / ((J : ℝ) * u)) := le_min (by norm_num) (by positivity)
      have hsq := pow_le_pow_left₀ hm0 hm1 2
      rw [div_pow, one_pow] at hsq
      have hpos : 0 ≤ 1 / ((J : ℝ) * u) ^ 2 := by positivity
      have h2 : 1 / ((J : ℝ) * u) ^ 2 ≤ 2 / ((J : ℝ) * u) ^ 2 := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        norm_num
      exact le_trans hsq h2
    have hfin : 2 / ((J : ℝ) * u) ^ 2 ≤ dyadicFejer J t := by
      rw [← hsimp]
      exact le_trans hstep h1
    exact le_trans hmin hfin

-- =============================================================================
-- 2. Theorem 4.4 Core: Bilinear Weyl Cauchy–Schwarz Reduction (`thm:weyl-minor`)
-- =============================================================================

/-- **Theorem 4.4 Cauchy–Schwarz Reduction (`thm:weyl-minor`):**
    For any probability distribution `ν : Fin L₀ → ℝ` (`0 ≤ ν x`, `∑ ν = 1`) and any
    real phases `γ, η : ℝ`, the bilinear quadratic exponential sum
      `S_ν(γ, η) := ∑_{v₁, v₂} ν(v₁) ν(v₂) e(γ(v₁ + v₂)² + η(v₁ + v₂))`
    satisfies
      `‖S_ν(γ, η)‖² ≤ ∑_{v₂, v₂'} ν(v₂) ν(v₂') ‖∑_{v₁} ν(v₁) e(2 γ (v₂ - v₂') v₁)‖`. -/
theorem bilinear_weyl_cauchy_schwarz {L₀ : ℕ}
    (ν : Fin L₀ → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x : Fin L₀, ν x = 1)
    (γ η : ℝ) :
    ‖∑ v₁ : Fin L₀, ∑ v₂ : Fin L₀,
        ((ν v₁ * ν v₂ : ℝ) : ℂ) *
          eAdd (γ * ((v₁.val : ℝ) + (v₂.val : ℝ)) ^ 2 + η * ((v₁.val : ℝ) + (v₂.val : ℝ)))‖ ^ 2 ≤
      ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
        (ν v₂ * ν v₂') *
          ‖∑ v₁ : Fin L₀, (ν v₁ : ℂ) *
            eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ))‖ := by
  -- Factor out e(γ v₁² + η v₁) (norm 1) for each v₁
  let g : Fin L₀ → ℂ := fun v₁ =>
    ∑ v₂ : Fin L₀, (ν v₂ : ℂ) *
      eAdd (γ * (v₂.val : ℝ) ^ 2 + η * (v₂.val : ℝ)) *
      eAdd (2 * γ * (v₁.val : ℝ) * (v₂.val : ℝ))
  have hfactor : ∑ v₁ : Fin L₀, ∑ v₂ : Fin L₀,
      ((ν v₁ * ν v₂ : ℝ) : ℂ) *
        eAdd (γ * ((v₁.val : ℝ) + (v₂.val : ℝ)) ^ 2 + η * ((v₁.val : ℝ) + (v₂.val : ℝ))) =
      ∑ v₁ : Fin L₀, (ν v₁ : ℂ) * eAdd (γ * (v₁.val : ℝ) ^ 2 + η * (v₁.val : ℝ)) * g v₁ := by
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    dsimp only [g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    have hexp : γ * ((v₁.val : ℝ) + (v₂.val : ℝ)) ^ 2 + η * ((v₁.val : ℝ) + (v₂.val : ℝ)) =
        (γ * (v₁.val : ℝ) ^ 2 + η * (v₁.val : ℝ)) +
        ((γ * (v₂.val : ℝ) ^ 2 + η * (v₂.val : ℝ)) + 2 * γ * (v₁.val : ℝ) * (v₂.val : ℝ)) := by
      ring
    rw [hexp, eAdd_add, eAdd_add, eAdd_add, Complex.ofReal_mul]
    ring
  have heAdd_norm : ∀ x : ℝ, ‖eAdd x‖ = 1 := by
    intro x
    unfold eAdd
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    rw [hexp]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
  -- Triangle inequality + Cauchy-Schwarz in v₁ with weights √(ν v₁)
  have htri : ‖∑ v₁ : Fin L₀, (ν v₁ : ℂ) * eAdd (γ * (v₁.val : ℝ) ^ 2 + η * (v₁.val : ℝ)) * g v₁‖ ≤
      ∑ v₁ : Fin L₀, Real.sqrt (ν v₁) * (Real.sqrt (ν v₁) * ‖g v₁‖) := by
    calc ‖∑ v₁ : Fin L₀, (ν v₁ : ℂ) * eAdd (γ * (v₁.val : ℝ) ^ 2 + η * (v₁.val : ℝ)) * g v₁‖
        ≤ ∑ v₁ : Fin L₀, ‖(ν v₁ : ℂ) * eAdd (γ * (v₁.val : ℝ) ^ 2 + η * (v₁.val : ℝ)) * g v₁‖ :=
            norm_sum_le _ _
      _ = ∑ v₁ : Fin L₀, Real.sqrt (ν v₁) * (Real.sqrt (ν v₁) * ‖g v₁‖) := by
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν_nn v₁),
              heAdd_norm, mul_one, ← mul_assoc, Real.mul_self_sqrt (hν_nn v₁)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v₁ : Fin L₀ => Real.sqrt (ν v₁))
    (fun v₁ : Fin L₀ => Real.sqrt (ν v₁) * ‖g v₁‖)
  have hsum1 : ∑ v₁ : Fin L₀, (Real.sqrt (ν v₁)) ^ 2 = 1 := by
    calc ∑ v₁ : Fin L₀, (Real.sqrt (ν v₁)) ^ 2
        = ∑ v₁ : Fin L₀, ν v₁ := Finset.sum_congr rfl fun v₁ _ => Real.sq_sqrt (hν_nn v₁)
      _ = 1 := hν_sum
  have hsum2 : ∑ v₁ : Fin L₀, (Real.sqrt (ν v₁) * ‖g v₁‖) ^ 2 = ∑ v₁ : Fin L₀, ν v₁ * ‖g v₁‖ ^ 2 := by
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [mul_pow, Real.sq_sqrt (hν_nn v₁)]
  rw [hsum1, one_mul, hsum2] at hcs
  -- Expand ∑ v₁, ν v₁ * ‖g v₁‖² as Re(∑ v₂, v₂', ν v₂ ν v₂' * phase(v₂, v₂') * ∑ v₁, ν v₁ e(2γ(v₂ - v₂')v₁))
  have hexpand : ∑ v₁ : Fin L₀, ν v₁ * ‖g v₁‖ ^ 2 =
      (∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
        ((ν v₂ * ν v₂' : ℝ) : ℂ) *
          eAdd (γ * ((v₂.val : ℝ) ^ 2 - (v₂'.val : ℝ) ^ 2) + η * ((v₂.val : ℝ) - (v₂'.val : ℝ))) *
          (∑ v₁ : Fin L₀, (ν v₁ : ℂ) * eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ)))).re := by
    have hmul_conj : ∀ w : ℂ, ‖w‖ ^ 2 = (w * conj w).re := fun w => by
      rw [Complex.sq_norm, Complex.mul_conj, Complex.ofReal_re]
    have hstep1 : ∀ v₁ : Fin L₀, ν v₁ * ‖g v₁‖ ^ 2 =
        (∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
          ((ν v₁ * (ν v₂ * ν v₂') : ℝ) : ℂ) *
            eAdd (γ * ((v₂.val : ℝ) ^ 2 - (v₂'.val : ℝ) ^ 2) + η * ((v₂.val : ℝ) - (v₂'.val : ℝ))) *
            eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ))).re := by
      intro v₁
      rw [hmul_conj]
      have hre_mul : ν v₁ * (g v₁ * conj (g v₁)).re = ((ν v₁ : ℂ) * (g v₁ * conj (g v₁))).re := by
        simp [Complex.mul_re]
      rw [hre_mul]
      apply congrArg Complex.re
      dsimp only [g]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂' _ => ?_
      have hconj_e : ∀ x : ℝ, conj (eAdd x) = eAdd (-x) := fun x => by
        unfold eAdd
        rw [← Complex.exp_conj]
        congr 1
        simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      have hterm :
          (ν v₁ : ℂ) *
            ((ν v₂ : ℂ) * eAdd (γ * (v₂.val : ℝ) ^ 2 + η * (v₂.val : ℝ)) *
              eAdd (2 * γ * (v₁.val : ℝ) * (v₂.val : ℝ)) *
            conj ((ν v₂' : ℂ) * eAdd (γ * (v₂'.val : ℝ) ^ 2 + η * (v₂'.val : ℝ)) *
              eAdd (2 * γ * (v₁.val : ℝ) * (v₂'.val : ℝ)))) =
          ((ν v₁ * (ν v₂ * ν v₂') : ℝ) : ℂ) *
            eAdd (γ * ((v₂.val : ℝ) ^ 2 - (v₂'.val : ℝ) ^ 2) + η * ((v₂.val : ℝ) - (v₂'.val : ℝ))) *
            eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ)) := by
        simp only [map_mul, Complex.conj_ofReal, hconj_e]
        have hprod_e :
            eAdd (γ * (v₂.val : ℝ) ^ 2 + η * (v₂.val : ℝ)) *
            eAdd (2 * γ * (v₁.val : ℝ) * (v₂.val : ℝ)) *
            (eAdd (-(γ * (v₂'.val : ℝ) ^ 2 + η * (v₂'.val : ℝ))) *
             eAdd (-(2 * γ * (v₁.val : ℝ) * (v₂'.val : ℝ)))) =
            eAdd (γ * ((v₂.val : ℝ) ^ 2 - (v₂'.val : ℝ) ^ 2) + η * ((v₂.val : ℝ) - (v₂'.val : ℝ))) *
            eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ)) := by
          rw [← eAdd_add, ← eAdd_add, ← eAdd_add, ← eAdd_add]
          congr 1; ring
        rw [Complex.ofReal_mul, Complex.ofReal_mul]
        calc (ν v₁ : ℂ) *
              ((ν v₂ : ℂ) * eAdd (γ * (v₂.val : ℝ) ^ 2 + η * (v₂.val : ℝ)) *
                eAdd (2 * γ * (v₁.val : ℝ) * (v₂.val : ℝ)) *
              ((ν v₂' : ℂ) * eAdd (-(γ * (v₂'.val : ℝ) ^ 2 + η * (v₂'.val : ℝ))) *
                eAdd (-(2 * γ * (v₁.val : ℝ) * (v₂'.val : ℝ)))))
            = (ν v₁ : ℂ) * ((ν v₂ : ℂ) * (ν v₂' : ℂ)) *
                (eAdd (γ * (v₂.val : ℝ) ^ 2 + η * (v₂.val : ℝ)) *
                 eAdd (2 * γ * (v₁.val : ℝ) * (v₂.val : ℝ)) *
                 (eAdd (-(γ * (v₂'.val : ℝ) ^ 2 + η * (v₂'.val : ℝ))) *
                  eAdd (-(2 * γ * (v₁.val : ℝ) * (v₂'.val : ℝ))))) := by ring
          _ = (ν v₁ : ℂ) * ((ν v₂ : ℂ) * (ν v₂' : ℂ)) *
                eAdd (γ * ((v₂.val : ℝ) ^ 2 - (v₂'.val : ℝ) ^ 2) + η * ((v₂.val : ℝ) - (v₂'.val : ℝ))) *
                eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ)) := by
                rw [hprod_e]; ring
      exact hterm
    rw [Finset.sum_congr rfl fun v₁ _ => hstep1 v₁, ← Complex.re_sum]
    apply congrArg Complex.re
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  -- Bound Re(∑) ≤ ∑ ‖term‖
  have hre_le : ∑ v₁ : Fin L₀, ν v₁ * ‖g v₁‖ ^ 2 ≤
      ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
        (ν v₂ * ν v₂') *
          ‖∑ v₁ : Fin L₀, (ν v₁ : ℂ) *
            eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ))‖ := by
    rw [hexpand]
    calc _
        ≤ ‖∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
            ((ν v₂ * ν v₂' : ℝ) : ℂ) *
              eAdd (γ * ((v₂.val : ℝ) ^ 2 - (v₂'.val : ℝ) ^ 2) + η * ((v₂.val : ℝ) - (v₂'.val : ℝ))) *
              (∑ v₁ : Fin L₀, (ν v₁ : ℂ) * eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ)))‖ :=
            Complex.re_le_norm _
      _ ≤ ∑ v₂ : Fin L₀, ‖∑ v₂' : Fin L₀,
            ((ν v₂ * ν v₂' : ℝ) : ℂ) *
              eAdd (γ * ((v₂.val : ℝ) ^ 2 - (v₂'.val : ℝ) ^ 2) + η * ((v₂.val : ℝ) - (v₂'.val : ℝ))) *
              (∑ v₁ : Fin L₀, (ν v₁ : ℂ) * eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ)))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
            ‖((ν v₂ * ν v₂' : ℝ) : ℂ) *
              eAdd (γ * ((v₂.val : ℝ) ^ 2 - (v₂'.val : ℝ) ^ 2) + η * ((v₂.val : ℝ) - (v₂'.val : ℝ))) *
              (∑ v₁ : Fin L₀, (ν v₁ : ℂ) * eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ)))‖ :=
            Finset.sum_le_sum fun v₂ _ => norm_sum_le _ _
      _ = ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
            (ν v₂ * ν v₂') *
              ‖∑ v₁ : Fin L₀, (ν v₁ : ℂ) *
                eAdd (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)) * (v₁.val : ℝ))‖ := by
            refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₂' _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (hν_nn v₂) (hν_nn v₂')), heAdd_norm, mul_one]
  rw [hfactor]
  exact le_trans (le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs) hre_le

-- =============================================================================
-- 3. Lemma 4.2 (`lem:fourier-repl`): Discrete Fourier Inversion & Replacement
-- =============================================================================

/-- Discrete Fourier coefficient on `Fin L₀` (`ZMod L₀`):
    `f̂(ξ) := (1 / L₀) ∑_{n : Fin L₀} f(n) · e(-ξ n / L₀)`. -/
noncomputable def dftCoeff {L₀ : ℕ} (f : Fin L₀ → ℂ) (ξ : Fin L₀) : ℂ :=
  (1 / (L₀ : ℂ)) * ∑ n : Fin L₀, f n * eAdd (-((ξ.val : ℝ) * (n.val : ℝ) / (L₀ : ℝ)))

/-- Zero-frequency coefficient equals the uniform mean `(1 / L₀) ∑_n f(n)`. -/
lemma dftCoeff_zero {L₀ : ℕ} (hL₀ : 0 < L₀) (f : Fin L₀ → ℂ) :
    dftCoeff f ⟨0, hL₀⟩ = (1 / (L₀ : ℂ)) * ∑ n : Fin L₀, f n := by
  unfold dftCoeff
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [eAdd]

/-- Additive character orthogonality on `Fin L₀`. -/
lemma sum_eAdd_fin_orth {L₀ : ℕ} (hL₀ : 0 < L₀) (m n : Fin L₀) :
    ∑ ξ : Fin L₀,
      eAdd ((ξ.val : ℝ) * (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℝ) / (L₀ : ℝ)) =
      if m = n then (L₀ : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, eAdd,
      Complex.ofReal_zero, Complex.exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hmn, ↓reduceIte]
    have hval_ne : m.val ≠ n.val := fun h => hmn (Fin.ext h)
    set c : ℤ := (n.val : ℤ) - (m.val : ℤ)
    have hndvd : ¬ ((L₀ : ℤ) ∣ c) := by
      rintro ⟨k, hk⟩
      have hm_lt : m.val < L₀ := m.isLt
      have hn_lt : n.val < L₀ := n.isLt
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
    have hrange :
        ∑ ξ : Fin L₀, eAdd ((ξ.val : ℝ) * (c : ℝ) / (L₀ : ℝ)) =
        ∑ s ∈ Finset.range L₀, eAdd ((c : ℝ) * (s : ℝ) / (L₀ : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun s => eAdd ((s : ℝ) * (c : ℝ) / (L₀ : ℝ)))]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm (s : ℝ) (c : ℝ)]
    rw [hrange]
    exact sum_eAdd_range_eq_zero hL₀ hndvd

/-- **Discrete Fourier Inversion on `Fin L₀` (`ZMod L₀`):**
    For `L₀ > 0`, `f : Fin L₀ → ℂ`, and every `n : Fin L₀`,
      `f n = ∑ ξ : Fin L₀, dftCoeff f ξ * eAdd (ξ n / L₀)`. -/
theorem dft_inversion {L₀ : ℕ} (hL₀ : 0 < L₀) (f : Fin L₀ → ℂ) (n : Fin L₀) :
    f n = ∑ ξ : Fin L₀, dftCoeff f ξ * eAdd ((ξ.val : ℝ) * (n.val : ℝ) / (L₀ : ℝ)) := by
  have hL₀C : (L₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold dftCoeff
  have h1 :
      ∑ ξ : Fin L₀,
        (1 / (L₀ : ℂ)) * (∑ m : Fin L₀, f m * eAdd (-((ξ.val : ℝ) * (m.val : ℝ) / (L₀ : ℝ)))) *
          eAdd ((ξ.val : ℝ) * (n.val : ℝ) / (L₀ : ℝ)) =
      (1 / (L₀ : ℂ)) * ∑ m : Fin L₀, f m *
        ∑ ξ : Fin L₀,
          eAdd ((ξ.val : ℝ) * (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℝ) / (L₀ : ℝ)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hinner : ∀ ξ : Fin L₀,
        (∑ m : Fin L₀, f m * eAdd (-((ξ.val : ℝ) * (m.val : ℝ) / (L₀ : ℝ)))) *
          eAdd ((ξ.val : ℝ) * (n.val : ℝ) / (L₀ : ℝ)) =
        ∑ m : Fin L₀, f m *
          eAdd ((ξ.val : ℝ) * (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℝ) / (L₀ : ℝ)) := by
      intro ξ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_assoc, ← eAdd_add]
      congr 2
      push_cast
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  rw [h1]
  have h2 :
      ∑ m : Fin L₀, f m *
        ∑ ξ : Fin L₀,
          eAdd ((ξ.val : ℝ) * (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℝ) / (L₀ : ℝ)) =
      f n * (L₀ : ℂ) := by
    have h3 :
        ∑ m : Fin L₀, f m *
          ∑ ξ : Fin L₀,
            eAdd ((ξ.val : ℝ) * (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℝ) / (L₀ : ℝ)) =
        ∑ m : Fin L₀, if m = n then f m * (L₀ : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sum_eAdd_fin_orth hL₀ m n]
      split_ifs <;> simp
    rw [h3]
    simp
  rw [h2]
  field_simp [hL₀C]

/-- **Lemma 4.2 (`lem:fourier-repl`) — Discrete Fourier Replacement on `Fin L₀` (`ZMod L₀`):**
    If `ν : Fin L₀ → ℝ` has total mass `∑ v, ν v = 1` and Fourier bias at most `δ`
    on every non-zero frequency `ξ.val ≠ 0`, then for every `f : Fin L₀ → ℂ`,
      `‖(∑ v, (ν v : ℂ) * f v) - dftCoeff f ⟨0, hL₀⟩‖
       ≤ δ * ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin L₀ => ξ.val ≠ 0), ‖dftCoeff f ξ‖`. -/
theorem fourier_replacement_bound {L₀ : ℕ} (hL₀ : 0 < L₀)
    (ν : Fin L₀ → ℝ) (hν_sum : ∑ v : Fin L₀, ν v = 1)
    (δ : ℝ)
    (hbias : ∀ ξ : Fin L₀, ξ.val ≠ 0 →
      ‖∑ v : Fin L₀, (ν v : ℂ) * eAdd ((ξ.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ))‖ ≤ δ)
    (f : Fin L₀ → ℂ) :
    ‖(∑ v : Fin L₀, (ν v : ℂ) * f v) - dftCoeff f ⟨0, hL₀⟩‖ ≤
      δ * ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin L₀ => ξ.val ≠ 0), ‖dftCoeff f ξ‖ := by
  have hexp :
      ∑ v : Fin L₀, (ν v : ℂ) * f v =
      ∑ ξ : Fin L₀, dftCoeff f ξ *
        (∑ v : Fin L₀, (ν v : ℂ) * eAdd ((ξ.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ))) := by
    calc ∑ v : Fin L₀, (ν v : ℂ) * f v
        = ∑ v : Fin L₀, (ν v : ℂ) *
            (∑ ξ : Fin L₀, dftCoeff f ξ * eAdd ((ξ.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ))) := by
              refine Finset.sum_congr rfl fun v _ => by rw [← dft_inversion hL₀ f v]
      _ = ∑ v : Fin L₀, ∑ ξ : Fin L₀,
            dftCoeff f ξ * ((ν v : ℂ) * eAdd ((ξ.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ))) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ξ _ => by ring
      _ = ∑ ξ : Fin L₀, ∑ v : Fin L₀,
            dftCoeff f ξ * ((ν v : ℂ) * eAdd ((ξ.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ))) :=
              Finset.sum_comm
      _ = ∑ ξ : Fin L₀, dftCoeff f ξ *
            (∑ v : Fin L₀, (ν v : ℂ) * eAdd ((ξ.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ))) := by
              refine Finset.sum_congr rfl fun ξ _ => by rw [← Finset.mul_sum]
  set zeroFin : Fin L₀ := ⟨0, hL₀⟩
  have herase : Finset.univ.erase zeroFin = Finset.univ.filter (fun ξ : Fin L₀ => ξ.val ≠ 0) := by
    ext ξ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, ne_eq]
    constructor
    · intro h h0
      exact h (Fin.ext h0)
    · intro h heq
      exact h (congrArg Fin.val heq)
  have hsplit :
      (∑ v : Fin L₀, (ν v : ℂ) * f v) - dftCoeff f zeroFin =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin L₀ => ξ.val ≠ 0),
        dftCoeff f ξ * (∑ v : Fin L₀, (ν v : ℂ) * eAdd ((ξ.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ))) := by
    rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ zeroFin), herase]
    have h0term :
        dftCoeff f zeroFin *
          (∑ v : Fin L₀, (ν v : ℂ) * eAdd ((zeroFin.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ))) =
        dftCoeff f zeroFin := by
      have hsum1 : ∑ v : Fin L₀, (ν v : ℂ) * eAdd ((zeroFin.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ)) = 1 := by
        have hcongr :
            ∑ v : Fin L₀, (ν v : ℂ) * eAdd ((zeroFin.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ)) =
            ∑ v : Fin L₀, (ν v : ℂ) := by
          refine Finset.sum_congr rfl fun v _ => by simp [zeroFin, eAdd]
        rw [hcongr, ← Complex.ofReal_sum, hν_sum, Complex.ofReal_one]
      rw [hsum1, mul_one]
    rw [h0term]
    ring
  rw [hsplit]
  calc ‖∑ ξ ∈ Finset.univ.filter (fun ξ : Fin L₀ => ξ.val ≠ 0),
          dftCoeff f ξ * (∑ v : Fin L₀, (ν v : ℂ) * eAdd ((ξ.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ)))‖
      ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin L₀ => ξ.val ≠ 0),
          ‖dftCoeff f ξ * (∑ v : Fin L₀, (ν v : ℂ) * eAdd ((ξ.val : ℝ) * (v.val : ℝ) / (L₀ : ℝ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin L₀ => ξ.val ≠ 0), ‖dftCoeff f ξ‖ * δ := by
        refine Finset.sum_le_sum fun ξ hξ => ?_
        have hne : ξ.val ≠ 0 := (Finset.mem_filter.mp hξ).2
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbias ξ hne) (norm_nonneg _)
    _ = δ * ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin L₀ => ξ.val ≠ 0), ‖dftCoeff f ξ‖ := by
        rw [← Finset.sum_mul, mul_comm]

-- =============================================================================
-- 4. Theorem 4.4 Second Step: Exact Dyadic Fejér Fourier Expansion & Bound
-- =============================================================================

/-- **Exact Fourier-series expansion of `dyadicFejer J t` (Lemma 4.3):**
    For every `J : ℕ` (`M := Nat.clog 2 J`) and `t : ℝ`,
      `dyadicFejer J t = (∑_{|j| < 2^M} dyadicFejerCoeff J j · e(j t)).re`. -/
theorem dyadicFejer_eq_fourier_sum (J : ℕ) (t : ℝ) :
    let M := Nat.clog 2 J
    dyadicFejer J t =
      (∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
        (dyadicFejerCoeff J j : ℂ) * eAdd ((j : ℝ) * t)).re := by
  intro M
  unfold dyadicFejer dyadicFejerCoeff
  dsimp only
  have h1 : ∀ m ∈ Finset.range (M + 1),
      (2 : ℝ) ^ m * fejerKernel (2 ^ m) t =
      ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
        (if j.natAbs < 2 ^ m then (2 : ℝ) ^ m * (1 - (|j| : ℝ) / (2 : ℝ) ^ m) else 0) *
          (eAdd ((j : ℝ) * t)).re := by
    intro m hm
    have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow_le : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hm_le
    rw [fejerKernel_eq_fourier (2 ^ m) (by positivity) t, Complex.re_sum, Finset.mul_sum]
    have hfilt : (Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ)).filter
        (fun j : ℤ => j.natAbs < 2 ^ m) =
        Finset.Ioo (-((2 ^ m : ℕ) : ℤ)) ((2 ^ m : ℕ) : ℤ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ioo]
      omega
    rw [← hfilt]
    have hsum_ite :
        ∑ j ∈ (Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ)).filter
          (fun j : ℤ => j.natAbs < 2 ^ m),
          (2 : ℝ) ^ m *
            (((1 - (|j| : ℝ) / ((2 ^ m : ℕ) : ℝ) : ℝ) : ℂ) * eAdd ((j : ℝ) * t)).re =
        ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
          (if j.natAbs < 2 ^ m then (2 : ℝ) ^ m * (1 - (|j| : ℝ) / (2 : ℝ) ^ m) else 0) *
            (eAdd ((j : ℝ) * t)).re := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        push_cast
        ring
      · simp
    exact hsum_ite
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- **Exact Bilinear Expectation of `dyadicFejer` as a Non-Negative Fourier Sum (Theorem 4.4):**
    For any real weights `ν : Fin L₀ → ℝ`, `J : ℕ` (`M := Nat.clog 2 J`), and `γ : ℝ`,
      `∑_{v₂, v₂'} ν(v₂) ν(v₂') Φ_J(2γ(v₂ - v₂'))
       = ∑_{|j| < 2^M} c_j ‖∑_{v₂} ν(v₂) e(2jγ v₂)‖²`. -/
theorem expect_dyadicFejer_eq_fourier_sum {L₀ : ℕ}
    (ν : Fin L₀ → ℝ) (J : ℕ) (γ : ℝ) :
    let M := Nat.clog 2 J
    ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
        (ν v₂ * ν v₂') * dyadicFejer J (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))) =
      ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
        dyadicFejerCoeff J j *
          ‖∑ v₂ : Fin L₀, (ν v₂ : ℂ) * eAdd (2 * (j : ℝ) * γ * (v₂.val : ℝ))‖ ^ 2 := by
  intro M
  have hfreq : ∀ j : ℤ,
      ‖∑ v₂ : Fin L₀, (ν v₂ : ℂ) * eAdd (2 * (j : ℝ) * γ * (v₂.val : ℝ))‖ ^ 2 =
      ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
        (ν v₂ * ν v₂') * (eAdd ((j : ℝ) * (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))))).re := by
    intro j
    set S : ℂ := ∑ v₂ : Fin L₀, (ν v₂ : ℂ) * eAdd (2 * (j : ℝ) * γ * (v₂.val : ℝ))
    have hmul_conj : ‖S‖ ^ 2 = (S * conj S).re := by
      rw [Complex.sq_norm, Complex.mul_conj, Complex.ofReal_re]
    rw [hmul_conj]
    have hconj_e : ∀ x : ℝ, conj (eAdd x) = eAdd (-x) := fun x => by
      unfold eAdd
      rw [← Complex.exp_conj]
      congr 1
      simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    have hexpS :
        S * conj S =
        ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
          ((ν v₂ * ν v₂' : ℝ) : ℂ) *
            eAdd ((j : ℝ) * (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)))) := by
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂' _ => ?_
      simp only [map_mul, Complex.conj_ofReal, hconj_e, Complex.ofReal_mul]
      have hcomb :
          eAdd (2 * (j : ℝ) * γ * (v₂.val : ℝ)) * eAdd (-(2 * (j : ℝ) * γ * (v₂'.val : ℝ))) =
          eAdd ((j : ℝ) * (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)))) := by
        rw [← eAdd_add]
        congr 1; ring
      calc (ν v₂ : ℂ) * eAdd (2 * (j : ℝ) * γ * (v₂.val : ℝ)) *
            ((ν v₂' : ℂ) * eAdd (-(2 * (j : ℝ) * γ * (v₂'.val : ℝ))))
          = (ν v₂ : ℂ) * (ν v₂' : ℂ) *
              (eAdd (2 * (j : ℝ) * γ * (v₂.val : ℝ)) * eAdd (-(2 * (j : ℝ) * γ * (v₂'.val : ℝ)))) := by
            ring
        _ = (ν v₂ : ℂ) * (ν v₂' : ℂ) *
              eAdd ((j : ℝ) * (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)))) := by rw [hcomb]
    rw [hexpS, Complex.re_sum]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun v₂' _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Expand LHS using dyadicFejer_eq_fourier and commute sums
  calc ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
        (ν v₂ * ν v₂') * dyadicFejer J (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ)))
      = ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
          ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
            dyadicFejerCoeff J j *
              ((ν v₂ * ν v₂') * (eAdd ((j : ℝ) * (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))))).re) := by
          refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₂' _ => ?_
          rw [dyadicFejer_eq_fourier_sum J (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))), Complex.re_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring
    _ = ∑ v₂ : Fin L₀, ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
          ∑ v₂' : Fin L₀,
            dyadicFejerCoeff J j *
              ((ν v₂ * ν v₂') * (eAdd ((j : ℝ) * (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))))).re) := by
          refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_comm
    _ = ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
          ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
            dyadicFejerCoeff J j *
              ((ν v₂ * ν v₂') * (eAdd ((j : ℝ) * (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))))).re) :=
          Finset.sum_comm
    _ = ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
          dyadicFejerCoeff J j *
            ‖∑ v₂ : Fin L₀, (ν v₂ : ℂ) * eAdd (2 * (j : ℝ) * γ * (v₂.val : ℝ))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hfreq j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          rw [Finset.mul_sum]

/-- **Theorem 4.4 Second Step (`thm:weyl-minor`, Cauchy–Schwarz + Dyadic Fejér Bound):**
    For any probability distribution `ν : Fin L₀ → ℝ`, `J ≥ 2` (`M := Nat.clog 2 J`), and `γ : ℝ`,
      `(∑_{v₂, v₂'} ν(v₂) ν(v₂') · (if ‖2γ(v₂ - v₂')‖ = 0 then 1 else min(1, 1 / (J ‖2γ(v₂ - v₂')‖))))²
       ≤ ∑_{|j| < 2^M} c_j · ‖∑_{v₂} ν(v₂) e(2 j γ v₂)‖²`. -/
theorem bilinear_weyl_fejer_step {L₀ : ℕ}
    (ν : Fin L₀ → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x : Fin L₀, ν x = 1)
    (J : ℕ) (hJ : 2 ≤ J) (γ : ℝ) :
    let M := Nat.clog 2 J
    (∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
        (ν v₂ * ν v₂') *
          (if distToInt (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))) = 0 then (1 : ℝ)
           else min (1 : ℝ) (1 / ((J : ℝ) * distToInt (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))))))) ^ 2 ≤
      ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
        dyadicFejerCoeff J j *
          ‖∑ v₂ : Fin L₀, (ν v₂ : ℂ) * eAdd (2 * (j : ℝ) * γ * (v₂.val : ℝ))‖ ^ 2 := by
  intro M
  set f : Fin L₀ × Fin L₀ → ℝ := fun p =>
    if distToInt (2 * γ * ((p.1.val : ℝ) - (p.2.val : ℝ))) = 0 then (1 : ℝ)
    else min (1 : ℝ) (1 / ((J : ℝ) * distToInt (2 * γ * ((p.1.val : ℝ) - (p.2.val : ℝ)))))
  set P : Fin L₀ × Fin L₀ → ℝ := fun p => ν p.1 * ν p.2
  have hP_nn : ∀ p, 0 ≤ P p := fun p => mul_nonneg (hν_nn p.1) (hν_nn p.2)
  have hP_sum : ∑ p : Fin L₀ × Fin L₀, P p = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀, ν v₂ * ν v₂' =
        (∑ v₂ : Fin L₀, ν v₂) * (∑ v₂' : Fin L₀, ν v₂') := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₂ _ => by rw [Finset.mul_sum]
    rw [h1, hν_sum, mul_one]
  -- Cauchy-Schwarz: (∑ P p * f p)^2 ≤ (∑ P p) * (∑ P p * (f p)^2) = ∑ P p * (f p)^2
  have hcs_step :
      (∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀, (ν v₂ * ν v₂') * f (v₂, v₂')) ^ 2 ≤
      ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀, (ν v₂ * ν v₂') * (f (v₂, v₂')) ^ 2 := by
    have hrew1 : ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀, (ν v₂ * ν v₂') * f (v₂, v₂') =
        ∑ p : Fin L₀ × Fin L₀, Real.sqrt (P p) * (Real.sqrt (P p) * f p) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₂' _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hP_nn (v₂, v₂'))]
    have hrew2 : ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀, (ν v₂ * ν v₂') * (f (v₂, v₂')) ^ 2 =
        ∑ p : Fin L₀ × Fin L₀, (Real.sqrt (P p) * f p) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₂' _ => ?_
      rw [mul_pow, Real.sq_sqrt (hP_nn (v₂, v₂'))]
    rw [hrew1, hrew2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L₀ × Fin L₀))
      (fun p => Real.sqrt (P p)) (fun p => Real.sqrt (P p) * f p)
    have hsqP : ∑ p : Fin L₀ × Fin L₀, (Real.sqrt (P p)) ^ 2 = 1 := by
      calc ∑ p : Fin L₀ × Fin L₀, (Real.sqrt (P p)) ^ 2
          = ∑ p : Fin L₀ × Fin L₀, P p := Finset.sum_congr rfl fun p _ => Real.sq_sqrt (hP_nn p)
        _ = 1 := hP_sum
    rw [hsqP, one_mul] at hcs
    exact hcs
  have hfejer_le :
      ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀, (ν v₂ * ν v₂') * (f (v₂, v₂')) ^ 2 ≤
      ∑ v₂ : Fin L₀, ∑ v₂' : Fin L₀,
        (ν v₂ * ν v₂') * dyadicFejer J (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))) := by
    refine Finset.sum_le_sum fun v₂ _ => Finset.sum_le_sum fun v₂' _ => ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hν_nn v₂) (hν_nn v₂'))
    have hfsq : (f (v₂, v₂')) ^ 2 =
        if distToInt (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))) = 0 then (1 : ℝ)
        else min (1 : ℝ) (1 / ((J : ℝ) * distToInt (2 * γ * ((v₂.val : ℝ) - (v₂'.val : ℝ))))) ^ 2 := by
      simp only [f]
      split_ifs <;> simp
    rw [hfsq]
    exact dyadicFejer_pointwise_lower_bound J hJ _
  rw [← expect_dyadicFejer_eq_fourier_sum ν J γ]
  exact le_trans hcs_step hfejer_le

end AlmostAllL12
