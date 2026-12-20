/-
  WorstCaseL13/ChebyshevInterlacing.lean
  ====================================================================
  Pillar 4 of Construction W1-B (Audit 2 Core):
  Exact Chebyshev + Perturbed Chebyshev Trigonometric Interlacing,
  Derivative Floor, and Root Separation for ALL `d ≥ 3`.

  Let `P₁(cos θ) = T_d(cos θ) = cos(d θ)` and
  `Q_d(cos θ) = T_d(cos θ) + (1/2) T_{d-1}(cos θ) = cos(d θ) + (1/2) cos((d - 1) θ)`.
  We prove for all `d ≥ 3`:
    1. Bridge to Mathlib's `Polynomial.Chebyshev.T ℝ`:
       `(T ℝ d + C (1/2) * T ℝ (d - 1)).eval (cos θ) = qTheta d θ`.
    2. Extrema Sign Alternation: at `τ_k = k π / d`,
       `(-1)^k * qTheta d τ_k ≥ 1/2`.
    3. IVT Root Existence & Strict Interlacing: for every `j ∈ {1, ..., d}`,
       there exists `φ_j ∈ (τ_{j-1}, τ_j)` with `qTheta d φ_j = 0`, giving `d`
       pairwise distinct real roots `cos φ_j ∈ (-1, 1)`.
    4. Exact Identity at Chebyshev Roots `θ_j = (2j - 1) π / (2 d)`:
       `qTheta d θ_j = (1 / 2) * (-1)^(j - 1) * sin θ_j`.
    5. Exact Derivative Floor at every root `φ` of `qTheta d`:
       `|qThetaDeriv d φ| ≥ ((√3 - 1) / 2) * d`.
    6. Exact Derivative Upper Bound `|qThetaDeriv d θ| ≤ (3 / 2) * d` and
       MVT Separation Floors:
         `|φ - θ_j| ≥ sin θ_j / (3 * d)` and `|φ - τ_k| ≥ 1 / (3 * d)`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

namespace WorstCaseL13

/-- Perturbed Chebyshev polynomial `Q_d(x) = T_d(x) + (1/2) T_{d-1}(x)` in `ℝ[X]`. -/
noncomputable def chebyshevQPoly (d : ℕ) : Polynomial ℝ :=
  Polynomial.Chebyshev.T ℝ (d : ℤ) +
    Polynomial.C (1 / 2 : ℝ) * Polynomial.Chebyshev.T ℝ ((d - 1 : ℕ) : ℤ)

/-- Trigonometric form `q_d(θ) = cos(d θ) + (1/2) cos((d - 1) θ)`. -/
noncomputable def qTheta (d : ℕ) (θ : ℝ) : ℝ :=
  Real.cos ((d : ℝ) * θ) + (1 / 2 : ℝ) * Real.cos (((d - 1 : ℕ) : ℝ) * θ)

/-- Exact derivative `q_d'(θ) = -d sin(d θ) - ((d - 1)/2) sin((d - 1) θ)`. -/
noncomputable def qThetaDeriv (d : ℕ) (θ : ℝ) : ℝ :=
  -(d : ℝ) * Real.sin ((d : ℝ) * θ) -
    (1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) * Real.sin (((d - 1 : ℕ) : ℝ) * θ)

/-- Chebyshev extremum angle `τ_k = k π / d`. -/
noncomputable def chebExtremum (d k : ℕ) : ℝ :=
  (k : ℝ) * Real.pi / (d : ℝ)

/-- Chebyshev root angle `θ_j = (2 j - 1) π / (2 d)` (1-indexed for `1 ≤ j ≤ d`). -/
noncomputable def chebRoot (d j : ℕ) : ℝ :=
  ((2 * j - 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ))

/-! ### 1. Polynomial-to-Trigonometric Bridge & Differentiability -/

theorem chebyshevQPoly_eval_cos (d : ℕ) (θ : ℝ) :
    (chebyshevQPoly d).eval (Real.cos θ) = qTheta d θ := by
  simp only [chebyshevQPoly, qTheta, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]

theorem hasDerivAt_qTheta (d : ℕ) (θ : ℝ) :
    HasDerivAt (qTheta d) (qThetaDeriv d θ) θ := by
  have h1 : HasDerivAt (fun t => Real.cos ((d : ℝ) * t))
      (-Real.sin ((d : ℝ) * θ) * (d : ℝ)) θ := by
    have hm : HasDerivAt (fun t => (d : ℝ) * t) (d : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (d : ℝ)
    exact (Real.hasDerivAt_cos ((d : ℝ) * θ)).comp θ hm
  have h2 : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.cos (((d - 1 : ℕ) : ℝ) * t))
      ((1 / 2 : ℝ) * (-Real.sin (((d - 1 : ℕ) : ℝ) * θ) * ((d - 1 : ℕ) : ℝ))) θ := by
    have hm : HasDerivAt (fun t => ((d - 1 : ℕ) : ℝ) * t) ((d - 1 : ℕ) : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((d - 1 : ℕ) : ℝ)
    exact ((Real.hasDerivAt_cos (((d - 1 : ℕ) : ℝ) * θ)).comp θ hm).const_mul (1 / 2 : ℝ)
  have hsum := h1.add h2
  have hfun : ((fun t => Real.cos ((d : ℝ) * t)) +
      fun t => (1 / 2 : ℝ) * Real.cos (((d - 1 : ℕ) : ℝ) * t)) = qTheta d := funext fun _ => rfl
  rw [hfun] at hsum
  have hval : -Real.sin ((d : ℝ) * θ) * (d : ℝ) +
      (1 / 2 : ℝ) * (-Real.sin (((d - 1 : ℕ) : ℝ) * θ) * ((d - 1 : ℕ) : ℝ)) =
      qThetaDeriv d θ := by
    unfold qThetaDeriv; ring
  rwa [hval] at hsum

theorem continuous_qTheta (d : ℕ) : Continuous (qTheta d) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_qTheta d θ).continuousAt

/-! ### 2. Sign Alternation at Chebyshev Extrema & IVT Root Existence -/

/-- **Extrema Sign Alternation:** For every `d ≥ 1` and every `k : ℕ`,
    `(-1)^k * q_d(k π / d) ≥ 1 / 2`. -/
theorem chebyshev_Q_extrema_sign {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (1 / 2 : ℝ) ≤ (-1 : ℝ) ^ k * qTheta d (chebExtremum d k) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold qTheta chebExtremum
  have hmul : (d : ℝ) * ((k : ℝ) * Real.pi / (d : ℝ)) = (k : ℝ) * Real.pi := by
    field_simp
  rw [hmul, Real.cos_nat_mul_pi]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hbound : -1 ≤ (-1 : ℝ) ^ k * Real.cos (((d - 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (d : ℝ))) := by
    have h1 := Real.neg_one_le_cos (((d - 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (d : ℝ)))
    have h2 := Real.cos_le_one (((d - 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (d : ℝ)))
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> linarith
  calc
    (1 / 2 : ℝ) = 1 + (1 / 2 : ℝ) * (-1) := by norm_num
    _ ≤ 1 + (1 / 2 : ℝ) *
        ((-1 : ℝ) ^ k * Real.cos (((d - 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (d : ℝ)))) := by
      linarith
    _ = (-1 : ℝ) ^ k *
        ((-1 : ℝ) ^ k + (1 / 2 : ℝ) * Real.cos (((d - 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (d : ℝ)))) := by
      rw [mul_add, hsq]
      ring

/-- **IVT Root Interlacing:** For every `d ≥ 3` and every `j ∈ {1, ..., d}`,
    `q_d` has a root `φ_j` strictly inside `(τ_{j-1}, τ_j) ⊆ (0, π)`. -/
theorem chebyshev_Q_root_in_interval {d j : ℕ} (hd : 3 ≤ d) (hj1 : 1 ≤ j) (_hjd : j ≤ d) :
    ∃ φ ∈ Set.Ioo (chebExtremum d (j - 1)) (chebExtremum d j), qTheta d φ = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : chebExtremum d (j - 1) < chebExtremum d j := by
    unfold chebExtremum
    apply div_lt_div_of_pos_right _ hd_pos
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast (by omega : j - 1 < j)
  have hlo := chebyshev_Q_extrema_sign (by omega : 1 ≤ d) (j - 1)
  have hhi := chebyshev_Q_extrema_sign (by omega : 1 ≤ d) j
  have hpow : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj_eq]
    rw [pow_succ]
    ring
  rw [hpow] at hhi
  have hcont : ContinuousOn (qTheta d) (Set.Icc (chebExtremum d (j - 1)) (chebExtremum d j)) :=
    (continuous_qTheta d).continuousOn
  rcases neg_one_pow_eq_or ℝ (j - 1) with heven | hodd
  · rw [heven] at hlo hhi
    have hlo_pos : 0 < qTheta d (chebExtremum d (j - 1)) := by linarith
    have hhi_neg : qTheta d (chebExtremum d j) < 0 := by linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (qTheta d (chebExtremum d j))
        (qTheta d (chebExtremum d (j - 1))) := ⟨hhi_neg.le, hlo_pos.le⟩
    obtain ⟨φ, hφ_icc, hφ_zero⟩ := intermediate_value_Icc' hlt.le hcont hmem
    refine ⟨φ, ⟨lt_of_le_of_ne hφ_icc.1 ?_, lt_of_le_of_ne hφ_icc.2 ?_⟩, hφ_zero⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  · rw [hodd] at hlo hhi
    have hlo_neg : qTheta d (chebExtremum d (j - 1)) < 0 := by linarith
    have hhi_pos : 0 < qTheta d (chebExtremum d j) := by linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (qTheta d (chebExtremum d (j - 1)))
        (qTheta d (chebExtremum d j)) := ⟨hlo_neg.le, hhi_pos.le⟩
    obtain ⟨φ, hφ_icc, hφ_zero⟩ := intermediate_value_Icc hlt.le hcont hmem
    refine ⟨φ, ⟨lt_of_le_of_ne hφ_icc.1 ?_, lt_of_le_of_ne hφ_icc.2 ?_⟩, hφ_zero⟩
    · rintro rfl; linarith
    · rintro rfl; linarith

/-- **Exact `d` Distinct Real Roots of `Q_d` in `(-1, 1)`:**
    For all `d ≥ 3`, there exists a strictly decreasing sequence `β : Fin d → ℝ`
    of `d` roots of `chebyshevQPoly d` in `(-1, 1)`. -/
theorem chebyshev_Q_d_distinct_roots {d : ℕ} (hd : 3 ≤ d) :
    ∃ φ : Fin d → ℝ,
      StrictMono φ ∧
      (∀ k : Fin d, 0 < φ k ∧ φ k < Real.pi) ∧
      (∀ k : Fin d, (chebyshevQPoly d).eval (Real.cos (φ k)) = 0) ∧
      Function.Injective (fun k : Fin d => Real.cos (φ k)) := by
  have hex : ∀ k : Fin d,
      ∃ x ∈ Set.Ioo (chebExtremum d k.val) (chebExtremum d (k.val + 1)), qTheta d x = 0 := by
    intro k
    simpa [Nat.add_sub_cancel] using
      chebyshev_Q_root_in_interval hd (by omega : 1 ≤ k.val + 1) (by omega : k.val + 1 ≤ d)
  choose φ hφ_mem hφ_zero using hex
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono_tau : ∀ a b : ℕ, a ≤ b → chebExtremum d a ≤ chebExtremum d b := by
    intro a b hab
    unfold chebExtremum
    apply div_le_div_of_nonneg_right _ hd_pos.le
    apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
    exact_mod_cast hab
  have hstrict : StrictMono φ := by
    intro i j hij
    have h1 : φ i < chebExtremum d (i.val + 1) := (hφ_mem i).2
    have h2 : chebExtremum d (i.val + 1) ≤ chebExtremum d j.val :=
      hmono_tau _ _ (Nat.succ_le_of_lt hij)
    have h3 : chebExtremum d j.val < φ j := (hφ_mem j).1
    linarith
  have hbounds : ∀ k : Fin d, 0 < φ k ∧ φ k < Real.pi := by
    intro k
    have h0 : (0 : ℝ) ≤ chebExtremum d k.val := by
      unfold chebExtremum; positivity
    have hpi : chebExtremum d (k.val + 1) ≤ Real.pi := by
      have hle := hmono_tau (k.val + 1) d (by omega)
      have hdd : chebExtremum d d = Real.pi := by
        unfold chebExtremum
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp
      linarith
    exact ⟨lt_of_le_of_lt h0 (hφ_mem k).1, lt_of_lt_of_le (hφ_mem k).2 hpi⟩
  have hroots : ∀ k : Fin d, (chebyshevQPoly d).eval (Real.cos (φ k)) = 0 := by
    intro k
    rw [chebyshevQPoly_eval_cos]
    exact hφ_zero k
  have hinj : Function.Injective (fun k : Fin d => Real.cos (φ k)) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcos_gt : Real.cos (φ j) < Real.cos (φ i) :=
        Real.strictAntiOn_cos ⟨(hbounds i).1.le, (hbounds i).2.le⟩
          ⟨(hbounds j).1.le, (hbounds j).2.le⟩ (hstrict hlt)
      linarith
    · have hcos_gt : Real.cos (φ i) < Real.cos (φ j) :=
        Real.strictAntiOn_cos ⟨(hbounds j).1.le, (hbounds j).2.le⟩
          ⟨(hbounds i).1.le, (hbounds i).2.le⟩ (hstrict hgt)
      linarith
  exact ⟨φ, hstrict, hbounds, hroots, hinj⟩

/-! ### 3. Exact Identity at Chebyshev Roots -/

/-- **Exact Identity at Chebyshev Roots `θ_j = (2j - 1) π / (2 d)`:**
    For every `d ≥ 1` and `j ≥ 1`,
      `Q_d(cos θ_j) = q_d(θ_j) = (1 / 2) * (-1)^(j - 1) * sin θ_j`. -/
theorem chebyshev_Q_at_T_root {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    qTheta d (chebRoot d j) = (1 / 2 : ℝ) * (-1 : ℝ) ^ (j - 1) * Real.sin (chebRoot d j) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold qTheta
  have hd_mul : (d : ℝ) * chebRoot d j = ((j - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
    unfold chebRoot
    have h2j : ((2 * j - 1 : ℕ) : ℝ) = 2 * ((j - 1 : ℕ) : ℝ) + 1 := by
      have : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
      exact_mod_cast this
    rw [h2j]
    field_simp
  have hcos_d : Real.cos ((d : ℝ) * chebRoot d j) = 0 := by
    rw [hd_mul, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hsin_d : Real.sin ((d : ℝ) * chebRoot d j) = (-1 : ℝ) ^ (j - 1) := by
    rw [hd_mul, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  have hdm1 : ((d - 1 : ℕ) : ℝ) * chebRoot d j = (d : ℝ) * chebRoot d j - chebRoot d j := by
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    rw [hd_sub]; ring
  rw [hdm1, Real.cos_sub, hcos_d, hsin_d]
  ring

/-! ### 4. Exact Derivative Floor & Upper Bound -/

/-- **Exact Derivative Floor at Every Root of `q_d`:**
    For every `d ≥ 3` and every `φ : ℝ` with `q_d(φ) = 0`,
      `|q_d'(φ)| ≥ ((√3 - 1) / 2) * d`. -/
theorem chebyshev_Q_deriv_floor {d : ℕ} (hd : 3 ≤ d) {φ : ℝ} (hroot : qTheta d φ = 0) :
    ((Real.sqrt 3 - 1) / 2) * (d : ℝ) ≤ |qThetaDeriv d φ| := by
  have hcos_eq : Real.cos ((d : ℝ) * φ) = -(1 / 2 : ℝ) * Real.cos (((d - 1 : ℕ) : ℝ) * φ) := by
    unfold qTheta at hroot; linarith
  have hcos_abs : |Real.cos ((d : ℝ) * φ)| ≤ 1 / 2 := by
    rw [hcos_eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hle : |Real.cos (((d - 1 : ℕ) : ℝ) * φ)| ≤ 1 := Real.abs_cos_le_one _
    linarith
  have hcos_sq : Real.cos ((d : ℝ) * φ) ^ 2 ≤ 1 / 4 := by
    have h1 : |Real.cos ((d : ℝ) * φ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2
    rw [sq_abs] at h1
    linarith
  have hsin_sq : 3 / 4 ≤ Real.sin ((d : ℝ) * φ) ^ 2 := by
    have hpyth := Real.sin_sq_add_cos_sq ((d : ℝ) * φ)
    linarith
  have hsin_abs : Real.sqrt 3 / 2 ≤ |Real.sin ((d : ℝ) * φ)| := by
    have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hle : (Real.sqrt 3 / 2) ^ 2 ≤ |Real.sin ((d : ℝ) * φ)| ^ 2 := by
      rw [hsq3, sq_abs]; exact hsin_sq
    nlinarith [Real.sqrt_nonneg 3, abs_nonneg (Real.sin ((d : ℝ) * φ))]
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdm1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hdm1_nn : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have htri : |qThetaDeriv d φ| ≥
      (d : ℝ) * |Real.sin ((d : ℝ) * φ)| -
      (1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) * |Real.sin (((d - 1 : ℕ) : ℝ) * φ)| := by
    unfold qThetaDeriv
    have hrev := abs_sub_abs_le_abs_sub
      (-(d : ℝ) * Real.sin ((d : ℝ) * φ))
      ((1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) * Real.sin (((d - 1 : ℕ) : ℝ) * φ))
    rw [abs_mul, abs_neg, abs_of_nonneg hd_nn,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hdm1_nn] at hrev
    linarith
  have hsin2 : |Real.sin (((d - 1 : ℕ) : ℝ) * φ)| ≤ 1 := Real.abs_sin_le_one _
  have hterm1 : (d : ℝ) * (Real.sqrt 3 / 2) ≤ (d : ℝ) * |Real.sin ((d : ℝ) * φ)| :=
    mul_le_mul_of_nonneg_left hsin_abs hd_nn
  have hterm2 : (1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) * |Real.sin (((d - 1 : ℕ) : ℝ) * φ)| ≤
      (1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    nlinarith
  rw [hdm1_eq] at htri hterm2
  linarith

/-- Global derivative upper bound: `|q_d'(θ)| ≤ (3 / 2) * d` for all `θ : ℝ` and `d ≥ 1`. -/
theorem chebyshev_Q_deriv_le {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) :
    |qThetaDeriv d θ| ≤ (3 / 2 : ℝ) * (d : ℝ) := by
  unfold qThetaDeriv
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdm1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hdm1_nn : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have htri : |-(d : ℝ) * Real.sin ((d : ℝ) * θ) -
      (1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) * Real.sin (((d - 1 : ℕ) : ℝ) * θ)| ≤
      |-(d : ℝ) * Real.sin ((d : ℝ) * θ)| +
      |(1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) * Real.sin (((d - 1 : ℕ) : ℝ) * θ)| := abs_sub _ _
  rw [abs_mul, abs_neg, abs_of_nonneg hd_nn,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg hdm1_nn] at htri
  have hs1 := Real.abs_sin_le_one ((d : ℝ) * θ)
  have hs2 := Real.abs_sin_le_one (((d - 1 : ℕ) : ℝ) * θ)
  have h1 : (d : ℝ) * |Real.sin ((d : ℝ) * θ)| ≤ (d : ℝ) := by nlinarith
  have h2 : (1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) * |Real.sin (((d - 1 : ℕ) : ℝ) * θ)| ≤
      (1 / 2 : ℝ) * ((d - 1 : ℕ) : ℝ) := by nlinarith
  rw [hdm1_eq] at htri h2 ⊢
  linarith

/-- Global Lipschitz bound for `q_d` by the Mean Value Theorem:
    `|q_d(x) - q_d(y)| ≤ (3 / 2) * d * |x - y|`. -/
theorem chebyshev_Q_lipschitz {d : ℕ} (hd : 1 ≤ d) (x y : ℝ) :
    |qTheta d x - qTheta d y| ≤ (3 / 2 : ℝ) * (d : ℝ) * |x - y| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hmvt : ∀ u v : ℝ, u < v →
        |qTheta d v - qTheta d u| ≤ (3 / 2 : ℝ) * (d : ℝ) * (v - u) := by
      intro u v huv
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (qTheta d) (qThetaDeriv d) huv
        (continuous_qTheta d).continuousOn (fun t _ => hasDerivAt_qTheta d t)
      have hv_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
      have hdiff : qTheta d v - qTheta d u = qThetaDeriv d c * (v - u) := by
        rw [hc]; field_simp
      rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr huv)]
      exact mul_le_mul_of_nonneg_right (chebyshev_Q_deriv_le hd c) (sub_pos.mpr huv).le
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [abs_sub_comm (qTheta d x), abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)]
      exact hmvt x y hlt
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact hmvt y x hgt

/-! ### 5. Exact Separation Floors -/

/-- **Exact Root Separation Floor between `Q_d` and `T_d`:**
    For every `d ≥ 3`, every `j ∈ {1, ..., d}`, and EVERY root `φ` of `q_d`,
      `|φ - θ_j| ≥ sin(θ_j) / (3 * d)`. -/
theorem chebyshev_Q_root_separation {d j : ℕ} (hd : 3 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d)
    {φ : ℝ} (hroot : qTheta d φ = 0) :
    Real.sin (chebRoot d j) / (3 * (d : ℝ)) ≤ |φ - chebRoot d j| := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < chebRoot d j := by
    unfold chebRoot
    have hnum : (0 : ℝ) < ((2 * j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hθ_lt_pi : chebRoot d j < Real.pi := by
    unfold chebRoot
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
    have hnum : ((2 * j - 1 : ℕ) : ℝ) < 2 * (d : ℝ) := by
      have : 2 * j - 1 < 2 * d := by omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (chebRoot d j) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hlip := chebyshev_Q_lipschitz (by omega : 1 ≤ d) φ (chebRoot d j)
  rw [hroot, zero_sub, abs_neg, chebyshev_Q_at_T_root (by omega : 1 ≤ d) hj1] at hlip
  have habs_val : |(1 / 2 : ℝ) * (-1 : ℝ) ^ (j - 1) * Real.sin (chebRoot d j)| =
      (1 / 2 : ℝ) * Real.sin (chebRoot d j) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_pos hsin_pos]
  rw [habs_val] at hlip
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (d : ℝ))]
  linarith

/-- **Distance from Every Root of `q_d` to Every Chebyshev Extremum `τ_k = k π / d`:**
    `|φ - τ_k| ≥ 1 / (3 * d)`. -/
theorem chebyshev_Q_extremum_separation {d k : ℕ} (hd : 3 ≤ d)
    {φ : ℝ} (hroot : qTheta d φ = 0) :
    (1 : ℝ) / (3 * (d : ℝ)) ≤ |φ - chebExtremum d k| := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlip := chebyshev_Q_lipschitz (by omega : 1 ≤ d) φ (chebExtremum d k)
  rw [hroot, zero_sub, abs_neg] at hlip
  have hext := chebyshev_Q_extrema_sign (by omega : 1 ≤ d) k
  have habs_ge : (1 / 2 : ℝ) ≤ |qTheta d (chebExtremum d k)| := by
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] at hext
    · rw [one_mul] at hext; exact le_trans hext (le_abs_self _)
    · rw [neg_one_mul] at hext; exact le_trans hext (neg_le_abs _)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (d : ℝ))]
  linarith

end WorstCaseL13
