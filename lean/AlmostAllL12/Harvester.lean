/-
  AlmostAllL12/Harvester.lean
  ==================================
  Formalization of Section 4 (Explicit Deterministic Harvester and Bilinear Weyl Bounds):
    1. Lemma 2.6 (`lem:rv-squaring`): Rozenman–Vadhan derandomized squaring over `ℂ`
       for any symmetric doubly-stochastic `μ`-expander and unit-circle vector `z : Fin n → ℂ`,
       plus Proposition 4.1 Stage 1 (`9/8` gap amplification to `λ ≤ 1/2` and preservation
       once `≤ 1/2`, alongside the `5/4` gap boost on `[2/3, 1]`).
    2. Proposition 4.1 Stage 2 (`prop:delta-biased`): 4-line expander-walk operator-norm
       contraction `‖A Π_χ A v‖₂² ≤ (λ_base² + 2 μ²) ‖v‖₂²` and `9/32 < 1/3` threshold.
    3. Lemma 4.3 (`lem:fejer`): Dyadic Fejér positive-definite majorant `Φ_J(t)` with
       exact Fourier-coefficient representation and bounds `0 ≤ c_j ≤ 16π²/J`, `∑ c_j ≤ 64π²/3`.
       (Lemma 4.2 discrete Fourier replacement, Lemma 4.3 pointwise lower bound, and
        Theorem 4.4 bilinear Weyl reductions are in `WeylMinorArcs.lean`.)
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import AlmostAllL12.Basic

open scoped BigOperators ComplexConjugate

namespace AlmostAllL12

-- =============================================================================
-- 1. Complex Symmetric Doubly-Stochastic μ-Expander
-- =============================================================================

/-- A symmetric doubly-stochastic transition matrix `A` on `Fin n` with
    spectral expansion `μ ∈ [0, 1]` on the zero-mean subspace `1^⊥`. -/
structure ComplexSpectralExpander (n : ℕ) where
  A : Fin n → Fin n → ℝ
  μ : ℝ
  hμ_nonneg : 0 ≤ μ
  hμ_le_one : μ ≤ 1
  hsym : ∀ i j, A i j = A j i
  hrow_sum : ∀ i, ∑ j : Fin n, A i j = 1
  hexpand_real : ∀ w : Fin n → ℝ, (∑ i, w i = 0) →
    |∑ i, ∑ j, w i * A i j * w j| ≤ μ * ∑ i, w i ^ 2
  hexpand_norm : ∀ w : Fin n → ℂ, (∑ i, w i = 0) →
    ∑ i, ‖∑ j, (A i j : ℂ) * w j‖ ^ 2 ≤ μ ^ 2 * ∑ i, ‖w i‖ ^ 2

lemma ComplexSpectralExpander.hcol_sum {n : ℕ} (E : ComplexSpectralExpander n) (j : Fin n) :
    ∑ i : Fin n, E.A i j = 1 := by
  calc ∑ i : Fin n, E.A i j = ∑ i : Fin n, E.A j i := Finset.sum_congr rfl fun i _ => E.hsym i j
    _ = 1 := E.hrow_sum j

/-- Matrix-vector action `(A v)_i = ∑_j A_{i,j} v_j` over `ℂ`. -/
def applyExpander {n : ℕ} (A : Fin n → Fin n → ℝ) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ j : Fin n, (A i j : ℂ) * v j

/-- Squared `ℓ²` norm `‖v‖₂² = ∑_i ‖v_i‖²` over `ℂ`. -/
noncomputable def normSqC {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ‖v i‖ ^ 2

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑_i conj(u_i) * v_i`. -/
def innerC {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, conj (u i) * v i

lemma normSqC_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ normSqC v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Complex Cauchy–Schwarz: `‖⟨u, v⟩‖² ≤ ‖u‖₂² · ‖v‖₂²`. -/
lemma norm_innerC_sq_le {n : ℕ} (u v : Fin n → ℂ) :
    ‖innerC u v‖ ^ 2 ≤ normSqC u * normSqC v := by
  have htri : ‖innerC u v‖ ≤ ∑ i : Fin n, ‖u i‖ * ‖v i‖ := by
    calc ‖innerC u v‖
        ≤ ∑ i : Fin n, ‖conj (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, RCLike.norm_conj]
  have hcs : (∑ i : Fin n, ‖u i‖ * ‖v i‖) ^ 2 ≤
      (∑ i : Fin n, ‖u i‖ ^ 2) * (∑ i : Fin n, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  calc ‖innerC u v‖ ^ 2
      ≤ (∑ i : Fin n, ‖u i‖ * ‖v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ normSqC u * normSqC v := hcs

/-- Orthogonal decomposition of any `v : Fin n → ℂ` into constant mean `α · 1` and
    zero-mean `v_⊥` (`∑ i, v_⊥ i = 0`), with Pythagorean identity
    `‖v‖₂² = n · ‖α‖² + ‖v_⊥‖₂²`. -/
lemma orth_decomp_complex {n : ℕ} (hn : 0 < n) (v : Fin n → ℂ) :
    let α : ℂ := (∑ i : Fin n, v i) / (n : ℂ)
    let v_perp : Fin n → ℂ := fun i => v i - α
    (∑ i : Fin n, v_perp i = 0) ∧
    normSqC v = (n : ℝ) * ‖α‖ ^ 2 + normSqC v_perp := by
  intro α v_perp
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_perp : ∑ i : Fin n, v_perp i = 0 := by
    simp only [v_perp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, α]
    rw [mul_div_cancel₀ _ hnC, sub_self]
  refine ⟨hsum_perp, ?_⟩
  -- Expand ‖v_i‖² = ‖α + v_perp i‖² = ‖α‖² + 2 Re(conj α * v_perp i) + ‖v_perp i‖²
  have hpoint : ∀ i : Fin n,
      ‖v i‖ ^ 2 = ‖α‖ ^ 2 + 2 * (conj α * v_perp i).re + ‖v_perp i‖ ^ 2 := by
    intro i
    have hvi : v i = α + v_perp i := by simp [v_perp]
    rw [hvi, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  unfold normSqC
  rw [Finset.sum_congr rfl fun i _ => hpoint i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hconst : ∑ _i : Fin n, ‖α‖ ^ 2 = (n : ℝ) * ‖α‖ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcross : ∑ i : Fin n, 2 * (conj α * v_perp i).re = 0 := by
    rw [← Finset.mul_sum]
    have hre : ∑ i : Fin n, (conj α * v_perp i).re = (∑ i : Fin n, conj α * v_perp i).re := by
      rw [Complex.re_sum]
    rw [hre, ← Finset.mul_sum, hsum_perp, mul_zero, Complex.zero_re, mul_zero]
  rw [hconst, hcross, add_zero]

/-- Action of a doubly-stochastic expander on `α · 1 + v_⊥` fixes `α · 1` and maps `v_⊥`
    to a zero-mean vector `A v_⊥` with `‖A v‖₂² = n · ‖α‖² + ‖A v_⊥‖₂²`. -/
lemma applyExpander_orth_normSq {n : ℕ} (hn : 0 < n) (E : ComplexSpectralExpander n)
    (v : Fin n → ℂ) :
    let α : ℂ := (∑ i : Fin n, v i) / (n : ℂ)
    let v_perp : Fin n → ℂ := fun i => v i - α
    (∑ i : Fin n, applyExpander E.A v_perp i = 0) ∧
    normSqC (applyExpander E.A v) = (n : ℝ) * ‖α‖ ^ 2 + normSqC (applyExpander E.A v_perp) ∧
    normSqC (applyExpander E.A v) ≤ (n : ℝ) * ‖α‖ ^ 2 + E.μ ^ 2 * normSqC v_perp := by
  intro α v_perp
  obtain ⟨hsum_perp, _⟩ := orth_decomp_complex hn v
  have hAv_sum : ∑ i : Fin n, applyExpander E.A v_perp i = 0 := by
    unfold applyExpander
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin n, ∑ i : Fin n, (E.A i j : ℂ) * v_perp j = v_perp j := by
      intro j
      rw [← Finset.sum_mul]
      have hc : ∑ i : Fin n, (E.A i j : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, E.hcol_sum j, Complex.ofReal_one]
      rw [hc, one_mul]
    rw [Finset.sum_congr rfl fun j _ => hcol j, hsum_perp]
  have hAv_eq : ∀ i : Fin n, applyExpander E.A v i = α + applyExpander E.A v_perp i := by
    intro i
    unfold applyExpander
    have hrow : ∑ j : Fin n, (E.A i j : ℂ) * α = α := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, E.hrow_sum i, Complex.ofReal_one, one_mul]
    calc ∑ j : Fin n, (E.A i j : ℂ) * v j
        = ∑ j : Fin n, ((E.A i j : ℂ) * α + (E.A i j : ℂ) * v_perp j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [v_perp]; ring
      _ = α + ∑ j : Fin n, (E.A i j : ℂ) * v_perp j := by
            rw [Finset.sum_add_distrib, hrow]
  have hnorm_eq : normSqC (applyExpander E.A v) =
      (n : ℝ) * ‖α‖ ^ 2 + normSqC (applyExpander E.A v_perp) := by
    have hpoint : ∀ i : Fin n,
        ‖applyExpander E.A v i‖ ^ 2 =
          ‖α‖ ^ 2 + 2 * (conj α * applyExpander E.A v_perp i).re +
            ‖applyExpander E.A v_perp i‖ ^ 2 := by
      intro i
      rw [hAv_eq i, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    unfold normSqC
    rw [Finset.sum_congr rfl fun i _ => hpoint i, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hconst : ∑ _i : Fin n, ‖α‖ ^ 2 = (n : ℝ) * ‖α‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcross : ∑ i : Fin n, 2 * (conj α * applyExpander E.A v_perp i).re = 0 := by
      rw [← Finset.mul_sum]
      have hre : ∑ i : Fin n, (conj α * applyExpander E.A v_perp i).re =
          (∑ i : Fin n, conj α * applyExpander E.A v_perp i).re := by
        rw [Complex.re_sum]
      rw [hre, ← Finset.mul_sum, hAv_sum, mul_zero, Complex.zero_re, mul_zero]
    rw [hconst, hcross, add_zero]
  have hle : normSqC (applyExpander E.A v_perp) ≤ E.μ ^ 2 * normSqC v_perp :=
    E.hexpand_norm v_perp hsum_perp
  exact ⟨hAv_sum, hnorm_eq, by linarith⟩

-- =============================================================================
-- 1b. Lemma 2.6 (`lem:rv-squaring`): Rozenman–Vadhan Derandomized Squaring
-- =============================================================================

/-- **Lemma 2.6 (`lem:rv-squaring`) — Rozenman–Vadhan Derandomized Squaring over `ℂ`:**
    For any symmetric doubly-stochastic `μ`-expander `E` on `Fin n` (`n > 0`) and any
    phase vector `z : Fin n → ℂ` with `‖z i‖ ≤ 1` and mean bias
    `‖(1 / n) ∑ i, z i‖ ≤ lam` (`0 ≤ lam`), the derandomized-squared bias
      `B' := (1 / n) · ⟨z, A z⟩ = (1 / n) ∑_{i,j} conj(z_i) A_{i,j} z_j`
    satisfies `‖B'‖ ≤ μ + (1 - μ) · lam²`. -/
theorem derandomized_squaring_spectral_bound {n : ℕ} (hn : 0 < n)
    (E : ComplexSpectralExpander n)
    (z : Fin n → ℂ) (lam : ℝ) (hlam_nn : 0 ≤ lam)
    (hz_unit : ∀ i, ‖z i‖ ≤ 1)
    (hz_bias : ‖(∑ i : Fin n, z i) / (n : ℂ)‖ ≤ lam) :
    ‖innerC z (applyExpander E.A z) / (n : ℂ)‖ ≤ E.μ + (1 - E.μ) * lam ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set α : ℂ := (∑ i : Fin n, z i) / (n : ℂ)
  set z_perp : Fin n → ℂ := fun i => z i - α
  obtain ⟨hzp_sum, hz_norm⟩ := orth_decomp_complex hn z
  obtain ⟨hAzp_sum, _, _⟩ := applyExpander_orth_normSq hn E z
  have hAz_eq : ∀ i : Fin n, applyExpander E.A z i = α + applyExpander E.A z_perp i := by
    intro i
    unfold applyExpander
    have hrow : ∑ j : Fin n, (E.A i j : ℂ) * α = α := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, E.hrow_sum i, Complex.ofReal_one, one_mul]
    calc ∑ j : Fin n, (E.A i j : ℂ) * z j
        = ∑ j : Fin n, ((E.A i j : ℂ) * α + (E.A i j : ℂ) * z_perp j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [z_perp]; ring
      _ = α + ∑ j : Fin n, (E.A i j : ℂ) * z_perp j := by
            rw [Finset.sum_add_distrib, hrow]
  have hinner_decomp : innerC z (applyExpander E.A z) =
      (n : ℂ) * (conj α * α) + innerC z_perp (applyExpander E.A z_perp) := by
    unfold innerC
    have hterm : ∀ i : Fin n,
        conj (z i) * applyExpander E.A z i =
          (conj α * α + conj α * applyExpander E.A z_perp i) +
            (conj (z_perp i) * α + conj (z_perp i) * applyExpander E.A z_perp i) := by
      intro i
      have hzi : z i = α + z_perp i := by simp [z_perp]
      rw [hzi, hAz_eq i, map_add]
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hc1 : ∑ _i : Fin n, conj α * α = (n : ℂ) * (conj α * α) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hc2 : ∑ i : Fin n, conj α * applyExpander E.A z_perp i = 0 := by
      rw [← Finset.mul_sum, hAzp_sum, mul_zero]
    have hc3 : ∑ i : Fin n, conj (z_perp i) * α = 0 := by
      rw [← Finset.sum_mul, ← map_sum, hzp_sum, map_zero, zero_mul]
    rw [hc1, hc2, hc3, add_zero, zero_add]
  have hperp_bound : ‖innerC z_perp (applyExpander E.A z_perp)‖ ≤ E.μ * normSqC z_perp := by
    have hcs := norm_innerC_sq_le z_perp (applyExpander E.A z_perp)
    have hexp : normSqC (applyExpander E.A z_perp) ≤ E.μ ^ 2 * normSqC z_perp :=
      E.hexpand_norm z_perp hzp_sum
    have hsq : ‖innerC z_perp (applyExpander E.A z_perp)‖ ^ 2 ≤ (E.μ * normSqC z_perp) ^ 2 := by
      have h1 : normSqC z_perp * normSqC (applyExpander E.A z_perp) ≤
          normSqC z_perp * (E.μ ^ 2 * normSqC z_perp) :=
        mul_le_mul_of_nonneg_left hexp (normSqC_nonneg _)
      nlinarith
    have hrhs_nn : 0 ≤ E.μ * normSqC z_perp := mul_nonneg E.hμ_nonneg (normSqC_nonneg _)
    nlinarith [norm_nonneg (innerC z_perp (applyExpander E.A z_perp))]
  have hz_le_n : normSqC z ≤ (n : ℝ) := by
    calc normSqC z = ∑ i : Fin n, ‖z i‖ ^ 2 := rfl
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro i _
          have h1 := hz_unit i
          have h0 := norm_nonneg (z i)
          nlinarith
      _ = (n : ℝ) := by simp
  have hperp_le : normSqC z_perp ≤ (n : ℝ) * (1 - ‖α‖ ^ 2) := by
    linarith [hz_norm, hz_le_n]
  have htri : ‖innerC z (applyExpander E.A z)‖ ≤
      (n : ℝ) * ‖α‖ ^ 2 + E.μ * normSqC z_perp := by
    rw [hinner_decomp]
    calc ‖(n : ℂ) * (conj α * α) + innerC z_perp (applyExpander E.A z_perp)‖
        ≤ ‖(n : ℂ) * (conj α * α)‖ + ‖innerC z_perp (applyExpander E.A z_perp)‖ :=
          norm_add_le _ _
      _ = (n : ℝ) * ‖α‖ ^ 2 + ‖innerC z_perp (applyExpander E.A z_perp)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, RCLike.norm_conj, sq]
      _ ≤ (n : ℝ) * ‖α‖ ^ 2 + E.μ * normSqC z_perp := by linarith
  have hα_sq : ‖α‖ ^ 2 ≤ lam ^ 2 := by
    have h0 := norm_nonneg α
    nlinarith [hz_bias]
  have hnum : ‖innerC z (applyExpander E.A z)‖ ≤ (n : ℝ) * (E.μ + (1 - E.μ) * lam ^ 2) := by
    have hμ1 : 0 ≤ 1 - E.μ := by linarith [E.hμ_le_one]
    have hμp : E.μ * normSqC z_perp ≤ E.μ * ((n : ℝ) * (1 - ‖α‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hperp_le E.hμ_nonneg
    have h3 : 0 ≤ (n : ℝ) * ((1 - E.μ) * (lam ^ 2 - ‖α‖ ^ 2)) :=
      mul_nonneg (le_of_lt hnR) (mul_nonneg hμ1 (by linarith))
    linarith [htri, hμp, h3]
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hnR, mul_comm]
  exact hnum

/-- **5/4 Spectral Gap Boost (Lemma 2.6 corollary):**
    For `μ ≤ 1/4`, `2/3 ≤ lam ≤ 1`, and `lam' ≤ μ + (1 - μ) · lam²`,
    the spectral gap `1 - lam` amplifies by at least `5/4`. -/
theorem gamma_boost_five_fourths {μ lam lam' : ℝ}
    (hμ : μ ≤ 1 / 4) (hlam_lo : 2 / 3 ≤ lam) (hlam_hi : lam ≤ 1)
    (hstep : lam' ≤ μ + (1 - μ) * lam ^ 2) :
    (5 / 4 : ℝ) * (1 - lam) ≤ 1 - lam' := by
  have hprod : (5 / 4 : ℝ) ≤ (1 - μ) * (1 + lam) := by nlinarith
  have hgap : 0 ≤ 1 - lam := by linarith
  nlinarith

/-- **Iterated Exponential Gap Amplification Dichotomy:**
    Along any derandomized-squaring trajectory `lam : ℕ → ℝ` with `μ ≤ 1/4`
    and `lam k ≤ 1`, after `t` rounds either some `k < t` already satisfies
    `lam k < 2/3`, or `(5/4)^t · (1 - lam 0) ≤ 1 - lam t`. -/
theorem iterated_gap_amplification (μ : ℝ) (hμ : μ ≤ 1 / 4)
    (lam : ℕ → ℝ)
    (hstep : ∀ k, lam (k + 1) ≤ μ + (1 - μ) * lam k ^ 2)
    (hle1 : ∀ k, lam k ≤ 1) :
    ∀ t : ℕ, (∃ k, k < t ∧ lam k < 2 / 3) ∨
      (5 / 4 : ℝ) ^ t * (1 - lam 0) ≤ 1 - lam t := by
  intro t
  induction t with
  | zero =>
    right; simp
  | succ k ih =>
    rcases ih with ⟨j, hj, hlt⟩ | hgap
    · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hlt⟩
    · by_cases hlk : lam k < 2 / 3
      · exact Or.inl ⟨k, Nat.lt_succ_self k, hlk⟩
      · right
        have hge : 2 / 3 ≤ lam k := not_lt.mp hlk
        have hboost := gamma_boost_five_fourths hμ hge (hle1 k) (hstep k)
        rw [pow_succ']
        nlinarith

/-- **9/8 Spectral Gap Boost (Proposition 4.1 Stage 1):**
    For `μ ≤ 1/4`, `1/2 ≤ lam ≤ 1`, and `lam' ≤ μ + (1 - μ) · lam²`,
    the spectral gap `1 - lam` amplifies by at least `9/8`:
      `1 - lam' ≥ (1 - μ)(1 - lam)(1 + lam) ≥ (3/4)(3/2)(1 - lam) = (9/8)(1 - lam)`. -/
theorem gamma_boost_nine_eighths {μ lam lam' : ℝ}
    (hμ : μ ≤ 1 / 4) (hlam_lo : 1 / 2 ≤ lam) (hlam_hi : lam ≤ 1)
    (hstep : lam' ≤ μ + (1 - μ) * lam ^ 2) :
    (9 / 8 : ℝ) * (1 - lam) ≤ 1 - lam' := by
  have hprod : (9 / 8 : ℝ) ≤ (1 - μ) * (1 + lam) := by nlinarith
  have hgap : 0 ≤ 1 - lam := by linarith
  have hid : 1 - (μ + (1 - μ) * lam ^ 2) = (1 - μ) * (1 + lam) * (1 - lam) := by ring
  nlinarith

/-- **Preservation of `lam ≤ 1/2` under Derandomized Squaring (Proposition 4.1 Stage 1):**
    Once `0 ≤ lam ≤ 1/2`, if `μ ≤ 1/4` and `lam' ≤ μ + (1 - μ) · lam²`,
    then `lam' ≤ 7/16 ≤ 1/2`. -/
theorem derandomized_squaring_preserves_le_half {μ lam lam' : ℝ}
    (hμ : μ ≤ 1 / 4) (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 1 / 2)
    (hstep : lam' ≤ μ + (1 - μ) * lam ^ 2) :
    lam' ≤ 1 / 2 := by
  have hsq : lam ^ 2 ≤ 1 / 4 := by nlinarith
  have h1 : 0 ≤ 1 - μ := by linarith
  have h2 : (1 - μ) * lam ^ 2 ≤ (1 - μ) * (1 / 4) := by nlinarith
  linarith

/-- **Iterated Stage-1 Gap Amplification to `≤ 1/2` (Proposition 4.1 Stage 1):**
    Along any derandomized-squaring trajectory `lam : ℕ → ℝ` with `μ ≤ 1/4` and
    `0 ≤ lam k ≤ 1`, after `t` rounds either `lam t ≤ 1/2` (preserved forever once
    reached!) or `(9/8)^t · (1 - lam 0) ≤ 1 - lam t`. -/
theorem iterated_gap_amplification_half (μ : ℝ) (hμ : μ ≤ 1 / 4)
    (lam : ℕ → ℝ)
    (hstep : ∀ k, lam (k + 1) ≤ μ + (1 - μ) * lam k ^ 2)
    (hnn : ∀ k, 0 ≤ lam k)
    (hle1 : ∀ k, lam k ≤ 1) :
    ∀ t : ℕ, lam t ≤ 1 / 2 ∨
      (9 / 8 : ℝ) ^ t * (1 - lam 0) ≤ 1 - lam t := by
  intro t
  induction t with
  | zero =>
    right; simp
  | succ k ih =>
    rcases ih with hle | hgap
    · left
      exact derandomized_squaring_preserves_le_half hμ (hnn k) hle (hstep k)
    · by_cases hlk : lam k ≤ 1 / 2
      · left
        exact derandomized_squaring_preserves_le_half hμ (hnn k) hlk (hstep k)
      · right
        have hge : 1 / 2 ≤ lam k := le_of_not_ge hlk
        have hboost := gamma_boost_nine_eighths hμ hge (hle1 k) (hstep k)
        rw [pow_succ']
        nlinarith

/-- **Stage-1 Stopping Corollary:**
    Once `(9/8)^t · (1 - lam 0) ≥ 1/2`, the trajectory unconditionally satisfies `lam t ≤ 1/2`. -/
theorem iterated_gap_amplification_reaches_half (μ : ℝ) (hμ : μ ≤ 1 / 4)
    (lam : ℕ → ℝ)
    (hstep : ∀ k, lam (k + 1) ≤ μ + (1 - μ) * lam k ^ 2)
    (hnn : ∀ k, 0 ≤ lam k)
    (hle1 : ∀ k, lam k ≤ 1)
    (t : ℕ) (ht : (1 / 2 : ℝ) ≤ (9 / 8 : ℝ) ^ t * (1 - lam 0)) :
    lam t ≤ 1 / 2 := by
  rcases iterated_gap_amplification_half μ hμ lam hstep hnn hle1 t with hle | hgap
  · exact hle
  · linarith

-- =============================================================================
-- 2. Proposition 4.1 Stage 2: 4-Line Expander-Walk Operator-Norm Contraction
-- =============================================================================

/-- **Proposition 4.1 Stage 2 (`prop:delta-biased`) — 4-Line Operator-Norm Contraction:**
    Let `E` be a symmetric doubly-stochastic `μ`-expander on `Fin n` (`n > 0`), and let
    `χ : Fin n → ℂ` be a diagonal phase vector with `‖χ i‖ ≤ 1` and mean bias
    `‖(1 / n) ∑ i, χ i‖ ≤ λ_base`. Then for every `v : Fin n → ℂ`,
      `‖A (Π_χ (A v))‖₂² ≤ (λ_base² + 2 μ²) · ‖v‖₂²`.
    In particular, for `λ_base ≤ 1/2` and `μ ≤ 1/8`, `λ_base² + 2 μ² ≤ 9/32 < 1/3`. -/
theorem expander_walk_op_norm_contraction {n : ℕ} (hn : 0 < n)
    (E : ComplexSpectralExpander n)
    (χ : Fin n → ℂ) (lam_base : ℝ)
    (hχ_unit : ∀ i, ‖χ i‖ ≤ 1)
    (hχ_bias : ‖(∑ i : Fin n, χ i) / (n : ℂ)‖ ≤ lam_base)
    (v : Fin n → ℂ) :
    let PiChi : (Fin n → ℂ) → (Fin n → ℂ) := fun w i => χ i * w i
    normSqC (applyExpander E.A (PiChi (applyExpander E.A v))) ≤
      (lam_base ^ 2 + 2 * E.μ ^ 2) * normSqC v := by
  intro PiChi
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Decompose v = α · 1 + v_perp
  set α : ℂ := (∑ i : Fin n, v i) / (n : ℂ)
  set v_perp : Fin n → ℂ := fun i => v i - α
  obtain ⟨hvp_sum, hv_norm⟩ := orth_decomp_complex hn v
  set w_perp : Fin n → ℂ := applyExpander E.A v_perp
  have hw_le : normSqC w_perp ≤ E.μ ^ 2 * normSqC v_perp := E.hexpand_norm v_perp hvp_sum
  -- Let z := Π_χ (A v), with mean c_mean = (1/n) ∑ z_i
  set z : Fin n → ℂ := PiChi (applyExpander E.A v)
  set c_mean : ℂ := (∑ i : Fin n, z i) / (n : ℂ)
  set z_perp : Fin n → ℂ := fun i => z i - c_mean
  obtain ⟨_, hz_norm⟩ := orth_decomp_complex hn z
  obtain ⟨_, _, hAz_le⟩ := applyExpander_orth_normSq hn E z
  -- ‖z‖₂² ≤ ‖A v‖₂² ≤ ‖v‖₂²
  have hz_le_Av : normSqC z ≤ normSqC (applyExpander E.A v) := by
    apply Finset.sum_le_sum
    intro i _
    simp only [z, PiChi, norm_mul]
    have h1 : ‖χ i‖ * ‖applyExpander E.A v i‖ ≤ 1 * ‖applyExpander E.A v i‖ :=
      mul_le_mul_of_nonneg_right (hχ_unit i) (norm_nonneg _)
    rw [one_mul] at h1
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hAv_le_v : normSqC (applyExpander E.A v) ≤ normSqC v := by
    obtain ⟨_, _, hle⟩ := applyExpander_orth_normSq hn E v
    have hμ2 : E.μ ^ 2 ≤ 1 := by nlinarith [E.hμ_nonneg, E.hμ_le_one]
    have hvp_nn : 0 ≤ normSqC v_perp := normSqC_nonneg _
    nlinarith [hv_norm, hle]
  have hz_le_v : normSqC z ≤ normSqC v := le_trans hz_le_Av hAv_le_v
  -- Bound n · ‖c_mean‖² ≤ (λ_base² + μ²) · ‖v‖₂²
  have hAv_eq : ∀ i, applyExpander E.A v i = α + w_perp i := by
    intro i
    unfold w_perp applyExpander
    have hrow : ∑ j : Fin n, (E.A i j : ℂ) * α = α := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, E.hrow_sum i, Complex.ofReal_one, one_mul]
    calc ∑ j : Fin n, (E.A i j : ℂ) * v j
        = ∑ j : Fin n, ((E.A i j : ℂ) * α + (E.A i j : ℂ) * v_perp j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [v_perp]; ring
      _ = α + ∑ j : Fin n, (E.A i j : ℂ) * v_perp j := by
            rw [Finset.sum_add_distrib, hrow]
  have hc_decomp : c_mean = α * ((∑ i : Fin n, χ i) / (n : ℂ)) +
      (∑ i : Fin n, χ i * w_perp i) / (n : ℂ) := by
    simp only [c_mean, z, PiChi]
    rw [Finset.sum_congr rfl fun i _ => by rw [hAv_eq i, mul_add]]
    rw [Finset.sum_add_distrib, add_div]
    congr 1
    rw [← Finset.sum_mul, mul_comm, mul_div_assoc]
  have hterm2_le : ‖(∑ i : Fin n, χ i * w_perp i) / (n : ℂ)‖ ≤
      E.μ * Real.sqrt (normSqC v_perp / (n : ℝ)) := by
    rw [norm_div, Complex.norm_natCast]
    have h1 : ‖∑ i : Fin n, χ i * w_perp i‖ ≤ ∑ i : Fin n, ‖w_perp i‖ := by
      calc ‖∑ i : Fin n, χ i * w_perp i‖
          ≤ ∑ i : Fin n, ‖χ i * w_perp i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ‖w_perp i‖ := by
            apply Finset.sum_le_sum; intro i _
            rw [norm_mul]
            simpa using mul_le_mul_of_nonneg_right (hχ_unit i) (norm_nonneg (w_perp i))
    have h2 : (∑ i : Fin n, ‖w_perp i‖) ^ 2 ≤ (n : ℝ) * normSqC w_perp := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
        (fun i => ‖w_perp i‖)
      simpa [normSqC, Finset.sum_const, nsmul_eq_mul] using hcs
    have h3 : (∑ i : Fin n, ‖w_perp i‖) ≤ Real.sqrt ((n : ℝ) * (E.μ ^ 2 * normSqC v_perp)) := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      calc (∑ i : Fin n, ‖w_perp i‖) ^ 2
          ≤ (n : ℝ) * normSqC w_perp := h2
        _ ≤ (n : ℝ) * (E.μ ^ 2 * normSqC v_perp) := mul_le_mul_of_nonneg_left hw_le hnR.le
    calc ‖∑ i : Fin n, χ i * w_perp i‖ / (n : ℝ)
        ≤ Real.sqrt ((n : ℝ) * (E.μ ^ 2 * normSqC v_perp)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (le_trans h1 h3) hnR.le
      _ = E.μ * Real.sqrt (normSqC v_perp / (n : ℝ)) := by
          have hvp_nn : 0 ≤ normSqC v_perp := normSqC_nonneg _
          rw [show (n : ℝ) * (E.μ ^ 2 * normSqC v_perp) = E.μ ^ 2 * ((n : ℝ) * normSqC v_perp) by ring,
            Real.sqrt_mul (sq_nonneg E.μ), Real.sqrt_sq E.hμ_nonneg, mul_div_assoc]
          congr 1
          rw [← Real.sqrt_sq hnR.le, ← Real.sqrt_div (by positivity)]
          congr 1
          rw [Real.sqrt_sq hnR.le]
          field_simp [hnR.ne']
  have hc_norm : ‖c_mean‖ ≤ lam_base * ‖α‖ + E.μ * Real.sqrt (normSqC v_perp / (n : ℝ)) := by
    calc ‖c_mean‖
        ≤ ‖α * ((∑ i : Fin n, χ i) / (n : ℂ))‖ + ‖(∑ i : Fin n, χ i * w_perp i) / (n : ℂ)‖ := by
          rw [hc_decomp]; exact norm_add_le _ _
      _ ≤ lam_base * ‖α‖ + E.μ * Real.sqrt (normSqC v_perp / (n : ℝ)) := by
          rw [norm_mul, mul_comm ‖α‖]
          exact add_le_add (mul_le_mul_of_nonneg_right hχ_bias (norm_nonneg _)) hterm2_le
  -- Cauchy-Schwarz in 2D: (a x + b y)² ≤ (a² + b²)(x² + y²)
  have hc_sq : ‖c_mean‖ ^ 2 ≤
      (lam_base ^ 2 + E.μ ^ 2) * (‖α‖ ^ 2 + normSqC v_perp / (n : ℝ)) := by
    have h2d : (lam_base * ‖α‖ + E.μ * Real.sqrt (normSqC v_perp / (n : ℝ))) ^ 2 ≤
        (lam_base ^ 2 + E.μ ^ 2) * (‖α‖ ^ 2 + (Real.sqrt (normSqC v_perp / (n : ℝ))) ^ 2) := by
      nlinarith [sq_nonneg (lam_base * Real.sqrt (normSqC v_perp / (n : ℝ)) - E.μ * ‖α‖)]
    rw [Real.sq_sqrt (div_nonneg (normSqC_nonneg _) hnR.le)] at h2d
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hc_norm 2) h2d
  have hnc_sq : (n : ℝ) * ‖c_mean‖ ^ 2 ≤ (lam_base ^ 2 + E.μ ^ 2) * normSqC v := by
    have hmul := mul_le_mul_of_nonneg_left hc_sq hnR.le
    have hrhs : (n : ℝ) * ((lam_base ^ 2 + E.μ ^ 2) * (‖α‖ ^ 2 + normSqC v_perp / (n : ℝ))) =
        (lam_base ^ 2 + E.μ ^ 2) * normSqC v := by
      rw [hv_norm]
      have h1 : (n : ℝ) * (‖α‖ ^ 2 + normSqC v_perp / (n : ℝ)) =
          (n : ℝ) * ‖α‖ ^ 2 + normSqC v_perp := by
        rw [mul_add, mul_div_cancel₀ _ hnR.ne']
      calc (n : ℝ) * ((lam_base ^ 2 + E.μ ^ 2) * (‖α‖ ^ 2 + normSqC v_perp / (n : ℝ)))
          = (lam_base ^ 2 + E.μ ^ 2) * ((n : ℝ) * (‖α‖ ^ 2 + normSqC v_perp / (n : ℝ))) := by ring
        _ = (lam_base ^ 2 + E.μ ^ 2) * ((n : ℝ) * ‖α‖ ^ 2 + normSqC v_perp) := by rw [h1]
    linarith
  -- Final line: ‖A z‖₂² ≤ n ‖c_mean‖² + μ² ‖z_perp‖₂² ≤ (λ_base² + 2 μ²) ‖v‖₂²
  have hzp_le : normSqC z_perp ≤ normSqC v := by
    have hnc_nn : 0 ≤ (n : ℝ) * ‖c_mean‖ ^ 2 := by positivity
    linarith [hz_norm, hz_le_v]
  calc normSqC (applyExpander E.A z)
      ≤ (n : ℝ) * ‖c_mean‖ ^ 2 + E.μ ^ 2 * normSqC z_perp := hAz_le
    _ ≤ (lam_base ^ 2 + E.μ ^ 2) * normSqC v + E.μ ^ 2 * normSqC v :=
        add_le_add hnc_sq (mul_le_mul_of_nonneg_left hzp_le (sq_nonneg _))
    _ = (lam_base ^ 2 + 2 * E.μ ^ 2) * normSqC v := by ring

/-- Concrete numerical threshold in Proposition 4.1 Stage 2:
    `λ_base ≤ 1/2` and `μ ≤ 1/8` imply `λ_base² + 2 μ² ≤ 9/32 < 1/3`. -/
theorem expander_walk_stage2_below_one_third {lam_base μ : ℝ}
    (hlam0 : 0 ≤ lam_base) (hlam1 : lam_base ≤ 1 / 2)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 8) :
    lam_base ^ 2 + 2 * μ ^ 2 < 1 / 3 := by
  nlinarith

-- =============================================================================
-- 3. Lemma 4.3: Dyadic Fejér Positive-Definite Majorant (eq. (4.10))
-- =============================================================================

/-- Distance to the nearest integer `‖t‖ = |t - round(t)| ∈ [0, 1/2]`. -/
noncomputable def distToInt (t : ℝ) : ℝ :=
  |t - (round t : ℝ)|

lemma distToInt_nonneg (t : ℝ) : 0 ≤ distToInt t := abs_nonneg _

lemma distToInt_le_half (t : ℝ) : distToInt t ≤ 1 / 2 := abs_sub_round t

/-- Fejér kernel `F_K(t) = (1/K) ‖∑_{k=0}^{K-1} e(kt)‖² ≥ 0`. -/
noncomputable def fejerKernel (K : ℕ) (t : ℝ) : ℝ :=
  if K = 0 then 0 else (1 / (K : ℝ)) * ‖∑ k ∈ Finset.range K, eAdd ((k : ℝ) * t)‖ ^ 2

lemma fejerKernel_nonneg (K : ℕ) (t : ℝ) : 0 ≤ fejerKernel K t := by
  unfold fejerKernel
  split_ifs
  · exact le_rfl
  · positivity

/-- Exact Fourier-coefficient representation of `F_K(t)` as a real trigonometric polynomial:
    `F_K(t) = (∑_{|j| < K} (1 - |j|/K) e(jt)).re`. -/
lemma fejerKernel_eq_fourier (K : ℕ) (hK : 0 < K) (t : ℝ) :
    fejerKernel K t =
      (∑ j ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        ((1 - (|j| : ℝ) / (K : ℝ) : ℝ) : ℂ) * eAdd ((j : ℝ) * t)).re := by
  have hK0 : K ≠ 0 := by omega
  unfold fejerKernel
  simp only [hK0, ↓reduceIte]
  have hnorm_sq : ‖∑ k ∈ Finset.range K, eAdd ((k : ℝ) * t)‖ ^ 2 =
      (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, eAdd (((a : ℤ) - (b : ℤ) : ℝ) * t)).re := by
    have hmul_conj : ∀ w : ℂ, ‖w‖ ^ 2 = (w * conj w).re := by
      intro w
      rw [Complex.sq_norm, Complex.mul_conj, Complex.ofReal_re]
    rw [hmul_conj, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hconj : conj (eAdd ((b : ℝ) * t)) = eAdd (-((b : ℝ) * t)) := by
      unfold eAdd
      rw [← Complex.exp_conj]
      congr 1
      simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj]
    unfold eAdd
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  -- Group pairs (a, b) ∈ [0, K)² by difference j = a - b ∈ (-K, K)
  have hgroup : (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
      eAdd (((a : ℤ) - (b : ℤ) : ℝ) * t)) =
      ∑ j ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        (((K : ℝ) - (|j| : ℝ) : ℝ) : ℂ) * eAdd ((j : ℝ) * t) := by
    have hpair : ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K,
        eAdd (((a : ℤ) - (b : ℤ) : ℝ) * t) =
        ∑ p ∈ (Finset.range K) ×ˢ (Finset.range K),
          eAdd (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * t) := by
      rw [Finset.sum_product]
    rw [hpair]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (t := Finset.Ioo (-(K : ℤ)) (K : ℤ))
      (fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_Ioo]
        omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ioo] at hj
    have hconst : ∑ p ∈ ((Finset.range K) ×ˢ (Finset.range K)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j), eAdd (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * t) =
        ((((Finset.range K) ×ˢ (Finset.range K)).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j)).card : ℂ) * eAdd ((j : ℝ) * t) := by
      have hcongr : ∑ p ∈ ((Finset.range K) ×ˢ (Finset.range K)).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j), eAdd (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * t) =
          ∑ _p ∈ ((Finset.range K) ×ˢ (Finset.range K)).filter
            (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j), eAdd ((j : ℝ) * t) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpeq : (p.1 : ℤ) - (p.2 : ℤ) = j := (Finset.mem_filter.mp hp).2
        have hpeqR : ((p.1 : ℤ) - (p.2 : ℤ) : ℝ) = (j : ℝ) := by exact_mod_cast hpeq
        rw [hpeqR]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    -- Count pairs (a, b) ∈ [0, K)² with a - b = j: exactly K - |j|
    have hcard : (((Finset.range K) ×ˢ (Finset.range K)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j)).card = K - j.natAbs := by
      by_cases hj0 : 0 ≤ j
      · have hjnat : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg hj0
        have hbij : (((Finset.range K) ×ˢ (Finset.range K)).filter
            (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j)) =
            (Finset.range (K - j.natAbs)).image (fun b => (b + j.natAbs, b)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, hb⟩, hab⟩
            refine ⟨b, by omega, by ext <;> omega⟩
          · rintro ⟨b', hb', hpair_eq⟩
            have h1 : b' + j.natAbs = a := congrArg Prod.fst hpair_eq
            have h2 : b' = b := congrArg Prod.snd hpair_eq
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy),
          Finset.card_range]
      · have hjnat : -(j.natAbs : ℤ) = j := by omega
        have hbij : (((Finset.range K) ×ˢ (Finset.range K)).filter
            (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j)) =
            (Finset.range (K - j.natAbs)).image (fun a => (a, a + j.natAbs)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, hb⟩, hab⟩
            refine ⟨a, by omega, by ext <;> omega⟩
          · rintro ⟨a', ha', hpair_eq⟩
            have h1 : a' = a := congrArg Prod.fst hpair_eq
            have h2 : a' + j.natAbs = b := congrArg Prod.snd hpair_eq
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy),
          Finset.card_range]
    rw [hcard]
    have hle : j.natAbs ≤ K := by omega
    have habs : (|j| : ℝ) = (j.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [habs, Nat.cast_sub hle]
    norm_cast
  rw [hnorm_sq, hgroup]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK0
  simp only [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hKR]

/-- Dyadic Fejér Fourier coefficient `c_j` for `J ≥ 2`, `M = Nat.clog 2 J`:
    `c_j = (4π² / J²) ∑_{m=0}^M [2^m > |j|] · 2^m · (1 - |j| / 2^m)`. -/
noncomputable def dyadicFejerCoeff (J : ℕ) (j : ℤ) : ℝ :=
  let M := Nat.clog 2 J
  (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) *
    ∑ m ∈ Finset.range (M + 1),
      if (j.natAbs : ℕ) < 2 ^ m then (2 : ℝ) ^ m * (1 - (|j| : ℝ) / (2 : ℝ) ^ m) else 0

/-- Dyadic Fejér positive-definite majorant `Φ_J(t)` (Lemma 4.3 / eq. (4.10)):
    `Φ_J(t) = (4π² / J²) ∑_{m=0}^{⌈log₂ J⌉} 2^m F_{2^m}(t)`. -/
noncomputable def dyadicFejer (J : ℕ) (t : ℝ) : ℝ :=
  let M := Nat.clog 2 J
  (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) *
    ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ m * fejerKernel (2 ^ m) t

/-- **Lemma 4.3 Coefficient Bounds (`eq:fejer-bounds`):**
    For every `J ≥ 2` and every `j : ℤ`, `0 ≤ c_j ≤ 16 π² / J` and
    `∑_{|j| < 2^M} c_j ≤ 64 π² / 3`. -/
theorem dyadicFejerCoeff_bounds (J : ℕ) (hJ : 2 ≤ J) :
    let M := Nat.clog 2 J
    (∀ j : ℤ, 0 ≤ dyadicFejerCoeff J j ∧ dyadicFejerCoeff J j ≤ 16 * Real.pi ^ 2 / (J : ℝ)) ∧
    ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ), dyadicFejerCoeff J j ≤
      64 * Real.pi ^ 2 / 3 := by
  intro M
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have h2M_lt : (2 ^ M : ℕ) < 2 * J := by
    have hMpos : 0 < M := Nat.clog_pos (by norm_num) (by omega)
    have hprev : 2 ^ (M - 1) < J := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hMpos, pow_succ']
    omega
  have h2M_ltR : ((2 : ℝ) ^ M) < 2 * (J : ℝ) := by exact_mod_cast h2M_lt
  constructor
  · intro j
    unfold dyadicFejerCoeff
    dsimp only
    constructor
    · apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro m _
      split_ifs with hlt
      · apply mul_nonneg (by positivity)
        have hltR : (|j| : ℝ) ≤ (2 : ℝ) ^ m := by
          have : (j.natAbs : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hlt.le
          simpa [Int.cast_abs] using this
        have hdiv : (|j| : ℝ) / (2 : ℝ) ^ m ≤ 1 := (div_le_one (by positivity)).mpr hltR
        linarith
      · exact le_rfl
    · have hsum_le : ∑ m ∈ Finset.range (M + 1),
          (if j.natAbs < 2 ^ m then (2 : ℝ) ^ m * (1 - (|j| : ℝ) / (2 : ℝ) ^ m) else 0) ≤
          ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ m := by
        apply Finset.sum_le_sum
        intro m _
        split_ifs
        · have hnn : 0 ≤ (|j| : ℝ) / (2 : ℝ) ^ m := by positivity
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
        · positivity
      have hgeom : ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ M - 1 := by
        have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (M + 1)
        rw [pow_succ'] at h
        linarith
      have hbound : ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ m ≤ 4 * (J : ℝ) := by linarith
      calc (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) *
            ∑ m ∈ Finset.range (M + 1),
              (if j.natAbs < 2 ^ m then (2 : ℝ) ^ m * (1 - (|j| : ℝ) / (2 : ℝ) ^ m) else 0)
          ≤ (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) * (4 * (J : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hsum_le hbound) (by positivity)
        _ = 16 * Real.pi ^ 2 / (J : ℝ) := by field_simp [hJpos.ne']; ring
  · -- Sum over |j| < 2^M: swap sum with m, for each m sum_{|j| < 2^m} (1 - |j|/2^m) = 2^m
    unfold dyadicFejerCoeff
    dsimp only
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range (M + 1),
        ∑ j ∈ Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ),
          (if j.natAbs < 2 ^ m then (2 : ℝ) ^ m * (1 - (|j| : ℝ) / (2 : ℝ) ^ m) else 0) =
        (4 : ℝ) ^ m := by
      intro m hm
      have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hpow_le : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hm_le
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Ioo (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ)).filter
          (fun j : ℤ => j.natAbs < 2 ^ m) =
          Finset.Ioo (-((2 ^ m : ℕ) : ℤ)) ((2 ^ m : ℕ) : ℤ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        omega
      rw [hfilt, ← Finset.mul_sum]
      -- ∑_{|j| < K} (1 - |j|/K) = K by fejerKernel_eq_fourier at t = 0
      have hf0 := fejerKernel_eq_fourier (2 ^ m) (by positivity) 0
      have hfk0 : fejerKernel (2 ^ m) 0 = (2 : ℝ) ^ m := by
        unfold fejerKernel
        have hne : (2 ^ m : ℕ) ≠ 0 := by positivity
        simp only [hne, ↓reduceIte, mul_zero, eAdd, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        push_cast
        field_simp [hpos.ne']
      rw [hfk0] at hf0
      have hsum_K : ∑ j ∈ Finset.Ioo (-((2 ^ m : ℕ) : ℤ)) ((2 ^ m : ℕ) : ℤ),
          (1 - (|j| : ℝ) / (2 : ℝ) ^ m) = (2 : ℝ) ^ m := by
        have hre : (∑ j ∈ Finset.Ioo (-((2 ^ m : ℕ) : ℤ)) ((2 ^ m : ℕ) : ℤ),
            ((1 - (|j| : ℝ) / ((2 ^ m : ℕ) : ℝ) : ℝ) : ℂ) * eAdd ((j : ℝ) * 0)).re =
            ∑ j ∈ Finset.Ioo (-((2 ^ m : ℕ) : ℤ)) ((2 ^ m : ℕ) : ℤ),
              (1 - (|j| : ℝ) / (2 : ℝ) ^ m) := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_zero, eAdd, Complex.ofReal_zero, Complex.exp_zero, mul_one,
            Complex.ofReal_re]
          push_cast
          rfl
        linarith
      rw [hsum_K, ← pow_two, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [Finset.sum_congr rfl hinner]
    have hgeom4 : ∑ m ∈ Finset.range (M + 1), (4 : ℝ) ^ m = (4 * (4 : ℝ) ^ M - 1) / 3 := by
      have h := geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) (M + 1)
      rw [pow_succ'] at h
      linarith
    have h4M_le : (4 : ℝ) ^ M ≤ 4 * (J : ℝ) ^ 2 := by
      have hsq : ((2 : ℝ) ^ M) ^ 2 ≤ (2 * (J : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2M_ltR.le 2
      have h4eq : (4 : ℝ) ^ M = ((2 : ℝ) ^ M) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith
    calc (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) * ∑ m ∈ Finset.range (M + 1), (4 : ℝ) ^ m
        = (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) * ((4 * (4 : ℝ) ^ M - 1) / 3) := by rw [hgeom4]
      _ ≤ (4 * Real.pi ^ 2 / (J : ℝ) ^ 2) * (16 * (J : ℝ) ^ 2 / 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 64 * Real.pi ^ 2 / 3 := by field_simp [hJpos.ne']; ring

end AlmostAllL12
