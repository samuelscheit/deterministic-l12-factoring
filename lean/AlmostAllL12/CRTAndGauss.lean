/-
  AlmostAllL12/CRTAndGauss.lean
  ====================================
  Formalization of Section 5.2 (Exact CRT Involution Annihilation and Zone-2
  Linear-Term Vanishing over `ℂ`):
    1. Lemma 5.2 (`lem:crt-annih`): Exact CRT complete-sum annihilation for `H_off`
       and `P^{(q)}_off` directly over `ℂ` using `eAdd`.
    2. Lemma 5.3 (`lem:zone2-gauss` first case): Exact linear-term vanishing of the
       quadratic exponential sum `∑_{t mod d} e(-a (m₁ t² + (2r₀ + 1) t) / d) = 0`
       whenever `gcd(d, m₁) > 1` (valid identically for `ℓ = 2` and odd primes `ℓ`).
    3. Exact `p = 2` sign simplification (`tau2_congruence_iff_parity`,
       `tau2_eq_neg_one_pow`, `tau2_int_period_two`): whenever `Δ ≡ 1 (mod 8)`,
       `e ≥ 1`, `r² ≡ Δ (mod 2^(e+2))`, `r ≡ 1 (mod 4)`, and `2^e ∣ (x² + x + (1 - Δ)/4)`,
       we have `τ₂(x) = (-1)^x` with exact period `2` independent of `e ≥ 1`.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import AlmostAllL12.Basic

open scoped BigOperators

namespace AlmostAllL12

-- =============================================================================
-- 1. Elementary Additive-Character Orthogonality on `Finset.range p`
-- =============================================================================

/-- Periodicity of `eAdd` under integer shifts: `e(t + K) = e(t)`. -/
lemma eAdd_add_int (t : ℝ) (K : ℤ) : eAdd (t + (K : ℝ)) = eAdd t := by
  unfold eAdd
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((t + (K : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) + (K : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Multiplicativity of `eAdd`: `e(t₁ + t₂) = e(t₁) * e(t₂)`. -/
lemma eAdd_add (t₁ t₂ : ℝ) : eAdd (t₁ + t₂) = eAdd t₁ * eAdd t₂ := by
  unfold eAdd
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Standard root-of-unity sum vanishing: if `p > 0` and `¬ (p : ℤ) ∣ c`, then
    `∑ s ∈ Finset.range p, eAdd ((c : ℝ) * (s : ℝ) / (p : ℝ)) = 0`. -/
lemma sum_eAdd_range_eq_zero {p : ℕ} (hp : 0 < p) {c : ℤ} (hndvd : ¬ ((p : ℤ) ∣ c)) :
    ∑ s ∈ Finset.range p, eAdd ((c : ℝ) * (s : ℝ) / (p : ℝ)) = 0 := by
  set ζ : ℂ := eAdd ((c : ℝ) / (p : ℝ))
  have hsum_geom : ∑ s ∈ Finset.range p, eAdd ((c : ℝ) * (s : ℝ) / (p : ℝ)) =
      ∑ s ∈ Finset.range p, ζ ^ s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ζ, eAdd, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hsum_geom]
  have hζ_pow : ζ ^ p = 1 := by
    simp only [ζ, eAdd, ← Complex.exp_natCast_mul]
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (p : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((c : ℝ) / (p : ℝ))) =
        (c : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      field_simp [hpR]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    dsimp only [ζ, eAdd] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrat : (((c : ℝ) / (p : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc 2 * (Real.pi : ℂ) * Complex.I * (((c : ℝ) / (p : ℝ) : ℝ) : ℂ)
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) := by push_cast; ring
    have hreal : (c : ℝ) / (p : ℝ) = (k : ℝ) := Complex.ofReal_injective hrat
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcR : (c : ℝ) = (p : ℝ) * (k : ℝ) := ((div_eq_iff hpR).mp hreal).trans (mul_comm _ _)
    have hcZ : c = (p : ℤ) * k := Int.cast_injective (α := ℝ) (by push_cast; exact hcR)
    exact hndvd ⟨k, hcZ⟩
  have hgeom := geom_sum_mul ζ p
  rw [hζ_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne_one)

-- =============================================================================
-- 2. Lemma 5.3 (First Case): Exact Zone-2 Linear-Term Vanishing for gcd(d, m₁) > 1
-- =============================================================================

/-- **Lemma 5.3 (Exact Zone-2 Linear-Term Vanishing, `lem:zone2-gauss`):**
    Suppose `d > 0`, `m₁ > 0`, `Nat.Coprime a d`, and some prime `ℓ` divides both
    `d` and `m₁` (including `ℓ = 2`!) with `¬ (ℓ : ℤ) ∣ (2 * r₀ + 1)`.
    Then the complete quadratic exponential sum modulo `d` vanishes identically:
      `∑_{t = 0}^{d - 1} e(-a · (m₁ t² + (2r₀ + 1) t) / d) = 0`. -/
theorem zone2_linear_term_vanishing
    {d m₁ ℓ : ℕ} {a r₀ : ℤ}
    (hd : 0 < d) (hℓ : Nat.Prime ℓ)
    (hℓd : ℓ ∣ d) (hℓm₁ : ℓ ∣ m₁)
    (hcop : Int.gcd a d = 1)
    (hlin_ndvd : ¬ ((ℓ : ℤ) ∣ (2 * r₀ + 1))) :
    ∑ t ∈ Finset.range d,
      eAdd (-(a : ℝ) * ((m₁ : ℝ) * (t : ℝ) ^ 2 + (2 * (r₀ : ℝ) + 1) * (t : ℝ)) / (d : ℝ)) = 0 := by
  -- Write d = d' * ℓ where d' = d / ℓ > 0
  obtain ⟨d', hd_eq⟩ := hℓd
  have hd'_pos : 0 < d' := by
    by_contra h0
    have : d' = 0 := by omega
    rw [this, mul_zero] at hd_eq
    omega
  have hℓ_pos : 0 < ℓ := hℓ.pos
  -- Reindex t ∈ [0, ℓ * d') as t = t₀ + d' * s with t₀ ∈ [0, d'), s ∈ [0, ℓ)
  have hreindex :
      ∑ t ∈ Finset.range d,
        eAdd (-(a : ℝ) * ((m₁ : ℝ) * (t : ℝ) ^ 2 + (2 * (r₀ : ℝ) + 1) * (t : ℝ)) / (d : ℝ)) =
      ∑ t₀ ∈ Finset.range d', ∑ s ∈ Finset.range ℓ,
        eAdd (-(a : ℝ) * ((m₁ : ℝ) * ((t₀ + d' * s : ℕ) : ℝ) ^ 2 +
          (2 * (r₀ : ℝ) + 1) * ((t₀ + d' * s : ℕ) : ℝ)) / (d : ℝ)) := by
    symm
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 + d' * p.2) ?_ ?_ ?_ ?_
    · intro ⟨t₀, s⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      have hle : t₀ + d' * s < d' + d' * (ℓ - 1) := by
        have hs : s ≤ ℓ - 1 := by omega
        have hmul : d' * s ≤ d' * (ℓ - 1) := Nat.mul_le_mul_left d' hs
        omega
      have hmul2 : d' + d' * (ℓ - 1) = ℓ * d' := by
        calc d' + d' * (ℓ - 1) = d' * (1 + (ℓ - 1)) := by ring
          _ = d' * ℓ := by congr 1; omega
          _ = ℓ * d' := mul_comm _ _
      omega
    · intro ⟨t₁, s₁⟩ hp₁ ⟨t₂, s₂⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      have hs : s₁ = s₂ := by
        have hdiv1 : (t₁ + d' * s₁) / d' = s₁ := by
          rw [add_comm, Nat.mul_add_div hd'_pos, Nat.div_eq_of_lt hp₁.1, add_zero]
        have hdiv2 : (t₂ + d' * s₂) / d' = s₂ := by
          rw [add_comm, Nat.mul_add_div hd'_pos, Nat.div_eq_of_lt hp₂.1, add_zero]
        rw [← hdiv1, ← hdiv2, heq]
      subst hs
      dsimp only at heq
      ext <;> omega
    · intro t ht
      simp only [Finset.mem_range] at ht
      refine ⟨(t % d', t / d'), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        refine ⟨Nat.mod_lt t hd'_pos, ?_⟩
        rw [Nat.div_lt_iff_lt_mul hd'_pos, ← hd_eq]
        exact ht
      · exact Nat.mod_add_div t d'
    · intro ⟨t₀, s⟩ _; rfl
  rw [hreindex]
  -- Show the inner s-sum vanishes for every t₀ ∈ Finset.range d'
  refine Finset.sum_eq_zero fun t₀ _ => ?_
  -- Key divisibility: d ∣ m₁ * (2 * t₀ * d' * s + d'^2 * s^2) because ℓ ∣ m₁ and d = ℓ * d'
  obtain ⟨m₁', hm₁_eq⟩ := hℓm₁
  have hphase_eq : ∀ s : ℕ,
      eAdd (-(a : ℝ) * ((m₁ : ℝ) * ((t₀ + d' * s : ℕ) : ℝ) ^ 2 +
        (2 * (r₀ : ℝ) + 1) * ((t₀ + d' * s : ℕ) : ℝ)) / (d : ℝ)) =
      eAdd (-(a : ℝ) * ((m₁ : ℝ) * (t₀ : ℝ) ^ 2 + (2 * (r₀ : ℝ) + 1) * (t₀ : ℝ)) / (d : ℝ)) *
      eAdd (((-(a * (2 * r₀ + 1)) : ℤ) : ℝ) * (s : ℝ) / (ℓ : ℝ)) := by
    intro s
    -- The difference in the exponent is an integer multiple of 2πi:
    -- K = -a * m₁' * (2 * t₀ * s + d' * s^2) ∈ ℤ
    set K : ℤ := -a * (m₁' : ℤ) * (2 * (t₀ : ℤ) * (s : ℤ) + (d' : ℤ) * (s : ℤ) ^ 2)
    have hdiff :
        (-(a : ℝ) * ((m₁ : ℝ) * ((t₀ + d' * s : ℕ) : ℝ) ^ 2 +
          (2 * (r₀ : ℝ) + 1) * ((t₀ + d' * s : ℕ) : ℝ)) / (d : ℝ)) =
        ((-(a : ℝ) * ((m₁ : ℝ) * (t₀ : ℝ) ^ 2 + (2 * (r₀ : ℝ) + 1) * (t₀ : ℝ)) / (d : ℝ)) +
        (((-(a * (2 * r₀ + 1)) : ℤ) : ℝ) * (s : ℝ) / (ℓ : ℝ))) + (K : ℝ) := by
      have hdR : (d : ℝ) = (ℓ : ℝ) * (d' : ℝ) := by exact_mod_cast hd_eq
      have hm₁R : (m₁ : ℝ) = (ℓ : ℝ) * (m₁' : ℝ) := by exact_mod_cast hm₁_eq
      have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd'R : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [K]
      rw [hdR, hm₁R]
      push_cast
      field_simp [hℓR, hd'R]
      ring
    rw [hdiff, eAdd_add_int, eAdd_add]
  rw [Finset.sum_congr rfl fun s _ => hphase_eq s, ← Finset.mul_sum]
  -- Show ¬ (ℓ : ℤ) ∣ -(a * (2 * r₀ + 1))
  have hndvd : ¬ ((ℓ : ℤ) ∣ -(a * (2 * r₀ + 1))) := by
    intro hdvd
    have hdvd' : (ℓ : ℤ) ∣ a * (2 * r₀ + 1) := dvd_neg.mp hdvd
    have hnat : ℓ ∣ (a * (2 * r₀ + 1)).natAbs := Int.natCast_dvd.mp hdvd'
    rw [Int.natAbs_mul] at hnat
    rcases hℓ.dvd_mul.mp hnat with hℓa | hℓr
    · -- Contradicts Int.gcd a d = 1 since ℓ ∣ a.natAbs and ℓ ∣ d
      have hℓdN : ℓ ∣ d := ⟨d', hd_eq⟩
      have hℓgcd : ℓ ∣ Int.gcd a d := Nat.dvd_gcd hℓa hℓdN
      rw [hcop] at hℓgcd
      exact hℓ.not_dvd_one hℓgcd
    · exact hlin_ndvd (Int.natCast_dvd.mpr hℓr)
  rw [sum_eAdd_range_eq_zero hℓ_pos hndvd, mul_zero]

-- =============================================================================
-- 3. Lemma 5.2 (`lem:crt-annih`): Exact CRT Complete-Sum Annihilation over `ℂ`
-- =============================================================================

/-- **Lemma 5.2 (`lem:crt-annih`) over `ℂ`:**
    For coprime `m_p, m_rest > 0` with `m_p * m_rest = d * m₁`, if `τ₁` is odd under
    `x ↦ -1 - x (mod m_p)` and `τ₂` is invariant under shifts by `m_rest`, then the
    complete complex exponential sum over `x mod (m_p * m_rest)` vanishes identically. -/
theorem crt_complete_sum_annihilation_complex
    (c : ℤ) (m_p m_rest d m₁ : ℕ)
    (hmp : 0 < m_p) (hmr : 0 < m_rest) (hm1 : 0 < m₁)
    (hcop : Nat.Coprime m_p m_rest)
    (hfac : m_p * m_rest = d * m₁)
    (τ₁ τ₂ : ℤ → ℤ)
    (hτ₁ : ∀ x y : ℤ, (m_p : ℤ) ∣ (y - (-1 - x)) → τ₁ y = -τ₁ x)
    (hτ₂ : ∀ x y : ℤ, (m_rest : ℤ) ∣ (y - x) → τ₂ y = τ₂ x)
    (a : ℤ) :
    ∑ x ∈ Finset.range (m_p * m_rest),
      (if (m₁ : ℤ) ∣ ((x : ℤ) ^ 2 + (x : ℤ) + c) then
        ((τ₁ x * τ₂ x : ℤ) : ℂ) *
          eAdd (-(a : ℝ) * ((((x : ℤ) ^ 2 + (x : ℤ) + c) / (m₁ : ℤ) : ℤ) : ℝ) / (d : ℝ))
      else 0) = 0 := by
  set M := m_p * m_rest
  have hMpos : 0 < M := Nat.mul_pos hmp hmr
  -- Bezout coefficients u * m_p + v * m_rest = 1
  set u : ℤ := Nat.gcdA m_p m_rest
  set v : ℤ := Nat.gcdB m_p m_rest
  have hbez : (m_p : ℤ) * u + (m_rest : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab m_p m_rest
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  -- Partial CRT involution σ(x) ≡ -1 - x (mod m_p), σ(x) ≡ x (mod m_rest) in [0, M)
  let σ : ℕ → ℕ := fun x =>
    ((v * (m_rest : ℤ) * (-1 - (x : ℤ)) + u * (m_p : ℤ) * (x : ℤ)) % (M : ℤ)).toNat
  have hσ_lt : ∀ x, σ x < M := by
    intro x
    have hMposZ : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hMpos
    have hnn := Int.emod_nonneg (v * (m_rest : ℤ) * (-1 - (x : ℤ)) + u * (m_p : ℤ) * (x : ℤ))
      hMposZ.ne'
    have hlt := Int.emod_lt_of_pos (v * (m_rest : ℤ) * (-1 - (x : ℤ)) + u * (m_p : ℤ) * (x : ℤ))
      hMposZ
    simp only [σ]
    omega
  have hσ_mod_p : ∀ x, (m_p : ℤ) ∣ ((σ x : ℤ) - (-1 - (x : ℤ))) := by
    intro x
    set raw : ℤ := v * (m_rest : ℤ) * (-1 - (x : ℤ)) + u * (m_p : ℤ) * (x : ℤ)
    have hMposZ : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hMpos
    have hnn := Int.emod_nonneg raw hMposZ.ne'
    have hval : (σ x : ℤ) = raw % (M : ℤ) := Int.toNat_of_nonneg hnn
    have hmod : raw % (M : ℤ) = raw - (M : ℤ) * (raw / (M : ℤ)) := by
      have := Int.mul_ediv_add_emod raw (M : ℤ); omega
    refine ⟨u * (2 * (x : ℤ) + 1) - (m_rest : ℤ) * (raw / (M : ℤ)), ?_⟩
    have hMcast : (M : ℤ) = (m_p : ℤ) * (m_rest : ℤ) := by exact_mod_cast rfl
    rw [hval, hmod, hMcast]
    have hv : v * (m_rest : ℤ) = 1 - u * (m_p : ℤ) := by linarith
    calc raw - (m_p : ℤ) * (m_rest : ℤ) * (raw / ((m_p : ℤ) * (m_rest : ℤ))) - (-1 - (x : ℤ))
        = (1 - u * (m_p : ℤ)) * (-1 - (x : ℤ)) + u * (m_p : ℤ) * (x : ℤ) -
          (m_p : ℤ) * (m_rest : ℤ) * (raw / ((m_p : ℤ) * (m_rest : ℤ))) - (-1 - (x : ℤ)) := by
            simp only [raw, hv]
      _ = (m_p : ℤ) * (u * (2 * (x : ℤ) + 1) - (m_rest : ℤ) * (raw / (M : ℤ))) := by
            rw [hMcast]; ring
  have hσ_mod_r : ∀ x, (m_rest : ℤ) ∣ ((σ x : ℤ) - (x : ℤ)) := by
    intro x
    set raw : ℤ := v * (m_rest : ℤ) * (-1 - (x : ℤ)) + u * (m_p : ℤ) * (x : ℤ)
    have hMposZ : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hMpos
    have hnn := Int.emod_nonneg raw hMposZ.ne'
    have hval : (σ x : ℤ) = raw % (M : ℤ) := Int.toNat_of_nonneg hnn
    have hmod : raw % (M : ℤ) = raw - (M : ℤ) * (raw / (M : ℤ)) := by
      have := Int.mul_ediv_add_emod raw (M : ℤ); omega
    refine ⟨v * (-1 - 2 * (x : ℤ)) - (m_p : ℤ) * (raw / (M : ℤ)), ?_⟩
    have hMcast : (M : ℤ) = (m_p : ℤ) * (m_rest : ℤ) := by exact_mod_cast rfl
    rw [hval, hmod, hMcast]
    have hu : u * (m_p : ℤ) = 1 - v * (m_rest : ℤ) := by linarith
    calc raw - (m_p : ℤ) * (m_rest : ℤ) * (raw / ((m_p : ℤ) * (m_rest : ℤ))) - (x : ℤ)
        = v * (m_rest : ℤ) * (-1 - (x : ℤ)) + (1 - v * (m_rest : ℤ)) * (x : ℤ) -
          (m_p : ℤ) * (m_rest : ℤ) * (raw / ((m_p : ℤ) * (m_rest : ℤ))) - (x : ℤ) := by
            simp only [raw, hu]
      _ = (m_rest : ℤ) * (v * (-1 - 2 * (x : ℤ)) - (m_p : ℤ) * (raw / (M : ℤ))) := by
            rw [hMcast]; ring
  have hσ_invol : ∀ x ∈ Finset.range M, σ (σ x) = x := by
    intro x hx
    rw [Finset.mem_range] at hx
    obtain ⟨k1, hk1⟩ := hσ_mod_p x
    obtain ⟨k2, hk2⟩ := hσ_mod_p (σ x)
    obtain ⟨r1, hr1⟩ := hσ_mod_r x
    obtain ⟨r2, hr2⟩ := hσ_mod_r (σ x)
    have hp_dvd : (m_p : ℤ) ∣ ((σ (σ x) : ℤ) - (x : ℤ)) := ⟨k2 - k1, by linarith⟩
    have hr_dvd : (m_rest : ℤ) ∣ ((σ (σ x) : ℤ) - (x : ℤ)) := ⟨r1 + r2, by linarith⟩
    have hM_dvd : (M : ℤ) ∣ ((σ (σ x) : ℤ) - (x : ℤ)) := by
      have hMcast : (M : ℤ) = (m_p : ℤ) * (m_rest : ℤ) := by exact_mod_cast rfl
      rw [hMcast]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hcop.gcd_eq_one)).mul_dvd hp_dvd hr_dvd
    obtain ⟨k, hk⟩ := hM_dvd
    have hlt1 : σ (σ x) < M := hσ_lt (σ x)
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  -- Show the summand F satisfies F (σ x) = -F x
  set F : ℕ → ℂ := fun x =>
    if (m₁ : ℤ) ∣ ((x : ℤ) ^ 2 + (x : ℤ) + c) then
      ((τ₁ x * τ₂ x : ℤ) : ℂ) *
        eAdd (-(a : ℝ) * ((((x : ℤ) ^ 2 + (x : ℤ) + c) / (m₁ : ℤ) : ℤ) : ℝ) / (d : ℝ))
    else 0
  have hF_odd : ∀ x, F (σ x) = -F x := by
    intro x
    obtain ⟨kp, hkp⟩ := hσ_mod_p x
    obtain ⟨kr, hkr⟩ := hσ_mod_r x
    have hfp : (m_p : ℤ) ∣ (((σ x : ℤ) ^ 2 + (σ x : ℤ) + c) - ((x : ℤ) ^ 2 + (x : ℤ) + c)) := by
      have hσ_eq : (σ x : ℤ) = (-1 - (x : ℤ)) + (m_p : ℤ) * kp := by linarith
      refine ⟨kp * (-2 * (x : ℤ) - 1 + (m_p : ℤ) * kp), ?_⟩
      rw [hσ_eq]; ring
    have hfr : (m_rest : ℤ) ∣ (((σ x : ℤ) ^ 2 + (σ x : ℤ) + c) - ((x : ℤ) ^ 2 + (x : ℤ) + c)) := by
      have hσ_eq : (σ x : ℤ) = (x : ℤ) + (m_rest : ℤ) * kr := by linarith
      refine ⟨kr * (2 * (x : ℤ) + 1 + (m_rest : ℤ) * kr), ?_⟩
      rw [hσ_eq]; ring
    have hfM : ((d * m₁ : ℕ) : ℤ) ∣
        (((σ x : ℤ) ^ 2 + (σ x : ℤ) + c) - ((x : ℤ) ^ 2 + (x : ℤ) + c)) := by
      rw [← hfac]
      have hMcast : ((m_p * m_rest : ℕ) : ℤ) = (m_p : ℤ) * (m_rest : ℤ) := by exact_mod_cast rfl
      rw [hMcast]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hcop.gcd_eq_one)).mul_dvd hfp hfr
    obtain ⟨K, hK⟩ := hfM
    have hK' : ((σ x : ℤ) ^ 2 + (σ x : ℤ) + c) =
        ((x : ℤ) ^ 2 + (x : ℤ) + c) + (m₁ : ℤ) * ((d : ℤ) * K) := by
      push_cast at hK; linarith
    have hdiv_iff : (m₁ : ℤ) ∣ ((σ x : ℤ) ^ 2 + (σ x : ℤ) + c) ↔
        (m₁ : ℤ) ∣ ((x : ℤ) ^ 2 + (x : ℤ) + c) := by
      rw [hK']
      exact dvd_add_left ⟨(d : ℤ) * K, rfl⟩
    simp only [F]
    by_cases hdiv : (m₁ : ℤ) ∣ ((x : ℤ) ^ 2 + (x : ℤ) + c)
    · have hdiv_σ := hdiv_iff.mpr hdiv
      simp only [hdiv, hdiv_σ, ↓reduceIte]
      rw [hτ₁ x (σ x) (hσ_mod_p x), hτ₂ x (σ x) (hσ_mod_r x)]
      have hm1_ne : (m₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hquot : (((σ x : ℤ) ^ 2 + (σ x : ℤ) + c) / (m₁ : ℤ)) =
          (((x : ℤ) ^ 2 + (x : ℤ) + c) / (m₁ : ℤ)) + (d : ℤ) * K := by
        obtain ⟨q, hq⟩ := hdiv
        rw [hK', hq]
        have h1 : (m₁ : ℤ) * q + (m₁ : ℤ) * ((d : ℤ) * K) = (m₁ : ℤ) * (q + (d : ℤ) * K) := by ring
        rw [h1, Int.mul_ediv_cancel_left _ hm1_ne, Int.mul_ediv_cancel_left _ hm1_ne]
      have he_eq : eAdd (-(a : ℝ) * ((((σ x : ℤ) ^ 2 + (σ x : ℤ) + c) / (m₁ : ℤ) : ℤ) : ℝ) / (d : ℝ)) =
          eAdd (-(a : ℝ) * ((((x : ℤ) ^ 2 + (x : ℤ) + c) / (m₁ : ℤ) : ℤ) : ℝ) / (d : ℝ)) := by
        rw [hquot]
        by_cases hd0 : d = 0
        · simp [hd0]
        · have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
          have hdiff :
              (-(a : ℝ) * ((((x : ℤ) ^ 2 + (x : ℤ) + c) / (m₁ : ℤ) + (d : ℤ) * K : ℤ) : ℝ) / (d : ℝ)) =
              (-(a : ℝ) * ((((x : ℤ) ^ 2 + (x : ℤ) + c) / (m₁ : ℤ) : ℤ) : ℝ) / (d : ℝ)) +
                ((-a * K : ℤ) : ℝ) := by
            push_cast
            field_simp [hdR]
            ring
          rw [hdiff, eAdd_add_int]
      rw [he_eq]
      push_cast
      ring
    · have hdiv_σ : ¬ ((m₁ : ℤ) ∣ ((σ x : ℤ) ^ 2 + (σ x : ℤ) + c)) := fun h => hdiv (hdiv_iff.mp h)
      simp [hdiv, hdiv_σ]
  -- Sum S = ∑ F(x) = ∑ F(σ x) = -S, hence S = 0
  have hS_eq : ∑ x ∈ Finset.range M, F x = ∑ x ∈ Finset.range M, F (σ x) := by
    refine Finset.sum_bij (fun x _ => σ x) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr (hσ_lt x)
    · intro x hx y hy hxy
      have := congrArg σ hxy
      rwa [hσ_invol x hx, hσ_invol y hy] at this
    · intro y hy
      exact ⟨σ y, Finset.mem_range.mpr (hσ_lt y), hσ_invol y hy⟩
    · intro x hx; rw [hσ_invol x hx]
  have hS_neg : ∑ x ∈ Finset.range M, F x = -(∑ x ∈ Finset.range M, F x) := by
    calc ∑ x ∈ Finset.range M, F x
        = ∑ x ∈ Finset.range M, F (σ x) := hS_eq
      _ = ∑ x ∈ Finset.range M, -F x := Finset.sum_congr rfl fun x _ => hF_odd x
      _ = -(∑ x ∈ Finset.range M, F x) := by rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * ∑ x ∈ Finset.range M, F x = 0 := by linear_combination hS_neg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

-- =============================================================================
-- 4. Exact `p = 2` Sign Simplification: `τ₂(x) = (-1)^x` (Exact Period 2)
-- =============================================================================

/-- Parity sign `(-1)^x` on `ℤ`: `+1` for even `x`, `-1` for odd `x`. -/
def tau2Sign (x : ℤ) : ℤ :=
  if x % 2 = 0 then 1 else -1

/-- **Exact `p = 2` sign simplification (Section 5.1):**
    Whenever `Δ ≡ 1 (mod 8)`, `e ≥ 1`, `r² ≡ Δ (mod 2^(e+2))`, `r ≡ 1 (mod 4)`,
    and `2^e ∣ (x² + x + (1 - Δ)/4)`, the sign congruence mod `2^(e+1)` depends
    solely on `x mod 2` (independent of `e ≥ 1`):
      * `2^(e+1) ∣ (2 * x + 1 - r) ↔ x % 2 = 0`, and
      * `2^(e+1) ∣ (2 * x + 1 + r) ↔ x % 2 = 1`. -/
theorem tau2_congruence_iff_parity {Δ r x : ℤ} {e : ℕ}
    (hΔ : Δ % 8 = 1) (he : 1 ≤ e)
    (hr_sq : ((2 : ℤ) ^ (e + 2)) ∣ (r ^ 2 - Δ))
    (hr_mod4 : r % 4 = 1)
    (hy : ((2 : ℤ) ^ e) ∣ (x ^ 2 + x + (1 - Δ) / 4)) :
    (((2 : ℤ) ^ (e + 1)) ∣ (2 * x + 1 - r) ↔ x % 2 = 0) ∧
    (((2 : ℤ) ^ (e + 1)) ∣ (2 * x + 1 + r) ↔ x % 2 = 1) := by
  have h4c : 4 * ((1 - Δ) / 4) = 1 - Δ := by omega
  -- 2^(e+2) ∣ ((2x + 1)^2 - Δ)
  have hdiff_sq : ((2 : ℤ) ^ (e + 2)) ∣ ((2 * x + 1) ^ 2 - Δ) := by
    obtain ⟨k, hk⟩ := hy
    refine ⟨k, ?_⟩
    have hpow : (2 : ℤ) ^ (e + 2) = (2 : ℤ) ^ e * 4 := by rw [pow_add]; norm_num
    rw [hpow]
    linear_combination 4 * hk - h4c
  -- Subtract r^2 - Δ: 2^(e+2) ∣ (2x + 1 - r) * (2x + 1 + r)
  have hprod : ((2 : ℤ) ^ (e + 2)) ∣ ((2 * x + 1 - r) * (2 * x + 1 + r)) := by
    obtain ⟨k1, hk1⟩ := hdiff_sq
    obtain ⟨k2, hk2⟩ := hr_sq
    refine ⟨k1 - k2, ?_⟩
    linear_combination hk1 - hk2
  -- 4 ∣ 2^(e+1) since e ≥ 1
  have h4_dvd : (4 : ℤ) ∣ (2 : ℤ) ^ (e + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [show 1 + m + 1 = 2 + m by omega, pow_add]
    exact ⟨(2 : ℤ) ^ m, by norm_num⟩
  -- Any odd integer is coprime to 2^m
  have hcop_pow2 : ∀ (m : ℕ) (b : ℤ), b % 2 = 1 → IsCoprime ((2 : ℤ) ^ m) b := by
    intro m b hb
    have h2b : IsCoprime (2 : ℤ) b := ⟨-(b / 2), 1, by omega⟩
    exact h2b.pow_left
  constructor
  · constructor
    · intro hdvd
      have h4 : (4 : ℤ) ∣ (2 * x + 1 - r) := dvd_trans h4_dvd hdvd
      obtain ⟨q, hq⟩ := h4
      omega
    · intro hx0
      set B' : ℤ := (2 * x + 1 + r) / 2
      have hB'_eq : 2 * B' = 2 * x + 1 + r := by omega
      have hB'_odd : B' % 2 = 1 := by omega
      have hprod2 : ((2 : ℤ) ^ (e + 1) * 2) ∣ (((2 * x + 1 - r) * B') * 2) := by
        have h1 : (2 : ℤ) ^ (e + 2) = (2 : ℤ) ^ (e + 1) * 2 := by rw [pow_succ]
        have h2 : (2 * x + 1 - r) * (2 * x + 1 + r) = ((2 * x + 1 - r) * B') * 2 := by
          rw [← hB'_eq]; ring
        rwa [h1, h2] at hprod
      have hdvd_mul : ((2 : ℤ) ^ (e + 1)) ∣ ((2 * x + 1 - r) * B') :=
        (mul_dvd_mul_iff_right (by norm_num : (2 : ℤ) ≠ 0)).mp hprod2
      exact (hcop_pow2 (e + 1) B' hB'_odd).dvd_of_dvd_mul_right hdvd_mul
  · constructor
    · intro hdvd
      have h4 : (4 : ℤ) ∣ (2 * x + 1 + r) := dvd_trans h4_dvd hdvd
      obtain ⟨q, hq⟩ := h4
      omega
    · intro hx1
      set A' : ℤ := (2 * x + 1 - r) / 2
      have hA'_eq : 2 * A' = 2 * x + 1 - r := by omega
      have hA'_odd : A' % 2 = 1 := by omega
      have hprod2 : ((2 : ℤ) ^ (e + 1) * 2) ∣ ((A' * (2 * x + 1 + r)) * 2) := by
        have h1 : (2 : ℤ) ^ (e + 2) = (2 : ℤ) ^ (e + 1) * 2 := by rw [pow_succ]
        have h2 : (2 * x + 1 - r) * (2 * x + 1 + r) = (A' * (2 * x + 1 + r)) * 2 := by
          rw [← hA'_eq]; ring
        rwa [h1, h2] at hprod
      have hdvd_mul : ((2 : ℤ) ^ (e + 1)) ∣ (A' * (2 * x + 1 + r)) :=
        (mul_dvd_mul_iff_right (by norm_num : (2 : ℤ) ≠ 0)).mp hprod2
      exact (hcop_pow2 (e + 1) A' hA'_odd).dvd_of_dvd_mul_left hdvd_mul

/-- **`τ₂(n) = (-1)^n` for every `n : ℕ` with `2^e ∣ y_n` (`e ≥ 1`):**
    The `p = 2` ideal-factorization sign simplifies identically to `(-1)^n`,
    independent of the valuation `e ≥ 1`. -/
theorem tau2_eq_neg_one_pow {Δ r : ℤ} {e n : ℕ}
    (hΔ : Δ % 8 = 1) (he : 1 ≤ e)
    (hr_sq : ((2 : ℤ) ^ (e + 2)) ∣ (r ^ 2 - Δ))
    (hr_mod4 : r % 4 = 1)
    (hy : ((2 : ℤ) ^ e) ∣ ((n : ℤ) ^ 2 + (n : ℤ) + (1 - Δ) / 4)) :
    (if ((2 : ℤ) ^ (e + 1)) ∣ (2 * (n : ℤ) + 1 - r) then (1 : ℤ) else -1) = (-1 : ℤ) ^ n := by
  have hiff := (tau2_congruence_iff_parity hΔ he hr_sq hr_mod4 hy).1
  by_cases hn : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    have hdvd : ((2 : ℤ) ^ (e + 1)) ∣ (2 * (n : ℤ) + 1 - r) := hiff.mpr hz
    simp only [hdvd, ↓reduceIte]
    have heven : Even n := ⟨n / 2, by omega⟩
    exact heven.neg_one_pow.symm
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    have hndvd : ¬ (((2 : ℤ) ^ (e + 1)) ∣ (2 * (n : ℤ) + 1 - r)) := fun h => hz (hiff.mp h)
    simp only [hndvd, ↓reduceIte]
    have hodd : Odd n := ⟨n / 2, by omega⟩
    exact hodd.neg_one_pow.symm

/-- **Exact period-2 and involution-oddness of `τ₂` for `crt_complete_sum_annihilation_complex`:**
    Because `τ₂(x) = tau2Sign x` has exact period `2` (independent of `e ≥ 1`),
    `m_p * m_rest = d * m₁` applies directly in `crt_complete_sum_annihilation_complex`
    without any extra factor of `2`. -/
theorem tau2_int_period_two {Δ r : ℤ} {e : ℕ}
    (hΔ : Δ % 8 = 1) (he : 1 ≤ e)
    (hr_sq : ((2 : ℤ) ^ (e + 2)) ∣ (r ^ 2 - Δ))
    (hr_mod4 : r % 4 = 1) :
    (∀ x : ℤ, ((2 : ℤ) ^ e) ∣ (x ^ 2 + x + (1 - Δ) / 4) →
      (if ((2 : ℤ) ^ (e + 1)) ∣ (2 * x + 1 - r) then (1 : ℤ) else -1) = tau2Sign x) ∧
    (∀ x y : ℤ, (2 : ℤ) ∣ (y - (-1 - x)) → tau2Sign y = -tau2Sign x) ∧
    (∀ x y : ℤ, (2 : ℤ) ∣ (y - x) → tau2Sign y = tau2Sign x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hy
    have hiff := (tau2_congruence_iff_parity hΔ he hr_sq hr_mod4 hy).1
    unfold tau2Sign
    by_cases hx : x % 2 = 0
    · have hdvd : ((2 : ℤ) ^ (e + 1)) ∣ (2 * x + 1 - r) := hiff.mpr hx
      simp only [hdvd, hx, ↓reduceIte]
    · have hndvd : ¬ (((2 : ℤ) ^ (e + 1)) ∣ (2 * x + 1 - r)) := fun h => hx (hiff.mp h)
      simp only [hndvd, hx, ↓reduceIte]
  · intro x y ⟨k, hk⟩
    unfold tau2Sign
    split_ifs <;> omega
  · intro x y ⟨k, hk⟩
    unfold tau2Sign
    split_ifs <;> omega

end AlmostAllL12
