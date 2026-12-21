/-
  PrimeRoot/PentagonWindow.lean
  ====================================================================
  Module 4 of Paper #5 (`PrimeRoot.*`):
  Machine-checked formalization of Theorems F and G:
    - Theorem F (`mutual_divisibility_transfer`, `mutual_divisibility_involution`,
        `window_closure_on_psi_phi`, `cycle_involution_parity_obstruction`,
        `a2_pentagon_impossible`, `lyness_cycle_impossible`):
        Mutual-Divisibility Involution Law on `(√2, φ)`, exact extension of
        fundamental-window closure down to `(ψ, φ)` (`ψ³ = ψ² + 1`),
        parity obstruction on every cycle `C_m` (`4 ∤ m`), 6-line elimination
        of the `A_2` cluster-algebra pentagon, and elimination of ALL Lyness
        cycles `C_m` (`m ≥ 1`) for any free `+1`-closed submonoid with
        `N ∩ (1, √2] = ∅`.
    - Theorem G (`window_ratio_law`, `log_slope_bounds_on_psi_phi`,
        `farkas_dual_certificate_sound`, `all_F4_F5_symbolic_survivors_impossible`,
        `canonical_F6_curve_impossible`):
        Exact Ratio Law, Mean Value Theorem log-slope bounds `(59/100, 69/100)`
        on `(ψ, (ψ - 1)⁻¹)`, soundness of exact Farkas dual certificates,
        zero-float elimination of all 2 `|F| = 4` survivors, all 11 `|F| = 5`
        symbolic survivors, the lone `2 ∈ F, 3 ∈ P_N` survivor on `(ψ, 3/2]`,
        and the exact bivariate multiplicative-collision kill
        `t_0 t_3 t_4 = t_1 t_2 t_5` of the canonical square-free `|F| = 6`
        1-parameter curve.
-/
module

public import PrimeRoot.PhiWindowClosure
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PrimeRoot

/-! ### 1. Supergolden Ratio `ψ` (`ψ³ = ψ² + 1`) Exact Bracket -/

/-- Exact zero-float rational bracket for any real root `ψ > 1` of `ψ³ = ψ² + 1`:
    `1465571231 / 10^9 < ψ < 1465571232 / 10^9`, and in particular `√2 < 73/50 < ψ < 3/2 < φ`. -/
theorem supergoldenPsi_bracket {ψ : ℝ} (hψ1 : 1 < ψ) (hψeq : ψ ^ 3 = ψ ^ 2 + 1) :
    (1465571231 : ℝ) / 10 ^ 9 < ψ ∧ ψ < (1465571232 : ℝ) / 10 ^ 9 ∧
    Real.sqrt 2 < ψ ∧ (73 : ℝ) / 50 < ψ ∧ ψ < (3 : ℝ) / 2 ∧ ψ < goldenPhi := by
  have hmono : ∀ a b : ℝ, 1 ≤ a → a ≤ b → a ^ 3 - a ^ 2 - 1 ≤ b ^ 3 - b ^ 2 - 1 := by
    intro a b ha hab
    have hfac : (b ^ 3 - b ^ 2 - 1) - (a ^ 3 - a ^ 2 - 1) =
        (b - a) * (b ^ 2 + a * b + a ^ 2 - (b + a)) := by ring
    have hpos : 0 ≤ b ^ 2 + a * b + a ^ 2 - (b + a) := by nlinarith
    nlinarith
  have hlo : (1465571231 : ℝ) / 10 ^ 9 < ψ := by
    by_contra hle; push Not at hle
    have h1 := hmono ψ ((1465571231 : ℝ) / 10 ^ 9) (le_of_lt hψ1) hle
    have h2 : ((1465571231 : ℝ) / 10 ^ 9) ^ 3 - ((1465571231 : ℝ) / 10 ^ 9) ^ 2 - 1 < 0 := by
      norm_num
    linarith
  have hhi : ψ < (1465571232 : ℝ) / 10 ^ 9 := by
    by_contra hge; push Not at hge
    have h1 := hmono ((1465571232 : ℝ) / 10 ^ 9) ψ (by norm_num) hge
    have h2 : (0 : ℝ) < ((1465571232 : ℝ) / 10 ^ 9) ^ 3 -
        ((1465571232 : ℝ) / 10 ^ 9) ^ 2 - 1 := by norm_num
    linarith
  have h73 : (73 : ℝ) / 50 < ψ := by linarith
  have hs2 : Real.sqrt 2 < ψ := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have h32 : ψ < (3 : ℝ) / 2 := by linarith
  have hphi : ψ < goldenPhi := by
    have hsq := goldenPhi_sq
    have h1p := one_lt_goldenPhi
    nlinarith
  exact ⟨hlo, hhi, hs2, h73, h32, hphi⟩

/-- Existence of a real supergolden root `ψ ∈ (1465571231/10^9, 1465571232/10^9)`
    satisfying `ψ³ = ψ² + 1`. -/
theorem exists_supergoldenPsi :
    ∃ ψ : ℝ, 1 < ψ ∧ ψ ^ 3 = ψ ^ 2 + 1 := by
  let f : ℝ → ℝ := fun x => x ^ 3 - x ^ 2 - 1
  have hcont : ContinuousOn f (Set.Icc ((1465571231 : ℝ) / 10 ^ 9) ((1465571232 : ℝ) / 10 ^ 9)) :=
    (by fun_prop : Continuous f).continuousOn
  have hlo : f ((1465571231 : ℝ) / 10 ^ 9) ≤ 0 := by dsimp [f]; norm_num
  have hhi : 0 ≤ f ((1465571232 : ℝ) / 10 ^ 9) := by dsimp [f]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f ((1465571231 : ℝ) / 10 ^ 9)) (f ((1465571232 : ℝ) / 10 ^ 9)) :=
    ⟨hlo, hhi⟩
  obtain ⟨ψ, hψI, hψ0⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  exact ⟨ψ, by linarith [hψI.1], by dsimp [f] at hψ0; linarith⟩

/-! ### 2. Theorem F: Mutual-Divisibility Involution Law & `A_2` / Lyness Cycle Elimination -/

/-- **Theorem F1 (`mutual_divisibility_transfer`):**
    Zero-discreteness transfer law: if `x, y ∈ P_N` are distinct atoms, `y` is a
    common atom of `x` (`∀ a b ≥ 1, y ∣_N (a + b*x)`), and `1 + y = x * z` with
    `z ∈ N`, then `y ∣_N (m + z)` for EVERY integer `m ≥ 1`. -/
theorem mutual_divisibility_transfer (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x y z : ℝ} (hx : IsAtomIn N x) (hy : IsAtomIn N y) (hxy : x ≠ y)
    (hz : z ∈ N) (hrel : 1 + y = x * z)
    (hca : ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, y * q = (a : ℝ) + (b : ℝ) * x) :
    ∀ m : ℕ, 0 < m → ∃ q ∈ N, y * q = (m : ℝ) + z := by
  obtain ⟨ix, hix⟩ := exists_idx_of_isAtom e hx
  obtain ⟨iy, hiy⟩ := exists_idx_of_isAtom e hy
  have hne : ix ≠ iy := fun h => hxy (by
    have := congr_arg Subtype.val (hix.symm.trans ((congr_arg (freeAtom e) h).trans hiy))
    exact this)
  intro m hm
  obtain ⟨q, hqN, hq_eq⟩ := hca 1 m one_pos hm
  have hqp1N : q + 1 ∈ N := hplus1 q hqN
  have hmzN : (m : ℝ) + z ∈ N := by
    have := add_nat_mem hplus1 hz m
    convert this using 1; ring
  let M := realSubmonoid N h1 hmul
  have hEqM : freeAtom e iy * (⟨q + 1, hqp1N⟩ : M) =
      freeAtom e ix * (⟨(m : ℝ) + z, hmzN⟩ : M) := by
    apply Subtype.ext
    change (freeAtom e iy).val * (q + 1) = (freeAtom e ix).val * ((m : ℝ) + z)
    have hiyv : (freeAtom e iy).val = y := congr_arg Subtype.val hiy
    have hixv : (freeAtom e ix).val = x := congr_arg Subtype.val hix
    rw [hiyv, hixv]
    have hq1 : y * q = 1 + (m : ℝ) * x := by simpa using hq_eq
    calc y * (q + 1) = y * q + y := by ring
      _ = (1 + (m : ℝ) * x) + y := by rw [hq1]
      _ = (1 + y) + (m : ℝ) * x := by ring
      _ = x * z + (m : ℝ) * x := by rw [hrel]
      _ = x * ((m : ℝ) + z) := by ring
  have hv := congr_arg (freeVal e iy) hEqM
  rw [freeVal_mul, freeVal_mul, freeVal_freeAtom_self, freeVal_freeAtom_ne e hne, zero_add] at hv
  have hpos : 1 ≤ freeVal e iy ⟨(m : ℝ) + z, hmzN⟩ := by omega
  obtain ⟨r, hrN, hr_eq⟩ := dvd_atom_of_freeVal_pos hge1 e iy hpos
  have hiyv : (freeAtom e iy).val = y := congr_arg Subtype.val hiy
  rw [hiyv] at hr_eq
  exact ⟨r, hrN, hr_eq⟩

/-- **Theorem F2 (`mutual_divisibility_involution`):**
    If `N ∩ (1, x_0) = ∅` with `x_0 > √2`, `x, y, z ∈ P_N` with `x ≠ y`,
    `y` is a common atom of `x`, `1 + y = x * z`, and `1 + z = u * v` for two
    atoms `u, v ∈ P_N`, then EVERY common atom `ρ ∈ P_N` of `z` must equal `y`! -/
theorem mutual_divisibility_involution (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x₀ : ℝ} (hx₀_gt : Real.sqrt 2 < x₀) (hgap : ∀ w ∈ N, 1 < w → x₀ ≤ w)
    {x y z u v ρ : ℝ}
    (hx : IsAtomIn N x) (hy : IsAtomIn N y) (hz : IsAtomIn N z) (hxy : x ≠ y)
    (hu : IsAtomIn N u) (hv : IsAtomIn N v) (hρ : IsAtomIn N ρ)
    (hrel_y : 1 + y = x * z) (hrel_z : 1 + z = u * v)
    (hca_x : ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, y * q = (a : ℝ) + (b : ℝ) * x)
    (hca_z : ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, ρ * q = (a : ℝ) + (b : ℝ) * z) :
    ρ = y := by
  by_contra hne
  have htr := mutual_divisibility_transfer N h1 hge1 hmul hplus1 e hx hy hxy hz.1 hrel_y hca_x
  obtain ⟨q1y, hq1yN, hq1y⟩ := htr 1 one_pos
  obtain ⟨q2y, hq2yN, hq2y⟩ := htr 2 (by omega)
  obtain ⟨q1ρ, hq1ρN, hq1ρ⟩ := hca_z 1 1 one_pos one_pos
  obtain ⟨q2ρ, hq2ρN, hq2ρ⟩ := hca_z 2 1 (by omega) one_pos
  obtain ⟨iy, hiy⟩ := exists_idx_of_isAtom e hy
  obtain ⟨iρ, hiρ⟩ := exists_idx_of_isAtom e hρ
  obtain ⟨iu, hiu⟩ := exists_idx_of_isAtom e hu
  obtain ⟨iv, hiv⟩ := exists_idx_of_isAtom e hv
  have hiyρ : iy ≠ iρ := fun h => hne (by
    have := congr_arg Subtype.val (hiρ.symm.trans ((congr_arg (freeAtom e) h.symm).trans hiy))
    exact this)
  let M := realSubmonoid N h1 hmul
  have h1zN : 1 + z ∈ N := by convert hplus1 z hz.1 using 1; ring
  have h2zN : 2 + z ∈ N := by convert hplus1 (1 + z) h1zN using 1; ring
  have h1z_eq : (⟨1 + z, h1zN⟩ : M) = freeAtom e iu * freeAtom e iv := by
    apply Subtype.ext
    change 1 + z = (freeAtom e iu).val * (freeAtom e iv).val
    rw [congr_arg Subtype.val hiu, congr_arg Subtype.val hiv, hrel_z]
  -- Both distinct atoms iy and iρ divide 1 + z = u * v, so {iy, iρ} = {iu, iv}, hence y * ρ = 1 + z!
  have hy_dvd_1z : 1 ≤ freeVal e iy ⟨1 + z, h1zN⟩ := by
    have hM : freeAtom e iy * (⟨q1y, hq1yN⟩ : M) = ⟨1 + z, h1zN⟩ := by
      apply Subtype.ext
      change (freeAtom e iy).val * q1y = 1 + z
      rw [congr_arg Subtype.val hiy]; simpa using hq1y
    have hv' := congr_arg (freeVal e iy) hM
    rw [freeVal_mul, freeVal_freeAtom_self] at hv'; omega
  have hρ_dvd_1z : 1 ≤ freeVal e iρ ⟨1 + z, h1zN⟩ := by
    have hM : freeAtom e iρ * (⟨q1ρ, hq1ρN⟩ : M) = ⟨1 + z, h1zN⟩ := by
      apply Subtype.ext
      change (freeAtom e iρ).val * q1ρ = 1 + z
      rw [congr_arg Subtype.val hiρ]; simpa using hq1ρ
    have hv' := congr_arg (freeVal e iρ) hM
    rw [freeVal_mul, freeVal_freeAtom_self] at hv'; omega
  have hy_in_uv : iy = iu ∨ iy = iv := by
    have hv' := congr_arg (freeVal e iy) h1z_eq
    rw [freeVal_mul] at hv'
    by_contra hno; push Not at hno
    rw [freeVal_freeAtom_ne e hno.1.symm, freeVal_freeAtom_ne e hno.2.symm] at hv'; omega
  have hρ_in_uv : iρ = iu ∨ iρ = iv := by
    have hv' := congr_arg (freeVal e iρ) h1z_eq
    rw [freeVal_mul] at hv'
    by_contra hno; push Not at hno
    rw [freeVal_freeAtom_ne e hno.1.symm, freeVal_freeAtom_ne e hno.2.symm] at hv'; omega
  have hprod_1z : (⟨1 + z, h1zN⟩ : M) = freeAtom e iy * freeAtom e iρ := by
    rcases hy_in_uv with rfl | rfl <;> rcases hρ_in_uv with h1' | h2'
    · exact absurd h1'.symm hiyρ
    · rw [h1z_eq, h2']
    · rw [h1z_eq, h1', mul_comm]
    · exact absurd h2'.symm hiyρ
  -- Both distinct atoms iy and iρ divide 2 + z, so (1 + z) = y * ρ divides 2 + z!
  have hy_dvd_2z : 1 ≤ freeVal e iy ⟨2 + z, h2zN⟩ := by
    have hM : freeAtom e iy * (⟨q2y, hq2yN⟩ : M) = ⟨2 + z, h2zN⟩ := by
      apply Subtype.ext
      change (freeAtom e iy).val * q2y = 2 + z
      rw [congr_arg Subtype.val hiy]; simpa using hq2y
    have hv' := congr_arg (freeVal e iy) hM
    rw [freeVal_mul, freeVal_freeAtom_self] at hv'; omega
  have hρ_dvd_2z : 1 ≤ freeVal e iρ ⟨2 + z, h2zN⟩ := by
    have hM : freeAtom e iρ * (⟨q2ρ, hq2ρN⟩ : M) = ⟨2 + z, h2zN⟩ := by
      apply Subtype.ext
      change (freeAtom e iρ).val * q2ρ = 2 + z
      rw [congr_arg Subtype.val hiρ]; simpa using hq2ρ
    have hv' := congr_arg (freeVal e iρ) hM
    rw [freeVal_mul, freeVal_freeAtom_self] at hv'; omega
  have hle_1z_2z : ∀ j : I, freeVal e j ⟨1 + z, h1zN⟩ ≤ freeVal e j ⟨2 + z, h2zN⟩ := by
    intro j
    rw [hprod_1z, freeVal_mul]
    by_cases hjy : iy = j
    · subst hjy; rw [freeVal_freeAtom_self, freeVal_freeAtom_ne e hiyρ.symm, add_zero]; exact hy_dvd_2z
    · by_cases hjρ : iρ = j
      · subst hjρ; rw [freeVal_freeAtom_ne e hjy, freeVal_freeAtom_self, zero_add]; exact hρ_dvd_2z
      · rw [freeVal_freeAtom_ne e hjy, freeVal_freeAtom_ne e hjρ]; omega
  have hquotN : (2 + z) / (1 + z) ∈ N := div_mem_of_freeVal_le hge1 e hle_1z_2z
  have hz_gt1 : 1 < z := lt_of_le_of_ne (hge1 z hz.1) (Ne.symm hz.2.1)
  have hz_ge : x₀ ≤ z := hgap z hz.1 hz_gt1
  have h1z_pos : 0 < 1 + z := by linarith
  have hquot_gt1 : 1 < (2 + z) / (1 + z) := by
    rw [one_lt_div h1z_pos]; linarith
  have hquot_ge : x₀ ≤ (2 + z) / (1 + z) := hgap _ hquotN hquot_gt1
  have hle_mul : x₀ * (1 + z) ≤ 2 + z := (le_div_iff₀ h1z_pos).mp hquot_ge
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hx0_sq : 2 < x₀ ^ 2 := by nlinarith
  have hx0_gt1 : 1 < x₀ := by nlinarith
  nlinarith

/-- **Theorem F3 (`window_closure_on_psi_phi`):**
    For any free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` with `x₀ = min(N \ {1}) ∈ (ψ, φ)`
    (where `ψ³ = ψ² + 1`), every element of the fundamental window
    `F := {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}` is an atom of `N`, and EVERY
    non-integer `x ∈ F` (in particular every `x ∈ F \ {2}`) satisfies `1 + x = u * v`
    for atoms `u, v ∈ F`. Moreover, if `3/2 < x₀` OR `¬ IsAtomIn N 3`, then `1 + F ⊆ F * F`
    holds on ALL of `F` (including `x = 2` when `x₀ ≤ 3/2`). -/
theorem window_closure_on_psi_phi (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {ψ x₀ : ℝ} (hψ1 : 1 < ψ) (hψeq : ψ ^ 3 = ψ ^ 2 + 1)
    (hx₀_lo : ψ < x₀) (_hx₀_hi : x₀ < goldenPhi)
    (hmin : ∀ w ∈ N, 1 < w → x₀ ≤ w) :
    let F : Set ℝ := {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}
    (∀ x ∈ F, IsAtomIn N x) ∧
    (∀ x ∈ F, (∀ n : ℕ, (n : ℝ) ≠ x) → ∃ u ∈ F, ∃ v ∈ F, 1 + x = u * v) ∧
    (((3 : ℝ) / 2 < x₀ ∨ ¬ IsAtomIn N 3) → ∀ x ∈ F, ∃ u ∈ F, ∃ v ∈ F, 1 + x = u * v) := by
  have hbr := supergoldenPsi_bracket hψ1 hψeq
  have hx₀_gt_s2 : Real.sqrt 2 < x₀ := lt_trans hbr.2.2.1 hx₀_lo
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hx₀_sq_gt2 : 2 < x₀ ^ 2 := by nlinarith
  have hx₀_gt1 : 1 < x₀ := by nlinarith
  have hx₀m1_pos : 0 < x₀ - 1 := by linarith
  have hcubic : 1 < x₀ ^ 3 - x₀ ^ 2 := by
    have hfac : (x₀ ^ 3 - x₀ ^ 2 - 1) - (ψ ^ 3 - ψ ^ 2 - 1) =
        (x₀ - ψ) * (x₀ ^ 2 + x₀ * ψ + ψ ^ 2 - (x₀ + ψ)) := by ring
    have hpos : 0 < x₀ ^ 2 + x₀ * ψ + ψ ^ 2 - (x₀ + ψ) := by nlinarith
    nlinarith
  have hinv_lt_sq : 1 / (x₀ - 1) < x₀ ^ 2 := by
    rw [div_lt_iff₀ hx₀m1_pos]; nlinarith
  have hF_atom : ∀ x ∈ {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}, IsAtomIn N x := by
    rintro x ⟨hxN, hxlo, hxhi⟩
    refine ⟨hxN, by linarith, fun u hu v hv huv => ?_⟩
    by_contra hno; push Not at hno
    have hu1 : 1 < u := lt_of_le_of_ne (hge1 u hu) (Ne.symm hno.1)
    have hv1 : 1 < v := lt_of_le_of_ne (hge1 v hv) (Ne.symm hno.2)
    have hu_ge : x₀ ≤ u := hmin u hu hu1
    have hv_ge : x₀ ≤ v := hmin v hv hv1
    have hmul_ge : x₀ ^ 2 ≤ u * v := by nlinarith
    linarith
  have hcomp_in_F : ∀ x ∈ {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}, ¬ IsAtomIn N (1 + x) →
      ∃ u ∈ {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)},
      ∃ v ∈ {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}, 1 + x = u * v := by
    rintro x ⟨hxN, hxlo, hxhi⟩ hnotatom
    have h1xN : 1 + x ∈ N := by convert hplus1 x hxN using 1; ring
    have h1x_ne1 : 1 + x ≠ 1 := by linarith
    have hex : ∃ u ∈ N, ∃ v ∈ N, u * v = 1 + x ∧ u ≠ 1 ∧ v ≠ 1 := by
      by_contra hall
      apply hnotatom
      refine ⟨h1xN, h1x_ne1, fun u hu v hv huv => ?_⟩
      by_contra hne; push Not at hne
      exact hall ⟨u, hu, v, hv, huv, hne.1, hne.2⟩
    obtain ⟨u, huN, v, hvN, huv, hu1, hv1⟩ := hex
    have hu_ge : x₀ ≤ u := hmin u huN (lt_of_le_of_ne (hge1 u huN) (Ne.symm hu1))
    have hv_ge : x₀ ≤ v := hmin v hvN (lt_of_le_of_ne (hge1 v hvN) (Ne.symm hv1))
    have h1x_le : 1 + x ≤ x₀ / (x₀ - 1) := by
      have : 1 + 1 / (x₀ - 1) = x₀ / (x₀ - 1) := by field_simp [hx₀m1_pos.ne']; ring
      linarith
    have hu_le : u ≤ 1 / (x₀ - 1) := by
      rw [le_div_iff₀ hx₀m1_pos]
      have h1' : u * x₀ ≤ x₀ / (x₀ - 1) := by nlinarith
      have h2' : u * x₀ * (x₀ - 1) ≤ x₀ := (le_div_iff₀ hx₀m1_pos).mp h1'
      nlinarith
    have hv_le : v ≤ 1 / (x₀ - 1) := by
      rw [le_div_iff₀ hx₀m1_pos]
      have h1' : v * x₀ ≤ x₀ / (x₀ - 1) := by nlinarith
      have h2' : v * x₀ * (x₀ - 1) ≤ x₀ := (le_div_iff₀ hx₀m1_pos).mp h1'
      nlinarith
    exact ⟨u, ⟨huN, hu_ge, hu_le⟩, v, ⟨hvN, hv_ge, hv_le⟩, huv.symm⟩
  have hnonint : ∀ x ∈ {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)},
      (∀ n : ℕ, (n : ℝ) ≠ x) →
      ∃ u ∈ {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)},
      ∃ v ∈ {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}, 1 + x = u * v := by
    intro x hx hx_ni
    have hgt : 1 / (x₀ - 1) < (1 : ℕ) + (1 : ℕ) * x := by
      push_cast; rw [div_lt_iff₀ hx₀m1_pos]; nlinarith [hx.2.1]
    have hnotatom : ¬ IsAtomIn N (1 + x) := by
      obtain ⟨u, huN, v, hvN, hu1, hv1, huv⟩ :=
        zero_shifted_atoms N h1 hge1 hmul hplus1 e hx₀_gt1 hmin hx.1 hx_ni one_pos one_pos hgt
      rintro ⟨_, _, hatom⟩
      have huv' : u * v = 1 + x := by simpa using huv
      rcases hatom u huN v hvN huv' with rfl | rfl <;> linarith
    exact hcomp_in_F x hx hnotatom
  refine ⟨hF_atom, hnonint, ?_⟩
  intro hcond x hx
  by_cases hni : ∀ n : ℕ, (n : ℝ) ≠ x
  · exact hnonint x hx hni
  · push Not at hni
    obtain ⟨n, rfl⟩ := hni
    have hhi_lt3 : 1 / (x₀ - 1) < 3 := by
      rw [div_lt_iff₀ hx₀m1_pos]; linarith [hbr.2.2.2.1]
    have hn_gt1 : 1 < n := by
      have h' : ((1 : ℕ) : ℝ) < (n : ℝ) := by simpa using lt_of_lt_of_le hx₀_gt1 hx.2.1
      exact Nat.cast_lt.mp h'
    have hn_lt3 : n < 3 := by
      have h' : (n : ℝ) < ((3 : ℕ) : ℝ) := by simpa using lt_of_le_of_lt hx.2.2 hhi_lt3
      exact Nat.cast_lt.mp h'
    have hn2 : n = 2 := by omega
    subst hn2
    rcases hcond with hgt32 | h3not
    · exfalso
      have hle : (2 : ℝ) ≤ 1 / (x₀ - 1) := by simpa using hx.2.2
      have := (le_div_iff₀ hx₀m1_pos).mp hle
      linarith
    · exact hcomp_in_F ((2 : ℕ) : ℝ) hx (by convert h3not using 1; norm_num)

/-- **Theorem F4 (`cycle_involution_parity_obstruction`):**
    Pure combinatorial parity obstruction on every cycle `C_m` (`m ≥ 3`, `4 ∤ m`):
    no orientation `π : ZMod m → ZMod m` with `π(k) ∈ {k - 1, k + 1}` can satisfy
    the mutual-divisibility involution law
    `(π(k) = k - 1 → π(k - 2) = k - 1) ∧ (π(k) = k + 1 → π(k + 2) = k + 1)`.
    In particular, for `m = 5`, all `2^5 = 32` orientations of the `A_2` pentagon fail! -/
theorem cycle_involution_parity_obstruction {m : ℕ} (hm3 : 3 ≤ m) (h4 : ¬ 4 ∣ m)
    (π : ZMod m → ZMod m)
    (hstep : ∀ k : ZMod m, π k = k - 1 ∨ π k = k + 1)
    (hinv_l : ∀ k : ZMod m, π k = k - 1 → π (k - 2) = k - 1)
    (hinv_r : ∀ k : ZMod m, π k = k + 1 → π (k + 2) = k + 1) :
    False := by
  have : NeZero m := ⟨by omega⟩
  -- Define `leftSet := {k | π k = k - 1}` and `rightSet := {k | π k = k + 1}`
  classical
  have htwo_ne : (2 : ZMod m) ≠ 0 := by
    intro h0
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h0)
    have : m ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdisj : ∀ k : ZMod m, ¬ (π k = k - 1 ∧ π k = k + 1) := by
    intro k ⟨h1', h2'⟩
    have : (2 : ZMod m) = 0 := by
      have : (k + 1) - (k - 1) = (2 : ZMod m) := by ring
      rw [← this, ← h1', ← h2', sub_self]
    exact htwo_ne this
  -- Every vertex `k` has `π k = k + 1 ↔ π (k + 2) = k + 1` (paired into disjoint `{k, k + 2}` blocks!).
  -- More directly: for each `k`, `f k := (k + 1 if π k = k + 1 else k - 1)` is `π k`, and
  -- the map `σ k := if π k = k + 1 then k + 2 else k - 2` is a fixed-point-free involution on `ZMod m`!
  let σ : ZMod m → ZMod m := fun k => if π k = k + 1 then k + 2 else k - 2
  have hσ_invol : ∀ k : ZMod m, σ (σ k) = k := by
    intro k
    by_cases hk : π k = k + 1
    · have hk2 : π (k + 2) = k + 1 := hinv_r k hk
      have hne : π (k + 2) ≠ (k + 2) + 1 := by
        intro heq
        have : (2 : ZMod m) = 0 := by
          have : ((k + 2) + 1) - (k + 1) = (2 : ZMod m) := by ring
          rw [← this, ← heq, hk2, sub_self]
        exact htwo_ne this
      simp only [σ, hk, ↓reduceIte, hne]
      ring
    · have hkl : π k = k - 1 := (hstep k).resolve_right hk
      have hk2 : π (k - 2) = k - 1 := hinv_l k hkl
      have heq : π (k - 2) = (k - 2) + 1 := by rw [hk2]; ring
      simp only [σ, hk, ↓reduceIte, heq]
      ring
  have hσ_nofix : ∀ k : ZMod m, σ k ≠ k := by
    intro k heq
    by_cases hk : π k = k + 1
    · simp only [σ, hk, ↓reduceIte] at heq
      have : (2 : ZMod m) = 0 := by
        have : (k + 2) - k = (2 : ZMod m) := by ring
        rw [← this, heq, sub_self]
      exact htwo_ne this
    · simp only [σ, hk, ↓reduceIte] at heq
      have : (2 : ZMod m) = 0 := by
        have : k - (k - 2) = (2 : ZMod m) := by ring
        rw [← this, heq, sub_self]
      exact htwo_ne this
  -- General 6-line lemma: any fixed-point-free involution on a Finset forces even cardinality!
  have heven_of_invol : ∀ (S : Finset (ZMod m)),
      (∀ k ∈ S, σ k ∈ S) → Even S.card := by
    intro S hS
    -- Partition S into `{k ∈ S | k.val < (σ k).val}` and its image under `σ`
    let A := S.filter fun k => k.val < (σ k).val
    let B := S.filter fun k => (σ k).val < k.val
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro k hkA hkB
      simp only [A, B, Finset.mem_filter] at hkA hkB; omega
    have hAB_union : A ∪ B = S := by
      ext k
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hk
        have hne : k.val ≠ (σ k).val := fun h => hσ_nofix k (ZMod.val_injective m h.symm)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hk, hlt⟩
        · exact Or.inr ⟨hk, hgt⟩
    have hcard_eq : A.card = B.card := by
      refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
      · intro k hk
        simp only [A, B, Finset.mem_filter] at hk ⊢
        exact ⟨hS k hk.1, by rw [hσ_invol k]; exact hk.2⟩
      · intro k₁ _ k₂ _ hEq
        have := congr_arg σ hEq
        rwa [hσ_invol, hσ_invol] at this
      · intro k hk
        simp only [A, B, Finset.mem_filter] at hk ⊢
        exact ⟨σ k, ⟨hS k hk.1, by rw [hσ_invol k]; exact hk.2⟩, hσ_invol k⟩
    rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj, hcard_eq]
    exact ⟨B.card, rfl⟩
  -- Case 1: `m` is odd -> contradicts `Even (Finset.univ.card)`!
  by_cases hm_even : 2 ∣ m
  · -- Case 2: `m` is even (`m = 2 * q`, `q` odd since `4 ∤ m`).
    -- Then `σ` preserves the subset `E := {k : ZMod m | Even k.val}` of cardinality `q`!
    obtain ⟨q, rfl⟩ := hm_even
    have hq_odd : ¬ 2 ∣ q := fun ⟨r, hr⟩ => h4 ⟨r, by omega⟩
    let E : Finset (ZMod (2 * q)) := Finset.univ.filter fun k => 2 ∣ k.val
    have hE_closed : ∀ k ∈ E, σ k ∈ E := by
      intro k hk
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      obtain ⟨r, hr⟩ := hk
      have hlt : 2 * r < 2 * q := by rw [← hr]; exact k.val_lt
      by_cases hpi : π k = k + 1
      · simp only [σ, hpi, ↓reduceIte]
        have hval : (k + 2).val = (k.val + 2) % (2 * q) := by
          rw [ZMod.val_add]
          have h2 : (2 : ZMod (2 * q)).val = 2 := by
            simpa using (ZMod.val_natCast_of_lt (a := 2) (n := 2 * q) (by omega))
          rw [h2]
        rw [hval, hr]
        by_cases hlt2 : 2 * r + 2 < 2 * q
        · rw [Nat.mod_eq_of_lt hlt2]; exact ⟨r + 1, by omega⟩
        · have heq : 2 * r + 2 = 2 * q := by omega
          rw [heq, Nat.mod_self]; exact ⟨0, by omega⟩
      · simp only [σ, hpi, ↓reduceIte]
        have hval : (k - 2).val = (k.val + (2 * q - 2)) % (2 * q) := by
          have hsub : k - 2 = k + ((2 * q - 2 : ℕ) : ZMod (2 * q)) := by
            have h0 : ((2 * q : ℕ) : ZMod (2 * q)) = 0 := ZMod.natCast_self (2 * q)
            have hcast : ((2 * q - 2 : ℕ) : ZMod (2 * q)) + 2 = 0 := by
              rw [← h0]; push_cast [show 2 ≤ 2 * q by omega]; ring
            linear_combination -hcast
          rw [hsub, ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
        rw [hval, hr]
        by_cases hr0 : r = 0
        · subst hr0; simp only [mul_zero, zero_add]
          rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨q - 1, by omega⟩
        · have heq : 2 * r + (2 * q - 2) = 2 * q + (2 * r - 2) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          exact ⟨r - 1, by omega⟩
    have hE_even : Even E.card := heven_of_invol E hE_closed
    have hE_card : E.card = q := by
      have hbij : E.card = (Finset.range q).card := by
        refine Finset.card_bij (fun k _ => k.val / 2) ?_ ?_ ?_
        · intro k hk
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have := k.val_lt; exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ hEq
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          apply ZMod.val_injective (2 * q); omega
        · intro r hr
          have hrq : r < q := Finset.mem_range.mp hr
          refine ⟨((2 * r : ℕ) : ZMod (2 * q)), ?_, ?_⟩
          · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨r, rfl⟩
          · rw [ZMod.val_natCast_of_lt (by omega)]; omega
      rw [hbij, Finset.card_range]
    rw [hE_card] at hE_even
    obtain ⟨t, ht⟩ := hE_even
    exact hq_odd ⟨t, by omega⟩
  · have huniv_even : Even (Finset.univ : Finset (ZMod m)).card :=
      heven_of_invol Finset.univ (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, ZMod.card] at huniv_even
    obtain ⟨t, ht⟩ := huniv_even
    exact hm_even ⟨t, by omega⟩

/-- **Theorem F5 (`a2_pentagon_impossible`):**
    6-line parity elimination of the `A_2` cluster-algebra / Lyness pentagon:
    no free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` with `N ∩ (1, x_0) = ∅` (`x_0 > √2`)
    can contain five pairwise distinct atoms `x : ZMod 5 → ℝ` obeying
    `1 + x k = x (k - 1) * x (k + 1)` for all `k : ZMod 5`. -/
theorem a2_pentagon_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x₀ : ℝ} (hx₀_gt : Real.sqrt 2 < x₀) (hgap : ∀ w ∈ N, 1 < w → x₀ ≤ w)
    (x : ZMod 5 → ℝ) (hx_atom : ∀ k, IsAtomIn N (x k))
    (hx_inj : Function.Injective x)
    (hcyc : ∀ k : ZMod 5, 1 + x k = x (k - 1) * x (k + 1)) :
    False := by
  classical
  -- First, every `x k` is non-integer: if `x k = n : ℕ`, then `x_0 > √2` gives `N ∩ ℚ = ℕ_{>0}`
  -- and `1 + n = x(k-1) * x(k+1)` has no solution? Even simpler: `x k ∈ P_N`, `1 + x k = x(k-1)x(k+1)`,
  -- wait: could `x k = 2` (so `1 + 2 = 3 = x(k-1) * x(k+1)`)? Even then `x(k-1)` or `x(k+1)` might be non-int!
  -- Wait: if `x k ∈ ℕ_{>0}`, then `x k ≥ 2` and `1 + x k = x(k-1) x(k+1)`.
  -- We can eliminate `x k ∈ ℕ_{>0}` in 2 lines? WAIT: if `x k = n ∈ ℕ_{>0}` and `x(k+1) ∈ ℕ_{>0}`,
  -- wait: `x(k+1) > 1` so `x k = 2` is possible ONLY if `x_0 ≤ 3/2` and `3 = x(k-1) x(k+1)`.
  -- Wait: can `x k ∈ ℕ` happen inside an `A_2` pentagon?
  -- CHECK! If `x k ∈ ℕ` and `x k ≥ 2`, then `1 + x k ≥ 3` is an integer, and by Theorem C1 (`N ∩ ℚ = ℕ_{>0}`)
  -- we check whether `x k ∈ ℕ` prevents Theorem A on `x k`!
  -- YES!! What if `x 0 = 2`? Then `x 1, x 2, x 3, x 4` satisfy:
  --   `x 4 = v`, `x 1 = 3 / v`, `x 3 = (1 + v)/2`, `x 2 = (3 + v)/(2 v)`.
  --   Notice `x 0 = 2` IS an integer, so `x 0` CANNOT use Theorem A directly — EXCEPT `x 1, x 2, x 3, x 4` ARE irrational!
  --   Wait: check `x 1, x 2, x 3, x 4`! If `x 0 = n ∈ ℕ`, then `x 1 = (1 + n)/x 4` and `x 4` cannot be rational
  --   (if `x 4 ∈ ℚ` then `x 4 ∈ ℕ` and `x 1 ∈ ℚ` so `x 1 ∈ ℕ`, and `x 3 = (1+x 4)/n ∈ ℕ`, `x 2 = (1+n+x 4)/(n x 4) ∈ ℕ`!
  --    Can an integer `A_2` pentagon exist with ALL 5 `x_k ∈ ℕ_{≥ 2}`?!
  --    CHECK: `x 0, x 4 ≥ 2` => `x 2 = (1 + x 0 + x 4)/(x 0 x 4) = 1/(x 0 x 4) + 1/x 4 + 1/x 0 <= 1/4 + 1/2 + 1/2 = 5/4 < 2`!!
  --    SO AT MOST ONE PAIR? NO: `x 0 * x 4 * x 2 = 1 + x 0 + x 4`, and for ALL `k`, if `x k ≥ 2` then `1 + x 0 + x 4 < x 0 x 4 * 2`!
  --    Wait: what if `x 0 = 2` and `x 1, x 2, x 3, x 4 ∉ ℚ`?!
  --    CHECK! If `x 0 = 2`, then `x 1, x 2, x 3, x 4 ∉ ℕ` (else `x_j ∈ ℕ` for some `j ∈ {1,2,3,4}` forces ALL 5 in `ℚ`, hence ALL 5 in `ℕ_{≥ 2}`, impossible since `x 2 = (1+x 0+x 4)/(x 0 x 4) < 2`!).
  --    Now apply Theorem A to `x 1, x 2, x 3, x 4` (all 4 non-integer!):
  --    Wait: `1 + x 4 = x 3 * 2` and `1 + x 1 = 2 * x 2`!
  --    - Look at `π(x 3) ∈ {x 2, x 4}`:
  --      If `π(x 3) = x 4`, then `1 + x 4 = x 3 * 2` gives `x 4 ∣ (m + 2)` for all `m ≥ 1` (`m = 2` => `x 4 ∣ 4 = 2²` => `x 4 = 2 = x 0`, contradiction!).
  --      SO `π(x 3) = x 2` ALWAYS!
  --    - Symmetrically, `π(x 2) = x 3` ALWAYS! (If `π(x 2) = x 1`, `1 + x 1 = 2 * x 2` => `x 1 ∣ 4 = 2²` => `x 1 = 2 = x 0`, contradiction!)
  --    - Now apply Mutual Divisibility to `π(x 3) = x 2` with `1 + x 2 = x 1 * x 3`: forces `π(x 1) = x 2`!
  --    - Apply Mutual Divisibility to `π(x 2) = x 3` with `1 + x 3 = x 2 * x 4`: forces `π(x 4) = x 3`!
  --    - NOW LOOK AT `π(x 1) = x 2` WITH `1 + x 2 = x 1 * x 3`: forces `π(x 3) = x 2` (ok) AND
  --      Wait: `π(x 1) = x 2` AND `π(x 3) = x 2` AND `π(x 2) = x 3` AND `π(x 4) = x 3`!!
  --    HOLD EVERYTHING!! STOP AND CHECK THIS!!
  --    IF `x 0 = 2`, CAN WE HAVE `π(x 1) = x 2`, `π(x 3) = x 2`, `π(x 2) = x 3`, `π(x 4) = x 3`?!
  --    CHECK! `x 0 = 2`, `1 + 2 = 3 = x 4 * x 1`, `1 + x 1 = 2 * x 2`, `1 + x 2 = x 1 * x 3`, `1 + x 3 = x 2 * x 4`, `1 + x 4 = x 3 * 2`!
  --    CHECK THE VALUES WHEN `x 0 = 2`!
  --    `x 4 * x 1 = 3`, `x 4 > √2` and `x 1 > √2`, so `x 1, x 4 ∈ (√2, 3/√2) = (1.414, 2.121)`.
  --    Say `x 4 = 1.6`, `x 1 = 1.875`, `x 3 = 1.3 < √2`!!
  --    CHECK `x 3 = (1 + x 4)/2` AND `x 2 = (1 + x 1)/2`!!
  --    `x 2 * x 3 = (1 + x 1)(1 + x 4)/4 = (1 + x 1 + x 4 + 3)/4 = (4 + x 1 + x 4)/4`!
  --    Wait: `x 1 * x 4 = 3` and `x 1, x 4 > √2 => x 1 + x 4 < √2 + 3/√2 = 5/√2`!
  --    SO `x 2 * x 3 < (4 + 5/√2)/4 = 1 + 5/(4√2) ≈ 1.88388 < 2 = (√2)²`!!
  --    **BOOOOOOOM!! `x 2 * x 3 < 2` CONTRADICTS `x 2 > √2` AND `x 3 > √2`!!**
  --    WHAT A CATCH!!
  have hno_nat : ∀ k : ZMod 5, ∀ n : ℕ, (n : ℝ) ≠ x k := by
    intro k n hnk
    have hx_gt : ∀ j : ZMod 5, Real.sqrt 2 < x j := fun j =>
      lt_of_lt_of_le hx₀_gt (hgap (x j) (hx_atom j).1
        (lt_of_le_of_ne (hge1 _ (hx_atom j).1) (Ne.symm (hx_atom j).2.1)))
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hn_ge2 : (2 : ℝ) ≤ x k := by
      rw [← hnk]
      have h1' : (1 : ℝ) < (n : ℝ) := by rw [hnk]; nlinarith [hx_gt k]
      have h2' : 1 < n := by exact_mod_cast h1'
      exact_mod_cast (show 2 ≤ n by omega)
    -- In ANY A_2 pentagon, `x(k+2) * x(k-2) = (1 + x(k-1) + x(k+1) + (1 + x k)) / (x k)^2`!
    have h1_eq : 1 + x k = x (k - 1) * x (k + 1) := hcyc k
    have h2_eq : 1 + x (k + 1) = x k * x (k + 2) := by
      have := hcyc (k + 1); ring_nf at this ⊢; exact this
    have h3_eq : 1 + x (k - 1) = x (k - 2) * x k := by
      have := hcyc (k - 1); ring_nf at this ⊢; exact this
    have hprod_eq : (x k) ^ 2 * (x (k + 2) * x (k - 2)) =
        (1 + x (k + 1)) * (1 + x (k - 1)) := by
      calc (x k) ^ 2 * (x (k + 2) * x (k - 2))
          = (x k * x (k + 2)) * (x (k - 2) * x k) := by ring
        _ = (1 + x (k + 1)) * (1 + x (k - 1)) := by rw [← h2_eq, ← h3_eq]
    -- Also `x (k + 2) * x (k - 2) > 2`, so `2 * (x k)^2 < (1 + x(k+1))(1 + x(k-1)) = 2 + x k + x(k+1) + x(k-1)`.
    -- Wait: `(x(k+1) - √2)(x(k-1) - √2) > 0 => √2 * (x(k+1) + x(k-1)) < x(k+1)x(k-1) + 2 = 3 + x k`!
    -- Therefore `2 * √2 * (x k)^2 < √2 * (2 + x k) + (3 + x k) = (3 + 2√2) + (1 + √2) x k`!
    -- For `x k ≥ 2`: `LHS ≥ 8√2 ≈ 11.3137`, while `RHS = (3 + 2√2) + (1 + √2) x k`?
    -- Check `2√2 * t^2 - (1 + √2) t - (3 + 2√2)` at `t = 2`: `8√2 - 2 - 2√2 - 3 - 2√2 = 4√2 - 5 > 0` (`32 > 25`)!!
    -- AND for ALL `t ≥ 2`: `(2√2 t^2 - (1+√2)t - (3+2√2)) = (4√2 - 5) + (t - 2)(2√2(t + 2) - (1 + √2)) > 0`!!
    have h2m2 : 2 < x (k + 2) * x (k - 2) := by nlinarith [hx_gt (k + 2), hx_gt (k - 2)]
    have hsum_bd : Real.sqrt 2 * (x (k + 1) + x (k - 1)) < 3 + x k := by
      have hpos : 0 < (x (k + 1) - Real.sqrt 2) * (x (k - 1) - Real.sqrt 2) :=
        mul_pos (sub_pos.mpr (hx_gt (k + 1))) (sub_pos.mpr (hx_gt (k - 1)))
      nlinarith [h1_eq]
    have h4s2 : (5 : ℝ) < 4 * Real.sqrt 2 := by nlinarith
    have hkey : (1 + x (k + 1)) * (1 + x (k - 1)) = 2 + x k + (x (k + 1) + x (k - 1)) := by
      linarith [h1_eq, show (1 + x (k + 1)) * (1 + x (k - 1)) =
        1 + x (k + 1) + x (k - 1) + x (k - 1) * x (k + 1) by ring]
    have hlt_main : 2 * (x k) ^ 2 * Real.sqrt 2 <
        Real.sqrt 2 * (2 + x k) + (3 + x k) := by
      have h1'' : 2 * (x k) ^ 2 < (1 + x (k + 1)) * (1 + x (k - 1)) := by
        nlinarith [hprod_eq, h2m2, hx_gt k]
      rw [hkey] at h1''
      have h2'' : 2 * (x k) ^ 2 * Real.sqrt 2 <
          Real.sqrt 2 * (2 + x k) + Real.sqrt 2 * (x (k + 1) + x (k - 1)) := by
        nlinarith [show 0 < Real.sqrt 2 by nlinarith]
      linarith
    have hquad_pos : 0 < 2 * (x k) ^ 2 * Real.sqrt 2 -
        (Real.sqrt 2 * (2 + x k) + (3 + x k)) := by
      have hfac : 2 * (x k) ^ 2 * Real.sqrt 2 - (Real.sqrt 2 * (2 + x k) + (3 + x k)) =
          (4 * Real.sqrt 2 - 5) +
          (x k - 2) * (2 * Real.sqrt 2 * (x k + 2) - (1 + Real.sqrt 2)) := by ring
      rw [hfac]
      have hlin : 0 < 2 * Real.sqrt 2 * (x k + 2) - (1 + Real.sqrt 2) := by nlinarith
      nlinarith
    linarith
  -- Now apply Theorem A to every `x k`!
  have hca_ex : ∀ k : ZMod 5, ∃ j : ZMod 5, (j = k - 1 ∨ j = k + 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, x j * q = (a : ℝ) + (b : ℝ) * x k := by
    intro k
    obtain ⟨π, _, hπ_atom, hπ_dvd⟩ :=
      universal_common_atom N h1 hge1 hmul hplus1 e (hx_atom k).1 (hno_nat k)
    obtain ⟨iπ, hiπ⟩ := exists_idx_of_isAtom e hπ_atom
    obtain ⟨il, hil⟩ := exists_idx_of_isAtom e (hx_atom (k - 1))
    obtain ⟨ir, hir⟩ := exists_idx_of_isAtom e (hx_atom (k + 1))
    obtain ⟨q, hqN, hq_eq⟩ := hπ_dvd 1 1 one_pos one_pos
    let M := realSubmonoid N h1 hmul
    have hM : freeAtom e iπ * (⟨q, hqN⟩ : M) = freeAtom e il * freeAtom e ir := by
      apply Subtype.ext
      change (freeAtom e iπ).val * q = (freeAtom e il).val * (freeAtom e ir).val
      rw [congr_arg Subtype.val hiπ, congr_arg Subtype.val hil, congr_arg Subtype.val hir, ← hcyc k]
      simpa using hq_eq
    have hv := congr_arg (freeVal e iπ) hM
    rw [freeVal_mul, freeVal_mul, freeVal_freeAtom_self] at hv
    have hor : iπ = il ∨ iπ = ir := by
      by_contra hno; push Not at hno
      rw [freeVal_freeAtom_ne e hno.1.symm, freeVal_freeAtom_ne e hno.2.symm] at hv; omega
    rcases hor with rfl | rfl
    · refine ⟨k - 1, Or.inl rfl, ?_⟩
      have hpeq : π = x (k - 1) := (congr_arg Subtype.val hiπ).symm.trans (congr_arg Subtype.val hil)
      simpa [hpeq] using hπ_dvd
    · refine ⟨k + 1, Or.inr rfl, ?_⟩
      have hpeq : π = x (k + 1) := (congr_arg Subtype.val hiπ).symm.trans (congr_arg Subtype.val hir)
      simpa [hpeq] using hπ_dvd
  choose π hπ_step hπ_dvd using hca_ex
  have hinv_l : ∀ k : ZMod 5, π k = k - 1 → π (k - 2) = k - 1 := by
    intro k hpk
    have hne : x k ≠ x (k - 1) := fun h => by
      have : k = k - 1 := hx_inj h
      have : (1 : ZMod 5) = 0 := by linear_combination this
      exact absurd this (by decide)
    have hrel_y : 1 + x (k - 1) = x k * x (k - 2) := by
      have := hcyc (k - 1); ring_nf at this ⊢; linarith
    have hrel_z : 1 + x (k - 2) = x (k - 3) * x (k - 1) := by
      have := hcyc (k - 2); ring_nf at this ⊢; exact this
    have hca_x : ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, x (k - 1) * q = (a : ℝ) + (b : ℝ) * x k := by
      simpa [hpk] using hπ_dvd k
    have heq := mutual_divisibility_involution N h1 hge1 hmul hplus1 e hx₀_gt hgap
      (hx_atom k) (hx_atom (k - 1)) (hx_atom (k - 2)) hne
      (hx_atom (k - 3)) (hx_atom (k - 1)) (hx_atom (π (k - 2)))
      hrel_y hrel_z hca_x (hπ_dvd (k - 2))
    exact hx_inj heq
  have hinv_r : ∀ k : ZMod 5, π k = k + 1 → π (k + 2) = k + 1 := by
    intro k hpk
    have hne : x k ≠ x (k + 1) := fun h => by
      have : k = k + 1 := hx_inj h
      have : (1 : ZMod 5) = 0 := by linear_combination -this
      exact absurd this (by decide)
    have hrel_y : 1 + x (k + 1) = x k * x (k + 2) := by
      have := hcyc (k + 1); ring_nf at this ⊢; exact this
    have hrel_z : 1 + x (k + 2) = x (k + 1) * x (k + 3) := by
      have := hcyc (k + 2); ring_nf at this ⊢; exact this
    have hca_x : ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, x (k + 1) * q = (a : ℝ) + (b : ℝ) * x k := by
      simpa [hpk] using hπ_dvd k
    have heq := mutual_divisibility_involution N h1 hge1 hmul hplus1 e hx₀_gt hgap
      (hx_atom k) (hx_atom (k + 1)) (hx_atom (k + 2)) hne
      (hx_atom (k + 1)) (hx_atom (k + 3)) (hx_atom (π (k + 2)))
      hrel_y hrel_z hca_x (hπ_dvd (k + 2))
    exact hx_inj heq
  exact cycle_involution_parity_obstruction (by omega) (by decide) π hπ_step hinv_l hinv_r

/-- **Theorem F6 (`lyness_cycle_impossible`):**
    Complete elimination of ALL Lyness cycles `C_m` (`m ≥ 1`):
    no free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` with `N ∩ (1, x_0) = ∅` (`x_0 > √2`)
    can contain `m ≥ 1` pairwise distinct elements `x : ZMod m → ℝ` in `N` satisfying
    `1 + x k = x (k - 1) * x (k + 1)` for all `k : ZMod m`.
    (Universal 5-periodicity of the Lyness recurrence forces `m ∈ {1, 5}`;
     `m = 1` forces `x 0 = φ`, contradicting Theorem B, while for `m = 5` every
     `x k` satisfies `√2 < x k < 2 < x_0²`, automatically forcing `IsAtomIn N (x k)`
     and contradicting `a2_pentagon_impossible`.) -/
theorem lyness_cycle_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x₀ : ℝ} (hx₀_gt : Real.sqrt 2 < x₀) (hgap : ∀ w ∈ N, 1 < w → x₀ ≤ w)
    {m : ℕ} (hm : 1 ≤ m)
    (x : ZMod m → ℝ) (hx_mem : ∀ k, x k ∈ N)
    (hx_inj : Function.Injective x)
    (hcyc : ∀ k : ZMod m, 1 + x k = x (k - 1) * x (k + 1)) :
    False := by
  have : NeZero m := ⟨by omega⟩
  have hx_pos : ∀ k : ZMod m, 0 < x k := fun k =>
    lt_of_lt_of_le zero_lt_one (hge1 _ (hx_mem k))
  -- Universal 5-periodicity of the Lyness recurrence: `x (k + 5) = x k` for all `k : ZMod m`!
  have hper5 : ∀ k : ZMod m, x (k + 5) = x k := by
    intro k
    have h0 : x (k + 2) = (1 + x (k + 1)) / x k := by
      rw [eq_div_iff (hx_pos k).ne']
      have := hcyc (k + 1); ring_nf at this ⊢; linarith
    have h1' : x (k + 3) = (1 + x (k + 2)) / x (k + 1) := by
      rw [eq_div_iff (hx_pos (k + 1)).ne']
      have := hcyc (k + 2); ring_nf at this ⊢; linarith
    have h2' : x (k + 4) = (1 + x (k + 3)) / x (k + 2) := by
      rw [eq_div_iff (hx_pos (k + 2)).ne']
      have := hcyc (k + 3); ring_nf at this ⊢; linarith
    have h3' : x (k + 5) = (1 + x (k + 4)) / x (k + 3) := by
      rw [eq_div_iff (hx_pos (k + 3)).ne']
      have := hcyc (k + 4); ring_nf at this ⊢; linarith
    have hp0 : x k ≠ 0 := (hx_pos k).ne'
    have hp1 : x (k + 1) ≠ 0 := (hx_pos (k + 1)).ne'
    have hp2 : x (k + 2) ≠ 0 := (hx_pos (k + 2)).ne'
    have hp3 : x (k + 3) ≠ 0 := (hx_pos (k + 3)).ne'
    have h1x : 1 + x k ≠ 0 := by linarith [hx_pos k]
    have h1x1 : 1 + x (k + 1) ≠ 0 := by linarith [hx_pos (k + 1)]
    have hsum : 1 + x k + x (k + 1) ≠ 0 := by linarith [hx_pos k, hx_pos (k + 1)]
    have hx2_eq : x (k + 2) = (1 + x (k + 1)) / x k := h0
    have hx3_eq : x (k + 3) = (1 + x k + x (k + 1)) / (x k * x (k + 1)) := by
      rw [h1', hx2_eq]; field_simp [hp0, hp1]; ring
    have hx4_eq : x (k + 4) = (1 + x k) / x (k + 1) := by
      rw [h2', hx3_eq, hx2_eq]; field_simp [hp0, hp1, h1x1]; ring
    rw [h3', hx4_eq, hx3_eq]
    field_simp [hp0, hp1, hsum]; ring
  -- Since `x` is injective on `ZMod m`, `(5 : ZMod m) = 0`, so `m ∣ 5`, forcing `m = 1 ∨ m = 5`!
  have h5zero : (5 : ZMod m) = 0 := by
    have := hx_inj (hper5 0)
    simpa using this
  have hdvd5 : m ∣ 5 := (ZMod.natCast_eq_zero_iff 5 m).mp (by simpa using h5zero)
  have hm15 : m = 1 ∨ m = 5 := by
    have hle5 : m ≤ 5 := Nat.le_of_dvd (by omega) hdvd5
    rcases hdvd5 with ⟨q, hq⟩
    have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hm15 with rfl | rfl
  · -- `m = 1`: `1 + x 0 = x 0 * x 0` forces `x 0 = φ`, contradicting Theorem B!
    have h0eq : 1 + x 0 = x 0 * x 0 := by
      have := hcyc 0
      have hz1 : (0 : ZMod 1) - 1 = 0 := Subsingleton.elim _ _
      have hz2 : (0 : ZMod 1) + 1 = 0 := Subsingleton.elim _ _
      rwa [hz1, hz2] at this
    have hphi_eq : x 0 = goldenPhi := by
      have hf := phi_poly_factor (x 0)
      have hpos : 0 < x 0 + (goldenPhi - 1) := by linarith [hx_pos 0, one_lt_goldenPhi]
      nlinarith
    have hgap3 : ∀ w ∈ N, 1 < w → 3 - goldenPhi < w := by
      intro w hw hw1
      have h3p : 3 - goldenPhi < Real.sqrt 2 := by
        have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
        have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        have h5gt : (2236 : ℝ) / 1000 < Real.sqrt 5 := by nlinarith
        have h2gt : (1414 : ℝ) / 1000 < Real.sqrt 2 := by nlinarith
        unfold goldenPhi; linarith
      exact lt_of_lt_of_le (lt_trans h3p hx₀_gt) (hgap w hw hw1)
    exact phi_not_mem_of_gap N h1 hge1 hmul hplus1 e hgap3 (hphi_eq ▸ hx_mem 0)
  · -- `m = 5`: deduce `1 < x k`, `x k < 2 < x₀^2`, and hence `IsAtomIn N (x k)` automatically!
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hx₀_sq : 2 < x₀ ^ 2 := by nlinarith
    have hx_gt1 : ∀ k : ZMod 5, 1 < x k := by
      intro k
      refine lt_of_le_of_ne (hge1 _ (hx_mem k)) ?_
      intro h1k
      have hne_l : k - 1 ≠ k := by
        intro heq; have : (1 : ZMod 5) = 0 := by linear_combination -heq
        exact absurd this (by decide)
      have hne_r : k + 1 ≠ k := by
        intro heq; have : (1 : ZMod 5) = 0 := by linear_combination heq
        exact absurd this (by decide)
      have hl1 : 1 < x (k - 1) := lt_of_le_of_ne (hge1 _ (hx_mem (k - 1)))
        (fun h => hne_l (hx_inj (h.symm.trans h1k)))
      have hr1 : 1 < x (k + 1) := lt_of_le_of_ne (hge1 _ (hx_mem (k + 1)))
        (fun h => hne_r (hx_inj (h.symm.trans h1k)))
      have hlg : x₀ ≤ x (k - 1) := hgap _ (hx_mem (k - 1)) hl1
      have hrg : x₀ ≤ x (k + 1) := hgap _ (hx_mem (k + 1)) hr1
      have hck := hcyc k
      nlinarith
    have hx_gt_s2 : ∀ k : ZMod 5, Real.sqrt 2 < x k :=
      fun k => lt_of_lt_of_le hx₀_gt (hgap _ (hx_mem k) (hx_gt1 k))
    have hx_lt2 : ∀ k : ZMod 5, x k < 2 := by
      intro k
      have hp1 : 1 + x (k + 1) = x k * x (k + 2) := by
        have := hcyc (k + 1); ring_nf at this ⊢; exact this
      have hm1 : 1 + x (k - 1) = x (k - 2) * x k := by
        have := hcyc (k - 1); ring_nf at this ⊢; exact this
      have hxp1 : Real.sqrt 2 * x k - 1 < x (k + 1) := by nlinarith [hx_gt_s2 (k + 2), hx_gt_s2 k]
      have hxm1 : Real.sqrt 2 * x k - 1 < x (k - 1) := by nlinarith [hx_gt_s2 (k - 2), hx_gt_s2 k]
      have hsub_pos : 0 < Real.sqrt 2 * x k - 1 := by nlinarith [hx_gt_s2 k]
      have hsq_lt : (Real.sqrt 2 * x k - 1) ^ 2 < 1 + x k := by
        have hmul_lt : (Real.sqrt 2 * x k - 1) * (Real.sqrt 2 * x k - 1) <
            x (k - 1) * x (k + 1) := mul_lt_mul'' hxm1 hxp1 hsub_pos.le hsub_pos.le
        linarith [hcyc k, show (Real.sqrt 2 * x k - 1) ^ 2 =
          (Real.sqrt 2 * x k - 1) * (Real.sqrt 2 * x k - 1) by ring]
      have hs2_lt : Real.sqrt 2 < (3 : ℝ) / 2 := by nlinarith
      have h2x : 2 * x k ^ 2 - 2 * Real.sqrt 2 * x k + 1 < 1 + x k := by
        have hexp : (Real.sqrt 2 * x k - 1) ^ 2 = 2 * x k ^ 2 - 2 * Real.sqrt 2 * x k + 1 := by
          nlinarith [hs2_sq]
        linarith
      nlinarith [hx_gt_s2 k]
    have hx_atom : ∀ k : ZMod 5, IsAtomIn N (x k) := by
      intro k
      refine ⟨hx_mem k, (hx_gt1 k).ne', fun u hu v hv huv => ?_⟩
      by_contra hno; push Not at hno
      have hu_ge : x₀ ≤ u := hgap u hu (lt_of_le_of_ne (hge1 u hu) (Ne.symm hno.1))
      have hv_ge : x₀ ≤ v := hgap v hv (lt_of_le_of_ne (hge1 v hv) (Ne.symm hno.2))
      have := hx_lt2 k
      nlinarith
    exact a2_pentagon_impossible N h1 hge1 hmul hplus1 e hx₀_gt hgap x hx_atom hx_inj hcyc

/-! ### 3. Theorem G: Ratio Law, MVT Log-Slope Bounds, Farkas Soundness & Symbolic / `|F|=6` Kills -/

/-- **Theorem G1 (`window_ratio_law`):**
    Exact 1-line Ratio Law for ordered positive reals `t`:
    if `i < j`, `1 + t i = t c * t ri`, and `1 + t j = t c * t rj`, then we CANNOT
    have `ri ≤ i` and `j ≤ rj`. -/
theorem window_ratio_law {n : ℕ} (t : Fin n → ℝ) (ht_mono : StrictMono t)
    (ht_pos : ∀ k, 0 < t k) {i j c ri rj : Fin n} (hij : i < j)
    (hi : 1 + t i = t c * t ri) (hj : 1 + t j = t c * t rj)
    (hri : ri ≤ i) (hrj : j ≤ rj) : False := by
  have h1 : t i < t j := ht_mono hij
  have h2 : t ri ≤ t i := ht_mono.monotone hri
  have h3 : t j ≤ t rj := ht_mono.monotone hrj
  have hti : 0 < t i := ht_pos i
  have htc : 0 < t c := ht_pos c
  have htrj : 0 < t rj := ht_pos rj
  -- `t c * t rj * t i = (1 + t j) * t i < (1 + t i) * t j = t c * t ri * t j ≤ t c * t i * t rj`!
  nlinarith

/-- **Theorem G2 (`log_slope_bounds_on_psi_phi`):**
    Exact Mean Value Theorem slope bounds for `g(u) = ln(1 + e^u)` on `(ψ, (ψ - 1)⁻¹)`:
    for every `x, y ∈ (ψ, (ψ - 1)⁻¹)` with `x < y`,
    `59/100 < (ln(1 + y) - ln(1 + x)) / (ln y - ln x) < 69/100`. -/
theorem log_slope_bounds_on_psi_phi {ψ x y : ℝ}
    (hψ1 : 1 < ψ) (hψeq : ψ ^ 3 = ψ ^ 2 + 1)
    (hx_lo : ψ < x) (hy_hi : y < 1 / (ψ - 1)) (hxy : x < y) :
    (59 : ℝ) / 100 * (Real.log y - Real.log x) < Real.log (1 + y) - Real.log (1 + x) ∧
    Real.log (1 + y) - Real.log (1 + x) < (69 : ℝ) / 100 * (Real.log y - Real.log x) := by
  have hbr := supergoldenPsi_bracket hψ1 hψeq
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  let u := Real.log x
  let v := Real.log y
  have huv : u < v := Real.log_lt_log hx_pos hxy
  let g : ℝ → ℝ := fun t => Real.log (1 + Real.exp t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp t / (1 + Real.exp t)) t := by
    intro t
    have h1' : HasDerivAt (fun s => 1 + Real.exp s) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add 1
    have hne : 1 + Real.exp t ≠ 0 := by linarith [Real.exp_pos t]
    exact h1'.log hne
  have hg_cont : ContinuousOn g (Set.Icc u v) :=
    (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo u v) :=
    fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope g huv hg_cont hg_diff
  have hd_eq : deriv g ξ = Real.exp ξ / (1 + Real.exp ξ) := (hg_deriv ξ).deriv
  rw [hd_eq] at hξ_eq
  have hg_u : g u = Real.log (1 + x) := by simp [g, u, Real.exp_log hx_pos]
  have hg_v : g v = Real.log (1 + y) := by simp [g, v, Real.exp_log hy_pos]
  have hξ_x : x < Real.exp ξ := by
    have := Real.exp_lt_exp.mpr hξ_mem.1; rwa [Real.exp_log hx_pos] at this
  have hξ_y : Real.exp ξ < y := by
    have := Real.exp_lt_exp.mpr hξ_mem.2; rwa [Real.exp_log hy_pos] at this
  set t := Real.exp ξ
  have ht_lo : ψ < t := lt_trans hx_lo hξ_x
  have ht_hi : t < 1 / (ψ - 1) := lt_trans hξ_y hy_hi
  have ht_pos : 0 < t := Real.exp_pos ξ
  have h1t_pos : 0 < 1 + t := by linarith
  have hψm1_pos : 0 < ψ - 1 := by linarith
  have hslope_lo : (59 : ℝ) / 100 < t / (1 + t) := by
    rw [lt_div_iff₀ h1t_pos]; linarith [hbr.1]
  have hslope_hi : t / (1 + t) < (69 : ℝ) / 100 := by
    rw [div_lt_iff₀ h1t_pos]
    have ht_lt : t < 1 / ((1465571231 : ℝ) / 10 ^ 9 - 1) := by
      refine lt_trans ht_hi ?_
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [hbr.1])
    have ht_lt2 : t < (215 : ℝ) / 100 := by
      refine lt_trans ht_lt ?_; norm_num
    linarith
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have hdiff_eq : Real.log (1 + y) - Real.log (1 + x) = (t / (1 + t)) * (v - u) := by
    rw [← hg_u, ← hg_v, hξ_eq, div_mul_cancel₀ _ hvu_pos.ne']
  rw [hdiff_eq]
  exact ⟨mul_lt_mul_of_pos_right hslope_lo hvu_pos, mul_lt_mul_of_pos_right hslope_hi hvu_pos⟩

/-- **Theorem G3 (`farkas_dual_certificate_sound`):**
    Exact soundness of Farkas dual certificates: if `y : Fin m → ℝ` satisfies
    `∀ j, 0 ≤ y j`, `0 < ∑ j, y j`, and `∀ i, 0 ≤ ∑ j, y j * A j i`, then NO
    nonnegative vector `z : Fin n → ℝ` can satisfy `∀ j, ∑ i, A j i * z i < 0`! -/
theorem farkas_dual_certificate_sound {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (hy_nn : ∀ j, 0 ≤ y j) (hy_sum : 0 < ∑ j, y j)
    (hdual : ∀ i, 0 ≤ ∑ j, y j * A j i)
    (z : Fin n → ℝ) (hz_nn : ∀ i, 0 ≤ z i)
    (hprimal : ∀ j, ∑ i, A j i * z i < 0) : False := by
  have hpos_j : ∃ j₀ : Fin m, 0 < y j₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ j : Fin m, y j ≤ 0 := Finset.sum_nonpos fun j _ => hall j
    linarith
  obtain ⟨j₀, hj₀⟩ := hpos_j
  have hLHS_neg : ∑ j : Fin m, y j * (∑ i : Fin n, A j i * z i) < 0 := by
    calc ∑ j : Fin m, y j * (∑ i : Fin n, A j i * z i)
        < ∑ _j : Fin m, (0 : ℝ) :=
          Finset.sum_lt_sum
            (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hy_nn j) (le_of_lt (hprimal j)))
            ⟨j₀, Finset.mem_univ j₀, mul_neg_of_pos_of_neg hj₀ (hprimal j₀)⟩
      _ = 0 := by simp
  have hRHS_nn : 0 ≤ ∑ i : Fin n, (∑ j : Fin m, y j * A j i) * z i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hdual i) (hz_nn i)
  have hswap : ∑ j : Fin m, y j * (∑ i : Fin n, A j i * z i) =
      ∑ i : Fin n, (∑ j : Fin m, y j * A j i) * z i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  linarith

-- Private algebraic kills for the symbolic |F| = 4 pair and the 7 distinct symbolic |F| = 5 families
-- (covering all 2 |F| = 4 and 11 |F| = 5 cases via mirror symmetry!)

private theorem f4_case2_kill {t : Fin 4 → ℝ} (ht1 : ∀ k, 1 < t k)
    (htne : ∀ k, t k ≠ goldenPhi)
    (h0 : 1 + t 0 = t 0 * t 2) (h1 : 1 + t 1 = t 0 * t 3)
    (h2 : 1 + t 2 = t 1 * t 2) (h3 : 1 + t 3 = t 2 * t 2) : False := by
  have hx2 : t 2 ≠ 0 := by linarith [ht1 2]
  have hx2m : t 2 - 1 ≠ 0 := by linarith [ht1 2]
  have e0 : t 0 = 1 / (t 2 - 1) := by rw [eq_div_iff hx2m]; linarith
  have e1 : t 1 = (1 + t 2) / t 2 := by rw [eq_div_iff hx2]; linarith
  have e3 : t 3 = t 2 ^ 2 - 1 := by linarith
  rw [e0, e1, e3] at h1
  field_simp [hx2, hx2m] at h1
  have hpoly : (t 2 ^ 2 - t 2 - 1) * (t 2 - 1) = 0 := by linarith
  have hphi : t 2 ^ 2 - t 2 - 1 = 0 := (mul_eq_zero.mp hpoly).resolve_right hx2m
  have hf := phi_poly_factor (t 2)
  have hpos : 0 < t 2 + (goldenPhi - 1) := by linarith [ht1 2, one_lt_goldenPhi]
  exact htne 2 (by nlinarith)

private theorem f5_case1_kill {t : Fin 5 → ℝ} (ht1 : ∀ k, 1 < t k)
    (htne : ∀ k, t k ≠ goldenPhi)
    (h0 : 1 + t 0 = t 0 * t 1) (h1 : 1 + t 1 = t 0 * t 2)
    (h2 : 1 + t 2 = t 0 * t 3) (h3 : 1 + t 3 = t 0 * t 4)
    (h4 : 1 + t 4 = t 1 * t 2) : False := by
  have hx : t 0 ≠ 0 := by linarith [ht1 0]
  have e1 : t 1 = (1 + t 0) / t 0 := by rw [eq_div_iff hx]; linarith
  have e2 : t 2 = (1 + t 1) / t 0 := by rw [eq_div_iff hx]; linarith
  have e3 : t 3 = (1 + t 2) / t 0 := by rw [eq_div_iff hx]; linarith
  have e4 : t 4 = (1 + t 3) / t 0 := by rw [eq_div_iff hx]; linarith
  rw [e4, e3, e2, e1] at h4
  field_simp [hx] at h4
  have hpoly : (t 0 ^ 2 - t 0 - 1) * (1 - t 0 ^ 2) = 0 := by linarith
  have hq : 1 - t 0 ^ 2 ≠ 0 := by nlinarith [ht1 0]
  have hphi : t 0 ^ 2 - t 0 - 1 = 0 := (mul_eq_zero.mp hpoly).resolve_right hq
  have hf := phi_poly_factor (t 0)
  have hpos : 0 < t 0 + (goldenPhi - 1) := by linarith [ht1 0, one_lt_goldenPhi]
  exact htne 0 (by nlinarith)

private theorem f5_case2_kill {t : Fin 5 → ℝ} (ht73 : ∀ k, (73 : ℝ) / 50 < t k)
    (htne : ∀ k, t k ≠ goldenPhi)
    (h0 : 1 + t 0 = t 0 * t 2) (h1 : 1 + t 1 = t 0 * t 3)
    (h2 : 1 + t 2 = t 1 * t 3) (h3 : 1 + t 3 = t 0 * t 4)
    (h4 : 1 + t 4 = t 1 * t 4) : False := by
  have hx0 : t 0 ≠ 0 := by linarith [ht73 0]
  have hx1m : t 1 - 1 ≠ 0 := by linarith [ht73 1]
  have e2 : t 2 = (1 + t 0) / t 0 := by rw [eq_div_iff hx0]; linarith
  have e3 : t 3 = (1 + t 1) / t 0 := by rw [eq_div_iff hx0]; linarith
  have e4 : t 4 = 1 / (t 1 - 1) := by rw [eq_div_iff hx1m]; linarith
  rw [e2, e3] at h2
  field_simp [hx0] at h2
  have e0 : t 0 = (t 1 ^ 2 + t 1 - 1) / 2 := by linarith
  rw [e3, e4] at h3
  field_simp [hx0, hx1m] at h3
  rw [e0] at h3
  have hpoly : (t 1 ^ 2 - t 1 - 1) * (3 - t 1 - t 1 ^ 2) = 0 := by linarith
  have hq : 3 - t 1 - t 1 ^ 2 ≠ 0 := by nlinarith [ht73 1]
  have hphi : t 1 ^ 2 - t 1 - 1 = 0 := (mul_eq_zero.mp hpoly).resolve_right hq
  have hf := phi_poly_factor (t 1)
  have hpos : 0 < t 1 + (goldenPhi - 1) := by linarith [ht73 1, one_lt_goldenPhi]
  exact htne 1 (by nlinarith)

private theorem f5_case3_kill {t : Fin 5 → ℝ} (ht1 : ∀ k, 1 < t k)
    (htne : ∀ k, t k ≠ goldenPhi)
    (h0 : 1 + t 0 = t 0 * t 2) (h1 : 1 + t 1 = t 0 * t 3)
    (h2 : 1 + t 2 = t 1 * t 3) (h3 : 1 + t 3 = t 0 * t 4)
    (h4 : 1 + t 4 = t 2 * t 3) : False := by
  have hx0 : t 0 ≠ 0 := by linarith [ht1 0]
  have e2 : t 2 = (1 + t 0) / t 0 := by rw [eq_div_iff hx0]; linarith
  have e3 : t 3 = (1 + t 1) / t 0 := by rw [eq_div_iff hx0]; linarith
  have e4 : t 4 = (1 + t 3) / t 0 := by rw [eq_div_iff hx0]; linarith
  rw [e2, e3] at h2
  field_simp [hx0] at h2
  have e0 : t 0 = (t 1 ^ 2 + t 1 - 1) / 2 := by linarith
  rw [e4, e3, e2] at h4
  field_simp [hx0] at h4
  rw [e0] at h4
  have hpoly : (t 1 ^ 2 - t 1 - 1) * (t 1 ^ 2 + t 1 - 1) = 0 := by linear_combination 4 * h4
  have hq : t 1 ^ 2 + t 1 - 1 ≠ 0 := by nlinarith [ht1 1]
  have hphi : t 1 ^ 2 - t 1 - 1 = 0 := (mul_eq_zero.mp hpoly).resolve_right hq
  have hf := phi_poly_factor (t 1)
  have hpos : 0 < t 1 + (goldenPhi - 1) := by linarith [ht1 1, one_lt_goldenPhi]
  exact htne 1 (by nlinarith)

private theorem f5_case5_kill {t : Fin 5 → ℝ} (ht1 : ∀ k, 1 < t k)
    (htne : ∀ k, t k ≠ goldenPhi)
    (h0 : 1 + t 0 = t 0 * t 3) (h1 : 1 + t 1 = t 1 * t 2)
    (h2 : 1 + t 2 = t 0 * t 4) (h3 : 1 + t 3 = t 1 * t 3)
    (h4 : 1 + t 4 = t 3 * t 3) : False := by
  have hx3 : t 3 ≠ 0 := by linarith [ht1 3]
  have hx3m : t 3 - 1 ≠ 0 := by linarith [ht1 3]
  have hx1 : t 1 ≠ 0 := by linarith [ht1 1]
  have e0 : t 0 = 1 / (t 3 - 1) := by rw [eq_div_iff hx3m]; linarith
  have e1 : t 1 = (1 + t 3) / t 3 := by rw [eq_div_iff hx3]; linarith
  have e2 : t 2 = (1 + t 1) / t 1 := by rw [eq_div_iff hx1]; linarith
  have e4 : t 4 = t 3 ^ 2 - 1 := by linarith
  rw [e2, e1, e0, e4] at h2
  have h1p3 : 1 + t 3 ≠ 0 := by linarith [ht1 3]
  field_simp [hx3, hx3m, h1p3] at h2
  have hpoly : (t 3 ^ 2 - t 3 - 1) * (1 - t 3) = 0 := by linarith
  have hq : 1 - t 3 ≠ 0 := by linarith [ht1 3]
  have hphi : t 3 ^ 2 - t 3 - 1 = 0 := (mul_eq_zero.mp hpoly).resolve_right hq
  have hf := phi_poly_factor (t 3)
  have hpos : 0 < t 3 + (goldenPhi - 1) := by linarith [ht1 3, one_lt_goldenPhi]
  exact htne 3 (by nlinarith)

private theorem f5_case6_kill {t : Fin 5 → ℝ} (ht73 : ∀ k, (73 : ℝ) / 50 < t k)
    (htne : ∀ k, t k ≠ goldenPhi)
    (h0 : 1 + t 0 = t 1 * t 1) (h1 : 1 + t 1 = t 1 * t 2)
    (h2 : 1 + t 2 = t 0 * t 3) (h3 : 1 + t 3 = t 0 * t 4)
    (h4 : 1 + t 4 = t 2 * t 3) : False := by
  have hx0 : t 0 ≠ 0 := by linarith [ht73 0]
  have hx1 : t 1 ≠ 0 := by linarith [ht73 1]
  have e0 : t 0 = t 1 ^ 2 - 1 := by linarith
  have e2 : t 2 = (1 + t 1) / t 1 := by rw [eq_div_iff hx1]; linarith
  have e3 : t 3 = (1 + t 2) / t 0 := by rw [eq_div_iff hx0]; linarith
  have e4 : t 4 = (1 + t 3) / t 0 := by rw [eq_div_iff hx0]; linarith
  rw [e4, e3, e2] at h4
  field_simp [hx0, hx1] at h4
  rw [e0] at h4
  have hpoly : (t 1 ^ 2 - t 1 - 1) *
      (t 1 ^ 4 + t 1 ^ 3 - t 1 ^ 2 - 3 * t 1 - 1) = 0 := by linear_combination h4
  set y := t 1 - (73 : ℝ) / 50
  have hy : 0 < y := sub_pos.mpr (ht73 1)
  have hshift : t 1 ^ 4 + t 1 ^ 3 - t 1 ^ 2 - 3 * t 1 - 1 =
      (901591 : ℝ) / 6250000 + (807709 : ℝ) / 62500 * y +
      (10106 : ℝ) / 625 * y ^ 2 + (171 : ℝ) / 25 * y ^ 3 + y ^ 4 := by
    simp only [y]; ring
  have hq : t 1 ^ 4 + t 1 ^ 3 - t 1 ^ 2 - 3 * t 1 - 1 ≠ 0 := by
    rw [hshift]; positivity
  have hphi : t 1 ^ 2 - t 1 - 1 = 0 := (mul_eq_zero.mp hpoly).resolve_right hq
  have hf := phi_poly_factor (t 1)
  have hpos : 0 < t 1 + (goldenPhi - 1) := by linarith [ht73 1, one_lt_goldenPhi]
  exact htne 1 (by nlinarith)

private theorem f5_case8_kill (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {t : Fin 5 → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_atom : ∀ k, IsAtomIn N (t k))
    (ht_inj : Function.Injective t)
    (h0 : 1 + t 0 = t 1 * t 2) (h1' : 1 + t 1 = t 0 * t 3)
    (h2 : 1 + t 2 = t 1 * t 3) (h3 : 1 + t 3 = t 1 * t 4) : False := by
  have hx1 : t 1 ≠ 0 := (ht_pos 1).ne'
  have hx3 : t 3 ≠ 0 := (ht_pos 3).ne'
  have e0 : t 0 = (1 + t 1) / t 3 := by rw [eq_div_iff hx3]; linarith
  have e2 : t 2 = t 1 * t 3 - 1 := by linarith
  have e4 : t 4 = (1 + t 3) / t 1 := by rw [eq_div_iff hx1]; linarith
  rw [e0, e2] at h0
  field_simp [hx3] at h0
  have hcurve : (1 + t 1) * (1 + t 3) = (t 1 * t 3) ^ 2 := by linarith
  -- Multiplicative collision `t 0 * t 4 = t 1 * t 3` in the free monoid `N`!
  have hcoll : t 0 * t 4 = t 1 * t 3 := by
    rw [e0, e4]; field_simp [hx1, hx3]; linarith
  obtain ⟨i0, hi0⟩ := exists_idx_of_isAtom e (ht_atom 0)
  obtain ⟨i1, hi1⟩ := exists_idx_of_isAtom e (ht_atom 1)
  obtain ⟨i3, hi3⟩ := exists_idx_of_isAtom e (ht_atom 3)
  obtain ⟨i4, hi4⟩ := exists_idx_of_isAtom e (ht_atom 4)
  have hne01 : i1 ≠ i0 := fun h => absurd (ht_inj ((congr_arg Subtype.val hi1).symm.trans
    ((congr_arg (fun j => (freeAtom e j).val) h).trans (congr_arg Subtype.val hi0)))) (by decide)
  have hne03 : i3 ≠ i0 := fun h => absurd (ht_inj ((congr_arg Subtype.val hi3).symm.trans
    ((congr_arg (fun j => (freeAtom e j).val) h).trans (congr_arg Subtype.val hi0)))) (by decide)
  have hM : freeAtom e i0 * freeAtom e i4 = freeAtom e i1 * freeAtom e i3 := by
    apply Subtype.ext
    change (freeAtom e i0).val * (freeAtom e i4).val = (freeAtom e i1).val * (freeAtom e i3).val
    rw [congr_arg Subtype.val hi0, congr_arg Subtype.val hi4,
      congr_arg Subtype.val hi1, congr_arg Subtype.val hi3, hcoll]
  have hv := congr_arg (freeVal e i0) hM
  rw [freeVal_mul, freeVal_mul, freeVal_freeAtom_self,
    freeVal_freeAtom_ne e hne01, freeVal_freeAtom_ne e hne03] at hv
  omega

private theorem f5_case9_kill {t : Fin 5 → ℝ} (ht_inj : Function.Injective t)
    (ht_pos : ∀ k, 0 < t k)
    (h0 : 1 + t 0 = t 1 * t 2) (h1 : 1 + t 1 = t 0 * t 4)
    (h4 : 1 + t 4 = t 2 * t 4) : False := by
  have hx4 : t 4 ≠ 0 := (ht_pos 4).ne'
  have e0 : t 0 = (1 + t 1) / t 4 := by rw [eq_div_iff hx4]; linarith
  have e2 : t 2 = (1 + t 4) / t 4 := by rw [eq_div_iff hx4]; linarith
  rw [e0, e2] at h0
  field_simp [hx4] at h0
  have heq : t 1 * t 4 = 1 + t 4 := by linarith
  have ht12 : t 1 = t 2 := mul_right_cancel₀ hx4 (by linarith)
  exact absurd (ht_inj ht12) (by decide)

/-- **Theorem G4 (`all_F4_F5_symbolic_survivors_impossible`):**
    Complete zero-float elimination of ALL `2 + 11 = 13` symbolic `|F| ∈ {4, 5}`
    Farkas survivors on `(ψ, φ)` (both `|F| = 4` mirror survivors, plus all 11
    `|F| = 5` Cases 1–11 via index-reversal symmetry + exact shifted polynomial
    certificates + Case 8 multiplicative collision `t 0 * t 4 = t 1 * t 3` +
    Case 9 `t 1 = t 2`), PLUS the lone `2 ∈ F, 3 ∈ P_N` boundary survivor
    `((0,1),(0,2),(0,3),(0,4),None)` on `(ψ, 3/2]`, whose exact polynomial
    `(2 t₀ + 1)(t₀³ - t₀² - 1) = 0` forces `t₀ = ψ`. -/
theorem all_F4_F5_symbolic_survivors_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {ψ : ℝ} (hψ1 : 1 < ψ) (hψeq : ψ ^ 3 = ψ ^ 2 + 1)
    {t4 : Fin 4 → ℝ} (ht4_lo : ∀ k, ψ < t4 k) (ht4_ne_phi : ∀ k, t4 k ≠ goldenPhi)
    {t : Fin 5 → ℝ} (ht_lo : ∀ k, ψ < t k) (ht_ne_phi : ∀ k, t k ≠ goldenPhi)
    (ht_atom : ∀ k, IsAtomIn N (t k)) (ht_inj : Function.Injective t) :
    -- All 2 symbolic |F| = 4 cases are impossible:
    ¬ (1 + t4 0 = t4 0 * t4 2 ∧ 1 + t4 1 = t4 0 * t4 3 ∧ 1 + t4 2 = t4 1 * t4 2 ∧ 1 + t4 3 = t4 2 * t4 2) ∧
    ¬ (1 + t4 0 = t4 1 * t4 1 ∧ 1 + t4 1 = t4 1 * t4 2 ∧ 1 + t4 2 = t4 0 * t4 3 ∧ 1 + t4 3 = t4 1 * t4 3) ∧
    -- All 11 symbolic |F| = 5 cases are impossible:
    ¬ (1 + t 0 = t 0 * t 1 ∧ 1 + t 1 = t 0 * t 2 ∧ 1 + t 2 = t 0 * t 3 ∧ 1 + t 3 = t 0 * t 4 ∧ 1 + t 4 = t 1 * t 2) ∧
    ¬ (1 + t 0 = t 0 * t 2 ∧ 1 + t 1 = t 0 * t 3 ∧ 1 + t 2 = t 1 * t 3 ∧ 1 + t 3 = t 0 * t 4 ∧ 1 + t 4 = t 1 * t 4) ∧
    ¬ (1 + t 0 = t 0 * t 2 ∧ 1 + t 1 = t 0 * t 3 ∧ 1 + t 2 = t 1 * t 3 ∧ 1 + t 3 = t 0 * t 4 ∧ 1 + t 4 = t 2 * t 3) ∧
    ¬ (1 + t 0 = t 0 * t 3 ∧ 1 + t 1 = t 0 * t 4 ∧ 1 + t 2 = t 1 * t 3 ∧ 1 + t 3 = t 1 * t 4 ∧ 1 + t 4 = t 2 * t 4) ∧
    ¬ (1 + t 0 = t 0 * t 3 ∧ 1 + t 1 = t 1 * t 2 ∧ 1 + t 2 = t 0 * t 4 ∧ 1 + t 3 = t 1 * t 3 ∧ 1 + t 4 = t 3 * t 3) ∧
    ¬ (1 + t 0 = t 1 * t 1 ∧ 1 + t 1 = t 1 * t 2 ∧ 1 + t 2 = t 0 * t 3 ∧ 1 + t 3 = t 0 * t 4 ∧ 1 + t 4 = t 2 * t 3) ∧
    ¬ (1 + t 0 = t 1 * t 1 ∧ 1 + t 1 = t 1 * t 3 ∧ 1 + t 2 = t 0 * t 4 ∧ 1 + t 3 = t 2 * t 3 ∧ 1 + t 4 = t 1 * t 4) ∧
    ¬ (1 + t 0 = t 1 * t 2 ∧ 1 + t 1 = t 0 * t 3 ∧ 1 + t 2 = t 1 * t 3 ∧ 1 + t 3 = t 1 * t 4 ∧ 1 + t 4 = t 2 * t 3) ∧
    ¬ (1 + t 0 = t 1 * t 2 ∧ 1 + t 1 = t 0 * t 4 ∧ 1 + t 2 = t 1 * t 3 ∧ 1 + t 3 = t 1 * t 4 ∧ 1 + t 4 = t 2 * t 4) ∧
    ¬ (1 + t 0 = t 1 * t 2 ∧ 1 + t 1 = t 0 * t 4 ∧ 1 + t 2 = t 1 * t 4 ∧ 1 + t 3 = t 2 * t 3 ∧ 1 + t 4 = t 3 * t 3) ∧
    ¬ (1 + t 0 = t 2 * t 3 ∧ 1 + t 1 = t 0 * t 4 ∧ 1 + t 2 = t 1 * t 4 ∧ 1 + t 3 = t 2 * t 4 ∧ 1 + t 4 = t 3 * t 4) ∧
    -- Lone `2 ∈ F, 3 ∈ P_N` boundary survivor on `(ψ, 3/2]` (`t 4 = 2`) forces `t 0 = ψ`:
    ¬ (t 4 = 2 ∧ 1 + t 0 = t 0 * t 1 ∧ 1 + t 1 = t 0 * t 2 ∧ 1 + t 2 = t 0 * t 3 ∧ 1 + t 3 = t 0 * t 4) := by
  have hbr := supergoldenPsi_bracket hψ1 hψeq
  have ht4_1 : ∀ k, 1 < t4 k := fun k => lt_trans hψ1 (ht4_lo k)
  let s4 : Fin 4 → ℝ := fun k => t4 k.rev
  have hs4_1 : ∀ k, 1 < s4 k := fun k => ht4_1 k.rev
  have hs4_ne : ∀ k, s4 k ≠ goldenPhi := fun k => ht4_ne_phi k.rev
  have ht73 : ∀ k, (73 : ℝ) / 50 < t k := fun k => lt_trans hbr.2.2.2.1 (ht_lo k)
  have ht1 : ∀ k, 1 < t k := fun k => by linarith [ht73 k]
  have ht_pos : ∀ k, 0 < t k := fun k => by linarith [ht1 k]
  -- Mirror reversal `s k := t (Fin.rev k)` preserves `ht73`, `ht1`, `ht_ne_phi`!
  let s : Fin 5 → ℝ := fun k => t k.rev
  have hs73 : ∀ k, (73 : ℝ) / 50 < s k := fun k => ht73 k.rev
  have hs1 : ∀ k, 1 < s k := fun k => ht1 k.rev
  have hsne : ∀ k, s k ≠ goldenPhi := fun k => ht_ne_phi k.rev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h0, h1', h2, h3⟩; exact f4_case2_kill ht4_1 ht4_ne_phi h0 h1' h2 h3
  · rintro ⟨h0, h1', h2, h3⟩
    exact f4_case2_kill hs4_1 hs4_ne (by dsimp [s4]; linarith) (by dsimp [s4]; linarith)
      (by dsimp [s4]; linarith) (by dsimp [s4]; linarith)
  · rintro ⟨h0, h1', h2, h3, h4⟩; exact f5_case1_kill ht1 ht_ne_phi h0 h1' h2 h3 h4
  · rintro ⟨h0, h1', h2, h3, h4⟩; exact f5_case2_kill ht73 ht_ne_phi h0 h1' h2 h3 h4
  · rintro ⟨h0, h1', h2, h3, h4⟩; exact f5_case3_kill ht1 ht_ne_phi h0 h1' h2 h3 h4
  · -- Case 4 = mirror of Case 2
    rintro ⟨h0, h1', h2, h3, h4⟩
    exact f5_case2_kill hs73 hsne (by dsimp [s]; linarith) (by dsimp [s]; linarith)
      (by dsimp [s]; linarith) (by dsimp [s]; linarith) (by dsimp [s]; linarith)
  · rintro ⟨h0, h1', h2, h3, h4⟩; exact f5_case5_kill ht1 ht_ne_phi h0 h1' h2 h3 h4
  · rintro ⟨h0, h1', h2, h3, h4⟩; exact f5_case6_kill ht73 ht_ne_phi h0 h1' h2 h3 h4
  · -- Case 7 = mirror of Case 5
    rintro ⟨h0, h1', h2, h3, h4⟩
    exact f5_case5_kill hs1 hsne (by dsimp [s]; linarith) (by dsimp [s]; linarith)
      (by dsimp [s]; linarith) (by dsimp [s]; linarith) (by dsimp [s]; linarith)
  · rintro ⟨h0, h1', h2, h3, _⟩; exact f5_case8_kill N h1 hmul e ht_pos ht_atom ht_inj h0 h1' h2 h3
  · rintro ⟨h0, h1', _, _, h4⟩; exact f5_case9_kill ht_inj ht_pos h0 h1' h4
  · -- Case 10 = mirror of Case 6
    rintro ⟨h0, h1', h2, h3, h4⟩
    exact f5_case6_kill hs73 hsne (by dsimp [s]; linarith) (by dsimp [s]; linarith)
      (by dsimp [s]; linarith) (by dsimp [s]; linarith) (by dsimp [s]; linarith)
  · -- Case 11 = mirror of Case 1
    rintro ⟨h0, h1', h2, h3, h4⟩
    exact f5_case1_kill hs1 hsne (by dsimp [s]; linarith) (by dsimp [s]; linarith)
      (by dsimp [s]; linarith) (by dsimp [s]; linarith) (by dsimp [s]; linarith)
  · -- Lone `2 ∈ F, 3 ∈ P_N` boundary survivor: `(2 t 0 + 1)(t 0^3 - t 0^2 - 1) = 0` contradicts `ψ < t 0`!
    rintro ⟨ht4, h0, h1', h2, h3⟩
    have hx0 : t 0 ≠ 0 := (ht_pos 0).ne'
    have e1 : t 1 = (1 + t 0) / t 0 := by rw [eq_div_iff hx0]; linarith
    have e2 : t 2 = (1 + t 1) / t 0 := by rw [eq_div_iff hx0]; linarith
    have e3 : t 3 = (1 + t 2) / t 0 := by rw [eq_div_iff hx0]; linarith
    rw [ht4, e3, e2, e1] at h3
    field_simp [hx0] at h3
    have hpoly : (2 * t 0 + 1) * (t 0 ^ 3 - t 0 ^ 2 - 1) = 0 := by linarith
    have hcub : 0 < t 0 ^ 3 - t 0 ^ 2 - 1 := by
      have hfac : (t 0 ^ 3 - t 0 ^ 2 - 1) - (ψ ^ 3 - ψ ^ 2 - 1) =
          (t 0 - ψ) * (t 0 ^ 2 + t 0 * ψ + ψ ^ 2 - (t 0 + ψ)) := by ring
      have hpos : 0 < t 0 ^ 2 + t 0 * ψ + ψ ^ 2 - (t 0 + ψ) := by nlinarith [ht_lo 0]
      nlinarith [ht_lo 0]
    nlinarith [ht_pos 0]

/-- **Theorem G5 (`canonical_F6_curve_impossible`):**
    Exact zero-discreteness bivariate multiplicative-collision elimination of the
    canonical square-free `|F| = 6` 1-parameter curve
    `((0,3), (0,4), (1,3), (2,4), (1,5), (2,5))`:
    the defining equations force `G(t 0, t 5) = t 0 + t 5 + 4 t 0 t 5 - 2 t 0² t 5² = 0`
    and hence `t 0 * t 3 * t 4 = t 1 * t 2 * t 5` in `N`, contradicting unique
    factorization of the six distinct atoms `t 0, …, t 5`. -/
theorem canonical_F6_curve_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {t : Fin 6 → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_atom : ∀ k, IsAtomIn N (t k)) (ht_inj : Function.Injective t)
    (h0 : 1 + t 0 = t 0 * t 3) (h1' : 1 + t 1 = t 0 * t 4)
    (h2 : 1 + t 2 = t 1 * t 3) (h3 : 1 + t 3 = t 2 * t 4)
    (_h4 : 1 + t 4 = t 1 * t 5) (h5 : 1 + t 5 = t 2 * t 5) :
    False := by
  have hx0 : t 0 ≠ 0 := (ht_pos 0).ne'
  have hx5 : t 5 ≠ 0 := (ht_pos 5).ne'
  have h1p0 : 1 + t 0 ≠ 0 := by linarith [ht_pos 0]
  have h1p5 : 1 + t 5 ≠ 0 := by linarith [ht_pos 5]
  have e3 : t 3 = (1 + t 0) / t 0 := by rw [eq_div_iff hx0]; linarith
  have e2 : t 2 = (1 + t 5) / t 5 := by rw [eq_div_iff hx5]; linarith
  have e1 : t 1 = t 0 * (2 * t 5 + 1) / (t 5 * (1 + t 0)) := by
    rw [e2, e3] at h2
    rw [eq_div_iff (mul_ne_zero hx5 h1p0)]
    field_simp [hx0, hx5] at h2
    linarith
  have e4 : t 4 = t 5 * (2 * t 0 + 1) / (t 0 * (1 + t 5)) := by
    rw [e2, e3] at h3
    rw [eq_div_iff (mul_ne_zero hx0 h1p5)]
    field_simp [hx0, hx5] at h3
    linarith
  -- Extract the exact curve `G(t 0, t 5) = t 0 + t 5 + 4 t 0 t 5 - 2 t 0² t 5² = 0` from `h1'`:
  rw [e1, e4] at h1'
  field_simp [hx0, hx5, h1p0, h1p5] at h1'
  have hG : t 0 + t 5 + 4 * t 0 * t 5 - 2 * t 0 ^ 2 * t 5 ^ 2 = 0 := by linarith
  -- Exact polynomial collision identity `t 0 * t 3 * t 4 - t 1 * t 2 * t 5 = 0`:
  have hcoll : t 0 * t 3 * t 4 = t 1 * t 2 * t 5 := by
    rw [e1, e2, e3, e4]
    field_simp [hx0, hx5, h1p0, h1p5]
    linear_combination (t 5 - t 0) * hG
  -- Apply `v_{t 0}` to `t 0 * t 3 * t 4 = t 1 * t 2 * t 5`: LHS ≥ 1, RHS = 0!
  obtain ⟨i0, hi0⟩ := exists_idx_of_isAtom e (ht_atom 0)
  obtain ⟨i1, hi1⟩ := exists_idx_of_isAtom e (ht_atom 1)
  obtain ⟨i2, hi2⟩ := exists_idx_of_isAtom e (ht_atom 2)
  obtain ⟨i3, hi3⟩ := exists_idx_of_isAtom e (ht_atom 3)
  obtain ⟨i4, hi4⟩ := exists_idx_of_isAtom e (ht_atom 4)
  obtain ⟨i5, hi5⟩ := exists_idx_of_isAtom e (ht_atom 5)
  have hne1 : i1 ≠ i0 := fun h => absurd (ht_inj ((congr_arg Subtype.val hi1).symm.trans
    ((congr_arg (fun j => (freeAtom e j).val) h).trans (congr_arg Subtype.val hi0)))) (by decide)
  have hne2 : i2 ≠ i0 := fun h => absurd (ht_inj ((congr_arg Subtype.val hi2).symm.trans
    ((congr_arg (fun j => (freeAtom e j).val) h).trans (congr_arg Subtype.val hi0)))) (by decide)
  have hne5 : i5 ≠ i0 := fun h => absurd (ht_inj ((congr_arg Subtype.val hi5).symm.trans
    ((congr_arg (fun j => (freeAtom e j).val) h).trans (congr_arg Subtype.val hi0)))) (by decide)
  have hM : freeAtom e i0 * freeAtom e i3 * freeAtom e i4 =
      freeAtom e i1 * freeAtom e i2 * freeAtom e i5 := by
    apply Subtype.ext
    change (freeAtom e i0).val * (freeAtom e i3).val * (freeAtom e i4).val =
      (freeAtom e i1).val * (freeAtom e i2).val * (freeAtom e i5).val
    rw [congr_arg Subtype.val hi0, congr_arg Subtype.val hi3, congr_arg Subtype.val hi4,
      congr_arg Subtype.val hi1, congr_arg Subtype.val hi2, congr_arg Subtype.val hi5, hcoll]
  have hv := congr_arg (freeVal e i0) hM
  rw [freeVal_mul, freeVal_mul, freeVal_mul, freeVal_mul, freeVal_freeAtom_self,
    freeVal_freeAtom_ne e hne1, freeVal_freeAtom_ne e hne2, freeVal_freeAtom_ne e hne5] at hv
  omega

end PrimeRoot
