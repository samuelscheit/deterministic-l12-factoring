/-
  PrimeRoot/UnitsAndSqrt2.lean
  ====================================================================
  Module 8 (Round 2 Pure-Math Extension) of Paper #5 (`PrimeRoot.*`):
  Machine-checked formalization of Theorems H and I (zero floats, zero `sorry`,
  zero `admit`, zero `native_decide`, zero custom axioms):

    - Theorem H (Supergolden `ψ`, Plastic `ρ`, Perron–Dirichlet Unit-Rank
      Theorem & Primitive Trinomial Units `x^d = x^k + 1`, `gcd(d, k) = 1`):
        * `supergolden_psi_impossible`, `x0_ne_psi`:
            1-line kill `(1 + ψ)^4 = ψ^5 * (4 + ψ)` whenever `ψ ∈ P_N` and
            `ψ² - 1 ∉ N` (in particular `x_0 ≠ ψ`).
        * `plastic_rho_bracket`, `x0_ne_rho`:
            Complete zero-float elimination of the plastic number `ρ`
            (`ρ³ = ρ + 1`, `ρ ≈ 1.324717957`) via exhaustive valuation
            branching `v_ρ(2) ∈ {0, 1}` in `ℤ[ρ]`.
        * `perron_dirichlet_unit_cert_impossible`:
            4-line zero-discreteness theorem: if `A, B ∈ ℕ[X] \ {0}` satisfy
            `A(r) * B(r) = r^N` and `r^k < A(r) < r^{k+1}`, then `r ∉ P_N`.
        * `primitive_trinomial_deg4_to_7_impossible`:
            Explicit 1-line `A(r) * B(r) = r^N` certificates for ALL 13
            unit-rank `≥ 2` primitive trinomials `x^d = x^k + 1` of degrees
            `4 ≤ d ≤ 7` (ZERO discreteness assumed; the remaining `(5, 4)`
            case factors via `X^3 - X - 1` with unit-rank-1 root `ρ`,
            eliminated by `x0_ne_rho`).
        * `trinomial_perron_property`:
            For EVERY `d ≥ 2`, `1 ≤ k < d` with `gcd(d, k) = 1`, the unique
            real root `r > 1` of `x^d = x^k + 1` strictly dominates every
            other complex root (`‖z‖ < r`).
        * `trinomial_cyclotomic_classification`:
            The ONLY unit-modulus roots of `x^d = x^k + 1` (`gcd(d, k) = 1`)
            are the primitive 6th roots `ζ² - ζ + 1 = 0`, occurring iff
            `(d mod 6, k mod 6) ∈ {(1, 2), (5, 4)}`.

    - Theorem I (Elimination of `x_0 = √2` Subcases B1, B2, B3a + Universal
      Subcase B3b Norm-Cone Obstruction):
        * `sqrt2_subcase_B1_impossible`: 5-line kill (`π(√2) = √2`, gap
          `(1, (1 + √2)/2]`).
        * `sqrt2_subcase_B2_impossible`: 4-line kill (`π(√2) = 1 + 1/√2`,
          gap `(1, 7 - 4√2]`).
        * `sqrt2_subcase_B3a_impossible`: 3-line ZERO-discreteness kill
          (`1 + √2 = ω²`, `ω ∈ P_N`).
        * `sqrt2_subcase_B3b_norm_cone_obstruction`: universal proof for
          EVERY rational prime `p ≡ ±1 (mod 8)` that `π(√2) ∣_N p`.
        * `x0_eq_sqrt2_isolates_B3b`: complete isolation of `x_0 = √2` to
          lone Subcase B3b (`1 + √2 = π₁ π₂`, `√2 < π₁ < π₂ < 1 + 1/√2`).
-/
module

public import PrimeRoot.PhiWindowClosure
public import PrimeRoot.PentagonWindow
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PrimeRoot

/-! ### 1A. Theorem H1: 1-Line Elimination of the Supergolden Ratio `ψ` -/

/-- **Theorem H1 (`supergolden_psi_impossible`):**
    Let `ψ > 1` satisfy `ψ³ = ψ² + 1` (the supergolden ratio, `ψ ≈ 1.46557123`).
    In any free `+1`-closed multiplicative submonoid `N ⊆ ℝ_{≥ 1}`, if `ψ` is
    an atom of `N` and `ψ² - 1 ∉ N` (automatically satisfied whenever `x_0 = ψ`,
    since `1 < ψ² - 1 < ψ`), then `False` in one line via
    `(1 + ψ)^4 = ψ^5 * (4 + ψ)`. -/
theorem supergolden_psi_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {ψ : ℝ} (hψ_gt1 : 1 < ψ) (hψ_eq : ψ ^ 3 = ψ ^ 2 + 1)
    (hψ_atom : IsAtomIn N ψ) (hgap : ψ ^ 2 - 1 ∉ N) : False := by
  obtain ⟨iψ, hiψ⟩ := exists_idx_of_isAtom e hψ_atom
  have hiψ_val : (freeAtom e iψ).val = ψ := congr_arg Subtype.val hiψ
  have h1pψ_mem : 1 + ψ ∈ N := by rw [add_comm]; exact hplus1 ψ hψ_atom.1
  have h4pψ_mem : 4 + ψ ∈ N := by
    simpa using lin_comb_mem h1 hmul hplus1 (a := 4) (b := 1) (by omega) (by omega) hψ_atom.1
  -- Exact identity `(1 + ψ)^4 = ψ^5 * (4 + ψ)` in `ℤ[ψ]`
  have h_id : (1 + ψ) ^ 4 = ψ ^ 5 * (4 + ψ) := by
    linear_combination -(ψ ^ 3 + 5 * ψ ^ 2 + 4 * ψ + 1) * hψ_eq
  -- If `v_ψ(1 + ψ) ≥ 2`, then `(1 + ψ) / ψ² = ψ² - 1 ∈ N`, contradicting `hgap`!
  let M := realSubmonoid N h1 hmul
  have hv_le1 : freeVal e iψ ⟨1 + ψ, h1pψ_mem⟩ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hqN : (1 + ψ) / ψ ^ 2 ∈ N := by
      have h := div_atom_pow_mem_of_le hge1 e iψ 2 (y := ⟨1 + ψ, h1pψ_mem⟩) hgt
      simpa [hiψ_val] using h
    have hq_eq : (1 + ψ) / ψ ^ 2 = ψ ^ 2 - 1 := by
      have hne : ψ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      rw [div_eq_iff hne]
      linear_combination -(ψ + 1) * hψ_eq
    exact hgap (hq_eq ▸ hqN)
  -- Compare `v_ψ` on `(1 + ψ)^4 = ψ^5 * (4 + ψ)`: `4 * v_ψ(1 + ψ) ≥ 5`!
  have hM : (⟨1 + ψ, h1pψ_mem⟩ : M) ^ 4 = freeAtom e iψ ^ 5 * ⟨4 + ψ, h4pψ_mem⟩ := by
    apply Subtype.ext
    change (1 + ψ) ^ 4 = (freeAtom e iψ).val ^ 5 * (4 + ψ)
    rw [hiψ_val, h_id]
  have hv := congr_arg (freeVal e iψ) hM
  rw [freeVal_pow, freeVal_mul, freeVal_pow, freeVal_freeAtom_self] at hv
  omega

/-- Corollary (`x0_ne_psi`): The minimum nontrivial element `x_0` of a discrete
    free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` cannot equal the supergolden ratio `ψ`. -/
theorem x0_ne_psi (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {ψ : ℝ} (hψ_gt1 : 1 < ψ) (hψ_eq : ψ ^ 3 = ψ ^ 2 + 1)
    (hψ_mem : ψ ∈ N) (hmin : ∀ y ∈ N, 1 < y → ψ ≤ y) : False := by
  have hψ_atom : IsAtomIn N ψ := by
    refine ⟨hψ_mem, by linarith, fun u hu v hv huv => ?_⟩
    by_contra hne; push Not at hne
    have hu_gt1 : 1 < u := lt_of_le_of_ne (hge1 u hu) (Ne.symm hne.1)
    have hv_gt1 : 1 < v := lt_of_le_of_ne (hge1 v hv) (Ne.symm hne.2)
    have hu_ge : ψ ≤ u := hmin u hu hu_gt1
    have hv_ge : ψ ≤ v := hmin v hv hv_gt1
    have hsq : ψ * ψ ≤ u * v := mul_le_mul hu_ge hv_ge (by linarith) (by linarith)
    nlinarith
  have hψ_lt_2 : ψ < 2 := by
    by_contra hge; push Not at hge
    have h1' : (2 : ℝ) ≤ ψ := hge
    nlinarith [sq_nonneg (ψ - 2)]
  have hgap : ψ ^ 2 - 1 ∉ N := by
    intro hmem
    have h1' : 1 < ψ ^ 2 - 1 := by
      -- Since `ψ > 1` and `ψ³ = ψ² + 1`, we have `ψ > √2` (as `√2³ = 2√2 < 3 = √2² + 1`).
      have hψ_gt : (146 : ℝ) / 100 < ψ := by
        by_contra hle; push Not at hle
        have hpos : 0 < ψ := by linarith
        nlinarith [sq_nonneg (ψ - 146 / 100)]
      nlinarith
    have h2' : ψ ^ 2 - 1 < ψ := by
      -- `ψ² - 1 - ψ = ψ³ - 2ψ² + ...`: since `ψ < 3/2`, `ψ² - ψ - 1 < 0`!
      have hψ_lt : ψ < (3 : ℝ) / 2 := by
        by_contra hge; push Not at hge
        nlinarith [sq_nonneg (ψ - 3 / 2)]
      nlinarith
    linarith [hmin (ψ ^ 2 - 1) hmem h1']
  exact supergolden_psi_impossible N h1 hge1 hmul hplus1 e hψ_gt1 hψ_eq hψ_atom hgap

/-! ### 1B. Theorem H2: Complete Zero-Float Elimination of the Plastic Number `ρ` -/

/-- Exact rational bracket `1.324717957 < ρ < 1.324717958` for any real root
    `ρ > 1` of `ρ³ = ρ + 1`. -/
theorem plastic_rho_bracket {ρ : ℝ} (hρ_gt1 : 1 < ρ) (hρ_eq : ρ ^ 3 = ρ + 1) :
    (1324717957 : ℝ) / 1000000000 < ρ ∧ ρ < (1324717958 : ℝ) / 1000000000 := by
  have hmono : ∀ a b : ℝ, 1 ≤ a → a ≤ b → a ^ 3 - a ≤ b ^ 3 - b := by
    intro a b ha hab
    have h1' : 0 ≤ b - a := by linarith
    have h2' : 0 ≤ b ^ 2 + a * b + a ^ 2 - 1 := by nlinarith
    have : (b ^ 3 - b) - (a ^ 3 - a) = (b - a) * (b ^ 2 + a * b + a ^ 2 - 1) := by ring
    nlinarith
  constructor
  · by_contra hle; push Not at hle
    have h1' := hmono ρ (1324717957 / 1000000000) hρ_gt1.le hle
    norm_num at h1'; linarith
  · by_contra hge; push Not at hge
    have h1' := hmono (1324717958 / 1000000000) ρ (by norm_num) hge
    norm_num at h1'; linarith

/-- `{1, ρ, ρ²}` is `ℤ`-linearly independent for the plastic number `ρ` (`ρ³ = ρ + 1`). -/
private theorem rho_lin_indep {ρ : ℝ} (hρ_gt1 : 1 < ρ) (hρ_eq : ρ ^ 3 = ρ + 1)
    {a b c : ℤ} (h0 : (a : ℝ) + (b : ℝ) * ρ + (c : ℝ) * ρ ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hbr := plastic_rho_bracket hρ_gt1 hρ_eq
  -- First show `ρ` is irrational: if `ρ = p / q` (`gcd(p, q) = 1`, `q > 0`),
  -- then `p³ = p q² + q³`, forcing `q ∣ p³` and `p ∣ q³`, so `p = ±1, q = 1`, contradicting `1 < ρ < 2`!
  have hirr : ∀ u v : ℤ, (u : ℝ) + (v : ℝ) * ρ = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    by_cases hv : v = 0
    · subst hv; simp only [Int.cast_zero, zero_mul, add_zero] at huv
      exact ⟨by exact_mod_cast huv, rfl⟩
    · exfalso
      let q0 : ℚ := (-u : ℚ) / (v : ℚ)
      have hqR : (q0 : ℝ) = ρ := by
        have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
        dsimp [q0]; push_cast; rw [div_eq_iff hvR]; linarith
      have hq_eq : q0 ^ 3 = q0 + 1 := by
        exact_mod_cast (show (q0 : ℝ) ^ 3 = (q0 : ℝ) + 1 by rw [hqR]; exact hρ_eq)
      have hnum_den : (q0.num : ℤ) ^ 3 = q0.num * (q0.den : ℤ) ^ 2 + (q0.den : ℤ) ^ 3 := by
        have hq0_def : q0 = (q0.num : ℚ) / (q0.den : ℚ) := (Rat.num_div_den q0).symm
        have hd_ne : (q0.den : ℚ) ≠ 0 := by exact_mod_cast q0.den_nz
        have hQ : (q0.num : ℚ) ^ 3 = (q0.num : ℚ) * (q0.den : ℚ) ^ 2 + (q0.den : ℚ) ^ 3 := by
          rw [hq0_def] at hq_eq
          field_simp [hd_ne] at hq_eq
          linarith
        exact_mod_cast hQ
      have hdvd_den : (q0.den : ℤ) ∣ q0.num ^ 3 :=
        ⟨q0.num * (q0.den : ℤ) + (q0.den : ℤ) ^ 2, by linarith⟩
      have hden_one : q0.den = 1 := by
        have hcopN : Nat.Coprime q0.den q0.num.natAbs := q0.reduced.symm
        have hdvdN : q0.den ∣ q0.num.natAbs ^ 3 := by
          have := Int.natAbs_dvd_natAbs.mpr hdvd_den
          simpa [Int.natAbs_pow] using this
        have hcop3 : Nat.Coprime q0.den (q0.num.natAbs ^ 3) := hcopN.pow_right 3
        exact Nat.eq_one_of_dvd_one (hcop3.dvd_of_dvd_mul_left (by simpa using hdvdN))
      rw [hden_one] at hnum_den
      have hnum_den' : q0.num ^ 3 = q0.num + 1 := by simpa using hnum_den
      have hn_dvd : q0.num ∣ 1 := ⟨q0.num ^ 2 - 1, by linarith⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hn_dvd) with h1' | hm1
      · rw [h1'] at hnum_den'; omega
      · rw [hm1] at hnum_den'; omega
  by_cases hc : c = 0
  · subst hc; simp only [Int.cast_zero, zero_mul, add_zero] at h0
    obtain ⟨ha, hb⟩ := hirr a b h0
    exact ⟨ha, hb, rfl⟩
  · -- Suppose `c ≠ 0` and `a + b*ρ + c*ρ² = 0`.
    -- Multiply by `ρ` using `ρ³ = ρ + 1`: `c + (a + c)*ρ + b*ρ² = 0`.
    -- Eliminate `ρ²`: `(c² - a*b) + (a*c + c² - b²)*ρ = 0`, so by `hirr` both vanish!
    have hmul_ρ : (c : ℝ) + ((a + c : ℤ) : ℝ) * ρ + (b : ℝ) * ρ ^ 2 = 0 := by
      push_cast; linear_combination ρ * h0 - (c : ℝ) * hρ_eq
    have helim : ((c ^ 2 - a * b : ℤ) : ℝ) + ((a * c + c ^ 2 - b ^ 2 : ℤ) : ℝ) * ρ = 0 := by
      push_cast at hmul_ρ ⊢; linear_combination (c : ℝ) * hmul_ρ - (b : ℝ) * h0
    obtain ⟨he1, he2⟩ := hirr (c ^ 2 - a * b) (a * c + c ^ 2 - b ^ 2) helim
    -- Eliminate `a`: from `a * b = c²` and `a * c = b² - c²`, multiply `he2` by `b`:
    -- `c³ = b³ - b c² ⇒ b³ - b c² - c³ = 0`, i.e. `(b/c)³ = (b/c) + 1`, so `b/c = ρ`, contradicting `hirr`!
    have hbc_cub : b ^ 3 = b * c ^ 2 + c ^ 3 := by
      have h1' : a * b = c ^ 2 := by linarith
      have h2' : a * c = b ^ 2 - c ^ 2 := by linarith
      have h3' : a * (b * c) = c ^ 3 := by linear_combination c * h1'
      have h4' : a * (b * c) = b ^ 3 - b * c ^ 2 := by linear_combination b * h2'
      linarith
    -- Check `(b : ℝ) / c` is a real root of `t³ - t - 1 = 0`:
    -- For any real `t`, `t³ - t - 1 = 0` has a UNIQUE real root (`ρ`) since
    -- for `t ≤ 1`: `t³ - t - 1 < 0` (at `t ∈ [-1, 1]`, `t³ - t ∈ [-2/3√3, 2/3√3] < 1`; for `t < -1`, `t(t²-1) < 0`)!
    have hbcR : ((b : ℝ) / (c : ℝ)) ^ 3 = (b : ℝ) / (c : ℝ) + 1 := by
      have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      have hR : (b : ℝ) ^ 3 = (b : ℝ) * (c : ℝ) ^ 2 + (c : ℝ) ^ 3 := by exact_mod_cast hbc_cub
      field_simp [hcR]; linarith
    have ht_eq_ρ : (b : ℝ) / (c : ℝ) = ρ := by
      set t : ℝ := (b : ℝ) / (c : ℝ)
      have hgt1 : 1 < t := by
        by_contra hle; push Not at hle
        by_cases hge_m1 : -1 ≤ t
        · -- `t ∈ [-1, 1]`: `t³ - t = t(t-1)(t+1) ≤ (1 + t²)/2` — even simpler:
          -- `1 - (t³ - t) = (1 - t)(t² + t) + 1`: on `[-1, 1]`, `(t + 1/2)² ≥ 0 ⇒ t² + t ≥ -1/4`
          -- so `(1 - t)(t² + t) ≥ 2 * (-1/4) = -1/2 ⇒ 1 - (t³ - t) ≥ 1/2 > 0`!
          have h1' : 0 ≤ 1 - t := by linarith
          have h2' : -(1 : ℝ) / 4 ≤ t ^ 2 + t := by nlinarith [sq_nonneg (t + 1 / 2)]
          have h3' : -(1 : ℝ) / 2 ≤ (1 - t) * (t ^ 2 + t) := by
            have : (1 - t) ≤ 2 := by linarith
            nlinarith
          nlinarith
        · push Not at hge_m1
          -- `t < -1 ⇒ t² > 1 ⇒ t(t² - 1) < 0 ⇒ t³ - t < 0 < 1`
          have : t * (t ^ 2 - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
          nlinarith
      by_contra hne
      have hfac : (t - ρ) * (t ^ 2 + t * ρ + ρ ^ 2 - 1) = 0 := by
        linear_combination hbcR - hρ_eq
      rcases mul_eq_zero.mp hfac with h1' | h2'
      · exact hne (sub_eq_zero.mp h1')
      · nlinarith
    have hcontra : ((-b : ℤ) : ℝ) + (c : ℝ) * ρ = 0 := by
      have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      have : (b : ℝ) = ρ * (c : ℝ) := (div_eq_iff hcR).mp ht_eq_ρ
      push_cast; linarith
    exfalso; exact hc (hirr (-b) c hcontra).2

/-! Exact arithmetic operations in `ℤ[ρ]` represented as triples `(a, b, c) : ℤ × ℤ × ℤ`
    meaning `a + b * ρ + c * ρ²` (modulo `ρ³ = ρ + 1`). -/

private def rhoVal (ρ : ℝ) (x : ℤ × ℤ × ℤ) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * ρ + (x.2.2 : ℝ) * ρ ^ 2

private def rhoMul (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let c0 := x.1 * y.1
  let c1 := x.1 * y.2.1 + x.2.1 * y.1
  let c2 := x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
  let c3 := x.2.1 * y.2.2 + x.2.2 * y.2.1
  let c4 := x.2.2 * y.2.2
  (c0 + c3, c1 + c3 + c4, c2 + c4)

private def rhoMulR (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.2.2, x.1 + x.2.2, x.2.1)

private def rhoDivR : ℤ × ℤ × ℤ → ℕ → ℤ × ℤ × ℤ
  | x, 0 => x
  | x, k + 1 => rhoDivR (x.2.1 - x.1, x.2.2, x.1) k

private def rhoPow : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | k + 1 => rhoMulR (rhoPow k)

private def rhoAddMul (x : ℤ × ℤ × ℤ) (c : ℕ) (y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1 + (c : ℤ) * y.1, x.2.1 + (c : ℤ) * y.2.1, x.2.2 + (c : ℤ) * y.2.2)

private abbrev rhoUpperQ (a b c : ℤ) : ℚ :=
  (a : ℚ) +
    (b : ℚ) * ((1324717958 / 1000000000 + 1324717957 / 1000000000) / 2) +
    |(b : ℚ)| * ((1324717958 / 1000000000 - 1324717957 / 1000000000) / 2) +
    (c : ℚ) * (((1324717958 / 1000000000) ^ 2 + (1324717957 / 1000000000) ^ 2) / 2) +
    |(c : ℚ)| * (((1324717958 / 1000000000) ^ 2 - (1324717957 / 1000000000) ^ 2) / 2)

private theorem rhoVal_mul {ρ : ℝ} (hρ_eq : ρ ^ 3 = ρ + 1) (x y : ℤ × ℤ × ℤ) :
    rhoVal ρ (rhoMul x y) = rhoVal ρ x * rhoVal ρ y := by
  simp only [rhoVal, rhoMul]
  push_cast
  linear_combination -((x.2.1 : ℝ) * (y.2.2 : ℝ) + (x.2.2 : ℝ) * (y.2.1 : ℝ) +
    (x.2.2 : ℝ) * (y.2.2 : ℝ) * ρ) * hρ_eq

private theorem rhoVal_mulR {ρ : ℝ} (hρ_eq : ρ ^ 3 = ρ + 1) (x : ℤ × ℤ × ℤ) :
    rhoVal ρ (rhoMulR x) = rhoVal ρ x * ρ := by
  simp only [rhoVal, rhoMulR]
  push_cast
  linear_combination -(x.2.2 : ℝ) * hρ_eq

private theorem rhoVal_pow {ρ : ℝ} (hρ_eq : ρ ^ 3 = ρ + 1) (k : ℕ) :
    rhoVal ρ (rhoPow k) = ρ ^ k := by
  induction k with
  | zero => simp [rhoPow, rhoVal]
  | succ k ih => rw [rhoPow, rhoVal_mulR hρ_eq, ih, pow_succ]

private theorem rhoVal_divR {ρ : ℝ} (hρ_eq : ρ ^ 3 = ρ + 1)
    (x : ℤ × ℤ × ℤ) (k : ℕ) :
    rhoVal ρ (rhoDivR x k) * ρ ^ k = rhoVal ρ x := by
  induction k generalizing x with
  | zero => simp [rhoDivR]
  | succ k ih =>
    rw [rhoDivR, pow_succ, ← mul_assoc, ih]
    simp only [rhoVal]; push_cast
    linear_combination (x.1 : ℝ) * hρ_eq

private theorem rhoVal_addMul (ρ : ℝ) (x : ℤ × ℤ × ℤ) (c : ℕ) (y : ℤ × ℤ × ℤ) :
    rhoVal ρ (rhoAddMul x c y) = rhoVal ρ x + (c : ℝ) * rhoVal ρ y := by
  simp only [rhoVal, rhoAddMul]; push_cast; ring

private theorem rhoVal_le_upperQ {ρ : ℝ} (hρ_gt1 : 1 < ρ) (hρ_eq : ρ ^ 3 = ρ + 1)
    (a b c : ℤ) : rhoVal ρ (a, b, c) ≤ (rhoUpperQ a b c : ℝ) := by
  have ⟨hL, hU⟩ := plastic_rho_bracket hρ_gt1 hρ_eq
  have hL2 : ((1324717957 : ℝ) / 1000000000) ^ 2 ≤ ρ ^ 2 := by nlinarith
  have hU2 : ρ ^ 2 ≤ ((1324717958 : ℝ) / 1000000000) ^ 2 := by nlinarith
  have hb_le : (b : ℝ) * ρ ≤
      (b : ℝ) * ((1324717958 / 1000000000 + 1324717957 / 1000000000) / 2) +
      |(b : ℝ)| * ((1324717958 / 1000000000 - 1324717957 / 1000000000) / 2) := by
    by_cases hb : (0 : ℝ) ≤ (b : ℝ)
    · rw [abs_of_nonneg hb]; nlinarith
    · rw [abs_of_neg (not_le.mp hb)]; nlinarith
  have hc_le : (c : ℝ) * ρ ^ 2 ≤
      (c : ℝ) * (((1324717958 / 1000000000) ^ 2 + (1324717957 / 1000000000) ^ 2) / 2) +
      |(c : ℝ)| * (((1324717958 / 1000000000) ^ 2 - (1324717957 / 1000000000) ^ 2) / 2) := by
    by_cases hc : (0 : ℝ) ≤ (c : ℝ)
    · rw [abs_of_nonneg hc]; nlinarith
    · rw [abs_of_neg (not_le.mp hc)]; nlinarith
  simp only [rhoVal, rhoUpperQ]
  push_cast
  linarith

/-- Reusable proof-step package for zero-float valuation propagation in `ℤ[ρ]`. -/
private structure RhoContext (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ρ : ℝ) (iρ : I) where
  hρ_gt1 : 1 < ρ
  hρ_eq : ρ ^ 3 = ρ + 1
  hmin : ∀ y ∈ N, 1 < y → ρ ≤ y
  hiρ : (freeAtom e iρ).val = ρ

section RhoEngine

variable {N : Set ℝ} {h1 : (1 : ℝ) ∈ N} {hge1 : ∀ x ∈ N, 1 ≤ x}
  {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {hplus1 : ∀ x ∈ N, x + 1 ∈ N}
  {I : Type*} {e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)}
  {ρ : ℝ} {iρ : I}

private abbrev RMem (_ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ) (x : ℤ × ℤ × ℤ) : Prop :=
  rhoVal ρ x ∈ N

private abbrev RLB (_ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ) (x : ℤ × ℤ × ℤ) (k : ℕ) : Prop :=
  ∃ hx : rhoVal ρ x ∈ N, k ≤ freeVal e iρ ⟨rhoVal ρ x, hx⟩

private abbrev RUB (_ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ) (x : ℤ × ℤ × ℤ) (k : ℕ) : Prop :=
  ∃ hx : rhoVal ρ x ∈ N, freeVal e iρ ⟨rhoVal ρ x, hx⟩ ≤ k

private abbrev RCA (ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ) (x : ℤ × ℤ × ℤ) : Prop :=
  ∀ c d : ℕ, 0 < c → 0 < d → RLB ctx ((c : ℤ) + (d : ℤ) * x.1, (d : ℤ) * x.2.1, (d : ℤ) * x.2.2) 1

private theorem r_in_nat {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    (n : ℕ) (hn : 0 < n) : RMem ctx ((n : ℤ), 0, 0) := by
  simpa [RMem, rhoVal] using mem_nat_of_plus1 h1 hplus1 n hn

private theorem r_in_pow {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    (k : ℕ) {z : ℤ × ℤ × ℤ} (hz : rhoPow k = z) : RMem ctx z := by
  subst hz
  change rhoVal ρ (rhoPow k) ∈ N
  rw [rhoVal_pow ctx.hρ_eq k]
  have : (freeAtom e iρ ^ k).val = ρ ^ k := by simp [ctx.hiρ]
  exact this ▸ (freeAtom e iρ ^ k).2

private theorem r_lb_pow {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    (k : ℕ) {z : ℤ × ℤ × ℤ} (hz : rhoPow k = z) : RLB ctx z k := by
  subst hz
  refine ⟨r_in_pow (ctx := ctx) k rfl, ?_⟩
  have hM : (⟨rhoVal ρ (rhoPow k), r_in_pow (ctx := ctx) k rfl⟩ : realSubmonoid N h1 hmul) =
      freeAtom e iρ ^ k := by
    apply Subtype.ext; change rhoVal ρ (rhoPow k) = (freeAtom e iρ).val ^ k
    rw [rhoVal_pow ctx.hρ_eq k, ctx.hiρ]
  rw [hM, freeVal_pow, freeVal_freeAtom_self]; omega

private theorem r_ub_pow {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    (k : ℕ) {z : ℤ × ℤ × ℤ} (hz : rhoPow k = z) : RUB ctx z k := by
  subst hz
  refine ⟨r_in_pow (ctx := ctx) k rfl, ?_⟩
  have hM : (⟨rhoVal ρ (rhoPow k), r_in_pow (ctx := ctx) k rfl⟩ : realSubmonoid N h1 hmul) =
      freeAtom e iρ ^ k := by
    apply Subtype.ext; change rhoVal ρ (rhoPow k) = (freeAtom e iρ).val ^ k
    rw [rhoVal_pow ctx.hρ_eq k, ctx.hiρ]
  rw [hM, freeVal_pow, freeVal_freeAtom_self]; omega

private theorem r_lb0 {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x : ℤ × ℤ × ℤ} (hx : RMem ctx x) : RLB ctx x 0 :=
  ⟨hx, Nat.zero_le _⟩

private theorem r_plus1 {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x : ℤ × ℤ × ℤ} (hx : RMem ctx x) : RMem ctx (x.1 + 1, x.2.1, x.2.2) := by
  have heq : rhoVal ρ (x.1 + 1, x.2.1, x.2.2) = rhoVal ρ x + 1 := by
    simp [rhoVal]; ring
  change rhoVal ρ (x.1 + 1, x.2.1, x.2.2) ∈ N
  rw [heq]; exact hplus1 _ hx

private theorem r_lin {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x : ℤ × ℤ × ℤ} (hx : RMem ctx x) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {z : ℤ × ℤ × ℤ} (hz : ((a : ℤ) + (b : ℤ) * x.1, (b : ℤ) * x.2.1, (b : ℤ) * x.2.2) = z) :
    RMem ctx z := by
  subst hz
  have heq : rhoVal ρ ((a : ℤ) + (b : ℤ) * x.1, (b : ℤ) * x.2.1, (b : ℤ) * x.2.2) =
      (a : ℝ) + (b : ℝ) * rhoVal ρ x := by
    simp [rhoVal]; ring
  change rhoVal ρ _ ∈ N
  rw [heq]; exact lin_comb_mem h1 hmul hplus1 ha hb hx

private theorem r_mul {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x y : ℤ × ℤ × ℤ} (hx : RMem ctx x) (hy : RMem ctx y)
    {z : ℤ × ℤ × ℤ} (hz : rhoMul x y = z) : RMem ctx z := by
  subst hz; change rhoVal ρ (rhoMul x y) ∈ N
  rw [rhoVal_mul ctx.hρ_eq]; exact hmul _ hx _ hy

private theorem r_mul_lb {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x y : ℤ × ℤ × ℤ} {lx ly : ℕ} (hx : RLB ctx x lx) (hy : RLB ctx y ly)
    {z : ℤ × ℤ × ℤ} (hz : rhoMul x y = z) : RLB ctx z (lx + ly) := by
  subst hz
  obtain ⟨hxM, hxl⟩ := hx; obtain ⟨hyM, hyl⟩ := hy
  have hxyM : rhoVal ρ (rhoMul x y) ∈ N := r_mul (ctx := ctx) hxM hyM rfl
  refine ⟨hxyM, ?_⟩
  have hM : (⟨rhoVal ρ (rhoMul x y), hxyM⟩ : realSubmonoid N h1 hmul) =
      ⟨rhoVal ρ x, hxM⟩ * ⟨rhoVal ρ y, hyM⟩ := by
    apply Subtype.ext; exact rhoVal_mul ctx.hρ_eq x y
  rw [hM, freeVal_mul]; omega

private theorem r_mul_ub {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x y : ℤ × ℤ × ℤ} {ux uy : ℕ} (hx : RUB ctx x ux) (hy : RUB ctx y uy)
    {z : ℤ × ℤ × ℤ} (hz : rhoMul x y = z) : RUB ctx z (ux + uy) := by
  subst hz
  obtain ⟨hxM, hxu⟩ := hx; obtain ⟨hyM, hyu⟩ := hy
  have hxyM : rhoVal ρ (rhoMul x y) ∈ N := r_mul (ctx := ctx) hxM hyM rfl
  refine ⟨hxyM, ?_⟩
  have hM : (⟨rhoVal ρ (rhoMul x y), hxyM⟩ : realSubmonoid N h1 hmul) =
      ⟨rhoVal ρ x, hxM⟩ * ⟨rhoVal ρ y, hyM⟩ := by
    apply Subtype.ext; exact rhoVal_mul ctx.hρ_eq x y
  rw [hM, freeVal_mul]; omega

private theorem r_div {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x : ℤ × ℤ × ℤ} {lx : ℕ} (hx : RLB ctx x lx) (k : ℕ) (hk : k ≤ lx)
    {z : ℤ × ℤ × ℤ} (hz : rhoDivR x k = z) : RMem ctx z := by
  subst hz
  obtain ⟨hxM, hxl⟩ := hx
  have hq := div_atom_pow_mem_of_le hge1 e iρ k (y := ⟨rhoVal ρ x, hxM⟩) (le_trans hk hxl)
  have heq : rhoVal ρ (rhoDivR x k) = rhoVal ρ x / (freeAtom e iρ).val ^ k := by
    rw [ctx.hiρ, eq_div_iff (pow_ne_zero k (by linarith [ctx.hρ_gt1]))]
    exact rhoVal_divR ctx.hρ_eq x k
  change rhoVal ρ (rhoDivR x k) ∈ N
  rw [heq]; exact hq

private theorem r_div_ub {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x : ℤ × ℤ × ℤ} {ux lx : ℕ} (hxu : RUB ctx x ux) (hxl : RLB ctx x lx)
    (k u' : ℕ) (hk : k ≤ lx ∧ ux ≤ k + u')
    {z : ℤ × ℤ × ℤ} (hz : rhoDivR x k = z) : RUB ctx z u' := by
  subst hz
  have hzM : RMem ctx (rhoDivR x k) := r_div hxl k hk.1 rfl
  obtain ⟨hxM, hxv⟩ := hxu
  refine ⟨hzM, ?_⟩
  have hM : (⟨rhoVal ρ (rhoDivR x k), hzM⟩ : realSubmonoid N h1 hmul) * freeAtom e iρ ^ k =
      ⟨rhoVal ρ x, hxM⟩ := by
    apply Subtype.ext
    change rhoVal ρ (rhoDivR x k) * (freeAtom e iρ).val ^ k = rhoVal ρ x
    rw [ctx.hiρ]; exact rhoVal_divR ctx.hρ_eq x k
  have hv := congr_arg (freeVal e iρ) hM
  rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_self] at hv
  omega

private theorem r_ca {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x1 x2 x3 : ℤ} (hx : RMem ctx (x1, x2, x3)) (a b m : ℕ) (ha : 0 < a) (hb : 0 < b) (_hm : 0 < m)
    (heq : ((a : ℤ) + (b : ℤ) * x1, (b : ℤ) * x2, (b : ℤ) * x3) = rhoPow m)
    (hni : x2 ≠ 0 ∨ x3 ≠ 0) : RCA ctx (x1, x2, x3) := by
  have hnotN : ∀ n : ℕ, (n : ℝ) ≠ rhoVal ρ (x1, x2, x3) := by
    intro n hxn
    have h0 : ((x1 - (n : ℤ) : ℤ) : ℝ) + (x2 : ℝ) * ρ + (x3 : ℝ) * ρ ^ 2 = 0 := by
      simp only [rhoVal] at hxn; push_cast; linarith
    obtain ⟨_, h2, h3⟩ := rho_lin_indep ctx.hρ_gt1 ctx.hρ_eq h0
    rcases hni with h | h <;> exact h (by assumption)
  obtain ⟨j, hj⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hx hnotN
  -- Since `a + b*x = ρ^m`, `j ∣_N ρ^m ⇒ j = iρ`!
  have hab_eq : (a : ℝ) + (b : ℝ) * rhoVal ρ (x1, x2, x3) = ρ ^ m := by
    have h1' := congr_arg (rhoVal ρ) heq
    rw [rhoVal_pow ctx.hρ_eq m] at h1'
    simp only [rhoVal] at h1' ⊢; push_cast at h1' ⊢; linarith
  have hji : j = iρ := by
    have h1' := hj a b ha hb
    have hM : (⟨(a : ℝ) + (b : ℝ) * rhoVal ρ (x1, x2, x3), lin_comb_mem h1 hmul hplus1 ha hb hx⟩ :
        realSubmonoid N h1 hmul) = freeAtom e iρ ^ m := by
      apply Subtype.ext; change (a : ℝ) + (b : ℝ) * rhoVal ρ (x1, x2, x3) = (freeAtom e iρ).val ^ m
      rw [ctx.hiρ, hab_eq]
    rw [hM, freeVal_pow] at h1'
    by_contra hne
    rw [freeVal_freeAtom_ne e (Ne.symm hne), mul_zero] at h1'
    omega
  subst hji
  intro c d hc hd
  have hmem := r_lin hx c d hc hd rfl
  refine ⟨hmem, ?_⟩
  have h1' := hj c d hc hd
  have heq' : rhoVal ρ ((c : ℤ) + (d : ℤ) * x1, (d : ℤ) * x2, (d : ℤ) * x3) =
      (c : ℝ) + (d : ℝ) * rhoVal ρ (x1, x2, x3) := by
    simp [rhoVal]; ring
  convert h1' using 2; apply Subtype.ext; exact heq'

private theorem r_ca_lb {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x : ℤ × ℤ × ℤ} (hca : RCA ctx x) (c d : ℕ) (hc : 0 < c) (hd : 0 < d)
    {z : ℤ × ℤ × ℤ} (hz : ((c : ℤ) + (d : ℤ) * x.1, (d : ℤ) * x.2.1, (d : ℤ) * x.2.2) = z) :
    RLB ctx z 1 :=
  hz ▸ hca c d hc hd

private theorem r_sq_lb {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x y : ℤ × ℤ × ℤ} {lxy : ℕ} (hx : RMem ctx x) (hy : RLB ctx y lxy)
    (k : ℕ) (hk : 2 * k ≤ lxy + 1) (hsq : rhoMul x x = y) : RLB ctx x k := by
  subst hsq; obtain ⟨hyM, hyl⟩ := hy
  refine ⟨hx, ?_⟩
  have hM : (⟨rhoVal ρ (rhoMul x x), hyM⟩ : realSubmonoid N h1 hmul) =
      ⟨rhoVal ρ x, hx⟩ * ⟨rhoVal ρ x, hx⟩ := by
    apply Subtype.ext; exact rhoVal_mul ctx.hρ_eq x x
  rw [hM, freeVal_mul] at hyl; omega

private theorem r_sq_ub {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x y : ℤ × ℤ × ℤ} {uxy : ℕ} (hx : RMem ctx x) (hy : RUB ctx y uxy)
    (k : ℕ) (hk : uxy ≤ 2 * k + 1) (hsq : rhoMul x x = y) : RUB ctx x k := by
  subst hsq; obtain ⟨hyM, hyu⟩ := hy
  refine ⟨hx, ?_⟩
  have hM : (⟨rhoVal ρ (rhoMul x x), hyM⟩ : realSubmonoid N h1 hmul) =
      ⟨rhoVal ρ x, hx⟩ * ⟨rhoVal ρ x, hx⟩ := by
    apply Subtype.ext; exact rhoVal_mul ctx.hρ_eq x x
  rw [hM, freeVal_mul] at hyu; omega

private theorem r_fac_lb2 {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x y z : ℤ × ℤ × ℤ} {ux lxy : ℕ} (hx : RUB ctx x ux) (hy : RMem ctx y)
    (hz : RLB ctx z lxy) (k : ℕ) (hk : k + ux ≤ lxy) (hm : rhoMul x y = z) :
    RLB ctx y k := by
  subst hm; obtain ⟨hxM, hxu⟩ := hx; obtain ⟨hzM, hzl⟩ := hz
  refine ⟨hy, ?_⟩
  have hM : (⟨rhoVal ρ (rhoMul x y), hzM⟩ : realSubmonoid N h1 hmul) =
      ⟨rhoVal ρ x, hxM⟩ * ⟨rhoVal ρ y, hy⟩ := by
    apply Subtype.ext; exact rhoVal_mul ctx.hρ_eq x y
  rw [hM, freeVal_mul] at hzl; omega

private theorem r_fac_ub1 {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x y z : ℤ × ℤ × ℤ} {ly uxy : ℕ} (hx : RMem ctx x) (hy : RLB ctx y ly)
    (hz : RUB ctx z uxy) (k : ℕ) (hk : uxy ≤ k + ly) (hm : rhoMul x y = z) :
    RUB ctx x k := by
  subst hm; obtain ⟨hyM, hyl⟩ := hy; obtain ⟨hzM, hzu⟩ := hz
  refine ⟨hx, ?_⟩
  have hM : (⟨rhoVal ρ (rhoMul x y), hzM⟩ : realSubmonoid N h1 hmul) =
      ⟨rhoVal ρ x, hx⟩ * ⟨rhoVal ρ y, hyM⟩ := by
    apply Subtype.ext; exact rhoVal_mul ctx.hρ_eq x y
  rw [hM, freeVal_mul] at hzu; omega

private theorem r_fac_ub2 {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x y z : ℤ × ℤ × ℤ} {lx uxy : ℕ} (hx : RLB ctx x lx) (hy : RMem ctx y)
    (hz : RUB ctx z uxy) (k : ℕ) (hk : uxy ≤ lx + k) (hm : rhoMul x y = z) :
    RUB ctx y k := by
  subst hm; obtain ⟨hxM, hxl⟩ := hx; obtain ⟨hzM, hzu⟩ := hz
  refine ⟨hy, ?_⟩
  have hM : (⟨rhoVal ρ (rhoMul x y), hzM⟩ : realSubmonoid N h1 hmul) =
      ⟨rhoVal ρ x, hxM⟩ * ⟨rhoVal ρ y, hy⟩ := by
    apply Subtype.ext; exact rhoVal_mul ctx.hρ_eq x y
  rw [hM, freeVal_mul] at hzu; omega

private theorem r_shift_in {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x : ℤ × ℤ × ℤ} {lx : ℕ} (hx : RLB ctx x lx) (k c : ℕ) (hkc : k ≤ lx ∧ 0 < c)
    {y : ℤ × ℤ × ℤ} (hy : rhoAddMul x c (rhoPow k) = y) : RMem ctx y := by
  subst hy
  have hqM : RMem ctx (rhoDivR x k) := r_div hx k hkc.1 rfl
  have hqcM : rhoVal ρ (rhoDivR x k) + (c : ℝ) ∈ N := add_nat_mem hplus1 hqM c
  have hpowM : ρ ^ k ∈ N := by
    have : (freeAtom e iρ ^ k).val = ρ ^ k := by simp [ctx.hiρ]
    exact this ▸ (freeAtom e iρ ^ k).2
  have heq : rhoVal ρ (rhoAddMul x c (rhoPow k)) =
      (rhoVal ρ (rhoDivR x k) + (c : ℝ)) * ρ ^ k := by
    rw [rhoVal_addMul, rhoVal_pow ctx.hρ_eq, add_mul, rhoVal_divR ctx.hρ_eq]
  change rhoVal ρ (rhoAddMul x c (rhoPow k)) ∈ N
  rw [heq]; exact hmul _ hqcM _ hpowM

private theorem r_shift_lb {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x : ℤ × ℤ × ℤ} {lx : ℕ} (hx : RLB ctx x lx) (k c : ℕ) (hkc : k ≤ lx ∧ 0 < c)
    {y : ℤ × ℤ × ℤ} (hy : rhoAddMul x c (rhoPow k) = y) : RLB ctx y k := by
  subst hy
  have hyM : RMem ctx (rhoAddMul x c (rhoPow k)) := r_shift_in hx k c hkc rfl
  have hqM : RMem ctx (rhoDivR x k) := r_div hx k hkc.1 rfl
  have hqcM : rhoVal ρ (rhoDivR x k) + (c : ℝ) ∈ N := add_nat_mem hplus1 hqM c
  refine ⟨hyM, ?_⟩
  have hM : (⟨rhoVal ρ (rhoAddMul x c (rhoPow k)), hyM⟩ : realSubmonoid N h1 hmul) =
      ⟨rhoVal ρ (rhoDivR x k) + (c : ℝ), hqcM⟩ * freeAtom e iρ ^ k := by
    apply Subtype.ext
    change rhoVal ρ (rhoAddMul x c (rhoPow k)) =
      (rhoVal ρ (rhoDivR x k) + (c : ℝ)) * (freeAtom e iρ).val ^ k
    rw [ctx.hiρ, rhoVal_addMul, rhoVal_pow ctx.hρ_eq, add_mul, rhoVal_divR ctx.hρ_eq]
  rw [hM, freeVal_mul, freeVal_pow, freeVal_freeAtom_self]; omega

private theorem r_shift_ub {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x y : ℤ × ℤ × ℤ} {uy : ℕ} (hx : RMem ctx x) (hy : RUB ctx y uy)
    (k c u' : ℕ) (h : 0 < c ∧ uy < k ∧ k - 1 ≤ u') (heq : rhoAddMul x c (rhoPow k) = y) :
    RUB ctx x u' := by
  refine ⟨hx, ?_⟩
  by_contra hgt; push Not at hgt
  have hxl : RLB ctx x k := ⟨hx, by omega⟩
  have hyl : RLB ctx y k := r_shift_lb hxl k c ⟨le_refl k, h.1⟩ heq
  obtain ⟨_, hyl'⟩ := hyl; obtain ⟨_, hyu'⟩ := hy
  omega

private theorem r_size_ub {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {a b c : ℤ} (hx : RMem ctx (a, b, c)) (k : ℕ) (hne : (a, b, c) ≠ rhoPow (k + 1))
    (hlt : rhoUpperQ a b c < (1324717957 / 1000000000 : ℚ) ^ (k + 2)) : RUB ctx (a, b, c) k := by
  refine ⟨hx, ?_⟩
  by_contra hgt; push Not at hgt
  have hqM : rhoVal ρ (a, b, c) / ρ ^ (k + 1) ∈ N := by
    have h := div_atom_pow_mem_of_le hge1 e iρ (k + 1) (y := ⟨rhoVal ρ (a, b, c), hx⟩) hgt
    simpa [ctx.hiρ] using h
  have hq_ne1 : rhoVal ρ (a, b, c) / ρ ^ (k + 1) ≠ 1 := by
    intro h1'
    have hval_eq : rhoVal ρ (a, b, c) = rhoVal ρ (rhoPow (k + 1)) := by
      rw [rhoVal_pow ctx.hρ_eq]
      exact (div_eq_one_iff_eq (pow_ne_zero (k + 1) (by linarith [ctx.hρ_gt1]))).mp h1'
    have h0 : ((a - (rhoPow (k + 1)).1 : ℤ) : ℝ) +
        ((b - (rhoPow (k + 1)).2.1 : ℤ) : ℝ) * ρ +
        ((c - (rhoPow (k + 1)).2.2 : ℤ) : ℝ) * ρ ^ 2 = 0 := by
      simp only [rhoVal] at hval_eq; push_cast; linarith
    obtain ⟨h1'', h2'', h3''⟩ := rho_lin_indep ctx.hρ_gt1 ctx.hρ_eq h0
    apply hne
    rcases hp : rhoPow (k + 1) with ⟨p1, p2, p3⟩
    rw [hp] at h1'' h2'' h3''
    dsimp only at h1'' h2'' h3''
    have ha' : a = p1 := by omega
    have hb' : b = p2 := by omega
    have hc' : c = p3 := by omega
    simp [ha', hb', hc']
  have hq_ge : ρ ≤ rhoVal ρ (a, b, c) / ρ ^ (k + 1) :=
    ctx.hmin _ hqM (lt_of_le_of_ne (hge1 _ hqM) hq_ne1.symm)
  have hx_ge : ρ ^ (k + 2) ≤ rhoVal ρ (a, b, c) := by
    have hp : 0 < ρ ^ (k + 1) := pow_pos (by linarith [ctx.hρ_gt1]) _
    have := (le_div_iff₀ hp).mp hq_ge
    simpa [pow_succ'] using this
  have hL : (1324717957 : ℝ) / 1000000000 < ρ := (plastic_rho_bracket ctx.hρ_gt1 ctx.hρ_eq).1
  have hpowL : ((1324717957 : ℝ) / 1000000000) ^ (k + 2) ≤ ρ ^ (k + 2) :=
    pow_le_pow_left₀ (by norm_num) hL.le _
  have hltR : (rhoUpperQ a b c : ℝ) < ((1324717957 : ℝ) / 1000000000) ^ (k + 2) := by
    have h1' : ((rhoUpperQ a b c : ℚ) : ℝ) < (((1324717957 / 1000000000 : ℚ) ^ (k + 2) : ℚ) : ℝ) := by
      exact_mod_cast hlt
    simpa [Rat.cast_pow, Rat.cast_div] using h1'
  linarith [rhoVal_le_upperQ ctx.hρ_gt1 ctx.hρ_eq a b c]

private theorem r_contra {ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ}
    {x : ℤ × ℤ × ℤ} {l u : ℕ} (hl : RLB ctx x l) (hu : RUB ctx x u) (hlt : u < l) : False := by
  obtain ⟨_, hl'⟩ := hl; obtain ⟨_, hu'⟩ := hu; omega

end RhoEngine

private theorem plastic_rho_branch0 {N : Set ℝ} {h1 : (1 : ℝ) ∈ N} {hge1 : ∀ x ∈ N, 1 ≤ x}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {hplus1 : ∀ x ∈ N, x + 1 ∈ N}
    {I : Type*} {e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)}
    {ρ : ℝ} {iρ : I} (ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ)
    (hbranch : RUB ctx (2, 0, 0) 0) : False := by
  have in1 : RMem ctx (0, 1, 0) := r_in_pow (ctx := ctx) 1 (by rfl)
  have in2 : RMem ctx (4, 1, 0) := r_lin in1 4 1 (by omega) (by omega) (by rfl)
  have in3 : RMem ctx (3, 4, 0) := r_lin in1 3 4 (by omega) (by omega) (by rfl)
  have in4 : RMem ctx (1, 2, 0) := r_lin in1 1 2 (by omega) (by omega) (by rfl)
  have in5 : RMem ctx (0, 1, 1) := r_in_pow (ctx := ctx) 4 (by rfl)
  have in6 : RMem ctx (1, 4, 4) := r_lin in5 1 4 (by omega) (by omega) (by rfl)
  have lb1 : RLB ctx (0, 1, 1) 4 := r_lb_pow (ctx := ctx) 4 (by rfl)
  have in7 : RMem ctx (3, 1, 0) := r_lin in1 3 1 (by omega) (by omega) (by rfl)
  have ca1 : RCA ctx (0, 1, 0) := r_ca in1 1 1 3 (by omega) (by omega) (by omega) (by rfl) (by omega)
  have lb2 : RLB ctx (3, 1, 0) 1 := r_ca_lb ca1 3 1 (by omega) (by omega) (by rfl)
  have lb3 : RLB ctx (1, 4, 4) 5 := r_mul_lb lb1 lb2 (by rfl)
  have lb4 : RLB ctx (1, 2, 0) 3 := r_sq_lb in4 lb3 3 (by omega) (by rfl)
  have lb5 : RLB ctx (3, 4, 0) 3 := r_shift_lb lb4 3 2 (by omega) (by rfl)
  have in8 : RMem ctx (4, 1, -1) := r_div lb5 3 (by omega) (by rfl)
  have in9 : RMem ctx (15, 7, -3) := r_mul in2 in8 (by rfl)
  have in10 : RMem ctx (5, 1, 0) := r_lin in1 5 1 (by omega) (by omega) (by rfl)
  have in11 : RMem ctx (2, 3, 0) := r_lin in1 2 3 (by omega) (by omega) (by rfl)
  have lb6 : RLB ctx (2, 3, 0) 3 := r_shift_lb lb4 3 1 (by omega) (by rfl)
  have in12 : RMem ctx (3, 1, -1) := r_div lb6 3 (by omega) (by rfl)
  have in13 : RMem ctx (14, 7, -4) := r_mul in10 in12 (by rfl)
  have in14 : RMem ctx (15, 7, -4) := r_plus1 in13
  have in15 : RMem ctx (1, 1, 0) := r_in_pow (ctx := ctx) 3 (by rfl)
  have in16 : RMem ctx (2, 1, 0) := r_plus1 in15
  have in17 : RMem ctx (0, 0, 1) := r_in_pow (ctx := ctx) 2 (by rfl)
  have in18 : RMem ctx (1, 4, 0) := r_lin in1 1 4 (by omega) (by omega) (by rfl)
  have in19 : RMem ctx (4, 4, 1) := r_mul in17 in18 (by rfl)
  have lb7 : RLB ctx (0, 0, 1) 2 := r_lb_pow (ctx := ctx) 2 (by rfl)
  have lb8 : RLB ctx (1, 4, 0) 1 := r_ca_lb ca1 1 4 (by omega) (by omega) (by rfl)
  have lb9 : RLB ctx (4, 4, 1) 3 := r_mul_lb lb7 lb8 (by rfl)
  have lb10 : RLB ctx (2, 1, 0) 2 := r_sq_lb in16 lb9 2 (by omega) (by rfl)
  have in20 : RMem ctx (2, 1, 2) := r_shift_in lb10 2 2 (by omega) (by rfl)
  have lb11 : RLB ctx (2, 1, 2) 2 := r_shift_lb lb10 2 2 (by omega) (by rfl)
  have in21 : RMem ctx (3, 2, -1) := r_div lb11 2 (by omega) (by rfl)
  have in22 : RMem ctx (5, 9, -1) := r_mul in21 in21 (by rfl)
  have in23 : RMem ctx (4, 1, 1) := r_lin in5 4 1 (by omega) (by omega) (by rfl)
  have in24 : RMem ctx (1, 2, -1) := r_div lb10 2 (by omega) (by rfl)
  have in25 : RMem ctx (5, 9, -2) := r_mul in23 in24 (by rfl)
  have in26 : RMem ctx (1, 0, 1) := r_plus1 in17
  have in27 : RMem ctx (1, 1, 3) := r_mul in17 in7 (by rfl)
  have lb12 : RLB ctx (1, 1, 3) 3 := r_mul_lb lb7 lb2 (by rfl)
  have lb13 : RLB ctx (1, 0, 1) 2 := r_sq_lb in26 lb12 2 (by omega) (by rfl)
  have lb14 : RLB ctx (3, 1, -1) 0 := r_lb0 in12
  have lb15 : RLB ctx (4, 1, 1) 2 := r_mul_lb lb13 lb14 (by rfl)
  have lb16 : RLB ctx (1, 2, -1) 0 := r_lb0 in24
  have lb17 : RLB ctx (5, 9, -2) 2 := r_mul_lb lb15 lb16 (by rfl)
  have lb18 : RLB ctx (5, 9, -1) 2 := r_shift_lb lb17 2 1 (by omega) (by rfl)
  have in28 : RMem ctx (-5, 5, 4) := r_div lb18 2 (by omega) (by rfl)
  have in29 : RMem ctx (9, 7, 3) := r_mul in16 in23 (by rfl)
  have lb19 : RLB ctx (9, 7, 3) 4 := r_mul_lb lb10 lb15 (by rfl)
  have in30 : RMem ctx (-6, 5, 4) := r_div lb19 4 (by omega) (by rfl)
  have ca2 : RCA ctx (-6, 5, 4) := r_ca in30 9 1 10 (by omega) (by omega) (by omega) (by rfl) (by omega)
  have lb20 : RLB ctx (-5, 5, 4) 1 := r_ca_lb ca2 1 1 (by omega) (by omega) (by rfl)
  have lb21 : RLB ctx (5, 9, -1) 3 := r_mul_lb lb7 lb20 (by rfl)
  have lb22 : RLB ctx (3, 2, -1) 2 := r_sq_lb in21 lb21 2 (by omega) (by rfl)
  have in31 : RMem ctx (5, 4, 0) := r_lin in1 5 4 (by omega) (by omega) (by rfl)
  have in32 : RMem ctx (4, 3, 0) := r_lin in1 4 3 (by omega) (by omega) (by rfl)
  have in33 : RMem ctx (1, 2, 1) := r_in_pow (ctx := ctx) 6 (by rfl)
  have in34 : RMem ctx (2, 2, 1) := r_plus1 in33
  have in35 : RMem ctx (3, 5, 4) := r_in_pow (ctx := ctx) 10 (by rfl)
  have in36 : RMem ctx (4, 5, 4) := r_plus1 in35
  have in37 : RMem ctx (1, 1, 1) := r_in_pow (ctx := ctx) 5 (by rfl)
  have lb23 : RLB ctx (1, 1, 1) 5 := r_lb_pow (ctx := ctx) 5 (by rfl)
  have lb24 : RLB ctx (4, 5, 4) 6 := r_mul_lb lb23 lb2 (by rfl)
  have ub1 : RUB ctx (1, 0, 1) 2 := r_size_ub in26 2 (by decide) (by norm_num)
  have lb25 : RLB ctx (2, 2, 1) 4 := r_fac_lb2 ub1 in34 lb24 4 (by omega) (by rfl)
  have in38 : RMem ctx (-1, 1, 1) := r_div lb25 4 (by omega) (by rfl)
  have lb26 : RLB ctx (0, 1, 0) 1 := r_lb_pow (ctx := ctx) 1 (by rfl)
  have in39 : RMem ctx (2, 1, -1) := r_div lb13 2 (by omega) (by rfl)
  have lb27 : RLB ctx (2, 1, -1) 0 := r_lb0 in39
  have lb28 : RLB ctx (-1, 1, 1) 1 := r_mul_lb lb26 lb27 (by rfl)
  have in40 : RMem ctx (2, 1, 1) := r_plus1 in37
  have in41 : RMem ctx (1, 3, 1) := r_mul in1 in40 (by rfl)
  have ca3 : RCA ctx (0, 1, 1) := r_ca in5 1 1 5 (by omega) (by omega) (by omega) (by rfl) (by omega)
  have lb29 : RLB ctx (2, 1, 1) 1 := r_ca_lb ca3 2 1 (by omega) (by omega) (by rfl)
  have lb30 : RLB ctx (1, 3, 1) 2 := r_mul_lb lb26 lb29 (by rfl)
  have in42 : RMem ctx (-1, 1, 2) := r_div lb30 2 (by omega) (by rfl)
  have in43 : RMem ctx (1, 1, 5) := r_mul in17 in10 (by rfl)
  have lb31 : RLB ctx (5, 1, 0) 1 := r_ca_lb ca1 5 1 (by omega) (by omega) (by rfl)
  have lb32 : RLB ctx (1, 1, 5) 3 := r_mul_lb lb7 lb31 (by rfl)
  have lb33 : RLB ctx (2, 1, 1) 2 := r_shift_lb lb10 2 1 (by omega) (by rfl)
  have in44 : RMem ctx (2, 2, -1) := r_div lb33 2 (by omega) (by rfl)
  have in45 : RMem ctx (0, 5, 1) := r_mul in1 in10 (by rfl)
  have in46 : RMem ctx (5, 6, 1) := r_mul in15 in10 (by rfl)
  have in47 : RMem ctx (6, 2, 0) := r_lin in1 6 2 (by omega) (by omega) (by rfl)
  have in48 : RMem ctx (6, 8, 2) := r_mul in15 in47 (by rfl)
  have in49 : RMem ctx (2, 4, 0) := r_lin in1 2 4 (by omega) (by omega) (by rfl)
  have in50 : RMem ctx (2, 0, 0) := r_in_nat (ctx := ctx) 2 (by omega)
  have ub2 : RUB ctx (2, 0, 0) 0 := hbranch
  have ub3 : RUB ctx (1, 2, 0) 3 := r_size_ub in4 3 (by decide) (by norm_num)
  have ub4 : RUB ctx (2, 4, 0) 3 := r_mul_ub ub2 ub3 (by rfl)
  have ub5 : RUB ctx (6, 8, 2) 5 := r_mul_ub ub1 ub4 (by rfl)
  have ub6 : RUB ctx (5, 6, 1) 5 := r_shift_ub in46 ub5 6 1 5 (by omega) (by rfl)
  have ub7 : RUB ctx (0, 5, 1) 3 := r_fac_ub2 lb7 in45 ub6 3 (by omega) (by rfl)
  have ub8 : RUB ctx (2, 2, -1) 1 := r_sq_ub in44 ub7 1 (by omega) (by rfl)
  have lb34 : RLB ctx (-1, 1, 2) 2 := r_fac_lb2 ub8 in42 lb32 2 (by omega) (by rfl)
  have lb35 : RLB ctx (4, 3, 0) 3 := r_mul_lb lb28 lb34 (by rfl)
  have lb36 : RLB ctx (5, 4, 0) 3 := r_shift_lb lb35 3 1 (by omega) (by rfl)
  have in51 : RMem ctx (4, -1, 1) := r_div lb36 3 (by omega) (by rfl)
  have lb37 : RLB ctx (4, -1, 1) 0 := r_lb0 in51
  have lb38 : RLB ctx (15, 7, -4) 2 := r_mul_lb lb22 lb37 (by rfl)
  have lb39 : RLB ctx (15, 7, -3) 2 := r_shift_lb lb38 2 1 (by omega) (by rfl)
  have in52 : RMem ctx (5, 2, 4) := r_mul in26 in2 (by rfl)
  have lb40 : RLB ctx (4, 1, 0) 1 := r_ca_lb ca1 4 1 (by omega) (by omega) (by rfl)
  have lb41 : RLB ctx (5, 2, 4) 3 := r_mul_lb lb13 lb40 (by rfl)
  have in53 : RMem ctx (-2, -3, 7) := r_div lb41 3 (by omega) (by rfl)
  have in54 : RMem ctx (-5, 1, 12) := r_mul in26 in53 (by rfl)
  have in55 : RMem ctx (4, 2, 2) := r_lin in5 4 2 (by omega) (by omega) (by rfl)
  have lb42 : RLB ctx (4, 2, 2) 1 := r_ca_lb ca3 4 2 (by omega) (by omega) (by rfl)
  have in56 : RMem ctx (-2, 2, 4) := r_div lb42 1 (by omega) (by rfl)
  have in57 : RMem ctx (-4, 2, 12) := r_mul in12 in56 (by rfl)
  have in58 : RMem ctx (7, 5, -4) := r_mul in12 in12 (by rfl)
  have in59 : RMem ctx (4, 8, 3) := r_mul in16 in11 (by rfl)
  have in60 : RMem ctx (5, 6, 2) := r_mul in15 in23 (by rfl)
  have lb43 : RLB ctx (1, 1, 0) 3 := r_lb_pow (ctx := ctx) 3 (by rfl)
  have lb44 : RLB ctx (4, 1, 1) 1 := r_ca_lb ca3 4 1 (by omega) (by omega) (by rfl)
  have lb45 : RLB ctx (5, 6, 2) 4 := r_mul_lb lb43 lb44 (by rfl)
  have lb46 : RLB ctx (2, 3, 0) 2 := r_fac_lb2 ub1 in11 lb45 2 (by omega) (by rfl)
  have lb47 : RLB ctx (4, 8, 3) 4 := r_mul_lb lb10 lb46 (by rfl)
  have in61 : RMem ctx (-1, -1, 5) := r_div lb47 4 (by omega) (by rfl)
  have in62 : RMem ctx (3, -3, 10) := r_mul in12 in61 (by rfl)
  have lb48 : RLB ctx (-1, -1, 5) 1 := r_fac_lb2 ub3 in61 lb19 1 (by omega) (by rfl)
  have lb49 : RLB ctx (3, -3, 10) 1 := r_mul_lb lb14 lb48 (by rfl)
  have in63 : RMem ctx (-6, 10, 3) := r_div lb49 1 (by omega) (by rfl)
  have lb50 : RLB ctx (6, 2, 0) 1 := r_ca_lb ca1 6 2 (by omega) (by omega) (by rfl)
  have in64 : RMem ctx (-4, 0, 6) := r_div lb50 1 (by omega) (by rfl)
  have in65 : RMem ctx (4, -2, 10) := r_mul in44 in64 (by rfl)
  have lb51 : RLB ctx (6, 8, 2) 4 := r_mul_lb lb43 lb50 (by rfl)
  have ub9 : RUB ctx (-4, 0, 6) 1 := r_div_ub ub5 lb51 4 1 (by omega) (by rfl)
  have ub10 : RUB ctx (4, -2, 10) 2 := r_mul_ub ub8 ub9 (by rfl)
  have ub11 : RUB ctx (3, -3, 10) 2 := r_shift_ub in62 ub10 3 1 2 (by omega) (by rfl)
  have ub12 : RUB ctx (-6, 10, 3) 1 := r_div_ub ub11 lb49 1 1 (by omega) (by rfl)
  have ub13 : RUB ctx (7, 5, -4) 1 := r_fac_ub2 lb16 in58 ub12 1 (by omega) (by rfl)
  have ub14 : RUB ctx (3, 1, -1) 0 := r_sq_ub in12 ub13 0 (by omega) (by rfl)
  have ub15 : RUB ctx (0, 1, 0) 1 := r_ub_pow (ctx := ctx) 1 (by rfl)
  have in66 : RMem ctx (2, 2, 0) := r_lin in1 2 2 (by omega) (by omega) (by rfl)
  have in67 : RMem ctx (6, 8, 4) := r_mul in40 in66 (by rfl)
  have in68 : RMem ctx (4, 2, 0) := r_lin in1 4 2 (by omega) (by omega) (by rfl)
  have in69 : RMem ctx (4, 6, 2) := r_mul in15 in68 (by rfl)
  have lb52 : RLB ctx (2, 0, 0) 0 := r_lb0 in50
  have lb53 : RLB ctx (2, 2, 0) 3 := r_mul_lb lb43 lb52 (by rfl)
  have lb54 : RLB ctx (4, 6, 2) 5 := r_mul_lb lb10 lb53 (by rfl)
  have lb55 : RLB ctx (6, 8, 4) 5 := r_shift_lb lb54 5 2 (by omega) (by rfl)
  have in70 : RMem ctx (4, 4, -2) := r_div lb55 5 (by omega) (by rfl)
  have in71 : RMem ctx (8, 6, 0) := r_lin in1 8 6 (by omega) (by omega) (by rfl)
  have lb56 : RLB ctx (8, 6, 0) 1 := r_ca_lb ca1 8 6 (by omega) (by omega) (by rfl)
  have in72 : RMem ctx (-2, 0, 8) := r_div lb56 1 (by omega) (by rfl)
  have lb57 : RLB ctx (2, 4, 0) 2 := r_fac_lb2 ub1 in49 lb51 2 (by omega) (by rfl)
  have in73 : RMem ctx (-2, 2, 2) := r_div lb57 2 (by omega) (by rfl)
  have ub16 : RUB ctx (-2, 2, 2) 1 := r_div_ub ub4 lb57 2 1 (by omega) (by rfl)
  have ub17 : RUB ctx (-2, 0, 8) 2 := r_mul_ub ub8 ub16 (by rfl)
  have ub18 : RUB ctx (4, 4, -2) 1 := r_fac_ub2 lb28 in70 ub17 1 (by omega) (by rfl)
  have ub19 : RUB ctx (-2, 2, 4) 2 := r_mul_ub ub15 ub18 (by rfl)
  have ub20 : RUB ctx (-4, 2, 12) 2 := r_mul_ub ub14 ub19 (by rfl)
  have ub21 : RUB ctx (-5, 1, 12) 2 := r_shift_ub in54 ub20 3 1 2 (by omega) (by rfl)
  have in74 : RMem ctx (-2, 0, 3) := r_div lb24 6 (by omega) (by rfl)
  have in75 : RMem ctx (3, 7, 2) := r_mul in7 in4 (by rfl)
  have in76 : RMem ctx (3, 4, 1) := r_mul in15 in7 (by rfl)
  have lb58 : RLB ctx (3, 4, 1) 4 := r_mul_lb lb43 lb2 (by rfl)
  have lb59 : RLB ctx (1, 2, 0) 2 := r_fac_lb2 ub1 in4 lb58 2 (by omega) (by rfl)
  have lb60 : RLB ctx (3, 7, 2) 3 := r_mul_lb lb2 lb59 (by rfl)
  have in77 : RMem ctx (5, 4, -2) := r_div lb60 3 (by omega) (by rfl)
  have in78 : RMem ctx (2, 5, 7) := r_mul in5 in77 (by rfl)
  have lb61 : RLB ctx (1, 1, 3) 4 := r_mul_lb lb13 lb13 (by rfl)
  have lb62 : RLB ctx (2, 5, 7) 6 := r_mul_lb lb13 lb61 (by rfl)
  have ub22 : RUB ctx (2, 2, 1) 5 := r_size_ub in34 5 (by decide) (by norm_num)
  have lb63 : RLB ctx (-2, 0, 3) 1 := r_fac_lb2 ub22 in74 lb62 1 (by omega) (by rfl)
  have ub23 : RUB ctx (4, 1, 0) 1 := r_fac_ub1 in2 lb63 ub21 1 (by omega) (by rfl)
  have in79 : RMem ctx (11, 6, -2) := r_mul in7 in8 (by rfl)
  have in80 : RMem ctx (3, 2, 2) := r_lin in5 3 2 (by omega) (by omega) (by rfl)
  have lb64 : RLB ctx (2, 1, 0) 1 := r_ca_lb ca1 2 1 (by omega) (by omega) (by rfl)
  have lb65 : RLB ctx (3, 2, 2) 3 := r_mul_lb lb13 lb64 (by rfl)
  have in81 : RMem ctx (6, 5, 2) := r_shift_in lb65 3 3 (by omega) (by rfl)
  have lb66 : RLB ctx (6, 5, 2) 3 := r_shift_lb lb65 3 3 (by omega) (by rfl)
  have in82 : RMem ctx (3, -1, 3) := r_div lb66 3 (by omega) (by rfl)
  have in83 : RMem ctx (13, 8, -2) := r_mul in44 in82 (by rfl)
  have in84 : RMem ctx (2, 1, 9) := r_mul in26 in82 (by rfl)
  have in85 : RMem ctx (0, 0, 2) := r_mul in17 in50 (by rfl)
  have in86 : RMem ctx (2, 2, 10) := r_mul in10 in85 (by rfl)
  have in87 : RMem ctx (5, 7, -1) := r_mul in7 in44 (by rfl)
  have ub24 : RUB ctx (-1, 1, 1) 1 := r_size_ub in38 1 (by decide) (by norm_num)
  have lb67 : RLB ctx (4, 3, 0) 1 := r_ca_lb ca1 4 3 (by omega) (by omega) (by rfl)
  have in88 : RMem ctx (-1, 0, 4) := r_div lb67 1 (by omega) (by rfl)
  have ub25 : RUB ctx (-1, 0, 4) 2 := r_mul_ub ub8 ub24 (by rfl)
  have ub26 : RUB ctx (5, 7, -1) 3 := r_mul_ub ub24 ub25 (by rfl)
  have ub27 : RUB ctx (-1, 1, 2) 2 := r_fac_ub2 lb63 in42 ub26 2 (by omega) (by rfl)
  have ub28 : RUB ctx (2, 2, 10) 3 := r_mul_ub ub27 ub18 (by rfl)
  have ub29 : RUB ctx (2, 1, 9) 3 := r_shift_ub in84 ub28 4 1 3 (by omega) (by rfl)
  have ub30 : RUB ctx (3, -1, 3) 1 := r_fac_ub2 lb13 in82 ub29 1 (by omega) (by rfl)
  have ub31 : RUB ctx (13, 8, -2) 2 := r_mul_ub ub8 ub30 (by rfl)
  have ub32 : RUB ctx (11, 6, -2) 2 := r_shift_ub in79 ub31 3 2 2 (by omega) (by rfl)
  have lb68 : RLB ctx (3, 1, 0) 2 := r_mul_lb lb13 lb27 (by rfl)
  have ub33 : RUB ctx (4, 1, -1) 0 := r_fac_ub2 lb68 in8 ub32 0 (by omega) (by rfl)
  have ub34 : RUB ctx (15, 7, -3) 1 := r_mul_ub ub23 ub33 (by rfl)
  exact r_contra lb39 ub34 (by omega)

private theorem plastic_rho_branch1 {N : Set ℝ} {h1 : (1 : ℝ) ∈ N} {hge1 : ∀ x ∈ N, 1 ≤ x}
    {hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N} {hplus1 : ∀ x ∈ N, x + 1 ∈ N}
    {I : Type*} {e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)}
    {ρ : ℝ} {iρ : I} (ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ)
    (hbranch : RLB ctx (2, 0, 0) 1) : False := by
  have in1 : RMem ctx (1, 1, 0) := r_in_pow (ctx := ctx) 3 (by rfl)
  have in2 : RMem ctx (0, 1, 0) := r_in_pow (ctx := ctx) 1 (by rfl)
  have in3 : RMem ctx (4, 2, 0) := r_lin in2 4 2 (by omega) (by omega) (by rfl)
  have in4 : RMem ctx (4, 6, 2) := r_mul in1 in3 (by rfl)
  have in5 : RMem ctx (2, 1, 0) := r_plus1 in1
  have in6 : RMem ctx (0, 0, 1) := r_in_pow (ctx := ctx) 2 (by rfl)
  have in7 : RMem ctx (1, 4, 0) := r_lin in2 1 4 (by omega) (by omega) (by rfl)
  have in8 : RMem ctx (4, 4, 1) := r_mul in6 in7 (by rfl)
  have lb1 : RLB ctx (0, 0, 1) 2 := r_lb_pow (ctx := ctx) 2 (by rfl)
  have ca1 : RCA ctx (0, 1, 0) := r_ca in2 1 1 3 (by omega) (by omega) (by omega) (by rfl) (by omega)
  have lb2 : RLB ctx (1, 4, 0) 1 := r_ca_lb ca1 1 4 (by omega) (by omega) (by rfl)
  have lb3 : RLB ctx (4, 4, 1) 3 := r_mul_lb lb1 lb2 (by rfl)
  have lb4 : RLB ctx (2, 1, 0) 2 := r_sq_lb in5 lb3 2 (by omega) (by rfl)
  have in9 : RMem ctx (2, 2, 0) := r_lin in2 2 2 (by omega) (by omega) (by rfl)
  have lb5 : RLB ctx (1, 1, 0) 3 := r_lb_pow (ctx := ctx) 3 (by rfl)
  have in10 : RMem ctx (2, 0, 0) := r_in_nat (ctx := ctx) 2 (by omega)
  have lb6 : RLB ctx (2, 0, 0) 1 := hbranch
  have lb7 : RLB ctx (2, 2, 0) 4 := r_mul_lb lb5 lb6 (by rfl)
  have lb8 : RLB ctx (4, 6, 2) 6 := r_mul_lb lb4 lb7 (by rfl)
  have in11 : RMem ctx (2, -2, 2) := r_div lb8 6 (by omega) (by rfl)
  have in12 : RMem ctx (3, 1, 0) := r_lin in2 3 1 (by omega) (by omega) (by rfl)
  have in13 : RMem ctx (6, 5, 1) := r_mul in5 in12 (by rfl)
  have lb9 : RLB ctx (3, 1, 0) 1 := r_ca_lb ca1 3 1 (by omega) (by omega) (by rfl)
  have lb10 : RLB ctx (6, 5, 1) 3 := r_mul_lb lb4 lb9 (by rfl)
  have in14 : RMem ctx (4, -1, 2) := r_div lb10 3 (by omega) (by rfl)
  have in15 : RMem ctx (2, -12, 18) := r_mul in11 in14 (by rfl)
  have in16 : RMem ctx (9, 1, 0) := r_lin in2 9 1 (by omega) (by omega) (by rfl)
  have in17 : RMem ctx (8, 0, 0) := r_in_nat (ctx := ctx) 8 (by omega)
  have in18 : RMem ctx (4, 0, 0) := r_in_nat (ctx := ctx) 4 (by omega)
  have lb11 : RLB ctx (4, 0, 0) 2 := r_mul_lb lb6 lb6 (by rfl)
  have lb12 : RLB ctx (8, 0, 0) 3 := r_mul_lb lb6 lb11 (by rfl)
  have lb13 : RLB ctx (9, 1, 0) 3 := r_shift_lb lb12 3 1 (by omega) (by rfl)
  have in19 : RMem ctx (1, -8, 8) := r_div lb13 3 (by omega) (by rfl)
  have in20 : RMem ctx (2, -16, 16) := r_mul in10 in19 (by rfl)
  have lb14 : RLB ctx (1, -8, 8) 0 := r_lb0 in19
  have lb15 : RLB ctx (2, -16, 16) 1 := r_mul_lb lb6 lb14 (by rfl)
  have in21 : RMem ctx (2, -12, 16) := r_shift_in lb15 1 4 (by omega) (by rfl)
  have in22 : RMem ctx (1, 1, 1) := r_in_pow (ctx := ctx) 5 (by rfl)
  have in23 : RMem ctx (2, 1, 1) := r_plus1 in22
  have lb16 : RLB ctx (2, 1, 1) 2 := r_shift_lb lb4 2 1 (by omega) (by rfl)
  have in24 : RMem ctx (2, 2, -1) := r_div lb16 2 (by omega) (by rfl)
  have in25 : RMem ctx (1, 0, 1) := r_plus1 in6
  have in26 : RMem ctx (5, 1, 0) := r_lin in2 5 1 (by omega) (by omega) (by rfl)
  have in27 : RMem ctx (6, 2, 5) := r_mul in25 in26 (by rfl)
  have in28 : RMem ctx (1, 1, 3) := r_mul in6 in12 (by rfl)
  have lb17 : RLB ctx (1, 1, 3) 3 := r_mul_lb lb1 lb9 (by rfl)
  have lb18 : RLB ctx (1, 0, 1) 2 := r_sq_lb in25 lb17 2 (by omega) (by rfl)
  have in29 : RMem ctx (10, 2, 0) := r_lin in2 10 2 (by omega) (by omega) (by rfl)
  have lb19 : RLB ctx (10, 2, 0) 3 := r_shift_lb lb12 3 2 (by omega) (by rfl)
  have ub1 : RUB ctx (2, 0, 0) 1 := r_size_ub in10 1 (by decide) (by norm_num)
  have lb20 : RLB ctx (5, 1, 0) 2 := r_fac_lb2 ub1 in26 lb19 2 (by omega) (by rfl)
  have lb21 : RLB ctx (6, 2, 5) 4 := r_mul_lb lb18 lb20 (by rfl)
  have in30 : RMem ctx (-2, 0, 2) := r_div lb6 1 (by omega) (by rfl)
  have in31 : RMem ctx (-2, 0, 4) := r_mul in5 in30 (by rfl)
  have in32 : RMem ctx (-1, 0, 4) := r_plus1 in31
  have in33 : RMem ctx (3, 3, 4) := r_mul in25 in23 (by rfl)
  have ub2 : RUB ctx (1, 0, 1) 2 := r_size_ub in25 2 (by decide) (by norm_num)
  have ub3 : RUB ctx (2, 1, 1) 4 := r_size_ub in23 4 (by decide) (by norm_num)
  have ub4 : RUB ctx (3, 3, 4) 6 := r_mul_ub ub2 ub3 (by rfl)
  have in34 : RMem ctx (0, 1, 1) := r_in_pow (ctx := ctx) 4 (by rfl)
  have ca2 : RCA ctx (0, 1, 1) := r_ca in34 1 1 5 (by omega) (by omega) (by omega) (by rfl) (by omega)
  have lb22 : RLB ctx (2, 1, 1) 1 := r_ca_lb ca2 2 1 (by omega) (by omega) (by rfl)
  have lb23 : RLB ctx (3, 3, 4) 3 := r_mul_lb lb18 lb22 (by rfl)
  have ub5 : RUB ctx (-1, 0, 4) 3 := r_div_ub ub4 lb23 3 3 (by omega) (by rfl)
  have lb24 : RLB ctx (2, 2, -1) 1 := r_fac_lb2 ub5 in24 lb21 1 (by omega) (by rfl)
  have in35 : RMem ctx (0, -1, 2) := r_div lb24 1 (by omega) (by rfl)
  have in36 : RMem ctx (2, 1, -1) := r_div lb18 2 (by omega) (by rfl)
  have in37 : RMem ctx (1, 4, -1) := r_mul in36 in24 (by rfl)
  have in38 : RMem ctx (2, -1, 5) := r_mul in32 in36 (by rfl)
  have in39 : RMem ctx (0, 5, 1) := r_mul in2 in26 (by rfl)
  have lb25 : RLB ctx (0, 1, 0) 1 := r_lb_pow (ctx := ctx) 1 (by rfl)
  have lb26 : RLB ctx (0, 5, 1) 3 := r_mul_lb lb25 lb20 (by rfl)
  have lb27 : RLB ctx (2, 2, -1) 2 := r_sq_lb in24 lb26 2 (by omega) (by rfl)
  have in40 : RMem ctx (3, 5, 4) := r_in_pow (ctx := ctx) 10 (by rfl)
  have in41 : RMem ctx (4, 5, 4) := r_plus1 in40
  have lb28 : RLB ctx (1, 1, 1) 5 := r_lb_pow (ctx := ctx) 5 (by rfl)
  have lb29 : RLB ctx (4, 5, 4) 6 := r_mul_lb lb28 lb9 (by rfl)
  have in42 : RMem ctx (-2, 0, 3) := r_div lb29 6 (by omega) (by rfl)
  have in43 : RMem ctx (6, 0, 0) := r_in_nat (ctx := ctx) 6 (by omega)
  have in44 : RMem ctx (0, 0, 6) := r_mul in6 in43 (by rfl)
  have lb30 : RLB ctx (-2, 0, 2) 0 := r_lb0 in30
  have in45 : RMem ctx (3, 3, 0) := r_lin in2 3 3 (by omega) (by omega) (by rfl)
  have in46 : RMem ctx (3, 0, 0) := r_in_nat (ctx := ctx) 3 (by omega)
  have lb31 : RLB ctx (3, 0, 0) 0 := r_lb0 in46
  have lb32 : RLB ctx (3, 3, 0) 3 := r_mul_lb lb5 lb31 (by rfl)
  have lb33 : RLB ctx (0, 0, 6) 3 := r_mul_lb lb30 lb32 (by rfl)
  have in47 : RMem ctx (2, 2, 6) := r_shift_in lb33 3 2 (by omega) (by rfl)
  have in48 : RMem ctx (2, 0, 2) := r_mul in10 in25 (by rfl)
  have in49 : RMem ctx (-2, 2, 2) := r_mul in25 in30 (by rfl)
  have lb34 : RLB ctx (-2, 2, 2) 2 := r_mul_lb lb18 lb30 (by rfl)
  have lb35 : RLB ctx (2, 0, 2) 3 := r_mul_lb lb25 lb34 (by rfl)
  have lb36 : RLB ctx (2, 2, 6) 5 := r_mul_lb lb18 lb35 (by rfl)
  have ub6 : RUB ctx (2, 2, 0) 4 := r_size_ub in9 4 (by decide) (by norm_num)
  have lb37 : RLB ctx (-2, 0, 3) 1 := r_fac_lb2 ub6 in42 lb36 1 (by omega) (by rfl)
  have lb38 : RLB ctx (2, -1, 5) 3 := r_mul_lb lb27 lb37 (by rfl)
  have in50 : RMem ctx (1, 2, 1) := r_in_pow (ctx := ctx) 6 (by rfl)
  have in51 : RMem ctx (2, 2, 1) := r_plus1 in50
  have lb39 : RLB ctx (2, 2, 1) 4 := r_fac_lb2 ub2 in51 lb29 4 (by omega) (by rfl)
  have in52 : RMem ctx (-1, 1, 1) := r_div lb39 4 (by omega) (by rfl)
  have ub7 : RUB ctx (-1, 1, 1) 1 := r_size_ub in52 1 (by decide) (by norm_num)
  have lb40 : RLB ctx (1, 4, -1) 2 := r_fac_lb2 ub7 in37 lb38 2 (by omega) (by rfl)
  have lb41 : RLB ctx (0, -1, 2) 1 := r_fac_lb2 ub7 in35 lb40 1 (by omega) (by rfl)
  have in53 : RMem ctx (3, 2, 2) := r_lin in34 3 2 (by omega) (by omega) (by rfl)
  have lb42 : RLB ctx (2, 1, 0) 1 := r_ca_lb ca1 2 1 (by omega) (by omega) (by rfl)
  have lb43 : RLB ctx (3, 2, 2) 3 := r_mul_lb lb18 lb42 (by rfl)
  have in54 : RMem ctx (0, -1, 3) := r_div lb43 3 (by omega) (by rfl)
  have in55 : RMem ctx (0, -2, 6) := r_mul in10 in54 (by rfl)
  have lb44 : RLB ctx (2, -2, 2) 0 := r_lb0 in11
  have lb45 : RLB ctx (0, -2, 6) 2 := r_mul_lb lb18 lb44 (by rfl)
  have in56 : RMem ctx (0, -2, 8) := r_shift_in lb45 2 2 (by omega) (by rfl)
  have lb46 : RLB ctx (0, -2, 8) 2 := r_shift_lb lb45 2 2 (by omega) (by rfl)
  have in57 : RMem ctx (10, 0, -2) := r_div lb46 2 (by omega) (by rfl)
  have in58 : RMem ctx (4, 2, 2) := r_lin in34 4 2 (by omega) (by omega) (by rfl)
  have lb47 : RLB ctx (4, 2, 2) 2 := r_mul_lb lb6 lb22 (by rfl)
  have in59 : RMem ctx (4, 4, -2) := r_div lb47 2 (by omega) (by rfl)
  have in60 : RMem ctx (2, -8, 8) := r_div lb19 3 (by omega) (by rfl)
  have in61 : RMem ctx (0, 10, 2) := r_mul in34 in60 (by rfl)
  have lb48 : RLB ctx (0, 1, 1) 4 := r_lb_pow (ctx := ctx) 4 (by rfl)
  have lb49 : RLB ctx (2, -8, 8) 0 := r_lb0 in60
  have lb50 : RLB ctx (0, 10, 2) 4 := r_mul_lb lb48 lb49 (by rfl)
  have ub8 : RUB ctx (2, 2, -1) 2 := r_size_ub in24 2 (by decide) (by norm_num)
  have lb51 : RLB ctx (4, 4, -2) 2 := r_fac_lb2 ub8 in59 lb50 2 (by omega) (by rfl)
  have in62 : RMem ctx (4, 4, -1) := r_shift_in lb51 2 1 (by omega) (by rfl)
  have lb52 : RLB ctx (4, 4, -1) 2 := r_shift_lb lb51 2 1 (by omega) (by rfl)
  have in63 : RMem ctx (-1, 4, 0) := r_div lb52 2 (by omega) (by rfl)
  have in64 : RMem ctx (-4, 0, 4) := r_mul in10 in30 (by rfl)
  have lb53 : RLB ctx (-4, 0, 4) 1 := r_mul_lb lb6 lb30 (by rfl)
  have in65 : RMem ctx (-4, 1, 4) := r_shift_in lb53 1 1 (by omega) (by rfl)
  have in66 : RMem ctx (-3, 6, 4) := r_mul in25 in65 (by rfl)
  have lb54 : RLB ctx (-4, 1, 4) 1 := r_shift_lb lb53 1 1 (by omega) (by rfl)
  have lb55 : RLB ctx (-3, 6, 4) 3 := r_mul_lb lb18 lb54 (by rfl)
  have in67 : RMem ctx (-2, 7, 4) := r_shift_in lb55 3 1 (by omega) (by rfl)
  have lb56 : RLB ctx (-2, 7, 4) 3 := r_shift_lb lb55 3 1 (by omega) (by rfl)
  have in68 : RMem ctx (8, 4, 0) := r_lin in2 8 4 (by omega) (by omega) (by rfl)
  have lb57 : RLB ctx (4, 2, 0) 2 := r_mul_lb lb6 lb42 (by rfl)
  have lb58 : RLB ctx (8, 4, 0) 3 := r_mul_lb lb6 lb57 (by rfl)
  have in69 : RMem ctx (4, -4, 4) := r_div lb58 3 (by omega) (by rfl)
  have in70 : RMem ctx (8, -8, 8) := r_mul in10 in69 (by rfl)
  have in71 : RMem ctx (6, 2, 0) := r_lin in2 6 2 (by omega) (by omega) (by rfl)
  have lb59 : RLB ctx (6, 2, 0) 2 := r_mul_lb lb6 lb9 (by rfl)
  have in72 : RMem ctx (4, 6, -4) := r_div lb59 2 (by omega) (by rfl)
  have in73 : RMem ctx (10, -6, 8) := r_mul in42 in72 (by rfl)
  have ub9 : RUB ctx (2, 2, 1) 5 := r_size_ub in51 5 (by decide) (by norm_num)
  have ub10 : RUB ctx (4, 5, 4) 7 := r_mul_ub ub2 ub9 (by rfl)
  have ub11 : RUB ctx (-2, 0, 3) 1 := r_div_ub ub10 lb29 6 1 (by omega) (by rfl)
  have ub12 : RUB ctx (-2, 0, 2) 0 := r_size_ub in30 0 (by decide) (by norm_num)
  have ub13 : RUB ctx (4, 6, -4) 1 := r_mul_ub ub12 ub11 (by rfl)
  have ub14 : RUB ctx (10, -6, 8) 2 := r_mul_ub ub11 ub13 (by rfl)
  have ub15 : RUB ctx (8, -8, 8) 2 := r_shift_ub in70 ub14 3 2 2 (by omega) (by rfl)
  have in74 : RMem ctx (0, -8, 8) := r_div lb12 3 (by omega) (by rfl)
  have lb60 : RLB ctx (0, -8, 8) 0 := r_lb0 in74
  have ub16 : RUB ctx (2, 1, 0) 2 := r_fac_ub1 in5 lb60 ub15 2 (by omega) (by rfl)
  have lb61 : RLB ctx (-1, 4, 0) 1 := r_fac_lb2 ub16 in63 lb56 1 (by omega) (by rfl)
  have lb62 : RLB ctx (10, 0, -2) 1 := r_mul_lb lb30 lb61 (by rfl)
  have lb63 : RLB ctx (2, -12, 16) 2 := r_mul_lb lb41 lb62 (by rfl)
  have lb64 : RLB ctx (2, -12, 18) 2 := r_shift_lb lb63 2 2 (by omega) (by rfl)
  have in75 : RMem ctx (1, 2, -1) := r_div lb4 2 (by omega) (by rfl)
  have in76 : RMem ctx (8, 6, -6) := r_mul in75 in11 (by rfl)
  have in77 : RMem ctx (-12, 0, 12) := r_mul in43 in30 (by rfl)
  have lb65 : RLB ctx (6, 0, 0) 1 := r_mul_lb lb6 lb31 (by rfl)
  have lb66 : RLB ctx (-12, 0, 12) 1 := r_mul_lb lb65 lb30 (by rfl)
  have in78 : RMem ctx (-12, 4, 12) := r_shift_in lb66 1 4 (by omega) (by rfl)
  have in79 : RMem ctx (-8, 4, 4) := r_mul in30 in11 (by rfl)
  have in80 : RMem ctx (-16, 8, 8) := r_mul in30 in69 (by rfl)
  have in81 : RMem ctx (4, 4, 2) := r_mul in10 in51 (by rfl)
  have lb67 : RLB ctx (4, 4, 2) 6 := r_mul_lb lb18 lb7 (by rfl)
  have in82 : RMem ctx (-2, -2, 4) := r_div lb67 6 (by omega) (by rfl)
  have in83 : RMem ctx (4, 2, 3) := r_mul in25 in12 (by rfl)
  have lb68 : RLB ctx (4, 2, 3) 3 := r_mul_lb lb18 lb9 (by rfl)
  have in84 : RMem ctx (-1, -2, 5) := r_div lb68 3 (by omega) (by rfl)
  have in85 : RMem ctx (-16, 8, 10) := r_mul in82 in84 (by rfl)
  have ub17 : RUB ctx (4, 4, 2) 6 := r_mul_ub ub1 ub9 (by rfl)
  have ub18 : RUB ctx (-2, -2, 4) 0 := r_div_ub ub17 lb67 6 0 (by omega) (by rfl)
  have in86 : RMem ctx (1, 2, 0) := r_lin in2 1 2 (by omega) (by omega) (by rfl)
  have in87 : RMem ctx (3, 7, 2) := r_mul in12 in86 (by rfl)
  have in88 : RMem ctx (3, 4, 1) := r_mul in1 in12 (by rfl)
  have lb69 : RLB ctx (3, 4, 1) 4 := r_mul_lb lb5 lb9 (by rfl)
  have lb70 : RLB ctx (1, 2, 0) 2 := r_fac_lb2 ub2 in86 lb69 2 (by omega) (by rfl)
  have lb71 : RLB ctx (3, 7, 2) 3 := r_mul_lb lb9 lb70 (by rfl)
  have in89 : RMem ctx (5, 4, -2) := r_div lb71 3 (by omega) (by rfl)
  have in90 : RMem ctx (10, 8, -4) := r_mul in10 in89 (by rfl)
  have ub19 : RUB ctx (0, 1, 0) 1 := r_ub_pow (ctx := ctx) 1 (by rfl)
  have ub20 : RUB ctx (3, 1, 0) 2 := r_mul_ub ub19 ub11 (by rfl)
  have lb72 : RLB ctx (2, 0, 2) 2 := r_mul_lb lb30 lb70 (by rfl)
  have in91 : RMem ctx (4, 2, -2) := r_div lb72 2 (by omega) (by rfl)
  have ub21 : RUB ctx (2, 0, 2) 3 := r_mul_ub ub1 ub2 (by rfl)
  have ub22 : RUB ctx (4, 2, -2) 1 := r_div_ub ub21 lb72 2 1 (by omega) (by rfl)
  have ub23 : RUB ctx (10, 8, -4) 3 := r_mul_ub ub20 ub22 (by rfl)
  have in92 : RMem ctx (0, 2, 0) := r_mul in2 in10 (by rfl)
  have lb73 : RLB ctx (0, 2, 0) 2 := r_mul_lb lb25 lb6 (by rfl)
  have ub24 : RUB ctx (-1, -2, 5) 1 := r_fac_ub2 lb73 in84 ub23 1 (by omega) (by rfl)
  have ub25 : RUB ctx (-16, 8, 10) 1 := r_mul_ub ub18 ub24 (by rfl)
  have ub26 : RUB ctx (-16, 8, 8) 1 := r_shift_ub in80 ub25 2 2 1 (by omega) (by rfl)
  have ub27 : RUB ctx (-8, 4, 4) 0 := r_fac_ub2 lb6 in79 ub26 0 (by omega) (by rfl)
  have ub28 : RUB ctx (-12, 4, 12) 2 := r_mul_ub ub16 ub27 (by rfl)
  have ub29 : RUB ctx (8, 6, -6) 0 := r_fac_ub2 lb73 in76 ub28 0 (by omega) (by rfl)
  have ub30 : RUB ctx (2, -12, 18) 1 := r_mul_ub ub11 ub29 (by rfl)
  exact r_contra lb64 ub30 (by omega)

/-- **Theorem H2 (`x0_ne_rho`):**
    The minimum nontrivial element `x_0` of a discrete free `+1`-closed
    multiplicative submonoid `N ⊆ ℝ_{≥ 1}` cannot equal the plastic number `ρ`
    (`ρ³ = ρ + 1`, `ρ ≈ 1.324717957`). Zero floats; exhaustive branching
    `v_ρ(2) ∈ {0, 1}` (since `1 < 2 / ρ² < ρ`). -/
theorem x0_ne_rho (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {ρ : ℝ} (hρ_gt1 : 1 < ρ) (hρ_eq : ρ ^ 3 = ρ + 1)
    (hρ_mem : ρ ∈ N) (hmin : ∀ y ∈ N, 1 < y → ρ ≤ y) : False := by
  have hρ_atom : IsAtomIn N ρ := by
    refine ⟨hρ_mem, by linarith, fun u hu v hv huv => ?_⟩
    by_contra hne; push Not at hne
    have hu_gt1 : 1 < u := lt_of_le_of_ne (hge1 u hu) (Ne.symm hne.1)
    have hv_gt1 : 1 < v := lt_of_le_of_ne (hge1 v hv) (Ne.symm hne.2)
    have hsq : ρ * ρ ≤ u * v := mul_le_mul (hmin u hu hu_gt1) (hmin v hv hv_gt1)
      (by linarith) (by linarith)
    nlinarith
  obtain ⟨iρ, hiρ⟩ := exists_idx_of_isAtom e hρ_atom
  let ctx : RhoContext N h1 hge1 hmul hplus1 e ρ iρ :=
    ⟨hρ_gt1, hρ_eq, hmin, congr_arg Subtype.val hiρ⟩
  have h2M : RMem ctx (2, 0, 0) := r_in_nat (ctx := ctx) 2 (by omega)
  by_cases hv : freeVal e iρ ⟨rhoVal ρ (2, 0, 0), h2M⟩ = 0
  · exact plastic_rho_branch0 ctx ⟨h2M, by omega⟩
  · exact plastic_rho_branch1 ctx ⟨h2M, by omega⟩

/-! ### 1C. Theorem H3–H5: Perron–Dirichlet Unit-Rank Theorem & Trinomial Classification -/

/-- **Theorem H3 (`perron_dirichlet_unit_cert_impossible`):**
    4-line ZERO-discreteness impossibility criterion:
    Let `N ⊆ ℝ_{≥ 1}` be ANY free `+1`-closed multiplicative submonoid (NO
    discreteness assumed!) and let `r > 1` be an atom of `N` (`IsAtomIn N r`).
    If there exist nonzero `A, B ∈ ℕ[X]` and `Npow, k : ℕ` such that
    `A(r) * B(r) = r^Npow` and `r^k < A(r) < r^{k+1}`, then `False`!
    Proof: by `horner_semiring_lemma`, `A(r), B(r) ∈ N`, so unique factorization
    in `N` forces `A(r) = r^m` for some `m ∈ ℕ`, contradicting `r^k < A(r) < r^{k+1}`! -/
theorem perron_dirichlet_unit_cert_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (_hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {r : ℝ} (hr_gt1 : 1 < r) (hr_atom : IsAtomIn N r)
    {A B : Polynomial ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (Npow k : ℕ)
    (hAB_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r A *
        Polynomial.eval₂ (Nat.castRingHom ℝ) r B = r ^ Npow)
    (hlo : r ^ k < Polynomial.eval₂ (Nat.castRingHom ℝ) r A)
    (hhi : Polynomial.eval₂ (Nat.castRingHom ℝ) r A < r ^ (k + 1)) : False := by
  have hAN : Polynomial.eval₂ (Nat.castRingHom ℝ) r A ∈ N :=
    horner_semiring_lemma N h1 hmul hplus1 hr_atom.1 hA
  have hBN : Polynomial.eval₂ (Nat.castRingHom ℝ) r B ∈ N :=
    horner_semiring_lemma N h1 hmul hplus1 hr_atom.1 hB
  obtain ⟨ir, hir⟩ := exists_idx_of_isAtom e hr_atom
  have hir_val : (freeAtom e ir).val = r := congr_arg Subtype.val hir
  let M := realSubmonoid N h1 hmul
  have hM : (⟨Polynomial.eval₂ (Nat.castRingHom ℝ) r A, hAN⟩ : M) *
      ⟨Polynomial.eval₂ (Nat.castRingHom ℝ) r B, hBN⟩ = freeAtom e ir ^ Npow := by
    apply Subtype.ext
    change Polynomial.eval₂ (Nat.castRingHom ℝ) r A *
        Polynomial.eval₂ (Nat.castRingHom ℝ) r B = (freeAtom e ir).val ^ Npow
    rw [hir_val, hAB_eq]
  -- Every index `j ≠ ir` has `freeVal e j A(r) = 0`, so `A(r) = r ^ m` for `m = freeVal e ir A(r)`!
  let m := freeVal e ir ⟨Polynomial.eval₂ (Nat.castRingHom ℝ) r A, hAN⟩
  have hA_eq_M : (⟨Polynomial.eval₂ (Nat.castRingHom ℝ) r A, hAN⟩ : M) = freeAtom e ir ^ m := by
    apply e.injective
    apply Equiv.injective Multiplicative.toAdd
    ext j
    by_cases hj : ir = j
    · subst hj
      change freeVal e ir ⟨Polynomial.eval₂ (Nat.castRingHom ℝ) r A, hAN⟩ =
        freeVal e ir (freeAtom e ir ^ m)
      rw [freeVal_pow, freeVal_freeAtom_self, mul_one]
    · have hvj := congr_arg (freeVal e j) hM
      rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_ne e hj, mul_zero] at hvj
      change freeVal e j ⟨Polynomial.eval₂ (Nat.castRingHom ℝ) r A, hAN⟩ =
        freeVal e j (freeAtom e ir ^ m)
      rw [freeVal_pow, freeVal_freeAtom_ne e hj, mul_zero]
      omega
  have hA_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r A = r ^ m := by
    have h := congr_arg Subtype.val hA_eq_M
    simpa [hir_val] using h
  rw [hA_eq] at hlo hhi
  have h1' : k < m := (pow_lt_pow_iff_right₀ hr_gt1).mp hlo
  have h2' : m < k + 1 := (pow_lt_pow_iff_right₀ hr_gt1).mp hhi
  omega

/-- Helper: strict monotonicity of `t ↦ t^d - t^k` for `1 ≤ k < d` and `t ≥ 1`. -/
private theorem trinomial_strictMono {d k : ℕ} (_hk : 1 ≤ k) (hdk : k < d)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a ^ d - a ^ k ≤ b ^ d - b ^ k := by
  -- Write `b^d - b^k - (a^d - a^k) = (b^k - a^k)*(b^(d-k) - 1) + a^k*(b^(d-k) - a^(d-k)) ≥ 0`!
  have h1' : a ^ k ≤ b ^ k := pow_le_pow_left₀ (by linarith) hab k
  have h2' : (1 : ℝ) ≤ b ^ (d - k) := one_le_pow₀ (by linarith)
  have h3' : a ^ (d - k) ≤ b ^ (d - k) := pow_le_pow_left₀ (by linarith) hab (d - k)
  have h4' : 0 ≤ a ^ k := pow_nonneg (by linarith) k
  have hsplit_b : b ^ d = b ^ k * b ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hdk.le]
  have hsplit_a : a ^ d = a ^ k * a ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hdk.le]
  rw [hsplit_b, hsplit_a]
  nlinarith

private theorem trinomial_bracket {d k : ℕ} (hk : 1 ≤ k) (hdk : k < d)
    {r lo hi : ℝ} (hr_gt1 : 1 < r) (hr_eq : r ^ d = r ^ k + 1)
    (_hlo1 : 1 ≤ lo) (hhi1 : 1 ≤ hi) (hlo_neg : lo ^ d < lo ^ k + 1) (hhi_pos : hi ^ k + 1 < hi ^ d) :
    lo < r ∧ r < hi := by
  constructor
  · by_contra hle; push Not at hle
    have := trinomial_strictMono hk hdk hr_gt1.le hle
    linarith
  · by_contra hge; push Not at hge
    have := trinomial_strictMono hk hdk hhi1 hge
    linarith

/-- Pure structural-recursion `List ℤ` polynomial evaluator for fast kernel-checked
    Perron–Dirichlet polynomial identity certificates (zero `native_decide`). -/
private def polyEvalList (r : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + r * polyEvalList r cs

private def polyAddList : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddList as bs

private def polyScaleList (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | b :: bs => (a * b) :: polyScaleList a bs

private def polyMulList : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => polyAddList (polyScaleList a q) (0 :: polyMulList as q)

private def polyTrimList : List ℤ → List ℤ
  | [] => []
  | a :: as =>
    match polyTrimList as with
    | [] => if a = 0 then [] else [a]
    | bs => a :: bs

private def polyMonoList : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => 0 :: polyMonoList n

private theorem polyEvalList_add (r : ℝ) : ∀ p q : List ℤ,
    polyEvalList r (polyAddList p q) = polyEvalList r p + polyEvalList r q
  | [], q => by simp [polyAddList, polyEvalList]
  | _ :: _, [] => by simp [polyAddList, polyEvalList]
  | a :: as, b :: bs => by
      simp only [polyAddList, polyEvalList, Int.cast_add, polyEvalList_add r as bs]
      ring

private theorem polyEvalList_scale (r : ℝ) (a : ℤ) : ∀ q : List ℤ,
    polyEvalList r (polyScaleList a q) = (a : ℝ) * polyEvalList r q
  | [] => by simp [polyScaleList, polyEvalList]
  | b :: bs => by
      simp only [polyScaleList, polyEvalList, Int.cast_mul, polyEvalList_scale r a bs]
      ring

private theorem polyEvalList_mul (r : ℝ) : ∀ p q : List ℤ,
    polyEvalList r (polyMulList p q) = polyEvalList r p * polyEvalList r q
  | [], _ => by simp [polyMulList, polyEvalList]
  | a :: as, q => by
      simp only [polyMulList, polyEvalList_add, polyEvalList_scale, polyEvalList,
        Int.cast_zero, zero_add, polyEvalList_mul r as q]
      ring

private theorem polyEvalList_trim (r : ℝ) : ∀ p : List ℤ,
    polyEvalList r (polyTrimList p) = polyEvalList r p
  | [] => rfl
  | a :: as => by
      have ih := polyEvalList_trim r as
      simp only [polyTrimList]
      cases h : polyTrimList as with
      | nil =>
        rw [h] at ih
        have has0 : polyEvalList r as = 0 := by simpa [polyEvalList] using ih.symm
        by_cases ha : a = 0
        · simp [ha, polyEvalList, has0]
        · simp [ha, polyEvalList, has0]
      | cons b bs =>
        rw [h] at ih
        change (a : ℝ) + r * polyEvalList r (b :: bs) = (a : ℝ) + r * polyEvalList r as
        rw [ih]

private theorem polyEvalList_mono (r : ℝ) : ∀ n : ℕ,
    polyEvalList r (polyMonoList n) = r ^ n
  | 0 => by simp [polyMonoList, polyEvalList]
  | n + 1 => by
      simp only [polyMonoList, polyEvalList, Int.cast_zero, zero_add, polyEvalList_mono r n]
      ring

private theorem polyEvalList_eq_pow_of_cert {r : ℝ} (A B Q G : List ℤ) (N : ℕ)
    (hcert : polyTrimList (polyMulList A B) =
      polyTrimList (polyAddList (polyMulList Q G) (polyMonoList N)))
    (hG : polyEvalList r G = 0) :
    polyEvalList r A * polyEvalList r B = r ^ N := by
  have h1 := congr_arg (polyEvalList r) hcert
  rw [polyEvalList_trim, polyEvalList_trim, polyEvalList_mul, polyEvalList_add,
    polyEvalList_mul, polyEvalList_mono, hG, mul_zero, zero_add] at h1
  exact h1

/-- **Theorem H4 (`primitive_trinomial_deg4_to_7_impossible`):**
    ZERO-discreteness elimination of ALL 13 unit-rank `≥ 2` primitive trinomial units
    `x^d = x^k + 1` (`gcd(d, k) = 1`, `(d, k) ≠ (5, 4)`) of degrees `4 ≤ d ≤ 7`:
    in ANY free `+1`-closed multiplicative submonoid `N ⊆ ℝ_{≥ 1}`, the unique
    real root `r > 1` of any of these 13 trinomials CANNOT be an atom of `N`.
    (The sole remaining `(5, 4)` case factors as `(X^2 - X + 1)(X^3 - X - 1)` with
    unit-rank-1 root `ρ`, eliminated by `x0_ne_rho`.) -/
theorem primitive_trinomial_deg4_to_7_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)) :
    (∀ r : ℝ, 1 < r → r ^ 4 = r + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 4 = r ^ 3 + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 5 = r + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 5 = r ^ 2 + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 5 = r ^ 3 + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 6 = r + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 6 = r ^ 5 + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 7 = r + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 7 = r ^ 2 + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 7 = r ^ 3 + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 7 = r ^ 4 + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 7 = r ^ 5 + 1 → ¬ IsAtomIn N r) ∧
    (∀ r : ℝ, 1 < r → r ^ 7 = r ^ 6 + 1 → ¬ IsAtomIn N r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. x^4 = x + 1: A = 1 + x^2, B = 1 + x^2 + 4*x^3, N = 16, k = 4
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 4) (k := 1) (by omega) (by omega) hr1
      (by simpa using hreq) (lo := 12207 / 10000) (hi := 12208 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X ^ 2
    let B : Polynomial ℕ := Polynomial.C 1 + Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X ^ 3
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 16 4 ?_ ?_ ?_
    · simp [A, B]
      linear_combination (-1 + r - 3 * r ^ 2 - r ^ 3 - r ^ 4 - 2 * r ^ 5 - r ^ 6 - r ^ 8 - r ^ 9 - r ^ 12) * hreq
    · simp [A]
      have h1' : r ^ 4 < ((12208 : ℝ) / 10000) ^ 4 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h2' : ((12207 : ℝ) / 10000) ^ 2 < r ^ 2 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' h2' ⊢; linarith
    · simp [A]
      have h1' : ((12207 : ℝ) / 10000) ^ 5 < r ^ 5 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h2' : r ^ 2 < ((12208 : ℝ) / 10000) ^ 2 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' h2' ⊢; linarith
  · -- 2. x^4 = x^3 + 1: A = 1 + x, B = 1 + x^2, N = 6, k = 2
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 4) (k := 3) (by omega) (by omega) hr1 hreq
      (lo := 13802 / 10000) (hi := 13803 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X
    let B : Polynomial ℕ := Polynomial.C 1 + Polynomial.X ^ 2
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 6 2 ?_ ?_ ?_
    · simp [A, B]
      linear_combination (-1 - r - r ^ 2) * hreq
    · simp [A]
      have h1' : r ^ 2 < ((13803 : ℝ) / 10000) ^ 2 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' ⊢; linarith
    · simp [A]
      have h1' : ((13802 : ℝ) / 10000) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' ⊢; linarith
  · -- 3. x^5 = x + 1: A = 1 + x^2, B = 27 + 20x + x^2 + 44x^3 + 64x^4, N = 41, k = 5
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 5) (k := 1) (by omega) (by omega) hr1
      (by simpa using hreq) (lo := 11673 / 10000) (hi := 11674 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X ^ 2
    let B : Polynomial ℕ := Polynomial.C 27 + Polynomial.C 20 * Polynomial.X + Polynomial.X ^ 2 +
      Polynomial.C 44 * Polynomial.X ^ 3 + Polynomial.C 64 * Polynomial.X ^ 4
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 41 5 ?_ ?_ ?_
    · simp [A, B]
      linear_combination (-27 + 7 * r - 35 * r ^ 2 - 29 * r ^ 3 - 36 * r ^ 4 - 35 * r ^ 5 - 22 * r ^ 6 - 13 * r ^ 7 - 16 * r ^ 8 - 20 * r ^ 9 - 15 * r ^ 10 - 7 * r ^ 11 - 6 * r ^ 12 - 10 * r ^ 13 - 10 * r ^ 14 - 5 * r ^ 15 - 2 * r ^ 16 - 4 * r ^ 17 - 6 * r ^ 18 - 4 * r ^ 19 - r ^ 20 - r ^ 21 - 3 * r ^ 22 - 3 * r ^ 23 - r ^ 24 - r ^ 26 - 2 * r ^ 27 - r ^ 28 - r ^ 31 - r ^ 32 - r ^ 36) * hreq
    · simp [A]
      have h1' : r ^ 5 < ((11674 : ℝ) / 10000) ^ 5 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h2' : ((11673 : ℝ) / 10000) ^ 2 < r ^ 2 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' h2' ⊢; linarith
    · simp [A]
      have h1' : ((11673 : ℝ) / 10000) ^ 6 < r ^ 6 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h2' : r ^ 2 < ((11674 : ℝ) / 10000) ^ 2 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' h2' ⊢; linarith
  · -- 4. x^5 = x^2 + 1: A = x^2 + x^3 + x^4, B = 12 + 23x + 11x^2 + 37x^3 + 9x^4, N = 37, k = 9
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 5) (k := 2) (by omega) (by omega) hr1 hreq
      (lo := 11938 / 10000) (hi := 11939 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4
    let B : Polynomial ℕ := Polynomial.C 12 + Polynomial.C 23 * Polynomial.X +
      Polynomial.C 11 * Polynomial.X ^ 2 + Polynomial.C 37 * Polynomial.X ^ 3 +
      Polynomial.C 9 * Polynomial.X ^ 4
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 2) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 37 9 ?_ ?_ ?_
    · simp [A, B]
      linear_combination (-12 * r ^ 2 - 35 * r ^ 3 - 34 * r ^ 4 - 36 * r ^ 5 - 23 * r ^ 6 - 22 * r ^ 7 - 21 * r ^ 8 - 12 * r ^ 9 - 15 * r ^ 10 - 11 * r ^ 11 - 7 * r ^ 12 - 10 * r ^ 13 - 5 * r ^ 14 - 5 * r ^ 15 - 6 * r ^ 16 - 2 * r ^ 17 - 4 * r ^ 18 - 3 * r ^ 19 - r ^ 20 - 3 * r ^ 21 - r ^ 22 - r ^ 23 - 2 * r ^ 24 - r ^ 26 - r ^ 27 - r ^ 29 - r ^ 32) * hreq
    · simp [A]
      have h1' : r ^ 9 < ((11939 : ℝ) / 10000) ^ 9 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h2' : ((11938 : ℝ) / 10000) ^ 2 < r ^ 2 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h3' : ((11938 : ℝ) / 10000) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h4' : ((11938 : ℝ) / 10000) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' h2' h3' h4' ⊢; linarith
    · simp [A]
      have h1' : ((11938 : ℝ) / 10000) ^ 10 < r ^ 10 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h2' : r ^ 2 < ((11939 : ℝ) / 10000) ^ 2 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h3' : r ^ 3 < ((11939 : ℝ) / 10000) ^ 3 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h4' : r ^ 4 < ((11939 : ℝ) / 10000) ^ 4 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' h2' h3' h4' ⊢; linarith
  · -- 5. x^5 = x^3 + 1: A = 1 + x, B = 1 + 2x^2 + 2x^4, N = 14, k = 3
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 5) (k := 3) (by omega) (by omega) hr1 hreq
      (lo := 12365 / 10000) (hi := 12366 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X
    let B : Polynomial ℕ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C 2 * Polynomial.X ^ 4
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 14 3 ?_ ?_ ?_
    · simp [A, B]
      linear_combination (-1 - r - 2 * r ^ 2 - r ^ 3 - r ^ 4 - r ^ 5 - r ^ 7 - r ^ 9) * hreq
    · simp [A]
      have h1' : r ^ 3 < ((12366 : ℝ) / 10000) ^ 3 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' ⊢; linarith
    · simp [A]
      have h1' : ((12365 : ℝ) / 10000) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' ⊢; linarith
  · -- 6. x^6 = x + 1: A = x^2 + x^3 + x^4, B = 1 + x^2 + 6x^3 + 8x^4 + 6x^5, N = 40, k = 11
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 6) (k := 1) (by omega) (by omega) hr1
      (by simpa using hreq) (lo := 11347 / 10000) (hi := 11348 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4
    let B : Polynomial ℕ := Polynomial.C 1 + Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X ^ 3 +
      Polynomial.C 8 * Polynomial.X ^ 4 + Polynomial.C 6 * Polynomial.X ^ 5
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 2) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 40 11 ?_ ?_ ?_
    · simp [A, B]
      linear_combination (-r ^ 2 - 2 * r ^ 4 - 5 * r ^ 5 - 10 * r ^ 6 - 10 * r ^ 7 - 5 * r ^ 8 - r ^ 9 - r ^ 10 - 4 * r ^ 11 - 6 * r ^ 12 - 4 * r ^ 13 - r ^ 14 - r ^ 16 - 3 * r ^ 17 - 3 * r ^ 18 - r ^ 19 - r ^ 22 - 2 * r ^ 23 - r ^ 24 - r ^ 28 - r ^ 29 - r ^ 34) * hreq
    · simp [A]
      have h1' : r ^ 11 < ((11348 : ℝ) / 10000) ^ 11 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h2' : ((11347 : ℝ) / 10000) ^ 2 < r ^ 2 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h3' : ((11347 : ℝ) / 10000) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h4' : ((11347 : ℝ) / 10000) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' h2' h3' h4' ⊢; linarith
    · simp [A]
      have h1' : ((11347 : ℝ) / 10000) ^ 12 < r ^ 12 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h2' : r ^ 2 < ((11348 : ℝ) / 10000) ^ 2 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h3' : r ^ 3 < ((11348 : ℝ) / 10000) ^ 3 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h4' : r ^ 4 < ((11348 : ℝ) / 10000) ^ 4 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' h2' h3' h4' ⊢; linarith
  · -- 7. x^6 = x^5 + 1: A = 1 + x, B = 1 + x^2 + x^4, N = 10, k = 3
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 6) (k := 5) (by omega) (by omega) hr1 hreq
      (lo := 12851 / 10000) (hi := 12852 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X
    let B : Polynomial ℕ := Polynomial.C 1 + Polynomial.X ^ 2 + Polynomial.X ^ 4
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 10 3 ?_ ?_ ?_
    · simp [A, B]
      linear_combination (-1 - r - r ^ 2 - r ^ 3 - r ^ 4) * hreq
    · simp [A]
      have h1' : r ^ 3 < ((12852 : ℝ) / 10000) ^ 3 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' ⊢; linarith
    · simp [A]
      have h1' : ((12851 : ℝ) / 10000) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' ⊢; linarith
  · -- 8. x^7 = x + 1: A = x^3 + x^4 + x^5, B = 1 + 5x^3 + 5x^4, N = 40, k = 14
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 7) (k := 1) (by omega) (by omega) hr1
      (by simpa using hreq) (lo := 11127 / 10000) (hi := 11128 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5
    let B : Polynomial ℕ := Polynomial.C 1 + Polynomial.C 5 * Polynomial.X ^ 3 +
      Polynomial.C 5 * Polynomial.X ^ 4
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 3) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 40 14 ?_ ?_ ?_
    · simp [A, B]
      linear_combination (-r ^ 3 - r ^ 5 - 4 * r ^ 6 - 6 * r ^ 7 - 4 * r ^ 8 - r ^ 9 - r ^ 12 - 3 * r ^ 13 - 3 * r ^ 14 - r ^ 15 - r ^ 19 - 2 * r ^ 20 - r ^ 21 - r ^ 26 - r ^ 27 - r ^ 33) * hreq
    · simp [A]
      have h1' : r ^ 14 < ((11128 : ℝ) / 10000) ^ 14 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h2' : ((11127 : ℝ) / 10000) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h3' : ((11127 : ℝ) / 10000) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h4' : ((11127 : ℝ) / 10000) ^ 5 < r ^ 5 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' h2' h3' h4' ⊢; linarith
    · simp [A]
      have h1' : ((11127 : ℝ) / 10000) ^ 15 < r ^ 15 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h2' : r ^ 3 < ((11128 : ℝ) / 10000) ^ 3 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h3' : r ^ 4 < ((11128 : ℝ) / 10000) ^ 4 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h4' : r ^ 5 < ((11128 : ℝ) / 10000) ^ 5 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' h2' h3' h4' ⊢; linarith
  · -- 9. x^7 = x^2 + 1: A = 1 + x, B = 337 + 962x + 259x^2 + 1811x^3 + 11x^4 + 1210x^5 + 521x^6, N = 83, k = 6
    -- Note X^7 - X^2 - 1 = (X^2 - X + 1)(X^5 + X^4 - X^2 - X - 1), and r^2 - r + 1 > 0 for r > 1.
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 7) (k := 2) (by omega) (by omega) hr1 hreq
      (lo := 11237 / 10000) (hi := 11238 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X
    let B : Polynomial ℕ := Polynomial.C 337 + Polynomial.C 962 * Polynomial.X +
      Polynomial.C 259 * Polynomial.X ^ 2 + Polynomial.C 1811 * Polynomial.X ^ 3 +
      Polynomial.C 11 * Polynomial.X ^ 4 + Polynomial.C 1210 * Polynomial.X ^ 5 +
      Polynomial.C 521 * Polynomial.X ^ 6
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 83 6 ?_ ?_ ?_
    · have hfac : (r ^ 2 - r + 1) * (r ^ 5 + r ^ 4 - r ^ 2 - r - 1) = 0 := by
        linear_combination hreq
      have hpos : 0 < r ^ 2 - r + 1 := by nlinarith
      have hg : r ^ 5 + r ^ 4 - r ^ 2 - r - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hpos.ne'
      have hG : polyEvalList r [-1, -1, -1, 0, 1, 1] = 0 := by
        simp only [polyEvalList]; push_cast; linarith
      have hcert := polyEvalList_eq_pow_of_cert (r := r)
        [1, 1] [337, 962, 259, 1811, 11, 1210, 521]
        [-337, -962, 78, -1186, -1051, -283, -1281, -65, -891, -378, -295, -673, 12, -608,
         -77, -283, -301, -12, -372, 24, -236, -101, -47, -200, 35, -172, -11, -64, -90, 17,
         -110, 18, -62, -29, -2, -61, 19, -49, -1, -13, -28, 11, -33, 8, -16, -9, 3, -19, 8,
         -14, 0, -2, -9, 5, -10, 3, -4, -3, 2, -6, 3, -4, 0, 0, -3, 2, -3, 1, -1, -1, 1, -2,
         1, -1, 0, 0, -1, 1, -1]
        [-1, -1, -1, 0, 1, 1] 83 (by decide) hG
      have hA_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r A = polyEvalList r [1, 1] := by
        simp [A, polyEvalList]
      have hB_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r B =
          polyEvalList r [337, 962, 259, 1811, 11, 1210, 521] := by
        simp [B, polyEvalList]; ring
      rw [hA_eq, hB_eq]; exact hcert
    · simp [A]
      have h1' : r ^ 6 < ((11238 : ℝ) / 10000) ^ 6 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' ⊢; linarith
    · simp [A]
      have h1' : ((11237 : ℝ) / 10000) ^ 7 < r ^ 7 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' ⊢; linarith
  · -- 10. x^7 = x^3 + 1: A = 1 + x, B = 1 + 4x + 2x^2 + 6x^4 + 4x^5, N = 31, k = 5
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 7) (k := 3) (by omega) (by omega) hr1 hreq
      (lo := 11381 / 10000) (hi := 11382 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X
    let B : Polynomial ℕ := Polynomial.C 1 + Polynomial.C 4 * Polynomial.X +
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X ^ 4 +
      Polynomial.C 4 * Polynomial.X ^ 5
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 31 5 ?_ ?_ ?_
    · have hG : polyEvalList r [-1, 0, 0, -1, 0, 0, 0, 1] = 0 := by
        simp only [polyEvalList]; push_cast; linarith
      have hcert := polyEvalList_eq_pow_of_cert (r := r)
        [1, 1] [1, 4, 2, 0, 6, 4]
        [-1, -5, -6, -1, -1, -4, -3, 0, -1, -3, -1, 0, -1, -2, 0, 0, -1, -1, 0, 0, -1, 0, 0, 0, -1]
        [-1, 0, 0, -1, 0, 0, 0, 1] 31 (by decide) hG
      have hA_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r A = polyEvalList r [1, 1] := by
        simp [A, polyEvalList]
      have hB_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r B =
          polyEvalList r [1, 4, 2, 0, 6, 4] := by
        simp [B, polyEvalList]; ring
      rw [hA_eq, hB_eq]; exact hcert
    · simp [A]
      have h1' : r ^ 5 < ((11382 : ℝ) / 10000) ^ 5 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' ⊢; linarith
    · simp [A]
      have h1' : ((11381 : ℝ) / 10000) ^ 6 < r ^ 6 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' ⊢; linarith
  · -- 11. x^7 = x^4 + 1: A = 1 + x + x^2, B = 8 + 48x + 148x^2 + 28x^3 + 5x^4 + 145x^5 + 193x^6, N = 56, k = 8
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 7) (k := 4) (by omega) (by omega) hr1 hreq
      (lo := 11585 / 10000) (hi := 11586 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X + Polynomial.X ^ 2
    let B : Polynomial ℕ := Polynomial.C 8 + Polynomial.C 48 * Polynomial.X +
      Polynomial.C 148 * Polynomial.X ^ 2 + Polynomial.C 28 * Polynomial.X ^ 3 +
      Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C 145 * Polynomial.X ^ 5 +
      Polynomial.C 193 * Polynomial.X ^ 6
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 56 8 ?_ ?_ ?_
    · have hG : polyEvalList r [-1, 0, 0, 0, -1, 0, 0, 1] = 0 := by
        simp only [polyEvalList]; push_cast; linarith
      have hcert := polyEvalList_eq_pow_of_cert (r := r)
        [1, 1, 1] [8, 48, 148, 28, 5, 145, 193]
        [-8, -56, -204, -224, -173, -122, -139, -122, -76, -82, -85, -51, -46, -57, -37, -25,
         -36, -28, -14, -21, -21, -9, -11, -15, -7, -5, -10, -6, -2, -6, -5, -1, -3, -4, -1,
         -1, -3, -1, 0, -2, -1, 0, -1, -1, 0, 0, -1, 0, 0, -1]
        [-1, 0, 0, 0, -1, 0, 0, 1] 56 (by decide) hG
      have hA_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r A = polyEvalList r [1, 1, 1] := by
        simp [A, polyEvalList]; ring
      have hB_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r B =
          polyEvalList r [8, 48, 148, 28, 5, 145, 193] := by
        simp [B, polyEvalList]; ring
      rw [hA_eq, hB_eq]; exact hcert
    · simp [A]
      have h1' : r ^ 8 < ((11586 : ℝ) / 10000) ^ 8 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h2' : ((11585 : ℝ) / 10000) ^ 2 < r ^ 2 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' h2' ⊢; linarith
    · simp [A]
      have h1' : ((11585 : ℝ) / 10000) ^ 9 < r ^ 9 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h2' : r ^ 2 < ((11586 : ℝ) / 10000) ^ 2 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' h2' ⊢; linarith
  · -- 12. x^7 = x^5 + 1: A = 1 + x, B = 4 + 9x + 7x^2 + 2x^3 + 9x^4 + 2x^5 + 18x^6, N = 31, k = 4
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 7) (k := 5) (by omega) (by omega) hr1 hreq
      (lo := 11907 / 10000) (hi := 11908 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X
    let B : Polynomial ℕ := Polynomial.C 4 + Polynomial.C 9 * Polynomial.X +
      Polynomial.C 7 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X ^ 3 +
      Polynomial.C 9 * Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 5 +
      Polynomial.C 18 * Polynomial.X ^ 6
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 31 4 ?_ ?_ ?_
    · have hG : polyEvalList r [-1, 0, 0, 0, 0, -1, 0, 1] = 0 := by
        simp only [polyEvalList]; push_cast; linarith
      have hcert := polyEvalList_eq_pow_of_cert (r := r)
        [1, 1] [4, 9, 7, 2, 9, 2, 18]
        [-4, -13, -16, -9, -11, -7, -7, -6, -4, -5, -2, -4, -1, -3, -1, -2, -1, -1, -1, 0,
         -1, 0, -1, 0, -1]
        [-1, 0, 0, 0, 0, -1, 0, 1] 31 (by decide) hG
      have hA_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r A = polyEvalList r [1, 1] := by
        simp [A, polyEvalList]
      have hB_eq : Polynomial.eval₂ (Nat.castRingHom ℝ) r B =
          polyEvalList r [4, 9, 7, 2, 9, 2, 18] := by
        simp [B, polyEvalList]; ring
      rw [hA_eq, hB_eq]; exact hcert
    · simp [A]
      have h1' : r ^ 4 < ((11908 : ℝ) / 10000) ^ 4 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' ⊢; linarith
    · simp [A]
      have h1' : ((11907 : ℝ) / 10000) ^ 5 < r ^ 5 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' ⊢; linarith
  · -- 13. x^7 = x^6 + 1: A = 1 + x^2, B = 1 + x + x^4, N = 11, k = 4
    intro r hr1 hreq hatom
    have ⟨hL, hU⟩ := trinomial_bracket (d := 7) (k := 6) (by omega) (by omega) hr1 hreq
      (lo := 12554 / 10000) (hi := 12555 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let A : Polynomial ℕ := Polynomial.C 1 + Polynomial.X ^ 2
    let B : Polynomial ℕ := Polynomial.C 1 + Polynomial.X + Polynomial.X ^ 4
    have hA : A ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [A] at this
    have hB : B ≠ 0 := by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [B] at this
    refine perron_dirichlet_unit_cert_impossible N h1 hge1 hmul hplus1 e hr1 hatom hA hB 11 4 ?_ ?_ ?_
    · simp [A, B]
      linear_combination (-1 - r - r ^ 2 - r ^ 3 - r ^ 4) * hreq
    · simp [A]
      have h1' : r ^ 4 < ((12555 : ℝ) / 10000) ^ 4 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      have h2' : ((12554 : ℝ) / 10000) ^ 2 < r ^ 2 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      norm_num at h1' h2' ⊢; linarith
    · simp [A]
      have h1' : ((12554 : ℝ) / 10000) ^ 5 < r ^ 5 := pow_lt_pow_left₀ hL (by norm_num) (by omega)
      have h2' : r ^ 2 < ((12555 : ℝ) / 10000) ^ 2 := pow_lt_pow_left₀ hU (by linarith) (by omega)
      norm_num at h1' h2' ⊢; linarith

/-- **Theorem H5a (`trinomial_perron_property`):**
    For EVERY `d ≥ 2`, `1 ≤ k < d` with `Nat.Coprime d k`, the real root `r > 1`
    of `x^d = x^k + 1` is a strict Perron number: every other complex root
    `z ≠ r` of `z^d = z^k + 1` satisfies `‖z‖ < r`. -/
theorem trinomial_perron_property {d k : ℕ} (hk : 1 ≤ k) (hdk : k < d) (hcop : Nat.Coprime d k)
    {r : ℝ} (hr_gt1 : 1 < r) (hr_eq : r ^ d = r ^ k + 1)
    {z : ℂ} (hz_eq : z ^ d = z ^ k + 1) (hz_ne : z ≠ (r : ℂ)) :
    ‖z‖ < r := by
  have htri : ‖z‖ ^ d ≤ ‖z‖ ^ k + 1 := by
    calc ‖z‖ ^ d = ‖z ^ d‖ := (norm_pow z d).symm
      _ = ‖z ^ k + 1‖ := by rw [hz_eq]
      _ ≤ ‖z ^ k‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ ^ k + 1 := by rw [norm_pow, norm_one]
  -- If `‖z‖ > r`, monotonicity of `t ↦ t^d - t^k` on `[1, ∞)` contradicts `htri`!
  have hle : ‖z‖ ≤ r := by
    by_contra hgt; push Not at hgt
    have h1' : r ^ d - r ^ k < ‖z‖ ^ d - ‖z‖ ^ k := by
      have h_a : r ^ k < ‖z‖ ^ k := pow_lt_pow_left₀ hgt (by linarith) (by omega)
      have h_b : (1 : ℝ) < ‖z‖ ^ (d - k) := one_lt_pow₀ (by linarith) (by omega)
      have h_c : r ^ (d - k) < ‖z‖ ^ (d - k) := pow_lt_pow_left₀ hgt (by linarith) (by omega)
      have h_d : 0 < r ^ k := pow_pos (by linarith) k
      have hsb : ‖z‖ ^ d = ‖z‖ ^ k * ‖z‖ ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hdk.le]
      have hsa : r ^ d = r ^ k * r ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hdk.le]
      rw [hsb, hsa]; nlinarith
    linarith
  refine lt_of_le_of_ne hle ?_
  intro heq
  -- Equality `‖z‖ = r` forces `‖z^k + 1‖ = ‖z^k‖ + 1`, hence `z^k` is a positive real (`r^k`) and `z^d = r^d`!
  have hnorm_sum : ‖z ^ k + 1‖ = ‖z ^ k‖ + 1 := by
    rw [← hz_eq, norm_pow, norm_pow, heq, hr_eq]
  -- `‖w + 1‖ = ‖w‖ + 1` in `ℂ` implies `w.im = 0` and `0 ≤ w.re`!
  have hzk_real : z ^ k = ((r ^ k : ℝ) : ℂ) := by
    set w : ℂ := z ^ k
    have hw_norm : ‖w‖ = r ^ k := by rw [norm_pow, heq]
    have hsq : Complex.normSq (w + 1) = (‖w‖ + 1) ^ 2 := by
      rw [← Complex.sq_norm, hnorm_sum]
    have hsq_exp : Complex.normSq (w + 1) = w.re ^ 2 + w.im ^ 2 + 2 * w.re + 1 := by
      simp [Complex.normSq_apply]; ring
    have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm]; simp [Complex.normSq_apply]; ring
    have hre_eq : w.re = ‖w‖ := by nlinarith
    have him_eq : w.im = 0 := by nlinarith [sq_nonneg w.im]
    apply Complex.ext
    · rw [hre_eq, hw_norm, Complex.ofReal_re]
    · rw [him_eq, Complex.ofReal_im]
  have hzd_real : z ^ d = ((r ^ d : ℝ) : ℂ) := by
    rw [hz_eq, hzk_real]; push_cast [hr_eq]; rfl
  -- Now set `u := z / r` (on unit circle): `u^d = 1` and `u^k = 1`, so since `gcd(d, k) = 1`, `u = 1`, i.e. `z = r`!
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by linarith)
  set u : ℂ := z / (r : ℂ)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hz0 : z = 0 := (div_eq_zero_iff.mp hu0).resolve_right hr_ne
    rw [hz0, norm_zero] at heq; linarith
  have hud : u ^ d = 1 := by
    dsimp [u]; rw [div_pow, hzd_real, ← Complex.ofReal_pow, div_self (by exact_mod_cast (pow_pos (by linarith : 0 < r) d).ne')]
  have huk : u ^ k = 1 := by
    dsimp [u]; rw [div_pow, hzk_real, ← Complex.ofReal_pow, div_self (by exact_mod_cast (pow_pos (by linarith : 0 < r) k).ne')]
  -- Bézout `d * a + k * b = 1` in `ℤ`: `u = (u^d)^a * (u^k)^b = 1`!
  have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d k + (k : ℤ) * Nat.gcdB d k := by
    have := Nat.gcd_eq_gcd_ab d k
    rw [hcop.gcd_eq_one] at this
    exact_mod_cast this
  have hu1 : u = 1 := by
    calc u = u ^ (1 : ℤ) := (zpow_one u).symm
      _ = u ^ ((d : ℤ) * Nat.gcdA d k + (k : ℤ) * Nat.gcdB d k) := by rw [← hbez]
      _ = (u ^ (d : ℤ)) ^ Nat.gcdA d k * (u ^ (k : ℤ)) ^ Nat.gcdB d k := by
          rw [zpow_add₀ hu_ne, zpow_mul, zpow_mul]
      _ = (u ^ d) ^ Nat.gcdA d k * (u ^ k) ^ Nat.gcdB d k := by simp
      _ = 1 := by rw [hud, huk, one_zpow, one_zpow, mul_one]
  exact hz_ne ((div_eq_one_iff_eq hr_ne).mp hu1)

/-- **Theorem H5b (`trinomial_cyclotomic_classification`):**
    For `1 ≤ k < d` with `Nat.Coprime d k` and any unit-modulus `ζ : ℂ` (`‖ζ‖ = 1`),
    `ζ^d = ζ^k + 1` holds IF AND ONLY IF `ζ² - ζ + 1 = 0` (primitive 6th root of
    unity) AND `(d % 6 = 1 ∧ k % 6 = 2) ∨ (d % 6 = 5 ∧ k % 6 = 4)`. -/
theorem trinomial_cyclotomic_classification {d k : ℕ} (_hk : 1 ≤ k) (_hdk : k < d)
    (hcop : Nat.Coprime d k) {ζ : ℂ} (hζ_norm : ‖ζ‖ = 1) :
    ζ ^ d = ζ ^ k + 1 ↔
      (ζ ^ 2 - ζ + 1 = 0 ∧ ((d % 6 = 1 ∧ k % 6 = 2) ∨ (d % 6 = 5 ∧ k % 6 = 4))) := by
  have hζ_ne : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hpow6 : ∀ (w : ℂ), w ^ 2 - w + 1 = 0 → w ^ 6 = 1 := by
    intro w hw; linear_combination (w ^ 4 + w ^ 3 - w - 1) * hw
  have hpow_mod6 : ∀ (w : ℂ), w ^ 6 = 1 → ∀ n : ℕ, w ^ n = w ^ (n % 6) := by
    intro w hw6 n
    conv_lhs => rw [← Nat.div_add_mod n 6]
    rw [pow_add, pow_mul, hw6, one_pow, one_mul]
  constructor
  · intro heq
    -- Set `w := ζ^k`: `‖w‖ = 1` and `‖w + 1‖ = ‖ζ^d‖ = 1`, so `w.re = -1/2` and `w² + w + 1 = 0`!
    set w : ℂ := ζ ^ k
    have hw1 : ‖w‖ = 1 := by rw [norm_pow, hζ_norm, one_pow]
    have hwp1 : ‖w + 1‖ = 1 := by rw [← heq, norm_pow, hζ_norm, one_pow]
    have hns1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := congr_arg (fun t => t ^ 2) hw1
      rw [Complex.sq_norm] at this; simp [Complex.normSq_apply] at this; linarith
    have hns2 : (w.re + 1) ^ 2 + w.im ^ 2 = 1 := by
      have := congr_arg (fun t => t ^ 2) hwp1
      rw [Complex.sq_norm] at this; simp [Complex.normSq_apply] at this; linarith
    have hw_re : w.re = -(1 : ℝ) / 2 := by linarith
    have hw_im2 : w.im ^ 2 = 3 / 4 := by nlinarith
    have hw_cyc : w ^ 2 + w + 1 = 0 := by
      apply Complex.ext
      · simp [sq, Complex.mul_re, hw_re]; linarith
      · simp [sq, Complex.mul_im, hw_re]; ring
    have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw_cyc
    have hzd6 : (ζ ^ d) ^ 6 = 1 := by
      -- `ζ^d = w + 1 = -w²`, so `(ζ^d)^6 = (-w²)^6 = w^12 = (w^3)^4 = 1`!
      have hzd_eq : ζ ^ d = -w ^ 2 := by linear_combination heq + hw_cyc
      rw [hzd_eq]; calc (-w ^ 2) ^ 6 = (w ^ 3) ^ 4 := by ring
        _ = 1 := by rw [hw3, one_pow]
    have hzk6 : (ζ ^ k) ^ 6 = 1 := by
      calc (ζ ^ k) ^ 6 = (w ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hw3, one_pow]
    -- Bézout `d * a + k * b = 1` gives `ζ^6 = 1`!
    have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d k + (k : ℤ) * Nat.gcdB d k := by
      have := Nat.gcd_eq_gcd_ab d k; rw [hcop.gcd_eq_one] at this; exact_mod_cast this
    have hζ6 : ζ ^ 6 = 1 := by
      have h6ne : ζ ^ 6 ≠ 0 := pow_ne_zero 6 hζ_ne
      calc ζ ^ 6 = (ζ ^ 6) ^ (1 : ℤ) := (zpow_one _).symm
        _ = (ζ ^ 6) ^ ((d : ℤ) * Nat.gcdA d k + (k : ℤ) * Nat.gcdB d k) := by rw [← hbez]
        _ = ((ζ ^ 6) ^ (d : ℤ)) ^ Nat.gcdA d k * ((ζ ^ 6) ^ (k : ℤ)) ^ Nat.gcdB d k := by
            rw [zpow_add₀ h6ne, zpow_mul, zpow_mul]
        _ = ((ζ ^ d) ^ 6) ^ Nat.gcdA d k * ((ζ ^ k) ^ 6) ^ Nat.gcdB d k := by
            simp [← pow_mul, mul_comm]
        _ = 1 := by rw [hzd6, hzk6, one_zpow, one_zpow, mul_one]
    -- Since `(ζ^d)^3 = (-w^2)^3 = -1`, we have `ζ^3 ≠ 1`, so `ζ^3 = -1`!
    have hzd3 : (ζ ^ d) ^ 3 = -1 := by
      have hzd_eq : ζ ^ d = -w ^ 2 := by linear_combination heq + hw_cyc
      rw [hzd_eq]; calc (-w ^ 2) ^ 3 = -(w ^ 3) ^ 2 := by ring
        _ = -1 := by rw [hw3]; ring
    have hζ3_ne1 : ζ ^ 3 ≠ 1 := by
      intro h3
      have : (ζ ^ d) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
      rw [this] at hzd3; norm_num at hzd3
    have hζ3 : ζ ^ 3 = -1 := by
      have hfac : (ζ ^ 3 - 1) * (ζ ^ 3 + 1) = 0 := by linear_combination hζ6
      rcases mul_eq_zero.mp hfac with h1' | h2'
      · exact absurd (sub_eq_zero.mp h1') hζ3_ne1
      · linear_combination h2'
    -- Also `ζ ≠ -1` (else `ζ^k ∈ {±1}`, contradicting `w.re = -1/2`!)
    have hζ_ne_m1 : ζ ≠ -1 := by
      intro hm1
      have hw_im0 : w.im = 0 := by
        have h1' : w = (-1 : ℂ) ^ k := by simp [w, hm1]
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm] at h1'; simp [← two_mul, pow_mul] at h1'; simp [h1']
        · rw [hm] at h1'; simp [pow_succ, pow_mul] at h1'; simp [h1']
      rw [hw_im0] at hw_im2; norm_num at hw_im2
    have hζ_cyc : ζ ^ 2 - ζ + 1 = 0 := by
      have hfac : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination hζ3
      rcases mul_eq_zero.mp hfac with h1' | h2'
      · exact absurd (by linear_combination h1') hζ_ne_m1
      · exact h2'
    refine ⟨hζ_cyc, ?_⟩
    -- Now check `(d % 6, k % 6)` against `ζ^(d % 6) = ζ^(k % 6) + 1`!
    have hmod_eq : ζ ^ (d % 6) = ζ ^ (k % 6) + 1 := by
      rw [← hpow_mod6 ζ hζ6 d, ← hpow_mod6 ζ hζ6 k]; exact heq
    have hd_lt : d % 6 < 6 := Nat.mod_lt d (by omega)
    have hk_lt : k % 6 < 6 := Nat.mod_lt k (by omega)
    -- From `ζ^2 - ζ + 1 = 0`: `ζ.im ≠ 0` and `ζ.re = 1/2`!
    have hζ_im_ne0 : ζ.im ≠ 0 := by
      intro him
      have hre := congr_arg Complex.re hζ_cyc
      simp [sq, Complex.mul_re, him] at hre
      nlinarith [sq_nonneg (ζ.re - 1 / 2)]
    have hζ_re : ζ.re = (1 : ℝ) / 2 := by
      have him := congr_arg Complex.im hζ_cyc
      simp [sq, Complex.mul_im] at him
      have : (2 * ζ.re - 1) * ζ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h1' | h2'
      · linarith
      · exact absurd h2' hζ_im_ne0
    have h2 : ζ ^ 2 = ζ - 1 := by linear_combination hζ_cyc
    have h4 : ζ ^ 4 = -ζ := by linear_combination (ζ ^ 2 + ζ) * hζ_cyc
    have h5 : ζ ^ 5 = 1 - ζ := by linear_combination (ζ ^ 3 + ζ ^ 2 - 1) * hζ_cyc
    interval_cases hd6 : d % 6 <;> interval_cases hk6 : k % 6
    all_goals try (left; exact ⟨rfl, rfl⟩)
    all_goals try (right; exact ⟨rfl, rfl⟩)
    all_goals
      exfalso
      simp only [pow_zero, pow_one, h2, hζ3, h4, h5] at hmod_eq
      have hre := congr_arg Complex.re hmod_eq
      have him := congr_arg Complex.im hmod_eq
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.one_re,
        Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im, hζ_re] at hre him
      first | linarith | exact hζ_im_ne0 (by linarith)
  · rintro ⟨hζ_cyc, ⟨hd6, hk6⟩ | ⟨hd6, hk6⟩⟩
    · have hζ6 := hpow6 ζ hζ_cyc
      rw [hpow_mod6 ζ hζ6 d, hpow_mod6 ζ hζ6 k, hd6, hk6]
      linear_combination -hζ_cyc
    · have hζ6 := hpow6 ζ hζ_cyc
      rw [hpow_mod6 ζ hζ6 d, hpow_mod6 ζ hζ6 k, hd6, hk6]
      linear_combination (ζ ^ 3 - ζ - 1) * hζ_cyc

/-! ### 2. Theorem I: Elimination of `x_0 = √2` Subcases B1, B2, B3a + Universal B3b Obstruction -/

private theorem sqrt2_sq_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt2_bounds : (1414 : ℝ) / 1000 < Real.sqrt 2 ∧ Real.sqrt 2 < (1415 : ℝ) / 1000 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq_eq
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private theorem sqrt2_not_nat : ∀ n : ℕ, (n : ℝ) ≠ Real.sqrt 2 := by
  intro n hn
  have h1' : (1414 : ℝ) / 1000 < (n : ℝ) := hn.symm ▸ sqrt2_bounds.1
  have h2' : (n : ℝ) < (1415 : ℝ) / 1000 := hn.symm ▸ sqrt2_bounds.2
  have h1N : 1 < n := by
    by_contra hle; push Not at hle
    have : (n : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith
  have h2N : n < 2 := by
    by_contra hge; push Not at hge
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    linarith
  omega

/-- **Theorem I1 (`sqrt2_subcase_B1_impossible`):**
    5-line kill of `x_0 = √2` Subcase B1 (`π(√2) = √2`):
    If `√2 ∈ P_N` is the universal common atom of `√2` (so `√2 ∣_N (a + b√2)`
    for all `a, b ≥ 1`) and `(1 + √2) / 2 ∉ N`, then `False`. -/
theorem sqrt2_subcase_B1_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hs2_atom : IsAtomIn N (Real.sqrt 2))
    (hca : ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, Real.sqrt 2 * q = (a : ℝ) + (b : ℝ) * Real.sqrt 2)
    (hgap : (1 + Real.sqrt 2) / 2 ∉ N) : False := by
  set s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := sqrt2_sq_eq
  have hs2_pos : 0 < s2 := by linarith [sqrt2_bounds.1]
  obtain ⟨is2, his2⟩ := exists_idx_of_isAtom e hs2_atom
  have his2_val : (freeAtom e is2).val = s2 := congr_arg Subtype.val his2
  let M := realSubmonoid N h1 hmul
  have h1ps2_mem : 1 + s2 ∈ N := by rw [add_comm]; exact hplus1 s2 hs2_atom.1
  -- Helper: `v_{√2}(a + b√2) ≥ 1`
  have hv_lin : ∀ (a b : ℕ) (ha : 0 < a) (hb : 0 < b),
      1 ≤ freeVal e is2 ⟨(a : ℝ) + (b : ℝ) * s2, lin_comb_mem h1 hmul hplus1 ha hb hs2_atom.1⟩ := by
    intro a b ha hb
    obtain ⟨q, hqN, hq_eq⟩ := hca a b ha hb
    have hM : freeAtom e is2 * ⟨q, hqN⟩ =
        (⟨(a : ℝ) + (b : ℝ) * s2, lin_comb_mem h1 hmul hplus1 ha hb hs2_atom.1⟩ : M) := by
      apply Subtype.ext; change (freeAtom e is2).val * q = _; rw [his2_val]; exact hq_eq
    have hv := congr_arg (freeVal e is2) hM
    rw [freeVal_mul, freeVal_freeAtom_self] at hv; omega
  -- Step 1: `v_{√2}(1 + √2) = 1` (since `(1 + √2) / 2 ∉ N`)
  have hv_eps : freeVal e is2 ⟨1 + s2, h1ps2_mem⟩ = 1 := by
    have hge : 1 ≤ freeVal e is2 ⟨1 + s2, h1ps2_mem⟩ := by
      have := hv_lin 1 1 (by omega) (by omega)
      simpa using this
    have hle : freeVal e is2 ⟨1 + s2, h1ps2_mem⟩ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hq := div_atom_pow_mem_of_le hge1 e is2 2 (y := ⟨1 + s2, h1ps2_mem⟩) hgt
      have heq : (1 + s2) / (freeAtom e is2).val ^ 2 = (1 + s2) / 2 := by rw [his2_val, hs2_sq]
      exact hgap (heq ▸ hq)
    omega
  -- Step 2: `(1 + √2)^3 + 2√2 = 7 * (1 + √2)` ⇒ `v_{√2}(7) ≥ 2` ⇒ `7/2 ∈ N`
  have h7_mem : (7 : ℝ) ∈ N := mem_nat_of_plus1 h1 hplus1 7 (by omega)
  have h1ps2_3_mem : (1 + s2) ^ 3 ∈ N := by
    rw [pow_succ, pow_two]; exact hmul _ (hmul _ h1ps2_mem _ h1ps2_mem) _ h1ps2_mem
  have h3_div : (1 + s2) ^ 3 / s2 ^ 3 ∈ N := by
    have h1' : (⟨(1 + s2) ^ 3, h1ps2_3_mem⟩ : M) = (⟨1 + s2, h1ps2_mem⟩ : M) ^ 3 := by
      apply Subtype.ext; change (1 + s2) ^ 3 = (1 + s2) ^ 3; rfl
    have hge3 : 3 ≤ freeVal e is2 ⟨(1 + s2) ^ 3, h1ps2_3_mem⟩ := by
      rw [h1', freeVal_pow, hv_eps]
    simpa [his2_val] using div_atom_pow_mem_of_le hge1 e is2 3 hge3
  have h7eps_M : freeAtom e is2 ^ 3 * ⟨(1 + s2) ^ 3 / s2 ^ 3 + 1, hplus1 _ h3_div⟩ =
      (⟨(7 : ℝ), h7_mem⟩ : M) * ⟨1 + s2, h1ps2_mem⟩ := by
    apply Subtype.ext
    change (freeAtom e is2).val ^ 3 * ((1 + s2) ^ 3 / s2 ^ 3 + 1) = 7 * (1 + s2)
    rw [his2_val]
    have hne : s2 ^ 3 ≠ 0 := pow_ne_zero 3 hs2_pos.ne'
    field_simp [hne]; linear_combination (2 * s2 + 3) * hs2_sq
  have hv7 : 2 ≤ freeVal e is2 ⟨(7 : ℝ), h7_mem⟩ := by
    have hv := congr_arg (freeVal e is2) h7eps_M
    rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_self, freeVal_mul, hv_eps] at hv; omega
  have h72_mem : (7 : ℝ) / 2 ∈ N := by
    simpa [his2_val, hs2_sq] using div_atom_pow_mem_of_le hge1 e is2 2 (y := ⟨(7 : ℝ), h7_mem⟩) hv7
  -- Step 3: Theorem A on `7/2`: `1 + 2*(7/2) = 8 = s2^6`, so common atom is `s2` ⇒ `v_{s2}(9/2) ≥ 1` ⇒ `v_{s2}(3) ≥ 2` ⇒ `3/2, 9/4 ∈ N`
  have h72_notN : ∀ n : ℕ, (n : ℝ) ≠ (7 : ℝ) / 2 := by
    intro n hn; have h : ((2 * n : ℕ) : ℝ) = ((7 : ℕ) : ℝ) := by push_cast; linarith
    have hN : 2 * n = 7 := by exact_mod_cast h
    omega
  obtain ⟨j1, hj1⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e h72_mem h72_notN
  have hj1_eq : j1 = is2 := by
    have h1' := hj1 1 2 (by omega) (by omega)
    have hM : (⟨((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * ((7 : ℝ) / 2),
        lin_comb_mem h1 hmul hplus1 (a := 1) (b := 2) (by omega) (by omega) h72_mem⟩ : M) =
        freeAtom e is2 ^ 6 := by
      apply Subtype.ext; change ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (7 / 2) = (freeAtom e is2).val ^ 6
      rw [his2_val]; push_cast; linear_combination -(s2 ^ 4 + 2 * s2 ^ 2 + 4) * hs2_sq
    rw [hM, freeVal_pow] at h1'
    by_contra hne; rw [freeVal_freeAtom_ne e (Ne.symm hne), mul_zero] at h1'; omega
  subst j1
  have h3_mem : (3 : ℝ) ∈ N := mem_nat_of_plus1 h1 hplus1 3 (by omega)
  have hv3 : 2 ≤ freeVal e is2 ⟨(3 : ℝ), h3_mem⟩ := by
    have h92 := hj1 1 1 (by omega) (by omega)
    have hM : freeAtom e is2 ^ 2 * ⟨((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((7 : ℝ) / 2),
        lin_comb_mem h1 hmul hplus1 (a := 1) (b := 1) (by omega) (by omega) h72_mem⟩ =
        (⟨(3 : ℝ), h3_mem⟩ : M) ^ 2 := by
      apply Subtype.ext; change (freeAtom e is2).val ^ 2 * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (7 / 2)) = 3 ^ 2
      rw [his2_val, hs2_sq]; norm_num
    have hv := congr_arg (freeVal e is2) hM
    rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_self, freeVal_pow] at hv; omega
  have h32_mem : (3 : ℝ) / 2 ∈ N := by
    simpa [his2_val, hs2_sq] using div_atom_pow_mem_of_le hge1 e is2 2 (y := ⟨(3 : ℝ), h3_mem⟩) hv3
  have h94_mem : (9 : ℝ) / 4 ∈ N := by
    have : (3 : ℝ) / 2 * ((3 : ℝ) / 2) = 9 / 4 := by norm_num
    exact this ▸ hmul _ h32_mem _ h32_mem
  -- Step 4: Theorem A on `9/4`: `7 + 4*(9/4) = 16 = s2^8` ⇒ common atom is `s2` ⇒ `v_{s2}(17/4) ≥ 1`
  have h94_notN : ∀ n : ℕ, (n : ℝ) ≠ (9 : ℝ) / 4 := by
    intro n hn; have h : ((4 * n : ℕ) : ℝ) = ((9 : ℕ) : ℝ) := by push_cast; linarith
    have hN : 4 * n = 9 := by exact_mod_cast h
    omega
  obtain ⟨j2, hj2⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e h94_mem h94_notN
  have hj2_eq : j2 = is2 := by
    have h1' := hj2 7 4 (by omega) (by omega)
    have hM : (⟨((7 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) * ((9 : ℝ) / 4),
        lin_comb_mem h1 hmul hplus1 (a := 7) (b := 4) (by omega) (by omega) h94_mem⟩ : M) =
        freeAtom e is2 ^ 8 := by
      apply Subtype.ext; change ((7 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) * (9 / 4) = (freeAtom e is2).val ^ 8
      rw [his2_val]; push_cast; linear_combination -(s2 ^ 6 + 2 * s2 ^ 4 + 4 * s2 ^ 2 + 8) * hs2_sq
    rw [hM, freeVal_pow] at h1'
    by_contra hne; rw [freeVal_freeAtom_ne e (Ne.symm hne), mul_zero] at h1'; omega
  subst j2
  have hv174 : 1 ≤ freeVal e is2 ⟨((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((9 : ℝ) / 4),
      lin_comb_mem h1 hmul hplus1 (a := 2) (b := 1) (by omega) (by omega) h94_mem⟩ :=
    hj2 2 1 (by omega) (by omega)
  have h174_div : (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((9 : ℝ) / 4)) / s2 ∈ N := by
    simpa [his2_val] using div_atom_pow_mem_of_le hge1 e is2 1 hv174
  have hshift_mem : (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((9 : ℝ) / 4)) / s2 + (3 : ℕ) ∈ N :=
    add_nat_mem hplus1 h174_div 3
  -- Step 5: `s2^5 * ((17/4)/s2 + 3) = 4*(17/4 + 3*s2) = 17 + 12*s2 = (1 + s2)^4`, giving `5 ≤ 4`!
  have hfinal_M : freeAtom e is2 ^ 5 * ⟨_, hshift_mem⟩ = (⟨1 + s2, h1ps2_mem⟩ : M) ^ 4 := by
    apply Subtype.ext
    change (freeAtom e is2).val ^ 5 * ((((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((9 : ℝ) / 4)) / s2 + (3 : ℕ)) = (1 + s2) ^ 4
    rw [his2_val]; push_cast
    have hne : s2 ≠ 0 := hs2_pos.ne'
    field_simp [hne]
    linear_combination (12 * s2 ^ 3 + 13 * s2 ^ 2 + 8 * s2 + 2) * hs2_sq
  have hv_final := congr_arg (freeVal e is2) hfinal_M
  rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_self, freeVal_pow, hv_eps] at hv_final
  omega

/-- **Theorem I2 (`sqrt2_subcase_B2_impossible`):**
    4-line kill of `x_0 = √2` Subcase B2 (`π(√2) = γ := 1 + 1/√2`):
    If `√2 ∈ N`, `γ = 1 + √2 / 2` is an atom of `N` dividing every `a + b√2`
    (`a, b ≥ 1`), and `7 - 4√2 ∉ N`, then `False`.
    (No `IsAtomIn N √2` assumption is needed: `v_γ(√2) = 0` holds automatically
    because `√2 < γ` and `N ⊆ [1, ∞)`!) -/
theorem sqrt2_subcase_B2_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hs2_mem : Real.sqrt 2 ∈ N)
    (hγ_atom : IsAtomIn N (1 + Real.sqrt 2 / 2))
    (hca : ∀ a b : ℕ, 0 < a → 0 < b →
      ∃ q ∈ N, (1 + Real.sqrt 2 / 2) * q = (a : ℝ) + (b : ℝ) * Real.sqrt 2)
    (hgap : 7 - 4 * Real.sqrt 2 ∉ N) : False := by
  set s2 : ℝ := Real.sqrt 2
  set γ : ℝ := 1 + s2 / 2
  have hs2_sq : s2 ^ 2 = 2 := sqrt2_sq_eq
  have hγ_gt_s2 : s2 < γ := by dsimp [γ]; linarith [sqrt2_bounds.2]
  have hγ_pos : 0 < γ := by linarith [sqrt2_bounds.1]
  obtain ⟨iγ, hiγ⟩ := exists_idx_of_isAtom e hγ_atom
  have hiγ_val : (freeAtom e iγ).val = γ := congr_arg Subtype.val hiγ
  let M := realSubmonoid N h1 hmul
  -- `v_γ(√2) = 0` automatically since `√2 < γ`!
  have hv_s2 : freeVal e iγ ⟨s2, hs2_mem⟩ = 0 := by
    by_contra hne
    have hq := div_atom_pow_mem_of_le hge1 e iγ 1 (y := ⟨s2, hs2_mem⟩) (by omega)
    have hq1 : 1 ≤ s2 / γ := by simpa [hiγ_val] using hge1 _ hq
    have := (one_le_div hγ_pos).mp hq1
    linarith
  -- Step 1: `√2 * (γ + 1) = 1 + 2√2` and `√2 * (γ + 3) = 1 + 4√2` ⇒ `v_γ(γ + 1) ≥ 1`, `v_γ(γ + 3) ≥ 1`
  have hγp1_mem : γ + 1 ∈ N := hplus1 γ hγ_atom.1
  have hγp3_mem : γ + 3 ∈ N := by
    simpa [Nat.cast_ofNat] using add_nat_mem hplus1 hγ_atom.1 3
  have hv_γp1 : 1 ≤ freeVal e iγ ⟨γ + 1, hγp1_mem⟩ := by
    obtain ⟨q, hqN, hq_eq⟩ := hca 1 2 (by omega) (by omega)
    have hM : (⟨s2, hs2_mem⟩ : M) * ⟨γ + 1, hγp1_mem⟩ = freeAtom e iγ * ⟨q, hqN⟩ := by
      apply Subtype.ext; change s2 * (γ + 1) = (freeAtom e iγ).val * q
      rw [hiγ_val, hq_eq]; dsimp [γ]; push_cast; linear_combination hs2_sq / 2
    have hv := congr_arg (freeVal e iγ) hM
    rw [freeVal_mul, freeVal_mul, hv_s2, freeVal_freeAtom_self] at hv; omega
  have hv_γp3 : 1 ≤ freeVal e iγ ⟨γ + 3, hγp3_mem⟩ := by
    obtain ⟨q, hqN, hq_eq⟩ := hca 1 4 (by omega) (by omega)
    have hM : (⟨s2, hs2_mem⟩ : M) * ⟨γ + 3, hγp3_mem⟩ = freeAtom e iγ * ⟨q, hqN⟩ := by
      apply Subtype.ext; change s2 * (γ + 3) = (freeAtom e iγ).val * q
      rw [hiγ_val, hq_eq]; dsimp [γ]; push_cast; linear_combination hs2_sq / 2
    have hv := congr_arg (freeVal e iγ) hM
    rw [freeVal_mul, freeVal_mul, hv_s2, freeVal_freeAtom_self] at hv; omega
  -- Step 2: `w := ((γ + 1) / γ) * ((γ + 3) / γ) ∈ N`, so `w + 1 ∈ N`
  have hq1_mem : (γ + 1) / γ ∈ N := by
    simpa [hiγ_val] using div_atom_pow_mem_of_le hge1 e iγ 1 (y := ⟨γ + 1, hγp1_mem⟩) hv_γp1
  have hq3_mem : (γ + 3) / γ ∈ N := by
    simpa [hiγ_val] using div_atom_pow_mem_of_le hge1 e iγ 1 (y := ⟨γ + 3, hγp3_mem⟩) hv_γp3
  have hw1_mem : (γ + 1) / γ * ((γ + 3) / γ) + 1 ∈ N := hplus1 _ (hmul _ hq1_mem _ hq3_mem)
  -- Step 3: `γ² * (w + 1) = 4 * (γ² + 1) = (√2)^4 * (γ² + 1)` ⇒ `v_γ(γ² + 1) ≥ 2`
  have hγ2p1_mem : γ ^ 2 + 1 ∈ N := hplus1 _ (by simpa [sq] using hmul _ hγ_atom.1 _ hγ_atom.1)
  have hM : freeAtom e iγ ^ 2 * ⟨_, hw1_mem⟩ =
      (⟨s2, hs2_mem⟩ : M) ^ 4 * ⟨γ ^ 2 + 1, hγ2p1_mem⟩ := by
    apply Subtype.ext
    change (freeAtom e iγ).val ^ 2 * ((γ + 1) / γ * ((γ + 3) / γ) + 1) = s2 ^ 4 * (γ ^ 2 + 1)
    rw [hiγ_val]
    have hγne : γ ≠ 0 := hγ_pos.ne'
    field_simp [hγne]
    dsimp [γ]
    linear_combination -(1 / 4 * s2 ^ 4 + s2 ^ 3 + 5 / 2 * s2 ^ 2 + 2 * s2 + 9 / 2) * hs2_sq
  have hv_γ2p1 : 2 ≤ freeVal e iγ ⟨γ ^ 2 + 1, hγ2p1_mem⟩ := by
    have hv := congr_arg (freeVal e iγ) hM
    rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_self, freeVal_mul, freeVal_pow, hv_s2] at hv
    omega
  -- Step 4: `(γ² + 1) / γ² = 7 - 4√2 ∈ N`, contradicting `hgap`!
  have hfinal := div_atom_pow_mem_of_le hge1 e iγ 2 (y := ⟨γ ^ 2 + 1, hγ2p1_mem⟩) hv_γ2p1
  have heq : (γ ^ 2 + 1) / (freeAtom e iγ).val ^ 2 = 7 - 4 * s2 := by
    rw [hiγ_val]
    have hne : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ_pos.ne'
    rw [div_eq_iff hne]; dsimp [γ]
    linear_combination (s2 + 5 / 2) * hs2_sq
  exact hgap (heq ▸ hfinal)

/-- **Theorem I3 (`sqrt2_subcase_B3a_impossible`):**
    3-line ZERO-discreteness kill of `x_0 = √2` Subcase B3a (`1 + √2 = ω²`, `ω ∈ P_N`):
    In ANY free `+1`-closed multiplicative submonoid `N ⊆ ℝ_{≥ 1}` (NO discreteness
    assumed!), if `√2 ∈ N` and `1 + √2 = ω²` for an atom `ω ∈ P_N`, then `False`. -/
theorem sqrt2_subcase_B3a_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hs2_mem : Real.sqrt 2 ∈ N) {ω : ℝ} (hω_atom : IsAtomIn N ω)
    (hω_sq : ω ^ 2 = 1 + Real.sqrt 2) : False := by
  set s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := sqrt2_sq_eq
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one (hge1 ω hω_atom.1)
  have hω_gt_s2 : s2 < ω := by nlinarith [sqrt2_bounds.1]
  obtain ⟨iω, hiω⟩ := exists_idx_of_isAtom e hω_atom
  have hiω_val : (freeAtom e iω).val = ω := congr_arg Subtype.val hiω
  let M := realSubmonoid N h1 hmul
  -- `v_ω(√2) = 0` automatically since `√2 < ω`!
  have hv_s2 : freeVal e iω ⟨s2, hs2_mem⟩ = 0 := by
    by_contra hne
    have hq := div_atom_pow_mem_of_le hge1 e iω 1 (y := ⟨s2, hs2_mem⟩) (by omega)
    have hq1 : 1 ≤ s2 / ω := by simpa [hiω_val] using hge1 _ hq
    have := (one_le_div hω_pos).mp hq1
    linarith
  -- Theorem A on `√2`: common atom divides `1 + √2 = ω²`, hence equals `ω`!
  obtain ⟨j1, hj1⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hs2_mem sqrt2_not_nat
  have hj1_eq : j1 = iω := by
    have h1' := hj1 1 1 (by omega) (by omega)
    have hM : (⟨((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * s2,
        lin_comb_mem h1 hmul hplus1 (a := 1) (b := 1) (by omega) (by omega) hs2_mem⟩ : M) =
        freeAtom e iω ^ 2 := by
      apply Subtype.ext; change ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * s2 = (freeAtom e iω).val ^ 2
      rw [hiω_val, hω_sq]; push_cast; ring
    rw [hM, freeVal_pow] at h1'
    by_contra hne; rw [freeVal_freeAtom_ne e (Ne.symm hne), mul_zero] at h1'; omega
  subst j1
  -- Step 1: `(3 + √2)² = (1 + √2)(1 + 5√2) = ω²(1 + 5√2)` ⇒ `v_ω(3 + √2) ≥ 2` ⇒ `α := 2√2 - 1 ∈ N`!
  have h3ps2_mem : 3 + s2 ∈ N := by
    simpa using lin_comb_mem h1 hmul hplus1 (a := 3) (b := 1) (by omega) (by omega) hs2_mem
  have hv_1p5s2 : 1 ≤ freeVal e iω ⟨((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) * s2,
      lin_comb_mem h1 hmul hplus1 (a := 1) (b := 5) (by omega) (by omega) hs2_mem⟩ :=
    hj1 1 5 (by omega) (by omega)
  have hM1 : (⟨3 + s2, h3ps2_mem⟩ : M) ^ 2 = freeAtom e iω ^ 2 *
      ⟨((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) * s2,
        lin_comb_mem h1 hmul hplus1 (a := 1) (b := 5) (by omega) (by omega) hs2_mem⟩ := by
    apply Subtype.ext; change (3 + s2) ^ 2 = (freeAtom e iω).val ^ 2 * (((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) * s2)
    rw [hiω_val, hω_sq]; push_cast; linear_combination -4 * hs2_sq
  have hv_3ps2 : 2 ≤ freeVal e iω ⟨3 + s2, h3ps2_mem⟩ := by
    have hv := congr_arg (freeVal e iω) hM1
    rw [freeVal_pow, freeVal_mul, freeVal_pow, freeVal_freeAtom_self] at hv; omega
  have hα_mem : 2 * s2 - 1 ∈ N := by
    have hq := div_atom_pow_mem_of_le hge1 e iω 2 (y := ⟨3 + s2, h3ps2_mem⟩) hv_3ps2
    have heq : (3 + s2) / (freeAtom e iω).val ^ 2 = 2 * s2 - 1 := by
      rw [hiω_val, hω_sq]
      rw [div_eq_iff (by linarith [sqrt2_bounds.1])]; linear_combination -2 * hs2_sq
    exact heq ▸ hq
  -- Step 2: `4 + α = (1 + √2)² = ω^4` ⇒ Theorem A on `α = 2√2 - 1` has common atom `ω`!
  have hα_notN : ∀ n : ℕ, (n : ℝ) ≠ 2 * s2 - 1 := by
    intro n hn
    have h1' : (1828 : ℝ) / 1000 < (n : ℝ) := by linarith [sqrt2_bounds.1]
    have h2' : (n : ℝ) < (1830 : ℝ) / 1000 := by linarith [sqrt2_bounds.2]
    have h1N : 1 < n := by
      by_contra hle; push Not at hle; have : (n : ℝ) ≤ 1 := (by exact_mod_cast hle); linarith
    have h2N : n < 2 := by
      by_contra hge; push Not at hge; have : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hge); linarith
    omega
  obtain ⟨j2, hj2⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hα_mem hα_notN
  have hj2_eq : j2 = iω := by
    have h1' := hj2 4 1 (by omega) (by omega)
    have hM2 : (⟨((4 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (2 * s2 - 1),
        lin_comb_mem h1 hmul hplus1 (a := 4) (b := 1) (by omega) (by omega) hα_mem⟩ : M) = freeAtom e iω ^ 4 := by
      apply Subtype.ext; change ((4 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (2 * s2 - 1) = (freeAtom e iω).val ^ 4
      rw [hiω_val]; push_cast
      have hω4 : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
      rw [hω4, hω_sq]; linear_combination -hs2_sq
    rw [hM2, freeVal_pow] at h1'
    by_contra hne; rw [freeVal_freeAtom_ne e (Ne.symm hne), mul_zero] at h1'; omega
  subst j2
  -- Step 3: `(a, b) = (1, 1)` gives `1 ≤ v_ω(1 + α) = v_ω(2√2) = 3 * v_ω(√2) = 0`, contradiction!
  have hv_2s2 := hj2 1 1 (by omega) (by omega)
  have hM3 : (⟨((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (2 * s2 - 1),
      lin_comb_mem h1 hmul hplus1 (a := 1) (b := 1) (by omega) (by omega) hα_mem⟩ : M) = (⟨s2, hs2_mem⟩ : M) ^ 3 := by
    apply Subtype.ext; change ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (2 * s2 - 1) = s2 ^ 3
    push_cast; linear_combination -s2 * hs2_sq
  rw [hM3, freeVal_pow, hv_s2] at hv_2s2
  omega

/-- Elementary Euclidean-descent proof in `ℤ[√2]`:
    For EVERY prime `p` with `p % 8 = 1 ∨ p % 8 = 7`, there exist integers
    `a, b : ℤ` such that `|a² - 2 b²| = p`. -/
private theorem exists_norm_eq_prime_sqrt2 {p : ℕ} (hp : Nat.Prime p)
    (hmod : p % 8 = 1 ∨ p % 8 = 7) :
    ∃ a b : ℤ, |a ^ 2 - 2 * b ^ 2| = (p : ℤ) := by
  have hp_ne2 : p ≠ 2 := by omega
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨uZ, huZ⟩ := (ZMod.exists_sq_eq_two_iff hp_ne2).mpr hmod
  -- Choose integer representative `u` with `u² ≡ 2 (mod p)` and `|u| < p / 2`!
  let u0 : ℕ := uZ.val
  have hu0_lt : u0 < p := uZ.val_lt
  let u : ℤ := if 2 * u0 ≤ p then (u0 : ℤ) else (u0 : ℤ) - (p : ℤ)
  have hu_cast : (u : ZMod p) = uZ := by
    dsimp [u]
    split_ifs <;> simp [u0]
  have hu_sq_mod : (p : ℤ) ∣ (u ^ 2 - 2) := by
    have hZ : ((u ^ 2 - 2 : ℤ) : ZMod p) = 0 := by
      push_cast; rw [hu_cast, sq, ← huZ]; ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hZ
  have hu_abs : 2 * |u| ≤ (p : ℤ) := by
    dsimp [u]; split_ifs with h
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  -- Helper: `a² - 2 b² ≠ 0` whenever `(a, b) ≠ (0, 0)` (elementary strong-induction descent on `|a| + |b|`)
  have hnat_descent : ∀ n : ℕ, ∀ x y : ℕ, x + y = n → x ^ 2 = 2 * y ^ 2 → x = 0 ∧ y = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hsum hsq
      by_cases hx0 : x = 0
      · subst hx0; exact ⟨rfl, by nlinarith⟩
      · have hx_even : 2 ∣ x := by
          have h2 : 2 ∣ x * x := ⟨y ^ 2, by nlinarith⟩
          rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2 with h | h <;> exact h
        obtain ⟨x', rfl⟩ := hx_even
        have hy_sq : y ^ 2 = 2 * x' ^ 2 := by nlinarith
        have hlt : y + x' < n := by omega
        obtain ⟨hy0, hx'0⟩ := ih (y + x') hlt y x' rfl hy_sq
        omega
  have hnorm_ne0 : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro a b hab h0
    have hnat : a.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
      have : (a.natAbs : ℤ) ^ 2 = 2 * (b.natAbs : ℤ) ^ 2 := by
        simpa [sq_abs] using (by linarith : a ^ 2 = 2 * b ^ 2)
      exact_mod_cast this
    obtain ⟨ha0, hb0⟩ := hnat_descent (a.natAbs + b.natAbs) a.natAbs b.natAbs rfl hnat
    rcases hab with h | h
    · exact h (Int.natAbs_eq_zero.mp ha0)
    · exact h (Int.natAbs_eq_zero.mp hb0)
  -- Ideal `I_p := {(x, y) : p ∣ x + y * u}`: EVERY `(x, y) ∈ I_p` has `p ∣ (x² - 2 y²)`!
  have hdvd_norm : ∀ x y : ℤ, (p : ℤ) ∣ (x + y * u) → (p : ℤ) ∣ (x ^ 2 - 2 * y ^ 2) := by
    intro x y hxy
    have h1' : (p : ℤ) ∣ ((x + y * u) * (x - y * u) + y ^ 2 * (u ^ 2 - 2)) :=
      dvd_add (dvd_mul_of_dvd_left hxy _) (dvd_mul_of_dvd_right hu_sq_mod _)
    have heq : (x + y * u) * (x - y * u) + y ^ 2 * (u ^ 2 - 2) = x ^ 2 - 2 * y ^ 2 := by ring
    exact heq ▸ h1'
  -- Exhibit `γ = (-u, 1) ∈ I_p` with `0 < |u² - 2| < p²`, so `∃ m ∈ [1, p - 1]`!
  have hEx : ∃ m : ℕ, 0 < m ∧ ∃ a b : ℤ, (p : ℤ) ∣ (a + b * u) ∧ |a ^ 2 - 2 * b ^ 2| = (m : ℤ) * (p : ℤ) := by
    obtain ⟨k, hk⟩ := hu_sq_mod
    have hk0 : k ≠ 0 := by
      intro h; rw [h, mul_zero] at hk
      exact hnorm_ne0 u 1 (Or.inr one_ne_zero) (by linarith)
    refine ⟨k.natAbs, Int.natAbs_pos.mpr hk0, -u, 1, ⟨0, by ring⟩, ?_⟩
    have h1' : (-u) ^ 2 - 2 * (1 : ℤ) ^ 2 = (p : ℤ) * k := by linarith
    rw [h1', abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (p : ℤ)), mul_comm, Int.natCast_natAbs]
  classical
  let m := Nat.find hEx
  have hm_spec : 0 < m ∧ ∃ a b : ℤ, (p : ℤ) ∣ (a + b * u) ∧ |a ^ 2 - 2 * b ^ 2| = (m : ℤ) * (p : ℤ) :=
    Nat.find_spec hEx
  obtain ⟨hm_pos, a, b, hab_I, hab_N⟩ := hm_spec
  -- Show `m < p` via `(-u, 1)` (whose norm is `|u² - 2| ≤ p²/4 + 2 < p²` for `p ≥ 3`!)
  have hm_lt_p : m < p := by
    obtain ⟨k, hk⟩ := hu_sq_mod
    have hk0 : k ≠ 0 := by
      intro h; rw [h, mul_zero] at hk
      exact hnorm_ne0 u 1 (Or.inr one_ne_zero) (by linarith)
    have hm_le : m ≤ k.natAbs := Nat.find_min' hEx ⟨Int.natAbs_pos.mpr hk0, -u, 1, ⟨0, by ring⟩, by
      have h1' : (-u) ^ 2 - 2 * (1 : ℤ) ^ 2 = (p : ℤ) * k := by linarith
      rw [h1', abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (p : ℤ)), mul_comm, Int.natCast_natAbs]⟩
    have hkp : (k.natAbs : ℤ) * (p : ℤ) = |u ^ 2 - 2| := by
      rw [hk, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (p : ℤ)), mul_comm, Int.natCast_natAbs]
    have hu2_le : 4 * u ^ 2 ≤ (p : ℤ) ^ 2 := by
      have h1' : (2 * |u|) ^ 2 ≤ (p : ℤ) ^ 2 := by nlinarith [abs_nonneg u]
      nlinarith [sq_abs u]
    have habs_lt : |u ^ 2 - 2| < (p : ℤ) ^ 2 := by
      rw [abs_lt]; constructor <;> nlinarith
    have hm_leZ : (m : ℤ) ≤ (k.natAbs : ℤ) := Nat.cast_le.mpr hm_le
    have h1' : (m : ℤ) * (p : ℤ) < (p : ℤ) * (p : ℤ) := by nlinarith
    have h2' : (m : ℤ) < (p : ℤ) := by nlinarith
    exact_mod_cast h2'
  -- Prove `m = 1` via Euclidean division of `p` by `a + b√2`!
  have hm_eq1 : m = 1 := by
    -- Write `N := a² - 2 b² = s * m * p` with `|N| = m * p` and `N ≠ 0`
    let N0 : ℤ := a ^ 2 - 2 * b ^ 2
    have hN0_abs : |N0| = (m : ℤ) * (p : ℤ) := hab_N
    have hN0_ne0 : N0 ≠ 0 := by
      intro h; rw [h, abs_zero] at hN0_abs
      have : (0 : ℤ) < (m : ℤ) * (p : ℤ) := mul_pos (by exact_mod_cast hm_pos) (by exact_mod_cast hp.pos)
      omega
    -- Write `N0 = s * (m * p)` with `s ∈ {1, -1}` (`s = sign N0`)
    let s : ℤ := if 0 ≤ N0 then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hN0_eq : N0 = s * ((m : ℤ) * (p : ℤ)) := by
      dsimp [s]; split_ifs with h
      · rw [one_mul, ← abs_of_nonneg h]; exact hN0_abs
      · rw [neg_one_mul, ← neg_eq_iff_eq_neg, ← abs_of_neg (not_le.mp h)]; exact hN0_abs
    -- Nearest integers `q₁, q₂` to `s * a / m` and `s * (-b) / m`!
    have hnear : ∀ x : ℤ, ∃ q : ℤ, |2 * x - 2 * q * (m : ℤ)| ≤ (m : ℤ) := by
      intro x
      let M2 : ℤ := 2 * (m : ℤ)
      have hM2_pos : 0 < M2 := by omega
      let q : ℤ := (2 * x + (m : ℤ)) / M2
      refine ⟨q, ?_⟩
      have hrem_nn : 0 ≤ (2 * x + (m : ℤ)) % M2 := Int.emod_nonneg _ hM2_pos.ne'
      have hrem_lt : (2 * x + (m : ℤ)) % M2 < M2 := Int.emod_lt_of_pos _ hM2_pos
      have hdiv : M2 * q + (2 * x + (m : ℤ)) % M2 = 2 * x + (m : ℤ) := Int.mul_ediv_add_emod _ _
      rw [abs_le]; constructor <;> linarith
    obtain ⟨q1, hq1⟩ := hnear (s * a)
    obtain ⟨q2, hq2⟩ := hnear (s * (-b))
    -- Set remainder `β = (c, d) := (p, 0) - (q1 + q2√2)(a + b√2) ∈ I_p`!
    let c : ℤ := (p : ℤ) - (q1 * a + 2 * q2 * b)
    let d : ℤ := -(q1 * b + q2 * a)
    have hcd_I : (p : ℤ) ∣ (c + d * u) := by
      have h1' : c + d * u = (p : ℤ) - (q1 + q2 * u) * (a + b * u) + q2 * b * (u ^ 2 - 2) := by
        dsimp [c, d]; ring
      rw [h1']
      exact dvd_add (dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right hab_I _))
        (dvd_mul_of_dvd_right hu_sq_mod _)
    -- Key norm identity: `4 * m² * (c² - 2 d²) = N0 * (r1² - 2 r2²)` where `|r1|, |r2| ≤ m`!
    let r1 : ℤ := 2 * (s * a) - 2 * q1 * (m : ℤ)
    let r2 : ℤ := 2 * (s * (-b)) - 2 * q2 * (m : ℤ)
    have hnorm_cd : 4 * (m : ℤ) ^ 2 * (c ^ 2 - 2 * d ^ 2) =
        N0 * (r1 ^ 2 - 2 * r2 ^ 2) := by
      have h1' : 2 * (m : ℤ) * c = a * r1 + 2 * b * r2 := by
        dsimp [N0] at hN0_eq; dsimp [c, r1, r2]
        linear_combination -2 * (m : ℤ) * (p : ℤ) * hs_sq - 2 * s * hN0_eq
      have h2' : 2 * (m : ℤ) * d = b * r1 + a * r2 := by
        dsimp [d, r1, r2]; ring
      calc 4 * (m : ℤ) ^ 2 * (c ^ 2 - 2 * d ^ 2)
          = (2 * (m : ℤ) * c) ^ 2 - 2 * (2 * (m : ℤ) * d) ^ 2 := by ring
        _ = (a * r1 + 2 * b * r2) ^ 2 - 2 * (b * r1 + a * r2) ^ 2 := by rw [h1', h2']
        _ = (a ^ 2 - 2 * b ^ 2) * (r1 ^ 2 - 2 * r2 ^ 2) := by ring
        _ = N0 * (r1 ^ 2 - 2 * r2 ^ 2) := rfl
    have hr12 : |r1 ^ 2 - 2 * r2 ^ 2| ≤ 2 * (m : ℤ) ^ 2 := by
      have h1' : r1 ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith [abs_le.mp hq1]
      have h2' : r2 ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith [abs_le.mp hq2]
      rw [abs_le]; constructor <;> nlinarith
    have hcd_norm_lt : |c ^ 2 - 2 * d ^ 2| < (m : ℤ) * (p : ℤ) := by
      have h1' : 4 * (m : ℤ) ^ 2 * |c ^ 2 - 2 * d ^ 2| = |N0| * |r1 ^ 2 - 2 * r2 ^ 2| := by
        have hpos : (0 : ℤ) ≤ 4 * (m : ℤ) ^ 2 := by positivity
        rw [← abs_of_nonneg hpos, ← abs_mul, hnorm_cd, abs_mul]
      rw [hN0_abs] at h1'
      have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
      have h2' : 4 * (m : ℤ) ^ 2 * |c ^ 2 - 2 * d ^ 2| ≤ (m : ℤ) * (p : ℤ) * (2 * (m : ℤ) ^ 2) := by
        rw [h1']; exact mul_le_mul_of_nonneg_left hr12 (by positivity)
      have hmp_pos : (0 : ℤ) < (m : ℤ) * (p : ℤ) := by positivity
      nlinarith
    -- By minimality of `m`, we MUST have `c² - 2 d² = 0`, hence `c = 0` and `d = 0`!
    have hcd0 : c = 0 ∧ d = 0 := by
      by_contra hne
      have hne' : c ≠ 0 ∨ d ≠ 0 := by tauto
      have hNcd_ne0 : c ^ 2 - 2 * d ^ 2 ≠ 0 := hnorm_ne0 c d hne'
      obtain ⟨k', hk'⟩ := hdvd_norm c d hcd_I
      have hk'0 : k' ≠ 0 := by intro h; rw [h, mul_zero] at hk'; exact hNcd_ne0 hk'
      have hm_le' : m ≤ k'.natAbs := Nat.find_min' hEx ⟨Int.natAbs_pos.mpr hk'0, c, d, hcd_I, by
        rw [hk', abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (p : ℤ)), mul_comm, Int.natCast_natAbs]⟩
      have h1' : |c ^ 2 - 2 * d ^ 2| = (k'.natAbs : ℤ) * (p : ℤ) := by
        rw [hk', abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (p : ℤ)), mul_comm, Int.natCast_natAbs]
      have hm_le'Z : (m : ℤ) ≤ (k'.natAbs : ℤ) := Nat.cast_le.mpr hm_le'
      have : (m : ℤ) * (p : ℤ) ≤ (k'.natAbs : ℤ) * (p : ℤ) := by nlinarith
      linarith
    -- Now `p = q1 * a + 2 * q2 * b` and `0 = q1 * b + q2 * a`, so `p² = (q1² - 2 q2²)(a² - 2 b²)`!
    have hprod_norm : (p : ℤ) ^ 2 = (q1 ^ 2 - 2 * q2 ^ 2) * N0 := by
      have hc0 : q1 * a + 2 * q2 * b = (p : ℤ) := by linarith [hcd0.1]
      have hd0 : q1 * b + q2 * a = 0 := by linarith [hcd0.2]
      calc (p : ℤ) ^ 2 = (q1 * a + 2 * q2 * b) ^ 2 - 2 * (q1 * b + q2 * a) ^ 2 := by rw [hc0, hd0]; ring
        _ = (q1 ^ 2 - 2 * q2 ^ 2) * (a ^ 2 - 2 * b ^ 2) := by ring
    have hdiv_p : m ∣ p := by
      have h1' : ((p : ℤ) ^ 2) = |(p : ℤ) ^ 2| := (abs_of_nonneg (sq_nonneg _)).symm
      rw [hprod_norm, abs_mul, hN0_abs] at h1'
      have h2' : (p : ℤ) = |q1 ^ 2 - 2 * q2 ^ 2| * (m : ℤ) := by nlinarith
      have h3' : p = (q1 ^ 2 - 2 * q2 ^ 2).natAbs * m := by
        have : (p : ℤ) = ((q1 ^ 2 - 2 * q2 ^ 2).natAbs : ℤ) * (m : ℤ) := by
          simpa [Int.natCast_natAbs] using h2'
        exact_mod_cast this
      exact ⟨(q1 ^ 2 - 2 * q2 ^ 2).natAbs, by linarith⟩
    rcases (Nat.dvd_prime hp).mp hdiv_p with h1' | hmp
    · exact h1'
    · omega
  rw [hm_eq1, Nat.cast_one, one_mul] at hab_N
  exact ⟨a, b, hab_N⟩

/-- **Theorem I4 (`sqrt2_subcase_B3b_norm_cone_obstruction`):**
    Universal norm-cone obstruction for Subcase B3b of `x_0 = √2`:
    For EVERY rational prime `p` with `p ≡ ±1 (mod 8)`:
      (i) there exist positive integers `a, b, c, d ≥ 1` such that
          `(a + b√2) * (c + d√2) = p * (1 + √2)`;
      (ii) consequently, in ANY free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` containing `√2`
           where the common atom `π = freeAtom e iπ` of `√2` satisfies
           `v_π(1 + √2) = 1`, we have `π ∣_N p` (i.e. `1 ≤ v_π(p)`). -/
theorem sqrt2_subcase_B3b_norm_cone_obstruction (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (_hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hs2_mem : Real.sqrt 2 ∈ N)
    {iπ : I}
    (hca : ∀ (a b : ℕ) (ha : 0 < a) (hb : 0 < b),
      1 ≤ freeVal e iπ ⟨(a : ℝ) + (b : ℝ) * Real.sqrt 2,
        lin_comb_mem h1 hmul hplus1 ha hb hs2_mem⟩)
    (hv_eps : freeVal e iπ ⟨1 + Real.sqrt 2, by rw [add_comm]; exact hplus1 _ hs2_mem⟩ = 1) :
    ∀ (p : ℕ) (hp : Nat.Prime p), (p % 8 = 1 ∨ p % 8 = 7) →
      (∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * ((c : ℝ) + (d : ℝ) * Real.sqrt 2) =
          (p : ℝ) * (1 + Real.sqrt 2)) ∧
      1 ≤ freeVal e iπ ⟨(p : ℝ), mem_nat_of_plus1 h1 hplus1 p hp.pos⟩ := by
  intro p hp hmod
  set s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := sqrt2_sq_eq
  have hs2_pos : 0 < s2 := by linarith [sqrt2_bounds.1]
  -- Step 1: Obtain `a₀, b₀ : ℤ` with `|a₀² - 2 b₀²| = p`, then shift by unit `ε = 1 + √2`!
  obtain ⟨a0, b0, hN0⟩ := exists_norm_eq_prime_sqrt2 hp hmod
  -- Define unit multiplication by `ε = 1 + √2` and `ε⁻¹ = -1 + √2` on `ℤ × ℤ`
  let mulEps : ℤ × ℤ → ℤ × ℤ := fun z => (z.1 + 2 * z.2, z.1 + z.2)
  let mulInvEps : ℤ × ℤ → ℤ × ℤ := fun z => (-z.1 + 2 * z.2, z.1 - z.2)
  let stepPow : ℤ → ℤ × ℤ → ℤ × ℤ := fun k z =>
    match k with
    | Int.ofNat n => mulEps^[n] z
    | Int.negSucc n => mulInvEps^[n + 1] z
  have hmulEps_val : ∀ z : ℤ × ℤ,
      ((mulEps z).1 : ℝ) + ((mulEps z).2 : ℝ) * s2 = ((z.1 : ℝ) + (z.2 : ℝ) * s2) * (1 + s2) := by
    intro z; simp only [mulEps]; push_cast; linear_combination -(z.2 : ℝ) * hs2_sq
  have hmulEps_bar : ∀ z : ℤ × ℤ,
      ((mulEps z).1 : ℝ) - ((mulEps z).2 : ℝ) * s2 = ((z.1 : ℝ) - (z.2 : ℝ) * s2) * (1 - s2) := by
    intro z; simp only [mulEps]; push_cast; linear_combination -(z.2 : ℝ) * hs2_sq
  have hmulInvEps_val : ∀ z : ℤ × ℤ,
      ((mulInvEps z).1 : ℝ) + ((mulInvEps z).2 : ℝ) * s2 = ((z.1 : ℝ) + (z.2 : ℝ) * s2) * (1 + s2)⁻¹ := by
    intro z; simp only [mulInvEps]; push_cast
    have hne : 1 + s2 ≠ 0 := by linarith
    rw [eq_mul_inv_iff_mul_eq₀ hne]; linear_combination ((z.1 : ℝ) - (z.2 : ℝ)) * hs2_sq
  have hmulInvEps_bar : ∀ z : ℤ × ℤ,
      ((mulInvEps z).1 : ℝ) - ((mulInvEps z).2 : ℝ) * s2 = ((z.1 : ℝ) - (z.2 : ℝ) * s2) * (1 - s2)⁻¹ := by
    intro z; simp only [mulInvEps]; push_cast
    have hne : 1 - s2 ≠ 0 := by linarith [sqrt2_bounds.1]
    rw [eq_mul_inv_iff_mul_eq₀ hne]; linear_combination ((z.1 : ℝ) - (z.2 : ℝ)) * hs2_sq
  have hstep_val : ∀ (k : ℤ) (z : ℤ × ℤ),
      ((stepPow k z).1 : ℝ) + ((stepPow k z).2 : ℝ) * s2 =
        ((z.1 : ℝ) + (z.2 : ℝ) * s2) * (1 + s2) ^ k := by
    intro k z
    cases k with
    | ofNat n =>
      simp only [stepPow, Int.ofNat_eq_natCast, zpow_natCast]
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', hmulEps_val, ih, pow_succ, mul_assoc]
    | negSucc n =>
      simp only [stepPow, zpow_negSucc]
      induction n with
      | zero => simpa [pow_one] using hmulInvEps_val z
      | succ n ih =>
        rw [Function.iterate_succ_apply', hmulInvEps_val, ih, mul_assoc, ← mul_inv, ← pow_succ]
  have hstep_bar : ∀ (k : ℤ) (z : ℤ × ℤ),
      ((stepPow k z).1 : ℝ) - ((stepPow k z).2 : ℝ) * s2 =
        ((z.1 : ℝ) - (z.2 : ℝ) * s2) * (1 - s2) ^ k := by
    intro k z
    cases k with
    | ofNat n =>
      simp only [stepPow, Int.ofNat_eq_natCast, zpow_natCast]
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', hmulEps_bar, ih, pow_succ, mul_assoc]
    | negSucc n =>
      simp only [stepPow, zpow_negSucc]
      induction n with
      | zero => simpa [pow_one] using hmulInvEps_bar z
      | succ n ih =>
        rw [Function.iterate_succ_apply', hmulInvEps_bar, ih, mul_assoc, ← mul_inv, ← pow_succ]
  -- Start with `z0 = (|a0|, |b0|)` so `x0 = |a0| + |b0|√2 > 0` and `|x0 * bar(x0)| = p`!
  let z0 : ℤ × ℤ := (|a0|, |b0|)
  have hx0_pos : 0 < (z0.1 : ℝ) + (z0.2 : ℝ) * s2 := by
    have h1' : (0 : ℝ) ≤ ((|a0| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg a0
    have h2' : (0 : ℝ) ≤ ((|b0| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg b0
    by_contra hle; push Not at hle
    dsimp [z0] at hle
    have ha0' : a0 = 0 := by
      have : ((|a0| : ℤ) : ℝ) = 0 := by nlinarith
      exact abs_eq_zero.mp (Int.cast_eq_zero.mp this)
    have hb0' : b0 = 0 := by
      have : ((|b0| : ℤ) : ℝ) = 0 := by nlinarith
      exact abs_eq_zero.mp (Int.cast_eq_zero.mp this)
    rw [ha0', hb0'] at hN0; norm_num at hN0; have := hp.pos; omega
  have hbar0_ne0 : (z0.1 : ℝ) - (z0.2 : ℝ) * s2 ≠ 0 := by
    intro h0
    have hprod : ((z0.1 : ℝ) + (z0.2 : ℝ) * s2) * ((z0.1 : ℝ) - (z0.2 : ℝ) * s2) =
        (a0 : ℝ) ^ 2 - 2 * (b0 : ℝ) ^ 2 := by
      dsimp [z0]; push_cast
      have h1' : (|a0| : ℝ) ^ 2 = (a0 : ℝ) ^ 2 := by exact_mod_cast sq_abs a0
      have h2' : (|b0| : ℝ) ^ 2 = (b0 : ℝ) ^ 2 := by exact_mod_cast sq_abs b0
      linear_combination h1' - 2 * h2' - (|b0| : ℝ) ^ 2 * hs2_sq
    rw [h0, mul_zero] at hprod
    have hZ : a0 ^ 2 - 2 * b0 ^ 2 = 0 := by exact_mod_cast hprod.symm
    rw [hZ, abs_zero] at hN0; have := hp.pos; omega
  -- Pick `k : ℤ` so that `1 ≤ (x0 / |bar x0|) * (1 + s2)^(2*k) < (1 + s2)^2`!
  let R : ℝ := ((z0.1 : ℝ) + (z0.2 : ℝ) * s2) / |(z0.1 : ℝ) - (z0.2 : ℝ) * s2|
  have hR_pos : 0 < R := div_pos hx0_pos (abs_pos.mpr hbar0_ne0)
  let base : ℝ := (1 + s2) ^ 2
  have hbase_gt1 : 1 < base := by dsimp [base]; nlinarith [sqrt2_bounds.1]
  have hlog_pos : 0 < Real.log base := Real.log_pos hbase_gt1
  let k : ℤ := -⌊Real.log R / Real.log base⌋
  let z := stepPow k z0
  set u : ℤ := z.1
  set v : ℤ := z.2
  -- Verify `x := u + v√2 > 0`, `|u² - 2 v²| = p`, and `1 < x / |u - v√2| < (1 + √2)²`!
  have hx_pos : 0 < (u : ℝ) + (v : ℝ) * s2 := by
    have h := hstep_val k z0
    change (u : ℝ) + (v : ℝ) * s2 = _ at h
    rw [h]; exact mul_pos hx0_pos (zpow_pos (by linarith) k)
  have habs_1ms2 : |1 - s2| = (1 + s2)⁻¹ := by
    rw [abs_of_neg (by linarith [sqrt2_bounds.1])]
    exact eq_inv_of_mul_eq_one_left (by linear_combination hs2_sq)
  have hratio_eq : ((u : ℝ) + (v : ℝ) * s2) / |(u : ℝ) - (v : ℝ) * s2| = R * base ^ k := by
    have hv1 := hstep_val k z0
    have hb1 := hstep_bar k z0
    change (u : ℝ) + (v : ℝ) * s2 = _ at hv1
    change (u : ℝ) - (v : ℝ) * s2 = _ at hb1
    rw [hv1, hb1, abs_mul, abs_zpow, habs_1ms2, inv_zpow, div_mul_eq_div_div, div_inv_eq_mul]
    dsimp [R, base]
    rw [← zpow_natCast (1 + s2) 2, ← zpow_mul, mul_div_right_comm, mul_assoc, ← zpow_add₀ (by linarith)]
    congr 2; ring
  have hnorm_uv : |u ^ 2 - 2 * v ^ 2| = (p : ℤ) := by
    have hv1 := hstep_val k z0
    have hb1 := hstep_bar k z0
    change (u : ℝ) + (v : ℝ) * s2 = _ at hv1
    change (u : ℝ) - (v : ℝ) * s2 = _ at hb1
    have hprodR : ((u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2) =
        ((a0 : ℝ) ^ 2 - 2 * (b0 : ℝ) ^ 2) * (-1 : ℝ) ^ k := by
      have h1' : ((u : ℝ) + (v : ℝ) * s2) * ((u : ℝ) - (v : ℝ) * s2) = (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 := by
        linear_combination -(v : ℝ) ^ 2 * hs2_sq
      have h2' : ((z0.1 : ℝ) + (z0.2 : ℝ) * s2) * ((z0.1 : ℝ) - (z0.2 : ℝ) * s2) =
          (a0 : ℝ) ^ 2 - 2 * (b0 : ℝ) ^ 2 := by
        dsimp [z0]; push_cast
        have ha' : (|a0| : ℝ) ^ 2 = (a0 : ℝ) ^ 2 := by exact_mod_cast sq_abs a0
        have hb' : (|b0| : ℝ) ^ 2 = (b0 : ℝ) ^ 2 := by exact_mod_cast sq_abs b0
        linear_combination ha' - 2 * hb' - (|b0| : ℝ) ^ 2 * hs2_sq
      have h3' : (1 + s2) * (1 - s2) = -1 := by linear_combination -hs2_sq
      rw [← h1', hv1, hb1, mul_mul_mul_comm, h2', ← mul_zpow, h3']
    have habsR : |((u ^ 2 - 2 * v ^ 2 : ℤ) : ℝ)| = ((p : ℤ) : ℝ) := by
      push_cast; rw [hprodR, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
      exact_mod_cast hN0
    exact_mod_cast habsR
  have hlog_bounds : 0 ≤ Real.log (R * base ^ k) ∧ Real.log (R * base ^ k) < Real.log base := by
    have h1' : Real.log (R * base ^ k) = Real.log R + (k : ℝ) * Real.log base := by
      rw [Real.log_mul hR_pos.ne' (zpow_pos (by linarith) k).ne', Real.log_zpow]
    rw [h1']
    have hfl_le : (⌊Real.log R / Real.log base⌋ : ℝ) ≤ Real.log R / Real.log base := Int.floor_le _
    have hlt_fl : Real.log R / Real.log base < (⌊Real.log R / Real.log base⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hkR : (k : ℝ) = -(⌊Real.log R / Real.log base⌋ : ℝ) := by dsimp [k]; push_cast; rfl
    rw [hkR]
    have hmul1 : (⌊Real.log R / Real.log base⌋ : ℝ) * Real.log base ≤ Real.log R :=
      (le_div_iff₀ hlog_pos).mp hfl_le
    have hmul2 : Real.log R < ((⌊Real.log R / Real.log base⌋ : ℝ) + 1) * Real.log base :=
      (div_lt_iff₀ hlog_pos).mp hlt_fl
    constructor <;> linarith
  have hratio_ge1 : 1 ≤ ((u : ℝ) + (v : ℝ) * s2) / |(u : ℝ) - (v : ℝ) * s2| := by
    rw [hratio_eq]
    have hpos : 0 < R * base ^ k := mul_pos hR_pos (zpow_pos (by linarith) k)
    have := Real.exp_le_exp.mpr hlog_bounds.1
    simpa [Real.exp_zero, Real.exp_log hpos] using this
  have hratio_lt : ((u : ℝ) + (v : ℝ) * s2) / |(u : ℝ) - (v : ℝ) * s2| < base := by
    rw [hratio_eq]
    have hpos : 0 < R * base ^ k := mul_pos hR_pos (zpow_pos (by linarith) k)
    have := Real.exp_lt_exp.mpr hlog_bounds.2
    simpa [Real.exp_log hpos, Real.exp_log (by linarith : 0 < base)] using this
  have hbar_ne0 : (u : ℝ) - (v : ℝ) * s2 ≠ 0 := by
    intro h0
    have h1' : (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 = 0 := by
      have : ((u : ℝ) + (v : ℝ) * s2) * ((u : ℝ) - (v : ℝ) * s2) = (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 := by
        linear_combination -(v : ℝ) ^ 2 * hs2_sq
      rw [h0, mul_zero] at this; exact this.symm
    have hZ : u ^ 2 - 2 * v ^ 2 = 0 := by exact_mod_cast h1'
    rw [hZ, abs_zero] at hnorm_uv; have := hp.pos; omega
  have hu_ne0 : u ≠ 0 := by
    intro hu0; rw [hu0] at hnorm_uv; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub, abs_neg] at hnorm_uv
    have h2dvd : 2 ∣ p := by
      have : (2 : ℤ) * v ^ 2 = (p : ℤ) := by rw [abs_of_nonneg (by positivity)] at hnorm_uv; exact hnorm_uv
      have hN : 2 * v.natAbs ^ 2 = p := by
        have : (2 : ℤ) * (v.natAbs : ℤ) ^ 2 = (p : ℤ) := by simpa [sq_abs] using this
        exact_mod_cast this
      exact ⟨v.natAbs ^ 2, hN.symm⟩
    rcases (Nat.dvd_prime hp).mp h2dvd with h1' | h2' <;> omega
  have hv_ne0 : v ≠ 0 := by
    intro hv0; rw [hv0] at hnorm_uv; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero] at hnorm_uv
    have hN : u.natAbs ^ 2 = p := by
      have : (u.natAbs : ℤ) ^ 2 = (p : ℤ) := by
        rw [abs_of_nonneg (sq_nonneg u)] at hnorm_uv; simpa [sq_abs] using hnorm_uv
      exact_mod_cast this
    have hdvd : u.natAbs ∣ p := ⟨u.natAbs, by linarith [sq u.natAbs]⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1' | h2'
    · rw [h1'] at hN; have := hp.two_le; omega
    · rw [h2'] at hN; nlinarith [hp.two_le]
  have hratio_gt1 : 1 < ((u : ℝ) + (v : ℝ) * s2) / |(u : ℝ) - (v : ℝ) * s2| := by
    refine lt_of_le_of_ne hratio_ge1 ?_
    intro h1'
    have heq := (div_eq_one_iff_eq (abs_pos.mpr hbar_ne0).ne').mp h1'.symm
    rcases abs_cases ((u : ℝ) - (v : ℝ) * s2) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · rw [hpos] at heq
      have : (v : ℝ) = 0 := by nlinarith
      exact hv_ne0 (by exact_mod_cast this)
    · rw [hneg] at heq
      have : (u : ℝ) = 0 := by linarith
      exact hu_ne0 (by exact_mod_cast this)
  -- Step 2: Split on sign of `u - v√2` to construct `a, b, c, d ≥ 1`!
  have hfac_exists : ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ((a : ℝ) + (b : ℝ) * s2) * ((c : ℝ) + (d : ℝ) * s2) = (p : ℝ) * (1 + s2) := by
    have habs_pos : 0 < |(u : ℝ) - (v : ℝ) * s2| := abs_pos.mpr hbar_ne0
    have hgt_bar : |(u : ℝ) - (v : ℝ) * s2| < (u : ℝ) + (v : ℝ) * s2 :=
      (one_lt_div habs_pos).mp hratio_gt1
    have hlt_base : (u : ℝ) + (v : ℝ) * s2 < base * |(u : ℝ) - (v : ℝ) * s2| :=
      (div_lt_iff₀ habs_pos).mp hratio_lt
    by_cases hsign : 0 < (u : ℝ) - (v : ℝ) * s2
    · -- Case 1: `u - v√2 > 0` ⇒ `u² - 2v² = +p`, `u, v ≥ 1`, `u - 2v ≥ 1`, `u - v ≥ 1`!
      rw [abs_of_pos hsign] at hgt_bar hlt_base
      have hv_pos : 0 < v := by
        have : (0 : ℝ) < (v : ℝ) := by nlinarith
        exact_mod_cast this
      have hu_pos : 0 < u := by
        have : (0 : ℝ) < (u : ℝ) := by nlinarith
        exact_mod_cast this
      have hdiff_id : base * ((u : ℝ) - (v : ℝ) * s2) - ((u : ℝ) + (v : ℝ) * s2) =
          2 * (1 + s2) * ((u : ℝ) - 2 * (v : ℝ)) := by
        dsimp [base]; linear_combination ((u : ℝ) - 2 * (v : ℝ) - (v : ℝ) * s2) * hs2_sq
      have hu2v_pos : 0 < u - 2 * v := by
        have : (0 : ℝ) < (u : ℝ) - 2 * (v : ℝ) := by nlinarith
        have hZ : (0 : ℤ) < u - 2 * v := by exact_mod_cast this
        exact hZ
      have hnorm_pos : u ^ 2 - 2 * v ^ 2 = (p : ℤ) := by
        have hposR : (0 : ℝ) < (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 := by
          have : ((u : ℝ) + (v : ℝ) * s2) * ((u : ℝ) - (v : ℝ) * s2) = (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 := by
            linear_combination -(v : ℝ) ^ 2 * hs2_sq
          nlinarith
        have hposZ : 0 < u ^ 2 - 2 * v ^ 2 := by exact_mod_cast hposR
        rw [abs_of_pos hposZ] at hnorm_uv; exact hnorm_uv
      refine ⟨u.toNat, v.toNat, (u - 2 * v).toNat, (u - v).toNat,
        by omega, by omega, by omega, by omega, ?_⟩
      have h1' : (u.toNat : ℝ) = (u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have h2' : (v.toNat : ℝ) = (v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have h3' : ((u - 2 * v).toNat : ℝ) = (u : ℝ) - 2 * (v : ℝ) := by
        have := Int.toNat_of_nonneg (show 0 ≤ u - 2 * v by omega); exact_mod_cast this
      have h4' : ((u - v).toNat : ℝ) = (u : ℝ) - (v : ℝ) := by
        have := Int.toNat_of_nonneg (show 0 ≤ u - v by omega); exact_mod_cast this
      have hnormR : (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 = (p : ℝ) := by exact_mod_cast hnorm_pos
      rw [h1', h2', h3', h4']
      linear_combination (1 + s2) * hnormR + ((u : ℝ) * (v : ℝ) - (v : ℝ) ^ 2) * hs2_sq
    · -- Case 2: `u - v√2 < 0` ⇒ `2v² - u² = +p`, `u, v ≥ 1`, `v - u ≥ 1`, `2v - u ≥ 1`!
      have hneg : (u : ℝ) - (v : ℝ) * s2 < 0 := lt_of_le_of_ne (not_lt.mp hsign) hbar_ne0
      rw [abs_of_neg hneg] at hgt_bar hlt_base
      have hu_pos : 0 < u := by
        have : (0 : ℝ) < (u : ℝ) := by linarith
        exact_mod_cast this
      have hv_pos : 0 < v := by
        have : (0 : ℝ) < (v : ℝ) := by nlinarith
        exact_mod_cast this
      have hdiff_id : base * (-((u : ℝ) - (v : ℝ) * s2)) - ((u : ℝ) + (v : ℝ) * s2) =
          2 * (2 + s2) * ((v : ℝ) - (u : ℝ)) := by
        dsimp [base]; linear_combination ((2 * (v : ℝ) - (u : ℝ)) + (v : ℝ) * s2) * hs2_sq
      have hvu_pos : 0 < v - u := by
        have : (0 : ℝ) < (v : ℝ) - (u : ℝ) := by nlinarith
        exact_mod_cast this
      have hnorm_neg : 2 * v ^ 2 - u ^ 2 = (p : ℤ) := by
        have hnegR : (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 < 0 := by
          have : ((u : ℝ) + (v : ℝ) * s2) * ((u : ℝ) - (v : ℝ) * s2) = (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 := by
            linear_combination -(v : ℝ) ^ 2 * hs2_sq
          nlinarith
        have hnegZ : u ^ 2 - 2 * v ^ 2 < 0 := by exact_mod_cast hnegR
        rw [abs_of_neg hnegZ] at hnorm_uv; linarith
      refine ⟨u.toNat, v.toNat, (2 * v - u).toNat, (v - u).toNat,
        by omega, by omega, by omega, by omega, ?_⟩
      have h1' : (u.toNat : ℝ) = (u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have h2' : (v.toNat : ℝ) = (v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have h3' : ((2 * v - u).toNat : ℝ) = 2 * (v : ℝ) - (u : ℝ) := by
        have := Int.toNat_of_nonneg (show 0 ≤ 2 * v - u by omega); exact_mod_cast this
      have h4' : ((v - u).toNat : ℝ) = (v : ℝ) - (u : ℝ) := by
        have := Int.toNat_of_nonneg (show 0 ≤ v - u by omega); exact_mod_cast this
      have hnormR : 2 * (v : ℝ) ^ 2 - (u : ℝ) ^ 2 = (p : ℝ) := by exact_mod_cast hnorm_neg
      rw [h1', h2', h3', h4']
      linear_combination (1 + s2) * hnormR + ((v : ℝ) ^ 2 - (u : ℝ) * (v : ℝ)) * hs2_sq
  refine ⟨hfac_exists, ?_⟩
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hfac⟩ := hfac_exists
  let M := realSubmonoid N h1 hmul
  have hM : (⟨(a : ℝ) + (b : ℝ) * s2, lin_comb_mem h1 hmul hplus1 ha hb hs2_mem⟩ : M) *
      ⟨(c : ℝ) + (d : ℝ) * s2, lin_comb_mem h1 hmul hplus1 hc hd hs2_mem⟩ =
      ⟨(p : ℝ), mem_nat_of_plus1 h1 hplus1 p hp.pos⟩ *
      ⟨1 + s2, by rw [add_comm]; exact hplus1 _ hs2_mem⟩ := by
    apply Subtype.ext; exact hfac
  have hv := congr_arg (freeVal e iπ) hM
  rw [freeVal_mul, freeVal_mul, hv_eps] at hv
  have hva := hca a b ha hb
  have hvb := hca c d hc hd
  dsimp [s2] at hv
  omega

/-- **Theorem I5 (`x0_eq_sqrt2_isolates_B3b`):**
    Complete isolation of `x_0 = √2`:
    If `N ⊆ ℝ_{≥ 1}` is a free `+1`-closed multiplicative submonoid with minimum
    nontrivial element `x_0 = √2`, then `1 + √2` MUST factor as `π₁ * π₂` with
    two DISTINCT atoms `√2 < π₁ < π₂ < 1 + 1/√2` (Subcase B3b!), and the
    universal common atom `π ∈ {π₁, π₂}` of `√2` divides EVERY rational prime
    `p ≡ ±1 (mod 8)` in `N`. -/
theorem x0_eq_sqrt2_isolates_B3b (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hs2_mem : Real.sqrt 2 ∈ N) (hmin : ∀ y ∈ N, 1 < y → Real.sqrt 2 ≤ y) :
    ∃ (π₁ π₂ : ℝ) (iπ : I),
      IsAtomIn N π₁ ∧ IsAtomIn N π₂ ∧
      Real.sqrt 2 < π₁ ∧ π₁ < π₂ ∧ π₂ < 1 + Real.sqrt 2 / 2 ∧
      π₁ * π₂ = 1 + Real.sqrt 2 ∧
      ((freeAtom e iπ).val = π₁ ∨ (freeAtom e iπ).val = π₂) ∧
      (∀ (p : ℕ) (hp : Nat.Prime p), (p % 8 = 1 ∨ p % 8 = 7) →
        1 ≤ freeVal e iπ ⟨(p : ℝ), mem_nat_of_plus1 h1 hplus1 p hp.pos⟩) := by
  set s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := sqrt2_sq_eq
  have hs2_gt1 : 1 < s2 := by linarith [sqrt2_bounds.1]
  have hs2_atom : IsAtomIn N s2 := by
    refine ⟨hs2_mem, by linarith, fun u hu v hv huv => ?_⟩
    by_contra hne; push Not at hne
    have h1' : s2 ≤ u := hmin u hu (lt_of_le_of_ne (hge1 u hu) (Ne.symm hne.1))
    have h2' : s2 ≤ v := hmin v hv (lt_of_le_of_ne (hge1 v hv) (Ne.symm hne.2))
    nlinarith
  have h1ps2_mem : 1 + s2 ∈ N := by rw [add_comm]; exact hplus1 s2 hs2_mem
  -- Step 1: `1 + √2` is NOT an atom (Theorem D1 `sqrt2_atom_case_impossible`, since `3√2 - 3 < √2`!)
  have hnot_atom : ¬ IsAtomIn N (1 + s2) := by
    intro hatom
    exact sqrt2_atom_case_impossible N h1 hge1 hmul hplus1 e hs2_mem hatom (fun y hy hy1 => by
      have hge := hmin y hy hy1
      linarith [sqrt2_bounds.2])
  -- Step 2: Therefore `1 + √2 = u * v` with `u, v ∈ N` and `1 < u, 1 < v`!
  have hfac_uv : ∃ u ∈ N, ∃ v ∈ N, 1 < u ∧ 1 < v ∧ u * v = 1 + s2 := by
    by_contra hnone; push Not at hnone
    apply hnot_atom
    refine ⟨h1ps2_mem, by linarith, fun u hu v hv huv => ?_⟩
    by_contra hne; push Not at hne
    exact hnone u hu v hv (lt_of_le_of_ne (hge1 u hu) (Ne.symm hne.1))
      (lt_of_le_of_ne (hge1 v hv) (Ne.symm hne.2)) huv
  obtain ⟨u0, hu0N, v0, hv0N, hu0_gt1, hv0_gt1, huv0⟩ := hfac_uv
  -- Both `u0` and `v0` are ATOMS (else `1 + √2 ≥ (√2)^3 = 2√2 > 1 + √2`!)
  have h_isAtom_of_lt2 : ∀ w ∈ N, 1 < w → w < 2 → IsAtomIn N w := by
    intro w hw hw1 hw2
    refine ⟨hw, by linarith, fun a ha b hb hab => ?_⟩
    by_contra hne; push Not at hne
    have ha_ge : s2 ≤ a := hmin a ha (lt_of_le_of_ne (hge1 a ha) (Ne.symm hne.1))
    have hb_ge : s2 ≤ b := hmin b hb (lt_of_le_of_ne (hge1 b hb) (Ne.symm hne.2))
    nlinarith
  have hu0_ge : s2 ≤ u0 := hmin u0 hu0N hu0_gt1
  have hv0_ge : s2 ≤ v0 := hmin v0 hv0N hv0_gt1
  have hu0_lt2 : u0 < 2 := by nlinarith [sqrt2_bounds.1]
  have hv0_lt2 : v0 < 2 := by nlinarith [sqrt2_bounds.1]
  have hu0_atom : IsAtomIn N u0 := h_isAtom_of_lt2 u0 hu0N hu0_gt1 hu0_lt2
  have hv0_atom : IsAtomIn N v0 := h_isAtom_of_lt2 v0 hv0N hv0_gt1 hv0_lt2
  -- Order them as `π₁ ≤ π₂`
  have hord : ∃ π₁ π₂ : ℝ, IsAtomIn N π₁ ∧ IsAtomIn N π₂ ∧ s2 ≤ π₁ ∧ π₁ ≤ π₂ ∧ π₁ * π₂ = 1 + s2 := by
    by_cases hle : u0 ≤ v0
    · exact ⟨u0, v0, hu0_atom, hv0_atom, hu0_ge, hle, huv0⟩
    · exact ⟨v0, u0, hv0_atom, hu0_atom, hv0_ge, le_of_not_ge hle, by linarith⟩
  obtain ⟨π₁, π₂, hπ₁_atom, hπ₂_atom, hπ₁_ge, hπ₁_le, hπ_prod⟩ := hord
  obtain ⟨i1, hi1⟩ := exists_idx_of_isAtom e hπ₁_atom
  obtain ⟨i2, hi2⟩ := exists_idx_of_isAtom e hπ₂_atom
  have hi1_val : (freeAtom e i1).val = π₁ := congr_arg Subtype.val hi1
  have hi2_val : (freeAtom e i2).val = π₂ := congr_arg Subtype.val hi2
  -- Obtain common atom `iπ` of `√2` (Theorem A): it divides `1 + √2 = π₁ * π₂`, so `iπ ∈ {i1, i2}`!
  obtain ⟨iπ, hiπ_ca⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hs2_mem sqrt2_not_nat
  let M := realSubmonoid N h1 hmul
  have hM_eps : (⟨1 + s2, h1ps2_mem⟩ : M) = freeAtom e i1 * freeAtom e i2 := by
    apply Subtype.ext; change 1 + s2 = (freeAtom e i1).val * (freeAtom e i2).val
    rw [hi1_val, hi2_val, hπ_prod]
  have hiπ_mem : iπ = i1 ∨ iπ = i2 := by
    have h1' := hiπ_ca 1 1 (by omega) (by omega)
    have h1'' : (⟨(1 : ℕ) + (1 : ℕ) * s2, lin_comb_mem h1 hmul hplus1 (by omega) (by omega) hs2_mem⟩ : M) =
        ⟨1 + s2, h1ps2_mem⟩ := by apply Subtype.ext; simp
    rw [h1'', hM_eps, freeVal_mul] at h1'
    by_contra hne; push Not at hne
    rw [freeVal_freeAtom_ne e (Ne.symm hne.1), freeVal_freeAtom_ne e (Ne.symm hne.2)] at h1'
    omega
  -- Step 3: Rule out `π₁ = √2` (via Subcase B1 if `iπ = i1`, Subcase B2 if `iπ = i2`)!
  have hπ₁_gt : s2 < π₁ := by
    refine lt_of_le_of_ne hπ₁_ge ?_
    intro heq
    have hπ₂_eq : π₂ = 1 + s2 / 2 := by
      have h1' : s2 * π₂ = 1 + s2 := by rwa [← heq] at hπ_prod
      have h2' : s2 * (1 + s2 / 2) = 1 + s2 := by linear_combination hs2_sq / 2
      nlinarith
    have hca_eq : ∀ a b : ℕ, 0 < a → 0 < b →
        ∃ q ∈ N, (freeAtom e iπ).val * q = (a : ℝ) + (b : ℝ) * s2 := by
      intro a b ha hb
      have h1' := hiπ_ca a b ha hb
      have hq := div_atom_pow_mem_of_le hge1 e iπ 1 h1'
      refine ⟨((a : ℝ) + (b : ℝ) * s2) / (freeAtom e iπ).val, by simpa using hq, ?_⟩
      have hpos : 0 < (freeAtom e iπ).val := freeAtom_gt_one hge1 e iπ |> lt_trans zero_lt_one
      field_simp [hpos.ne']
    rcases hiπ_mem with rfl | rfl
    · -- Subcase B1 (`π(√2) = √2`)
      have hca' : ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, s2 * q = (a : ℝ) + (b : ℝ) * s2 := by
        intro a b ha hb; simpa [hi1_val, heq] using hca_eq a b ha hb
      have hgap : (1 + s2) / 2 ∉ N := by
        intro hmem; have := hmin _ hmem (by linarith [sqrt2_bounds.1]); linarith [sqrt2_bounds.2]
      exact sqrt2_subcase_B1_impossible N h1 hge1 hmul hplus1 e hs2_atom hca' hgap
    · -- Subcase B2 (`π(√2) = 1 + 1/√2`)
      have hca' : ∀ a b : ℕ, 0 < a → 0 < b →
          ∃ q ∈ N, (1 + s2 / 2) * q = (a : ℝ) + (b : ℝ) * s2 := by
        intro a b ha hb; simpa [hi2_val, hπ₂_eq] using hca_eq a b ha hb
      have hgap : 7 - 4 * s2 ∉ N := by
        intro hmem; have := hmin _ hmem (by linarith [sqrt2_bounds.2]); linarith [sqrt2_bounds.1]
      exact sqrt2_subcase_B2_impossible N h1 hge1 hmul hplus1 e hs2_mem (hπ₂_eq ▸ hπ₂_atom) hca' hgap
  -- Step 4: Rule out `π₁ = π₂` (via Subcase B3a)!
  have hπ₁_lt : π₁ < π₂ := by
    refine lt_of_le_of_ne hπ₁_le ?_
    intro heq
    have hsq : π₁ ^ 2 = 1 + s2 := calc
      π₁ ^ 2 = π₁ * π₁ := sq π₁
      _ = π₁ * π₂ := by rw [heq]
      _ = 1 + s2 := hπ_prod
    exact sqrt2_subcase_B3a_impossible N h1 hge1 hmul hplus1 e hs2_mem hπ₁_atom hsq
  have hπ₂_lt : π₂ < 1 + s2 / 2 := by
    have h1' : s2 * (1 + s2 / 2) = 1 + s2 := by linear_combination hs2_sq / 2
    nlinarith
  have hi1_ne_i2 : i1 ≠ i2 := by
    intro h; apply hπ₁_lt.ne
    exact hi1_val.symm.trans ((congr_arg (fun j => (freeAtom e j).val) h).trans hi2_val)
  -- Step 5: `v_{iπ}(1 + √2) = 1` (since `i1 ≠ i2`), so Theorem I4 gives `iπ ∣_N p` for ALL `p ≡ ±1 (mod 8)`!
  have hv_eps : freeVal e iπ ⟨1 + s2, h1ps2_mem⟩ = 1 := by
    rw [hM_eps, freeVal_mul]
    rcases hiπ_mem with rfl | rfl
    · rw [freeVal_freeAtom_self, freeVal_freeAtom_ne e hi1_ne_i2.symm]
    · rw [freeVal_freeAtom_ne e hi1_ne_i2, freeVal_freeAtom_self]
  refine ⟨π₁, π₂, iπ, hπ₁_atom, hπ₂_atom, hπ₁_gt, hπ₁_lt, hπ₂_lt, hπ_prod, ?_, ?_⟩
  · rcases hiπ_mem with rfl | rfl
    · exact Or.inl hi1_val
    · exact Or.inr hi2_val
  · intro p hp hmod
    exact (sqrt2_subcase_B3b_norm_cone_obstruction N h1 hge1 hmul hplus1 e hs2_mem
      (fun a b ha hb => hiπ_ca a b ha hb) hv_eps p hp hmod).2

end PrimeRoot
