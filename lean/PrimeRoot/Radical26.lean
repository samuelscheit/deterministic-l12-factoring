/-
  PrimeRoot/Radical26.lean
  ====================================================================
  Module 3 of Paper #5 (`PrimeRoot.*`):
  The Exact 26-Element Complex Pure-Radical `+1`-Theorem (Proof A:
  Galois Circle Intersection, Cyclotomic Totient Rigidity, Imaginary
  Quadratic Roots of Unity, Root-of-Unity Bijection, and `{2, 3}`
  Prime-Norm Support).

  Headline Theorems (Table 6 of Paper #5):
    1. `circle_intersection_card_le_two`: two distinct circles `|u| = R₁` and
       `|u + 1| = R₂` in `ℂ` intersect in at most `2` points, and any two
       distinct intersection points are non-real complex conjugates.
    2. `real_radical_plus1_empty`: `S_{+1} ∩ R_ℝ = ∅` (zero real non-rational
       pure radicals survive `+1`).
    3. `totient_le_two_iff`: for `k ≥ 1`, `φ(k) ≤ 2 ↔ k ∈ {1, 2, 3, 4, 6}`.
    4. `imag_quad_roots_of_unity`: for squarefree `D ≥ 1`,
       `|μ(ℚ(√(-D)))| ≥ 3 ↔ D ∈ {1, 3}`, with exact cardinalities `4` for `ℚ(i)`
       and `6` for `ℚ(√(-3))`.
    5. `sporadic_26_classification`: `S_{+1}` is finite of exact cardinality `26`,
       partitioned disjointly into `6` elements in `ℚ(i)` and `20` elements in
       `ℚ(√(-3))`.
    6. `sporadic_26_prime_support`: for every `z ∈ S_{+1}`, the rational norms
       `|z|²` and `|z + 1|²` have prime support inside `{2}` for `ℚ(i)` and
       inside `{2, 3}` for `ℚ(√(-3))` (zero primes `p ≥ 5`).
-/
module

public import PrimeRoot.Lattice
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PrimeRoot

/-! ### 1. Core Definitions: Pure Radicals, Sporadic `+1`-Locus, Imaginary Quadratic Fields -/

/-- The multiplicative group `R_ℂ = {z ∈ ℂˣ : ∃ m > 0, z^m ∈ ℚˣ}` of complex pure radicals. -/
def PureRadicalC : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ ∃ q : ℚ, q ≠ 0 ∧ z ^ m = (q : ℂ)}

/-- Real pure radicals `R_ℝ = R_ℂ ∩ ℝ`. -/
def PureRadicalR : Set ℂ :=
  {z ∈ PureRadicalC | z.im = 0}

/-- The sporadic `+1`-locus `S_{+1} = {z ∈ R_ℂ \ ℚˣ : z + 1 ∈ R_ℂ}`. -/
def Sporadic26Set : Set ℂ :=
  {z ∈ PureRadicalC | (∀ q : ℚ, z ≠ (q : ℂ)) ∧ z + 1 ∈ PureRadicalC}

/-- Canonical embedding of `ℚ(√(-D))` inside `ℂ`. -/
def quadFieldC (D : ℕ) : Set ℂ :=
  {z : ℂ | ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt D : ℂ)}

/-- Roots of unity lying inside a subset `K ⊆ ℂ`. -/
def rootsOfUnityIn (K : Set ℂ) : Set ℂ :=
  {ζ ∈ K | ∃ k : ℕ, 0 < k ∧ ζ ^ k = 1}

/-- The primitive sixth root of unity `ω₆ = (1 + i√3) / 2`. -/
noncomputable def omega6 : ℂ :=
  ((1 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- The primitive third root of unity `ω₃ = (-1 + i√3) / 2`. -/
noncomputable def omega3 : ℂ :=
  ((-1 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- The 3 nontrivial 4th roots of unity `μ(ℚ(i)) \ {1} = {-1, i, -i}`. -/
noncomputable def mu4Nontrivial : Finset ℂ :=
  {-1, Complex.I, -Complex.I}

/-- The 5 nontrivial 6th roots of unity `μ(ℚ(√(-3))) \ {1}`. -/
noncomputable def mu6Nontrivial : Finset ℂ :=
  {-1, omega6, omega3, -omega6, -omega3}

/-- The inverse bijection `(ζ, η) ↦ ζ(η - 1) / (ζ - η)` from root-of-unity pairs to `S_{+1}`. -/
noncomputable def sporadicMap (ζ η : ℂ) : ℂ :=
  ζ * (η - 1) / (ζ - η)

/-! ### 2. Headline Theorem 1: Circle Intersection Bound (`circle_intersection_card_le_two`) -/

/-- The intersection of the two circles `|u| = R₁` (centered at `0`) and
    `|u + 1| = R₂` (centered at `-1`) in `ℂ`. -/
def circleInter (R₁ R₂ : ℝ) : Set ℂ :=
  {u : ℂ | ‖u‖ = R₁ ∧ ‖u + 1‖ = R₂}

private theorem norm_add_one_sq (u : ℂ) :
    ‖u + 1‖ ^ 2 = ‖u‖ ^ 2 + 2 * u.re + 1 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

private theorem norm_sq_re_im (u : ℂ) :
    ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Headline Theorem 1 (`circle_intersection_card_le_two`):**
    Two Euclidean circles `{u ∈ ℂ : |u| = R₁}` and `{u ∈ ℂ : |u + 1| = R₂}`
    intersect in a finite set of cardinality at most `2`, and any two distinct
    intersection points are non-real complex conjugates. -/
theorem circle_intersection_card_le_two (R₁ R₂ : ℝ) :
    (circleInter R₁ R₂).Finite ∧
    (circleInter R₁ R₂).ncard ≤ 2 ∧
    (∀ u₁ ∈ circleInter R₁ R₂, ∀ u₂ ∈ circleInter R₁ R₂, u₁ ≠ u₂ →
      u₂ = starRingEnd ℂ u₁ ∧ u₁.im ≠ 0) := by
  set x₀ : ℝ := (R₂ ^ 2 - R₁ ^ 2 - 1) / 2
  set y₀ : ℝ := Real.sqrt (R₁ ^ 2 - x₀ ^ 2)
  have hre : ∀ u ∈ circleInter R₁ R₂, u.re = x₀ := by
    intro u hu
    have h1 : ‖u‖ = R₁ := hu.1
    have h2 : ‖u + 1‖ = R₂ := hu.2
    have hsq := norm_add_one_sq u
    rw [h1, h2] at hsq
    dsimp only [x₀]
    linarith
  have him_sq : ∀ u ∈ circleInter R₁ R₂, u.im ^ 2 = R₁ ^ 2 - x₀ ^ 2 := by
    intro u hu
    have h1 := hu.1
    have h2 := norm_sq_re_im u
    rw [h1, hre u hu] at h2
    linarith
  have hsub : circleInter R₁ R₂ ⊆ ({⟨x₀, y₀⟩, ⟨x₀, -y₀⟩} : Set ℂ) := by
    intro u hu
    have hnn : 0 ≤ R₁ ^ 2 - x₀ ^ 2 := by rw [← him_sq u hu]; positivity
    have hy : u.im ^ 2 = y₀ ^ 2 := by
      rw [him_sq u hu, Real.sq_sqrt hnn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hpos | hneg
    · left; exact Complex.ext (hre u hu) hpos
    · right; exact Complex.ext (hre u hu) hneg
  have hfin_pair : ({⟨x₀, y₀⟩, ⟨x₀, -y₀⟩} : Set ℂ).Finite := by simp
  have hfin : (circleInter R₁ R₂).Finite := hfin_pair.subset hsub
  have hcard : (circleInter R₁ R₂).ncard ≤ 2 := by
    calc
      (circleInter R₁ R₂).ncard
          ≤ ({⟨x₀, y₀⟩, ⟨x₀, -y₀⟩} : Set ℂ).ncard := Set.ncard_le_ncard hsub hfin_pair
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  refine ⟨hfin, hcard, ?_⟩
  intro u₁ hu₁ u₂ hu₂ hne
  have hre_eq : u₁.re = u₂.re := (hre u₁ hu₁).trans (hre u₂ hu₂).symm
  have him_eq : u₁.im ^ 2 = u₂.im ^ 2 := (him_sq u₁ hu₁).trans (him_sq u₂ hu₂).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_eq with hsame | hopp
  · exfalso; exact hne (Complex.ext hre_eq hsame)
  · have hconj : u₂ = starRingEnd ℂ u₁ := by
      apply Complex.ext
      · simp [hre_eq]
      · simp; linarith
    have him0 : u₁.im ≠ 0 := by
      intro h0
      apply hne
      apply Complex.ext hre_eq
      linarith
    exact ⟨hconj, him0⟩

/-! ### 3. Galois Circle-Intersection Quadratic Rigidity & `real_radical_plus1_empty` -/

/-- Every `z ∈ S_{+1}` is algebraic of exact degree `2` over `ℚ`, non-real,
    with rational trace `z + conj z ∈ ℚ` and rational norm `z * conj z ∈ ℚ`. -/
theorem sporadic_quadratic_structure {z : ℂ} (hz : z ∈ Sporadic26Set) :
    z.im ≠ 0 ∧
    (minpoly ℚ z).natDegree = 2 ∧
    (∃ c₁ c₀ : ℚ, z + starRingEnd ℂ z = (-c₁ : ℂ) ∧ z * starRingEnd ℂ z = (c₀ : ℂ)) := by
  rcases hz with ⟨⟨hz0, m, hm_pos, a, ha0, hzm⟩, hzQ, ⟨hw0, n, hn_pos, b, hb0, hwn⟩⟩
  -- Polynomials annihilating z
  let P₁ : Polynomial ℚ := Polynomial.X ^ m - Polynomial.C a
  have hP₁_monic : P₁.Monic := Polynomial.monic_X_pow_sub_C a hm_pos.ne'
  have hP₁_eval : Polynomial.aeval z P₁ = 0 := by
    simp [P₁, hzm]
  have hz_int : IsIntegral ℚ z := ⟨P₁, hP₁_monic, hP₁_eval⟩
  let P₂ : Polynomial ℚ := (Polynomial.X + 1) ^ n - Polynomial.C b
  have hP₂_eval : Polynomial.aeval z P₂ = 0 := by
    simp [P₂, hwn]
  set p := minpoly ℚ z
  have hp_irr : Irreducible p := minpoly.irreducible hz_int
  have hp_monic : p.Monic := minpoly.monic hz_int
  have hp_sep : p.Separable := hp_irr.separable
  have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos hz_int
  have hp_ge2 : 2 ≤ p.natDegree := by
    by_contra hlt
    have hdeg1 : p.natDegree = 1 := by omega
    have hpeq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
      have hlc : p.coeff 1 = 1 := by
        rw [← hdeg1]; exact hp_monic.leadingCoeff
      rw [hlc] at h1
      simpa using h1
    have hroot : Polynomial.aeval z p = 0 := minpoly.aeval ℚ z
    rw [hpeq] at hroot
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at hroot
    exact hzQ (-p.coeff 0) (by push_cast; linear_combination hroot)
  -- Roots of p in ℂ lie in circleInter ‖z‖ ‖z + 1‖
  let pC : Polynomial ℂ := p.map (algebraMap ℚ ℂ)
  have hpC_monic : pC.Monic := hp_monic.map (algebraMap ℚ ℂ)
  have hpC_ne : pC ≠ 0 := hpC_monic.ne_zero
  have hpC_deg : pC.natDegree = p.natDegree := hp_monic.natDegree_map (algebraMap ℚ ℂ)
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hpC_sep : pC.Separable := hp_sep.map
  have hpC_nodup : pC.roots.Nodup := Polynomial.nodup_roots hpC_sep
  have hpC_card : pC.roots.toFinset.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hpC_nodup, ← hpC_splits.natDegree_eq_card_roots, hpC_deg]
  have hroots_sub : (pC.roots.toFinset : Set ℂ) ⊆ circleInter ‖z‖ ‖z + 1‖ := by
    intro u hu
    have hu_root : pC.IsRoot u := (Polynomial.mem_roots hpC_ne).mp (Multiset.mem_toFinset.mp hu)
    have hdvd1 : p ∣ P₁ := minpoly.dvd ℚ z hP₁_eval
    have hdvd2 : p ∣ P₂ := minpoly.dvd ℚ z hP₂_eval
    have hu1 : (P₁.map (algebraMap ℚ ℂ)).IsRoot u := by
      rcases Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd1 with ⟨q, hq⟩
      rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hu_root.eq_zero, zero_mul]
    have hu2 : (P₂.map (algebraMap ℚ ℂ)).IsRoot u := by
      rcases Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd2 with ⟨q, hq⟩
      rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hu_root.eq_zero, zero_mul]
    have hum : u ^ m = (a : ℂ) := by
      simp only [P₁, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_ratCast] at hu1
      exact sub_eq_zero.mp hu1
    have hun : (u + 1) ^ n = (b : ℂ) := by
      simp only [P₂, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
        Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one,
        Polynomial.eval₂_C, eq_ratCast] at hu2
      exact sub_eq_zero.mp hu2
    constructor
    · have hnorm_pow : ‖u‖ ^ m = ‖z‖ ^ m := by
        rw [← norm_pow, ← norm_pow, hum, hzm]
      exact (pow_left_inj₀ (norm_nonneg u) (norm_nonneg z) hm_pos.ne').mp hnorm_pow
    · have hnorm_pow : ‖u + 1‖ ^ n = ‖z + 1‖ ^ n := by
        rw [← norm_pow, ← norm_pow, hun, hwn]
      exact (pow_left_inj₀ (norm_nonneg (u + 1)) (norm_nonneg (z + 1)) hn_pos.ne').mp hnorm_pow
  have ⟨hfin_ci, hcard_ci, hconj_ci⟩ := circle_intersection_card_le_two ‖z‖ ‖z + 1‖
  have hp_le2 : p.natDegree ≤ 2 := by
    have hncard : (pC.roots.toFinset : Set ℂ).ncard = p.natDegree := by
      rw [Set.ncard_coe_finset, hpC_card]
    calc
      p.natDegree = (pC.roots.toFinset : Set ℂ).ncard := hncard.symm
      _ ≤ (circleInter ‖z‖ ‖z + 1‖).ncard := Set.ncard_le_ncard hroots_sub hfin_ci
      _ ≤ 2 := hcard_ci
  have hp_deg2 : p.natDegree = 2 := le_antisymm hp_le2 hp_ge2
  -- Extract a second distinct root u₂ ≠ z
  have hz_mem_roots : z ∈ pC.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpC_ne, Polynomial.IsRoot,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ z
  have h1lt : 1 < pC.roots.toFinset.card := by omega
  obtain ⟨u₂, hu₂_mem, hu₂_ne⟩ := Finset.exists_mem_ne h1lt z
  have hz_ci : z ∈ circleInter ‖z‖ ‖z + 1‖ := ⟨rfl, rfl⟩
  have hu₂_ci : u₂ ∈ circleInter ‖z‖ ‖z + 1‖ := hroots_sub hu₂_mem
  have ⟨hu₂_conj, hz_im⟩ := hconj_ci z hz_ci u₂ hu₂_ci hu₂_ne.symm
  -- Explicit degree-2 equation p = X^2 + c₁ X + c₀ over ℚ
  refine ⟨hz_im, hp_deg2, p.coeff 1, p.coeff 0, ?_⟩
  have hp_eq : p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
    ext k
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp [show p.coeff 2 = 1 from by rw [← hp_deg2]; exact hp_monic.leadingCoeff]
    · have hgt : p.natDegree < k + 3 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have heval_z : z ^ 2 + (p.coeff 1 : ℂ) * z + (p.coeff 0 : ℂ) = 0 := by
    have h0 : Polynomial.aeval z p = 0 := minpoly.aeval ℚ z
    rw [hp_eq] at h0
    simpa using h0
  have heval_u₂ : (starRingEnd ℂ z) ^ 2 + (p.coeff 1 : ℂ) * starRingEnd ℂ z +
      (p.coeff 0 : ℂ) = 0 := by
    have h0 : pC.IsRoot (starRingEnd ℂ z) := by
      rw [← hu₂_conj]
      exact (Polynomial.mem_roots hpC_ne).mp (Multiset.mem_toFinset.mp hu₂_mem)
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, hp_eq] at h0
    simpa using h0
  have hdiff : (z - starRingEnd ℂ z) * (z + starRingEnd ℂ z + (p.coeff 1 : ℂ)) = 0 := by
    linear_combination heval_z - heval_u₂
  have hsub_ne : z - starRingEnd ℂ z ≠ 0 := by
    intro h0
    have him0 : (z - starRingEnd ℂ z).im = 0 := by rw [h0]; simp
    simp at him0
    exact hz_im (by linarith)
  have htr : z + starRingEnd ℂ z = (-(p.coeff 1) : ℂ) := by
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact absurd h1 hsub_ne
    · linear_combination h2
  have hnm : z * starRingEnd ℂ z = (p.coeff 0 : ℂ) := by
    have h1 : starRingEnd ℂ z = -(p.coeff 1 : ℂ) - z := by linear_combination htr
    rw [h1]
    linear_combination -heval_z
  exact ⟨htr, hnm⟩

/-- **Headline Theorem 2 (`real_radical_plus1_empty`):**
    No real non-rational pure radical survives `+1`: `S_{+1} ∩ R_ℝ = ∅`. -/
theorem real_radical_plus1_empty :
    Sporadic26Set ∩ PureRadicalR = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz hreal
  exact (sporadic_quadratic_structure hz).1 hreal.2

/-! ### 4. Headline Theorem 3: Cyclotomic Totient Rigidity (`totient_le_two_iff`) -/

/-- **Headline Theorem 3 (`totient_le_two_iff`):**
    For `k ≥ 1`, `φ(k) ≤ 2` if and only if `k ∈ {1, 2, 3, 4, 6}`. -/
theorem totient_le_two_iff (k : ℕ) (hk : 0 < k) :
    Nat.totient k ≤ 2 ↔ k ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  constructor
  · intro hle
    have hpos : 0 < Nat.totient k := Nat.totient_pos.mpr hk
    have hno_big_prime : ∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ 3 := by
      intro p hp hdvd
      have hd : Nat.totient p ∣ Nat.totient k := Nat.totient_dvd_of_dvd hdvd
      have hp_le : p - 1 ≤ Nat.totient k := by
        rw [← Nat.totient_prime hp]
        exact Nat.le_of_dvd hpos hd
      omega
    have hnot8 : ¬ (8 ∣ k) := by
      intro hdvd
      have hd : Nat.totient 8 ∣ Nat.totient k := Nat.totient_dvd_of_dvd hdvd
      have h4 : 4 ≤ Nat.totient k := by
        have ht8 : Nat.totient 8 = 4 := by decide
        rw [← ht8]; exact Nat.le_of_dvd hpos hd
      omega
    have hnot9 : ¬ (9 ∣ k) := by
      intro hdvd
      have hd : Nat.totient 9 ∣ Nat.totient k := Nat.totient_dvd_of_dvd hdvd
      have h6 : 6 ≤ Nat.totient k := by
        have ht9 : Nat.totient 9 = 6 := by decide
        rw [← ht9]; exact Nat.le_of_dvd hpos hd
      omega
    have hnot12 : ¬ (12 ∣ k) := by
      intro hdvd
      have hd : Nat.totient 12 ∣ Nat.totient k := Nat.totient_dvd_of_dvd hdvd
      have h4 : 4 ≤ Nat.totient k := by
        have ht12 : Nat.totient 12 = 4 := by decide
        rw [← ht12]; exact Nat.le_of_dvd hpos hd
      omega
    -- Every prime factor of k is 2 or 3, so k ∣ 2^2 * 3^1 = 12
    have hdvd12 : k ∣ 12 := by
      rw [← Nat.factorization_le_iff_dvd hk.ne' (by norm_num : (12 : ℕ) ≠ 0)]
      intro p
      by_cases hp : Nat.Prime p
      · by_cases hpk : p ∣ k
        · have hp3 : p ≤ 3 := hno_big_prime p hp hpk
          have hp23 : p = 2 ∨ p = 3 := by
            have := hp.two_le; omega
          rcases hp23 with rfl | rfl
          · have hlt3 : k.factorization 2 < 3 := by
              by_contra hge
              push Not at hge
              have h23 : 2 ^ 3 ∣ k := (hp.pow_dvd_iff_le_factorization hk.ne').mpr hge
              exact hnot8 (by simpa using h23)
            have h12 : (12 : ℕ).factorization 2 = 2 := by
              rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
                Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
                Nat.Prime.factorization_pow Nat.prime_two,
                Nat.Prime.factorization Nat.prime_three]
              simp
            omega
          · have hlt2 : k.factorization 3 < 2 := by
              by_contra hge
              push Not at hge
              have h32 : 3 ^ 2 ∣ k := (hp.pow_dvd_iff_le_factorization hk.ne').mpr hge
              exact hnot9 (by simpa using h32)
            have h12 : (12 : ℕ).factorization 3 = 1 := by
              rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
                Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
                Nat.Prime.factorization_pow Nat.prime_two,
                Nat.Prime.factorization Nat.prime_three]
              simp
            omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hpk]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime k hp]; exact Nat.zero_le _
    have hk_le12 : k ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd12
    have hk_ne12 : k ≠ 12 := fun h => hnot12 (by subst h; exact dvd_refl 12)
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 := by
      interval_cases k
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · exfalso; norm_num at hdvd12
      · right; right; right; right; rfl
      · exfalso; norm_num at hdvd12
      · exfalso; norm_num at hdvd12
      · exfalso; norm_num at hdvd12
      · exfalso; norm_num at hdvd12
      · exfalso; norm_num at hdvd12
      · exact absurd rfl hk_ne12
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hmem
    fin_cases hmem <;> decide

/-! ### 5. Classification of Degree-`≤ 2` Roots of Unity in `ℂ` -/

private theorem omega6_sq : omega6 ^ 2 - omega6 + 1 = 0 := by
  unfold omega6
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf
  rw [Complex.I_sq, h3]
  ring

private theorem omega3_sq : omega3 ^ 2 + omega3 + 1 = 0 := by
  unfold omega3
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf
  rw [Complex.I_sq, h3]
  ring

private theorem omega6_pow_three : omega6 ^ 3 = -1 := by
  linear_combination (omega6 + 1) * omega6_sq

private theorem omega6_pow_six : omega6 ^ 6 = 1 := by
  calc omega6 ^ 6 = (omega6 ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [omega6_pow_three]
    _ = 1 := by ring

private theorem omega3_pow_three : omega3 ^ 3 = 1 := by
  linear_combination (omega3 - 1) * omega3_sq

private theorem conj_omega6 : starRingEnd ℂ omega6 = -omega3 := by
  unfold omega6 omega3
  simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

private theorem conj_omega3 : starRingEnd ℂ omega3 = -omega6 := by
  unfold omega6 omega3
  simp only [map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat]
  ring

private theorem omega6_mul_neg_omega3 : omega6 * (-omega3) = 1 := by
  unfold omega6 omega3
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf
  rw [Complex.I_sq, h3]
  ring

private theorem root_of_unity_deg_le_two {ζ : ℂ}
    (hrou : ∃ k : ℕ, 0 < k ∧ ζ ^ k = 1)
    (hquad : ∃ q : ℚ, ζ ^ 2 - (q : ℂ) * ζ + 1 = 0) :
    ζ = 1 ∨ ζ = -1 ∨ ζ = Complex.I ∨ ζ = -Complex.I ∨
    ζ = omega6 ∨ ζ = omega3 ∨ ζ = -omega6 ∨ ζ = -omega3 := by
  classical
  obtain ⟨k, hk_def⟩ : ∃ k, k = Nat.find hrou := ⟨_, rfl⟩
  have hk_spec : 0 < k ∧ ζ ^ k = 1 := hk_def ▸ Nat.find_spec hrou
  have hk_pos : 0 < k := hk_spec.1
  have hprim : IsPrimitiveRoot ζ k := by
    refine ⟨hk_spec.2, fun l hl => ?_⟩
    by_contra hndvd
    have hmod_pos : 0 < l % k := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hmod_lt : l % k < k := Nat.mod_lt l hk_pos
    have hpow : ζ ^ (l % k) = 1 := by
      have hdiv := Nat.div_add_mod l k
      have h1 : ζ ^ (k * (l / k) + l % k) = 1 := by rw [hdiv]; exact hl
      rw [pow_add, pow_mul, hk_spec.2, one_pow, one_mul] at h1
      exact h1
    exact Nat.find_min hrou (hk_def ▸ hmod_lt) ⟨hmod_pos, hpow⟩
  rcases hquad with ⟨q, hq⟩
  let Q : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C q * Polynomial.X + 1
  have hQ_eval : Polynomial.aeval ζ Q = 0 := by
    simpa [Q] using hq
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h2 : Q.coeff 2 = 0 := by rw [h0]; simp
    have h2' : Q.coeff 2 = 1 := by
      simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    linarith
  have hQ_deg : Q.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow (R := ℚ)]
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X]; norm_num)
  have hmp : Polynomial.cyclotomic k ℚ = minpoly ℚ ζ :=
    Polynomial.cyclotomic_eq_minpoly_rat hprim hk_pos
  have hphi_le : Nat.totient k ≤ 2 := by
    rw [← Polynomial.natDegree_cyclotomic k ℚ, hmp]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ ζ hQ_eval) hQ_ne).trans hQ_deg
  have hk_mem := (totient_le_two_iff k hk_pos).mp hphi_le
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hk_mem
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · -- k = 1
    left; simpa using hk_spec.2
  · -- k = 2
    have hsq : (ζ - 1) * (ζ + 1) = 0 := by
      have h2 : ζ ^ 2 = 1 := hk_spec.2
      linear_combination h2
    rcases mul_eq_zero.mp hsq with h1 | h2
    · left; linear_combination h1
    · right; left; linear_combination h2
  · -- k = 3
    have h3 : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
      have h : ζ ^ 3 = 1 := hk_spec.2
      linear_combination h
    rcases mul_eq_zero.mp h3 with h1 | h2
    · left; linear_combination h1
    · have hfac : (ζ - omega3) * (ζ - (-omega6)) = 0 := by
        have hsum : omega3 + (-omega6) = -1 := by unfold omega3 omega6; ring
        have hprod : omega3 * (-omega6) = 1 := by
          have := omega6_mul_neg_omega3; linear_combination this
        linear_combination h2 - ζ * hsum + hprod
      rcases mul_eq_zero.mp hfac with ha | hb
      · right; right; right; right; right; left; linear_combination ha
      · right; right; right; right; right; right; left; linear_combination hb
  · -- k = 4
    have h4 : (ζ - 1) * (ζ + 1) * (ζ - Complex.I) * (ζ + Complex.I) = 0 := by
      have h : ζ ^ 4 = 1 := hk_spec.2
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination h - (ζ ^ 2 - 1) * hI
    rcases mul_eq_zero.mp h4 with h123 | h4'
    · rcases mul_eq_zero.mp h123 with h12 | h3'
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; linear_combination h1
        · right; left; linear_combination h2
      · right; right; left; linear_combination h3'
    · right; right; right; left; linear_combination h4'
  · -- k = 6
    have h6 : (ζ ^ 3 - 1) * (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by
      have h : ζ ^ 6 = 1 := hk_spec.2
      linear_combination h
    rcases mul_eq_zero.mp h6 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have h3' : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h3' with ha | hb
        · left; linear_combination ha
        · have hfac : (ζ - omega3) * (ζ - (-omega6)) = 0 := by
            have hsum : omega3 + (-omega6) = -1 := by unfold omega3 omega6; ring
            have hprod : omega3 * (-omega6) = 1 := by
              have := omega6_mul_neg_omega3; linear_combination this
            linear_combination hb - ζ * hsum + hprod
          rcases mul_eq_zero.mp hfac with hc | hd
          · right; right; right; right; right; left; linear_combination hc
          · right; right; right; right; right; right; left; linear_combination hd
      · right; left; linear_combination h2
    · have hfac : (ζ - omega6) * (ζ - (-omega3)) = 0 := by
        have hsum : omega6 + (-omega3) = 1 := by unfold omega6 omega3; ring
        have hprod : omega6 * (-omega3) = 1 := omega6_mul_neg_omega3
        linear_combination h3 - ζ * hsum + hprod
      rcases mul_eq_zero.mp hfac with ha | hb
      · right; right; right; right; left; linear_combination ha
      · right; right; right; right; right; right; right; linear_combination hb

/-! ### 6. Headline Theorem 4: Imaginary Quadratic Roots of Unity (`imag_quad_roots_of_unity`) -/

private theorem squarefree_eq_of_mul_sq {D c : ℕ} (hD_sf : Squarefree D) (hD_pos : 0 < D)
    (hc_sf : Squarefree c) (hc_pos : 0 < c)
    (h : ∃ b : ℚ, (D : ℚ) * b ^ 2 = (c : ℚ)) : D = c := by
  rcases h with ⟨b, hb⟩
  have hb_ne : b ≠ 0 := by
    intro h0; rw [h0] at hb; simp at hb; exact hc_pos.ne' (by exact_mod_cast hb.symm)
  have hnat : D * b.num.natAbs ^ 2 = c * b.den ^ 2 := by
    have hq : ((D * b.num.natAbs ^ 2 : ℕ) : ℚ) = ((c * b.den ^ 2 : ℕ) : ℚ) := by
      have hnum : (b.num.natAbs : ℚ) ^ 2 = (b.num : ℚ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      have hden0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
      have hb_eq : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
      rw [hb_eq, div_pow] at hb
      push_cast
      rw [hnum]
      field_simp at hb ⊢
      linarith
    exact_mod_cast hq
  have hnum0 : b.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hb_ne)
  have hden0 : b.den ≠ 0 := b.pos.ne'
  have hfac : D.factorization = c.factorization := by
    ext p
    by_cases hp : Nat.Prime p
    · have hsfD : D.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : p ^ 2 ∣ D := (hp.pow_dvd_iff_le_factorization hD_pos.ne').mpr (by omega)
        exact hp.not_isUnit (hD_sf p (by simpa [sq] using h2))
      have hsfc : c.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : p ^ 2 ∣ c := (hp.pow_dvd_iff_le_factorization hc_pos.ne').mpr (by omega)
        exact hp.not_isUnit (hc_sf p (by simpa [sq] using h2))
      have hEq : (D * b.num.natAbs ^ 2).factorization p = (c * b.den ^ 2).factorization p := by
        rw [hnat]
      rw [Nat.factorization_mul hD_pos.ne' (pow_ne_zero 2 hnum0),
          Nat.factorization_mul hc_pos.ne' (pow_ne_zero 2 hden0),
          add_apply, add_apply,
          Nat.factorization_pow, Nat.factorization_pow,
          smul_apply, smul_apply] at hEq
      simp only [smul_eq_mul] at hEq
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime D hp,
          Nat.factorization_eq_zero_of_not_prime c hp]
  exact Nat.factorization_inj hD_pos.ne' hc_pos.ne' hfac

private theorem irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  have hnsq : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨r, hr⟩
    have : r ≤ 2 := by nlinarith
    interval_cases r <;> omega
  simpa using (irrational_sqrt_natCast_iff (n := 3)).mpr hnsq

private theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private theorem mu4_roots_eq :
    rootsOfUnityIn (quadFieldC 1) = ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  ext ζ
  constructor
  · rintro ⟨⟨a, b, rfl⟩, ⟨k, hk, hpow⟩⟩
    simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one] at hpow ⊢
    have hnorm1 : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = 1 := by
      have h1 : ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ k = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp (by simpa using h1)
    have hab : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 1 := by
      have hsq := norm_sq_re_im ((a : ℂ) + (b : ℂ) * Complex.I)
      rw [hnorm1] at hsq
      simp at hsq
      linarith
    have hquad : ∃ q : ℚ, ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 -
        (q : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) + 1 = 0 := by
      refine ⟨2 * a, ?_⟩
      have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
      push_cast
      ring_nf
      rw [Complex.I_sq]
      linear_combination -habC
    rcases root_of_unity_deg_le_two ⟨k, hk, hpow⟩ hquad with
      h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · exfalso
      have him := congr_arg Complex.im h
      simp [omega6] at him
      exact irrational_sqrt_three ⟨2 * b, by push_cast; linarith⟩
    · exfalso
      have him := congr_arg Complex.im h
      simp [omega3] at him
      exact irrational_sqrt_three ⟨2 * b, by push_cast; linarith⟩
    · exfalso
      have him := congr_arg Complex.im h
      simp [omega6] at him
      exact irrational_sqrt_three ⟨-2 * b, by push_cast; linarith⟩
    · exfalso
      have him := congr_arg Complex.im h
      simp [omega3] at him
      exact irrational_sqrt_three ⟨-2 * b, by push_cast; linarith⟩
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 0, by simp⟩, 1, by norm_num, by simp⟩
    · exact ⟨⟨-1, 0, by simp⟩, 2, by norm_num, by norm_num⟩
    · exact ⟨⟨0, 1, by simp⟩, 4, by norm_num, by simp⟩
    · exact ⟨⟨0, -1, by push_cast; simp⟩, 4, by norm_num, by
        calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by ring⟩

private theorem mu6_roots_eq :
    rootsOfUnityIn (quadFieldC 3) =
      ({1, -1, omega6, omega3, -omega6, -omega3} : Set ℂ) := by
  ext ζ
  constructor
  · rintro ⟨⟨a, b, rfl⟩, ⟨k, hk, hpow⟩⟩
    simp only [Nat.cast_ofNat] at hpow ⊢
    have hnorm1 : ‖(a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt 3 : ℂ)‖ = 1 := by
      have h1 : ‖((a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt 3 : ℂ))‖ ^ k = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp (by simpa using h1)
    have hab : (a : ℝ) ^ 2 + 3 * (b : ℝ) ^ 2 = 1 := by
      have hsq := norm_sq_re_im ((a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt 3 : ℂ))
      rw [hnorm1] at hsq
      simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ratCast_im, Complex.I_im, mul_one, sub_zero, Complex.ofReal_re, zero_mul,
        Complex.ofReal_im, add_zero, Complex.add_im, Complex.mul_im, mul_zero, add_zero,
        zero_add, one_pow] at hsq
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hquad : ∃ q : ℚ, ((a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 -
        (q : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt 3 : ℂ)) + 1 = 0 := by
      refine ⟨2 * a, ?_⟩
      have habC : (a : ℂ) ^ 2 + 3 * (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
      have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      push_cast
      ring_nf
      rw [Complex.I_sq, h3]
      linear_combination -habC
    rcases root_of_unity_deg_le_two ⟨k, hk, hpow⟩ hquad with
      h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · exfalso
      have him := congr_arg Complex.im h
      simp at him
      exact irrational_sqrt_three ⟨b⁻¹, by
        have hb0 : (b : ℝ) ≠ 0 := by intro h0; rw [h0, zero_mul] at him; linarith
        push_cast; field_simp; linarith⟩
    · exfalso
      have him := congr_arg Complex.im h
      simp at him
      exact irrational_sqrt_three ⟨-b⁻¹, by
        have hb0 : (b : ℝ) ≠ 0 := by intro h0; rw [h0, zero_mul] at him; linarith
        push_cast; field_simp; linarith⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 0, by simp⟩, 1, by norm_num, by simp⟩
    · exact ⟨⟨-1, 0, by simp⟩, 2, by norm_num, by norm_num⟩
    · exact ⟨⟨1 / 2, 1 / 2, by unfold omega6; push_cast; ring⟩, 6, by norm_num, omega6_pow_six⟩
    · exact ⟨⟨-1 / 2, 1 / 2, by unfold omega3; push_cast; ring⟩, 3, by norm_num, omega3_pow_three⟩
    · exact ⟨⟨-1 / 2, -1 / 2, by unfold omega6; push_cast; ring⟩, 3, by norm_num, by
        calc (-omega6) ^ 3 = -(omega6 ^ 3) := by ring
          _ = 1 := by rw [omega6_pow_three]; ring⟩
    · exact ⟨⟨1 / 2, -1 / 2, by unfold omega3; push_cast; ring⟩, 6, by norm_num, by
        calc (-omega3) ^ 6 = (omega3 ^ 3) ^ 2 := by ring
          _ = 1 := by rw [omega3_pow_three]; ring⟩

private theorem mu_other_roots_eq {D : ℕ} (hD_sf : Squarefree D) (hD_pos : 0 < D)
    (hD1 : D ≠ 1) (hD3 : D ≠ 3) :
    rootsOfUnityIn (quadFieldC D) = ({1, -1} : Set ℂ) := by
  ext ζ
  constructor
  · rintro ⟨⟨a, b, rfl⟩, ⟨k, hk, hpow⟩⟩
    have hnorm1 : ‖(a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt D : ℂ)‖ = 1 := by
      have h1 : ‖((a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt D : ℂ))‖ ^ k = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp (by simpa using h1)
    have hDsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
    have hab : (a : ℝ) ^ 2 + (D : ℝ) * (b : ℝ) ^ 2 = 1 := by
      have hsq := norm_sq_re_im ((a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt D : ℂ))
      rw [hnorm1] at hsq
      simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ratCast_im, Complex.I_im, mul_one, sub_zero, Complex.ofReal_re, zero_mul,
        Complex.ofReal_im, add_zero, Complex.add_im, Complex.mul_im, mul_zero, add_zero,
        zero_add, one_pow] at hsq
      nlinarith
    have hquad : ∃ q : ℚ, ((a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt D : ℂ)) ^ 2 -
        (q : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I * (Real.sqrt D : ℂ)) + 1 = 0 := by
      refine ⟨2 * a, ?_⟩
      have habC : (a : ℂ) ^ 2 + (D : ℂ) * (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
      have hDC : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by exact_mod_cast hDsq
      push_cast
      ring_nf
      rw [Complex.I_sq, hDC]
      linear_combination -habC
    rcases root_of_unity_deg_le_two ⟨k, hk, hpow⟩ hquad with
      h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · exfalso
      have him := congr_arg Complex.im h
      simp at him
      have hsq : ((b : ℝ) * Real.sqrt D) ^ 2 = 1 := by rw [him]; norm_num
      have hEq : (D : ℝ) * (b : ℝ) ^ 2 = 1 := by nlinarith [hsq, hDsq]
      have hEqQ : (D : ℚ) * b ^ 2 = (1 : ℕ) := by exact_mod_cast hEq
      exact hD1 (squarefree_eq_of_mul_sq hD_sf hD_pos squarefree_one (by norm_num) ⟨b, hEqQ⟩)
    · exfalso
      have him := congr_arg Complex.im h
      simp at him
      have hsq : ((b : ℝ) * Real.sqrt D) ^ 2 = 1 := by rw [him]; norm_num
      have hEq : (D : ℝ) * (b : ℝ) ^ 2 = 1 := by nlinarith [hsq, hDsq]
      have hEqQ : (D : ℚ) * b ^ 2 = (1 : ℕ) := by exact_mod_cast hEq
      exact hD1 (squarefree_eq_of_mul_sq hD_sf hD_pos squarefree_one (by norm_num) ⟨b, hEqQ⟩)
    · exfalso
      have him := congr_arg Complex.im h
      simp [omega6] at him
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : ((b : ℝ) * Real.sqrt D) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by rw [him]
      have hEq : (D : ℝ) * (2 * (b : ℝ)) ^ 2 = 3 := by nlinarith [hsq, h3, hDsq]
      have hEqQ : (D : ℚ) * (2 * b) ^ 2 = (3 : ℕ) := by exact_mod_cast hEq
      exact hD3 (squarefree_eq_of_mul_sq hD_sf hD_pos Nat.prime_three.squarefree (by norm_num)
        ⟨2 * b, hEqQ⟩)
    · exfalso
      have him := congr_arg Complex.im h
      simp [omega3] at him
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : ((b : ℝ) * Real.sqrt D) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by rw [him]
      have hEq : (D : ℝ) * (2 * (b : ℝ)) ^ 2 = 3 := by nlinarith [hsq, h3, hDsq]
      have hEqQ : (D : ℚ) * (2 * b) ^ 2 = (3 : ℕ) := by exact_mod_cast hEq
      exact hD3 (squarefree_eq_of_mul_sq hD_sf hD_pos Nat.prime_three.squarefree (by norm_num)
        ⟨2 * b, hEqQ⟩)
    · exfalso
      have him := congr_arg Complex.im h
      simp [omega6] at him
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : ((b : ℝ) * Real.sqrt D) ^ 2 = (-(Real.sqrt 3 / 2)) ^ 2 := by rw [him]
      have hEq : (D : ℝ) * (2 * (b : ℝ)) ^ 2 = 3 := by nlinarith [hsq, h3, hDsq]
      have hEqQ : (D : ℚ) * (2 * b) ^ 2 = (3 : ℕ) := by exact_mod_cast hEq
      exact hD3 (squarefree_eq_of_mul_sq hD_sf hD_pos Nat.prime_three.squarefree (by norm_num)
        ⟨2 * b, hEqQ⟩)
    · exfalso
      have him := congr_arg Complex.im h
      simp [omega3] at him
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : ((b : ℝ) * Real.sqrt D) ^ 2 = (-(Real.sqrt 3 / 2)) ^ 2 := by rw [him]
      have hEq : (D : ℝ) * (2 * (b : ℝ)) ^ 2 = 3 := by nlinarith [hsq, h3, hDsq]
      have hEqQ : (D : ℚ) * (2 * b) ^ 2 = (3 : ℕ) := by exact_mod_cast hEq
      exact hD3 (squarefree_eq_of_mul_sq hD_sf hD_pos Nat.prime_three.squarefree (by norm_num)
        ⟨2 * b, hEqQ⟩)
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨⟨1, 0, by simp⟩, 1, by norm_num, by simp⟩
    · exact ⟨⟨-1, 0, by simp⟩, 2, by norm_num, by norm_num⟩

private theorem card_mu4_roots : (rootsOfUnityIn (quadFieldC 1)).ncard = 4 := by
  rw [mu4_roots_eq]
  have h1 : (1 : ℂ) ∉ ({-1, Complex.I, -Complex.I} : Set ℂ) := by
    simp [Complex.ext_iff]; norm_num
  have h2 : (-1 : ℂ) ∉ ({Complex.I, -Complex.I} : Set ℂ) := by
    simp [Complex.ext_iff]
  have h3 : Complex.I ∉ ({-Complex.I} : Set ℂ) := by
    simp [Complex.ext_iff]; norm_num
  rw [Set.ncard_insert_of_notMem h1 (by simp),
      Set.ncard_insert_of_notMem h2 (by simp),
      Set.ncard_insert_of_notMem h3 (by simp),
      Set.ncard_singleton]

private theorem card_mu6_roots : (rootsOfUnityIn (quadFieldC 3)).ncard = 6 := by
  rw [mu6_roots_eq]
  have hs := sqrt3_pos
  have h1 : (1 : ℂ) ∉ ({-1, omega6, omega3, -omega6, -omega3} : Set ℂ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ext_iff, omega6, omega3]
    push Not; refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h <;> linarith
  have h2 : (-1 : ℂ) ∉ ({omega6, omega3, -omega6, -omega3} : Set ℂ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ext_iff, omega6, omega3]
    push Not; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h <;> linarith
  have h3 : omega6 ∉ ({omega3, -omega6, -omega3} : Set ℂ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ext_iff, omega6, omega3]
    push Not
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp at h; linarith
    · intro h; simp at h; linarith
    · intro _ h; simp at h; linarith
  have h4 : omega3 ∉ ({-omega6, -omega3} : Set ℂ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ext_iff, omega6, omega3]
    push Not
    refine ⟨?_, ?_⟩
    · intro _ h; simp at h; linarith
    · intro h; simp at h; linarith
  have h5 : -omega6 ∉ ({-omega3} : Set ℂ) := by
    simp only [Set.mem_singleton_iff, Complex.ext_iff, omega6, omega3]
    intro h; have := h.1; simp at this; linarith
  rw [Set.ncard_insert_of_notMem h1 (by simp),
      Set.ncard_insert_of_notMem h2 (by simp),
      Set.ncard_insert_of_notMem h3 (by simp),
      Set.ncard_insert_of_notMem h4 (by simp),
      Set.ncard_insert_of_notMem h5 (by simp),
      Set.ncard_singleton]

/-- **Headline Theorem 4 (`imag_quad_roots_of_unity`):**
    For squarefree `D ≥ 1`, `|μ(ℚ(√(-D)))| ≥ 3 ↔ D ∈ {1, 3}`, with exact
    cardinalities `|μ(ℚ(i))| = 4` and `|μ(ℚ(√(-3)))| = 6`. -/
theorem imag_quad_roots_of_unity :
    (∀ D : ℕ, Squarefree D → 1 ≤ D →
      (3 ≤ (rootsOfUnityIn (quadFieldC D)).ncard ↔ D = 1 ∨ D = 3)) ∧
    (rootsOfUnityIn (quadFieldC 1)).ncard = 4 ∧
    (rootsOfUnityIn (quadFieldC 3)).ncard = 6 := by
  refine ⟨?_, card_mu4_roots, card_mu6_roots⟩
  intro D hD_sf hD1
  constructor
  · intro hge
    by_contra hne
    push Not at hne
    rw [mu_other_roots_eq hD_sf hD1 hne.1 hne.2] at hge
    have hle : ({1, -1} : Set ℂ).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    omega
  · rintro (rfl | rfl)
    · rw [card_mu4_roots]; norm_num
    · rw [card_mu6_roots]; norm_num

/-! ### 7. Headline Theorem 5: Exact 26-Element Classification (`sporadic_26_classification`) -/

private theorem mu4Nontrivial_card : mu4Nontrivial.card = 3 := by
  unfold mu4Nontrivial
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [Complex.ext_iff]; norm_num
  · simp [Complex.ext_iff]

private theorem mu6Nontrivial_card : mu6Nontrivial.card = 5 := by
  unfold mu6Nontrivial
  have hs := sqrt3_pos
  have h1 : (-1 : ℂ) ∉ ({omega6, omega3, -omega6, -omega3} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff, omega6, omega3]
    push Not; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h <;> linarith
  have h2 : omega6 ∉ ({omega3, -omega6, -omega3} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff, omega6, omega3]
    push Not
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp at h; linarith
    · intro h; simp at h; linarith
    · intro _ h; simp at h; linarith
  have h3 : omega3 ∉ ({-omega6, -omega3} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff, omega6, omega3]
    push Not
    refine ⟨?_, ?_⟩
    · intro _ h; simp at h; linarith
    · intro h; simp at h; linarith
  have h4 : -omega6 ∉ ({-omega3} : Finset ℂ) := by
    simp only [Finset.mem_singleton, Complex.ext_iff, omega6, omega3]
    intro h; have := h.1; simp at this; linarith
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
      Finset.card_singleton]

private theorem mem_mu4_props {ξ : ℂ} (hξ : ξ ∈ mu4Nontrivial) :
    ξ ≠ 1 ∧ ξ ≠ 0 ∧ starRingEnd ℂ ξ = ξ⁻¹ ∧ ξ ^ 4 = 1 ∧
    ξ ∈ quadFieldC 1 ∧ (‖1 - ξ‖ ^ 2 = 2 ∨ ‖1 - ξ‖ ^ 2 = 4) := by
  simp only [mu4Nontrivial, Finset.mem_insert, Finset.mem_singleton] at hξ
  rcases hξ with rfl | rfl | rfl
  · refine ⟨by norm_num, by norm_num, by simp, by norm_num, ⟨-1, 0, by simp⟩, Or.inr ?_⟩
    rw [norm_sq_re_im]; norm_num
  · refine ⟨by simp [Complex.ext_iff], Complex.I_ne_zero, by simp, by simp,
      ⟨0, 1, by simp⟩, Or.inl ?_⟩
    rw [norm_sq_re_im]; simp; norm_num
  · refine ⟨by simp [Complex.ext_iff], neg_ne_zero.mpr Complex.I_ne_zero, by simp,
      by calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by ring,
      ⟨0, -1, by push_cast; simp⟩, Or.inl ?_⟩
    rw [norm_sq_re_im]; simp; norm_num

private theorem mem_mu6_props {ξ : ℂ} (hξ : ξ ∈ mu6Nontrivial) :
    ξ ≠ 1 ∧ ξ ≠ 0 ∧ starRingEnd ℂ ξ = ξ⁻¹ ∧ ξ ^ 6 = 1 ∧
    ξ ∈ quadFieldC 3 ∧ (‖1 - ξ‖ ^ 2 = 1 ∨ ‖1 - ξ‖ ^ 2 = 3 ∨ ‖1 - ξ‖ ^ 2 = 4) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [mu6Nontrivial, Finset.mem_insert, Finset.mem_singleton] at hξ
  rcases hξ with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, by norm_num, by simp, by norm_num, ⟨-1, 0, by simp⟩, Or.inr (Or.inr ?_)⟩
    rw [norm_sq_re_im]; norm_num
  · have hne0 : omega6 ≠ 0 := by intro h; have := congr_arg Complex.im h; simp [omega6] at this
    refine ⟨by intro h; have := congr_arg Complex.im h; simp [omega6] at this,
      hne0, ?_, omega6_pow_six, ⟨1 / 2, 1 / 2, by unfold omega6; push_cast; ring⟩, Or.inl ?_⟩
    · rw [conj_omega6]; exact (inv_eq_of_mul_eq_one_right omega6_mul_neg_omega3).symm
    · rw [norm_sq_re_im]; simp [omega6]; nlinarith
  · have hne0 : omega3 ≠ 0 := by intro h; have := congr_arg Complex.im h; simp [omega3] at this
    refine ⟨by intro h; have := congr_arg Complex.im h; simp [omega3] at this,
      hne0, ?_, by calc omega3 ^ 6 = (omega3 ^ 3) ^ 2 := by ring
        _ = 1 := by rw [omega3_pow_three]; ring,
      ⟨-1 / 2, 1 / 2, by unfold omega3; push_cast; ring⟩, Or.inr (Or.inl ?_)⟩
    · rw [conj_omega3]
      have hm : omega3 * (-omega6) = 1 := by linear_combination omega6_mul_neg_omega3
      exact (inv_eq_of_mul_eq_one_right hm).symm
    · rw [norm_sq_re_im]; simp [omega3]; nlinarith
  · have hne0 : -omega6 ≠ 0 := by intro h; have := congr_arg Complex.im h; simp [omega6] at this
    refine ⟨by intro h; have := congr_arg Complex.im h; simp [omega6] at this,
      hne0, ?_, by calc (-omega6) ^ 6 = omega6 ^ 6 := by ring
        _ = 1 := omega6_pow_six,
      ⟨-1 / 2, -1 / 2, by unfold omega6; push_cast; ring⟩, Or.inr (Or.inl ?_)⟩
    · rw [map_neg, conj_omega6, neg_neg]
      have hm : (-omega6) * omega3 = 1 := by linear_combination omega6_mul_neg_omega3
      exact (inv_eq_of_mul_eq_one_right hm).symm
    · rw [norm_sq_re_im]; simp [omega6]; nlinarith
  · have hne0 : -omega3 ≠ 0 := by intro h; have := congr_arg Complex.im h; simp [omega3] at this
    refine ⟨by intro h; have := congr_arg Complex.im h; simp [omega3] at this,
      hne0, ?_, by calc (-omega3) ^ 6 = (omega3 ^ 3) ^ 2 := by ring
        _ = 1 := by rw [omega3_pow_three]; ring,
      ⟨1 / 2, -1 / 2, by unfold omega3; push_cast; ring⟩, Or.inl ?_⟩
    · rw [map_neg, conj_omega3, neg_neg]
      have hm : (-omega3) * omega6 = 1 := by linear_combination omega6_mul_neg_omega3
      exact (inv_eq_of_mul_eq_one_right hm).symm
    · rw [norm_sq_re_im]; simp [omega3]; nlinarith

private theorem quadFieldC_sub {D : ℕ} {x y : ℂ} (hx : x ∈ quadFieldC D) (hy : y ∈ quadFieldC D) :
    x - y ∈ quadFieldC D := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ - a₂, b₁ - b₂, ?_⟩; push_cast; ring

private theorem quadFieldC_mul {D : ℕ} {x y : ℂ} (hx : x ∈ quadFieldC D) (hy : y ∈ quadFieldC D) :
    x * y ∈ quadFieldC D := by
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  have hDC : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg D)
  refine ⟨a₁ * a₂ - (D : ℚ) * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
  push_cast
  ring_nf
  rw [Complex.I_sq, hDC]
  ring

private theorem quadFieldC_div {D : ℕ} {x y : ℂ} (hx : x ∈ quadFieldC D) (hy : y ∈ quadFieldC D)
    (hy0 : y ≠ 0) : x / y ∈ quadFieldC D := by
  rcases hy with ⟨a₂, b₂, rfl⟩
  have hDsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have hnorm_pos : 0 < (a₂ : ℝ) ^ 2 + (D : ℝ) * (b₂ : ℝ) ^ 2 := by
    have hsq := norm_sq_re_im ((a₂ : ℂ) + (b₂ : ℂ) * Complex.I * (Real.sqrt D : ℂ))
    have hpos : 0 < ‖(a₂ : ℂ) + (b₂ : ℂ) * Complex.I * (Real.sqrt D : ℂ)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hy0) 2
    simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ratCast_im, Complex.I_im, mul_one, sub_zero, Complex.ofReal_re, zero_mul,
      Complex.ofReal_im, add_zero, Complex.add_im, Complex.mul_im, mul_zero, add_zero,
      zero_add] at hsq
    nlinarith
  let den : ℚ := a₂ ^ 2 + (D : ℚ) * b₂ ^ 2
  have hden0 : (den : ℂ) ≠ 0 := by
    have hR : (den : ℝ) ≠ 0 := by
      have : (den : ℝ) = (a₂ : ℝ) ^ 2 + (D : ℝ) * (b₂ : ℝ) ^ 2 := by push_cast [den]; ring
      linarith
    exact_mod_cast hR
  have hinv : ((a₂ : ℂ) + (b₂ : ℂ) * Complex.I * (Real.sqrt D : ℂ))⁻¹ =
      ((a₂ / den : ℚ) : ℂ) + ((-b₂ / den : ℚ) : ℂ) * Complex.I * (Real.sqrt D : ℂ) := by
    have hDC : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by exact_mod_cast hDsq
    have hden_eq : ((den : ℂ)) = (a₂ : ℂ) ^ 2 + (D : ℂ) * (b₂ : ℂ) ^ 2 := by
      push_cast [den]; ring
    apply inv_eq_of_mul_eq_one_right
    have hnum : ((a₂ : ℂ) + (b₂ : ℂ) * Complex.I * (Real.sqrt D : ℂ)) *
        ((a₂ : ℂ) - (b₂ : ℂ) * Complex.I * (Real.sqrt D : ℂ)) = (den : ℂ) := by
      rw [hden_eq]; ring_nf; rw [Complex.I_sq, hDC]; ring
    calc
      ((a₂ : ℂ) + (b₂ : ℂ) * Complex.I * (Real.sqrt D : ℂ)) *
        (((a₂ / den : ℚ) : ℂ) + ((-b₂ / den : ℚ) : ℂ) * Complex.I * (Real.sqrt D : ℂ))
          = (((a₂ : ℂ) + (b₂ : ℂ) * Complex.I * (Real.sqrt D : ℂ)) *
              ((a₂ : ℂ) - (b₂ : ℂ) * Complex.I * (Real.sqrt D : ℂ))) / (den : ℂ) := by
            push_cast; ring
      _ = (den : ℂ) / (den : ℂ) := by rw [hnum]
      _ = 1 := div_self hden0
  rw [div_eq_mul_inv, hinv]
  exact quadFieldC_mul hx ⟨a₂ / den, -b₂ / den, rfl⟩

private theorem quadFieldC_norm_sq_rat {D : ℕ} {z : ℂ} (hz : z ∈ quadFieldC D) :
    ∃ q : ℚ, (q : ℝ) = ‖z‖ ^ 2 := by
  rcases hz with ⟨a, b, rfl⟩
  refine ⟨a ^ 2 + (D : ℚ) * b ^ 2, ?_⟩
  rw [norm_sq_re_im]
  have hDsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ratCast_im, Complex.I_im, mul_one, sub_zero, Complex.ofReal_re, zero_mul,
    Complex.ofReal_im, add_zero, Complex.add_im, Complex.mul_im, mul_zero, add_zero, zero_add]
  push_cast
  nlinarith

/-- Sufficiency of the bijection `(ζ, η) ↦ ζ(η - 1)/(ζ - η)`:
    for any distinct `ζ, η ∈ μ(K) \ {1}` (`K ∈ {ℚ(i), ℚ(√(-3))}`), the image lies
    in `S_{+1} ∩ K` and recovers `(ζ, η)` uniquely via `(z/z̄, (z+1)/(z̄+1))`. -/
private theorem sporadicMap_mem {D k : ℕ} (hk : 0 < k) {ζ η : ℂ}
    (hζ_ne1 : ζ ≠ 1) (hζ0 : ζ ≠ 0) (hζc : starRingEnd ℂ ζ = ζ⁻¹) (hζk : ζ ^ k = 1)
    (hζK : ζ ∈ quadFieldC D)
    (hη_ne1 : η ≠ 1) (hη0 : η ≠ 0) (hηc : starRingEnd ℂ η = η⁻¹) (hηk : η ^ k = 1)
    (hηK : η ∈ quadFieldC D)
    (hne : ζ ≠ η) :
    let z := sporadicMap ζ η
    z ∈ Sporadic26Set ∧ z ∈ quadFieldC D ∧
    z / starRingEnd ℂ z = ζ ∧ (z + 1) / starRingEnd ℂ (z + 1) = η := by
  dsimp only
  set z := sporadicMap ζ η
  have hsub0 : ζ - η ≠ 0 := sub_ne_zero.mpr hne
  have hη10 : η - 1 ≠ 0 := sub_ne_zero.mpr hη_ne1
  have hζ10 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne1
  have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero hζ0 hη10) hsub0
  have hw_eq : z + 1 = η * (ζ - 1) / (ζ - η) := by
    simp only [z, sporadicMap]
    field_simp [hsub0]
    ring
  have hw0 : z + 1 ≠ 0 := by
    rw [hw_eq]; exact div_ne_zero (mul_ne_zero hη0 hζ10) hsub0
  have hz_conj : starRingEnd ℂ z = ζ⁻¹ * z := by
    simp only [z, sporadicMap, map_div₀, map_mul, map_sub, map_one, hζc, hηc]
    have hsub_inv : ζ⁻¹ - η⁻¹ ≠ 0 := by
      intro h0; exact hne (inv_injective (sub_eq_zero.mp h0))
    field_simp [hζ0, hη0, hsub0, hsub_inv]
    ring
  have hw_conj : starRingEnd ℂ (z + 1) = η⁻¹ * (z + 1) := by
    rw [hw_eq]
    simp only [map_div₀, map_mul, map_sub, map_one, hζc, hηc]
    have hsub_inv : ζ⁻¹ - η⁻¹ ≠ 0 := by
      intro h0; exact hne (inv_injective (sub_eq_zero.mp h0))
    field_simp [hζ0, hη0, hsub0, hsub_inv]
    ring
  have hratio_z : z / starRingEnd ℂ z = ζ := by
    rw [hz_conj]; field_simp [hz0, hζ0]
  have hratio_w : (z + 1) / starRingEnd ℂ (z + 1) = η := by
    rw [hw_conj]; field_simp [hw0, hη0]
  have h1K : (1 : ℂ) ∈ quadFieldC D := ⟨1, 0, by simp⟩
  have hzK : z ∈ quadFieldC D :=
    quadFieldC_div (quadFieldC_mul hζK (quadFieldC_sub hηK h1K)) (quadFieldC_sub hζK hηK) hsub0
  have hwK : z + 1 ∈ quadFieldC D := by
    rw [hw_eq]
    exact quadFieldC_div (quadFieldC_mul hηK (quadFieldC_sub hζK h1K)) (quadFieldC_sub hζK hηK) hsub0
  -- z^(2k) = (‖z‖^2)^k ∈ ℚˣ and (z+1)^(2k) = (‖z+1‖^2)^k ∈ ℚˣ
  have hz_rad : z ∈ PureRadicalC := by
    obtain ⟨q, hq⟩ := quadFieldC_norm_sq_rat hzK
    have hq_pos : 0 < (q : ℝ) := by rw [hq]; exact pow_pos (norm_pos_iff.mpr hz0) 2
    have hq_ne : q ≠ 0 := by intro h0; rw [h0] at hq_pos; simp at hq_pos
    have hz_mul_c : z * starRingEnd ℂ z = (q : ℂ) := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, ← hq]; norm_cast
    have hz_sq : z ^ 2 = ζ * (q : ℂ) := by
      rw [← hz_mul_c, hz_conj]; field_simp [hζ0]
    refine ⟨hz0, 2 * k, by omega, q ^ k, pow_ne_zero k hq_ne, ?_⟩
    rw [pow_mul, hz_sq, mul_pow, hζk, one_mul]
    push_cast; rfl
  have hw_rad : z + 1 ∈ PureRadicalC := by
    obtain ⟨q, hq⟩ := quadFieldC_norm_sq_rat hwK
    have hq_pos : 0 < (q : ℝ) := by rw [hq]; exact pow_pos (norm_pos_iff.mpr hw0) 2
    have hq_ne : q ≠ 0 := by intro h0; rw [h0] at hq_pos; simp at hq_pos
    have hw_mul_c : (z + 1) * starRingEnd ℂ (z + 1) = (q : ℂ) := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, ← hq]; norm_cast
    have hw_sq : (z + 1) ^ 2 = η * (q : ℂ) := by
      rw [← hw_mul_c, hw_conj]; field_simp [hη0]
    refine ⟨hw0, 2 * k, by omega, q ^ k, pow_ne_zero k hq_ne, ?_⟩
    rw [pow_mul, hw_sq, mul_pow, hηk, one_mul]
    push_cast; rfl
  have hz_notQ : ∀ q : ℚ, z ≠ (q : ℂ) := by
    intro q hq
    have hc : starRingEnd ℂ z = z := by rw [hq]; simp
    rw [hc, div_self hz0] at hratio_z
    exact hζ_ne1 hratio_z.symm
  exact ⟨⟨hz_rad, hz_notQ, hw_rad⟩, hzK, hratio_z, hratio_w⟩

/-- Off-diagonal ordered pairs `(ζ, η)` with `ζ ≠ η` in a `Finset ℂ`. -/
noncomputable def offDiagPairs (S : Finset ℂ) : Finset (ℂ × ℂ) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2)

private theorem offDiagPairs_card (S : Finset ℂ) :
    (offDiagPairs S).card = S.card * (S.card - 1) := by
  classical
  have hpart : S ×ˢ S = offDiagPairs S ∪ S.diag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_product, Finset.mem_union, offDiagPairs, Finset.mem_filter,
      Finset.mem_diag]
    by_cases h : a = b <;> simp [h]
  have hdisj : Disjoint (offDiagPairs S) S.diag := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [offDiagPairs, Finset.mem_filter] at h1
    simp only [Finset.mem_diag] at h2
    exact h1.2 h2.2
  have hdiag_card : S.diag.card = S.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab; exact (Finset.mem_diag.mp hab).1
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      have hb1 := (Finset.mem_diag.mp h1).2
      have hb2 := (Finset.mem_diag.mp h2).2
      exact Prod.ext heq (hb1.symm.trans (heq.trans hb2))
    · intro a ha; exact ⟨(a, a), Finset.mem_diag.mpr ⟨ha, rfl⟩, rfl⟩
  have hcard := congr_arg Finset.card hpart
  rw [Finset.card_product, Finset.card_union_of_disjoint hdisj, hdiag_card] at hcard
  cases h : S.card with
  | zero => rw [h] at hcard; omega
  | succ m =>
    rw [h] at hcard
    have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

/-- The 6 sporadic solutions in `ℚ(i)`. -/
noncomputable def sporadicQi : Finset ℂ :=
  (offDiagPairs mu4Nontrivial).image (fun p => sporadicMap p.1 p.2)

/-- The 20 sporadic solutions in `ℚ(√(-3))`. -/
noncomputable def sporadicQ3 : Finset ℂ :=
  (offDiagPairs mu6Nontrivial).image (fun p => sporadicMap p.1 p.2)

private theorem sporadicQi_card : sporadicQi.card = 6 := by
  unfold sporadicQi
  rw [Finset.card_image_of_injOn]
  · rw [offDiagPairs_card, mu4Nontrivial_card]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [offDiagPairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have h1 := mem_mu4_props hp₁.1.1
    have h2 := mem_mu4_props hp₁.1.2
    have h3 := mem_mu4_props hp₂.1.1
    have h4 := mem_mu4_props hp₂.1.2
    have hm₁ := sporadicMap_mem (D := 1) (k := 4) (by norm_num)
      h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 hp₁.2
    have hm₂ := sporadicMap_mem (D := 1) (k := 4) (by norm_num)
      h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1
      h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 hp₂.2
    dsimp only at heq
    apply Prod.ext
    · rw [← hm₁.2.2.1, heq, hm₂.2.2.1]
    · rw [← hm₁.2.2.2, heq, hm₂.2.2.2]

private theorem sporadicQ3_card : sporadicQ3.card = 20 := by
  unfold sporadicQ3
  rw [Finset.card_image_of_injOn]
  · rw [offDiagPairs_card, mu6Nontrivial_card]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [offDiagPairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have h1 := mem_mu6_props hp₁.1.1
    have h2 := mem_mu6_props hp₁.1.2
    have h3 := mem_mu6_props hp₂.1.1
    have h4 := mem_mu6_props hp₂.1.2
    have hm₁ := sporadicMap_mem (D := 3) (k := 6) (by norm_num)
      h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 hp₁.2
    have hm₂ := sporadicMap_mem (D := 3) (k := 6) (by norm_num)
      h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1
      h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 hp₂.2
    dsimp only at heq
    apply Prod.ext
    · rw [← hm₁.2.2.1, heq, hm₂.2.2.1]
    · rw [← hm₁.2.2.2, heq, hm₂.2.2.2]

/-- Necessity: every `z ∈ S_{+1}` belongs to `sporadicQi ∪ sporadicQ3`. -/
private theorem mem_sporadic_imp_mem_union {z : ℂ} (hz : z ∈ Sporadic26Set) :
    z ∈ sporadicQi ∨ z ∈ sporadicQ3 := by
  have ⟨hz_im, _, c₁, c₀, htr, hnm⟩ := sporadic_quadratic_structure hz
  rcases hz with ⟨⟨hz0, m, hm_pos, a, ha0, hzm⟩, hzQ, ⟨hw0, n, hn_pos, b, hb0, hwn⟩⟩
  obtain ⟨ζ, hζ_def⟩ : ∃ ζ, ζ = z / starRingEnd ℂ z := ⟨_, rfl⟩
  obtain ⟨η, hη_def⟩ : ∃ η, η = (z + 1) / starRingEnd ℂ (z + 1) := ⟨_, rfl⟩
  have hzc0 : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have hwc0 : starRingEnd ℂ (z + 1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw0
  have hζm : ζ ^ m = 1 := by
    rw [hζ_def, div_pow, ← map_pow, hzm, map_ratCast,
      div_self (by exact_mod_cast ha0 : (a : ℂ) ≠ 0)]
  have hηn : η ^ n = 1 := by
    rw [hη_def, div_pow, ← map_pow, hwn, map_ratCast,
      div_self (by exact_mod_cast hb0 : (b : ℂ) ≠ 0)]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [hζ_def] at h1
    have hzc : z = starRingEnd ℂ z := (div_eq_one_iff_eq hzc0).mp h1
    have him := congr_arg Complex.im hzc
    simp at him; exact hz_im (by linarith)
  have hη_ne1 : η ≠ 1 := by
    intro h1
    rw [hη_def] at h1
    have hwc : z + 1 = starRingEnd ℂ (z + 1) := (div_eq_one_iff_eq hwc0).mp h1
    have him := congr_arg Complex.im hwc
    simp at him; exact hz_im (by linarith)
  have hζη_ne : ζ ≠ η := by
    intro heq
    rw [hζ_def, hη_def] at heq
    have h1 : z * starRingEnd ℂ (z + 1) = (z + 1) * starRingEnd ℂ z :=
      (div_eq_div_iff hzc0 hwc0).mp heq
    simp only [map_add, map_one] at h1
    have hzc : z = starRingEnd ℂ z := by linear_combination h1
    have him := congr_arg Complex.im hzc
    simp at him; exact hz_im (by linarith)
  have hz_eq_map : z = sporadicMap ζ η := by
    unfold sporadicMap
    have hsub0 : ζ - η ≠ 0 := sub_ne_zero.mpr hζη_ne
    have h1 : z = ζ * starRingEnd ℂ z := (div_eq_iff hzc0).mp hζ_def.symm
    have h2 : z + 1 = η * (starRingEnd ℂ z + 1) := by
      have := (div_eq_iff hwc0).mp hη_def.symm
      simpa [map_add, map_one] using this
    field_simp [hsub0]
    linear_combination -η * h1 + ζ * h2
  -- Show ζ and η both satisfy monic quadratic equations over ℚ with constant term 1
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, Rat.cast_zero] at hnm
    rcases mul_eq_zero.mp hnm with h | h
    · exact hz0 h
    · exact hzc0 h
  have hζ_quad : ∃ q : ℚ, ζ ^ 2 - (q : ℂ) * ζ + 1 = 0 := by
    refine ⟨(c₁ ^ 2 - 2 * c₀) / c₀, ?_⟩
    have hc₀C : (c₀ : ℂ) ≠ 0 := by exact_mod_cast hc₀_ne
    have hsum : ζ + ζ⁻¹ = (((c₁ ^ 2 - 2 * c₀) / c₀ : ℚ) : ℂ) := by
      have hζinv : ζ⁻¹ = starRingEnd ℂ z / z := by rw [hζ_def, inv_div]
      rw [hζinv, hζ_def]
      push_cast
      field_simp [hz0, hzc0, hc₀C]
      linear_combination (c₀ : ℂ) * (z + starRingEnd ℂ z - (c₁ : ℂ)) * htr -
        (2 * (c₀ : ℂ) + (c₁ : ℂ) ^ 2 - 2 * (c₀ : ℂ)) * hnm
    have hζ0 : ζ ≠ 0 := hζ_def ▸ div_ne_zero hz0 hzc0
    have hmul : ζ * (ζ + ζ⁻¹ - (((c₁ ^ 2 - 2 * c₀) / c₀ : ℚ) : ℂ)) = 0 := by
      rw [hsum, sub_self, mul_zero]
    field_simp [hζ0] at hmul
    linear_combination hmul
  have hw_tr : (z + 1) + starRingEnd ℂ (z + 1) = -((c₁ : ℂ) - 2) := by
    simp only [map_add, map_one]; linear_combination htr
  have hw_nm : (z + 1) * starRingEnd ℂ (z + 1) = (c₀ : ℂ) - (c₁ : ℂ) + 1 := by
    simp only [map_add, map_one]; linear_combination hnm + htr
  have hwc₀_ne : c₀ - c₁ + 1 ≠ 0 := by
    intro h0
    have h0C : (c₀ : ℂ) - (c₁ : ℂ) + 1 = 0 := by exact_mod_cast h0
    rw [h0C] at hw_nm
    rcases mul_eq_zero.mp hw_nm with h | h
    · exact hw0 h
    · exact hwc0 h
  have hη_quad : ∃ q : ℚ, η ^ 2 - (q : ℂ) * η + 1 = 0 := by
    let d₁ := c₁ - 2
    let d₀ := c₀ - c₁ + 1
    refine ⟨(d₁ ^ 2 - 2 * d₀) / d₀, ?_⟩
    have hd₀C : (d₀ : ℂ) ≠ 0 := by exact_mod_cast hwc₀_ne
    have hsum : η + η⁻¹ = (((d₁ ^ 2 - 2 * d₀) / d₀ : ℚ) : ℂ) := by
      have hηinv : η⁻¹ = starRingEnd ℂ (z + 1) / (z + 1) := by rw [hη_def, inv_div]
      rw [hηinv, hη_def]
      have hd₁C : (d₁ : ℂ) = (c₁ : ℂ) - 2 := by push_cast [d₁]; ring
      have hd₀C_eq : (d₀ : ℂ) = (c₀ : ℂ) - (c₁ : ℂ) + 1 := by push_cast [d₀]; ring
      push_cast [d₁, d₀]
      have hd₀C' : (c₀ : ℂ) - (c₁ : ℂ) + 1 ≠ 0 := by rw [← hd₀C_eq]; exact hd₀C
      field_simp [hw0, hwc0, hd₀C']
      linear_combination ((c₀ : ℂ) - (c₁ : ℂ) + 1) *
        ((z + 1) + starRingEnd ℂ (z + 1) - ((c₁ : ℂ) - 2)) * hw_tr -
        ((c₁ : ℂ) - 2) ^ 2 * hw_nm
    have hη0 : η ≠ 0 := hη_def ▸ div_ne_zero hw0 hwc0
    have hmul : η * (η + η⁻¹ - (((d₁ ^ 2 - 2 * d₀) / d₀ : ℚ) : ℂ)) = 0 := by
      rw [hsum, sub_self, mul_zero]
    field_simp [hη0] at hmul
    linear_combination hmul
  -- Moreover, ζ.im / z.im ∈ ℚ and η.im / z.im ∈ ℚ (they lie in the SAME imaginary quadratic field!)
  have hζ_im : ∃ q : ℚ, ζ.im = (q : ℝ) * z.im := by
    refine ⟨-c₁ / c₀, ?_⟩
    have hζ_lin : ζ = (((-c₁ / c₀ : ℚ) : ℝ) : ℂ) * z - 1 := by
      have hc₀C : (c₀ : ℂ) ≠ 0 := by exact_mod_cast hc₀_ne
      rw [hζ_def]
      push_cast
      field_simp [hzc0, hc₀C]
      linear_combination (c₀ : ℂ) * htr + (c₁ : ℂ) * hnm
    have him := congr_arg Complex.im hζ_lin
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_im, zero_mul, add_zero, sub_zero] at him
    exact him
  have hη_im : ∃ q : ℚ, η.im = (q : ℝ) * z.im := by
    refine ⟨-(c₁ - 2) / (c₀ - c₁ + 1), ?_⟩
    have hη_lin : η = (((-(c₁ - 2) / (c₀ - c₁ + 1) : ℚ) : ℝ) : ℂ) * (z + 1) - 1 := by
      have hd₀C : (c₀ : ℂ) - (c₁ : ℂ) + 1 ≠ 0 := by exact_mod_cast hwc₀_ne
      rw [hη_def]
      push_cast
      field_simp [hwc0, hd₀C]
      linear_combination ((c₀ : ℂ) - (c₁ : ℂ) + 1) * hw_tr + ((c₁ : ℂ) - 2) * hw_nm
    have him := congr_arg Complex.im hη_lin
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_im, Complex.add_im, zero_mul, add_zero, sub_zero] at him
    exact him
  -- Classify ζ and η via root_of_unity_deg_le_two
  have hζ_cls := root_of_unity_deg_le_two ⟨m, hm_pos, hζm⟩ hζ_quad
  have hη_cls := root_of_unity_deg_le_two ⟨n, hn_pos, hηn⟩ hη_quad
  -- Helper ruling out cross-field mixing {±I} vs {±ω₆, ±ω₃}
  have hno_mix : ∀ u v : ℂ, (∃ q : ℚ, u.im = (q : ℝ) * z.im) →
      (∃ r : ℚ, v.im = (r : ℝ) * z.im) →
      (u = Complex.I ∨ u = -Complex.I) →
      (v = omega6 ∨ v = omega3 ∨ v = -omega6 ∨ v = -omega3) → False := by
    intro u v ⟨qu, hqu⟩ ⟨rv, hrv⟩ hu hv
    have hu_im : u.im = 1 ∨ u.im = -1 := by
      rcases hu with rfl | rfl <;> simp
    have hv_im : v.im = Real.sqrt 3 / 2 ∨ v.im = -(Real.sqrt 3 / 2) := by
      rcases hv with rfl | rfl | rfl | rfl <;> simp [omega6, omega3]
    have hqu0 : (qu : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hqu; rcases hu_im with h | h <;> linarith
    have hz_rat : z.im = u.im / (qu : ℝ) := by field_simp [hqu0]; linarith
    rw [hz_rat] at hrv
    rcases hu_im with hu1 | hu1 <;> rcases hv_im with hv1 | hv1 <;> rw [hu1, hv1] at hrv
    · exact irrational_sqrt_three ⟨2 * rv / qu, by push_cast; field_simp [hqu0] at hrv ⊢; linarith⟩
    · exact irrational_sqrt_three ⟨-2 * rv / qu, by push_cast; field_simp [hqu0] at hrv ⊢; linarith⟩
    · exact irrational_sqrt_three ⟨-2 * rv / qu, by push_cast; field_simp [hqu0] at hrv ⊢; linarith⟩
    · exact irrational_sqrt_three ⟨2 * rv / qu, by push_cast; field_simp [hqu0] at hrv ⊢; linarith⟩
  -- Both in mu4Nontrivial OR both in mu6Nontrivial
  have hpair : (ζ ∈ mu4Nontrivial ∧ η ∈ mu4Nontrivial) ∨
      (ζ ∈ mu6Nontrivial ∧ η ∈ mu6Nontrivial) := by
    rcases hζ_cls with rfl | rfl | hζ4 | hζ4 | hζ6 | hζ6 | hζ6 | hζ6
    · exact absurd rfl hζ_ne1
    · -- ζ = -1
      rcases hη_cls with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hη_ne1
      · exact absurd rfl hζη_ne
      · left; simp [mu4Nontrivial]
      · left; simp [mu4Nontrivial]
      · right; simp [mu6Nontrivial]
      · right; simp [mu6Nontrivial]
      · right; simp [mu6Nontrivial]
      · right; simp [mu6Nontrivial]
    · -- ζ = I
      rcases hη_cls with rfl | rfl | rfl | rfl | hη6 | hη6 | hη6 | hη6
      · exact absurd rfl hη_ne1
      · left; simp [mu4Nontrivial, hζ4]
      · left; simp [mu4Nontrivial, hζ4]
      · left; simp [mu4Nontrivial, hζ4]
      · exact absurd (hno_mix ζ η hζ_im hη_im (Or.inl hζ4) (Or.inl hη6)) id
      · exact absurd (hno_mix ζ η hζ_im hη_im (Or.inl hζ4) (Or.inr (Or.inl hη6))) id
      · exact absurd (hno_mix ζ η hζ_im hη_im (Or.inl hζ4) (Or.inr (Or.inr (Or.inl hη6)))) id
      · exact absurd (hno_mix ζ η hζ_im hη_im (Or.inl hζ4) (Or.inr (Or.inr (Or.inr hη6)))) id
    · -- ζ = -I
      rcases hη_cls with rfl | rfl | rfl | rfl | hη6 | hη6 | hη6 | hη6
      · exact absurd rfl hη_ne1
      · left; simp [mu4Nontrivial, hζ4]
      · left; simp [mu4Nontrivial, hζ4]
      · left; simp [mu4Nontrivial, hζ4]
      · exact absurd (hno_mix ζ η hζ_im hη_im (Or.inr hζ4) (Or.inl hη6)) id
      · exact absurd (hno_mix ζ η hζ_im hη_im (Or.inr hζ4) (Or.inr (Or.inl hη6))) id
      · exact absurd (hno_mix ζ η hζ_im hη_im (Or.inr hζ4) (Or.inr (Or.inr (Or.inl hη6)))) id
      · exact absurd (hno_mix ζ η hζ_im hη_im (Or.inr hζ4) (Or.inr (Or.inr (Or.inr hη6)))) id
    · -- ζ = omega6
      rcases hη_cls with rfl | rfl | hη4 | hη4 | rfl | rfl | rfl | rfl
      · exact absurd rfl hη_ne1
      · right; simp [mu6Nontrivial, hζ6]
      · exact absurd (hno_mix η ζ hη_im hζ_im (Or.inl hη4) (Or.inl hζ6)) id
      · exact absurd (hno_mix η ζ hη_im hζ_im (Or.inr hη4) (Or.inl hζ6)) id
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
    · -- ζ = omega3
      rcases hη_cls with rfl | rfl | hη4 | hη4 | rfl | rfl | rfl | rfl
      · exact absurd rfl hη_ne1
      · right; simp [mu6Nontrivial, hζ6]
      · exact absurd (hno_mix η ζ hη_im hζ_im (Or.inl hη4) (Or.inr (Or.inl hζ6))) id
      · exact absurd (hno_mix η ζ hη_im hζ_im (Or.inr hη4) (Or.inr (Or.inl hζ6))) id
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
    · -- ζ = -omega6
      rcases hη_cls with rfl | rfl | hη4 | hη4 | rfl | rfl | rfl | rfl
      · exact absurd rfl hη_ne1
      · right; simp [mu6Nontrivial, hζ6]
      · exact absurd (hno_mix η ζ hη_im hζ_im (Or.inl hη4) (Or.inr (Or.inr (Or.inl hζ6)))) id
      · exact absurd (hno_mix η ζ hη_im hζ_im (Or.inr hη4) (Or.inr (Or.inr (Or.inl hζ6)))) id
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
    · -- ζ = -omega3
      rcases hη_cls with rfl | rfl | hη4 | hη4 | rfl | rfl | rfl | rfl
      · exact absurd rfl hη_ne1
      · right; simp [mu6Nontrivial, hζ6]
      · exact absurd (hno_mix η ζ hη_im hζ_im (Or.inl hη4) (Or.inr (Or.inr (Or.inr hζ6)))) id
      · exact absurd (hno_mix η ζ hη_im hζ_im (Or.inr hη4) (Or.inr (Or.inr (Or.inr hζ6)))) id
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
      · right; simp [mu6Nontrivial, hζ6]
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [hz_eq_map]
    exact Finset.mem_image.mpr ⟨(ζ, η),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hζη_ne⟩, rfl⟩
  · right
    rw [hz_eq_map]
    exact Finset.mem_image.mpr ⟨(ζ, η),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hζη_ne⟩, rfl⟩

private theorem quadFieldC_inter_1_3_im_zero {z : ℂ} (h1 : z ∈ quadFieldC 1)
    (h3 : z ∈ quadFieldC 3) : z.im = 0 := by
  rcases h1 with ⟨a₁, b₁, rfl⟩
  rcases h3 with ⟨a₃, b₃, heq⟩
  have him := congr_arg Complex.im heq
  simp at him
  by_cases hb₃ : b₃ = 0
  · subst hb₃; simp at him; simp [him]
  · exfalso
    have hb₃R : (b₃ : ℝ) ≠ 0 := by exact_mod_cast hb₃
    exact irrational_sqrt_three ⟨b₁ / b₃, by push_cast; field_simp [hb₃R]; linarith⟩

private theorem sporadicQi_subset_sporadic :
    (sporadicQi : Set ℂ) ⊆ Sporadic26Set ∩ quadFieldC 1 := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨⟨ζ, η⟩, hp, rfl⟩
  simp only [offDiagPairs, Finset.mem_filter, Finset.mem_product] at hp
  have h1 := mem_mu4_props hp.1.1
  have h2 := mem_mu4_props hp.1.2
  have hm := sporadicMap_mem (D := 1) (k := 4) (by norm_num)
    h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
    h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 hp.2
  exact ⟨hm.1, hm.2.1⟩

private theorem sporadicQ3_subset_sporadic :
    (sporadicQ3 : Set ℂ) ⊆ Sporadic26Set ∩ quadFieldC 3 := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨⟨ζ, η⟩, hp, rfl⟩
  simp only [offDiagPairs, Finset.mem_filter, Finset.mem_product] at hp
  have h1 := mem_mu6_props hp.1.1
  have h2 := mem_mu6_props hp.1.2
  have hm := sporadicMap_mem (D := 3) (k := 6) (by norm_num)
    h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
    h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 hp.2
  exact ⟨hm.1, hm.2.1⟩

private theorem disjoint_sporadicQi_Q3 : Disjoint sporadicQi sporadicQ3 := by
  rw [Finset.disjoint_left]
  intro z hz1 hz3
  have h1 := sporadicQi_subset_sporadic hz1
  have h3 := sporadicQ3_subset_sporadic hz3
  exact (sporadic_quadratic_structure h1.1).1 (quadFieldC_inter_1_3_im_zero h1.2 h3.2)

private theorem sporadic_eq_union :
    Sporadic26Set = (sporadicQi : Set ℂ) ∪ (sporadicQ3 : Set ℂ) := by
  ext z
  constructor
  · intro hz; exact mem_sporadic_imp_mem_union hz
  · rintro (h | h)
    · exact (sporadicQi_subset_sporadic h).1
    · exact (sporadicQ3_subset_sporadic h).1

private theorem sporadic_inter_Q1_eq :
    Sporadic26Set ∩ quadFieldC 1 = (sporadicQi : Set ℂ) := by
  ext z
  constructor
  · rintro ⟨hz, hq1⟩
    rcases mem_sporadic_imp_mem_union hz with h | h
    · exact h
    · exfalso
      have hq3 := (sporadicQ3_subset_sporadic h).2
      exact (sporadic_quadratic_structure hz).1 (quadFieldC_inter_1_3_im_zero hq1 hq3)
  · intro h; exact sporadicQi_subset_sporadic h

private theorem sporadic_inter_Q3_eq :
    Sporadic26Set ∩ quadFieldC 3 = (sporadicQ3 : Set ℂ) := by
  ext z
  constructor
  · rintro ⟨hz, hq3⟩
    rcases mem_sporadic_imp_mem_union hz with h | h
    · exfalso
      have hq1 := (sporadicQi_subset_sporadic h).2
      exact (sporadic_quadratic_structure hz).1 (quadFieldC_inter_1_3_im_zero hq1 hq3)
    · exact h
  · intro h; exact sporadicQ3_subset_sporadic h

/-- **Headline Theorem 5 (`sporadic_26_classification`):**
    The sporadic complex pure-radical `+1`-locus
    `S_{+1} = {z ∈ R_ℂ \ ℚˣ : z + 1 ∈ R_ℂ}` is finite of exact cardinality `26`,
    partitioned disjointly into `6` solutions in `ℚ(i)` and `20` solutions in `ℚ(√(-3))`. -/
theorem sporadic_26_classification :
    Sporadic26Set.Finite ∧
    Sporadic26Set.ncard = 26 ∧
    (Sporadic26Set ∩ quadFieldC 1).ncard = 6 ∧
    (Sporadic26Set ∩ quadFieldC 3).ncard = 20 ∧
    Sporadic26Set = (Sporadic26Set ∩ quadFieldC 1) ∪ (Sporadic26Set ∩ quadFieldC 3) ∧
    Disjoint (Sporadic26Set ∩ quadFieldC 1) (Sporadic26Set ∩ quadFieldC 3) := by
  have hfin : Sporadic26Set.Finite := by
    rw [sporadic_eq_union]
    exact (Finset.finite_toSet sporadicQi).union (Finset.finite_toSet sporadicQ3)
  have hcard1 : (Sporadic26Set ∩ quadFieldC 1).ncard = 6 := by
    rw [sporadic_inter_Q1_eq, Set.ncard_coe_finset, sporadicQi_card]
  have hcard3 : (Sporadic26Set ∩ quadFieldC 3).ncard = 20 := by
    rw [sporadic_inter_Q3_eq, Set.ncard_coe_finset, sporadicQ3_card]
  have hdisj : Disjoint (Sporadic26Set ∩ quadFieldC 1) (Sporadic26Set ∩ quadFieldC 3) := by
    rw [sporadic_inter_Q1_eq, sporadic_inter_Q3_eq]
    exact Finset.disjoint_coe.mpr disjoint_sporadicQi_Q3
  have hunion : Sporadic26Set = (Sporadic26Set ∩ quadFieldC 1) ∪ (Sporadic26Set ∩ quadFieldC 3) := by
    rw [sporadic_inter_Q1_eq, sporadic_inter_Q3_eq, sporadic_eq_union]
  have hcard26 : Sporadic26Set.ncard = 26 := by
    rw [sporadic_eq_union, ← Finset.coe_union, Set.ncard_coe_finset,
      Finset.card_union_of_disjoint disjoint_sporadicQi_Q3, sporadicQi_card, sporadicQ3_card]
  exact ⟨hfin, hcard26, hcard1, hcard3, hunion, hdisj⟩

/-! ### 8. Headline Theorem 6: `{2, 3}` Prime-Norm Support (`sporadic_26_prime_support`) -/

private theorem rat_prime_support_of_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (S : Finset ℕ)
    (haS : ∀ p : ℕ, Nat.Prime p → p ∣ a → p ∈ S)
    (hbS : ∀ p : ℕ, Nat.Prime p → p ∣ b → p ∈ S) :
    let q : ℚ := (a : ℚ) / (b : ℚ)
    (∀ p : ℕ, Nat.Prime p → p ∣ q.num.natAbs → p ∈ S) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ q.den → p ∈ S) := by
  dsimp only
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hEq : q.num.natAbs * b = a * q.den := by
    have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hQ : ((q.num.natAbs * b : ℕ) : ℚ) = ((a * q.den : ℕ) : ℚ) := by
      have hnum : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have hqd : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
      push_cast
      rw [hnum]
      field_simp [hden0, hb0] at hqd ⊢
      linarith
    exact_mod_cast hQ
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  constructor
  · intro p hp hdvd
    have h1 : p ∣ a * q.den := by rw [← hEq]; exact dvd_mul_of_dvd_left hdvd b
    rcases hp.dvd_mul.mp h1 with hpa | hpden
    · exact haS p hp hpa
    · exfalso
      have hg : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdvd hpden
      rw [hcop.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
  · intro p hp hdvd
    have h1 : p ∣ q.num.natAbs * b := by rw [hEq]; exact dvd_mul_of_dvd_right hdvd a
    rcases hp.dvd_mul.mp h1 with hpnum | hpb
    · exfalso
      have hg : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpnum hdvd
      rw [hcop.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    · exact hbS p hp hpb

private theorem mu4_ratio_mem {ζ η : ℂ} (hζ : ζ ∈ mu4Nontrivial) (hη : η ∈ mu4Nontrivial)
    (hne : ζ ≠ η) : ζ⁻¹ * η ∈ mu4Nontrivial := by
  simp only [mu4Nontrivial, Finset.mem_insert, Finset.mem_singleton] at hζ hη ⊢
  rcases hζ with rfl | rfl | rfl <;> rcases hη with rfl | rfl | rfl
  · exact absurd rfl hne
  · simp
  · simp
  · simp
  · exact absurd rfl hne
  · simp
  · simp
  · simp
  · exact absurd rfl hne

private theorem mu6_ratio_mem {ζ η : ℂ} (hζ : ζ ∈ mu6Nontrivial) (hη : η ∈ mu6Nontrivial)
    (hne : ζ ≠ η) : ζ⁻¹ * η ∈ mu6Nontrivial := by
  have hinv6 : omega6⁻¹ = -omega3 := inv_eq_of_mul_eq_one_right omega6_mul_neg_omega3
  have hinv3 : omega3⁻¹ = -omega6 :=
    inv_eq_of_mul_eq_one_right (by linear_combination omega6_mul_neg_omega3)
  have hmul63 : omega6 * omega3 = -1 := by linear_combination -omega6_mul_neg_omega3
  have hsq6 : omega6 * omega6 = omega3 := by
    have := omega6_sq; unfold omega6 omega3 at *; ring_nf at this ⊢; linear_combination this
  have hsq3 : omega3 * omega3 = -omega6 := by
    have := omega3_sq; unfold omega6 omega3 at *; ring_nf at this ⊢; linear_combination this
  simp only [mu6Nontrivial, Finset.mem_insert, Finset.mem_singleton] at hζ hη ⊢
  rcases hζ with rfl | rfl | rfl | rfl | rfl <;> rcases hη with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · right; right; right; left; ring
  · right; right; right; right; ring
  · right; left; ring
  · right; right; left; ring
  · right; right; left; rw [hinv6]; ring
  · exact absurd rfl hne
  · right; left; rw [hinv6]; linear_combination -hsq3
  · left; rw [hinv6]; linear_combination hmul63
  · right; right; right; left; rw [hinv6]; linear_combination hsq3
  · right; left; rw [hinv3]; ring
  · right; right; right; right; rw [hinv3]; linear_combination -hsq6
  · exact absurd rfl hne
  · right; right; left; rw [hinv3]; linear_combination hsq6
  · left; rw [hinv3]; linear_combination hmul63
  · right; right; right; right; rw [inv_neg, hinv6]; ring
  · left; rw [inv_neg, hinv6]; linear_combination hmul63
  · right; right; right; left; rw [inv_neg, hinv6]; linear_combination hsq3
  · exact absurd rfl hne
  · right; left; rw [inv_neg, hinv6]; linear_combination -hsq3
  · right; right; right; left; rw [inv_neg, hinv3]; ring
  · right; right; left; rw [inv_neg, hinv3]; linear_combination hsq6
  · left; rw [inv_neg, hinv3]; linear_combination hmul63
  · right; right; right; right; rw [inv_neg, hinv3]; linear_combination -hsq6
  · exact absurd rfl hne

private theorem norm_sporadicMap_sq {ζ η : ℂ} (hζ1 : ‖ζ‖ = 1) (hη1 : ‖η‖ = 1) (hne : ζ ≠ η) :
    ‖sporadicMap ζ η‖ ^ 2 = ‖1 - η‖ ^ 2 / ‖1 - ζ⁻¹ * η‖ ^ 2 ∧
    ‖sporadicMap ζ η + 1‖ ^ 2 = ‖1 - ζ‖ ^ 2 / ‖1 - ζ⁻¹ * η‖ ^ 2 := by
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; norm_num at hζ1
  have hsub0 : ζ - η ≠ 0 := sub_ne_zero.mpr hne
  have hden : ‖ζ - η‖ = ‖1 - ζ⁻¹ * η‖ := by
    calc ‖ζ - η‖ = ‖ζ * (1 - ζ⁻¹ * η)‖ := by congr 1; field_simp [hζ0]
      _ = ‖ζ‖ * ‖1 - ζ⁻¹ * η‖ := norm_mul _ _
      _ = ‖1 - ζ⁻¹ * η‖ := by rw [hζ1, one_mul]
  constructor
  · simp only [sporadicMap, norm_div, norm_mul, hζ1, one_mul, hden, div_pow, norm_sub_rev η 1]
  · have hw : sporadicMap ζ η + 1 = η * (ζ - 1) / (ζ - η) := by
      simp only [sporadicMap]; field_simp [hsub0]; ring
    rw [hw, norm_div, norm_mul, hη1, one_mul, hden, div_pow, norm_sub_rev ζ 1]

/-- **Headline Theorem 6 (`sporadic_26_prime_support`):**
    For every `z ∈ S_{+1}`, both norms `N(z) = |z|²` and `N(z + 1) = |z + 1|²`
    are positive rationals whose numerator and denominator prime factors lie
    inside `{2}` for `z ∈ ℚ(i)` and inside `{2, 3}` for `z ∈ ℚ(√(-3))`
    (zero primes `p ≥ 5`). -/
theorem sporadic_26_prime_support :
    ∀ z ∈ Sporadic26Set,
      ∃ N₁ N₂ : ℚ, 0 < N₁ ∧ 0 < N₂ ∧
        (N₁ : ℝ) = ‖z‖ ^ 2 ∧ (N₂ : ℝ) = ‖z + 1‖ ^ 2 ∧
        (z ∈ quadFieldC 1 →
          ∀ p : ℕ, Nat.Prime p →
            (p ∣ N₁.num.natAbs ∨ p ∣ N₁.den ∨ p ∣ N₂.num.natAbs ∨ p ∣ N₂.den) → p = 2) ∧
        (∀ p : ℕ, Nat.Prime p →
          (p ∣ N₁.num.natAbs ∨ p ∣ N₁.den ∨ p ∣ N₂.num.natAbs ∨ p ∣ N₂.den) → p = 2 ∨ p = 3) := by
  intro z hz
  rcases mem_sporadic_imp_mem_union hz with hQi | hQ3
  · -- z ∈ sporadicQi (ℚ(i)): norms are ratios of {2, 4}
    rcases Finset.mem_image.mp hQi with ⟨⟨ζ, η⟩, hp, rfl⟩
    simp only [offDiagPairs, Finset.mem_filter, Finset.mem_product] at hp
    have hζ := mem_mu4_props hp.1.1
    have hη := mem_mu4_props hp.1.2
    have hrat := mem_mu4_props (mu4_ratio_mem hp.1.1 hp.1.2 hp.2)
    have hζ1 : ‖ζ‖ = 1 := by
      have h4 : ‖ζ‖ ^ 4 = 1 := by rw [← norm_pow, hζ.2.2.2.1, norm_one]
      exact (pow_left_inj₀ (n := 4) (norm_nonneg _) zero_le_one (by norm_num)).mp (by simpa using h4)
    have hη1 : ‖η‖ = 1 := by
      have h4 : ‖η‖ ^ 4 = 1 := by rw [← norm_pow, hη.2.2.2.1, norm_one]
      exact (pow_left_inj₀ (n := 4) (norm_nonneg _) zero_le_one (by norm_num)).mp (by simpa using h4)
    obtain ⟨hnz, hnw⟩ := norm_sporadicMap_sq hζ1 hη1 hp.2
    have hval : ∀ x : ℝ, (x = 2 ∨ x = 4) →
        ∃ a : ℕ, 0 < a ∧ (a : ℝ) = x ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a → p ∈ ({2} : Finset ℕ) := by
      rintro x (rfl | rfl)
      · exact ⟨2, by norm_num, by norm_num, fun p hp hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd; simp [this]⟩
      · exact ⟨4, by norm_num, by norm_num, fun p hp hd => by
          have : p ∣ 2 ^ 2 := by simpa using hd
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
          simp [this]⟩
    obtain ⟨aη, haη0, haη_eq, haη_p⟩ := hval _ hη.2.2.2.2.2
    obtain ⟨aζ, haζ0, haζ_eq, haζ_p⟩ := hval _ hζ.2.2.2.2.2
    obtain ⟨ad, had0, had_eq, had_p⟩ := hval _ hrat.2.2.2.2.2
    refine ⟨(aη : ℚ) / (ad : ℚ), (aζ : ℚ) / (ad : ℚ),
      div_pos (Nat.cast_pos.mpr haη0) (Nat.cast_pos.mpr had0),
      div_pos (Nat.cast_pos.mpr haζ0) (Nat.cast_pos.mpr had0),
      ?_, ?_, ?_, ?_⟩
    · rw [hnz, ← haη_eq, ← had_eq]; push_cast; rfl
    · rw [hnw, ← haζ_eq, ← had_eq]; push_cast; rfl
    · intro _ p hp hdiv
      have h1 := rat_prime_support_of_div haη0 had0 {2} haη_p had_p
      have h2 := rat_prime_support_of_div haζ0 had0 {2} haζ_p had_p
      rcases hdiv with h | h | h | h
      · exact Finset.mem_singleton.mp (h1.1 p hp h)
      · exact Finset.mem_singleton.mp (h1.2 p hp h)
      · exact Finset.mem_singleton.mp (h2.1 p hp h)
      · exact Finset.mem_singleton.mp (h2.2 p hp h)
    · intro p hp hdiv
      have h1 := rat_prime_support_of_div haη0 had0 {2} haη_p had_p
      have h2 := rat_prime_support_of_div haζ0 had0 {2} haζ_p had_p
      rcases hdiv with h | h | h | h
      · exact Or.inl (Finset.mem_singleton.mp (h1.1 p hp h))
      · exact Or.inl (Finset.mem_singleton.mp (h1.2 p hp h))
      · exact Or.inl (Finset.mem_singleton.mp (h2.1 p hp h))
      · exact Or.inl (Finset.mem_singleton.mp (h2.2 p hp h))
  · -- z ∈ sporadicQ3 (ℚ(√(-3))): norms are ratios of {1, 3, 4}
    rcases Finset.mem_image.mp hQ3 with ⟨⟨ζ, η⟩, hp, rfl⟩
    simp only [offDiagPairs, Finset.mem_filter, Finset.mem_product] at hp
    have hζ := mem_mu6_props hp.1.1
    have hη := mem_mu6_props hp.1.2
    have hrat := mem_mu6_props (mu6_ratio_mem hp.1.1 hp.1.2 hp.2)
    have hζ1 : ‖ζ‖ = 1 := by
      have h6 : ‖ζ‖ ^ 6 = 1 := by rw [← norm_pow, hζ.2.2.2.1, norm_one]
      exact (pow_left_inj₀ (n := 6) (norm_nonneg _) zero_le_one (by norm_num)).mp (by simpa using h6)
    have hη1 : ‖η‖ = 1 := by
      have h6 : ‖η‖ ^ 6 = 1 := by rw [← norm_pow, hη.2.2.2.1, norm_one]
      exact (pow_left_inj₀ (n := 6) (norm_nonneg _) zero_le_one (by norm_num)).mp (by simpa using h6)
    obtain ⟨hnz, hnw⟩ := norm_sporadicMap_sq hζ1 hη1 hp.2
    have hval : ∀ x : ℝ, (x = 1 ∨ x = 3 ∨ x = 4) →
        ∃ a : ℕ, 0 < a ∧ (a : ℝ) = x ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a → p ∈ ({2, 3} : Finset ℕ) := by
      rintro x (rfl | rfl | rfl)
      · exact ⟨1, by norm_num, by norm_num, fun p hp hd => absurd hd hp.not_dvd_one⟩
      · exact ⟨3, by norm_num, by norm_num, fun p hp hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd; simp [this]⟩
      · exact ⟨4, by norm_num, by norm_num, fun p hp hd => by
          have : p ∣ 2 ^ 2 := by simpa using hd
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
          simp [this]⟩
    obtain ⟨aη, haη0, haη_eq, haη_p⟩ := hval _ hη.2.2.2.2.2
    obtain ⟨aζ, haζ0, haζ_eq, haζ_p⟩ := hval _ hζ.2.2.2.2.2
    obtain ⟨ad, had0, had_eq, had_p⟩ := hval _ hrat.2.2.2.2.2
    refine ⟨(aη : ℚ) / (ad : ℚ), (aζ : ℚ) / (ad : ℚ),
      div_pos (Nat.cast_pos.mpr haη0) (Nat.cast_pos.mpr had0),
      div_pos (Nat.cast_pos.mpr haζ0) (Nat.cast_pos.mpr had0),
      ?_, ?_, ?_, ?_⟩
    · rw [hnz, ← haη_eq, ← had_eq]; push_cast; rfl
    · rw [hnw, ← haζ_eq, ← had_eq]; push_cast; rfl
    · intro hq1
      exfalso
      have hq3 := (sporadicQ3_subset_sporadic hQ3).2
      exact (sporadic_quadratic_structure hz).1 (quadFieldC_inter_1_3_im_zero hq1 hq3)
    · intro p hp hdiv
      have h1 := rat_prime_support_of_div haη0 had0 {2, 3} haη_p had_p
      have h2 := rat_prime_support_of_div haζ0 had0 {2, 3} haζ_p had_p
      rcases hdiv with h | h | h | h
      · simpa using h1.1 p hp h
      · simpa using h1.2 p hp h
      · simpa using h2.1 p hp h
      · simpa using h2.2 p hp h

end PrimeRoot
