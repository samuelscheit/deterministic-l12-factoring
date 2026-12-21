/-
  PrimeRoot/Sqrt2AndTwoPrimeClosure.lean
  ====================================================================
  Module 7 of Paper #5 (`PrimeRoot.*`):
  Machine-checked formalization of Theorems K, M, and N (zero floats, zero `sorry`,
  zero `admit`, zero `native_decide`, zero custom axioms):

    - Theorem K (Complete Unconditional Elimination of `x_0 = √2`, Closing B3b):
        * `sqrt2_coprimality_lemma`: 4-line ZERO-GAP coprimality lemma via
            `(3 + √2)^2 = (1 + √2)(1 + 5√2)` => `2√2 - 1 ∈ N` =>
            `∃ σ ∈ P_N, σ ∣_N √2 ∧ σ ∣_N (1 + √2)`.
        * `sqrt2_not_mem_of_gap`: `N ∩ (1, 7 - 4√2] = ∅ → √2 ∉ N` (zero discreteness!).
        * `x0_ne_sqrt2`: `N ∩ (1, √2) = ∅ → √2 ∉ N`, unconditionally closing `x_0 = √2`
            and Subcase B3b.
        * `no_nonint_rational_ge_sqrt2`: `N ∩ (1, √2) = ∅ → N ∩ ℚ = ℕ_{>0}`,
            extending Theorem C1 unconditionally to all `x_0 ≥ √2`.

    - Theorem M (Base-`B` Horner–Frobenius & Complete `ℤ[1/q₁, 1/q₂]` Impossibility):
        * `horner_frobenius_base_B_lemma`: coprime `A > B ≥ 2`, `A/B ∈ N` =>
            `B^k ∣_N n` for every `k ≥ 1` and every `n ≥ A * B * A^k`.
        * `unimodular_2prime_cone_impossible`: universal 10-line elimination of EVERY
            unimodular 2-prime atom pair `a = q₁^u / q₂^v > 1`, `b = q₂^w / q₁^z > 1`
            (`u*w - v*z = 1`, `u, v, w, z ≥ 1`) for ALL distinct primes `q₁ ≠ q₂`.
        * `z_inv_q1_q2_impossibility`: for EVERY pair of distinct primes `q₁ ≠ q₂`,
            no free `+1`-closed submonoid `N ⊆ ℤ[1/q₁, 1/q₂] ∩ [1, ∞)` strictly
            contains `ℕ_{>0}`!

    - Theorem N (Universal Zero 2-Cycle Law, Convex-Split Slope Bounds & Möbius Soundness):
        * `no_mutual_divisibility_two_cycle`: on `(ψ, φ)`, NO two distinct `a ≠ b`
            in `F := N ∩ [x_0, (x_0 - 1)⁻¹]` satisfy `a ∣_N (1 + b)` and `b ∣_N (1 + a)`
            (arbitrary finite or infinite `F`, closing to an `A_2` pentagon or `φ`).
        * `convex_split_log_slope_bounds`: exact zero-float rational bounds for the
            convex-split Farkas systems on `(ψ, φ)` and `(1.605, φ)`.
        * `mobius_sign_cert_sound`: exact soundness of Bernstein/Möbius sign-definiteness
            certificates on any closed interval `[a, b]`.
-/
module

public import PrimeRoot.PhiWindowClosure
public import PrimeRoot.PentagonWindow
public import PrimeRoot.UnitsAndSqrt2
public import PrimeRoot.UnimodularCones
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PrimeRoot

/-! ### Part 1 (Theorem K): Complete Unconditional Kill of `x_0 = √2` -/

private theorem sqrt2_sq_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt2_bounds_k : (1414213562 : ℝ) / 10 ^ 9 < Real.sqrt 2 ∧
    Real.sqrt 2 < (1414213563 : ℝ) / 10 ^ 9 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq_eq
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private theorem two_sqrt2_sub_one_not_nat : ∀ n : ℕ, (n : ℝ) ≠ 2 * Real.sqrt 2 - 1 := by
  intro n hn
  have ⟨hlo, hhi⟩ := sqrt2_bounds_k
  have h1 : (1 : ℝ) < (n : ℝ) := by rw [hn]; linarith
  have h2 : (n : ℝ) < (2 : ℝ) := by rw [hn]; linarith
  have h1N : 1 < n := by exact_mod_cast h1
  have h2N : n < 2 := by exact_mod_cast h2
  omega

private theorem sqrt2_not_nat_k : ∀ n : ℕ, (n : ℝ) ≠ Real.sqrt 2 := by
  intro n hn
  have ⟨hlo, hhi⟩ := sqrt2_bounds_k
  have h1 : (1 : ℝ) < (n : ℝ) := by rw [hn]; linarith
  have h2 : (n : ℝ) < (2 : ℝ) := by rw [hn]; linarith
  have h1N : 1 < n := by exact_mod_cast h1
  have h2N : n < 2 := by exact_mod_cast h2
  omega

/-- **Theorem K1 (`sqrt2_coprimality_lemma` — 4-Line Zero-Gap Coprimality Lemma):**
    In ANY free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` containing `√2` (ZERO gap, ZERO
    discreteness!), if `iπ` is a universal common atom of `√2` with
    `v_{iπ}(1 + √2) ≤ 2` and `v_j(1 + √2) ≤ 1` for every other atom `j ≠ iπ`
    (which holds automatically whenever `Ω_N(1 + √2) ≤ 2`), then:
    1. `2√2 - 1 ∈ N`;
    2. There exists an atom `σ = freeAtom e iσ ∈ P_N` dividing BOTH `√2` AND `1 + √2`!
    In particular, if `√2 ∈ P_N`, then `√2 ∣_N (1 + √2)` (simultaneously killing Case A,
    Subcase B3a, and Subcase B3b with zero gap!). -/
theorem sqrt2_coprimality_lemma (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hs2_mem : Real.sqrt 2 ∈ N)
    (iπ : I)
    (hiπ_ca : ∀ a b : ℕ, (ha : 0 < a) → (hb : 0 < b) →
      1 ≤ freeVal e iπ ⟨(a : ℝ) + (b : ℝ) * Real.sqrt 2,
        lin_comb_mem h1 hmul hplus1 ha hb hs2_mem⟩)
    (hv_pi : freeVal e iπ ⟨1 + Real.sqrt 2, show 1 + Real.sqrt 2 ∈ N by convert hplus1 _ hs2_mem using 1; ring⟩ ≤ 2)
    (hv_other : ∀ j : I, j ≠ iπ →
      freeVal e j ⟨1 + Real.sqrt 2, show 1 + Real.sqrt 2 ∈ N by convert hplus1 _ hs2_mem using 1; ring⟩ ≤ 1) :
    2 * Real.sqrt 2 - 1 ∈ N ∧
    ∃ iσ : I,
      1 ≤ freeVal e iσ ⟨Real.sqrt 2, hs2_mem⟩ ∧
      1 ≤ freeVal e iσ ⟨1 + Real.sqrt 2, show 1 + Real.sqrt 2 ∈ N by convert hplus1 _ hs2_mem using 1; ring⟩ := by
  set s2 := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := sqrt2_sq_eq
  let M := realSubmonoid N h1 hmul
  have h1ps2 : 1 + s2 ∈ N := by convert hplus1 s2 hs2_mem using 1; ring
  have h3ps2 : 3 + s2 ∈ N := by
    have := lin_comb_mem h1 hmul hplus1 (a := 3) (b := 1) (by omega) (by omega) hs2_mem
    simpa using this
  have h1p5s2 : 1 + 5 * s2 ∈ N := by
    have := lin_comb_mem h1 hmul hplus1 (a := 1) (b := 5) (by omega) (by omega) hs2_mem
    simpa using this
  -- Exact identity in `M`: `(3 + √2)^2 = (1 + √2) * (1 + 5√2)`
  have hsq_eq : (⟨3 + s2, h3ps2⟩ : M) ^ 2 = ⟨1 + s2, h1ps2⟩ * ⟨1 + 5 * s2, h1p5s2⟩ := by
    apply Subtype.ext
    change (3 + s2) ^ 2 = (1 + s2) * (1 + 5 * s2)
    linear_combination -4 * hs2_sq
  -- Valuation check for EVERY atom `j : I`: `v_j(1 + √2) ≤ v_j(3 + √2)`!
  have hv_le : ∀ j : I, freeVal e j ⟨1 + s2, h1ps2⟩ ≤ freeVal e j ⟨3 + s2, h3ps2⟩ := by
    intro j
    have hval := congr_arg (freeVal e j) hsq_eq
    rw [freeVal_pow, freeVal_mul] at hval
    by_cases hj : j = iπ
    · subst hj
      have h15 : 1 ≤ freeVal e j ⟨1 + 5 * s2, h1p5s2⟩ := by
        have h := hiπ_ca 1 5 (by omega) (by omega)
        have heq : (⟨((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) * Real.sqrt 2,
            lin_comb_mem h1 hmul hplus1 (by omega) (by omega) hs2_mem⟩ : M) = ⟨1 + 5 * s2, h1p5s2⟩ := by
          apply Subtype.ext; change (1 : ℕ) + (5 : ℕ) * Real.sqrt 2 = 1 + 5 * s2; push_cast; rfl
        rw [heq] at h; exact h
      have hv_pi' : freeVal e j ⟨1 + s2, h1ps2⟩ ≤ 2 := hv_pi
      omega
    · have hle1 : freeVal e j ⟨1 + s2, h1ps2⟩ ≤ 1 := hv_other j hj
      omega
  -- Therefore `α := (3 + √2) / (1 + √2) = 2√2 - 1 ∈ N`!
  have hdiv : (3 + s2) / (1 + s2) ∈ N := div_mem_of_freeVal_le hge1 e hv_le
  have h1ps2_ne : 1 + s2 ≠ 0 := by linarith [Real.sqrt_nonneg 2]
  have hα_eq : (3 + s2) / (1 + s2) = 2 * s2 - 1 := by
    rw [div_eq_iff h1ps2_ne]
    linear_combination -2 * hs2_sq
  have hα_mem : 2 * s2 - 1 ∈ N := hα_eq ▸ hdiv
  -- Apply Theorem A to `α = 2√2 - 1 ∈ N \ ℕ_{>0}`: common atom `iσ` divides `4 + α = (1 + √2)^2`
  -- AND `1 + α = (√2)^3`, forcing `iσ ∣ √2` and `iσ ∣ (1 + √2)`!
  obtain ⟨iσ, hiσ_ca⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hα_mem
    two_sqrt2_sub_one_not_nat
  have h4α_eq : (⟨((4 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (2 * s2 - 1),
      lin_comb_mem h1 hmul hplus1 (by omega) (by omega) hα_mem⟩ : M) =
      ⟨1 + s2, h1ps2⟩ ^ 2 := by
    apply Subtype.ext
    change ((4 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (2 * s2 - 1) = (1 + s2) ^ 2
    push_cast; linear_combination -hs2_sq
  have h1α_eq : (⟨((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (2 * s2 - 1),
      lin_comb_mem h1 hmul hplus1 (by omega) (by omega) hα_mem⟩ : M) =
      ⟨s2, hs2_mem⟩ ^ 3 := by
    apply Subtype.ext
    change ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (2 * s2 - 1) = s2 ^ 3
    push_cast; linear_combination -s2 * hs2_sq
  have hσ_eps : 1 ≤ freeVal e iσ ⟨1 + s2, h1ps2⟩ := by
    have h4 := hiσ_ca 4 1 (by omega) (by omega)
    rw [h4α_eq, freeVal_pow] at h4
    omega
  have hσ_s2 : 1 ≤ freeVal e iσ ⟨s2, hs2_mem⟩ := by
    have h1' := hiσ_ca 1 1 (by omega) (by omega)
    rw [h1α_eq, freeVal_pow] at h1'
    omega
  exact ⟨hα_mem, iσ, hσ_s2, hσ_eps⟩

/-- **Theorem K2 (`sqrt2_not_mem_of_gap`):**
    If `N ⊆ ℝ_{≥ 1}` is a free `+1`-closed submonoid (ZERO discreteness!) with
    `N ∩ (1, 7 - 4√2] = ∅` (`7 - 4√2 ≈ 1.34314575 < √2`), then `√2 ∉ N`. -/
theorem sqrt2_not_mem_of_gap (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hgap : ∀ w ∈ N, 1 < w → 7 - 4 * Real.sqrt 2 < w) :
    Real.sqrt 2 ∉ N := by
  intro hs2_mem
  set s2 := Real.sqrt 2
  set c := 7 - 4 * s2
  have hs2_sq : s2 ^ 2 = 2 := sqrt2_sq_eq
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds_k
  -- Exact threshold inequalities:
  --   `1 < c < s2`, `s2 < c^2`, and `1 + s2 < c^3` (`1014^2 = 1028196 > 1028178 = 2 * 717^2`).
  have hc_gt1 : 1 < c := by dsimp [c]; linarith
  have hc_lt_s2 : c < s2 := by dsimp [c]; linarith
  have hc2_gt_s2 : s2 < c ^ 2 := by
    have heq : c ^ 2 = 81 - 56 * s2 := by dsimp [c]; linear_combination 16 * hs2_sq
    rw [heq]; linarith
  have hc3_gt_eps : 1 + s2 < c ^ 3 := by
    have heq : c ^ 3 = 1015 - 716 * s2 := by
      dsimp [c]; linear_combination (336 - 64 * s2) * hs2_sq
    rw [heq]; linarith
  -- Step 1: `√2 ∈ P_N` (since `c^2 > √2`)
  have hs2_atom : IsAtomIn N s2 := by
    refine ⟨hs2_mem, by linarith, fun u hu v hv huv => ?_⟩
    by_contra hne; push Not at hne
    have hu_gt : c < u := hgap u hu (lt_of_le_of_ne (hge1 u hu) (Ne.symm hne.1))
    have hv_gt : c < v := hgap v hv (lt_of_le_of_ne (hge1 v hv) (Ne.symm hne.2))
    nlinarith
  obtain ⟨is2, his2⟩ := exists_idx_of_isAtom e hs2_atom
  have his2_val : (freeAtom e is2).val = s2 := congr_arg Subtype.val his2
  -- Step 2: `1 + √2` has total atom weight `Ω(1 + √2) ≤ 2` (since `c^3 > 1 + √2`)!
  let M := realSubmonoid N h1 hmul
  have h1ps2 : 1 + s2 ∈ N := by convert hplus1 s2 hs2_mem using 1; ring
  have hOmega_le2 : ((e ⟨1 + s2, h1ps2⟩).toAdd.sum fun _ k => k) ≤ 2 := by
    by_contra hge3; push Not at hge3
    -- Product of `(freeAtom e j).val ^ k` over the support equals `1 + s2`, and each atom is `> c`!
    set f : I →₀ ℕ := (e ⟨1 + s2, h1ps2⟩).toAdd
    have hprod_eq : (⟨1 + s2, h1ps2⟩ : M) = f.prod (fun j k => freeAtom e j ^ k) := by
      apply e.injective
      rw [map_finsuppProd]
      have hmap : ∀ j k, e (freeAtom e j ^ k) = Multiplicative.ofAdd (Finsupp.single j k) := by
        intro j k
        rw [map_pow, freeAtom, MulEquiv.apply_symm_apply]
        rw [← ofAdd_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp only [hmap]
      rw [Finsupp.prod]
      have hprod_ofAdd : ∀ (S : Finset I) (g : I → I →₀ ℕ),
          ∏ x ∈ S, Multiplicative.ofAdd (g x) = Multiplicative.ofAdd (∑ x ∈ S, g x) := by
        intro S g
        classical
        induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ofAdd_add]
      rw [hprod_ofAdd]
      have hsum_single : (∑ x ∈ f.support, Finsupp.single x (f x)) = f := Finsupp.sum_single f
      rw [hsum_single]
      rfl
    have hval_eq : 1 + s2 = ∏ j ∈ f.support, (freeAtom e j).val ^ (f j) := by
      have hv := congr_arg Subtype.val hprod_eq
      change 1 + s2 = (f.prod fun j k => freeAtom e j ^ k).val at hv
      rw [hv, Finsupp.prod]
      have hval_prod : ∀ (S : Finset I) (g : I → M),
          (∏ x ∈ S, g x).val = ∏ x ∈ S, (g x).val := by
        intro S g
        classical
        induction S using Finset.induction with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact congr_arg ((g a).val * ·) ih
      rw [hval_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hpow_val : ∀ (m : M) (k : ℕ), (m ^ k).val = m.val ^ k := by
        intro m k; induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ, pow_succ]; exact congr_arg (· * m.val) ih
      exact hpow_val _ _
    have hpow_le : c ^ (∑ j ∈ f.support, f j) ≤ ∏ j ∈ f.support, (freeAtom e j).val ^ (f j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      have hle_prod : ∀ (S : Finset I) (g h : I → ℝ),
          (∀ j ∈ S, 0 ≤ g j) → (∀ j ∈ S, g j ≤ h j) → ∏ j ∈ S, g j ≤ ∏ j ∈ S, h j := by
        intro S g h hg hgh
        classical
        induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hgh a (Finset.mem_insert_self a s))
            (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
                (fun j hj => hgh j (Finset.mem_insert_of_mem hj)))
            (Finset.prod_nonneg fun j hj => hg j (Finset.mem_insert_of_mem hj))
            (le_trans (hg a (Finset.mem_insert_self a s)) (hgh a (Finset.mem_insert_self a s)))
      refine hle_prod f.support (fun j => c ^ f j) (fun j => (freeAtom e j).val ^ f j)
        (fun j _ => by positivity) (fun j _ => ?_)
      have hat_gt : c < (freeAtom e j).val :=
        hgap _ (freeAtom e j).2 (freeAtom_gt_one hge1 e j)
      exact pow_le_pow_left₀ (by linarith) (le_of_lt hat_gt) (f j)
    have hc3_le : c ^ 3 ≤ c ^ (∑ j ∈ f.support, f j) :=
      pow_le_pow_right₀ (le_of_lt hc_gt1) hge3
    have hsum_eq : (f.sum fun _ k => k) = ∑ j ∈ f.support, f j := rfl
    rw [hsum_eq] at hge3
    linarith [hval_eq, hpow_le, hc3_le, hc3_gt_eps]
  -- Step 3: Obtain common atom `iπ` of `√2` (Theorem A); apply Lemma K1!
  obtain ⟨iπ, hiπ_ca⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hs2_mem sqrt2_not_nat_k
  have hiπ_pos : 1 ≤ freeVal e iπ ⟨1 + s2, h1ps2⟩ := by
    have h := hiπ_ca 1 1 (by omega) (by omega)
    have heq : (⟨((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * Real.sqrt 2,
        lin_comb_mem h1 hmul hplus1 (by omega) (by omega) hs2_mem⟩ : M) = ⟨1 + s2, h1ps2⟩ := by
      apply Subtype.ext; change (1 : ℕ) + (1 : ℕ) * Real.sqrt 2 = 1 + s2; push_cast; ring
    rw [heq] at h; exact h
  have hv_pi_le2 : freeVal e iπ ⟨1 + s2, h1ps2⟩ ≤ 2 := by
    set f : I →₀ ℕ := (e ⟨1 + s2, h1ps2⟩).toAdd
    have hiπ_pos' : 1 ≤ f iπ := hiπ_pos
    have hle : f iπ ≤ ∑ j ∈ f.support, f j := by
      have hmem : iπ ∈ f.support := Finsupp.mem_support_iff.mpr (by omega)
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    exact le_trans hle hOmega_le2
  have hv_other_le1 : ∀ j : I, j ≠ iπ → freeVal e j ⟨1 + s2, h1ps2⟩ ≤ 1 := by
    intro j hj
    set f : I →₀ ℕ := (e ⟨1 + s2, h1ps2⟩).toAdd
    have hiπ_pos' : 1 ≤ f iπ := hiπ_pos
    by_cases hfj : f j = 0
    · change f j ≤ 1; omega
    · have hmem1 : iπ ∈ f.support := Finsupp.mem_support_iff.mpr (by omega)
      have hmem2 : j ∈ f.support := Finsupp.mem_support_iff.mpr hfj
      classical
      have hsub : ({iπ, j} : Finset I) ⊆ f.support := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => f x) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hj)] at hle
      change f j ≤ 1
      change ∑ x ∈ f.support, f x ≤ 2 at hOmega_le2
      omega
  -- Lemma K1 gives `iσ` dividing both `√2` and `1 + √2`; since `√2 = freeAtom e is2`, `iσ = is2`!
  obtain ⟨_, iσ, hσ_s2, hσ_eps⟩ :=
    sqrt2_coprimality_lemma N h1 hge1 hmul hplus1 e hs2_mem iπ hiπ_ca hv_pi_le2 hv_other_le1
  have hiσ_eq : iσ = is2 := by
    have heq : (⟨s2, hs2_mem⟩ : M) = freeAtom e is2 := Subtype.ext his2_val.symm
    rw [heq] at hσ_s2
    exact eq_idx_of_freeVal_pos_atom e hσ_s2
  subst hiσ_eq
  -- Therefore `γ := (1 + √2) / √2 = 1 + √2 / 2 ∈ N`, and `1 + √2 = √2 * γ`!
  have hγ_div := div_atom_pow_mem_of_le hge1 e iσ 1 hσ_eps
  have hγ_eq : (1 + s2) / s2 ^ 1 = 1 + s2 / 2 := by
    rw [pow_one, div_eq_iff (by linarith : s2 ≠ 0)]
    linear_combination -hs2_sq / 2
  have hγ_mem : 1 + s2 / 2 ∈ N := by
    have h1' : (1 + s2) / s2 ^ 1 ∈ N := by simpa [his2_val, s2] using hγ_div
    exact hγ_eq ▸ h1'
  -- Moreover `γ = 1 + √2/2` is an atom (else `γ ≥ c^2 > 1.80 > 1.707 = γ`!)
  have hγ_atom : IsAtomIn N (1 + s2 / 2) := by
    refine ⟨hγ_mem, by linarith, fun u hu v hv huv => ?_⟩
    by_contra hne; push Not at hne
    have hu_gt : c < u := hgap u hu (lt_of_le_of_ne (hge1 u hu) (Ne.symm hne.1))
    have hv_gt : c < v := hgap v hv (lt_of_le_of_ne (hge1 v hv) (Ne.symm hne.2))
    have hc2_gt_γ : 1 + s2 / 2 < c ^ 2 := by
      have heq : c ^ 2 = 81 - 56 * s2 := by dsimp [c]; linear_combination 16 * hs2_sq
      rw [heq]; linarith
    nlinarith
  obtain ⟨iγ, hiγ⟩ := exists_idx_of_isAtom e hγ_atom
  have hiγ_val : (freeAtom e iγ).val = 1 + s2 / 2 := congr_arg Subtype.val hiγ
  have hM_eps : (⟨1 + s2, h1ps2⟩ : M) = freeAtom e iσ * freeAtom e iγ := by
    apply Subtype.ext
    change 1 + s2 = (freeAtom e iσ).val * (freeAtom e iγ).val
    rw [his2_val, hiγ_val]; linear_combination -hs2_sq / 2
  -- Common atom `iπ` divides `1 + √2 = √2 * γ`, so `iπ = iσ` (Subcase B1) or `iπ = iγ` (Subcase B2)!
  have hiπ_mem : iπ = iσ ∨ iπ = iγ := by
    rw [hM_eps, freeVal_mul] at hiπ_pos
    by_contra hne; push Not at hne
    rw [freeVal_freeAtom_ne e (Ne.symm hne.1), freeVal_freeAtom_ne e (Ne.symm hne.2)] at hiπ_pos
    omega
  have hca_eq : ∀ a b : ℕ, 0 < a → 0 < b →
      ∃ q ∈ N, (freeAtom e iπ).val * q = (a : ℝ) + (b : ℝ) * s2 := by
    intro a b ha hb
    have hq := div_atom_pow_mem_of_le hge1 e iπ 1 (hiπ_ca a b ha hb)
    refine ⟨((a : ℝ) + (b : ℝ) * s2) / (freeAtom e iπ).val, by simpa using hq, ?_⟩
    have hpos : 0 < (freeAtom e iπ).val := lt_trans zero_lt_one (freeAtom_gt_one hge1 e iπ)
    field_simp [hpos.ne']
  rcases hiπ_mem with rfl | rfl
  · -- Subcase B1 (`π(√2) = √2`), gap `(1 + √2)/2 ∉ N` since `(1 + √2)/2 < 7 - 4√2` (`162 < 169`)!
    have hca' : ∀ a b : ℕ, 0 < a → 0 < b → ∃ q ∈ N, s2 * q = (a : ℝ) + (b : ℝ) * s2 := by
      intro a b ha hb; simpa [his2_val] using hca_eq a b ha hb
    have hgap1 : (1 + s2) / 2 ∉ N := by
      intro hmem
      have hgt := hgap _ hmem (by linarith)
      linarith
    exact sqrt2_subcase_B1_impossible N h1 hge1 hmul hplus1 e hs2_atom hca' hgap1
  · -- Subcase B2 (`π(√2) = γ = 1 + √2/2`), gap `7 - 4√2 ∉ N`!
    have hca' : ∀ a b : ℕ, 0 < a → 0 < b →
        ∃ q ∈ N, (1 + s2 / 2) * q = (a : ℝ) + (b : ℝ) * s2 := by
      intro a b ha hb; simpa [hiγ_val] using hca_eq a b ha hb
    have hgap2 : 7 - 4 * s2 ∉ N := by
      intro hmem
      have hgt := hgap _ hmem hc_gt1
      linarith
    exact sqrt2_subcase_B2_impossible N h1 hge1 hmul hplus1 e hs2_mem hγ_atom hca' hgap2

/-- **Theorem K3 (`x0_ne_sqrt2` — Complete Unconditional Elimination of `x_0 = √2`):**
    No free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` with `N ∩ (1, √2) = ∅` can contain `√2`
    (unconditionally closing the lone remaining Subcase B3b of Theorem I!). -/
theorem x0_ne_sqrt2 (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hmin : ∀ w ∈ N, 1 < w → Real.sqrt 2 ≤ w) :
    Real.sqrt 2 ∉ N := by
  have ⟨hs2_lo, _⟩ := sqrt2_bounds_k
  exact sqrt2_not_mem_of_gap N h1 hge1 hmul hplus1 e (fun w hw hw1 => by
    have hge := hmin w hw hw1
    linarith)

/-- **Theorem K4 (`no_nonint_rational_ge_sqrt2`):**
    Extending Theorem C1 unconditionally from `x_0 > √2` to ALL `x_0 ≥ √2`:
    if `N ⊆ ℝ_{≥ 1}` is a free `+1`-closed submonoid with `N ∩ (1, √2) = ∅`,
    then `N ∩ ℚ = ℕ_{>0}`! -/
theorem no_nonint_rational_ge_sqrt2 (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hmin : ∀ w ∈ N, 1 < w → Real.sqrt 2 ≤ w) :
    ∀ q : ℚ, (q : ℝ) ∈ N → ∃ n : ℕ, 0 < n ∧ (n : ℝ) = (q : ℝ) := by
  have hs2_not_mem : Real.sqrt 2 ∉ N := x0_ne_sqrt2 N h1 hge1 hmul hplus1 e hmin
  refine no_nonint_rational_above_sqrt2 N h1 hge1 hmul hplus1 e (fun x hx hx1 => ?_)
  exact lt_of_le_of_ne (hmin x hx hx1) (fun h => hs2_not_mem (h ▸ hx))

/-! ### Part 2 (Theorem M): Base-`B` Horner–Frobenius & Complete `ℤ[1/q₁, 1/q₂]` Impossibility -/

/-- Constructive greedy base-`B` Horner polynomial decomposition:
    for coprime integers `A > B ≥ 2`, every `k : ℕ` and `n ≥ B * A^(k + 1)` admits
    a polynomial `P ∈ ℕ[X]` with `P.coeff 0 ≥ 1` (hence `P ≠ 0`) such that
    `(n : ℝ) = (B : ℝ)^k * P.eval₂ (Nat.cast : ℕ → ℝ) ((A : ℝ) / (B : ℝ))`. -/
private theorem base_B_horner_poly {A B : ℕ} (hcop : Nat.Coprime A B) (hB : 2 ≤ B) (hAB : B < A) :
    ∀ (k n : ℕ), B * A ^ (k + 1) ≤ n →
      ∃ P : Polynomial ℕ, 1 ≤ P.coeff 0 ∧
        (n : ℝ) = (B : ℝ) ^ k * Polynomial.eval₂ (Nat.castRingHom ℝ) ((A : ℝ) / (B : ℝ)) P := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hA3 : 3 ≤ A := by omega
    have h6 : 2 * 3 ≤ B * A ^ 1 := by
      rw [pow_one]; exact Nat.mul_le_mul hB hA3
    have hn' : B * A ^ 1 ≤ n := hn
    have hn_pos : 1 ≤ n := by omega
    refine ⟨Polynomial.C n, by simp [hn_pos], by simp⟩
  | succ k ih =>
    intro n hn
    have hcop_pow : Nat.Coprime (A ^ (k + 1)) B := hcop.pow_left (k + 1)
    have hB_pos : 0 < B := by omega
    have : NeZero B := ⟨by omega⟩
    -- Pick `c ∈ {0, ..., B - 1}` with `c * A^(k+1) ≡ n (mod B)` via `ZMod B` unit inverse!
    let u : (ZMod B)ˣ := ZMod.unitOfCoprime (A ^ (k + 1)) hcop_pow
    let cZ : ZMod B := (n : ZMod B) * (u⁻¹ : (ZMod B)ˣ)
    let c : ℕ := cZ.val
    have hc_lt : c < B := ZMod.val_lt cZ
    have hcong : (c : ZMod B) * ((A ^ (k + 1) : ℕ) : ZMod B) = (n : ZMod B) := by
      have hval : (c : ZMod B) = cZ := ZMod.natCast_zmod_val cZ
      have hu : ((A ^ (k + 1) : ℕ) : ZMod B) = (u : ZMod B) := by simp [u]
      rw [hval, hu]; dsimp [cZ]
      rw [mul_assoc, Units.inv_mul, mul_one]
    have hsub_ge : c * A ^ (k + 1) ≤ n := by
      have h1' : c * A ^ (k + 1) ≤ (B - 1) * A ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2' : (B - 1) * A ^ (k + 1) ≤ B * A ^ (k + 1 + 1) := by
        calc (B - 1) * A ^ (k + 1) ≤ B * A ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ B * (A ^ (k + 1) * A) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
          _ = B * A ^ (k + 1 + 1) := by ring
      omega
    have hdvd : B ∣ (n - c * A ^ (k + 1)) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hsub_ge, Nat.cast_mul, hcong, sub_self]
    let R : ℕ := (n - c * A ^ (k + 1)) / B
    have hBR : B * R + c * A ^ (k + 1) = n := by
      have h1' := Nat.mul_div_cancel' hdvd
      dsimp [R]; omega
    -- Show `R ≥ B * A^(k+1)` since `B * B + (B - 1) ≤ B * A` (as `B + 1 ≤ A`)!
    have hR_ge : B * A ^ (k + 1) ≤ R := by
      have hBA : B * B + (B - 1) ≤ B * A := by
        have h1' : B * (B + 1) ≤ B * A := Nat.mul_le_mul_left B (by omega)
        have h2' : B * (B + 1) = B * B + B := by ring
        omega
      have hBR_ge : B * (B * A ^ (k + 1)) ≤ B * R := by
        have h1' : (B - 1) * A ^ (k + 1) + B * (B * A ^ (k + 1)) ≤ B * A ^ (k + 1 + 1) := by
          calc (B - 1) * A ^ (k + 1) + B * (B * A ^ (k + 1))
              = (B * B + (B - 1)) * A ^ (k + 1) := by ring
            _ ≤ (B * A) * A ^ (k + 1) := Nat.mul_le_mul_right _ hBA
            _ = B * A ^ (k + 1 + 1) := by rw [pow_succ]; ring
        have h2' : c * A ^ (k + 1) ≤ (B - 1) * A ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      exact Nat.le_of_mul_le_mul_left hBR_ge hB_pos
    obtain ⟨Q, hQ0, hQeq⟩ := ih R hR_ge
    refine ⟨Q + Polynomial.C c * Polynomial.X ^ (k + 1), ?_, ?_⟩
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hQ0]
    · have hBR_R : (n : ℝ) = (B : ℝ) * (R : ℝ) + (c : ℝ) * (A : ℝ) ^ (k + 1) := by
        exact_mod_cast hBR.symm
      have hB_ne : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X]
      change (n : ℝ) = (B : ℝ) ^ (k + 1) *
        (Polynomial.eval₂ (Nat.castRingHom ℝ) ((A : ℝ) / (B : ℝ)) Q + (c : ℝ) * ((A : ℝ) / (B : ℝ)) ^ (k + 1))
      rw [mul_add, hBR_R, hQeq]
      rw [div_pow, pow_succ]
      field_simp [hB_ne]
      ring

/-- **Theorem M1 (`horner_frobenius_base_B_lemma`):**
    If coprime integers `A > B ≥ 2` satisfy `A / B ∈ N` in a free `+1`-closed submonoid
    `N ⊆ ℝ_{≥ 1}`, then for EVERY `k ≥ 1` and EVERY integer `n ≥ A * B * A^k`,
    `(n : ℝ) / (B : ℝ)^k ∈ N` (i.e. `B^k ∣_N n`). -/
theorem horner_frobenius_base_B_lemma (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {A B : ℕ} (hcop : Nat.Coprime A B) (hB : 2 ≤ B) (hAB : B < A)
    (hfrac : (A : ℝ) / (B : ℝ) ∈ N)
    (k n : ℕ) (hn : A * B * A ^ k ≤ n) :
    (n : ℝ) / (B : ℝ) ^ k ∈ N := by
  have hn' : B * A ^ (k + 1) ≤ n := by
    have : B * A ^ (k + 1) = A * B * A ^ k := by rw [pow_succ]; ring
    omega
  obtain ⟨P, hP0, hPeq⟩ := base_B_horner_poly hcop hB hAB k n hn'
  have hPne : P ≠ 0 := by
    intro h0; subst h0; simp at hP0
  have hPmem : Polynomial.eval₂ (Nat.castRingHom ℝ) ((A : ℝ) / (B : ℝ)) P ∈ N :=
    horner_semiring_lemma N h1 hmul hplus1 hfrac hPne
  have hBk_ne : (B : ℝ) ^ k ≠ 0 := by positivity
  have heq : (n : ℝ) / (B : ℝ) ^ k =
      Polynomial.eval₂ (Nat.castRingHom ℝ) ((A : ℝ) / (B : ℝ)) P := by
    rw [div_eq_iff hBk_ne, hPeq, mul_comm]
  exact heq ▸ hPmem

/-- Elementary integer Bernoulli amplification: if `1 ≤ b < a` and `M : ℕ`, then
    there exists `t ≥ 1` such that `M * b ^ t ≤ a ^ t` (no logarithms needed!). -/
private theorem exists_pow_ge_mul_pow {a b : ℕ} (hb : 1 ≤ b) (hlt : b < a) (M : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ M * b ^ t ≤ a ^ t := by
  -- Use `(a / b)^t = (1 + (a - b)/b)^t ≥ 1 + t * (a - b) / b ≥ 1 + t / b`!
  -- In pure `ℕ`: prove by induction on `t` that `b ^ t + t * b ^ (t - 1) ≤ a ^ t`?
  -- Even cleaner: prove `b * (b ^ t) + t * (b ^ t) ≤ b * (a ^ t)`! Wait:
  -- For `t ≥ 1`, prove `t * b ^ t ≤ b * a ^ t`? Check `a ≥ b + 1`:
  -- `(b + 1)^t ≥ b^t + t * b^(t - 1)` by binomial/induction, so multiplying by `b` gives
  -- `t * b^t ≤ b * (b + 1)^t ≤ b * a^t`! Take `t = M * b + 1`!
  have hind : ∀ t : ℕ, 1 ≤ t → t * b ^ t ≤ b * a ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; simp; exact Nat.le_mul_of_pos_right b (by omega)
      · have hih := ih (by omega)
        have hstep : (t + 1) * b ^ (t + 1) ≤ (t * b ^ t) * (b + 1) + b ^ (t + 1) := by
          have : (t + 1) * b ^ (t + 1) = t * b ^ t * b + b ^ (t + 1) := by rw [pow_succ]; ring
          have : 0 ≤ t * b ^ t := Nat.zero_le _
          linarith
        -- Actually even cleaner: `(t + 1) * b^(t+1) = t * b^(t+1) + b^(t+1) ≤ b * a^t * b + b * a^t = b * a^t * (b + 1) ≤ b * a^(t+1)`!
        have hb_le_a : b ^ t ≤ a ^ t := Nat.pow_le_pow_left (le_of_lt hlt) t
        have h1' : t * b ^ (t + 1) ≤ b * a ^ t * b := by
          calc t * b ^ (t + 1) = (t * b ^ t) * b := by rw [pow_succ]; ring
            _ ≤ (b * a ^ t) * b := Nat.mul_le_mul_right b hih
        have h2' : b ^ (t + 1) ≤ b * a ^ t := by
          calc b ^ (t + 1) = b * b ^ t := by rw [pow_succ']
            _ ≤ b * a ^ t := Nat.mul_le_mul_left b hb_le_a
        have h3' : b * a ^ t * b + b * a ^ t = b * a ^ t * (b + 1) := by ring
        have h4' : b * a ^ t * (b + 1) ≤ b * a ^ t * a := Nat.mul_le_mul_left _ (by omega)
        have h5' : b * a ^ t * a = b * a ^ (t + 1) := by rw [pow_succ]; ring
        have hsum : (t + 1) * b ^ (t + 1) = t * b ^ (t + 1) + b ^ (t + 1) := by ring
        omega
  refine ⟨M * b + 1, by omega, ?_⟩
  have h1' := hind (M * b + 1) (by omega)
  have h2' : (M * b) * b ^ (M * b + 1) ≤ (M * b + 1) * b ^ (M * b + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3' : b * (M * b ^ (M * b + 1)) = (M * b) * b ^ (M * b + 1) := by ring
  exact Nat.le_of_mul_le_mul_left (by omega : b * (M * b ^ (M * b + 1)) ≤ b * a ^ (M * b + 1)) (by omega)

/-- **Theorem M2 (`unimodular_2prime_cone_impossible` — Universal 10-Line 2-Prime Cone Kill):**
    For EVERY pair of distinct rational primes `q₁ ≠ q₂` and EVERY unimodular exponent tuple
    `u, v, w, z ≥ 1` with `u * w - v * z = 1`, `q₂^v < q₁^u`, and `q₁^z < q₂^w`,
    NO free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` can contain both `a := q₁^u / q₂^v` and
    `b := q₂^w / q₁^z` as atoms! (Simultaneously eliminates `<4/3, 9/8>` and ALL unimodular
    Stern–Brocot cones across every prime pair!) -/
theorem unimodular_2prime_cone_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hne : q₁ ≠ q₂)
    {u v w z : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z)
    (hdet : v * z + 1 = u * w)
    (hagt : q₂ ^ v < q₁ ^ u) (hbgt : q₁ ^ z < q₂ ^ w)
    (ha_atom : IsAtomIn N ((q₁ : ℝ) ^ u / (q₂ : ℝ) ^ v))
    (hb_atom : IsAtomIn N ((q₂ : ℝ) ^ w / (q₁ : ℝ) ^ z)) :
    False := by
  let M := realSubmonoid N h1 hmul
  set aR : ℝ := (q₁ : ℝ) ^ u / (q₂ : ℝ) ^ v
  set bR : ℝ := (q₂ : ℝ) ^ w / (q₁ : ℝ) ^ z
  have hq₁_pos : 0 < q₁ := hq₁.pos
  have hq₂_pos : 0 < q₂ := hq₂.pos
  have hq₁R_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
  have hq₂R_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂_pos
  -- Pick `p ∈ {2, 3, 5} \ {q₁, q₂}`: always prime and `p < q₁ * q₂`!
  have hp_ex : ∃ p : ℕ, Nat.Prime p ∧ p ≠ q₁ ∧ p ≠ q₂ ∧ p < q₁ * q₂ := by
    have hq₁_ge2 := hq₁.two_le
    have hq₂_ge2 := hq₂.two_le
    by_cases h2 : 2 ≠ q₁ ∧ 2 ≠ q₂
    · exact ⟨2, Nat.prime_two, h2.1, h2.2, by nlinarith⟩
    · by_cases h3 : 3 ≠ q₁ ∧ 3 ≠ q₂
      · have hge : 5 ≤ q₁ ∨ 5 ≤ q₂ := by
          by_contra hlt; push Not at hlt
          have hq1_4 : q₁ = 2 ∨ q₁ = 3 := by
            have := hq₁.eq_two_or_odd; omega
          have hq2_4 : q₂ = 2 ∨ q₂ = 3 := by
            have := hq₂.eq_two_or_odd; omega
          omega
        exact ⟨3, Nat.prime_three, h3.1, h3.2, by rcases hge with h | h <;> nlinarith⟩
      · -- `{q₁, q₂} = {2, 3}`, so take `p = 5 < 6 = q₁ * q₂`!
        have h23 : (q₁ = 2 ∧ q₂ = 3) ∨ (q₁ = 3 ∧ q₂ = 2) := by omega
        rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨5, by norm_num, by omega, by omega, by omega⟩
        · exact ⟨5, by norm_num, by omega, by omega, by omega⟩
  obtain ⟨p, hp, hp_ne1, hp_ne2, hp_lt⟩ := hp_ex
  have hp_pos : 0 < p := hp.pos
  -- Atom indices `ia ≠ ib` for `aR` and `bR`
  obtain ⟨ia, hia⟩ := exists_idx_of_isAtom e ha_atom
  obtain ⟨ib, hib⟩ := exists_idx_of_isAtom e hb_atom
  have hia_val : (freeAtom e ia).val = aR := congr_arg Subtype.val hia
  have hib_val : (freeAtom e ib).val = bR := congr_arg Subtype.val hib
  have hia_ne_ib : ia ≠ ib := by
    intro heq
    have hEqR : aR = bR := hia_val.symm.trans ((congr_arg (fun j => (freeAtom e j).val) heq).trans hib_val)
    have hmulR : (q₁ : ℝ) ^ (u + z) = (q₂ : ℝ) ^ (w + v) := by
      have h1' : (q₁ : ℝ) ^ u * (q₁ : ℝ) ^ z = (q₂ : ℝ) ^ w * (q₂ : ℝ) ^ v := by
        have h2' : (q₁ : ℝ) ^ u / (q₂ : ℝ) ^ v = (q₂ : ℝ) ^ w / (q₁ : ℝ) ^ z := hEqR
        rw [div_eq_div_iff (by positivity) (by positivity)] at h2'
        linarith
      rw [← pow_add, ← pow_add] at h1'; exact h1'
    have hmulN : q₁ ^ (u + z) = q₂ ^ (w + v) := by exact_mod_cast hmulR
    have hdvd : q₁ ∣ q₂ ^ (w + v) := by rw [← hmulN]; exact dvd_pow_self q₁ (by omega)
    exact hne ((hq₂.dvd_iff_eq hq₁.ne_one).mp (hq₁.dvd_of_dvd_pow hdvd)).symm
  -- Exact factorizations in `M`: `q₁ = a^w * b^v`, `q₂ = a^z * b^u`
  have hq₁_mem : (q₁ : ℝ) ∈ N := mem_nat_of_plus1 h1 hplus1 q₁ hq₁_pos
  have hq₂_mem : (q₂ : ℝ) ∈ N := mem_nat_of_plus1 h1 hplus1 q₂ hq₂_pos
  have hp_mem : (p : ℝ) ∈ N := mem_nat_of_plus1 h1 hplus1 p hp_pos
  have hq₁_fac : (⟨(q₁ : ℝ), hq₁_mem⟩ : M) = freeAtom e ia ^ w * freeAtom e ib ^ v := by
    apply Subtype.ext
    have hpow_val : ∀ (m : M) (k : ℕ), (m ^ k).val = m.val ^ k := by
      intro m k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ]; exact congr_arg (· * m.val) ih
    change (q₁ : ℝ) = (freeAtom e ia ^ w).val * (freeAtom e ib ^ v).val
    rw [hpow_val, hpow_val, hia_val, hib_val]
    dsimp [aR, bR]; rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [← hdet, pow_succ, show v * w = w * v by ring]
    field_simp [hq₁R_pos.ne', hq₂R_pos.ne']
    ring
  have hq₂_fac : (⟨(q₂ : ℝ), hq₂_mem⟩ : M) = freeAtom e ia ^ z * freeAtom e ib ^ u := by
    apply Subtype.ext
    have hpow_val : ∀ (m : M) (k : ℕ), (m ^ k).val = m.val ^ k := by
      intro m k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ]; exact congr_arg (· * m.val) ih
    change (q₂ : ℝ) = (freeAtom e ia ^ z).val * (freeAtom e ib ^ u).val
    rw [hpow_val, hpow_val, hia_val, hib_val]
    dsimp [aR, bR]; rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [show w * u = u * w by ring, ← hdet, pow_succ, show u * z = z * u by ring]
    field_simp [hq₁R_pos.ne', hq₂R_pos.ne']
  set X : ℕ := freeVal e ia ⟨(p : ℝ), hp_mem⟩
  set Y : ℕ := freeVal e ib ⟨(p : ℝ), hp_mem⟩
  have hcop_ab : Nat.Coprime (q₁ ^ u) (q₂ ^ v) :=
    (hq₁.coprime_iff_not_dvd.mpr fun hd => hne ((hq₂.dvd_iff_eq hq₁.ne_one).mp hd).symm).pow u v
  have hcop_ba : Nat.Coprime (q₂ ^ w) (q₁ ^ z) :=
    (hq₂.coprime_iff_not_dvd.mpr fun hd => hne ((hq₁.dvd_iff_eq hq₂.ne_one).mp hd)).pow w z
  -- Step 1: Prove `p^z < q₂^X` via Lemma M1 on `b = q₂^w / q₁^z`!
  have hX_gt : p ^ z < q₂ ^ X := by
    by_contra hle; push Not at hle
    have hlt : q₂ ^ X < p ^ z := lt_of_le_of_ne hle (fun heq => by
      have hdvd : p ∣ q₂ ^ X := by rw [heq]; exact dvd_pow_self p (by omega)
      exact hp_ne2 ((hq₂.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hdvd)).symm)
    have hlt_w : (q₂ ^ w) ^ X < (p ^ z) ^ w := by
      rw [← pow_mul, show w * X = X * w by ring, pow_mul]
      exact Nat.pow_lt_pow_left hlt (by omega)
    have hbase_pos : 1 ≤ (q₂ ^ w) ^ X := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hq₂_pos)
    obtain ⟨t, ht1, ht_ineq⟩ := exists_pow_ge_mul_pow hbase_pos hlt_w (q₂ ^ w * q₁ ^ z * q₂ ^ w)
    set k : ℕ := X * t + 1
    set r : ℕ := z * w * t
    have hN_ge : q₂ ^ w * q₁ ^ z * (q₂ ^ w) ^ k ≤ p ^ r := by
      have hlhs : q₂ ^ w * q₁ ^ z * (q₂ ^ w) ^ k = (q₂ ^ w * q₁ ^ z * q₂ ^ w) * ((q₂ ^ w) ^ X) ^ t := by
        dsimp [k]; rw [pow_succ, pow_mul]; ring
      have hrhs : p ^ r = ((p ^ z) ^ w) ^ t := by
        dsimp [r]; rw [← pow_mul, ← pow_mul]
        congr 1; ring
      rw [hlhs, hrhs]; exact ht_ineq
    have hq₁z_ge2 : 2 ≤ q₁ ^ z := by
      calc 2 ≤ q₁ := hq₁.two_le
        _ = q₁ ^ 1 := (pow_one _).symm
        _ ≤ q₁ ^ z := Nat.pow_le_pow_right hq₁_pos hz
    have hdiv := horner_frobenius_base_B_lemma N h1 hmul hplus1 hcop_ba hq₁z_ge2 hbgt
      (by simpa [bR] using hb_atom.1) k (p ^ r) hN_ge
    -- `(q₁^z)^k * ((p^r) / (q₁^z)^k) = p^r` in `M`!
    have hM_eq : (⟨(q₁ : ℝ), hq₁_mem⟩ : M) ^ (z * k) *
        ⟨((p ^ r : ℕ) : ℝ) / ((q₁ ^ z : ℕ) : ℝ) ^ k, hdiv⟩ =
        ⟨(p : ℝ), hp_mem⟩ ^ r := by
      apply Subtype.ext
      have hpow_val : ∀ (m : M) (n : ℕ), (m ^ n).val = m.val ^ n := by
        intro m n; induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ, pow_succ]; exact congr_arg (· * m.val) ih
      change (⟨(q₁ : ℝ), hq₁_mem⟩ ^ (z * k) : M).val * _ = (⟨(p : ℝ), hp_mem⟩ ^ r : M).val
      rw [hpow_val, hpow_val]; push_cast; rw [← pow_mul]
      exact mul_div_cancel₀ _ (by positivity)
    have hval := congr_arg (freeVal e ia) hM_eq
    rw [freeVal_mul, freeVal_pow, freeVal_pow, hq₁_fac, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_self, freeVal_freeAtom_ne e hia_ne_ib.symm] at hval
    have hX_eq : freeVal e ia ⟨(p : ℝ), hp_mem⟩ = X := rfl
    rw [hX_eq] at hval
    dsimp [k, r] at hval
    have : z * w * (X * t + 1) ≤ z * w * t * X := by nlinarith
    have hzw_pos : 0 < z * w := Nat.mul_pos (by omega) (by omega)
    nlinarith
  -- Step 2: Symmetrically prove `p^v < q₁^Y` via Lemma M1 on `a = q₁^u / q₂^v`!
  have hY_gt : p ^ v < q₁ ^ Y := by
    by_contra hle; push Not at hle
    have hlt : q₁ ^ Y < p ^ v := lt_of_le_of_ne hle (fun heq => by
      have hdvd : p ∣ q₁ ^ Y := by rw [heq]; exact dvd_pow_self p (by omega)
      exact hp_ne1 ((hq₁.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hdvd)).symm)
    have hlt_u : (q₁ ^ u) ^ Y < (p ^ v) ^ u := by
      rw [← pow_mul, show u * Y = Y * u by ring, pow_mul]
      exact Nat.pow_lt_pow_left hlt (by omega)
    have hbase_pos : 1 ≤ (q₁ ^ u) ^ Y := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hq₁_pos)
    obtain ⟨t, ht1, ht_ineq⟩ := exists_pow_ge_mul_pow hbase_pos hlt_u (q₁ ^ u * q₂ ^ v * q₁ ^ u)
    set k : ℕ := Y * t + 1
    set r : ℕ := v * u * t
    have hN_ge : q₁ ^ u * q₂ ^ v * (q₁ ^ u) ^ k ≤ p ^ r := by
      have hlhs : q₁ ^ u * q₂ ^ v * (q₁ ^ u) ^ k = (q₁ ^ u * q₂ ^ v * q₁ ^ u) * ((q₁ ^ u) ^ Y) ^ t := by
        dsimp [k]; rw [pow_succ, pow_mul]; ring
      have hrhs : p ^ r = ((p ^ v) ^ u) ^ t := by
        dsimp [r]; rw [← pow_mul, ← pow_mul]
        congr 1; ring
      rw [hlhs, hrhs]; exact ht_ineq
    have hq₂v_ge2 : 2 ≤ q₂ ^ v := by
      calc 2 ≤ q₂ := hq₂.two_le
        _ = q₂ ^ 1 := (pow_one _).symm
        _ ≤ q₂ ^ v := Nat.pow_le_pow_right hq₂_pos hv
    have hdiv := horner_frobenius_base_B_lemma N h1 hmul hplus1 hcop_ab hq₂v_ge2 hagt
      (by simpa [aR] using ha_atom.1) k (p ^ r) hN_ge
    have hM_eq : (⟨(q₂ : ℝ), hq₂_mem⟩ : M) ^ (v * k) *
        ⟨((p ^ r : ℕ) : ℝ) / ((q₂ ^ v : ℕ) : ℝ) ^ k, hdiv⟩ =
        ⟨(p : ℝ), hp_mem⟩ ^ r := by
      apply Subtype.ext
      have hpow_val : ∀ (m : M) (n : ℕ), (m ^ n).val = m.val ^ n := by
        intro m n; induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ, pow_succ]; exact congr_arg (· * m.val) ih
      change (⟨(q₂ : ℝ), hq₂_mem⟩ ^ (v * k) : M).val * _ = (⟨(p : ℝ), hp_mem⟩ ^ r : M).val
      rw [hpow_val, hpow_val]; push_cast; rw [← pow_mul]
      exact mul_div_cancel₀ _ (by positivity)
    have hval := congr_arg (freeVal e ib) hM_eq
    rw [freeVal_mul, freeVal_pow, freeVal_pow, hq₂_fac, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_self, freeVal_freeAtom_ne e hia_ne_ib] at hval
    have hY_eq : freeVal e ib ⟨(p : ℝ), hp_mem⟩ = Y := rfl
    rw [hY_eq] at hval
    dsimp [k, r] at hval
    have : v * u * (Y * t + 1) ≤ v * u * t * Y := by nlinarith
    have hvu_pos : 0 < v * u := Nat.mul_pos (by omega) (by omega)
    nlinarith
  -- Step 3: `a^X * b^Y ≤ p` (since `ia ≠ ib` are distinct atoms dividing `p` with multiplicities `X, Y`)!
  have hab_le_p : aR ^ X * bR ^ Y ≤ (p : ℝ) := by
    have hprod_le : ∀ j : I,
        freeVal e j (freeAtom e ia ^ X * freeAtom e ib ^ Y) ≤
        freeVal e j ⟨(p : ℝ), hp_mem⟩ := by
      intro j
      rw [freeVal_mul, freeVal_pow, freeVal_pow]
      by_cases hja : j = ia
      · subst hja; rw [freeVal_freeAtom_self, freeVal_freeAtom_ne e hia_ne_ib.symm]; simp [X]
      · by_cases hjb : j = ib
        · subst hjb; rw [freeVal_freeAtom_ne e (Ne.symm hja), freeVal_freeAtom_self]; simp [Y]
        · rw [freeVal_freeAtom_ne e (Ne.symm hja), freeVal_freeAtom_ne e (Ne.symm hjb)]; simp
    have hdiv := div_mem_of_freeVal_le hge1 e hprod_le
    have hpow_val : ∀ (m : M) (n : ℕ), (m ^ n).val = m.val ^ n := by
      intro m n; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ]; exact congr_arg (· * m.val) ih
    have hdenom : (freeAtom e ia ^ X * freeAtom e ib ^ Y).val = aR ^ X * bR ^ Y := by
      change (freeAtom e ia ^ X).val * (freeAtom e ib ^ Y).val = _
      rw [hpow_val, hpow_val, hia_val, hib_val]
    rw [hdenom] at hdiv
    have hpos : 0 < aR ^ X * bR ^ Y := by positivity
    exact (one_le_div hpos).mp (hge1 _ hdiv)
  -- Step 4: Write `A₀ := u*X - z*Y` and `B₀ := w*Y - v*X` in `ℤ`, so `aR^X * bR^Y = q₁^A₀ * q₂^B₀`
  -- AND `X = w*A₀ + z*B₀`, `Y = v*A₀ + u*B₀`, forcing `bR^A₀ > 1` (`A₀ ≥ 1`) and `aR^B₀ > 1` (`B₀ ≥ 1`)!
  set A₀ : ℤ := (u : ℤ) * (X : ℤ) - (z : ℤ) * (Y : ℤ)
  set B₀ : ℤ := (w : ℤ) * (Y : ℤ) - (v : ℤ) * (X : ℤ)
  have hdetZ : (u : ℤ) * (w : ℤ) - (v : ℤ) * (z : ℤ) = 1 := by
    have h : ((v * z + 1 : ℕ) : ℤ) = ((u * w : ℕ) : ℤ) := by exact_mod_cast hdet
    push_cast at h; linarith
  have hX_lin : (X : ℤ) = (w : ℤ) * A₀ + (z : ℤ) * B₀ := by
    dsimp [A₀, B₀]; linear_combination -(X : ℤ) * hdetZ
  have hY_lin : (Y : ℤ) = (v : ℤ) * A₀ + (u : ℤ) * B₀ := by
    dsimp [A₀, B₀]; linear_combination -(Y : ℤ) * hdetZ
  have hab_eq_zpow : aR ^ X * bR ^ Y = (q₁ : ℝ) ^ A₀ * (q₂ : ℝ) ^ B₀ := by
    dsimp [aR, bR]; rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    have h1' : (q₁ : ℝ) ^ (u * X) = (q₁ : ℝ) ^ A₀ * (q₁ : ℝ) ^ (z * Y) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq₁R_pos.ne']
      congr 1; dsimp [A₀]; ring
    have h2' : (q₂ : ℝ) ^ (w * Y) = (q₂ : ℝ) ^ B₀ * (q₂ : ℝ) ^ (v * X) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq₂R_pos.ne']
      congr 1; dsimp [B₀]; ring
    rw [h1', h2']; ring
  have haR_gt1 : (1 : ℝ) < aR := by
    dsimp [aR]; rw [one_lt_div (by positivity)]; exact_mod_cast hagt
  have hbR_gt1 : (1 : ℝ) < bR := by
    dsimp [bR]; rw [one_lt_div (by positivity)]; exact_mod_cast hbgt
  have hA₀_pos : 1 ≤ A₀ := by
    have h1' : (aR ^ X * bR ^ Y) ^ z ≤ (p : ℝ) ^ z := pow_le_pow_left₀ (by positivity) hab_le_p z
    have h2' : (p : ℝ) ^ z < (q₂ : ℝ) ^ X := by exact_mod_cast hX_gt
    have hlt : (q₁ : ℝ) ^ (A₀ * z) * (q₂ : ℝ) ^ (B₀ * z) < (q₂ : ℝ) ^ (X : ℤ) := by
      have h3' := lt_of_le_of_lt h1' h2'
      rw [hab_eq_zpow, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h3'
      simpa [zpow_natCast] using h3'
    have hratio : (1 : ℝ) < bR ^ A₀ := by
      have hbr : bR ^ A₀ = (q₂ : ℝ) ^ ((w : ℤ) * A₀) / (q₁ : ℝ) ^ ((z : ℤ) * A₀) := by
        dsimp [bR]; rw [div_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      rw [hbr, one_lt_div (by positivity)]
      have hmul' : (q₁ : ℝ) ^ (A₀ * (z : ℤ)) * (q₂ : ℝ) ^ (B₀ * (z : ℤ)) <
          (q₂ : ℝ) ^ ((w : ℤ) * A₀) * (q₂ : ℝ) ^ (B₀ * (z : ℤ)) := by
        rw [← zpow_add₀ hq₂R_pos.ne', show (w : ℤ) * A₀ + B₀ * (z : ℤ) = (X : ℤ) by linarith]
        exact hlt
      have hpos : (0 : ℝ) < (q₂ : ℝ) ^ (B₀ * (z : ℤ)) := by positivity
      have hcancel := lt_of_mul_lt_mul_right hmul' hpos.le
      rwa [mul_comm A₀ (z : ℤ)] at hcancel
    by_contra hle; push Not at hle
    have hle0 : A₀ ≤ 0 := by omega
    have hpow_le : bR ^ A₀ ≤ 1 := by
      have := zpow_le_zpow_right₀ (le_of_lt hbR_gt1) hle0
      simpa using this
    linarith
  have hB₀_pos : 1 ≤ B₀ := by
    have h1' : (aR ^ X * bR ^ Y) ^ v ≤ (p : ℝ) ^ v := pow_le_pow_left₀ (by positivity) hab_le_p v
    have h2' : (p : ℝ) ^ v < (q₁ : ℝ) ^ Y := by exact_mod_cast hY_gt
    have hlt : (q₁ : ℝ) ^ (A₀ * v) * (q₂ : ℝ) ^ (B₀ * v) < (q₁ : ℝ) ^ (Y : ℤ) := by
      have h3' := lt_of_le_of_lt h1' h2'
      rw [hab_eq_zpow, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h3'
      simpa [zpow_natCast] using h3'
    have hratio : (1 : ℝ) < aR ^ B₀ := by
      have har : aR ^ B₀ = (q₁ : ℝ) ^ ((u : ℤ) * B₀) / (q₂ : ℝ) ^ ((v : ℤ) * B₀) := by
        dsimp [aR]; rw [div_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      rw [har, one_lt_div (by positivity)]
      have hmul' : (q₁ : ℝ) ^ (A₀ * (v : ℤ)) * (q₂ : ℝ) ^ (B₀ * (v : ℤ)) <
          (q₁ : ℝ) ^ (A₀ * (v : ℤ)) * (q₁ : ℝ) ^ ((u : ℤ) * B₀) := by
        rw [← zpow_add₀ hq₁R_pos.ne', show A₀ * (v : ℤ) + (u : ℤ) * B₀ = (Y : ℤ) by linarith]
        exact hlt
      have hpos : (0 : ℝ) < (q₁ : ℝ) ^ (A₀ * (v : ℤ)) := by positivity
      have hcancel := lt_of_mul_lt_mul_left hmul' hpos.le
      rwa [mul_comm B₀ (v : ℤ)] at hcancel
    by_contra hle; push Not at hle
    have hle0 : B₀ ≤ 0 := by omega
    have hpow_le : aR ^ B₀ ≤ 1 := by
      have := zpow_le_zpow_right₀ (le_of_lt haR_gt1) hle0
      simpa using this
    linarith
  -- Final 2-line blow: `q₁ * q₂ ≤ q₁^A₀ * q₂^B₀ = a^X * b^Y ≤ p < q₁ * q₂`, CONTRADICTION!
  have hq₁_le : (q₁ : ℝ) ≤ (q₁ : ℝ) ^ A₀ := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ (q₁ : ℝ) by exact_mod_cast hq₁.one_lt.le) hA₀_pos
    simpa using this
  have hq₂_le : (q₂ : ℝ) ≤ (q₂ : ℝ) ^ B₀ := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ (q₂ : ℝ) by exact_mod_cast hq₂.one_lt.le) hB₀_pos
    simpa using this
  have hprod_ge : (q₁ : ℝ) * (q₂ : ℝ) ≤ aR ^ X * bR ^ Y := by
    rw [hab_eq_zpow]; exact mul_le_mul hq₁_le hq₂_le (by positivity) (by positivity)
  have hp_lt_R : (p : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hp_lt
  linarith

private theorem exists_coprime_mul_two_prime_pows {q₁ q₂ : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (n : ℕ) (hn : 0 < n) :
    ∃ k₁ k₂ m : ℕ, ¬ (q₁ ∣ m) ∧ ¬ (q₂ ∣ m) ∧ 0 < m ∧ n = q₁ ^ k₁ * q₂ ^ k₂ * m := by
  have extract : ∀ (p : ℕ), Nat.Prime p → ∀ t : ℕ, 0 < t →
      ∃ k m : ℕ, ¬ (p ∣ m) ∧ 0 < m ∧ t = p ^ k * m := by
    intro p hp t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases hd : p ∣ t
      · obtain ⟨k, m, hnd, hm, heq⟩ :=
          ih (t / p) (Nat.div_lt_self ht hp.one_lt) (Nat.div_pos (Nat.le_of_dvd ht hd) hp.pos)
        refine ⟨k + 1, m, hnd, hm, ?_⟩
        calc t = p * (t / p) := (Nat.mul_div_cancel' hd).symm
          _ = p * (p ^ k * m) := by rw [heq]
          _ = p ^ (k + 1) * m := by rw [pow_succ']; ring
      · exact ⟨0, t, hd, ht, by simp⟩
  obtain ⟨k₁, m₁, hnd1, hm1, rfl⟩ := extract q₁ hq₁ n hn
  obtain ⟨k₂, m, hnd2, hm, rfl⟩ := extract q₂ hq₂ m₁ hm1
  refine ⟨k₁, k₂, m, fun hd => hnd1 (dvd_mul_of_dvd_right hd _), hnd2, hm, by ring⟩

private theorem unique_two_prime_zpow {q₁ q₂ : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hne : q₁ ≠ q₂)
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h11 : ¬ q₁ ∣ m₁) (h21 : ¬ q₂ ∣ m₁) (h12 : ¬ q₁ ∣ m₂) (h22 : ¬ q₂ ∣ m₂)
    {a₁ b₁ a₂ b₂ : ℤ}
    (heq : (m₁ : ℝ) * (q₁ : ℝ) ^ a₁ * (q₂ : ℝ) ^ b₁ =
      (m₂ : ℝ) * (q₁ : ℝ) ^ a₂ * (q₂ : ℝ) ^ b₂) :
    m₁ = m₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hq₁R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁.pos
  have hq₂R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  -- Clear negative powers by multiplying both sides by `q₁^K₁ * q₂^K₂` with `K₁, K₂ : ℕ` large
  set K₁ : ℕ := a₁.natAbs + a₂.natAbs
  set K₂ : ℕ := b₁.natAbs + b₂.natAbs
  have ha₁_nn : 0 ≤ a₁ + (K₁ : ℤ) := by omega
  have ha₂_nn : 0 ≤ a₂ + (K₁ : ℤ) := by omega
  have hb₁_nn : 0 ≤ b₁ + (K₂ : ℤ) := by omega
  have hb₂_nn : 0 ≤ b₂ + (K₂ : ℤ) := by omega
  lift (a₁ + (K₁ : ℤ)) to ℕ using ha₁_nn with u₁ hu₁
  lift (a₂ + (K₁ : ℤ)) to ℕ using ha₂_nn with u₂ hu₂
  lift (b₁ + (K₂ : ℤ)) to ℕ using hb₁_nn with v₁ hv₁
  lift (b₂ + (K₂ : ℤ)) to ℕ using hb₂_nn with v₂ hv₂
  have hmulR : ((m₁ * q₁ ^ u₁ * q₂ ^ v₁ : ℕ) : ℝ) = ((m₂ * q₁ ^ u₂ * q₂ ^ v₂ : ℕ) : ℝ) := by
    have h := congr_arg (· * (q₁ : ℝ) ^ (K₁ : ℤ) * (q₂ : ℝ) ^ (K₂ : ℤ)) heq
    have hL : (m₁ : ℝ) * (q₁ : ℝ) ^ a₁ * (q₂ : ℝ) ^ b₁ * (q₁ : ℝ) ^ (K₁ : ℤ) * (q₂ : ℝ) ^ (K₂ : ℤ) =
        (m₁ : ℝ) * (q₁ : ℝ) ^ u₁ * (q₂ : ℝ) ^ v₁ := by
      have h1' : (q₁ : ℝ) ^ a₁ * (q₁ : ℝ) ^ (K₁ : ℤ) = (q₁ : ℝ) ^ u₁ := by
        rw [← zpow_add₀ hq₁R.ne', ← hu₁, zpow_natCast]
      have h2' : (q₂ : ℝ) ^ b₁ * (q₂ : ℝ) ^ (K₂ : ℤ) = (q₂ : ℝ) ^ v₁ := by
        rw [← zpow_add₀ hq₂R.ne', ← hv₁, zpow_natCast]
      linear_combination (m₁ : ℝ) * (q₂ : ℝ) ^ b₁ * (q₂ : ℝ) ^ (K₂ : ℤ) * h1' +
        (m₁ : ℝ) * (q₁ : ℝ) ^ u₁ * h2'
    have hR : (m₂ : ℝ) * (q₁ : ℝ) ^ a₂ * (q₂ : ℝ) ^ b₂ * (q₁ : ℝ) ^ (K₁ : ℤ) * (q₂ : ℝ) ^ (K₂ : ℤ) =
        (m₂ : ℝ) * (q₁ : ℝ) ^ u₂ * (q₂ : ℝ) ^ v₂ := by
      have h1' : (q₁ : ℝ) ^ a₂ * (q₁ : ℝ) ^ (K₁ : ℤ) = (q₁ : ℝ) ^ u₂ := by
        rw [← zpow_add₀ hq₁R.ne', ← hu₂, zpow_natCast]
      have h2' : (q₂ : ℝ) ^ b₂ * (q₂ : ℝ) ^ (K₂ : ℤ) = (q₂ : ℝ) ^ v₂ := by
        rw [← zpow_add₀ hq₂R.ne', ← hv₂, zpow_natCast]
      linear_combination (m₂ : ℝ) * (q₂ : ℝ) ^ b₂ * (q₂ : ℝ) ^ (K₂ : ℤ) * h1' +
        (m₂ : ℝ) * (q₁ : ℝ) ^ u₂ * h2'
    push_cast; linarith
  have hmulN : m₁ * q₁ ^ u₁ * q₂ ^ v₁ = m₂ * q₁ ^ u₂ * q₂ ^ v₂ := by exact_mod_cast hmulR
  -- Compare `q₁`-adic and `q₂`-adic valuations using `Nat.factorization`!
  have hfac := congr_arg Nat.factorization hmulN
  have hcop12 : ¬ q₁ ∣ q₂ := fun hd => hne ((hq₂.dvd_iff_eq hq₁.ne_one).mp hd).symm
  have hcop21 : ¬ q₂ ∣ q₁ := fun hd => hne ((hq₁.dvd_iff_eq hq₂.ne_one).mp hd)
  have hu_eq : u₁ = u₂ := by
    have h := congr_arg (fun f => f q₁) hfac
    simp [Nat.factorization_mul, Nat.factorization_pow, hm₁.ne', hm₂.ne', hq₁.ne_zero, hq₂.ne_zero,
      Nat.factorization_eq_zero_of_not_dvd h11, Nat.factorization_eq_zero_of_not_dvd h12,
      Nat.factorization_eq_zero_of_not_dvd hcop12, hq₁.factorization_self] at h
    exact h
  have hv_eq : v₁ = v₂ := by
    have h := congr_arg (fun f => f q₂) hfac
    simp [Nat.factorization_mul, Nat.factorization_pow, hm₁.ne', hm₂.ne', hq₁.ne_zero, hq₂.ne_zero,
      Nat.factorization_eq_zero_of_not_dvd h21, Nat.factorization_eq_zero_of_not_dvd h22,
      Nat.factorization_eq_zero_of_not_dvd hcop21, hq₂.factorization_self] at h
    exact h
  have hm_eq : m₁ = m₂ := by
    rw [hu_eq, hv_eq] at hmulN
    have hpos : 0 < q₁ ^ u₂ * q₂ ^ v₂ := Nat.mul_pos (pow_pos hq₁.pos _) (pow_pos hq₂.pos _)
    have hmulN' : m₁ * (q₁ ^ u₂ * q₂ ^ v₂) = m₂ * (q₁ ^ u₂ * q₂ ^ v₂) := by linarith
    exact Nat.eq_of_mul_eq_mul_right hpos hmulN'
  exact ⟨hm_eq, by omega, by omega⟩

/-- **Theorem M3 (`z_inv_q1_q2_impossibility` — Complete `ℤ[1/q₁, 1/q₂]` Impossibility for ALL Prime Pairs):**
    For EVERY pair of distinct rational primes `q₁ ≠ q₂`, NO free `+1`-closed multiplicative
    submonoid `N ⊆ ℤ[1/q₁, 1/q₂] ∩ [1, ∞)` strictly contains `ℕ_{>0}`! -/
theorem z_inv_q1_q2_impossibility (q₁ q₂ : ℕ) (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (hne : q₁ ≠ q₂)
    (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    (htwop : ∀ x ∈ N, ∃ m k₁ k₂ : ℕ, 0 < m ∧ x = (m : ℝ) / ((q₁ : ℝ) ^ k₁ * (q₂ : ℝ) ^ k₂))
    (hstrict : ∃ x ∈ N, ∀ n : ℕ, (n : ℝ) ≠ x)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)) :
    False := by
  classical
  let M := realSubmonoid N h1 hmul
  have hq₁R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁.pos
  have hq₂R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  -- Canonical representation of every `x ∈ N` as `m * q₁^a * q₂^b` (`q₁, q₂ ∤ m`, `0 < m`)
  have hrep : ∀ x ∈ N, ∃ (m : ℕ) (a b : ℤ),
      ¬ (q₁ ∣ m) ∧ ¬ (q₂ ∣ m) ∧ 0 < m ∧ x = (m : ℝ) * (q₁ : ℝ) ^ a * (q₂ : ℝ) ^ b := by
    intro x hx
    obtain ⟨n, k₁, k₂, hn, rfl⟩ := htwop x hx
    obtain ⟨j₁, j₂, m, h1m, h2m, hm, rfl⟩ := exists_coprime_mul_two_prime_pows hq₁ hq₂ n hn
    refine ⟨m, (j₁ : ℤ) - (k₁ : ℤ), (j₂ : ℤ) - (k₂ : ℤ), h1m, h2m, hm, ?_⟩
    rw [zpow_sub₀ hq₁R.ne', zpow_sub₀ hq₂R.ne', zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    push_cast; ring
  have hq₁_mem : (q₁ : ℝ) ∈ N := mem_nat_of_plus1 h1 hplus1 q₁ hq₁.pos
  have hq₂_mem : (q₂ : ℝ) ∈ N := mem_nat_of_plus1 h1 hplus1 q₂ hq₂.pos
  let q₁M : M := ⟨(q₁ : ℝ), hq₁_mem⟩
  let q₂M : M := ⟨(q₂ : ℝ), hq₂_mem⟩
  let f₁ : I →₀ ℕ := (e q₁M).toAdd
  let f₂ : I →₀ ℕ := (e q₂M).toAdd
  let S : Finset I := f₁.support ∪ f₂.support
  -- Every `i ∈ S` divides `q₁ * q₂` in `N`, hence has canonical form `q₁^(v1 i) * q₂^(v2 i)`!
  have hatom_form : ∀ i ∈ S, ∃ a b : ℤ,
      (freeAtom e i).val = (q₁ : ℝ) ^ a * (q₂ : ℝ) ^ b := by
    intro i hi
    have hdvd_12 : 1 ≤ freeVal e i (q₁M * q₂M) := by
      rw [freeVal_mul]
      simp only [S, Finset.mem_union, Finsupp.mem_support_iff] at hi
      change 1 ≤ f₁ i + f₂ i
      omega
    have hq_mem := div_atom_pow_mem_of_le hge1 e i 1 hdvd_12
    have hprod_eq : (freeAtom e i).val * (((q₁M * q₂M).val) / (freeAtom e i).val ^ 1) =
        (q₁ : ℝ) * (q₂ : ℝ) := by
      rw [pow_one, mul_div_cancel₀ _ (lt_trans zero_lt_one (freeAtom_gt_one hge1 e i)).ne']
      rfl
    obtain ⟨m₁, a₁, b₁, h11, h21, hm1, hx1⟩ := hrep _ (freeAtom e i).2
    obtain ⟨m₂, a₂, b₂, h12, h22, hm2, hx2⟩ := hrep _ hq_mem
    have hcanon : ((m₁ * m₂ : ℕ) : ℝ) * (q₁ : ℝ) ^ (a₁ + a₂) * (q₂ : ℝ) ^ (b₁ + b₂) =
        ((1 : ℕ) : ℝ) * (q₁ : ℝ) ^ (1 : ℤ) * (q₂ : ℝ) ^ (1 : ℤ) := by
      calc ((m₁ * m₂ : ℕ) : ℝ) * (q₁ : ℝ) ^ (a₁ + a₂) * (q₂ : ℝ) ^ (b₁ + b₂)
          = ((m₁ : ℝ) * (q₁ : ℝ) ^ a₁ * (q₂ : ℝ) ^ b₁) *
            ((m₂ : ℝ) * (q₁ : ℝ) ^ a₂ * (q₂ : ℝ) ^ b₂) := by
              rw [zpow_add₀ hq₁R.ne', zpow_add₀ hq₂R.ne']; push_cast; ring
        _ = (freeAtom e i).val * (((q₁M * q₂M).val) / (freeAtom e i).val ^ 1) := by rw [← hx1, ← hx2]
        _ = (q₁ : ℝ) * (q₂ : ℝ) := hprod_eq
        _ = ((1 : ℕ) : ℝ) * (q₁ : ℝ) ^ (1 : ℤ) * (q₂ : ℝ) ^ (1 : ℤ) := by
              rw [zpow_one, zpow_one]; norm_num
    have h1_12 : ¬ q₁ ∣ (m₁ * m₂) := fun hd =>
      (hq₁.dvd_mul.mp hd).elim h11 h12
    have h2_12 : ¬ q₂ ∣ (m₁ * m₂) := fun hd =>
      (hq₂.dvd_mul.mp hd).elim h21 h22
    have ⟨hm_eq, _, _⟩ := unique_two_prime_zpow hq₁ hq₂ hne (Nat.mul_pos hm1 hm2) (by norm_num)
      h1_12 h2_12 hq₁.not_dvd_one hq₂.not_dvd_one hcanon
    have hm1_eq : m₁ = 1 := Nat.eq_one_of_mul_eq_one_right hm_eq
    refine ⟨a₁, b₁, ?_⟩
    rw [hx1, hm1_eq]; simp
  choose v1 v2 hv_eq using fun (i : S) => hatom_form i.1 i.2
  let V1 : I → ℤ := fun i => if h : i ∈ S then v1 ⟨i, h⟩ else 0
  let V2 : I → ℤ := fun i => if h : i ∈ S then v2 ⟨i, h⟩ else 0
  have hV_eq : ∀ i ∈ S, (freeAtom e i).val = (q₁ : ℝ) ^ (V1 i) * (q₂ : ℝ) ^ (V2 i) := by
    intro i hi; simp only [V1, V2, hi, ↓reduceDIte]; exact hv_eq ⟨i, hi⟩
  -- Helper: any finite product over `S` has exact `q₁, q₂` exponents!
  have hprod_val_eq : ∀ (g : I → ℕ),
      (∏ i ∈ S, freeAtom e i ^ (g i)).val =
        (q₁ : ℝ) ^ (∑ i ∈ S, (g i : ℤ) * V1 i) * (q₂ : ℝ) ^ (∑ i ∈ S, (g i : ℤ) * V2 i) := by
    intro g
    have hval_prod : ∀ (T : Finset I), T ⊆ S →
        (∏ i ∈ T, freeAtom e i ^ (g i)).val =
          (q₁ : ℝ) ^ (∑ i ∈ T, (g i : ℤ) * V1 i) * (q₂ : ℝ) ^ (∑ i ∈ T, (g i : ℤ) * V2 i) := by
      intro T hT
      induction T using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have haS : a ∈ S := hT (Finset.mem_insert_self a s)
        have hsS : s ⊆ S := fun x hx => hT (Finset.mem_insert_of_mem hx)
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
        have hmul_val : (freeAtom e a ^ g a * ∏ i ∈ s, freeAtom e i ^ g i).val =
            (freeAtom e a).val ^ g a * (∏ i ∈ s, freeAtom e i ^ g i).val := by
          have hpow_val : ∀ (m : M) (k : ℕ), (m ^ k).val = m.val ^ k := by
            intro m k; induction k with
            | zero => rfl
            | succ k ihk => rw [pow_succ, pow_succ]; exact congr_arg (· * m.val) ihk
          exact congr_arg (· * _) (hpow_val _ _)
        rw [hmul_val, ih hsS, hV_eq a haS, mul_pow, zpow_add₀ hq₁R.ne', zpow_add₀ hq₂R.ne',
          ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
        rw [mul_comm (V1 a), mul_comm (V2 a)]; ring
    exact hval_prod S (Finset.Subset.refl S)
  -- Express `q₁M` and `q₂M` as products over `S`!
  have hfac_S : ∀ (x : M), (e x).toAdd.support ⊆ S →
      x = ∏ i ∈ S, freeAtom e i ^ ((e x).toAdd i) := by
    intro x hsub
    apply e.injective
    rw [map_prod]
    have hmap : ∀ i, e (freeAtom e i ^ (e x).toAdd i) =
        Multiplicative.ofAdd (Finsupp.single i ((e x).toAdd i)) := by
      intro i
      rw [map_pow, freeAtom, MulEquiv.apply_symm_apply]
      rw [← ofAdd_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [hmap]
    have hprod_ofAdd : ∀ (T : Finset I) (g : I → I →₀ ℕ),
        ∏ i ∈ T, Multiplicative.ofAdd (g i) = Multiplicative.ofAdd (∑ i ∈ T, g i) := by
      intro T g
      induction T using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ofAdd_add]
    rw [hprod_ofAdd]
    have hsum : ∑ i ∈ S, Finsupp.single i ((e x).toAdd i) = (e x).toAdd := by
      rw [← Finset.sum_subset hsub (fun i _ hi => by
        have h0 : (e x).toAdd i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [h0])]
      exact Finsupp.sum_single (e x).toAdd
    rw [hsum]; rfl
  have hq₁_prod := congr_arg Subtype.val (hfac_S q₁M Finset.subset_union_left)
  have hq₂_prod := congr_arg Subtype.val (hfac_S q₂M Finset.subset_union_right)
  rw [hprod_val_eq] at hq₁_prod hq₂_prod
  have hlin1 : (∑ i ∈ S, (f₁ i : ℤ) * V1 i) = 1 ∧ (∑ i ∈ S, (f₁ i : ℤ) * V2 i) = 0 := by
    have hcanon : ((1 : ℕ) : ℝ) * (q₁ : ℝ) ^ (1 : ℤ) * (q₂ : ℝ) ^ (0 : ℤ) =
        ((1 : ℕ) : ℝ) * (q₁ : ℝ) ^ (∑ i ∈ S, (f₁ i : ℤ) * V1 i) *
          (q₂ : ℝ) ^ (∑ i ∈ S, (f₁ i : ℤ) * V2 i) := by
      simpa [f₁] using hq₁_prod
    have ⟨_, h1', h2'⟩ := unique_two_prime_zpow hq₁ hq₂ hne (by norm_num) (by norm_num)
      hq₁.not_dvd_one hq₂.not_dvd_one hq₁.not_dvd_one hq₂.not_dvd_one hcanon
    exact ⟨h1'.symm, h2'.symm⟩
  have hlin2 : (∑ i ∈ S, (f₂ i : ℤ) * V1 i) = 0 ∧ (∑ i ∈ S, (f₂ i : ℤ) * V2 i) = 1 := by
    have hcanon : ((1 : ℕ) : ℝ) * (q₁ : ℝ) ^ (0 : ℤ) * (q₂ : ℝ) ^ (1 : ℤ) =
        ((1 : ℕ) : ℝ) * (q₁ : ℝ) ^ (∑ i ∈ S, (f₂ i : ℤ) * V1 i) *
          (q₂ : ℝ) ^ (∑ i ∈ S, (f₂ i : ℤ) * V2 i) := by
      simpa [f₂] using hq₂_prod
    have ⟨_, h1', h2'⟩ := unique_two_prime_zpow hq₁ hq₂ hne (by norm_num) (by norm_num)
      hq₁.not_dvd_one hq₂.not_dvd_one hq₁.not_dvd_one hq₂.not_dvd_one hcanon
    exact ⟨h1'.symm, h2'.symm⟩
  -- Key freeness fact: NO nontrivial `ℤ`-linear relation exists among `{(V1 i, V2 i) | i ∈ S}`!
  have hlin_indep : ∀ c : I → ℤ,
      (∑ i ∈ S, c i * V1 i) = 0 → (∑ i ∈ S, c i * V2 i) = 0 → ∀ i ∈ S, c i = 0 := by
    intro c hc1 hc2
    let p : I → ℕ := fun i => (c i).toNat
    let n : I → ℕ := fun i => (-c i).toNat
    have hpn : ∀ i, (p i : ℤ) - (n i : ℤ) = c i := fun i => by dsimp [p, n]; omega
    have hprod_eqR : (∏ i ∈ S, freeAtom e i ^ p i).val = (∏ i ∈ S, freeAtom e i ^ n i).val := by
      rw [hprod_val_eq, hprod_val_eq]
      have h1' : (∑ i ∈ S, (p i : ℤ) * V1 i) = ∑ i ∈ S, (n i : ℤ) * V1 i := by
        have hsub : (∑ i ∈ S, (p i : ℤ) * V1 i) - (∑ i ∈ S, (n i : ℤ) * V1 i) = 0 := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ i ∈ S, ((p i : ℤ) * V1 i - (n i : ℤ) * V1 i)
              = ∑ i ∈ S, c i * V1 i := Finset.sum_congr rfl fun i _ => by rw [← sub_mul, hpn]
            _ = 0 := hc1
        linarith
      have h2' : (∑ i ∈ S, (p i : ℤ) * V2 i) = ∑ i ∈ S, (n i : ℤ) * V2 i := by
        have hsub : (∑ i ∈ S, (p i : ℤ) * V2 i) - (∑ i ∈ S, (n i : ℤ) * V2 i) = 0 := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ i ∈ S, ((p i : ℤ) * V2 i - (n i : ℤ) * V2 i)
              = ∑ i ∈ S, c i * V2 i := Finset.sum_congr rfl fun i _ => by rw [← sub_mul, hpn]
            _ = 0 := hc2
        linarith
      rw [h1', h2']
    have hprod_eqM : (∏ i ∈ S, freeAtom e i ^ p i) = (∏ i ∈ S, freeAtom e i ^ n i) :=
      Subtype.ext hprod_eqR
    intro i hi
    have hval := congr_arg (freeVal e i) hprod_eqM
    have hfv_prod : ∀ g : I → ℕ,
        freeVal e i (∏ j ∈ S, freeAtom e j ^ g j) = g i := by
      intro g
      have hsum : ∀ T : Finset I,
          freeVal e i (∏ j ∈ T, freeAtom e j ^ g j) = ∑ j ∈ T, if j = i then g j else 0 := by
        intro T
        induction T using Finset.induction with
        | empty => simp [freeVal_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, freeVal_mul, ih, freeVal_pow]
          by_cases hia : a = i
          · subst hia; simp [freeVal_freeAtom_self]
          · simp [hia, freeVal_freeAtom_ne e hia]
      rw [hsum S, Finset.sum_ite_eq' S i g, ite_eq_left_iff.mpr (fun h => absurd hi h)]
    rw [hfv_prod p, hfv_prod n] at hval
    have := hpn i; omega
  -- Prove `S.card = 2` directly from `hlin1`, `hlin2`, and `hlin_indep`!
  have hS_card : S.card = 2 := by
    have hge2 : 2 ≤ S.card := by
      by_contra hlt; push Not at hlt
      rcases Nat.lt_succ_iff.mp hlt |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h0 | h1c
      · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
        rw [hSe] at hlin1; simp at hlin1
      · obtain ⟨i₀, hSi⟩ := Finset.card_eq_one.mp h1c
        rw [hSi] at hlin1 hlin2; simp at hlin1 hlin2
        have hV20 : V2 i₀ = 0 := by
          rcases hlin1.2 with hf0 | hv0
          · rw [hf0] at hlin1; simp at hlin1
          · exact hv0
        rw [hV20, mul_zero] at hlin2; omega
    have hle2 : S.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ :
          ∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
        have h1' : 0 < S.card := by omega
        obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp h1'
        have h2' : 0 < (S.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
        obtain ⟨i₂, hi₂'⟩ := Finset.card_pos.mp h2'
        have h3' : 0 < ((S.erase i₁).erase i₂).card := by
          rw [Finset.card_erase_of_mem hi₂', Finset.card_erase_of_mem hi₁]; omega
        obtain ⟨i₃, hi₃'⟩ := Finset.card_pos.mp h3'
        exact ⟨i₁, hi₁, i₂, Finset.mem_of_mem_erase hi₂',
          i₃, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃'),
          (Finset.ne_of_mem_erase hi₂').symm,
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi₃')).symm,
          (Finset.ne_of_mem_erase hi₃').symm⟩
      -- Explicit 3-vector relation `c₁ = det(v₂, v₃)`, `c₂ = det(v₃, v₁)`, `c₃ = det(v₁, v₂)`!
      let d₁ : ℤ := V1 i₂ * V2 i₃ - V2 i₂ * V1 i₃
      let d₂ : ℤ := V1 i₃ * V2 i₁ - V2 i₃ * V1 i₁
      let d₃ : ℤ := V1 i₁ * V2 i₂ - V2 i₁ * V1 i₂
      let c : I → ℤ := fun i => if i = i₁ then d₁ else if i = i₂ then d₂ else if i = i₃ then d₃ else 0
      have hsum_c : ∀ F : I → ℤ, ∑ i ∈ S, c i * F i = d₁ * F i₁ + d₂ * F i₂ + d₃ * F i₃ := by
        intro F
        have hsub : ({i₁, i₂, i₃} : Finset I) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub (fun x _ hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [c, hx.1, hx.2.1, hx.2.2])]
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
        simp [c, h12.symm, h13.symm, h23.symm]; ring
      have hc0 := hlin_indep c (by rw [hsum_c]; dsimp [d₁, d₂, d₃]; ring)
        (by rw [hsum_c]; dsimp [d₁, d₂, d₃]; ring)
      have hd₃0 : d₃ = 0 := by
        have := hc0 i₃ hi₃; simp [c, h13.symm, h23.symm] at this; exact this
      -- Now `(V1 i₁, V2 i₁)` and `(V1 i₂, V2 i₂)` have zero determinant `d₃ = 0`!
      have hnz : V1 i₁ ≠ 0 ∨ V2 i₁ ≠ 0 := by
        by_contra h0; push Not at h0
        have hgt := freeAtom_gt_one hge1 e i₁
        rw [hV_eq i₁ hi₁, h0.1, h0.2] at hgt; norm_num at hgt
      rcases hnz with hV1_ne | hV2_ne
      · let c' : I → ℤ := fun i => if i = i₁ then V1 i₂ else if i = i₂ then -V1 i₁ else 0
        have hsum_c' : ∀ F : I → ℤ, ∑ i ∈ S, c' i * F i = V1 i₂ * F i₁ + (-V1 i₁) * F i₂ := by
          intro F
          have hsub : ({i₁, i₂} : Finset I) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub (fun x _ hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [c', hx.1, hx.2])]
          rw [Finset.sum_pair h12]; simp [c', h12.symm]
        have hc'0 := hlin_indep c' (by rw [hsum_c']; ring)
          (by rw [hsum_c']; dsimp [d₃] at hd₃0; linarith) i₂ hi₂
        simp [c', h12.symm] at hc'0; exact hV1_ne hc'0
      · let c' : I → ℤ := fun i => if i = i₁ then V2 i₂ else if i = i₂ then -V2 i₁ else 0
        have hsum_c' : ∀ F : I → ℤ, ∑ i ∈ S, c' i * F i = V2 i₂ * F i₁ + (-V2 i₁) * F i₂ := by
          intro F
          have hsub : ({i₁, i₂} : Finset I) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub (fun x _ hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [c', hx.1, hx.2])]
          rw [Finset.sum_pair h12]; simp [c', h12.symm]
        have hc'0 := hlin_indep c' (by rw [hsum_c']; dsimp [d₃] at hd₃0; linarith)
          (by rw [hsum_c']; ring) i₂ hi₂
        simp [c', h12.symm] at hc'0; exact hV2_ne hc'0
    omega
  -- Write `S = {ia, ib}` with `ia ≠ ib`, orient so `det = u*w - v*z = +1`!
  obtain ⟨i₁, i₂, hi12, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  rw [hS_eq, Finset.sum_pair hi12, Finset.sum_pair hi12] at hlin1 hlin2
  have hdet_mul : ((f₁ i₁ : ℤ) * (f₂ i₂ : ℤ) - (f₁ i₂ : ℤ) * (f₂ i₁ : ℤ)) *
      (V1 i₁ * V2 i₂ - V2 i₁ * V1 i₂) = 1 := by
    calc ((f₁ i₁ : ℤ) * (f₂ i₂ : ℤ) - (f₁ i₂ : ℤ) * (f₂ i₁ : ℤ)) *
          (V1 i₁ * V2 i₂ - V2 i₁ * V1 i₂)
        = ((f₁ i₁ : ℤ) * V1 i₁ + (f₁ i₂ : ℤ) * V1 i₂) *
          ((f₂ i₁ : ℤ) * V2 i₁ + (f₂ i₂ : ℤ) * V2 i₂) -
          ((f₁ i₁ : ℤ) * V2 i₁ + (f₁ i₂ : ℤ) * V2 i₂) *
          ((f₂ i₁ : ℤ) * V1 i₁ + (f₂ i₂ : ℤ) * V1 i₂) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [hlin1.1, hlin1.2, hlin2.1, hlin2.2]
      _ = 1 := by norm_num
  have hdet_pm : (f₁ i₁ : ℤ) * (f₂ i₂ : ℤ) - (f₁ i₂ : ℤ) * (f₂ i₁ : ℤ) = 1 ∨
      (f₁ i₁ : ℤ) * (f₂ i₂ : ℤ) - (f₁ i₂ : ℤ) * (f₂ i₁ : ℤ) = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one hdet_mul
  -- Orient `(ia, ib)` so `u*w - v*z = +1` where `w = f₁ ia, v = f₁ ib, z = f₂ ia, u = f₂ ib`!
  have horient : ∃ ia ib : I, ia ∈ S ∧ ib ∈ S ∧ ia ≠ ib ∧
      (f₂ ib : ℤ) * (f₁ ia : ℤ) - (f₁ ib : ℤ) * (f₂ ia : ℤ) = 1 ∧
      V1 ia = (f₂ ib : ℤ) ∧ V2 ia = -(f₁ ib : ℤ) ∧
      V1 ib = -(f₂ ia : ℤ) ∧ V2 ib = (f₁ ia : ℤ) := by
    have hi1S : i₁ ∈ S := by rw [hS_eq]; simp
    have hi2S : i₂ ∈ S := by rw [hS_eq]; simp
    rcases hdet_pm with hpos | hneg
    · refine ⟨i₁, i₂, hi1S, hi2S, hi12, by linarith, ?_, ?_, ?_, ?_⟩
      · linear_combination (f₂ i₂ : ℤ) * hlin1.1 - (f₁ i₂ : ℤ) * hlin2.1 - V1 i₁ * hpos
      · linear_combination (f₂ i₂ : ℤ) * hlin1.2 - (f₁ i₂ : ℤ) * hlin2.2 - V2 i₁ * hpos
      · linear_combination -(f₂ i₁ : ℤ) * hlin1.1 + (f₁ i₁ : ℤ) * hlin2.1 - V1 i₂ * hpos
      · linear_combination -(f₂ i₁ : ℤ) * hlin1.2 + (f₁ i₁ : ℤ) * hlin2.2 - V2 i₂ * hpos
    · have hpos : (f₂ i₁ : ℤ) * (f₁ i₂ : ℤ) - (f₁ i₁ : ℤ) * (f₂ i₂ : ℤ) = 1 := by linarith
      refine ⟨i₂, i₁, hi2S, hi1S, hi12.symm, hpos, ?_, ?_, ?_, ?_⟩
      · linear_combination (f₂ i₁ : ℤ) * hlin1.1 - (f₁ i₁ : ℤ) * hlin2.1 - V1 i₂ * hpos
      · linear_combination (f₂ i₁ : ℤ) * hlin1.2 - (f₁ i₁ : ℤ) * hlin2.2 - V2 i₂ * hpos
      · linear_combination -(f₂ i₂ : ℤ) * hlin1.1 + (f₁ i₂ : ℤ) * hlin2.1 - V1 i₁ * hpos
      · linear_combination -(f₂ i₂ : ℤ) * hlin1.2 + (f₁ i₂ : ℤ) * hlin2.2 - V2 i₁ * hpos
  obtain ⟨ia, ib, hiaS, hibS, hiab, hdet1, hV1a, hV2a, hV1b, hV2b⟩ := horient
  set w : ℕ := f₁ ia
  set v : ℕ := f₁ ib
  set z : ℕ := f₂ ia
  set u : ℕ := f₂ ib
  have hdetN : v * z + 1 = u * w := by
    have hZ : ((v * z + 1 : ℕ) : ℤ) = ((u * w : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast hZ
  have ha_val : (freeAtom e ia).val = (q₁ : ℝ) ^ u / (q₂ : ℝ) ^ v := by
    rw [hV_eq ia hiaS, hV1a, hV2a, zpow_natCast, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hb_val : (freeAtom e ib).val = (q₂ : ℝ) ^ w / (q₁ : ℝ) ^ z := by
    rw [hV_eq ib hibS, hV1b, hV2b, zpow_neg, zpow_natCast, zpow_natCast, mul_comm, div_eq_mul_inv]
  have ha_atom : IsAtomIn N ((q₁ : ℝ) ^ u / (q₂ : ℝ) ^ v) := ha_val ▸ freeAtom_isAtom e ia
  have hb_atom : IsAtomIn N ((q₂ : ℝ) ^ w / (q₁ : ℝ) ^ z) := hb_val ▸ freeAtom_isAtom e ib
  have hagt : q₂ ^ v < q₁ ^ u := by
    have hgt := freeAtom_gt_one hge1 e ia
    rw [ha_val, one_lt_div (by positivity)] at hgt
    exact_mod_cast hgt
  have hbgt : q₁ ^ z < q₂ ^ w := by
    have hgt := freeAtom_gt_one hge1 e ib
    rw [hb_val, one_lt_div (by positivity)] at hgt
    exact_mod_cast hgt
  -- Helper: Universal Rational-Divisor Lemma for any `x ∈ N \ ℕ_{>0}` inside `ℤ[1/q₁, 1/q₂]`!
  have hrat_div : ∀ x ∈ N, (∀ n : ℕ, (n : ℝ) ≠ x) →
      ∃ j : I, ∀ (k : ℕ) (hk : 2 ≤ k),
        1 ≤ freeVal e j ⟨(k : ℝ), mem_nat_of_plus1 h1 hplus1 k (by omega)⟩ := by
    intro x hx hx_not_nat
    obtain ⟨m, k₁, k₂, hm, hx_eq⟩ := htwop x hx
    obtain ⟨j, hj⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e hx hx_not_nat
    refine ⟨j, fun k hk => ?_⟩
    set d := q₁ ^ k₁ * q₂ ^ k₂
    have hd_pos : 0 < d := Nat.mul_pos (pow_pos hq₁.pos _) (pow_pos hq₂.pos _)
    set r := m + 1
    have hkr_gt : m < k ^ r :=
      lt_of_lt_of_le (lt_trans (by omega : m < m + 1) Nat.lt_two_pow_self) (Nat.pow_le_pow_left hk r)
    have hab := hj (k ^ r - m) d (by omega) hd_pos
    have heq : (⟨((k ^ r - m : ℕ) : ℝ) + (d : ℝ) * x,
        lin_comb_mem h1 hmul hplus1 (by omega) hd_pos hx⟩ : M) =
        ⟨(k : ℝ), mem_nat_of_plus1 h1 hplus1 k (by omega)⟩ ^ r := by
      apply Subtype.ext
      change ((k ^ r - m : ℕ) : ℝ) + (d : ℝ) * x = (k : ℝ) ^ r
      rw [hx_eq, Nat.cast_sub (le_of_lt hkr_gt)]
      have hdR : (d : ℝ) = (q₁ : ℝ) ^ k₁ * (q₂ : ℝ) ^ k₂ := by dsimp [d]; push_cast; rfl
      rw [hdR, mul_div_cancel₀ _ (by positivity)]; push_cast; ring
    rw [heq, freeVal_pow] at hab
    by_contra h0
    have hv0 : freeVal e j ⟨(k : ℝ), mem_nat_of_plus1 h1 hplus1 k (by omega)⟩ = 0 := by omega
    rw [hv0, mul_zero] at hab; omega
  -- Helper: if `q ∈ P_N` (for a prime `q`) and some `x ∈ N \ ℕ_{>0}` exists, contradiction!
  have hprime_atom_kill : ∀ (q : ℕ), Nat.Prime q → IsAtomIn N (q : ℝ) → False := by
    intro q hq hq_atom
    obtain ⟨x₀, hx₀N, hx₀_not_nat⟩ := hstrict
    obtain ⟨j, hj⟩ := hrat_div x₀ hx₀N hx₀_not_nat
    obtain ⟨iq, hiq⟩ := exists_idx_of_isAtom e hq_atom
    have hiq_val : (freeAtom e iq).val = (q : ℝ) := congr_arg Subtype.val hiq
    have hj_eq : j = iq := by
      have hpos := hj q hq.two_le
      have heq : (⟨(q : ℝ), mem_nat_of_plus1 h1 hplus1 q hq.pos⟩ : M) = freeAtom e iq :=
        Subtype.ext hiq_val.symm
      rw [heq] at hpos
      exact eq_idx_of_freeVal_pos_atom e hpos
    subst hj_eq
    -- `j` divides `2`, so `q ≤ 2`, hence `q = 2 ∈ P_N`, contradicting Theorem C1!
    have h2div := div_atom_pow_mem_of_le hge1 e j 1 (hj 2 (by omega))
    rw [pow_one, hiq_val] at h2div
    have hq_le2 : (q : ℝ) ≤ (2 : ℝ) := (one_le_div (by exact_mod_cast hq.pos)).mp (hge1 _ h2div)
    have hq_le2N : q ≤ 2 := by exact_mod_cast hq_le2
    have hq_ge2N : 2 ≤ q := hq.two_le
    have hq_eq2 : q = 2 := by omega
    subst hq_eq2
    have h2_atom : IsAtomIn N 2 := by simpa using hq_atom
    obtain ⟨m, k₁, k₂, hm, hx₀_eq⟩ := htwop x₀ hx₀N
    let q₀ : ℚ := (m : ℚ) / ((q₁ : ℚ) ^ k₁ * (q₂ : ℚ) ^ k₂)
    have hq₀R : (q₀ : ℝ) = x₀ := by dsimp [q₀]; rw [hx₀_eq]; push_cast; rfl
    obtain ⟨n, _, hnq⟩ := two_atom_implies_no_nonint_rational N h1 hge1 hmul hplus1 e h2_atom
      q₀ (hq₀R.symm ▸ hx₀N)
    exact hx₀_not_nat n (hnq.trans hq₀R)
  -- Split on `v = 0` vs `v ≥ 1` and `z = 0` vs `z ≥ 1`:
  by_cases hv0 : v = 0
  · -- `v = 0 => u * w = 1 => u = 1`, so `q₁ = q₁^1 / q₂^0 ∈ P_N`!
    have hu1 : u = 1 := by
      rw [hv0, zero_mul, zero_add] at hdetN
      exact (mul_eq_one.mp hdetN.symm).1
    have hq₁_atom : IsAtomIn N (q₁ : ℝ) := by simpa [hv0, hu1] using ha_atom
    exact hprime_atom_kill q₁ hq₁ hq₁_atom
  · by_cases hz0 : z = 0
    · -- `z = 0 => u * w = 1 => w = 1`, so `q₂ = q₂^1 / q₁^0 ∈ P_N`!
      have hw1 : w = 1 := by
        rw [hz0, mul_zero, zero_add] at hdetN
        exact (mul_eq_one.mp hdetN.symm).2
      have hq₂_atom : IsAtomIn N (q₂ : ℝ) := by simpa [hz0, hw1] using hb_atom
      exact hprime_atom_kill q₂ hq₂ hq₂_atom
    · -- Interior unimodular cone `v ≥ 1 ∧ z ≥ 1` (`u, w ≥ 1` since `u * w = v * z + 1 ≥ 2`)!
      have hu1 : 1 ≤ u := by
        by_contra hu0; push Not at hu0
        have : u = 0 := by omega
        rw [this, zero_mul] at hdetN; omega
      have hw1 : 1 ≤ w := by
        by_contra hw0; push Not at hw0
        have : w = 0 := by omega
        rw [this, mul_zero] at hdetN; omega
      exact unimodular_2prime_cone_impossible N h1 hge1 hmul hplus1 e hq₁ hq₂ hne
        hu1 (by omega) hw1 (by omega) hdetN hagt hbgt ha_atom hb_atom

/-! ### Part 3 (Theorem N): Universal Zero 2-Cycle Law, Convex-Split Slope Bounds & Möbius Soundness -/

private theorem pentagon_entry_lt_two {s yk yp1 ym1 yp2 ym2 : ℝ}
    (hs_sq : s ^ 2 = 2) (hs_nn : 0 ≤ s) (hs_lt : s < 3 / 2)
    (hyk : s < yk) (hyp2 : s < yp2) (hym2 : s < ym2)
    (h1e : 1 + yk = ym1 * yp1) (h2e : 1 + yp1 = yk * yp2) (h3e : 1 + ym1 = ym2 * yk) :
    yk < 2 := by
  have hyl : s * yk - 1 < yp1 := by nlinarith
  have hyr : s * yk - 1 < ym1 := by nlinarith
  have hpos_l : 0 < s * yk - 1 := by nlinarith
  have hsq : (s * yk - 1) ^ 2 < 1 + yk := by
    calc (s * yk - 1) ^ 2 = (s * yk - 1) * (s * yk - 1) := sq _
      _ < ym1 * yp1 := mul_lt_mul'' hyr hyl hpos_l.le hpos_l.le
      _ = 1 + yk := h1e.symm
  have hexp : (s * yk - 1) ^ 2 = 2 * yk ^ 2 - 2 * s * yk + 1 := by
    linear_combination yk ^ 2 * hs_sq
  have h2lt : 2 * yk ^ 2 - 2 * s * yk < yk := by linarith
  have hyk_pos : 0 < yk := by linarith
  have hlin : 2 * yk < 2 * s + 1 := by nlinarith
  linarith

private theorem pentagon_degenerate_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x₀ : ℝ} (hx₀_gt_s2 : Real.sqrt 2 < x₀)
    (hgap : ∀ w ∈ N, 1 < w → x₀ ≤ w)
    (y : ZMod 5 → ℝ)
    (hy_atom : ∀ k : ZMod 5, IsAtomIn N (y k))
    (hy_ge : ∀ k : ZMod 5, x₀ ≤ y k)
    (hy_not_nat : ∀ k : ZMod 5, ∀ n : ℕ, (n : ℝ) ≠ y k)
    (hy_cyc : ∀ k : ZMod 5, 1 + y k = y (k - 1) * y (k + 1))
    (hnot_inj : ¬ Function.Injective y) :
    False := by
  let M := realSubmonoid N h1 hmul
  have hx₀_gt1 : 1 < x₀ := by linarith [sqrt2_bounds_k.1]
  have hphi_of_sq : ∀ z : ℝ, z ∈ N → 1 < z → 1 + z = z ^ 2 → False := by
    intro z hzN hz1 hzsq
    have hz_eq : z = goldenPhi := by
      have hpsq := goldenPhi_sq
      have hp1 := one_lt_goldenPhi
      nlinarith
    have h3mphi : 3 - goldenPhi < x₀ := by
      have h5 : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); nlinarith [Real.sqrt_nonneg 5]
      have hphi_gt : (1618 : ℝ) / 1000 < goldenPhi := by dsimp [goldenPhi]; linarith
      linarith [sqrt2_bounds_k.1]
    exact phi_not_mem_of_gap N h1 hge1 hmul hplus1 e
      (fun w hw hw1 => lt_of_lt_of_le h3mphi (hgap w hw hw1)) (hz_eq ▸ hzN)
  have hdist2_kill : ∀ k : ZMod 5, y k = y (k + 2) → False := by
    intro k heq
    have hsq : 1 + y (k + 1) = y k ^ 2 := by
      have h := hy_cyc (k + 1)
      have h1' : (k + 1 : ZMod 5) - 1 = k := by ring
      have h2' : (k + 1 : ZMod 5) + 1 = k + 2 := by ring
      rw [h1', h2', ← heq, ← sq] at h; exact h
    obtain ⟨q, hqN, hq_eq⟩ := square_factorization_law N h1 hge1 hmul hplus1 e
      (hy_atom (k + 1)).1 (hy_not_nat (k + 1)) (hy_atom k) hsq
    obtain ⟨ik, hik⟩ := exists_idx_of_isAtom e (hy_atom k)
    obtain ⟨ikm, hikm⟩ := exists_idx_of_isAtom e (hy_atom (k - 1))
    obtain ⟨ikp, hikp⟩ := exists_idx_of_isAtom e (hy_atom (k + 1))
    have h1kN : 1 + y k ∈ N := by convert hplus1 _ (hy_atom k).1 using 1; ring
    have hM_dvd : freeAtom e ik * ⟨q, hqN⟩ = ⟨1 + y k, h1kN⟩ := by
      apply Subtype.ext; change (freeAtom e ik).val * q = 1 + y k
      rw [congr_arg Subtype.val hik]; linarith
    have hM_fac : (⟨1 + y k, h1kN⟩ : M) = freeAtom e ikm * freeAtom e ikp := by
      apply Subtype.ext
      change 1 + y k = (freeAtom e ikm).val * (freeAtom e ikp).val
      rw [congr_arg Subtype.val hikm, congr_arg Subtype.val hikp]; exact hy_cyc k
    have hk_in : ik = ikm ∨ ik = ikp := by
      have hv1 := congr_arg (freeVal e ik) hM_dvd
      rw [hM_fac, freeVal_mul, freeVal_mul, freeVal_freeAtom_self] at hv1
      by_contra hno; push Not at hno
      rw [freeVal_freeAtom_ne e (Ne.symm hno.1), freeVal_freeAtom_ne e (Ne.symm hno.2)] at hv1
      omega
    rcases hk_in with rfl | rfl
    · have heq_km : y k = y (k - 1) :=
        (congr_arg Subtype.val hik).symm.trans (congr_arg Subtype.val hikm)
      have hkm2_eq : y (k - 2) = y (k + 1) := by
        have hc1 : 1 + y (k - 2) = y (k + 2) * y (k - 1) := by
          have := hy_cyc (k - 2)
          have h1' : (k - 2 : ZMod 5) - 1 = k + 2 := by
            have h5 : (5 : ZMod 5) = 0 := rfl; linear_combination -h5
          have h2' : (k - 2 : ZMod 5) + 1 = k - 1 := by ring
          rw [h1', h2'] at this; exact this
        rw [← heq, ← heq_km, ← sq] at hc1
        linarith
      have hsq2 : 1 + y (k + 2) = y (k + 1) ^ 2 := by
        have hc2 : 1 + y (k + 2) = y (k + 1) * y (k - 2) := by
          have := hy_cyc (k + 2)
          have h1' : (k + 2 : ZMod 5) - 1 = k + 1 := by ring
          have h2' : (k + 2 : ZMod 5) + 1 = k - 2 := by
            have h5 : (5 : ZMod 5) = 0 := rfl; linear_combination h5
          rw [h1', h2'] at this; exact this
        rw [hkm2_eq, ← sq] at hc2; exact hc2
      obtain ⟨q2, hq2N, hq2_eq⟩ := square_factorization_law N h1 hge1 hmul hplus1 e
        (hy_atom (k + 2)).1 (hy_not_nat (k + 2)) (hy_atom (k + 1)) hsq2
      have h1kpN : 1 + y (k + 1) ∈ N := by convert hplus1 _ (hy_atom (k + 1)).1 using 1; ring
      have hM_dvd2 : freeAtom e ikp * ⟨q2, hq2N⟩ = ⟨1 + y (k + 1), h1kpN⟩ := by
        apply Subtype.ext; change (freeAtom e ikp).val * q2 = 1 + y (k + 1)
        rw [congr_arg Subtype.val hikp]; linarith
      have hM_sq : (⟨1 + y (k + 1), h1kpN⟩ : M) = freeAtom e ik ^ 2 := by
        apply Subtype.ext; change 1 + y (k + 1) = (freeAtom e ik ^ 2).val
        have : (freeAtom e ik ^ 2).val = (freeAtom e ik).val ^ 2 := by rw [sq, sq]; rfl
        rw [this, congr_arg Subtype.val hik]; exact hsq
      have hikp_eq : ikp = ik := by
        have hv2 := congr_arg (freeVal e ikp) hM_dvd2
        rw [hM_sq, freeVal_mul, freeVal_pow, freeVal_freeAtom_self] at hv2
        by_contra hne
        rw [freeVal_freeAtom_ne e (Ne.symm hne)] at hv2; omega
      have hykp_eq : y (k + 1) = y k :=
        (congr_arg Subtype.val hikp).symm.trans
          ((congr_arg (fun j => (freeAtom e j).val) hikp_eq).trans (congr_arg Subtype.val hik))
      rw [hykp_eq] at hsq
      exact hphi_of_sq (y k) (hy_atom k).1 (lt_of_lt_of_le hx₀_gt1 (hy_ge k)) hsq
    · have heq_kp : y k = y (k + 1) :=
        (congr_arg Subtype.val hik).symm.trans (congr_arg Subtype.val hikp)
      rw [← heq_kp] at hsq
      exact hphi_of_sq (y k) (hy_atom k).1 (lt_of_lt_of_le hx₀_gt1 (hy_ge k)) hsq
  have hdist1_kill : ∀ k : ZMod 5, y k = y (k + 1) → False := by
    intro k heq
    have hc1 : 1 + y k = y (k - 1) * y (k + 1) := hy_cyc k
    have hc2 : 1 + y (k + 1) = y k * y (k + 2) := by
      have h := hy_cyc (k + 1)
      have h1' : (k + 1 : ZMod 5) - 1 = k := by ring
      have h2' : (k + 1 : ZMod 5) + 1 = k + 2 := by ring
      rw [h1', h2'] at h; exact h
    have hyk_pos : 0 < y k := by linarith [hy_ge k]
    have hkm_eq : y (k - 1) = y (k + 2) := by
      have : y k * y (k - 1) = y k * y (k + 2) := by rw [← heq] at hc1 hc2; linarith
      exact mul_left_cancel₀ hyk_pos.ne' this
    have hshift : (k + 2 : ZMod 5) + 2 = k - 1 := by
      have h5 : (5 : ZMod 5) = 0 := rfl; linear_combination h5
    exact hdist2_kill (k + 2) (by rw [hshift]; exact hkm_eq.symm)
  unfold Function.Injective at hnot_inj; push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  have hd_ne : j - i ≠ 0 := sub_ne_zero.mpr hij_ne.symm
  generalize hd_def : j - i = d at hd_ne
  fin_cases d
  · exact absurd rfl hd_ne
  · have h1' : j - i = (1 : ZMod 5) := hd_def
    exact hdist1_kill i (by rw [show i + 1 = j by linear_combination -h1']; exact hij_eq)
  · have h2' : j - i = (2 : ZMod 5) := hd_def
    exact hdist2_kill i (by rw [show i + 2 = j by linear_combination -h2']; exact hij_eq)
  · have h3' : j - i = (3 : ZMod 5) := hd_def
    have h5 : (5 : ZMod 5) = 0 := rfl
    exact hdist2_kill j (by rw [show j + 2 = i by linear_combination h3' + h5]; exact hij_eq.symm)
  · have h4' : j - i = (4 : ZMod 5) := hd_def
    have h5 : (5 : ZMod 5) = 0 := rfl
    exact hdist1_kill j (by rw [show j + 1 = i by linear_combination h4' + h5]; exact hij_eq.symm)

/-- **Theorem N1 (`no_mutual_divisibility_two_cycle` — Universal Zero 2-Cycle Law):**
    Let `N ⊆ ℝ_{≥ 1}` be a free `+1`-closed submonoid with `N ∩ (1, x₀) = ∅` and
    `x₀ ∈ (ψ, φ)` (where `ψ³ = ψ² + 1`), and set `F := {x ∈ N | x₀ ≤ x ∧ x ≤ 1 / (x₀ - 1)}`.
    Then NO two distinct elements `a ≠ b` in `F` (arbitrary finite OR infinite `F`,
    including `2 ∈ F` when `x₀ ≤ 3/2`!) can satisfy BOTH `a ∣_N (1 + b)` AND `b ∣_N (1 + a)`! -/
theorem no_mutual_divisibility_two_cycle (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {ψ x₀ : ℝ} (hψ1 : 1 < ψ) (hψeq : ψ ^ 3 = ψ ^ 2 + 1)
    (hx₀_lo : ψ < x₀) (hx₀_hi : x₀ < goldenPhi)
    (hgap : ∀ w ∈ N, 1 < w → x₀ ≤ w)
    {a b : ℝ} (hab_ne : a ≠ b)
    (haN : a ∈ N) (ha_lo : x₀ ≤ a) (ha_hi : a ≤ 1 / (x₀ - 1))
    (hbN : b ∈ N) (hb_lo : x₀ ≤ b) (hb_hi : b ≤ 1 / (x₀ - 1))
    (ha_dvd : ∃ e_val ∈ N, a * e_val = 1 + b)
    (hb_dvd : ∃ c_val ∈ N, b * c_val = 1 + a) :
    False := by
  have ⟨hψ_lo, hψ_hi, hs2_lt_ψ, _, _, _⟩ := supergoldenPsi_bracket hψ1 hψeq
  have hx₀_gt_s2 : Real.sqrt 2 < x₀ := lt_trans hs2_lt_ψ hx₀_lo
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq_eq
  have hx₀_gt1 : 1 < x₀ := by linarith
  have hx₀_sub_pos : 0 < x₀ - 1 := by linarith
  have hinv_lt3 : 1 / (x₀ - 1) < 3 := by
    rw [div_lt_iff₀ hx₀_sub_pos]; linarith
  have ⟨hF_atom, hF_nonint, hF_all⟩ :=
    window_closure_on_psi_phi N h1 hge1 hmul hplus1 e hψ1 hψeq hx₀_lo hx₀_hi hgap
  have ha_atom : IsAtomIn N a := hF_atom a ⟨haN, ha_lo, ha_hi⟩
  have hb_atom : IsAtomIn N b := hF_atom b ⟨hbN, hb_lo, hb_hi⟩
  obtain ⟨ev, hevN, hev_eq⟩ := ha_dvd
  obtain ⟨cv, hcvN, hcv_eq⟩ := hb_dvd
  -- Both `cv` and `ev` lie in `F` (since `1 + a > 1 + x₀ > 1/(x₀ - 1) ≥ b`, so `cv > 1`, hence `cv ≥ x₀` and `≤ 1/(x₀ - 1)`)!
  have h1px₀_gt : 1 / (x₀ - 1) < 1 + x₀ := by
    rw [div_lt_iff₀ hx₀_sub_pos]
    have : 2 < x₀ ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  have hcv_gt1 : 1 < cv := by nlinarith
  have hev_gt1 : 1 < ev := by nlinarith
  have hcv_lo : x₀ ≤ cv := hgap cv hcvN hcv_gt1
  have hev_lo : x₀ ≤ ev := hgap ev hevN hev_gt1
  have hcv_hi : cv ≤ 1 / (x₀ - 1) := by
    have hnum : 1 + a ≤ x₀ / (x₀ - 1) := by
      have : 1 + 1 / (x₀ - 1) = x₀ / (x₀ - 1) := by field_simp [hx₀_sub_pos.ne']; ring
      linarith
    have h1' : x₀ * cv ≤ x₀ / (x₀ - 1) := by nlinarith
    rw [le_div_iff₀ hx₀_sub_pos]
    have h2' := (le_div_iff₀ hx₀_sub_pos).mp h1'
    nlinarith
  have hev_hi : ev ≤ 1 / (x₀ - 1) := by
    have hnum : 1 + b ≤ x₀ / (x₀ - 1) := by
      have : 1 + 1 / (x₀ - 1) = x₀ / (x₀ - 1) := by field_simp [hx₀_sub_pos.ne']; ring
      linarith
    have h1' : x₀ * ev ≤ x₀ / (x₀ - 1) := by nlinarith
    rw [le_div_iff₀ hx₀_sub_pos]
    have h2' := (le_div_iff₀ hx₀_sub_pos).mp h1'
    nlinarith
  have hc_atom : IsAtomIn N cv := hF_atom cv ⟨hcvN, hcv_lo, hcv_hi⟩
  have he_atom : IsAtomIn N ev := hF_atom ev ⟨hevN, hev_lo, hev_hi⟩
  -- Key identity in `M`: `b * (1 + cv) = 1 + a + b = a * (1 + ev)`!
  let M := realSubmonoid N h1 hmul
  have h1pcN : 1 + cv ∈ N := by convert hplus1 cv hcvN using 1; ring
  have h1peN : 1 + ev ∈ N := by convert hplus1 ev hevN using 1; ring
  have hcross : (⟨b, hbN⟩ : M) * ⟨1 + cv, h1pcN⟩ = ⟨a, haN⟩ * ⟨1 + ev, h1peN⟩ := by
    apply Subtype.ext; change b * (1 + cv) = a * (1 + ev); linarith
  obtain ⟨ia, hia⟩ := exists_idx_of_isAtom e ha_atom
  obtain ⟨ib, hib⟩ := exists_idx_of_isAtom e hb_atom
  have hia_val : (freeAtom e ia).val = a := congr_arg Subtype.val hia
  have hib_val : (freeAtom e ib).val = b := congr_arg Subtype.val hib
  have hiab_ne : ia ≠ ib := fun h => hab_ne (hia_val.symm.trans ((congr_arg (fun j => (freeAtom e j).val) h).trans hib_val))
  -- Therefore `a ∣_N (1 + cv)` and `b ∣_N (1 + ev)`!
  have ha_dvd_1c : 1 ≤ freeVal e ia ⟨1 + cv, h1pcN⟩ := by
    have hv := congr_arg (freeVal e ia) hcross
    have haM : (⟨a, haN⟩ : M) = freeAtom e ia := Subtype.ext hia_val.symm
    have hbM : (⟨b, hbN⟩ : M) = freeAtom e ib := Subtype.ext hib_val.symm
    rw [haM, hbM, freeVal_mul, freeVal_mul, freeVal_freeAtom_self,
      freeVal_freeAtom_ne e hiab_ne.symm] at hv
    omega
  -- Check that `1 + cv` is NOT an atom (if it were, `ia ∣ (1 + cv)` forces `a = 1 + cv ≥ 1 + x₀ > 1/(x₀ - 1) ≥ a`, impossible!)
  have h1c_not_atom : ¬ IsAtomIn N (1 + cv) := by
    intro hat
    obtain ⟨i1c, hi1c⟩ := exists_idx_of_isAtom e hat
    have heq : (⟨1 + cv, h1pcN⟩ : M) = freeAtom e i1c := Subtype.ext (congr_arg Subtype.val hi1c).symm
    rw [heq] at ha_dvd_1c
    have hi_eq := eq_idx_of_freeVal_pos_atom e ha_dvd_1c
    have ha_eq : a = 1 + cv := by
      calc a = (freeAtom e ia).val := hia_val.symm
        _ = (freeAtom e i1c).val := congr_arg (fun j => (freeAtom e j).val) hi_eq
        _ = 1 + cv := congr_arg Subtype.val hi1c
    linarith
  -- Hence `d := (1 + cv) / a ∈ N` satisfies `1 < d` and `d ∈ F`!
  have hd_mem : (1 + cv) / a ∈ N := by
    have hq := div_atom_pow_mem_of_le hge1 e ia 1 ha_dvd_1c
    simpa [hia_val] using hq
  set dv : ℝ := (1 + cv) / a
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hd_eq1 : a * dv = 1 + cv := mul_div_cancel₀ _ ha_pos.ne'
  have hd_eq2 : b * dv = 1 + ev := by
    have : a * (b * dv) = a * (1 + ev) := by
      calc a * (b * dv) = b * (a * dv) := by ring
        _ = b * (1 + cv) := by rw [hd_eq1]
        _ = a * (1 + ev) := by linarith
    exact mul_left_cancel₀ ha_pos.ne' this
  have hd_eq3 : cv * ev = 1 + dv := by
    have h1' : a * b * (1 + dv) = a * b * (cv * ev) := by
      calc a * b * (1 + dv) = a * b + b * (a * dv) := by ring
        _ = a * b + b * (1 + cv) := by rw [hd_eq1]
        _ = a * b + (1 + a + b) := by linarith
        _ = (1 + a) * (1 + b) := by ring
        _ = (b * cv) * (a * ev) := by rw [← hcv_eq, ← hev_eq]
        _ = a * b * (cv * ev) := by ring
    exact (mul_left_cancel₀ (mul_pos ha_pos hb_pos).ne' h1').symm
  have hd_gt1 : 1 < dv := by
    by_contra hle; push Not at hle
    have hd1 : dv = 1 := le_antisymm hle (hge1 dv hd_mem)
    rw [hd1, mul_one] at hd_eq1
    exact h1c_not_atom (hd_eq1 ▸ ha_atom)
  have hd_lo : x₀ ≤ dv := hgap dv hd_mem hd_gt1
  have hd_hi : dv ≤ 1 / (x₀ - 1) := by
    have hnum : 1 + cv ≤ x₀ / (x₀ - 1) := by
      have : 1 + 1 / (x₀ - 1) = x₀ / (x₀ - 1) := by field_simp [hx₀_sub_pos.ne']; ring
      linarith
    have h1' : x₀ * dv ≤ x₀ / (x₀ - 1) := by nlinarith
    rw [le_div_iff₀ hx₀_sub_pos]
    have h2' := (le_div_iff₀ hx₀_sub_pos).mp h1'
    nlinarith
  have hd_atom : IsAtomIn N dv := hF_atom dv ⟨hd_mem, hd_lo, hd_hi⟩
  -- Assemble the 5-cycle `y : ZMod 5 → ℝ` = `(b, a, cv, dv, ev)` obeying `1 + y k = y (k-1) * y (k+1)`!
  let y : ZMod 5 → ℝ := fun k =>
    match k.val with
    | 0 => b
    | 1 => a
    | 2 => cv
    | 3 => dv
    | _ => ev
  have hy0 : y 0 = b := rfl
  have hy1 : y 1 = a := rfl
  have hy2 : y 2 = cv := rfl
  have hy3 : y 3 = dv := rfl
  have hy4 : y 4 = ev := rfl
  have hy_atom : ∀ k : ZMod 5, IsAtomIn N (y k) := by
    intro k; fin_cases k
    · exact hy0.symm ▸ hb_atom
    · exact hy1.symm ▸ ha_atom
    · exact hy2.symm ▸ hc_atom
    · exact hy3.symm ▸ hd_atom
    · exact hy4.symm ▸ he_atom
  have hy_ge : ∀ k : ZMod 5, x₀ ≤ y k := by
    intro k; fin_cases k
    · exact hy0.symm ▸ hb_lo
    · exact hy1.symm ▸ ha_lo
    · exact hy2.symm ▸ hcv_lo
    · exact hy3.symm ▸ hd_lo
    · exact hy4.symm ▸ hev_lo
  have hy_cyc : ∀ k : ZMod 5, 1 + y k = y (k - 1) * y (k + 1) := by
    intro k; fin_cases k
    · change 1 + y 0 = y (0 - 1) * y (0 + 1)
      rw [show (0 - 1 : ZMod 5) = 4 by decide, show (0 + 1 : ZMod 5) = 1 by decide, hy0, hy4, hy1]; linarith
    · change 1 + y 1 = y (1 - 1) * y (1 + 1)
      rw [show (1 - 1 : ZMod 5) = 0 by decide, show (1 + 1 : ZMod 5) = 2 by decide, hy1, hy0, hy2]; linarith
    · change 1 + y 2 = y (2 - 1) * y (2 + 1)
      rw [show (2 - 1 : ZMod 5) = 1 by decide, show (2 + 1 : ZMod 5) = 3 by decide, hy2, hy1, hy3]; linarith
    · change 1 + y 3 = y (3 - 1) * y (3 + 1)
      rw [show (3 - 1 : ZMod 5) = 2 by decide, show (3 + 1 : ZMod 5) = 4 by decide, hy3, hy2, hy4]; linarith
    · change 1 + y 4 = y (4 - 1) * y (4 + 1)
      rw [show (4 - 1 : ZMod 5) = 3 by decide, show (4 + 1 : ZMod 5) = 0 by decide, hy4, hy3, hy0]; linarith
  -- Every entry of `y` satisfies `y k < 2` (so non-integer!), because `x₀ > √2`!
  have hy_lt2 : ∀ k : ZMod 5, y k < 2 := by
    intro k
    have hge_all : ∀ j : ZMod 5, Real.sqrt 2 < y j := fun j => lt_of_lt_of_le hx₀_gt_s2 (hy_ge j)
    have h2_eq : 1 + y (k + 1) = y k * y (k + 2) := by
      have h := hy_cyc (k + 1)
      have h1' : (k + 1) - 1 = k := by ring
      have h2' : (k + 1) + 1 = k + 2 := by ring
      rw [h1', h2'] at h; exact h
    have h3_eq : 1 + y (k - 1) = y (k - 2) * y k := by
      have h := hy_cyc (k - 1)
      have h1' : (k - 1) - 1 = k - 2 := by ring
      have h2' : (k - 1) + 1 = k := by ring
      rw [h1', h2'] at h; exact h
    exact pentagon_entry_lt_two hs2_sq (Real.sqrt_nonneg 2) (by linarith [sqrt2_bounds_k.2])
      (hge_all k) (hge_all (k + 2)) (hge_all (k - 2)) (hy_cyc k) h2_eq h3_eq
  have hy_not_nat : ∀ k : ZMod 5, ∀ n : ℕ, (n : ℝ) ≠ y k := by
    intro k n hnk
    have h1' : (1 : ℝ) < (n : ℝ) := by rw [hnk]; linarith [hy_ge k]
    have h2' : (n : ℝ) < (2 : ℝ) := by rw [hnk]; exact hy_lt2 k
    have h1N : 1 < n := by exact_mod_cast h1'
    have h2N : n < 2 := by exact_mod_cast h2'
    omega
  -- If `y` is injective, `a2_pentagon_impossible` (Theorem F) kills it; otherwise `pentagon_degenerate_impossible`!
  by_cases hinj : Function.Injective y
  · exact a2_pentagon_impossible N h1 hge1 hmul hplus1 e hx₀_gt_s2 hgap y hy_atom hinj hy_cyc
  · exact pentagon_degenerate_impossible N h1 hge1 hmul hplus1 e hx₀_gt_s2 hgap y hy_atom
      hy_ge hy_not_nat hy_cyc hinj

/-- **Theorem N2 (`convex_split_log_slope_bounds`):**
    Exact zero-float rational derivative bounds for `g(u) = ln(1 + e^u)` (with `g'(u) = t / (1 + t)`)
    used by the convex-split integer Farkas proofs of `|F| ≥ 7` on `(ψ, φ)` and
    `|F| ≥ 8` on `(1.605, φ)`. -/
theorem convex_split_log_slope_bounds {ψ : ℝ} (hψ1 : 1 < ψ) (hψeq : ψ ^ 3 = ψ ^ 2 + 1) :
    (59440 : ℝ) / 100000 < ψ / (1 + ψ) ∧
    (61803 : ℝ) / 100000 < 1 / goldenPhi ∧
    1 / goldenPhi < (61804 : ℝ) / 100000 ∧
    1 / ψ < (68240 : ℝ) / 100000 ∧
    (61600 : ℝ) / 100000 < ((1605 : ℝ) / 1000) / (1 + (1605 : ℝ) / 1000) ∧
    1 / ((1605 : ℝ) / 1000) < (62310 : ℝ) / 100000 := by
  have ⟨hψ_lo, hψ_hi, _, _, _, _⟩ := supergoldenPsi_bracket hψ1 hψeq
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5_lo : (22360679 : ℝ) / 10 ^ 7 < Real.sqrt 5 := by nlinarith
  have h5_hi : Real.sqrt 5 < (22360680 : ℝ) / 10 ^ 7 := by nlinarith
  have hphi_lo : (16180339 : ℝ) / 10 ^ 7 < goldenPhi := by dsimp [goldenPhi]; linarith
  have hphi_hi : goldenPhi < (16180340 : ℝ) / 10 ^ 7 := by dsimp [goldenPhi]; linarith
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- **Theorem N3 (`mobius_sign_cert_sound` — Bernstein / Möbius Sign-Definiteness Soundness):**
    Let `P : Polynomial ℝ` have degree `≤ d` and `a < b`. Define the degree-`d` Möbius
    polynomial `M(y) := ∑ k ∈ range (d + 1), P.coeff k * (a + b * y)^k * (1 + y)^(d - k)`
    so that `(1 + y)^d * P((a + b*y)/(1 + y)) = M(y)`.
    If all coefficients of `M` are strictly positive (resp. strictly negative), then
    `P.eval x > 0` (resp. `P.eval x < 0`) for EVERY `x ∈ [a, b]`! -/
theorem mobius_sign_cert_sound {d : ℕ} {P Q : Polynomial ℝ}
    (hdeg : P.natDegree ≤ d) {a b : ℝ} (hab : a < b)
    (hQ_eq : Q = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (P.coeff k) *
        (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k *
        (1 + Polynomial.X) ^ (d - k)) :
    ((∀ j ∈ Finset.range (d + 1), 0 < Q.coeff j) → ∀ x ∈ Set.Icc a b, 0 < P.eval x) ∧
    ((∀ j ∈ Finset.range (d + 1), Q.coeff j < 0) → ∀ x ∈ Set.Icc a b, P.eval x < 0) := by
  have hQ_deg : Q.natDegree ≤ d := by
    rw [hQ_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1' : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have h2' : (1 + Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    calc (Polynomial.C (P.coeff k) *
            (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k *
            (1 + Polynomial.X) ^ (d - k)).natDegree
        ≤ (Polynomial.C (P.coeff k) *
            (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree +
          ((1 + Polynomial.X : Polynomial ℝ) ^ (d - k)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (Polynomial.C (P.coeff k)).natDegree +
          ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree +
          (d - k) * (1 + Polynomial.X : Polynomial ℝ).natDegree := by
            gcongr
            · exact Polynomial.natDegree_mul_le
            · exact Polynomial.natDegree_pow_le
      _ ≤ 0 + k * 1 + (d - k) * 1 := by
            gcongr
            · simp
            · exact le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k h1')
      _ = d := by omega
  -- Key identity for any `y ≥ 0`: `Q.eval y = (1 + y)^d * P.eval ((a + b * y) / (1 + y))`!
  have hQ_eval : ∀ y : ℝ, 0 ≤ y →
      Q.eval y = (1 + y) ^ d * P.eval ((a + b * y) / (1 + y)) := by
    intro y hy
    have h1y_ne : 1 + y ≠ 0 := by linarith
    rw [hQ_eq]
    change Polynomial.evalRingHom y (∑ k ∈ Finset.range (d + 1), _) = _
    rw [map_sum]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    rw [div_pow]
    have hpow : (1 + y) ^ d = (1 + y) ^ k * (1 + y) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    rw [hpow]; field_simp [h1y_ne]
  -- Right endpoint identity: `Q.coeff d = P.eval b`!
  have hQ_lead : Q.coeff d = P.eval b := by
    rw [hQ_eq]
    change Polynomial.lcoeff ℝ d (∑ k ∈ Finset.range (d + 1), _) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    have hlin : (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k *
        (1 + Polynomial.X) ^ (d - k) =
        ((Polynomial.C b * Polynomial.X + Polynomial.C a) ^ k) *
        ((Polynomial.X + 1) ^ (d - k)) := by ring
    rw [hlin]
    have hdeg1 : ((Polynomial.C b * Polynomial.X + Polynomial.C a) ^ k).natDegree ≤ k := by
      have hlin1 : (Polynomial.C b * Polynomial.X + Polynomial.C a).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
      calc ((Polynomial.C b * Polynomial.X + Polynomial.C a) ^ k).natDegree
          ≤ k * (Polynomial.C b * Polynomial.X + Polynomial.C a).natDegree := Polynomial.natDegree_pow_le
        _ ≤ k * 1 := Nat.mul_le_mul_left k hlin1
        _ = k := mul_one k
    have hdeg2 : ((Polynomial.X + 1 : Polynomial ℝ) ^ (d - k)).natDegree ≤ d - k := by
      have hlin2 : (Polynomial.X + 1 : Polynomial ℝ).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      calc ((Polynomial.X + 1 : Polynomial ℝ) ^ (d - k)).natDegree
          ≤ (d - k) * (Polynomial.X + 1 : Polynomial ℝ).natDegree := Polynomial.natDegree_pow_le
        _ ≤ (d - k) * 1 := Nat.mul_le_mul_left (d - k) hlin2
        _ = d - k := mul_one (d - k)
    have hcoeff_mul : ∀ (p q : Polynomial ℝ) (m n : ℕ), p.natDegree ≤ m → q.natDegree ≤ n →
        (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
      intro p q m n hm hn
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
      · rintro ⟨i, j⟩ hij hne
        rw [Finset.mem_antidiagonal] at hij
        dsimp only at hij
        by_cases him : m < i
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hm him), zero_mul]
        · have hjn : n < j := by
            by_contra hle; push Not at hle
            have hi_eq : i = m := by omega
            have hj_eq : j = n := by omega
            exact hne (Prod.ext hi_eq hj_eq)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hn hjn), mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : (m, n).1 + (m, n).2 = m + n)) h
    have hcoeff_pow : ∀ (c r : ℝ) (n : ℕ),
        ((Polynomial.C c * Polynomial.X + Polynomial.C r) ^ n).coeff n = c ^ n := by
      intro c r n
      have hlin_cr : (Polynomial.C c * Polynomial.X + Polynomial.C r).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, hcoeff_mul _ _ n 1]
        · rw [ih, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            Polynomial.coeff_C]; simp [pow_succ]
        · calc ((Polynomial.C c * Polynomial.X + Polynomial.C r) ^ n).natDegree
              ≤ n * (Polynomial.C c * Polynomial.X + Polynomial.C r).natDegree := Polynomial.natDegree_pow_le
            _ ≤ n * 1 := Nat.mul_le_mul_left n hlin_cr
            _ = n := mul_one n
        · exact hlin_cr
    have hd_eq : d = k + (d - k) := (Nat.add_sub_of_le hk_le).symm
    conv_lhs => arg 2; rw [hd_eq]
    rw [hcoeff_mul _ _ k (d - k) hdeg1 hdeg2, hcoeff_pow b a k]
    have h1p : (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.C 1 * Polynomial.X + Polynomial.C 1 := by
      simp
    rw [h1p, hcoeff_pow 1 1 (d - k), one_pow, mul_one]
  -- Assemble both sign directions!
  constructor
  · intro hpos x ⟨hax, hxb⟩
    by_cases hxeq : x = b
    · subst hxeq; rw [← hQ_lead]; exact hpos d (Finset.mem_range.mpr (Nat.lt_succ_self d))
    · have hlt : x < b := lt_of_le_of_ne hxb hxeq
      set y : ℝ := (x - a) / (b - x)
      have hy_nn : 0 ≤ y := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hlt).le
      have hx_eq : (a + b * y) / (1 + y) = x := by
        dsimp [y]; field_simp [(sub_pos.mpr hlt).ne', (by linarith : 1 + (x - a) / (b - x) ≠ 0)]; ring
      have hQpos : 0 < Q.eval y := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
        have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
        have h0_pos : 0 < Q.coeff 0 * y ^ 0 := by
          simpa using hpos 0 h0_mem
        have hge := Finset.single_le_sum (f := fun j => Q.coeff j * y ^ j)
          (fun j hj => mul_nonneg (hpos j hj).le (pow_nonneg hy_nn j)) h0_mem
        linarith
      rw [hQ_eval y hy_nn, hx_eq] at hQpos
      have h1yd : 0 < (1 + y) ^ d := pow_pos (by linarith) d
      nlinarith
  · intro hneg x ⟨hax, hxb⟩
    by_cases hxeq : x = b
    · subst hxeq; rw [← hQ_lead]; exact hneg d (Finset.mem_range.mpr (Nat.lt_succ_self d))
    · have hlt : x < b := lt_of_le_of_ne hxb hxeq
      set y : ℝ := (x - a) / (b - x)
      have hy_nn : 0 ≤ y := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hlt).le
      have hx_eq : (a + b * y) / (1 + y) = x := by
        dsimp [y]; field_simp [(sub_pos.mpr hlt).ne', (by linarith : 1 + (x - a) / (b - x) ≠ 0)]; ring
      have hQneg : Q.eval y < 0 := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
        have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
        have h0_neg : Q.coeff 0 * y ^ 0 < 0 := by
          simpa using hneg 0 h0_mem
        have hle := Finset.sum_le_sum_of_subset_of_nonpos
          (f := fun j => Q.coeff j * y ^ j)
          (Finset.singleton_subset_iff.mpr h0_mem)
          (fun j hj _ => mul_nonpos_of_nonpos_of_nonneg (hneg j hj).le (pow_nonneg hy_nn j))
        simp only [Finset.sum_singleton] at hle
        linarith
      rw [hQ_eval y hy_nn, hx_eq] at hQneg
      have h1yd : 0 < (1 + y) ^ d := pow_pos (by linarith) d
      nlinarith

end PrimeRoot
