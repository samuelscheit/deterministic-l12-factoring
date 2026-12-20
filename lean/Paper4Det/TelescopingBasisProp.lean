/-
  Paper4Det/TelescopingBasisProp.lean
  ====================================================================
  Pillar 3 of Paper #4:
  Weight-≤2 Hyperplane Basis & Telescoping Weight Induction + Basis
  Propagation Theorem over `𝔽₂^K`.

    1. **Explicit Weight-≤2 Spanning Basis of Every Hyperplane `V_g = ker(g)`**
       (`hyperplane_w2_expansion`):
       For every `g : 𝔽₂^K` and every `x ∈ V_g` (`f2Dot g x = 0`), `x` is an
       explicit `𝔽₂`-linear combination of weight-≤2 vectors in `V_g`:
         - `e_i` for `i ∈ supp(x)` with `g i = 0`, and
         - `e_{i₀} + e_i` for `i ∈ supp(x) \ {i₀}` with `g i = 1`
           (for any fixed anchor `i₀` with `g i₀ = 1`).
    2. **Telescoping Weight-Induction Vanishing on `V_g ∩ W_M`**
       (`telescoping_vanishing_on_W`):
       Any `f : 𝔽₂^K → A` (into any abelian group `A`) obeying Type-1 (`e_j`)
       and Type-2 (`e_i + e_j`) telescoping rules on `V_g ∩ W_M` and vanishing
       on `V_g ∩ W_2` vanishes identically on ALL of `V_g ∩ W_M`!
    3. **Zero-Cocycle / Complete Additivity Theorem**
       (`telescoping_complete_additivity`, `telescoping_additivity_on_W`):
       Any `f : 𝔽₂^K → A` into a 2-torsion abelian group `A` (`∀ a, a + a = 0`,
       e.g. `ZMod 2`) obeying Type-1, Type-2, and Type-3 (`W_2`-triangle) rules
       on `V_g ∩ W_M` agrees on ALL of `V_g ∩ W_M` with a global additive
       homomorphism `L : 𝔽₂^K →+ A`, hence is completely additive on `V_g`
       (ZERO cocycles escape!) and vanishes on `V_g ∩ W_{2w}` whenever
       `f|_{V_g ∩ W_2} = 0`!
-/
module

public import Paper4Det.WalshHadamardPositivity
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace Paper4Det

/-! ### 1. Hamming Support & Weight Identities on `𝔽₂^K` -/

theorem mem_hammingSupp {K : ℕ} {x : F2 K} {i : Fin K} :
    i ∈ hammingSupp x ↔ x i ≠ 0 := by
  simp [hammingSupp]

theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact absurd rfl ha
  · rfl

theorem hammingSupp_zero (K : ℕ) : hammingSupp (0 : F2 K) = ∅ := by
  ext i; simp [hammingSupp]

theorem hammingWeight_zero (K : ℕ) : hammingWeight (0 : F2 K) = 0 := by
  simp [hammingWeight, hammingSupp_zero]

theorem hammingSupp_basis {K : ℕ} (i : Fin K) :
    hammingSupp (f2Basis i) = {i} := by
  ext j
  simp only [hammingSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    f2Basis, Pi.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem hammingWeight_basis {K : ℕ} (i : Fin K) :
    hammingWeight (f2Basis i) = 1 := by
  simp [hammingWeight, hammingSupp_basis]

theorem hammingSupp_basis_add {K : ℕ} {i j : Fin K} (hij : i ≠ j) :
    hammingSupp (f2Basis i + f2Basis j) = {i, j} := by
  ext k
  simp only [hammingSupp, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Pi.add_apply, f2Basis, Pi.single_apply]
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

theorem hammingWeight_basis_add {K : ℕ} {i j : Fin K} (hij : i ≠ j) :
    hammingWeight (f2Basis i + f2Basis j) = 2 := by
  rw [hammingWeight, hammingSupp_basis_add hij, Finset.card_pair hij]

theorem hammingSupp_add_basis_of_mem {K : ℕ} {x : F2 K} {j : Fin K}
    (hj : j ∈ hammingSupp x) :
    hammingSupp (x + f2Basis j) = (hammingSupp x).erase j := by
  ext k
  simp only [hammingSupp, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, Pi.add_apply, f2Basis, Pi.single_apply] at hj ⊢
  by_cases hkj : k = j
  · subst hkj
    have hxj : x k = 1 := zmod2_eq_one_of_ne_zero hj
    simp [hxj]
    decide
  · simp [hkj]

theorem hammingWeight_add_basis_of_mem {K : ℕ} {x : F2 K} {j : Fin K}
    (hj : j ∈ hammingSupp x) :
    hammingWeight (x + f2Basis j) = hammingWeight x - 1 := by
  rw [hammingWeight, hammingSupp_add_basis_of_mem hj, Finset.card_erase_of_mem hj, hammingWeight]

theorem hammingSupp_add_two_basis_of_mem {K : ℕ} {x : F2 K} {i j : Fin K}
    (hij : i ≠ j) (hi : i ∈ hammingSupp x) (hj : j ∈ hammingSupp x) :
    hammingSupp (x + (f2Basis i + f2Basis j)) = ((hammingSupp x).erase i).erase j := by
  rw [← add_assoc]
  have hj' : j ∈ hammingSupp (x + f2Basis i) := by
    rw [hammingSupp_add_basis_of_mem hi]
    exact Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  rw [hammingSupp_add_basis_of_mem hj', hammingSupp_add_basis_of_mem hi]

theorem hammingWeight_add_two_basis_of_mem {K : ℕ} {x : F2 K} {i j : Fin K}
    (hij : i ≠ j) (hi : i ∈ hammingSupp x) (hj : j ∈ hammingSupp x) :
    hammingWeight (x + (f2Basis i + f2Basis j)) = hammingWeight x - 2 := by
  rw [hammingWeight, hammingSupp_add_two_basis_of_mem hij hi hj]
  have hj' : j ∈ (hammingSupp x).erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hammingWeight]
  omega

/-- Every `x : 𝔽₂^K` equals the sum of `f2Basis i` over its Hamming support. -/
theorem f2_eq_sum_hammingSupp {K : ℕ} (x : F2 K) :
    x = ∑ i ∈ hammingSupp x, f2Basis i := by
  ext k
  rw [Finset.sum_apply]
  simp only [f2Basis, Pi.single_apply]
  rcases zmod2_cases (x k) with h | h <;> simp [hammingSupp, h]

theorem f2Dot_eq_card_inter_zmod2 {K : ℕ} (g x : F2 K) :
    f2Dot g x = (((hammingSupp x).filter fun i => g i = 1).card : ZMod 2) := by
  unfold f2Dot
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i ≠ 0)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬x i ≠ 0), g i * x i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, mul_zero]
  rw [hzero, add_zero]
  change ∑ i ∈ hammingSupp x, g i * x i = _
  rw [← Finset.sum_filter_add_sum_filter_not (hammingSupp x) (fun i => g i = 1)]
  have hg0 : ∑ i ∈ (hammingSupp x).filter (fun i => ¬g i = 1), g i * x i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter] at hi
    have hgi : g i = 0 := by
      rcases zmod2_cases (g i) with h | h
      · exact h
      · exact absurd h hi.2
    rw [hgi, zero_mul]
  rw [hg0, add_zero]
  have hg1 : ∑ i ∈ (hammingSupp x).filter (fun i => g i = 1), g i * x i =
      ∑ _i ∈ (hammingSupp x).filter (fun i => g i = 1), (1 : ZMod 2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, mem_hammingSupp] at hi
    rw [hi.2, zmod2_eq_one_of_ne_zero hi.1, one_mul]
  rw [hg1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A vector `x ∈ 𝔽₂^K` lies in the hyperplane `V_g = ker(g)` iff its support
    intersects `{i | g i = 1}` in an EVEN number of coordinates. -/
theorem even_card_supp_g1_of_mem_hyperplane {K : ℕ} {g x : F2 K}
    (hx : f2Dot g x = 0) :
    Even ((hammingSupp x).filter fun i => g i = 1).card := by
  rw [f2Dot_eq_card_inter_zmod2] at hx
  have hdvd : 2 ∣ ((hammingSupp x).filter fun i => g i = 1).card :=
    (ZMod.natCast_eq_zero_iff _ 2).mp hx
  exact even_iff_two_dvd.mpr hdvd

/-! ### 2. Explicit Weight-≤2 Spanning Basis of Every Hyperplane `V_g = ker(g)` -/

theorem sum_const_f2_of_even {K : ℕ} (S : Finset (Fin K)) (v : F2 K) (h : Even S.card) :
    ∑ _i ∈ S, v = 0 := by
  rw [Finset.sum_const]
  rcases h with ⟨m, hm⟩
  rw [hm, ← two_mul, mul_nsmul]
  have h2v : 2 • v = 0 := by rw [two_nsmul]; exact f2_add_self v
  rw [h2v, smul_zero]

theorem sum_const_f2_of_odd {K : ℕ} (S : Finset (Fin K)) (v : F2 K) (h : Odd S.card) :
    ∑ _i ∈ S, v = v := by
  rw [Finset.sum_const]
  rcases h with ⟨m, hm⟩
  rw [hm, add_nsmul, one_nsmul, mul_nsmul]
  have h2v : 2 • v = 0 := by rw [two_nsmul]; exact f2_add_self v
  rw [h2v, smul_zero, zero_add]

/-- **Explicit Weight-≤2 Spanning Representation on Every Hyperplane `V_g = ker(g)`:**
    1. If `g = 0`, every `x ∈ 𝔽₂^K` is a sum of weight-1 basis vectors `e_i`.
    2. If `g i₀ = 1` (anchor `i₀`), every `x ∈ V_g` equals
         `(∑ i ∈ supp(x) ∩ {g=0}, e_i) + (∑ i ∈ (supp(x) ∩ {g=1}) \ {i₀}, (e_{i₀} + e_i))`,
       where every summand lies in `V_g ∩ W_2` (weight 1 or weight 2)! -/
theorem hyperplane_w2_expansion {K : ℕ} {g x : F2 K} (i₀ : Fin K)
    (hx : f2Dot g x = 0) :
    x = (∑ i ∈ (hammingSupp x).filter (fun i => g i = 0), f2Basis i) +
        (∑ i ∈ ((hammingSupp x).filter (fun i => g i = 1)).erase i₀,
          (f2Basis i₀ + f2Basis i)) := by
  set S0 := (hammingSupp x).filter (fun i => g i = 0)
  set S1 := (hammingSupp x).filter (fun i => g i = 1)
  have hpart : hammingSupp x = S0 ∪ S1 := by
    ext i
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      rcases zmod2_cases (g i) with hg | hg
      · left; exact ⟨hi, hg⟩
      · right; exact ⟨hi, hg⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    simp only [S0, S1, Finset.mem_filter] at h0 h1
    rw [h0.2] at h1
    exact absurd h1.2 (by decide)
  have hxsum : x = (∑ i ∈ S0, f2Basis i) + (∑ i ∈ S1, f2Basis i) := by
    conv_lhs => rw [f2_eq_sum_hammingSupp x, hpart]
    exact Finset.sum_union hdisj
  rw [hxsum]
  congr 1
  have heven : Even S1.card := even_card_supp_g1_of_mem_hyperplane hx
  rw [Finset.sum_add_distrib]
  by_cases hmem : i₀ ∈ S1
  · have hodd : Odd (S1.erase i₀).card := by
      rcases heven with ⟨m, hm⟩
      have hpos : 0 < S1.card := Finset.card_pos.mpr ⟨i₀, hmem⟩
      rw [Finset.card_erase_of_mem hmem]
      refine ⟨m - 1, ?_⟩; omega
    rw [sum_const_f2_of_odd _ _ hodd, Finset.add_sum_erase S1 f2Basis hmem]
  · rw [Finset.erase_eq_of_notMem hmem, sum_const_f2_of_even _ _ heven, zero_add]

/-- Every generator in the anchor weight-≤2 spanning set lies in `V_g ∩ W_2`. -/
theorem hyperplane_w2_generators_mem {K : ℕ} {g : F2 K} {i₀ : Fin K} (hi₀ : g i₀ = 1) :
    (∀ i : Fin K, g i = 0 → f2Dot g (f2Basis i) = 0 ∧ hammingWeight (f2Basis i) ≤ 2) ∧
    (∀ i : Fin K, g i = 1 → i ≠ i₀ →
      f2Dot g (f2Basis i₀ + f2Basis i) = 0 ∧ hammingWeight (f2Basis i₀ + f2Basis i) ≤ 2) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    refine ⟨by rw [f2Dot_basis_right, hi], ?_⟩
    rw [hammingWeight_basis]; omega
  · intro i hi hne
    refine ⟨?_, ?_⟩
    · rw [f2Dot_add_right, f2Dot_basis_right, f2Dot_basis_right, hi₀, hi]; decide
    · rw [hammingWeight_basis_add (Ne.symm hne)]

/-! ### 3. Telescoping Weight Induction & Basis Propagation Theorem -/

/-- **Telescoping Weight Induction Vanishing Theorem on `V_g ∩ W_M`:**
    If `f : 𝔽₂^K → A` (into ANY abelian group `A`) satisfies:
      - `f|_{V_g ∩ W_2} = 0`,
      - Type-1 telescoping `f(x) = f(x + e_j) + f(e_j)` for `j ∈ supp(x)` with `g j = 0`,
      - Type-2 telescoping `f(x) = f(x + e_i + e_j) + f(e_i + e_j)` for `i ≠ j ∈ supp(x)`
        with `g i = g j = 1`,
    on `V_g ∩ W_M`, then `f(x) = 0` for EVERY `x ∈ V_g ∩ W_M`! -/
theorem telescoping_vanishing_on_W {K M : ℕ} {A : Type*} [AddCommGroup A]
    (g : F2 K) (f : F2 K → A)
    (hW2 : ∀ x : F2 K, f2Dot g x = 0 → hammingWeight x ≤ 2 → f x = 0)
    (hType1 : ∀ (x : F2 K) (j : Fin K),
      f2Dot g x = 0 → hammingWeight x ≤ M →
      j ∈ hammingSupp x → g j = 0 →
      f x = f (x + f2Basis j) + f (f2Basis j))
    (hType2 : ∀ (x : F2 K) (i j : Fin K),
      f2Dot g x = 0 → hammingWeight x ≤ M →
      i ≠ j → i ∈ hammingSupp x → j ∈ hammingSupp x → g i = 1 → g j = 1 →
      f x = f (x + (f2Basis i + f2Basis j)) + f (f2Basis i + f2Basis j)) :
    ∀ x : F2 K, f2Dot g x = 0 → hammingWeight x ≤ M → f x = 0 := by
  intro x
  induction hwt : hammingWeight x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    intro hgx hleM
    by_cases hn2 : n ≤ 2
    · exact hW2 x hgx (by omega)
    · -- Weight `n ≥ 3`: either some support bit has `g j = 0`, or all support bits have `g = 1`.
      by_cases hex0 : ∃ j ∈ hammingSupp x, g j = 0
      · rcases hex0 with ⟨j, hj, hgj⟩
        have hgx' : f2Dot g (x + f2Basis j) = 0 := by
          rw [f2Dot_add_right, hgx, f2Dot_basis_right, hgj, add_zero]
        have hwt' : hammingWeight (x + f2Basis j) = n - 1 := by
          rw [hammingWeight_add_basis_of_mem hj, hwt]
        have hlt : n - 1 < n := by omega
        have h1 : f (x + f2Basis j) = 0 := ih (n - 1) hlt (x + f2Basis j) hwt' hgx' (by omega)
        have h2 : f (f2Basis j) = 0 := hW2 (f2Basis j) (by rw [f2Dot_basis_right, hgj])
          (by rw [hammingWeight_basis]; omega)
        rw [hType1 x j hgx (by omega) hj hgj, h1, h2, add_zero]
      · push Not at hex0
        have hall1 : ∀ j ∈ hammingSupp x, g j = 1 := fun j hj =>
          zmod2_eq_one_of_ne_zero (hex0 j hj)
        have hcard2 : 1 < (hammingSupp x).card := by
          change 1 < hammingWeight x; omega
        rcases Finset.one_lt_card.mp hcard2 with ⟨i, hi, j, hj, hij⟩
        have hgi : g i = 1 := hall1 i hi
        have hgj : g j = 1 := hall1 j hj
        have hgpair : f2Dot g (f2Basis i + f2Basis j) = 0 := by
          rw [f2Dot_add_right, f2Dot_basis_right, f2Dot_basis_right, hgi, hgj]; decide
        have hgx' : f2Dot g (x + (f2Basis i + f2Basis j)) = 0 := by
          rw [f2Dot_add_right, hgx, hgpair, add_zero]
        have hwt' : hammingWeight (x + (f2Basis i + f2Basis j)) = n - 2 := by
          rw [hammingWeight_add_two_basis_of_mem hij hi hj, hwt]
        have hlt : n - 2 < n := by omega
        have h1 : f (x + (f2Basis i + f2Basis j)) = 0 :=
          ih (n - 2) hlt (x + (f2Basis i + f2Basis j)) hwt' hgx' (by omega)
        have h2 : f (f2Basis i + f2Basis j) = 0 :=
          hW2 (f2Basis i + f2Basis j) hgpair (by rw [hammingWeight_basis_add hij])
        rw [hType2 x i j hgx (by omega) hij hi hj hgi hgj, h1, h2, add_zero]

/-! ### 4. Complete Additivity (Zero-Cocycle Theorem) on `V_g ∩ W_M` and `V_g` -/

/-- Additive coordinate functional `L_c(x) = ∑ i, (if x i = 1 then c i else 0)` into a
    2-torsion abelian group `A` (`∀ a, a + a = 0`). -/
def f2CoordHom {K : ℕ} {A : Type*} [AddCommGroup A] (h2 : ∀ a : A, a + a = 0)
    (c : Fin K → A) : F2 K →+ A where
  toFun x := ∑ i : Fin K, if x i = 1 then c i else 0
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hx, hy, h11, h2]

theorem f2CoordHom_basis {K : ℕ} {A : Type*} [AddCommGroup A] (h2 : ∀ a : A, a + a = 0)
    (c : Fin K → A) (i : Fin K) :
    f2CoordHom h2 c (f2Basis i) = c i := by
  simp only [f2CoordHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, f2Basis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Zero-Cocycle / Complete Linear Extension Theorem on `V_g ∩ W_M`:**
    Let `A` be a 2-torsion abelian group (`∀ a, a + a = 0`, e.g. `ZMod 2`).
    Any `f : 𝔽₂^K → A` with `f 0 = 0` satisfying Type-1, Type-2, and Type-3
    (`W_2`-triangle) additivity on `V_g ∩ W_M` (for `M ≥ 2`) agrees on EVERY
    `x ∈ V_g ∩ W_M` with a global additive homomorphism `L : 𝔽₂^K →+ A`!
    Consequently, `f` is completely additive on `V_g ∩ W_M` (ZERO cocycles escape!). -/
theorem telescoping_zero_cocycle_on_W {K M : ℕ} {A : Type*} [AddCommGroup A]
    (h2 : ∀ a : A, a + a = 0) (hM2 : 2 ≤ M)
    (g : F2 K) (f : F2 K → A)
    (hf0 : f 0 = 0)
    (hType1 : ∀ (x : F2 K) (j : Fin K),
      f2Dot g x = 0 → hammingWeight x ≤ M →
      j ∈ hammingSupp x → g j = 0 →
      f x = f (x + f2Basis j) + f (f2Basis j))
    (hType2 : ∀ (x : F2 K) (i j : Fin K),
      f2Dot g x = 0 → hammingWeight x ≤ M →
      i ≠ j → i ∈ hammingSupp x → j ∈ hammingSupp x → g i = 1 → g j = 1 →
      f x = f (x + (f2Basis i + f2Basis j)) + f (f2Basis i + f2Basis j))
    (hTri : ∀ i j k : Fin K,
      i ≠ j → j ≠ k → i ≠ k → g i = 1 → g j = 1 → g k = 1 →
      f (f2Basis i + f2Basis k) = f (f2Basis i + f2Basis j) + f (f2Basis j + f2Basis k)) :
    ∃ L : F2 K →+ A, ∀ x : F2 K, f2Dot g x = 0 → hammingWeight x ≤ M → f x = L x := by
  classical
  -- Construct coordinate vector `c : Fin K → A`:
  --   `c i = f (e_i)` if `g i = 0`,
  --   `c i = 0` if `i = i₀` (chosen anchor with `g i₀ = 1`),
  --   `c i = f (e_{i₀} + e_i)` if `g i = 1` and `i ≠ i₀`.
  let c : Fin K → A := fun i =>
    if g i = 0 then f (f2Basis i)
    else if h1 : ∃ k : Fin K, g k = 1 then
      let i₀ := Classical.choose h1
      if i = i₀ then 0 else f (f2Basis i₀ + f2Basis i)
    else 0
  let L : F2 K →+ A := f2CoordHom h2 c
  refine ⟨L, ?_⟩
  -- Apply `telescoping_vanishing_on_W` to `d(x) := f(x) - L(x)`!
  have hd_zero : ∀ x : F2 K, f2Dot g x = 0 → hammingWeight x ≤ M → f x - L x = 0 := by
    apply telescoping_vanishing_on_W g (fun x => f x - L x)
    · -- Base case: `wt(x) ≤ 2` and `x ∈ V_g`
      intro x hgx hwt2
      have hcard : (hammingSupp x).card ≤ 2 := hwt2
      by_cases h0 : (hammingSupp x).card = 0
      · have hx0 : x = 0 := by
          rw [f2_eq_sum_hammingSupp x, Finset.card_eq_zero.mp h0, Finset.sum_empty]
        rw [hx0, hf0, map_zero, sub_self]
      · by_cases h1 : (hammingSupp x).card = 1
        · rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
          have hx : x = f2Basis i := by
            rw [f2_eq_sum_hammingSupp x, hi, Finset.sum_singleton]
          subst hx
          rw [f2Dot_basis_right] at hgx
          rw [f2CoordHom_basis]
          simp [c, hgx]
        · have h2c : (hammingSupp x).card = 2 := by omega
          rcases Finset.card_eq_two.mp h2c with ⟨i, j, hij, hs⟩
          have hx : x = f2Basis i + f2Basis j := by
            rw [f2_eq_sum_hammingSupp x, hs, Finset.sum_pair hij]
          subst hx
          rw [f2Dot_add_right, f2Dot_basis_right, f2Dot_basis_right] at hgx
          have hLx : L (f2Basis i + f2Basis j) = c i + c j := by
            rw [map_add, f2CoordHom_basis, f2CoordHom_basis]
          rw [hLx]
          rcases zmod2_cases (g i) with hgi | hgi <;> rcases zmod2_cases (g j) with hgj | hgj
          · -- Both `g i = 0, g j = 0`: apply `hType1`
            have hj_mem : j ∈ hammingSupp (f2Basis i + f2Basis j) := by
              rw [hammingSupp_basis_add hij]; simp
            have hstep := hType1 (f2Basis i + f2Basis j) j
              (by rw [f2Dot_add_right, f2Dot_basis_right, f2Dot_basis_right, hgi, hgj]; decide)
              (by rw [hammingWeight_basis_add hij]; omega) hj_mem hgj
            have hsimp : f2Basis i + f2Basis j + f2Basis j = f2Basis i := by
              rw [add_assoc, f2_add_self, add_zero]
            rw [hsimp] at hstep
            simp only [c, hgi, hgj, ↓reduceIte, hstep, sub_self]
          · rw [hgi, hgj] at hgx; exact absurd hgx (by decide)
          · rw [hgi, hgj] at hgx; exact absurd hgx (by decide)
          · -- Both `g i = 1, g j = 1`: apply anchor / Type-3 triangle `hTri`
            have hex1 : ∃ k : Fin K, g k = 1 := ⟨i, hgi⟩
            set i₀ := Classical.choose hex1
            have hgi₀ : g i₀ = 1 := Classical.choose_spec hex1
            have hci : c i = if i = i₀ then 0 else f (f2Basis i₀ + f2Basis i) := by
              have hne0 : g i ≠ 0 := by rw [hgi]; decide
              simp [c, hne0, hex1, i₀]
            have hcj : c j = if j = i₀ then 0 else f (f2Basis i₀ + f2Basis j) := by
              have hne0 : g j ≠ 0 := by rw [hgj]; decide
              simp [c, hne0, hex1, i₀]
            rw [hci, hcj]
            by_cases hii0 : i = i₀
            · subst hii0
              have hji0 : j ≠ i₀ := hij.symm
              simp [hji0]
            · by_cases hji0 : j = i₀
              · subst hji0
                simp only [hii0, ↓reduceIte, add_zero]
                rw [add_comm (f2Basis i₀) (f2Basis i), sub_self]
              · simp only [hii0, hji0, ↓reduceIte]
                have htri := hTri i₀ i j (Ne.symm hii0) hij (Ne.symm hji0) hgi₀ hgi hgj
                -- `f(e_{i₀} + e_j) = f(e_{i₀} + e_i) + f(e_i + e_j)` and `2a = 0`!
                have heq : f (f2Basis i + f2Basis j) =
                    f (f2Basis i₀ + f2Basis i) + f (f2Basis i₀ + f2Basis j) := by
                  rw [htri, ← add_assoc, h2, zero_add]
                rw [heq, sub_self]
    · -- Type-1 step for `f - L`
      intro x j hgx hleM hj hgj
      have hL2 : L (f2Basis j) + L (f2Basis j) = 0 := h2 (L (f2Basis j))
      calc
        f x - L x = f (x + f2Basis j) + f (f2Basis j) - (L x + (L (f2Basis j) + L (f2Basis j))) := by
          rw [hType1 x j hgx hleM hj hgj, hL2, add_zero]
        _ = (f (x + f2Basis j) - L (x + f2Basis j)) + (f (f2Basis j) - L (f2Basis j)) := by
          rw [map_add]; abel
    · -- Type-2 step for `f - L`
      intro x i j hgx hleM hij hi hj hgi hgj
      have hL2 : L (f2Basis i + f2Basis j) + L (f2Basis i + f2Basis j) = 0 :=
        h2 (L (f2Basis i + f2Basis j))
      calc
        f x - L x =
            f (x + (f2Basis i + f2Basis j)) + f (f2Basis i + f2Basis j) -
              (L x + (L (f2Basis i + f2Basis j) + L (f2Basis i + f2Basis j))) := by
          rw [hType2 x i j hgx hleM hij hi hj hgi hgj, hL2, add_zero]
        _ = (f (x + (f2Basis i + f2Basis j)) - L (x + (f2Basis i + f2Basis j))) +
              (f (f2Basis i + f2Basis j) - L (f2Basis i + f2Basis j)) := by
          rw [map_add L x (f2Basis i + f2Basis j)]; abel
  intro x hgx hleM
  exact sub_eq_zero.mp (hd_zero x hgx hleM)

/-- **Complete Additivity Corollary on `V_g = ker(g)` (Full Space, `M = K`):**
    Any `f : 𝔽₂^K → A` into a 2-torsion abelian group satisfying `f 0 = 0`, Type-1, Type-2,
    and Type-3 rules on `V_g` is completely additive on ALL of `V_g`:
    `∀ x y ∈ V_g, f (x + y) = f x + f y`! -/
theorem telescoping_complete_additivity {K : ℕ} {A : Type*} [AddCommGroup A]
    (h2 : ∀ a : A, a + a = 0) (hK2 : 2 ≤ K)
    (g : F2 K) (f : F2 K → A)
    (hf0 : f 0 = 0)
    (hType1 : ∀ (x : F2 K) (j : Fin K),
      f2Dot g x = 0 → j ∈ hammingSupp x → g j = 0 →
      f x = f (x + f2Basis j) + f (f2Basis j))
    (hType2 : ∀ (x : F2 K) (i j : Fin K),
      f2Dot g x = 0 → i ≠ j → i ∈ hammingSupp x → j ∈ hammingSupp x → g i = 1 → g j = 1 →
      f x = f (x + (f2Basis i + f2Basis j)) + f (f2Basis i + f2Basis j))
    (hTri : ∀ i j k : Fin K,
      i ≠ j → j ≠ k → i ≠ k → g i = 1 → g j = 1 → g k = 1 →
      f (f2Basis i + f2Basis k) = f (f2Basis i + f2Basis j) + f (f2Basis j + f2Basis k)) :
    ∀ x y : F2 K, f2Dot g x = 0 → f2Dot g y = 0 → f (x + y) = f x + f y := by
  have hwt_le : ∀ z : F2 K, hammingWeight z ≤ K := fun z => by
    calc
      hammingWeight z = (hammingSupp z).card := rfl
      _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ _
      _ = K := by simp
  rcases telescoping_zero_cocycle_on_W (M := K) h2 hK2 g f hf0
      (fun x j hgx _ hj hgj => hType1 x j hgx hj hgj)
      (fun x i j hgx _ hij hi hj hgi hgj => hType2 x i j hgx hij hi hj hgi hgj)
      hTri with ⟨L, hL⟩
  intro x y hgx hgy
  have hgxy : f2Dot g (x + y) = 0 := by rw [f2Dot_add_right, hgx, hgy, add_zero]
  rw [hL (x + y) hgxy (hwt_le _), hL x hgx (hwt_le _), hL y hgy (hwt_le _), map_add]

end Paper4Det
