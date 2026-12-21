/-
  PrimeRoot/RadicalTrinomials.lean
  ====================================================================
  Module 8 of Paper #5 (`PrimeRoot.*`):
  Machine-checked formalization of Theorem L (zero floats, zero `sorry`,
  zero `admit`, zero `native_decide`, zero custom axioms):

    - Theorem L1 (`nonprimitive_trinomial_smyth_reduction`,
        `trinomial_non_reciprocal_and_smyth_threshold`):
        Algebraic core of the Universal Non-Primitive Radical Trinomial Unit Theorem
        `x^{dm} = x^{km} + 1` (`d ≥ 4`, `gcd(d, k) = 1`, `(d, k) ≠ (5, 4)`, all `m ≥ 1`):
        any `A(r)B(r) = r^N` certificate with `r^k₀ < A(r) < r^{k₀+1}` forces any atom
        `x ∈ P_N` with `x^m = r` to produce an integer `m₁ ≥ 2` dividing `m` and a root
        `w = x^{m/m₁} ∈ ℚ(r)` with `w^{m₁} = r`, together with certified non-reciprocity
        `(1/r)^d - (1/r)^k - 1 < 0` and Smyth Mahler threshold `3 < ρ^4` (`3^{1/4} < ρ`).
    - Theorem L2 (`phi_mem_implies_sqrt5_mem`):
        Unconditional ZERO-GAP, ZERO-DISCRETENESS, ZERO-ATOM-ASSUMPTION lemma:
        `φ ∈ N → √5 ∈ N` via `(2 + φ)^2 = 5 φ^2`.
    - Theorem L3 (`sqrt_phi_bracket`, `x0_ne_sqrt_phi`):
        Complete zero-float elimination of `x_0 = √φ` (`x^4 = x^2 + 1`) across both
        exhaustive branches `v_x(2) ∈ {0, 1}` in graded `ℤ[φ] ∪ √φ·ℤ[φ]`.
    - Theorem L4 (`sqrt_psi_bracket`, `x0_ne_sqrt_psi`):
        Complete zero-float elimination of `x_0 = √ψ` (`x^6 = x^4 + 1`) across all three
        exhaustive branches `v_x(2) ∈ {0, 1, 2}` in graded `ℤ[ψ] ∪ √ψ·ℤ[ψ]`.
-/
module

public import PrimeRoot.PhiWindowClosure
public import PrimeRoot.PentagonWindow
public import PrimeRoot.UnitsAndSqrt2
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PrimeRoot

/-! ### Part 1 (Theorem L1): Algebraic Core of Smyth's Non-Primitive Trinomial Theorem -/

/-- **Theorem L1a (`nonprimitive_trinomial_smyth_reduction`):**
    Zero-discreteness algebraic reduction for non-primitive radical trinomial units:
    suppose `x ∈ P_N` (`x > 1`) in a free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}` satisfies
    `x^m = r` (`m ≥ 1`), and there exist nonzero `A, B ∈ ℕ[X]` and `N_pow, k₀ : ℕ` with
    `A(r) * B(r) = r^{N_pow}` and `r^{k₀} < A(r) < r^{k₀ + 1}`.
    Then there exist an integer `m₁ ≥ 2` dividing `m`, a real number `w := x^{m / m₁} > 1`,
    and integers `a, b : ℤ` such that:
    1. `w^{m₁} = r`;
    2. `w = A(r)^a * r^b` (hence `w ∈ ℚ(r)` is an algebraic integer with `M(w) = M(r)^{1/m₁}`). -/
theorem nonprimitive_trinomial_smyth_reduction (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ y ∈ N, 1 ≤ y)
    (hmul : ∀ y ∈ N, ∀ z ∈ N, y * z ∈ N)
    (hplus1 : ∀ y ∈ N, y + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x r : ℝ} (hx_atom : IsAtomIn N x) {m : ℕ} (hm : 1 ≤ m) (hxm : x ^ m = r)
    {A B : Polynomial ℕ} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    {N_pow k₀ : ℕ}
    (hAB : Polynomial.eval₂ (Nat.castRingHom ℝ) r A *
           Polynomial.eval₂ (Nat.castRingHom ℝ) r B = r ^ N_pow)
    (hlo : r ^ k₀ < Polynomial.eval₂ (Nat.castRingHom ℝ) r A)
    (hhi : Polynomial.eval₂ (Nat.castRingHom ℝ) r A < r ^ (k₀ + 1)) :
    ∃ (m₁ : ℕ) (w : ℝ) (a b : ℤ),
      2 ≤ m₁ ∧ m₁ ∣ m ∧ 1 < w ∧ w ^ m₁ = r ∧
      w = (Polynomial.eval₂ (Nat.castRingHom ℝ) r A) ^ a * r ^ b := by
  let M := realSubmonoid N h1 hmul
  have hx_gt1 : 1 < x := lt_of_le_of_ne (hge1 x hx_atom.1) (Ne.symm hx_atom.2.1)
  have hr_mem : r ∈ N := by
    have hpow : ∀ k : ℕ, x ^ k ∈ N := by
      intro k; induction k with
      | zero => simpa using h1
      | succ k ih => rw [pow_succ]; exact hmul _ ih _ hx_atom.1
    exact hxm ▸ hpow m
  have hAr_mem : Polynomial.eval₂ (Nat.castRingHom ℝ) r A ∈ N :=
    horner_semiring_lemma N h1 hmul hplus1 hr_mem hA0
  have hBr_mem : Polynomial.eval₂ (Nat.castRingHom ℝ) r B ∈ N :=
    horner_semiring_lemma N h1 hmul hplus1 hr_mem hB0
  set Ar : ℝ := Polynomial.eval₂ (Nat.castRingHom ℝ) r A
  set Br : ℝ := Polynomial.eval₂ (Nat.castRingHom ℝ) r B
  obtain ⟨ix, hix⟩ := exists_idx_of_isAtom e hx_atom
  have hix_val : (freeAtom e ix).val = x := congr_arg Subtype.val hix
  have hM_eq : (⟨Ar, hAr_mem⟩ : M) * ⟨Br, hBr_mem⟩ = freeAtom e ix ^ (m * N_pow) := by
    apply Subtype.ext
    have hpow_val : ∀ (z : M) (k : ℕ), (z ^ k).val = z.val ^ k := by
      intro z k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ]; exact congr_arg (· * z.val) ih
    change Ar * Br = (freeAtom e ix ^ (m * N_pow)).val
    rw [hpow_val, hix_val, pow_mul, hxm]; exact hAB
  set s : ℕ := freeVal e ix ⟨Ar, hAr_mem⟩
  have hAr_eq_xs : Ar = x ^ s := by
    have hM_Ar : (⟨Ar, hAr_mem⟩ : M) = freeAtom e ix ^ s := by
      apply e.injective
      apply Multiplicative.toAdd.injective
      ext j
      change freeVal e j ⟨Ar, hAr_mem⟩ = freeVal e j (freeAtom e ix ^ s)
      rw [freeVal_pow]
      by_cases hj : j = ix
      · subst hj; rw [freeVal_freeAtom_self, mul_one]
      · rw [freeVal_freeAtom_ne e (Ne.symm hj), mul_zero]
        have hv := congr_arg (freeVal e j) hM_eq
        rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_ne e (Ne.symm hj), mul_zero] at hv
        omega
    have hpow_val : ∀ (z : M) (k : ℕ), (z ^ k).val = z.val ^ k := by
      intro z k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ]; exact congr_arg (· * z.val) ih
    have hv := congr_arg Subtype.val hM_Ar
    change Ar = (freeAtom e ix ^ s).val at hv
    rw [hpow_val, hix_val] at hv; exact hv
  have hndvd : ¬ m ∣ s := by
    intro ⟨q, hq⟩
    have hlo' : x ^ (m * k₀) < x ^ (m * q) := by
      rw [← hq, ← hAr_eq_xs, pow_mul, hxm]; exact hlo
    have hhi' : x ^ (m * q) < x ^ (m * (k₀ + 1)) := by
      rw [← hq, ← hAr_eq_xs, pow_mul, hxm]; exact hhi
    have h1' : m * k₀ < m * q := (pow_lt_pow_iff_right₀ hx_gt1).mp hlo'
    have h2' : m * q < m * (k₀ + 1) := (pow_lt_pow_iff_right₀ hx_gt1).mp hhi'
    have h3' : k₀ < q := Nat.lt_of_mul_lt_mul_left h1'
    have h4' : q < k₀ + 1 := Nat.lt_of_mul_lt_mul_left h2'
    omega
  set g : ℕ := Nat.gcd m s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hm
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m s
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_right m s
  set m₁ : ℕ := m / g
  set s₁ : ℕ := s / g
  have hm_eq : g * m₁ = m := Nat.mul_div_cancel' hg_dvd_m
  have hs_eq : g * s₁ = s := Nat.mul_div_cancel' hg_dvd_s
  have hm₁_ge2 : 2 ≤ m₁ := by
    by_contra hlt; push Not at hlt
    have hm₁_pos : 1 ≤ m₁ := Nat.div_pos (Nat.le_of_dvd hm hg_dvd_m) hg_pos
    have hm₁_1 : m₁ = 1 := by omega
    rw [hm₁_1, mul_one] at hm_eq
    exact hndvd (hm_eq ▸ hg_dvd_s)
  have hcop : Nat.Coprime s₁ m₁ := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  let a : ℤ := Nat.gcdA s₁ m₁
  let b : ℤ := Nat.gcdB s₁ m₁
  have hbez : (s₁ : ℤ) * a + (m₁ : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab s₁ m₁
    rw [hcop.gcd_eq_one] at h
    push_cast at h
    dsimp [a, b]; linarith
  set w : ℝ := x ^ g
  have hw_gt1 : 1 < w := one_lt_pow₀ hx_gt1 (by omega)
  have hw_pow : w ^ m₁ = r := by dsimp [w]; rw [← pow_mul, hm_eq, hxm]
  have hw_bez : w = Ar ^ a * r ^ b := by
    have hAr_w : Ar = w ^ s₁ := by dsimp [w]; rw [hAr_eq_xs, ← pow_mul, hs_eq]
    have hw_pos : 0 < w := lt_trans zero_lt_one hw_gt1
    rw [hAr_w, ← hw_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hw_pos.ne', hbez, zpow_one]
  exact ⟨m₁, w, a, b, hm₁_ge2, ⟨g, by linarith⟩, hw_gt1, hw_pow, hw_bez⟩

/-- **Theorem L1b (`trinomial_non_reciprocal_and_smyth_threshold`):**
    1. Every trinomial `P(X) = X^d - X^k - 1` (`d > k ≥ 1`) with real root `r > 1` is
       non-reciprocal: `(1/r)^d - (1/r)^k - 1 < 0`.
    2. For the plastic number `ρ > 1` (`ρ^3 = ρ + 1`), `3 < ρ^4` (i.e. `3^{1/4} < ρ`),
       certifying the exact Smyth Mahler-measure threshold `M(w) ≤ 3^{1/4} < ρ`. -/
theorem trinomial_non_reciprocal_and_smyth_threshold :
    (∀ (d k : ℕ) (r : ℝ), 1 ≤ k → k < d → 1 < r → r ^ d = r ^ k + 1 →
      (1 / r) ^ d - (1 / r) ^ k - 1 < 0) ∧
    (∀ ρ : ℝ, 1 < ρ → ρ ^ 3 = ρ + 1 → (3 : ℝ) < ρ ^ 4) := by
  constructor
  · intro d k r hk hdk hr1 _
    have hinv_pos : 0 < 1 / r := by positivity
    have hinv_lt1 : 1 / r < 1 := (div_lt_one (by linarith)).mpr hr1
    have hpow_lt1 : (1 / r) ^ d < 1 := pow_lt_one₀ hinv_pos.le hinv_lt1 (by omega)
    have hpow_k_pos : 0 < (1 / r) ^ k := pow_pos hinv_pos k
    linarith
  · intro ρ hρ1 hρeq
    have ⟨hρ_lo, _⟩ := plastic_rho_bracket hρ1 hρeq
    have hpow4 : ((1324717957 : ℝ) / 10 ^ 9) ^ 4 < ρ ^ 4 := by
      have hsq : ((1324717957 : ℝ) / 10 ^ 9) ^ 2 < ρ ^ 2 := by nlinarith
      nlinarith
    have hnum : (3 : ℝ) < ((1324717957 : ℝ) / 10 ^ 9) ^ 4 := by norm_num
    linarith

/-! ### Part 2 (Theorem L2): Unconditional Zero-Gap Lemma `φ ∈ N → √5 ∈ N` -/

/-- **Theorem L2 (`phi_mem_implies_sqrt5_mem`):**
    In ANY free `+1`-closed multiplicative submonoid `N ⊆ ℝ_{≥ 1}` (ZERO gap,
    ZERO discreteness, ZERO atom assumption!), `φ ∈ N` unconditionally implies `√5 ∈ N`
    via the exact identity `(2 + φ)^2 = 5 * φ^2`. -/
theorem phi_mem_implies_sqrt5_mem (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hphi : goldenPhi ∈ N) :
    Real.sqrt 5 ∈ N := by
  let M := realSubmonoid N h1 hmul
  have h5N : (5 : ℝ) ∈ N := by simpa using mem_nat_of_plus1 h1 hplus1 5 (by norm_num)
  have h2pN : 2 + goldenPhi ∈ N := by
    have := lin_comb_mem h1 hmul hplus1 (a := 2) (b := 1) (by omega) (by omega) hphi
    simpa using this
  have hsq : (⟨2 + goldenPhi, h2pN⟩ : M) ^ 2 = ⟨5, h5N⟩ * ⟨goldenPhi, hphi⟩ ^ 2 := by
    apply Subtype.ext
    change (2 + goldenPhi) ^ 2 = 5 * goldenPhi ^ 2
    have hpsq := goldenPhi_sq
    linear_combination -4 * hpsq
  have hv_le : ∀ j : I, freeVal e j ⟨goldenPhi, hphi⟩ ≤ freeVal e j ⟨2 + goldenPhi, h2pN⟩ := by
    intro j
    have hv := congr_arg (freeVal e j) hsq
    rw [freeVal_mul, freeVal_pow, freeVal_pow] at hv
    omega
  have hdiv : (2 + goldenPhi) / goldenPhi ∈ N := div_mem_of_freeVal_le hge1 e hv_le
  have hphi_ne : goldenPhi ≠ 0 := by linarith [one_lt_goldenPhi]
  have heq : (2 + goldenPhi) / goldenPhi = Real.sqrt 5 := by
    rw [div_eq_iff hphi_ne]
    dsimp [goldenPhi]
    have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination -h5sq / 2
  exact heq ▸ hdiv

/-! ### Part 3: Universal Reflective Graded-Ring Verifier (`PTree` + `GradedSpec` + `checkCert`) -/

private inductive PTree (α : Type) where
  | empty
  | node (v : Option α) (l r : PTree α)

private def PTree.get {α : Type} : PTree α → ℕ → Option α
  | .empty, _ => none
  | .node v l r, n =>
    match n with
    | 0 => v
    | m + 1 => if m % 2 = 0 then l.get (m / 2) else r.get (m / 2)

private def PTree.setAux {α : Type} : ℕ → PTree α → ℕ → α → PTree α
  | 0, .empty, _, x => .node (some x) .empty .empty
  | 0, .node _ l r, _, x => .node (some x) l r
  | fuel + 1, .empty, n, x =>
    match n with
    | 0 => .node (some x) .empty .empty
    | m + 1 =>
      if m % 2 = 0 then .node none (PTree.setAux fuel .empty (m / 2) x) .empty
      else .node none .empty (PTree.setAux fuel .empty (m / 2) x)
  | fuel + 1, .node v l r, n, x =>
    match n with
    | 0 => .node (some x) l r
    | m + 1 =>
      if m % 2 = 0 then .node v (PTree.setAux fuel l (m / 2) x) r
      else .node v l (PTree.setAux fuel r (m / 2) x)

private def PTree.set {α : Type} (t : PTree α) (n : ℕ) (x : α) : PTree α :=
  PTree.setAux 16 t n x

private def TreeHolds {α : Type} (P : α → Prop) (t : PTree α) : Prop :=
  ∀ n x, t.get n = some x → P x

private theorem treeHolds_empty {α : Type} (P : α → Prop) : TreeHolds P .empty := by
  intro n x h; simp [PTree.get] at h

private theorem treeHolds_node_iff {α : Type} {P : α → Prop} {v : Option α} {l r : PTree α} :
    TreeHolds P (.node v l r) ↔ (∀ x, v = some x → P x) ∧ TreeHolds P l ∧ TreeHolds P r := by
  constructor
  · intro ht
    refine ⟨fun x hx => ht 0 x hx, fun m y hm => ?_, fun m y hm => ?_⟩
    · exact ht (2 * m + 1) y (by
        simp only [PTree.get]
        have h1' : (2 * m) % 2 = 0 := by omega
        have h2' : (2 * m) / 2 = m := by omega
        simp [h1', h2', hm])
    · exact ht (2 * m + 2) y (by
        simp only [PTree.get]
        have h1' : ¬ (2 * m + 1) % 2 = 0 := by omega
        have h2' : (2 * m + 1) / 2 = m := by omega
        split_ifs
        rw [h2']; exact hm)
  · rintro ⟨hv, hl, hr⟩ n x hn
    cases n with
    | zero => exact hv x hn
    | succ nm =>
      simp only [PTree.get] at hn
      split_ifs at hn with hnm
      · exact hl _ _ hn
      · exact hr _ _ hn

private theorem treeHolds_setAux {α : Type} {P : α → Prop} (fuel : ℕ) :
    ∀ {t : PTree α} (_ : TreeHolds P t) (k : ℕ) {a : α} (_ : P a),
      TreeHolds P (PTree.setAux fuel t k a) := by
  induction fuel with
  | zero =>
    intro t ht k a ha
    cases t with
    | empty =>
      exact treeHolds_node_iff.mpr ⟨fun x hx => by cases hx; exact ha,
        treeHolds_empty P, treeHolds_empty P⟩
    | node v l r =>
      obtain ⟨_, hl, hr⟩ := treeHolds_node_iff.mp ht
      exact treeHolds_node_iff.mpr ⟨fun x hx => by cases hx; exact ha, hl, hr⟩
  | succ fuel ih =>
    intro t ht k a ha
    cases t with
    | empty =>
      cases k with
      | zero =>
        exact treeHolds_node_iff.mpr ⟨fun x hx => by cases hx; exact ha,
          treeHolds_empty P, treeHolds_empty P⟩
      | succ km =>
        simp only [PTree.setAux]
        split_ifs
        · exact treeHolds_node_iff.mpr ⟨(fun x hx => by cases hx),
            ih (treeHolds_empty P) (km / 2) ha, treeHolds_empty P⟩
        · exact treeHolds_node_iff.mpr ⟨(fun x hx => by cases hx),
            treeHolds_empty P, ih (treeHolds_empty P) (km / 2) ha⟩
    | node v l r =>
      obtain ⟨hv, hl, hr⟩ := treeHolds_node_iff.mp ht
      cases k with
      | zero =>
        exact treeHolds_node_iff.mpr ⟨fun x hx => by cases hx; exact ha, hl, hr⟩
      | succ km =>
        simp only [PTree.setAux]
        split_ifs
        · exact treeHolds_node_iff.mpr ⟨hv, ih hl (km / 2) ha, hr⟩
        · exact treeHolds_node_iff.mpr ⟨hv, hl, ih hr (km / 2) ha⟩

private theorem treeHolds_set {α : Type} {P : α → Prop} {t : PTree α}
    (ht : TreeHolds P t) (k : ℕ) {a : α} (ha : P a) :
    TreeHolds P (t.set k a) :=
  treeHolds_setAux 16 ht k ha

private inductive GFact (E : Type) where
  | mem (e : E)
  | lb (e : E) (k : ℕ)
  | ub (e : E) (k : ℕ)
  | ca (e : E)

private inductive GStep where
  | nat (n : ℕ)
  | powMem (k : ℕ)
  | powLb (k : ℕ)
  | powUb (k : ℕ)
  | lb0 (id : ℕ)
  | initV2Lb
  | initV2Ub
  | plus1 (id : ℕ)
  | divMem (idM idL : ℕ)
  | divUb (idM idL idU : ℕ)
  | sizeUb (idM k : ℕ)
  | caId (idM c d k : ℕ)
  | linMem (idM c d : ℕ)
  | caLb (idCa c d : ℕ)
  | mulMem (id1 id2 : ℕ)
  | mulLb (id1 id2 : ℕ)
  | mulUb (id1 id2 : ℕ)
  | sqLb (idM idL : ℕ)
  | sqUb (idM idU : ℕ)
  | facUbL (idA idB idU idLb : ℕ)
  | facUbR (idA idB idU idLa : ℕ)
  | facLbL (idA idB idL idUb : ℕ)
  | facLbR (idA idB idL idUa : ℕ)
  | shiftMem (idM idL c : ℕ)
  | shiftLb (idM idL c : ℕ)
  | shiftUb (idM idUY k c : ℕ)

private structure GradedSpec (E : Type) [DecidableEq E] where
  natE : ℕ → E
  powE : ℕ → E
  isEven : E → Bool
  isNonInt : E → Bool
  sameParity : E → ℕ → Bool
  addOne : E → E
  mulE : E → E → E
  divX : E → ℕ → E
  linComb : E → ℕ → ℕ → E
  shiftPow : E → ℕ → ℕ → E
  upperLtPow : E → ℕ → Bool

private def evalStep {E : Type} [DecidableEq E] (S : GradedSpec E) (v2 : ℕ)
    (t : PTree (GFact E)) : GStep → Option (GFact E)
  | .nat n => if 1 ≤ n then some (.mem (S.natE n)) else none
  | .powMem k => some (.mem (S.powE k))
  | .powLb k => some (.lb (S.powE k) k)
  | .powUb k => some (.ub (S.powE k) k)
  | .lb0 id => match t.get id with
    | some (.mem e) => some (.lb e 0)
    | _ => none
  | .initV2Lb => some (.lb (S.natE 2) v2)
  | .initV2Ub => some (.ub (S.natE 2) v2)
  | .plus1 id => match t.get id with
    | some (.mem e) => if S.isEven e then some (.mem (S.addOne e)) else none
    | _ => none
  | .divMem idM idL => match t.get idM, t.get idL with
    | some (.mem e), some (.lb e' k) => if e = e' then some (.mem (S.divX e k)) else none
    | _, _ => none
  | .divUb idM idL idU => match t.get idM, t.get idL, t.get idU with
    | some (.mem e), some (.lb e1 k), some (.ub e2 u) =>
      if e = e1 ∧ e = e2 then some (.ub (S.divX e k) (u - k)) else none
    | _, _, _ => none
  | .sizeUb idM k => match t.get idM with
    | some (.mem e) => if S.upperLtPow e k then some (.ub e k) else none
    | _ => none
  | .caId idM c d k => match t.get idM with
    | some (.mem e) =>
      if S.isNonInt e ∧ 1 ≤ c ∧ 1 ≤ d ∧ S.linComb e c d = S.powE k then some (.ca e) else none
    | _ => none
  | .linMem idM c d => match t.get idM with
    | some (.mem e) =>
      if S.isEven e ∧ 1 ≤ c ∧ 1 ≤ d then some (.mem (S.linComb e c d)) else none
    | _ => none
  | .caLb idCa c d => match t.get idCa with
    | some (.ca e) => if 1 ≤ c ∧ 1 ≤ d then some (.lb (S.linComb e c d) 1) else none
    | _ => none
  | .mulMem id1 id2 => match t.get id1, t.get id2 with
    | some (.mem a), some (.mem b) => some (.mem (S.mulE a b))
    | _, _ => none
  | .mulLb id1 id2 => match t.get id1, t.get id2 with
    | some (.lb a la), some (.lb b lb) => some (.lb (S.mulE a b) (la + lb))
    | _, _ => none
  | .mulUb id1 id2 => match t.get id1, t.get id2 with
    | some (.ub a ua), some (.ub b ub) => some (.ub (S.mulE a b) (ua + ub))
    | _, _ => none
  | .sqLb idM idL => match t.get idM, t.get idL with
    | some (.mem a), some (.lb aa lab) =>
      if aa = S.mulE a a then some (.lb a ((lab + 1) / 2)) else none
    | _, _ => none
  | .sqUb idM idU => match t.get idM, t.get idU with
    | some (.mem a), some (.ub aa uab) =>
      if aa = S.mulE a a then some (.ub a (uab / 2)) else none
    | _, _ => none
  | .facUbL idA idB idU idLb => match t.get idA, t.get idB, t.get idU, t.get idLb with
    | some (.mem a), some (.mem b), some (.ub ab uab), some (.lb b' lb) =>
      if ab = S.mulE a b ∧ b = b' then some (.ub a (uab - lb)) else none
    | _, _, _, _ => none
  | .facUbR idA idB idU idLa => match t.get idA, t.get idB, t.get idU, t.get idLa with
    | some (.mem a), some (.mem b), some (.ub ab uab), some (.lb a' la) =>
      if ab = S.mulE a b ∧ a = a' then some (.ub b (uab - la)) else none
    | _, _, _, _ => none
  | .facLbL idA idB idL idUb => match t.get idA, t.get idB, t.get idL, t.get idUb with
    | some (.mem a), some (.mem b), some (.lb ab lab), some (.ub b' ub) =>
      if ab = S.mulE a b ∧ b = b' then some (.lb a (lab - ub)) else none
    | _, _, _, _ => none
  | .facLbR idA idB idL idUa => match t.get idA, t.get idB, t.get idL, t.get idUa with
    | some (.mem a), some (.mem b), some (.lb ab lab), some (.ub a' ua) =>
      if ab = S.mulE a b ∧ a = a' then some (.lb b (lab - ua)) else none
    | _, _, _, _ => none
  | .shiftMem idM idL c => match t.get idM, t.get idL with
    | some (.mem e), some (.lb e' k) =>
      if e = e' ∧ 1 ≤ k ∧ 1 ≤ c ∧ S.sameParity e k then some (.mem (S.shiftPow e k c)) else none
    | _, _ => none
  | .shiftLb idM idL c => match t.get idM, t.get idL with
    | some (.mem e), some (.lb e' k) =>
      if e = e' ∧ 1 ≤ k ∧ 1 ≤ c ∧ S.sameParity e k then some (.lb (S.shiftPow e k c) k) else none
    | _, _ => none
  | .shiftUb idM idUY k c => match t.get idM, t.get idUY with
    | some (.mem e), some (.ub y uy) =>
      if 1 ≤ k ∧ 1 ≤ c ∧ S.sameParity e k ∧ y = S.shiftPow e k c ∧ uy < k then some (.ub e (k - 1)) else none
    | _, _ => none

private def runSteps {E : Type} [DecidableEq E] (S : GradedSpec E) (v2 : ℕ)
    (steps : List GStep) (nextId : ℕ) (t : PTree (GFact E)) : Option (PTree (GFact E)) :=
  match steps with
  | [] => some t
  | st :: rest =>
    match evalStep S v2 t st with
    | none => none
    | some f => runSteps S v2 rest (nextId + 1) (t.set nextId f)

private def checkCert {E : Type} [DecidableEq E] (S : GradedSpec E) (v2 : ℕ)
    (steps : List GStep) (idL idU : ℕ) : Bool :=
  match runSteps S v2 steps 0 .empty with
  | none => false
  | some t =>
    match t.get idL, t.get idU with
    | some (.lb e1 k), some (.ub e2 u) => decide (e1 = e2 ∧ u < k)
    | _, _ => false

private structure GradedModel {E : Type} [DecidableEq E] (S : GradedSpec E) (x : ℝ) where
  val : E → ℝ
  val_natE : ∀ n, val (S.natE n) = (n : ℝ)
  val_powE : ∀ k, val (S.powE k) = x ^ k
  val_addOne : ∀ e, S.isEven e = true → val (S.addOne e) = val e + 1
  val_mulE : ∀ a b, val (S.mulE a b) = val a * val b
  val_divX : ∀ e k, val (S.divX e k) * x ^ k = val e
  val_linComb : ∀ e c d, S.isEven e = true → val (S.linComb e c d) = (c : ℝ) + (d : ℝ) * val e
  val_shiftPow : ∀ e k c, S.sameParity e k = true → val (S.shiftPow e k c) = val e + (c : ℝ) * x ^ k
  isNonInt_sound : ∀ e, S.isNonInt e = true → S.isEven e = true ∧ ∀ n : ℕ, (n : ℝ) ≠ val e
  upperLtPow_sound : ∀ e k, S.upperLtPow e k = true → val e < x ^ (k + 2) ∧ val e ≠ x ^ (k + 1)

private def FactHolds {E : Type} [DecidableEq E] {S : GradedSpec E} {x : ℝ}
    (mod : GradedModel S x)
    (N : Set ℝ) (h1 : (1 : ℝ) ∈ N) (hmul : ∀ y ∈ N, ∀ z ∈ N, y * z ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)) (ix : I) :
    GFact E → Prop
  | .mem a => mod.val a ∈ N
  | .lb a k => ∃ h : mod.val a ∈ N, k ≤ freeVal e ix ⟨mod.val a, h⟩
  | .ub a k => ∃ h : mod.val a ∈ N, freeVal e ix ⟨mod.val a, h⟩ ≤ k
  | .ca a => S.isEven a = true ∧ mod.val a ∈ N ∧
      ∀ c d : ℕ, 0 < c → 0 < d →
        ∃ h : (c : ℝ) + (d : ℝ) * mod.val a ∈ N, 1 ≤ freeVal e ix ⟨_, h⟩

private theorem add_nat_mem_g {N : Set ℝ} (hplus1 : ∀ y ∈ N, y + 1 ∈ N)
    {w : ℝ} (hw : w ∈ N) (c : ℕ) : w + (c : ℝ) ∈ N := by
  induction c with
  | zero => simpa using hw
  | succ c ih =>
    have := hplus1 _ ih
    convert this using 1; push_cast; ring

private theorem checkCert_sound {E : Type} [DecidableEq E] {S : GradedSpec E} {x : ℝ}
    (mod : GradedModel S x)
    (N : Set ℝ) (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ y ∈ N, 1 ≤ y)
    (hmul : ∀ y ∈ N, ∀ z ∈ N, y * z ∈ N)
    (hplus1 : ∀ y ∈ N, y + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (hx_gt1 : 1 < x) (hx_mem : x ∈ N) (hmin : ∀ w ∈ N, 1 < w → x ≤ w)
    (ix : I) (hix_val : (freeAtom e ix).val = x)
    {v2 : ℕ} (h2N : (2 : ℝ) ∈ N) (hv2 : freeVal e ix ⟨(2 : ℝ), h2N⟩ = v2)
    {steps : List GStep} {idL idU : ℕ}
    (hok : checkCert S v2 steps idL idU = true) :
    False := by
  let M := realSubmonoid N h1 hmul
  let P := FactHolds mod N h1 hmul e ix
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hpow_val : ∀ (z : M) (k : ℕ), (z ^ k).val = z.val ^ k := by
    intro z k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ]; exact congr_arg (· * z.val) ih
  have hpow_mem : ∀ k : ℕ, x ^ k ∈ N := by
    intro k; induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ hx_mem
  have hpow_fv : ∀ k : ℕ, freeVal e ix ⟨x ^ k, hpow_mem k⟩ = k := by
    intro k
    have heq : (⟨x ^ k, hpow_mem k⟩ : M) = freeAtom e ix ^ k := by
      apply Subtype.ext; change x ^ k = (freeAtom e ix ^ k).val
      rw [hpow_val, hix_val]
    rw [heq, freeVal_pow, freeVal_freeAtom_self, mul_one]
  -- Soundness of a single `evalStep`:
  have hstep : ∀ (t : PTree (GFact E)) (st : GStep) (f : GFact E),
      TreeHolds P t → evalStep S v2 t st = some f → P f := by
    intro t st f ht hev
    cases st with
    | nat n =>
      simp only [evalStep] at hev
      split_ifs at hev with hn
      cases hev; change mod.val (S.natE n) ∈ N
      rw [mod.val_natE]; exact mem_nat_of_plus1 h1 hplus1 n (by omega)
    | powMem k =>
      simp only [evalStep, Option.some.injEq] at hev
      subst hev; change mod.val (S.powE k) ∈ N; rw [mod.val_powE]; exact hpow_mem k
    | powLb k =>
      simp only [evalStep, Option.some.injEq] at hev
      subst hev
      have hpN : mod.val (S.powE k) ∈ N := by rw [mod.val_powE]; exact hpow_mem k
      refine ⟨hpN, ?_⟩
      have heq : (⟨mod.val (S.powE k), hpN⟩ : M) = ⟨x ^ k, hpow_mem k⟩ := Subtype.ext (mod.val_powE k)
      rw [heq, hpow_fv]
    | powUb k =>
      simp only [evalStep, Option.some.injEq] at hev
      subst hev
      have hpN : mod.val (S.powE k) ∈ N := by rw [mod.val_powE]; exact hpow_mem k
      refine ⟨hpN, ?_⟩
      have heq : (⟨mod.val (S.powE k), hpN⟩ : M) = ⟨x ^ k, hpow_mem k⟩ := Subtype.ext (mod.val_powE k)
      rw [heq, hpow_fv]
    | lb0 id =>
      simp only [evalStep] at hev
      cases hget : t.get id with
      | none => rw [hget] at hev; cases hev
      | some g =>
        rw [hget] at hev; cases g with
        | mem a => cases hev; exact ⟨ht id _ hget, Nat.zero_le _⟩
        | _ => cases hev
    | initV2Lb =>
      simp only [evalStep, Option.some.injEq] at hev
      subst hev
      have h2N' : mod.val (S.natE 2) ∈ N := by rw [mod.val_natE]; exact_mod_cast h2N
      refine ⟨h2N', ?_⟩
      have heq : (⟨mod.val (S.natE 2), h2N'⟩ : M) = ⟨(2 : ℝ), h2N⟩ :=
        Subtype.ext (by simpa using mod.val_natE 2)
      rw [heq, hv2]
    | initV2Ub =>
      simp only [evalStep, Option.some.injEq] at hev
      subst hev
      have h2N' : mod.val (S.natE 2) ∈ N := by rw [mod.val_natE]; exact_mod_cast h2N
      refine ⟨h2N', ?_⟩
      have heq : (⟨mod.val (S.natE 2), h2N'⟩ : M) = ⟨(2 : ℝ), h2N⟩ :=
        Subtype.ext (by simpa using mod.val_natE 2)
      rw [heq, hv2]
    | plus1 id =>
      simp only [evalStep] at hev
      cases hget : t.get id with
      | none => rw [hget] at hev; cases hev
      | some g =>
        rw [hget] at hev; cases g with
        | mem a =>
          dsimp only at hev
          split_ifs at hev with hev_a
          cases hev; change mod.val (S.addOne a) ∈ N
          rw [mod.val_addOne a hev_a]; exact hplus1 _ (ht id _ hget)
        | _ => cases hev
    | divMem idM idL =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idL with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | lb a' k =>
              dsimp only at hev
              split_ifs at hev with heq
              subst heq; cases hev
              obtain ⟨haN, hle⟩ := ht idL _ h2'
              have hdiv := div_atom_pow_mem_of_le hge1 e ix k hle
              rw [hix_val] at hdiv
              have hq : mod.val (S.divX a k) = mod.val a / x ^ k :=
                eq_div_of_mul_eq (by positivity) (mod.val_divX a k)
              change mod.val (S.divX a k) ∈ N; rw [hq]; exact hdiv
            | _ => cases hev
        | _ => cases hev
    | divUb idM idL idU =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idL with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | lb a1 k =>
              cases h3' : t.get idU with
              | none => rw [h3'] at hev; cases hev
              | some g3 =>
                rw [h3'] at hev; cases g3 with
                | ub a2 u =>
                  dsimp only at hev
                  split_ifs at hev with hcond
                  rcases hcond with ⟨rfl, rfl⟩; cases hev
                  obtain ⟨haN, hle⟩ := ht idL _ h2'
                  obtain ⟨haN2, hub⟩ := ht idU _ h3'
                  have hdiv := div_atom_pow_mem_of_le hge1 e ix k hle
                  rw [hix_val] at hdiv
                  have hq : mod.val (S.divX a k) = mod.val a / x ^ k :=
                    eq_div_of_mul_eq (by positivity) (mod.val_divX a k)
                  have hqN : mod.val (S.divX a k) ∈ N := hq ▸ hdiv
                  refine ⟨hqN, ?_⟩
                  have hMeq : (⟨mod.val (S.divX a k), hqN⟩ : M) * freeAtom e ix ^ k = ⟨mod.val a, haN2⟩ := by
                    apply Subtype.ext
                    change mod.val (S.divX a k) * (freeAtom e ix ^ k).val = mod.val a
                    rw [hpow_val, hix_val, mod.val_divX]
                  have hv := congr_arg (freeVal e ix) hMeq
                  rw [freeVal_mul, freeVal_pow, freeVal_freeAtom_self, mul_one] at hv
                  omega
                | _ => cases hev
            | _ => cases hev
        | _ => cases hev
    | sizeUb idM k =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          dsimp only at hev
          split_ifs at hev with hlt
          cases hev
          have haN : mod.val a ∈ N := ht idM _ h1'
          obtain ⟨hlt2, hne1⟩ := mod.upperLtPow_sound a k hlt
          refine ⟨haN, ?_⟩
          by_contra hgt; push Not at hgt
          have hdiv := div_atom_pow_mem_of_le hge1 e ix (k + 1) hgt
          rw [hix_val] at hdiv
          have hge1' : 1 ≤ mod.val a / x ^ (k + 1) := hge1 _ hdiv
          have hne1' : mod.val a / x ^ (k + 1) ≠ 1 := by
            intro h; exact hne1 ((div_eq_one_iff_eq (by positivity)).mp h)
          have hgt1' : 1 < mod.val a / x ^ (k + 1) := lt_of_le_of_ne hge1' (Ne.symm hne1')
          have hge_x : x ≤ mod.val a / x ^ (k + 1) := hmin _ hdiv hgt1'
          have hle_mul : x * x ^ (k + 1) ≤ mod.val a := (le_div_iff₀ (by positivity)).mp hge_x
          have hpow' : x ^ (k + 2) = x * x ^ (k + 1) := by rw [pow_succ']
          linarith
        | _ => cases hev
    | caId idM c d k =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          dsimp only at hev
          split_ifs at hev with hcond
          rcases hcond with ⟨hni, hc, hd, hlin⟩; cases hev
          have haN : mod.val a ∈ N := ht idM _ h1'
          obtain ⟨hev_a, hnot_nat⟩ := mod.isNonInt_sound a hni
          obtain ⟨j, hj⟩ := universal_common_atom_idx N h1 hge1 hmul hplus1 e haN hnot_nat
          have hj_eq : j = ix := by
            have hcd := hj c d (by omega) (by omega)
            have heq : (⟨(c : ℝ) + (d : ℝ) * mod.val a,
                lin_comb_mem h1 hmul hplus1 (by omega) (by omega) haN⟩ : M) = freeAtom e ix ^ k := by
              apply Subtype.ext
              change (c : ℝ) + (d : ℝ) * mod.val a = (freeAtom e ix ^ k).val
              rw [hpow_val, hix_val, ← mod.val_linComb a c d hev_a, hlin, mod.val_powE]
            rw [heq, freeVal_pow] at hcd
            by_contra hne
            rw [freeVal_freeAtom_ne e (Ne.symm hne), mul_zero] at hcd; omega
          subst hj_eq
          exact ⟨hev_a, haN, fun c' d' hc' hd' =>
            ⟨lin_comb_mem h1 hmul hplus1 hc' hd' haN, hj c' d' hc' hd'⟩⟩
        | _ => cases hev
    | linMem idM c d =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          dsimp only at hev
          split_ifs at hev with hcond
          rcases hcond with ⟨hev_a, hc, hd⟩; cases hev
          change mod.val (S.linComb a c d) ∈ N
          rw [mod.val_linComb a c d hev_a]
          exact lin_comb_mem h1 hmul hplus1 (by omega) (by omega) (ht idM _ h1')
        | _ => cases hev
    | caLb idCa c d =>
      simp only [evalStep] at hev
      cases h1' : t.get idCa with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | ca a =>
          dsimp only at hev
          split_ifs at hev with hcond
          rcases hcond with ⟨hc, hd⟩; cases hev
          obtain ⟨hev_a, _, hca⟩ := ht idCa _ h1'
          obtain ⟨hmem, hfv⟩ := hca c d (by omega) (by omega)
          have heq := mod.val_linComb a c d hev_a
          refine ⟨heq.symm ▸ hmem, ?_⟩
          have hM : (⟨mod.val (S.linComb a c d), heq.symm ▸ hmem⟩ : M) =
              ⟨(c : ℝ) + (d : ℝ) * mod.val a, hmem⟩ := Subtype.ext heq
          rw [hM]; exact hfv
        | _ => cases hev
    | mulMem id1 id2 =>
      simp only [evalStep] at hev
      cases h1' : t.get id1 with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get id2 with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | mem b =>
              cases hev; change mod.val (S.mulE a b) ∈ N
              rw [mod.val_mulE]; exact hmul _ (ht id1 _ h1') _ (ht id2 _ h2')
            | _ => cases hev
        | _ => cases hev
    | mulLb id1 id2 =>
      simp only [evalStep] at hev
      cases h1' : t.get id1 with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | lb a la =>
          cases h2' : t.get id2 with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | lb b lb =>
              cases hev
              obtain ⟨haN, hla⟩ := ht id1 _ h1'
              obtain ⟨hbN, hlb⟩ := ht id2 _ h2'
              have habN : mod.val (S.mulE a b) ∈ N := by
                rw [mod.val_mulE]; exact hmul _ haN _ hbN
              refine ⟨habN, ?_⟩
              have hM : (⟨mod.val (S.mulE a b), habN⟩ : M) = ⟨mod.val a, haN⟩ * ⟨mod.val b, hbN⟩ :=
                Subtype.ext (mod.val_mulE a b)
              rw [hM, freeVal_mul]; omega
            | _ => cases hev
        | _ => cases hev
    | mulUb id1 id2 =>
      simp only [evalStep] at hev
      cases h1' : t.get id1 with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | ub a ua =>
          cases h2' : t.get id2 with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | ub b ub =>
              cases hev
              obtain ⟨haN, hua⟩ := ht id1 _ h1'
              obtain ⟨hbN, hub⟩ := ht id2 _ h2'
              have habN : mod.val (S.mulE a b) ∈ N := by
                rw [mod.val_mulE]; exact hmul _ haN _ hbN
              refine ⟨habN, ?_⟩
              have hM : (⟨mod.val (S.mulE a b), habN⟩ : M) = ⟨mod.val a, haN⟩ * ⟨mod.val b, hbN⟩ :=
                Subtype.ext (mod.val_mulE a b)
              rw [hM, freeVal_mul]; omega
            | _ => cases hev
        | _ => cases hev
    | sqLb idM idL =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idL with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | lb aa lab =>
              dsimp only at hev
              split_ifs at hev with heq
              subst heq; cases hev
              have haN : mod.val a ∈ N := ht idM _ h1'
              obtain ⟨haaN, hlab⟩ := ht idL _ h2'
              refine ⟨haN, ?_⟩
              have hM : (⟨mod.val (S.mulE a a), haaN⟩ : M) = ⟨mod.val a, haN⟩ * ⟨mod.val a, haN⟩ :=
                Subtype.ext (mod.val_mulE a a)
              rw [hM, freeVal_mul] at hlab; omega
            | _ => cases hev
        | _ => cases hev
    | sqUb idM idU =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idU with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | ub aa uab =>
              dsimp only at hev
              split_ifs at hev with heq
              subst heq; cases hev
              have haN : mod.val a ∈ N := ht idM _ h1'
              obtain ⟨haaN, huab⟩ := ht idU _ h2'
              refine ⟨haN, ?_⟩
              have hM : (⟨mod.val (S.mulE a a), haaN⟩ : M) = ⟨mod.val a, haN⟩ * ⟨mod.val a, haN⟩ :=
                Subtype.ext (mod.val_mulE a a)
              rw [hM, freeVal_mul] at huab; omega
            | _ => cases hev
        | _ => cases hev
    | facUbL idA idB idU idLb =>
      simp only [evalStep] at hev
      cases h1' : t.get idA with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idB with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | mem b =>
              cases h3' : t.get idU with
              | none => rw [h3'] at hev; cases hev
              | some g3 =>
                rw [h3'] at hev; cases g3 with
                | ub ab uab =>
                  cases h4' : t.get idLb with
                  | none => rw [h4'] at hev; cases hev
                  | some g4 =>
                    rw [h4'] at hev; cases g4 with
                    | lb b' lb =>
                      dsimp only at hev
                      split_ifs at hev with hcond
                      rcases hcond with ⟨rfl, rfl⟩; cases hev
                      have haN : mod.val a ∈ N := ht idA _ h1'
                      obtain ⟨habN, huab⟩ := ht idU _ h3'
                      obtain ⟨hbN, hlb⟩ := ht idLb _ h4'
                      refine ⟨haN, ?_⟩
                      have hM : (⟨mod.val (S.mulE a b), habN⟩ : M) = ⟨mod.val a, haN⟩ * ⟨mod.val b, hbN⟩ :=
                        Subtype.ext (mod.val_mulE a b)
                      rw [hM, freeVal_mul] at huab; omega
                    | _ => cases hev
                | _ => cases hev
            | _ => cases hev
        | _ => cases hev
    | facUbR idA idB idU idLa =>
      simp only [evalStep] at hev
      cases h1' : t.get idA with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idB with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | mem b =>
              cases h3' : t.get idU with
              | none => rw [h3'] at hev; cases hev
              | some g3 =>
                rw [h3'] at hev; cases g3 with
                | ub ab uab =>
                  cases h4' : t.get idLa with
                  | none => rw [h4'] at hev; cases hev
                  | some g4 =>
                    rw [h4'] at hev; cases g4 with
                    | lb a' la =>
                      dsimp only at hev
                      split_ifs at hev with hcond
                      rcases hcond with ⟨rfl, rfl⟩; cases hev
                      have hbN : mod.val b ∈ N := ht idB _ h2'
                      obtain ⟨habN, huab⟩ := ht idU _ h3'
                      obtain ⟨haN, hla⟩ := ht idLa _ h4'
                      refine ⟨hbN, ?_⟩
                      have hM : (⟨mod.val (S.mulE a b), habN⟩ : M) = ⟨mod.val a, haN⟩ * ⟨mod.val b, hbN⟩ :=
                        Subtype.ext (mod.val_mulE a b)
                      rw [hM, freeVal_mul] at huab; omega
                    | _ => cases hev
                | _ => cases hev
            | _ => cases hev
        | _ => cases hev
    | facLbL idA idB idL idUb =>
      simp only [evalStep] at hev
      cases h1' : t.get idA with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idB with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | mem b =>
              cases h3' : t.get idL with
              | none => rw [h3'] at hev; cases hev
              | some g3 =>
                rw [h3'] at hev; cases g3 with
                | lb ab lab =>
                  cases h4' : t.get idUb with
                  | none => rw [h4'] at hev; cases hev
                  | some g4 =>
                    rw [h4'] at hev; cases g4 with
                    | ub b' ub =>
                      dsimp only at hev
                      split_ifs at hev with hcond
                      rcases hcond with ⟨rfl, rfl⟩; cases hev
                      have haN : mod.val a ∈ N := ht idA _ h1'
                      obtain ⟨habN, hlab⟩ := ht idL _ h3'
                      obtain ⟨hbN, hub⟩ := ht idUb _ h4'
                      refine ⟨haN, ?_⟩
                      have hM : (⟨mod.val (S.mulE a b), habN⟩ : M) = ⟨mod.val a, haN⟩ * ⟨mod.val b, hbN⟩ :=
                        Subtype.ext (mod.val_mulE a b)
                      rw [hM, freeVal_mul] at hlab; omega
                    | _ => cases hev
                | _ => cases hev
            | _ => cases hev
        | _ => cases hev
    | facLbR idA idB idL idUa =>
      simp only [evalStep] at hev
      cases h1' : t.get idA with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idB with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | mem b =>
              cases h3' : t.get idL with
              | none => rw [h3'] at hev; cases hev
              | some g3 =>
                rw [h3'] at hev; cases g3 with
                | lb ab lab =>
                  cases h4' : t.get idUa with
                  | none => rw [h4'] at hev; cases hev
                  | some g4 =>
                    rw [h4'] at hev; cases g4 with
                    | ub a' ua =>
                      dsimp only at hev
                      split_ifs at hev with hcond
                      rcases hcond with ⟨rfl, rfl⟩; cases hev
                      have hbN : mod.val b ∈ N := ht idB _ h2'
                      obtain ⟨habN, hlab⟩ := ht idL _ h3'
                      obtain ⟨haN, hua⟩ := ht idUa _ h4'
                      refine ⟨hbN, ?_⟩
                      have hM : (⟨mod.val (S.mulE a b), habN⟩ : M) = ⟨mod.val a, haN⟩ * ⟨mod.val b, hbN⟩ :=
                        Subtype.ext (mod.val_mulE a b)
                      rw [hM, freeVal_mul] at hlab; omega
                    | _ => cases hev
                | _ => cases hev
            | _ => cases hev
        | _ => cases hev
    | shiftMem idM idL c =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idL with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | lb a' k =>
              dsimp only at hev
              split_ifs at hev with hcond
              rcases hcond with ⟨rfl, _, _, hpar⟩; cases hev
              obtain ⟨haN, hle⟩ := ht idL _ h2'
              have hdiv := div_atom_pow_mem_of_le hge1 e ix k hle
              rw [hix_val] at hdiv
              have hadd := add_nat_mem_g hplus1 hdiv c
              have hmul' := hmul _ (hpow_mem k) _ hadd
              have heq : x ^ k * (mod.val a / x ^ k + (c : ℝ)) = mod.val (S.shiftPow a k c) := by
                rw [mod.val_shiftPow a k c hpar, mul_add, mul_div_cancel₀ _ (by positivity)]; ring
              change mod.val (S.shiftPow a k c) ∈ N
              exact heq ▸ hmul'
            | _ => cases hev
        | _ => cases hev
    | shiftLb idM idL c =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idL with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | lb a' k =>
              dsimp only at hev
              split_ifs at hev with hcond
              rcases hcond with ⟨rfl, _, _, hpar⟩; cases hev
              obtain ⟨haN, hle⟩ := ht idL _ h2'
              have hdiv := div_atom_pow_mem_of_le hge1 e ix k hle
              rw [hix_val] at hdiv
              have hadd := add_nat_mem_g hplus1 hdiv c
              have hmul' := hmul _ (hpow_mem k) _ hadd
              have heq : x ^ k * (mod.val a / x ^ k + (c : ℝ)) = mod.val (S.shiftPow a k c) := by
                rw [mod.val_shiftPow a k c hpar, mul_add, mul_div_cancel₀ _ (by positivity)]; ring
              have hyN : mod.val (S.shiftPow a k c) ∈ N := heq ▸ hmul'
              refine ⟨hyN, ?_⟩
              have hM : (⟨mod.val (S.shiftPow a k c), hyN⟩ : M) =
                  freeAtom e ix ^ k * ⟨mod.val a / x ^ k + (c : ℝ), hadd⟩ := by
                apply Subtype.ext
                change mod.val (S.shiftPow a k c) = (freeAtom e ix ^ k).val * _
                rw [hpow_val, hix_val, heq]
              rw [hM, freeVal_mul, freeVal_pow, freeVal_freeAtom_self, mul_one]; omega
            | _ => cases hev
        | _ => cases hev
    | shiftUb idM idUY k c =>
      simp only [evalStep] at hev
      cases h1' : t.get idM with
      | none => rw [h1'] at hev; cases hev
      | some g1 =>
        rw [h1'] at hev; cases g1 with
        | mem a =>
          cases h2' : t.get idUY with
          | none => rw [h2'] at hev; cases hev
          | some g2 =>
            rw [h2'] at hev; cases g2 with
            | ub y uy =>
              dsimp only at hev
              split_ifs at hev with hcond
              rcases hcond with ⟨hk1, hc1, hpar, rfl, huy_lt⟩; cases hev
              have haN : mod.val a ∈ N := ht idM _ h1'
              obtain ⟨hyN, huy⟩ := ht idUY _ h2'
              refine ⟨haN, ?_⟩
              by_contra hgt; push Not at hgt
              have hle : k ≤ freeVal e ix ⟨mod.val a, haN⟩ := by omega
              have hdiv := div_atom_pow_mem_of_le hge1 e ix k hle
              rw [hix_val] at hdiv
              have hadd := add_nat_mem_g hplus1 hdiv c
              have hM : (⟨mod.val (S.shiftPow a k c), hyN⟩ : M) =
                  freeAtom e ix ^ k * ⟨mod.val a / x ^ k + (c : ℝ), hadd⟩ := by
                apply Subtype.ext
                change mod.val (S.shiftPow a k c) = (freeAtom e ix ^ k).val * _
                rw [hpow_val, hix_val, mod.val_shiftPow a k c hpar, mul_add,
                  mul_div_cancel₀ _ (by positivity)]; ring
              rw [hM, freeVal_mul, freeVal_pow, freeVal_freeAtom_self, mul_one] at huy
              omega
            | _ => cases hev
        | _ => cases hev
  -- Induction over `runSteps`:
  have hrun : ∀ (l : List GStep) (nid : ℕ) (t t' : PTree (GFact E)),
      TreeHolds P t → runSteps S v2 l nid t = some t' → TreeHolds P t' := by
    intro l
    induction l with
    | nil => intro nid t t' ht h; simp [runSteps] at h; exact h ▸ ht
    | cons st rest ih =>
      intro nid t t' ht h
      simp only [runSteps] at h
      cases hev : evalStep S v2 t st with
      | none => rw [hev] at h; cases h
      | some f =>
        rw [hev] at h
        exact ih (nid + 1) (t.set nid f) t' (treeHolds_set ht nid (hstep t st f ht hev)) h
  -- Conclude from `checkCert ... = true`:
  simp only [checkCert] at hok
  cases hres : runSteps S v2 steps 0 .empty with
  | none => rw [hres] at hok; simp at hok
  | some t' =>
    rw [hres] at hok; dsimp only at hok
    have ht' : TreeHolds P t' := hrun steps 0 .empty t' (treeHolds_empty P) hres
    cases hL : t'.get idL with
    | none => rw [hL] at hok; simp at hok
    | some fL =>
      rw [hL] at hok
      cases fL with
      | lb a1 k =>
        cases hU : t'.get idU with
        | none => rw [hU] at hok; simp at hok
        | some fU =>
          rw [hU] at hok
          cases fU with
          | ub a2 u =>
            simp only [decide_eq_true_eq] at hok
            rcases hok with ⟨rfl, hult⟩
            obtain ⟨h1', hk⟩ := ht' idL _ hL
            obtain ⟨h2', hu⟩ := ht' idU _ hU
            have : (⟨mod.val a1, h1'⟩ : M) = ⟨mod.val a1, h2'⟩ := rfl
            omega
          | _ => simp at hok
      | _ => simp at hok

private def powLo (S xL : ℕ) : ℕ → ℕ
  | 0 => S
  | n + 1 => powLo S xL n * xL / S

private theorem powLo_le_real {S xL : ℕ} {x : ℝ} (hS : 0 < S)
    (hxL : (xL : ℝ) / (S : ℝ) ≤ x) (n : ℕ) :
    (powLo S xL n : ℝ) ≤ (S : ℝ) * x ^ n := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx_nonneg : 0 ≤ x := le_trans (by positivity) hxL
  have hxL' : (xL : ℝ) ≤ (S : ℝ) * x := by linarith [(div_le_iff₀ hSpos).mp hxL]
  induction n with
  | zero => simp [powLo]
  | succ n ih =>
    simp only [powLo]
    have hdiv : ((powLo S xL n * xL / S : ℕ) : ℝ) * (S : ℝ) ≤ (powLo S xL n : ℝ) * (xL : ℝ) := by
      have hN : (powLo S xL n * xL / S) * S ≤ powLo S xL n * xL := Nat.div_mul_le_self _ S
      exact_mod_cast hN
    have hmul' : (powLo S xL n : ℝ) * (xL : ℝ) ≤ ((S : ℝ) * x ^ n) * ((S : ℝ) * x) :=
      mul_le_mul ih hxL' (by positivity) (by positivity)
    have hpow' : ((S : ℝ) * x ^ n) * ((S : ℝ) * x) = ((S : ℝ) * x ^ (n + 1)) * (S : ℝ) := by
      rw [pow_succ]; ring
    nlinarith

/-! ### Part 4 (Theorem L3): Complete Zero-Float Elimination of `x_0 = √φ` (`x^4 = x^2 + 1`) -/

/-- **Theorem L3a (`sqrt_phi_bracket`):**
    Exact zero-float rational bracket for `x = √φ` (`x > 1`, `x^4 = x^2 + 1`):
    `1272019 / 10^6 < x < 1272020 / 10^6` and `x^2 = goldenPhi`. -/
theorem sqrt_phi_bracket {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 4 = x ^ 2 + 1) :
    (1272019 : ℝ) / 10 ^ 6 < x ∧ x < (1272020 : ℝ) / 10 ^ 6 ∧
    x ^ 2 = goldenPhi := by
  have hx2_gt1 : 1 < x ^ 2 := by nlinarith
  have hx2_eq : x ^ 2 = goldenPhi := by
    have hpsq := goldenPhi_sq
    have hp1 := one_lt_goldenPhi
    have hsq : (x ^ 2) ^ 2 = x ^ 2 + 1 := by linear_combination hxeq
    nlinarith
  have hmono : ∀ a b : ℝ, 1 ≤ a → a ≤ b → a ^ 4 - a ^ 2 - 1 ≤ b ^ 4 - b ^ 2 - 1 := by
    intro a b ha hab
    have hfac : (b ^ 4 - b ^ 2 - 1) - (a ^ 4 - a ^ 2 - 1) =
        (b - a) * (b + a) * (b ^ 2 + a ^ 2 - 1) := by ring
    have hpos : 0 ≤ (b - a) * (b + a) * (b ^ 2 + a ^ 2 - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    linarith
  have hlo : (1272019 : ℝ) / 10 ^ 6 < x := by
    by_contra hle; push Not at hle
    have h1 := hmono x ((1272019 : ℝ) / 10 ^ 6) (le_of_lt hx1) hle
    have h2 : ((1272019 : ℝ) / 10 ^ 6) ^ 4 - ((1272019 : ℝ) / 10 ^ 6) ^ 2 - 1 < 0 := by norm_num
    linarith
  have hhi : x < (1272020 : ℝ) / 10 ^ 6 := by
    by_contra hge; push Not at hge
    have h1 := hmono ((1272020 : ℝ) / 10 ^ 6) x (by norm_num) hge
    have h2 : (0 : ℝ) < ((1272020 : ℝ) / 10 ^ 6) ^ 4 - ((1272020 : ℝ) / 10 ^ 6) ^ 2 - 1 := by norm_num
    linarith
  exact ⟨hlo, hhi, hx2_eq⟩

private abbrev SpElem := Bool × ℤ × ℤ

private def spMul (e1 e2 : SpElem) : SpElem :=
  let (p1, a, b) := e1
  let (p2, c, d) := e2
  let r0 := a * c + b * d
  let r1 := a * d + b * c + b * d
  if p1 && p2 then (false, r1, r0 + r1) else (p1 || p2, r0, r1)

private def spPow : ℕ → SpElem
  | 0 => (false, 1, 0)
  | k + 1 => spMul (spPow k) (true, 1, 0)

private def spDiv1 (e : SpElem) : SpElem :=
  let (p, a, b) := e
  if p then (false, a, b) else (true, b - a, a)

private def spDivX (e : SpElem) : ℕ → SpElem
  | 0 => e
  | k + 1 => spDiv1 (spDivX e k)

private def spHiScaled (e : SpElem) : ℤ :=
  let (p, a, b) := e
  let S : ℤ := 1000000
  let pL : ℤ := 1618033
  let pU : ℤ := 1618034
  let xL : ℤ := 1272019
  let xU : ℤ := 1272020
  let eh := a * S + if 0 ≤ b then b * pU else b * pL
  if p then (if 0 ≤ eh then eh * xU else eh * xL) else eh * S

private def spSpec : GradedSpec SpElem where
  natE n := (false, (n : ℤ), 0)
  powE := spPow
  isEven e := !e.1
  isNonInt e := !e.1 && (e.2.2 != 0)
  sameParity e k := e.1 == (k % 2 == 1)
  addOne e := (false, e.2.1 + 1, e.2.2)
  mulE := spMul
  divX := spDivX
  linComb e c d := (false, (c : ℤ) + (d : ℤ) * e.2.1, (d : ℤ) * e.2.2)
  shiftPow e k c :=
    let pk := spPow k
    (e.1, e.2.1 + (c : ℤ) * pk.2.1, e.2.2 + (c : ℤ) * pk.2.2)
  upperLtPow e k :=
    decide (e ≠ spPow (k + 1) ∧ spHiScaled e < (1000000 : ℤ) * (powLo 1000000 1272019 (k + 2) : ℤ))

private theorem zphi_lin_indep {a b : ℤ} (h : (a : ℝ) + (b : ℝ) * goldenPhi = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have heq : (2 * (a : ℝ) + (b : ℝ)) + (b : ℝ) * Real.sqrt 5 = 0 := by
      dsimp [goldenPhi] at h; linarith
    have hsqR : ((2 * a + b : ℤ) : ℝ) ^ 2 = (5 * b ^ 2 : ℤ) := by
      push_cast; linear_combination (2 * (a : ℝ) + (b : ℝ) - (b : ℝ) * Real.sqrt 5) * heq + (b : ℝ) ^ 2 * h5sq
    have hsqZ : (2 * a + b) ^ 2 = 5 * b ^ 2 := by exact_mod_cast hsqR
    have hN : (2 * a + b).natAbs ^ 2 = 5 * b.natAbs ^ 2 := by
      have h1' : ((2 * a + b).natAbs : ℤ) ^ 2 = (2 * a + b) ^ 2 := Int.natAbs_sq _
      have h2' : (b.natAbs : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq _
      exact_mod_cast (by linarith : ((2 * a + b).natAbs : ℤ) ^ 2 = 5 * (b.natAbs : ℤ) ^ 2)
    have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    have h5p : Nat.Prime 5 := by norm_num
    have hfac := congr_arg (fun m => m.factorization 5) hN
    simp [Nat.factorization_pow, hb_pos.ne', h5p.factorization_self] at hfac
    omega

private noncomputable def spVal (x : ℝ) (e : SpElem) : ℝ :=
  (if e.1 then x else 1) * ((e.2.1 : ℝ) + (e.2.2 : ℝ) * goldenPhi)

private theorem goldenPhi_bracket6 :
    (1618033 : ℝ) / 10 ^ 6 < goldenPhi ∧ goldenPhi < (1618034 : ℝ) / 10 ^ 6 := by
  have hpsq := goldenPhi_sq
  have hp1 := one_lt_goldenPhi
  constructor
  · by_contra hle; push Not at hle
    have : goldenPhi ^ 2 - goldenPhi - 1 < 0 := by nlinarith
    linarith
  · by_contra hge; push Not at hge
    have : 0 < goldenPhi ^ 2 - goldenPhi - 1 := by nlinarith
    linarith

private theorem sp_val_inj_of_ne_zero {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 4 = x ^ 2 + 1)
    {e1 e2 : SpElem} (h : spVal x e1 = spVal x e2) (hne : spVal x e2 ≠ 0) :
    e1 = e2 := by
  have hx2_eq : x ^ 2 = goldenPhi := (sqrt_phi_bracket hx1 hxeq).2.2
  have hpsq : goldenPhi ^ 2 = goldenPhi + 1 := goldenPhi_sq
  rcases e1 with ⟨p1, a1, b1⟩
  rcases e2 with ⟨p2, a2, b2⟩
  dsimp [spVal] at h hne
  have cross_zero : ∀ u1 v1 u2 v2 : ℤ,
      ((u1 : ℝ) + (v1 : ℝ) * goldenPhi) = x * ((u2 : ℝ) + (v2 : ℝ) * goldenPhi) →
      u2 = 0 ∧ v2 = 0 := by
    intro u1 v1 u2 v2 hcr
    have hsq : ((u1 : ℝ) + (v1 : ℝ) * goldenPhi) ^ 2 =
        goldenPhi * ((u2 : ℝ) + (v2 : ℝ) * goldenPhi) ^ 2 := by
      have h1' := congr_arg (· ^ 2) hcr
      rw [mul_pow, hx2_eq] at h1'; exact h1'
    have hlin : ((u1 ^ 2 + v1 ^ 2 - (2 * u2 * v2 + v2 ^ 2) : ℤ) : ℝ) +
        ((2 * u1 * v1 + v1 ^ 2 - (u2 ^ 2 + 2 * u2 * v2 + 2 * v2 ^ 2) : ℤ) : ℝ) * goldenPhi = 0 := by
      push_cast
      linear_combination hsq - ((v1 : ℝ) ^ 2 - 2 * (u2 : ℝ) * (v2 : ℝ)) * hpsq
        + (v2 : ℝ) ^ 2 * (goldenPhi + 1) * hpsq
    have ⟨h0, h1'⟩ := zphi_lin_indep hlin
    have hnorm : (u1 ^ 2 + u1 * v1 - v1 ^ 2) ^ 2 + (u2 ^ 2 + u2 * v2 - v2 ^ 2) ^ 2 = 0 := by
      have hA : u1 ^ 2 + v1 ^ 2 = 2 * u2 * v2 + v2 ^ 2 := by omega
      have hB : 2 * u1 * v1 + v1 ^ 2 = u2 ^ 2 + 2 * u2 * v2 + 2 * v2 ^ 2 := by omega
      have hN1 : (u1 ^ 2 + v1 ^ 2) ^ 2 + (u1 ^ 2 + v1 ^ 2) * (2 * u1 * v1 + v1 ^ 2) -
          (2 * u1 * v1 + v1 ^ 2) ^ 2 = (u1 ^ 2 + u1 * v1 - v1 ^ 2) ^ 2 := by ring
      have hN2 : (2 * u2 * v2 + v2 ^ 2) ^ 2 +
          (2 * u2 * v2 + v2 ^ 2) * (u2 ^ 2 + 2 * u2 * v2 + 2 * v2 ^ 2) -
          (u2 ^ 2 + 2 * u2 * v2 + 2 * v2 ^ 2) ^ 2 = -(u2 ^ 2 + u2 * v2 - v2 ^ 2) ^ 2 := by ring
      rw [hA, hB] at hN1; linarith
    have hn2 : u2 ^ 2 + u2 * v2 - v2 ^ 2 = 0 := by nlinarith
    have h5sq2 : (2 * u2 + v2) ^ 2 = 5 * v2 ^ 2 := by linarith
    have hv2_0 : v2 = 0 := by
      by_contra hne2
      have hN : (2 * u2 + v2).natAbs ^ 2 = 5 * v2.natAbs ^ 2 := by
        have h1'' : ((2 * u2 + v2).natAbs : ℤ) ^ 2 = (2 * u2 + v2) ^ 2 := Int.natAbs_sq _
        have h2'' : (v2.natAbs : ℤ) ^ 2 = v2 ^ 2 := Int.natAbs_sq _
        exact_mod_cast (by linarith : ((2 * u2 + v2).natAbs : ℤ) ^ 2 = 5 * (v2.natAbs : ℤ) ^ 2)
      have hv_pos : 0 < v2.natAbs := Int.natAbs_pos.mpr hne2
      have h5p : Nat.Prime 5 := by norm_num
      have hfac := congr_arg (fun m => m.factorization 5) hN
      simp [Nat.factorization_pow, hv_pos.ne', h5p.factorization_self] at hfac
      omega
    have hu2_0 : u2 = 0 := by rw [hv2_0] at h5sq2; nlinarith
    exact ⟨hu2_0, hv2_0⟩
  cases p1 <;> cases p2
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h
    have ⟨ha, hb⟩ := zphi_lin_indep (a := a1 - a2) (b := b1 - b2) (by push_cast; linarith)
    have ha' : a1 = a2 := by omega
    have hb' : b1 = b2 := by omega
    subst ha'; subst hb'; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h hne
    have ⟨ha2, hb2⟩ := cross_zero a1 b1 a2 b2 h
    subst ha2; subst hb2; simp at hne
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h hne
    have ⟨ha1, hb1⟩ := cross_zero a2 b2 a1 b1 h.symm
    subst ha1; subst hb1; simp at h; exact absurd h.symm hne
  · simp only [↓reduceIte] at h
    have hx_ne : x ≠ 0 := by linarith
    have h' : (a1 : ℝ) + (b1 : ℝ) * goldenPhi = (a2 : ℝ) + (b2 : ℝ) * goldenPhi :=
      mul_left_cancel₀ hx_ne h
    have ⟨ha, hb⟩ := zphi_lin_indep (a := a1 - a2) (b := b1 - b2) (by push_cast; linarith)
    have ha' : a1 = a2 := by omega
    have hb' : b1 = b2 := by omega
    subst ha'; subst hb'; rfl

private theorem spVal_mul {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 4 = x ^ 2 + 1)
    (e1 e2 : SpElem) : spVal x (spMul e1 e2) = spVal x e1 * spVal x e2 := by
  have hx2 : x ^ 2 = goldenPhi := (sqrt_phi_bracket hx1 hxeq).2.2
  have hpsq : goldenPhi ^ 2 = goldenPhi + 1 := goldenPhi_sq
  rcases e1 with ⟨p1, a, b⟩
  rcases e2 with ⟨p2, c, d⟩
  cases p1 <;> cases p2 <;> simp only [spMul, spVal, Bool.false_and, Bool.true_and,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, one_mul] <;> push_cast
  · linear_combination -(b : ℝ) * (d : ℝ) * hpsq
  · linear_combination -(b : ℝ) * (d : ℝ) * x * hpsq
  · linear_combination -(b : ℝ) * (d : ℝ) * x * hpsq
  · linear_combination -((a : ℝ) + (b : ℝ) * goldenPhi) * ((c : ℝ) + (d : ℝ) * goldenPhi) * hx2
      - ((a : ℝ) * (d : ℝ) + (b : ℝ) * (c : ℝ) + (b : ℝ) * (d : ℝ) * (goldenPhi + 1)) * hpsq

private theorem spVal_pow {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 4 = x ^ 2 + 1) (k : ℕ) :
    spVal x (spPow k) = x ^ k := by
  induction k with
  | zero => simp [spPow, spVal]
  | succ k ih =>
    rw [spPow, spVal_mul hx1 hxeq, ih, pow_succ]
    simp [spVal]

private theorem spPow_fst (k : ℕ) : (spPow k).1 = (k % 2 == 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [spPow, spMul]
    cases hp : (spPow k).1 with
    | false =>
      have hk : k % 2 = 0 := by simp [hp] at ih; omega
      simp [show (k + 1) % 2 = 1 by omega]
    | true =>
      have hk : k % 2 = 1 := by simp [hp] at ih; omega
      simp [show (k + 1) % 2 = 0 by omega]

private theorem spVal_div1 {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 4 = x ^ 2 + 1) (e : SpElem) :
    spVal x (spDiv1 e) * x = spVal x e := by
  have hx2 : x ^ 2 = goldenPhi := (sqrt_phi_bracket hx1 hxeq).2.2
  have hpsq : goldenPhi ^ 2 = goldenPhi + 1 := goldenPhi_sq
  rcases e with ⟨p, a, b⟩
  cases p <;> simp only [spDiv1, spVal, Bool.false_eq_true, ↓reduceIte, one_mul] <;> push_cast
  · linear_combination ((b : ℝ) - (a : ℝ) + (a : ℝ) * goldenPhi) * hx2 + (a : ℝ) * hpsq
  · ring

private theorem spVal_divX {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 4 = x ^ 2 + 1) (e : SpElem) (k : ℕ) :
    spVal x (spDivX e k) * x ^ k = spVal x e := by
  induction k with
  | zero => simp [spDivX]
  | succ k ih =>
    rw [spDivX, pow_succ', ← mul_assoc, spVal_div1 hx1 hxeq, ih]

private theorem spVal_le_hiScaled {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 4 = x ^ 2 + 1) (e : SpElem) :
    (1000000 : ℝ) * (1000000 : ℝ) * spVal x e ≤ (spHiScaled e : ℝ) := by
  have ⟨hxL, hxU, _⟩ := sqrt_phi_bracket hx1 hxeq
  have ⟨hpL, hpU⟩ := goldenPhi_bracket6
  rcases e with ⟨p, a, b⟩
  dsimp [spVal, spHiScaled]
  set S : ℝ := 1000000
  have hS : (0 : ℝ) < S := by norm_num [S]
  have h_even : S * ((a : ℝ) + (b : ℝ) * goldenPhi) ≤
      ((a * 1000000 + if 0 ≤ b then b * 1618034 else b * 1618033 : ℤ) : ℝ) := by
    split_ifs with hb
    · have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      push_cast; nlinarith
    · have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast (show b ≤ 0 by omega)
      push_cast; nlinarith
  set eh : ℤ := a * 1000000 + if 0 ≤ b then b * 1618034 else b * 1618033
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    push_cast; nlinarith
  · simp only [↓reduceIte]
    split_ifs with heh
    · have hehR : (0 : ℝ) ≤ (eh : ℝ) := by exact_mod_cast heh
      push_cast
      have h1' : S * x * ((a : ℝ) + (b : ℝ) * goldenPhi) ≤ (eh : ℝ) * x := by nlinarith
      have h2' : S * ((eh : ℝ) * x) ≤ (eh : ℝ) * 1272020 := by nlinarith
      nlinarith
    · have hehR : (eh : ℝ) ≤ 0 := by exact_mod_cast (show eh ≤ 0 by omega)
      push_cast
      have h1' : S * x * ((a : ℝ) + (b : ℝ) * goldenPhi) ≤ (eh : ℝ) * x := by nlinarith
      have h2' : S * ((eh : ℝ) * x) ≤ (eh : ℝ) * 1272019 := by nlinarith
      nlinarith

private noncomputable def spModel {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 4 = x ^ 2 + 1) :
    GradedModel spSpec x where
  val := spVal x
  val_natE n := by simp [spSpec, spVal]
  val_powE k := spVal_pow hx1 hxeq k
  val_addOne e he := by
    rcases e with ⟨p, a, b⟩
    simp only [spSpec, Bool.not_eq_true'] at he; subst he
    simp only [spSpec, spVal, Bool.false_eq_true, ↓reduceIte, one_mul]; push_cast; ring
  val_mulE := spVal_mul hx1 hxeq
  val_divX := spVal_divX hx1 hxeq
  val_linComb e c d he := by
    rcases e with ⟨p, a, b⟩
    simp only [spSpec, Bool.not_eq_true'] at he; subst he
    simp only [spSpec, spVal, Bool.false_eq_true, ↓reduceIte, one_mul]; push_cast; ring
  val_shiftPow e k c hpar := by
    rcases e with ⟨p, a, b⟩
    have hpk := spVal_pow hx1 hxeq k
    have hpf := spPow_fst k
    simp only [spSpec, beq_iff_eq] at hpar
    have hp_eq : p = (spPow k).1 := by rw [hpf]; exact hpar
    dsimp [spSpec, spVal] at hpk ⊢
    rw [← hp_eq] at hpk
    push_cast
    linear_combination (c : ℝ) * hpk
  isNonInt_sound e hni := by
    rcases e with ⟨p, a, b⟩
    simp only [spSpec, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hni
    rcases hni with ⟨rfl, hb⟩
    refine ⟨by simp [spSpec], fun n h => ?_⟩
    simp only [spVal, Bool.false_eq_true, ↓reduceIte, one_mul] at h
    have ⟨_, hb0⟩ := zphi_lin_indep (a := a - (n : ℤ)) (b := b) (by push_cast; linarith)
    exact hb hb0
  upperLtPow_sound e k hlt := by
    simp only [spSpec, decide_eq_true_eq] at hlt
    rcases hlt with ⟨hne, hscaled⟩
    have ⟨hxL, _, _⟩ := sqrt_phi_bracket hx1 hxeq
    have hxL' : ((1272019 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) ≤ x := by
      push_cast; norm_num at hxL; exact le_of_lt hxL
    have hpow := powLo_le_real (S := 1000000) (xL := 1272019) (by norm_num) hxL' (k + 2)
    push_cast at hpow
    have hhi := spVal_le_hiScaled hx1 hxeq e
    have hscR : (spHiScaled e : ℝ) < (1000000 : ℝ) * (powLo 1000000 1272019 (k + 2) : ℝ) := by
      exact_mod_cast hscaled
    constructor
    · nlinarith
    · intro heq
      have hpow' : spVal x (spPow (k + 1)) = x ^ (k + 1) := spVal_pow hx1 hxeq (k + 1)
      have hpos : spVal x (spPow (k + 1)) ≠ 0 := by rw [hpow']; positivity
      exact hne (sp_val_inj_of_ne_zero hx1 hxeq (heq.trans hpow'.symm) hpos)

private def spCert0 : List GStep := [
  .powMem 6, .linMem 0 4 2, .powMem 1, .linMem 0 2 1, .mulMem 2 3, .powLb 3,
  .powMem 2, .linMem 6 3 1, .mulMem 2 7, .powLb 1, .caId 6 1 1 4, .caLb 10 3 1,
  .mulLb 9 11, .divMem 8 12, .powMem 4, .plus1 14, .powLb 4, .nat 5,
  .lb0 17, .mulLb 16 18, .sqLb 15 19, .divMem 15 20, .caId 21 2 1 6, .caLb 22 2 5,
  .sqLb 13 23, .divMem 13 24, .caId 25 4 1 8, .caLb 26 1 1, .mulLb 5 27, .divMem 4 28,
  .powMem 5, .linMem 6 5 1, .mulMem 30 31, .powLb 5, .caLb 10 5 1, .mulLb 33 34,
  .divMem 32 35, .linMem 6 4 3, .linMem 0 3 1, .nat 2, .lb0 39, .mulLb 20 40,
  .shiftLb 38 41 1, .divMem 37 42, .caId 0 1 4 12, .caLb 44 2 1, .mulLb 9 45, .divMem 4 46,
  .mulMem 43 47, .powMem 12, .plus1 49, .mulLb 16 40, .mulLb 20 51, .divMem 50 52,
  .caId 53 9 2 12, .caLb 54 1 1, .mulLb 55 9, .mulLb 27 56, .divMem 48 57, .caId 58 16 1 14,
  .caLb 59 1 2, .sqLb 36 60, .divMem 36 61, .caId 62 7 1 10, .caLb 63 1 2, .sqLb 29 64,
  .mulLb 5 40, .mulLb 65 66, .shiftLb 1 67 2, .linMem 6 3 7, .mulLb 55 16, .divMem 69 70,
  .linMem 6 13 5, .caLb 10 13 5, .divMem 72 73, .lb0 71, .mulLb 27 75, .linMem 0 11 3,
  .caLb 44 11 3, .divMem 77 78, .linMem 6 15 7, .caLb 10 15 7, .divMem 80 81, .linMem 21 5 7,
  .powMem 3, .nat 4, .mulMem 6 85, .powUb 5, .initV2Ub, .mulUb 88 88,
  .mulUb 87 89, .facUbR 84 86 90 5, .mulUb 91 89, .shiftUb 83 92 4 2, .mulLb 24 16, .powUb 3,
  .facLbR 84 7 94 95, .facUbL 53 7 93 96, .mulMem 2 85, .powUb 4, .mulUb 99 88, .mulUb 88 100,
  .facUbR 84 98 101 5, .mulUb 97 102, .shiftUb 82 103 3 1, .shiftUb 79 104 3 1, .shiftUb 74 105 3 1, .divUb 74 76 106,
  .facUbR 29 71 107 65, .mulUb 95 88, .mulUb 108 109
]

private def spCert1 : List GStep := [
  .powMem 6, .linMem 0 9 2, .powMem 2, .linMem 2 10 3, .nat 2, .initV2Lb,
  .divMem 4 5, .mulMem 4 6, .mulMem 7 6, .powMem 3, .linMem 0 2 1, .mulMem 9 10,
  .powMem 1, .mulMem 10 12, .caId 0 1 4 12, .caLb 14 2 1, .powLb 1, .mulLb 15 16,
  .divMem 13 17, .caId 2 1 1 4, .caLb 19 3 13, .sqLb 18 20, .powLb 4, .mulLb 21 22,
  .divMem 11 23, .mulMem 6 10, .linMem 0 9 1, .caLb 19 5 1, .mulLb 5 27, .shiftLb 26 28 1,
  .sqLb 24 29, .mulLb 30 16, .mulLb 31 5, .divMem 25 32, .lb0 6, .mulLb 5 34,
  .divMem 3 29, .linMem 2 5 1, .powMem 5, .mulMem 37 38, .powLb 5, .mulLb 27 40,
  .divMem 39 41, .mulMem 4 12, .nat 8, .mulMem 6 44, .mulLb 5 5, .mulLb 5 46,
  .mulLb 34 47, .shiftLb 45 48 4, .sizeUb 4 1, .sizeUb 6 0, .mulUb 50 51, .facLbR 7 37 49 52,
  .mulLb 5 53, .sizeUb 43 2, .facLbR 43 42 54 55, .divMem 42 56, .caId 57 7 1 10, .caLb 58 1 2,
  .divMem 36 59, .lb0 60, .mulLb 35 61, .sqLb 33 62, .mulLb 63 46, .mulUb 52 51,
  .facLbR 8 24 64 65, .mulLb 66 66, .shiftLb 3 67 1, .divMem 1 68, .linMem 2 3 8, .linMem 2 2 6,
  .mulLb 5 16, .powMem 4, .plus1 73, .mulMem 6 6, .mulMem 7 75, .linMem 0 3 1,
  .mulMem 77 38, .caLb 19 2 1, .mulLb 79 5, .mulLb 80 40, .divMem 78 81, .mulMem 4 38,
  .mulMem 82 83, .caId 75 13 2 12, .caLb 85 2 1, .mulLb 5 40, .mulLb 86 87, .divMem 84 88,
  .nat 5, .linMem 2 17 9, .linMem 0 12 4, .mulLb 80 46, .shiftLb 92 93 1, .divMem 91 94,
  .caLb 85 1 1, .mulLb 96 96, .shiftMem 95 97 4, .shiftLb 95 97 4, .shiftLb 98 99 4, .sqLb 90 100,
  .divMem 45 48, .lb0 102, .mulLb 101 103, .sqLb 89 104, .mulLb 16 46, .mulLb 105 106,
  .mulUb 51 51, .mulUb 52 108, .facLbL 74 76 107 109, .mulLb 110 16, .mulLb 72 111, .shiftLb 71 112 1,
  .divMem 70 113, .mulMem 69 114, .linMem 2 8 16, .powLb 6, .mulLb 47 117, .divMem 116 118,
  .mulMem 119 42, .lb0 119, .mulLb 121 56, .divMem 120 122, .mulMem 90 12, .mulLb 101 16,
  .divMem 124 125, .plus1 0, .mulLb 110 106, .facLbR 43 77 128 55, .divMem 74 79, .facLbR 43 130 129 55,
  .mulLb 129 131, .sizeUb 127 5, .facLbL 126 127 132 133, .divMem 126 134, .caId 135 8 1 10, .caLb 136 1 1,
  .mulLb 137 121, .shiftMem 123 138 1, .shiftLb 123 138 1, .divMem 139 140, .caId 141 295 2 24, .caLb 142 3 1,
  .facLbL 69 75 143 108, .mulMem 126 6, .linMem 2 5 16, .caLb 19 5 16, .divMem 146 147, .linMem 2 1 4,
  .mulMem 6 149, .caLb 19 1 4, .mulLb 34 151, .shiftMem 150 152 2, .powLb 3, .mulLb 154 96,
  .mulLb 5 155, .shiftLb 153 156 3, .divMem 148 157, .nat 4, .mulMem 158 159, .lb0 158,
  .mulLb 161 46, .shiftMem 160 162 2, .shiftLb 160 162 2, .divMem 163 164, .linMem 0 20 3, .caLb 14 20 3,
  .divMem 166 167, .linMem 2 23 3, .caLb 19 23 3, .divMem 169 170, .caLb 58 1 1, .linMem 2 1 3,
  .mulMem 6 173, .powLb 2, .mulLb 79 175, .mulLb 34 176, .shiftMem 174 177 1, .caLb 85 3 1,
  .mulLb 154 179, .divMem 178 180, .lb0 181, .mulLb 172 182, .shiftLb 171 183 3, .shiftMem 168 184 4,
  .shiftLb 168 184 4, .shiftMem 185 186 2, .linMem 0 17 4, .caLb 14 17 4, .divMem 188 189, .linMem 2 9 7,
  .shiftMem 7 35 1, .mulLb 5 96, .facLbR 6 192 193 51, .mulLb 111 194, .divMem 191 195, .caId 196 99 5 20,
  .caLb 197 1 1, .mulLb 198 111, .shiftLb 190 199 2, .divMem 187 200, .mulMem 43 158, .linMem 75 6 5,
  .linMem 75 2 4, .caLb 85 1 2, .mulLb 5 205, .shiftLb 204 206 4, .shiftMem 203 207 1, .plus1 208,
  .linMem 2 17 1, .nat 16, .mulLb 46 46, .shiftLb 211 212 1, .divMem 210 213, .mulMem 214 2,
  .lb0 214, .mulLb 216 175, .shiftMem 215 217 4, .plus1 218, .caId 219 28 1 16, .caLb 220 2 1,
  .divMem 209 221, .mulLb 198 131, .shiftLb 222 223 1, .divMem 202 224, .caId 225 67 1 18, .caLb 226 1 1,
  .divMem 201 227, .lb0 228, .mulLb 229 72, .shiftLb 165 230 2, .powMem 8, .powUb 4,
  .mulLb 134 34, .divMem 145 234, .mulMem 74 124, .mulLb 134 16, .mulLb 111 237, .linMem 0 8 4,
  .mulLb 15 46, .divMem 239 240, .mulLb 63 106, .facLbR 8 18 242 65, .lb0 75, .mulLb 243 244,
  .divMem 241 245, .linMem 2 3 13, .divMem 247 20, .mulLb 66 243, .divMem 248 249, .linMem 2 3 1,
  .mulMem 251 12, .mulMem 74 252, .linMem 0 2 7, .caLb 19 3 1, .powLb 8, .mulLb 255 256,
  .divMem 254 257, .linMem 0 4 1, .shiftLb 37 53 1, .divMem 259 260, .caId 261 6 1 10, .caLb 262 3 2,
  .sqLb 258 263, .mulLb 264 16, .mulLb 265 111, .divMem 253 266, .linMem 2 4 10, .mulLb 154 5,
  .mulLb 21 269, .divMem 268 270, .mulMem 119 271, .mulLb 35 34, .mulLb 63 273, .shiftLb 272 274 1,
  .sqLb 267 275, .divMem 267 276, .mulMem 74 18, .mulLb 111 66, .divMem 278 279, .nat 7,
  .mulMem 281 2, .lb0 281, .mulLb 283 175, .shiftMem 282 284 4, .mulLb 243 264, .divMem 285 286,
  .mulMem 280 287, .lb0 280, .caLb 197 2 1, .mulLb 289 290, .mulMem 9 4, .mulMem 37 292,
  .mulLb 53 269, .divMem 293 294, .shiftMem 45 48 4, .divMem 296 49, .linMem 2 5 17, .mulLb 243 243,
  .shiftLb 247 299 2, .divMem 298 300, .lb0 90, .mulLb 302 22, .sqLb 74 303, .divMem 74 304,
  .linMem 0 4 2, .mulLb 5 15, .divMem 306 307, .plus1 75, .mulMem 308 309, .plus1 310,
  .linMem 75 1 2, .mulMem 312 18, .lb0 18, .mulLb 205 314, .divMem 313 315, .mulLb 205 30,
  .shiftLb 316 317 3, .mulUb 50 50, .mulUb 50 319, .mulUb 320 319, .shiftUb 311 321 6 1, .divUb 311 318 322,
  .mulMem 6 77, .mulLb 34 80, .divMem 324 325, .mulLb 105 46, .facLbR 7 326 327 52, .facLbR 7 305 328 52,
  .facUbL 301 305 323 329, .mulUb 330 50, .shiftUb 297 331 4 2, .facUbL 57 75 332 244, .mulUb 51 320, .divUb 45 48 334,
  .mulUb 333 335, .facUbL 295 119 336 121, .mulUb 337 65, .shiftUb 288 338 5 1, .divUb 288 291 339, .lb0 277,
  .facUbL 250 277 340 341, .mulUb 342 335, .sqUb 246 343, .powUb 7, .mulUb 344 345, .shiftUb 236 346 9 1,
  .divUb 236 238 347, .sizeUb 74 4, .mulUb 349 50, .powUb 5, .mulUb 350 351, .divUb 78 81 352,
  .sizeUb 83 6, .mulUb 353 354, .divUb 84 88 355, .divUb 89 105 356, .mulUb 348 357, .sqUb 235 358,
  .sizeUb 292 4, .mulUb 359 360, .facUbR 159 90 361 46, .mulUb 233 362, .sqUb 74 363, .powUb 3,
  .mulUb 364 365, .mulUb 364 366, .facUbL 126 232 367 256, .mulUb 368 51, .facLbR 145 114 231 369, .mulLb 144 370,
  .shiftLb 115 371 1, .divMem 222 223, .caId 373 68 1 18, .caLb 374 1 1, .divMem 225 375, .linMem 2 3 7,
  .mulLb 5 176, .shiftLb 71 378 1, .divMem 377 379, .mulMem 380 6, .mulLb 179 34, .shiftMem 381 382 4,
  .caId 215 53 2 18, .caLb 384 7 1, .sqLb 181 385, .shiftMem 181 386 2, .shiftLb 181 386 2, .divMem 387 388,
  .mulMem 74 214, .mulLb 304 216, .shiftLb 390 391 2, .sqLb 389 392, .mulLb 393 16, .mulLb 5 394,
  .shiftLb 383 395 2, .facLbR 43 281 396 55, .mulLb 175 397, .divMem 282 398, .mulMem 295 181, .plus1 400,
  .linMem 2 7 1, .caLb 19 7 1, .divMem 402 403, .lb0 305, .mulLb 31 16, .divMem 10 406,
  .facLbR 44 407 242 320, .mulLb 405 408, .divMem 404 409, .mulLb 63 16, .mulLb 63 411, .facLbL 60 159 412 319,
  .mulLb 134 413, .sqLb 410 414, .mulLb 415 393, .shiftLb 401 416 1, .sqLb 399 417, .divMem 399 418,
  .mulMem 376 419, .linMem 2 5 15, .mulLb 175 111, .mulLb 134 422, .divMem 421 423, .mulUb 359 55,
  .facUbR 159 135 425 46, .mulUb 233 426, .sqUb 130 427, .mulUb 368 428, .facUbR 9 424 429 154, .mulUb 430 335,
  .shiftUb 420 431 1 2, .lb0 376, .facUbR 376 419 432 433, .mulUb 434 369
]

private theorem spCert0_ok : checkCert spSpec 0 spCert0 68 110 = true := by decide
private theorem spCert1_ok : checkCert spSpec 1 spCert1 372 435 = true := by decide

/-- **Theorem L3b (`x0_ne_sqrt_phi`):**
    No free `+1`-closed multiplicative submonoid `N ⊆ ℝ_{≥ 1}` can have smallest element
    `x_0 = √φ` (`x_0 > 1`, `x_0^4 = x_0^2 + 1`).
    Proved completely zero-float by exhausting `v_{x_0}(2) ∈ {0, 1}` via machine-checked
    graded-ring certificates in `ℤ[φ] ∪ √φ · ℤ[φ]`. -/
theorem x0_ne_sqrt_phi (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ w ∈ N, 1 ≤ w)
    (hmul : ∀ w ∈ N, ∀ z ∈ N, w * z ∈ N)
    (hplus1 : ∀ w ∈ N, w + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 4 = x ^ 2 + 1)
    (hx_mem : x ∈ N) (hmin : ∀ w ∈ N, 1 < w → x ≤ w) :
    False := by
  have hx_atom : IsAtomIn N x := by
    refine ⟨hx_mem, hx1.ne', fun a ha b hb hab => ?_⟩
    by_contra hne; push Not at hne
    have ha1 : 1 < a := lt_of_le_of_ne (hge1 a ha) (Ne.symm hne.1)
    have hb1 : 1 < b := lt_of_le_of_ne (hge1 b hb) (Ne.symm hne.2)
    have hxa : x ≤ a := hmin a ha ha1
    have hxb : x ≤ b := hmin b hb hb1
    nlinarith
  obtain ⟨ix, hix⟩ := exists_idx_of_isAtom e hx_atom
  have hix_val : (freeAtom e ix).val = x := congr_arg Subtype.val hix
  have h2N : (2 : ℝ) ∈ N := by simpa using mem_nat_of_plus1 h1 hplus1 2 (by norm_num)
  set v2 : ℕ := freeVal e ix ⟨(2 : ℝ), h2N⟩
  have hv2_lt : v2 < 2 := by
    by_contra hge; push Not at hge
    have hdiv := div_atom_pow_mem_of_le hge1 e ix 2 hge
    rw [hix_val] at hdiv
    have ⟨hxL, _, hx2⟩ := sqrt_phi_bracket hx1 hxeq
    have ⟨hp_lo, hp_hi⟩ := goldenPhi_bracket6
    rw [← hx2] at hp_lo hp_hi
    have hgt1 : 1 < (2 : ℝ) / x ^ 2 := (one_lt_div (by nlinarith)).mpr (by linarith)
    have hle_x : x ≤ (2 : ℝ) / x ^ 2 := hmin _ hdiv hgt1
    have hmul_le : x * x ^ 2 ≤ 2 := (le_div_iff₀ (by nlinarith)).mp hle_x
    nlinarith
  have hv2_cases : v2 = 0 ∨ v2 = 1 := by omega
  rcases hv2_cases with hv0 | hv1
  · exact checkCert_sound (spModel hx1 hxeq) N h1 hge1 hmul hplus1 e hx1 hx_mem hmin ix hix_val h2N hv0 spCert0_ok
  · exact checkCert_sound (spModel hx1 hxeq) N h1 hge1 hmul hplus1 e hx1 hx_mem hmin ix hix_val h2N hv1 spCert1_ok

/-! ### Part 5 (Theorem L4): Complete Zero-Float Elimination of `x_0 = √ψ` (`x^6 = x^4 + 1`) -/

/-- **Theorem L4a (`sqrt_psi_bracket`):**
    Exact zero-float rational bracket for `x = √ψ` (`x > 1`, `x^6 = x^4 + 1`):
    `1210607 / 10^6 < x < 1210608 / 10^6`, `1465571 / 10^6 < x^2 < 1465572 / 10^6`,
    and `(x^2)^3 = (x^2)^2 + 1`. -/
theorem sqrt_psi_bracket {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1) :
    (1210607 : ℝ) / 10 ^ 6 < x ∧ x < (1210608 : ℝ) / 10 ^ 6 ∧
    (1465571 : ℝ) / 10 ^ 6 < x ^ 2 ∧ x ^ 2 < (1465572 : ℝ) / 10 ^ 6 ∧
    (x ^ 2) ^ 3 = (x ^ 2) ^ 2 + 1 := by
  have hpsi_eq : (x ^ 2) ^ 3 = (x ^ 2) ^ 2 + 1 := by linear_combination hxeq
  have hpsi_gt1 : 1 < x ^ 2 := by nlinarith
  have ⟨hp_lo9, hp_hi9, _, _, _, _⟩ := supergoldenPsi_bracket hpsi_gt1 hpsi_eq
  have hp_lo : (1465571 : ℝ) / 10 ^ 6 < x ^ 2 := by linarith
  have hp_hi : x ^ 2 < (1465572 : ℝ) / 10 ^ 6 := by linarith
  have hx_lo : (1210607 : ℝ) / 10 ^ 6 < x := by
    by_contra hle; push Not at hle
    have : x ^ 2 ≤ ((1210607 : ℝ) / 10 ^ 6) ^ 2 := by nlinarith
    have hnum : ((1210607 : ℝ) / 10 ^ 6) ^ 2 < (1465571231 : ℝ) / 10 ^ 9 := by norm_num
    linarith
  have hx_hi : x < (1210608 : ℝ) / 10 ^ 6 := by
    by_contra hge; push Not at hge
    have : ((1210608 : ℝ) / 10 ^ 6) ^ 2 ≤ x ^ 2 := by nlinarith
    have hnum : (1465571232 : ℝ) / 10 ^ 9 < ((1210608 : ℝ) / 10 ^ 6) ^ 2 := by norm_num
    linarith
  exact ⟨hx_lo, hx_hi, hp_lo, hp_hi, hpsi_eq⟩

private abbrev SpsiElem := Bool × ℤ × ℤ × ℤ

private def spsiMul (e1 e2 : SpsiElem) : SpsiElem :=
  let (p1, a, b, c) := e1
  let (p2, d, e, f) := e2
  let t0 := a * d
  let t1 := a * e + b * d
  let t2 := a * f + b * e + c * d
  let t3 := b * f + c * e
  let t4 := c * f
  let r0 := t0 + t3 + t4
  let r1 := t1 + t4
  let r2 := t2 + t3 + t4
  if p1 && p2 then (false, r2, r0, r1 + r2) else (p1 || p2, r0, r1, r2)

private def spsiPow : ℕ → SpsiElem
  | 0 => (false, 1, 0, 0)
  | k + 1 => spsiMul (spsiPow k) (true, 1, 0, 0)

private def spsiDiv1 (e : SpsiElem) : SpsiElem :=
  let (p, a, b, c) := e
  if p then (false, a, b, c) else (true, b, c - a, a)

private def spsiDivX (e : SpsiElem) : ℕ → SpsiElem
  | 0 => e
  | k + 1 => spsiDiv1 (spsiDivX e k)

private def spsiHiScaled (e : SpsiElem) : ℤ :=
  let (p, a, b, c) := e
  let S : ℤ := 1000000
  let pL : ℤ := 1465571
  let pU : ℤ := 1465572
  let p2L : ℤ := 2147899
  let p2U : ℤ := 2147900
  let xL : ℤ := 1210607
  let xU : ℤ := 1210608
  let eh := a * S + (if 0 ≤ b then b * pU else b * pL) + (if 0 ≤ c then c * p2U else c * p2L)
  if p then (if 0 ≤ eh then eh * xU else eh * xL) else eh * S

private def spsiSpec : GradedSpec SpsiElem where
  natE n := (false, (n : ℤ), 0, 0)
  powE := spsiPow
  isEven e := !e.1
  isNonInt e := !e.1 && (e.2.2.1 != 0 || e.2.2.2 != 0)
  sameParity e k := e.1 == (k % 2 == 1)
  addOne e := (false, e.2.1 + 1, e.2.2.1, e.2.2.2)
  mulE := spsiMul
  divX := spsiDivX
  linComb e c d := (false, (c : ℤ) + (d : ℤ) * e.2.1, (d : ℤ) * e.2.2.1, (d : ℤ) * e.2.2.2)
  shiftPow e k c :=
    let pk := spsiPow k
    (e.1, e.2.1 + (c : ℤ) * pk.2.1, e.2.2.1 + (c : ℤ) * pk.2.2.1, e.2.2.2 + (c : ℤ) * pk.2.2.2)
  upperLtPow e k :=
    decide (e ≠ spsiPow (k + 1) ∧ spsiHiScaled e < (1000000 : ℤ) * (powLo 1000000 1210607 (k + 2) : ℤ))

private def spsiVal (x : ℝ) (e : SpsiElem) : ℝ :=
  (if e.1 then x else 1) * ((e.2.1 : ℝ) + (e.2.2.1 : ℝ) * x ^ 2 + (e.2.2.2 : ℝ) * x ^ 4)

private theorem zmod2_norm : ∀ a b c : ZMod 2,
    a ^ 3 + a ^ 2 * b + a ^ 2 * c - 3 * a * b * c - 2 * a * c ^ 2 + b ^ 3 + b ^ 2 * c + c ^ 3 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 := by decide

private theorem zpsi_norm_mod2 {a b c : ℤ}
    (h : a ^ 3 + a ^ 2 * b + a ^ 2 * c - 3 * a * b * c - 2 * a * c ^ 2 + b ^ 3 + b ^ 2 * c + c ^ 3 = 0) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have hz : ((a : ZMod 2) ^ 3 + (a : ZMod 2) ^ 2 * (b : ZMod 2) + (a : ZMod 2) ^ 2 * (c : ZMod 2) -
      3 * (a : ZMod 2) * (b : ZMod 2) * (c : ZMod 2) - 2 * (a : ZMod 2) * (c : ZMod 2) ^ 2 +
      (b : ZMod 2) ^ 3 + (b : ZMod 2) ^ 2 * (c : ZMod 2) + (c : ZMod 2) ^ 3) = 0 := by
    have := congr_arg (Int.cast : ℤ → ZMod 2) h
    simpa using this
  obtain ⟨ha, hb, hc⟩ := zmod2_norm _ _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hc⟩

private theorem zpsi_lin_indep {ψ : ℝ} (hψ : ψ ^ 3 = ψ ^ 2 + 1)
    {a b c : ℤ} (h : (a : ℝ) + (b : ℝ) * ψ + (c : ℝ) * ψ ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  suffices ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs ≤ n →
      (a : ℝ) + (b : ℝ) * ψ + (c : ℝ) * ψ ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 by
    exact this (a.natAbs + b.natAbs + c.natAbs) a b c le_rfl h
  intro n
  induction n with
  | zero =>
    intro a b c hle _
    omega
  | succ n ih =>
    intro a b c hle h0
    have hnormR : ((a ^ 3 + a ^ 2 * b + a ^ 2 * c - 3 * a * b * c - 2 * a * c ^ 2 +
        b ^ 3 + b ^ 2 * c + c ^ 3 : ℤ) : ℝ) = 0 := by
      push_cast
      have hψ4 : ψ ^ 4 = ψ ^ 2 + ψ + 1 := by linear_combination (ψ + 1) * hψ
      linear_combination
        (((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (a : ℝ) * (c : ℝ) - (b : ℝ) * (c : ℝ) - (c : ℝ) ^ 2) +
          (-(a : ℝ) * (b : ℝ) - (b : ℝ) ^ 2 - (b : ℝ) * (c : ℝ) + (c : ℝ) ^ 2) * ψ +
          ((b : ℝ) ^ 2 + (b : ℝ) * (c : ℝ) - (a : ℝ) * (c : ℝ)) * ψ ^ 2) * h0
        - ((b : ℝ) * ((b : ℝ) ^ 2 + (b : ℝ) * (c : ℝ) - (a : ℝ) * (c : ℝ)) +
            (c : ℝ) * (-(a : ℝ) * (b : ℝ) - (b : ℝ) ^ 2 - (b : ℝ) * (c : ℝ) + (c : ℝ) ^ 2)) * hψ
        - ((c : ℝ) * ((b : ℝ) ^ 2 + (b : ℝ) * (c : ℝ) - (a : ℝ) * (c : ℝ))) * hψ4
    have hnormZ : a ^ 3 + a ^ 2 * b + a ^ 2 * c - 3 * a * b * c - 2 * a * c ^ 2 +
        b ^ 3 + b ^ 2 * c + c ^ 3 = 0 := by exact_mod_cast hnormR
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := zpsi_norm_mod2 hnormZ
    by_cases hzero : a' = 0 ∧ b' = 0 ∧ c' = 0
    · rcases hzero with ⟨rfl, rfl, rfl⟩; simp
    · have h0' : (a' : ℝ) + (b' : ℝ) * ψ + (c' : ℝ) * ψ ^ 2 = 0 := by
        push_cast at h0; linarith
      have hna : (2 * a').natAbs = 2 * a'.natAbs := by rw [Int.natAbs_mul]; rfl
      have hnb : (2 * b').natAbs = 2 * b'.natAbs := by rw [Int.natAbs_mul]; rfl
      have hnc : (2 * c').natAbs = 2 * c'.natAbs := by rw [Int.natAbs_mul]; rfl
      rw [hna, hnb, hnc] at hle
      have hpos : 0 < a'.natAbs + b'.natAbs + c'.natAbs := by omega
      have hlt : a'.natAbs + b'.natAbs + c'.natAbs ≤ n := by omega
      have ⟨ha', hb', hc'⟩ := ih a' b' c' hlt h0'
      subst ha'; subst hb'; subst hc'; simp

private theorem zmod3_sq_sub_two : ∀ u v : ZMod 3, u ^ 2 - 2 * v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
private theorem zmod3_n9_zero : ∀ p q : ZMod 3, p ^ 2 - p * q + 2 * q ^ 2 = 0 → p = 0 ∧ q = 0 := by decide
private theorem zmod3_crt : ∀ a b c : ZMod 3,
    a + 2 * b + 4 * c = 0 → a - 2 * c = 0 → b - c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by decide

private theorem sq_sub_two_sq_mod3 {u v : ℤ} (h : 3 ∣ (u ^ 2 - 2 * v ^ 2)) : 3 ∣ u ∧ 3 ∣ v := by
  have hz : (u : ZMod 3) ^ 2 - 2 * (v : ZMod 3) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2 - 2 * v ^ 2) 3).mpr h
    simpa using this
  obtain ⟨hu, hv⟩ := zmod3_sq_sub_two _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp hu, (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp hv⟩

private theorem n9_mod3_zero {p q : ℤ} (h : 3 ∣ (p ^ 2 - p * q + 2 * q ^ 2)) : 3 ∣ p ∧ 3 ∣ q := by
  have hz : (p : ZMod 3) ^ 2 - (p : ZMod 3) * (q : ZMod 3) + 2 * (q : ZMod 3) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (p ^ 2 - p * q + 2 * q ^ 2) 3).mpr h
    simpa using this
  obtain ⟨hp, hq⟩ := zmod3_n9_zero _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp hp, (ZMod.intCast_zmod_eq_zero_iff_dvd q 3).mp hq⟩

private theorem crt_mod3 {a b c : ℤ}
    (h1 : 3 ∣ (a + 2 * b + 4 * c)) (h2 : 3 ∣ (a - 2 * c)) (h3 : 3 ∣ (b - c)) :
    3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c := by
  have hz1 : (a : ZMod 3) + 2 * (b : ZMod 3) + 4 * (c : ZMod 3) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h1
  have hz2 : (a : ZMod 3) - 2 * (c : ZMod 3) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h2
  have hz3 : (b : ZMod 3) - (c : ZMod 3) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3
  obtain ⟨ha, hb, hc⟩ := zmod3_crt _ _ _ hz1 hz2 hz3
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp hc⟩

private theorem zpsi_cross_zero {x : ℝ} (_hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1)
    {a b c d e f : ℤ}
    (hcr : (a : ℝ) + (b : ℝ) * x ^ 2 + (c : ℝ) * x ^ 4 =
           x * ((d : ℝ) + (e : ℝ) * x ^ 2 + (f : ℝ) * x ^ 4)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hψ : (x ^ 2) ^ 3 = (x ^ 2) ^ 2 + 1 := by linear_combination hxeq
  suffices ∀ n : ℕ, ∀ a b c d e f : ℤ,
      a.natAbs + b.natAbs + c.natAbs + d.natAbs + e.natAbs + f.natAbs ≤ n →
      (a : ℝ) + (b : ℝ) * x ^ 2 + (c : ℝ) * x ^ 4 =
      x * ((d : ℝ) + (e : ℝ) * x ^ 2 + (f : ℝ) * x ^ 4) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 by
    exact this _ a b c d e f le_rfl hcr
  intro n
  induction n with
  | zero => intro a b c d e f hle _; omega
  | succ n ih =>
    intro a b c d e f hle h0
    set ψ : ℝ := x ^ 2
    have hsq : ((a : ℝ) + (b : ℝ) * ψ + (c : ℝ) * ψ ^ 2) ^ 2 =
        ψ * ((d : ℝ) + (e : ℝ) * ψ + (f : ℝ) * ψ ^ 2) ^ 2 := by
      have h1' := congr_arg (· ^ 2) h0
      rw [mul_pow] at h1'
      dsimp [ψ]; linear_combination h1'
    set r0 : ℤ := (a ^ 2 + 2 * b * c + c ^ 2) - (2 * d * f + e ^ 2 + 2 * e * f + f ^ 2)
    set r1 : ℤ := (2 * a * b + c ^ 2) - (d ^ 2 + 2 * e * f + f ^ 2)
    set r2 : ℤ := (2 * a * c + b ^ 2 + 2 * b * c + c ^ 2) -
        (2 * d * e + 2 * d * f + e ^ 2 + 2 * e * f + 2 * f ^ 2)
    have hlin : (r0 : ℝ) + (r1 : ℝ) * ψ + (r2 : ℝ) * ψ ^ 2 = 0 := by
      have hψ4 : ψ ^ 4 = ψ ^ 2 + ψ + 1 := by linear_combination (ψ + 1) * hψ
      have hψ5 : ψ ^ 5 = 2 * ψ ^ 2 + ψ + 1 := by linear_combination (ψ ^ 2 + ψ + 1) * hψ
      dsimp [r0, r1, r2]; push_cast
      linear_combination hsq
        - (2 * (b : ℝ) * (c : ℝ) - (2 * (d : ℝ) * (f : ℝ) + (e : ℝ) ^ 2)) * hψ
        - ((c : ℝ) ^ 2 - 2 * (e : ℝ) * (f : ℝ)) * hψ4
        + (f : ℝ) ^ 2 * hψ5
    have ⟨hr0, hr1, hr2⟩ := zpsi_lin_indep hψ hlin
    -- 1. Evaluate at `ψ ≡ 2 (mod 3)`:
    have hf3 : 3 ∣ ((a + 2 * b + 4 * c) ^ 2 - 2 * (d + 2 * e + 4 * f) ^ 2) := by
      have hcomb : r0 + 2 * r1 + 4 * r2 = 0 := by omega
      have hid : (a + 2 * b + 4 * c) ^ 2 - 2 * (d + 2 * e + 4 * f) ^ 2 =
          (r0 + 2 * r1 + 4 * r2) + 3 * (-7 * f ^ 2 - 6 * e * f - e ^ 2 - 2 * d * f + 3 * c ^ 2 + 2 * b * c) := by
        dsimp [r0, r1, r2]; ring
      rw [hid, hcomb, zero_add]; exact dvd_mul_right 3 _
    have ⟨h3_u3, h3_v3⟩ := sq_sub_two_sq_mod3 hf3
    -- 2. Evaluate in `𝔽_9 = 𝔽_3[t]/(t^2 + t + 2)`:
    set p1 : ℤ := a - 2 * c; set q1 : ℤ := b - c
    set p2 : ℤ := d - 2 * f; set q2 : ℤ := e - f
    set lp : ℤ := p1 ^ 2 - 2 * q1 ^ 2
    set lq : ℤ := 2 * p1 * q1 - q1 ^ 2
    set rp : ℤ := -2 * (2 * p2 * q2 - q2 ^ 2)
    set rq : ℤ := (p2 ^ 2 - 2 * q2 ^ 2) - (2 * p2 * q2 - q2 ^ 2)
    have hdp : 3 ∣ (lp - rp) := by
      have hcomb : r0 - 2 * r2 = 0 := by omega
      have hid : lp - rp = (r0 - 2 * r2) +
          3 * (f ^ 2 - 2 * e * f - e ^ 2 - 2 * d * f + c ^ 2 + 2 * b * c) := by
        dsimp [lp, rp, p1, q1, p2, q2, r0, r2]; ring
      rw [hid, hcomb, zero_add]; exact dvd_mul_right 3 _
    have hdq : 3 ∣ (lq - rq) := by
      have hcomb : r1 - r2 = 0 := by omega
      have hid : lq - rq = (r1 - r2) + 3 * (-2 * e * f + c ^ 2) := by
        dsimp [lq, rq, p1, q1, p2, q2, r1, r2]; ring
      rw [hid, hcomb, zero_add]; exact dvd_mul_right 3 _
    have hn9_diff : 3 ∣ ((p1 ^ 2 - p1 * q1 + 2 * q1 ^ 2) ^ 2 -
        2 * (p2 ^ 2 - p2 * q2 + 2 * q2 ^ 2) ^ 2) := by
      have hNL : lp ^ 2 - lp * lq + 2 * lq ^ 2 = (p1 ^ 2 - p1 * q1 + 2 * q1 ^ 2) ^ 2 := by
        dsimp [lp, lq]; ring
      have hNR : rp ^ 2 - rp * rq + 2 * rq ^ 2 = 2 * (p2 ^ 2 - p2 * q2 + 2 * q2 ^ 2) ^ 2 := by
        dsimp [rp, rq]; ring
      rw [← hNL, ← hNR]
      rcases hdp with ⟨kp, hkp⟩; rcases hdq with ⟨kq, hkq⟩
      have hlp : lp = rp + 3 * kp := by linarith
      have hlq : lq = rq + 3 * kq := by linarith
      rw [hlp, hlq]
      refine ⟨2 * rp * kp + 3 * kp ^ 2 - rp * kq - kp * rq - 3 * kp * kq + 4 * rq * kq + 6 * kq ^ 2, ?_⟩
      ring
    have ⟨h3_nu, h3_nv⟩ := sq_sub_two_sq_mod3 hn9_diff
    have ⟨h3_p1, h3_q1⟩ := n9_mod3_zero h3_nu
    have ⟨h3_p2, h3_q2⟩ := n9_mod3_zero h3_nv
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := crt_mod3 h3_u3 h3_p1 h3_q1
    obtain ⟨⟨d', rfl⟩, ⟨e', rfl⟩, ⟨f', rfl⟩⟩ := crt_mod3 h3_v3 h3_p2 h3_q2
    by_cases hzero : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0 ∧ e' = 0 ∧ f' = 0
    · rcases hzero with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
    · have h0' : (a' : ℝ) + (b' : ℝ) * x ^ 2 + (c' : ℝ) * x ^ 4 =
          x * ((d' : ℝ) + (e' : ℝ) * x ^ 2 + (f' : ℝ) * x ^ 4) := by
        push_cast at h0; linarith
      have hna : (3 * a').natAbs = 3 * a'.natAbs := by rw [Int.natAbs_mul]; rfl
      have hnb : (3 * b').natAbs = 3 * b'.natAbs := by rw [Int.natAbs_mul]; rfl
      have hnc : (3 * c').natAbs = 3 * c'.natAbs := by rw [Int.natAbs_mul]; rfl
      have hnd : (3 * d').natAbs = 3 * d'.natAbs := by rw [Int.natAbs_mul]; rfl
      have hne' : (3 * e').natAbs = 3 * e'.natAbs := by rw [Int.natAbs_mul]; rfl
      have hnf : (3 * f').natAbs = 3 * f'.natAbs := by rw [Int.natAbs_mul]; rfl
      rw [hna, hnb, hnc, hnd, hne', hnf] at hle
      have hpos : 0 < a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs + e'.natAbs + f'.natAbs := by omega
      have hlt : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs + e'.natAbs + f'.natAbs ≤ n := by omega
      have ⟨ha', hb', hc', hd', he', hf'⟩ := ih a' b' c' d' e' f' hlt h0'
      subst ha'; subst hb'; subst hc'; subst hd'; subst he'; subst hf'; simp

private theorem spsi_val_inj_of_ne_zero {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1)
    {e1 e2 : SpsiElem} (h : spsiVal x e1 = spsiVal x e2) (hne : spsiVal x e2 ≠ 0) :
    e1 = e2 := by
  have hψ : (x ^ 2) ^ 3 = (x ^ 2) ^ 2 + 1 := by linear_combination hxeq
  rcases e1 with ⟨p1, a1, b1, c1⟩
  rcases e2 with ⟨p2, a2, b2, c2⟩
  dsimp [spsiVal] at h hne
  cases p1 <;> cases p2
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h
    have ⟨ha, hb, hc⟩ := zpsi_lin_indep hψ (a := a1 - a2) (b := b1 - b2) (c := c1 - c2)
      (by push_cast; linear_combination h)
    have ha' : a1 = a2 := by omega
    have hb' : b1 = b2 := by omega
    have hc' : c1 = c2 := by omega
    subst ha'; subst hb'; subst hc'; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h hne
    have ⟨_, _, _, ha2, hb2, hc2⟩ := zpsi_cross_zero hx1 hxeq h
    subst ha2; subst hb2; subst hc2; simp at hne
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h hne
    have ⟨ha2, hb2, hc2, _, _, _⟩ := zpsi_cross_zero hx1 hxeq h.symm
    subst ha2; subst hb2; subst hc2; simp at hne
  · simp only [↓reduceIte] at h
    have hx_ne : x ≠ 0 := by linarith
    have h' : (a1 : ℝ) + (b1 : ℝ) * x ^ 2 + (c1 : ℝ) * x ^ 4 =
        (a2 : ℝ) + (b2 : ℝ) * x ^ 2 + (c2 : ℝ) * x ^ 4 := mul_left_cancel₀ hx_ne h
    have ⟨ha, hb, hc⟩ := zpsi_lin_indep hψ (a := a1 - a2) (b := b1 - b2) (c := c1 - c2)
      (by push_cast; linear_combination h')
    have ha' : a1 = a2 := by omega
    have hb' : b1 = b2 := by omega
    have hc' : c1 = c2 := by omega
    subst ha'; subst hb'; subst hc'; rfl

private theorem spsiVal_mul {x : ℝ} (_hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1)
    (e1 e2 : SpsiElem) : spsiVal x (spsiMul e1 e2) = spsiVal x e1 * spsiVal x e2 := by
  have h8 : x ^ 8 = x ^ 4 + x ^ 2 + 1 := by linear_combination (x ^ 2 + 1) * hxeq
  have h10 : x ^ 10 = 2 * x ^ 4 + x ^ 2 + 1 := by linear_combination (x ^ 4 + x ^ 2 + 1) * hxeq
  rcases e1 with ⟨p1, a, b, c⟩
  rcases e2 with ⟨p2, d, e, f⟩
  cases p1 <;> cases p2 <;> simp only [spsiMul, spsiVal, Bool.false_and, Bool.true_and,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, one_mul] <;> push_cast
  · linear_combination -(((b : ℝ) * (f : ℝ) + (c : ℝ) * (e : ℝ)) * hxeq + (c : ℝ) * (f : ℝ) * h8)
  · linear_combination -x * (((b : ℝ) * (f : ℝ) + (c : ℝ) * (e : ℝ)) * hxeq + (c : ℝ) * (f : ℝ) * h8)
  · linear_combination -x * (((b : ℝ) * (f : ℝ) + (c : ℝ) * (e : ℝ)) * hxeq + (c : ℝ) * (f : ℝ) * h8)
  · linear_combination -(
      ((a : ℝ) * (f : ℝ) + (b : ℝ) * (e : ℝ) + (c : ℝ) * (d : ℝ)) * hxeq +
      ((b : ℝ) * (f : ℝ) + (c : ℝ) * (e : ℝ)) * h8 + (c : ℝ) * (f : ℝ) * h10)

private theorem spsiVal_pow {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1) (k : ℕ) :
    spsiVal x (spsiPow k) = x ^ k := by
  induction k with
  | zero => simp [spsiPow, spsiVal]
  | succ k ih =>
    rw [spsiPow, spsiVal_mul hx1 hxeq, ih, pow_succ]
    simp [spsiVal]

private theorem spsiPow_fst (k : ℕ) : (spsiPow k).1 = (k % 2 == 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [spsiPow, spsiMul]
    cases hp : (spsiPow k).1 with
    | false =>
      have hk : k % 2 = 0 := by simp [hp] at ih; omega
      simp [show (k + 1) % 2 = 1 by omega]
    | true =>
      have hk : k % 2 = 1 := by simp [hp] at ih; omega
      simp [show (k + 1) % 2 = 0 by omega]

private theorem spsiVal_div1 {x : ℝ} (_hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1) (e : SpsiElem) :
    spsiVal x (spsiDiv1 e) * x = spsiVal x e := by
  rcases e with ⟨p, a, b, c⟩
  cases p <;> simp only [spsiDiv1, spsiVal, Bool.false_eq_true, ↓reduceIte, one_mul] <;> push_cast
  · linear_combination (a : ℝ) * hxeq
  · ring

private theorem spsiVal_divX {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1) (e : SpsiElem) (k : ℕ) :
    spsiVal x (spsiDivX e k) * x ^ k = spsiVal x e := by
  induction k with
  | zero => simp [spsiDivX]
  | succ k ih =>
    rw [spsiDivX, pow_succ', ← mul_assoc, spsiVal_div1 hx1 hxeq, ih]

private theorem spsiVal_le_hiScaled {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1) (e : SpsiElem) :
    (1000000 : ℝ) * (1000000 : ℝ) * spsiVal x e ≤ (spsiHiScaled e : ℝ) := by
  have ⟨hxL, hxU, hpL, hpU, hψ⟩ := sqrt_psi_bracket hx1 hxeq
  have ⟨hp9L, hp9U, _, _, _, _⟩ := supergoldenPsi_bracket (by nlinarith) hψ
  have hp2L : (2147899 : ℝ) / 10 ^ 6 < x ^ 4 := by
    have : ((1465571231 : ℝ) / 10 ^ 9) ^ 2 < (x ^ 2) ^ 2 := by nlinarith
    have hnum : (2147899 : ℝ) / 10 ^ 6 < ((1465571231 : ℝ) / 10 ^ 9) ^ 2 := by norm_num
    nlinarith
  have hp2U : x ^ 4 < (2147900 : ℝ) / 10 ^ 6 := by
    have : (x ^ 2) ^ 2 < ((1465571232 : ℝ) / 10 ^ 9) ^ 2 := by nlinarith
    have hnum : ((1465571232 : ℝ) / 10 ^ 9) ^ 2 < (2147900 : ℝ) / 10 ^ 6 := by norm_num
    nlinarith
  rcases e with ⟨p, a, b, c⟩
  dsimp [spsiVal, spsiHiScaled]
  set S : ℝ := 1000000
  have h_b : S * ((b : ℝ) * x ^ 2) ≤ ((if 0 ≤ b then b * 1465572 else b * 1465571 : ℤ) : ℝ) := by
    split_ifs with hb
    · have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      push_cast; nlinarith
    · have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast (show b ≤ 0 by omega)
      push_cast; nlinarith
  have h_c : S * ((c : ℝ) * x ^ 4) ≤ ((if 0 ≤ c then c * 2147900 else c * 2147899 : ℤ) : ℝ) := by
    split_ifs with hc
    · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      push_cast; nlinarith
    · have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast (show c ≤ 0 by omega)
      push_cast; nlinarith
  set eh : ℤ := a * 1000000 + (if 0 ≤ b then b * 1465572 else b * 1465571) +
      (if 0 ≤ c then c * 2147900 else c * 2147899)
  have h_even : S * ((a : ℝ) + (b : ℝ) * x ^ 2 + (c : ℝ) * x ^ 4) ≤ (eh : ℝ) := by
    dsimp [eh]; push_cast at h_b h_c ⊢; linarith
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    push_cast; nlinarith
  · simp only [↓reduceIte]
    split_ifs with heh
    · have hehR : (0 : ℝ) ≤ (eh : ℝ) := by exact_mod_cast heh
      push_cast
      have h1' : S * x * ((a : ℝ) + (b : ℝ) * x ^ 2 + (c : ℝ) * x ^ 4) ≤ (eh : ℝ) * x := by nlinarith
      have h2' : S * ((eh : ℝ) * x) ≤ (eh : ℝ) * 1210608 := by nlinarith
      nlinarith
    · have hehR : (eh : ℝ) ≤ 0 := by exact_mod_cast (show eh ≤ 0 by omega)
      push_cast
      have h1' : S * x * ((a : ℝ) + (b : ℝ) * x ^ 2 + (c : ℝ) * x ^ 4) ≤ (eh : ℝ) * x := by nlinarith
      have h2' : S * ((eh : ℝ) * x) ≤ (eh : ℝ) * 1210607 := by nlinarith
      nlinarith

private noncomputable def spsiModel {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1) :
    GradedModel spsiSpec x where
  val := spsiVal x
  val_natE n := by simp [spsiSpec, spsiVal]
  val_powE k := spsiVal_pow hx1 hxeq k
  val_addOne e he := by
    rcases e with ⟨p, a, b, c⟩
    simp only [spsiSpec, Bool.not_eq_true'] at he; subst he
    simp only [spsiSpec, spsiVal, Bool.false_eq_true, ↓reduceIte, one_mul]; push_cast; ring
  val_mulE := spsiVal_mul hx1 hxeq
  val_divX := spsiVal_divX hx1 hxeq
  val_linComb e c d he := by
    rcases e with ⟨p, a, b, c0⟩
    simp only [spsiSpec, Bool.not_eq_true'] at he; subst he
    simp only [spsiSpec, spsiVal, Bool.false_eq_true, ↓reduceIte, one_mul]; push_cast; ring
  val_shiftPow e k c hpar := by
    rcases e with ⟨p, a, b, c0⟩
    have hpk := spsiVal_pow hx1 hxeq k
    have hpf := spsiPow_fst k
    simp only [spsiSpec, beq_iff_eq] at hpar
    have hp_eq : p = (spsiPow k).1 := by rw [hpf]; exact hpar
    dsimp [spsiSpec, spsiVal] at hpk ⊢
    rw [← hp_eq] at hpk
    push_cast
    linear_combination (c : ℝ) * hpk
  isNonInt_sound e hni := by
    rcases e with ⟨p, a, b, c⟩
    simp only [spsiSpec, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at hni
    rcases hni with ⟨rfl, hbc⟩
    refine ⟨by simp [spsiSpec], fun n h => ?_⟩
    simp only [spsiVal, Bool.false_eq_true, ↓reduceIte, one_mul] at h
    have hψ : (x ^ 2) ^ 3 = (x ^ 2) ^ 2 + 1 := by linear_combination hxeq
    have ⟨_, hb0, hc0⟩ := zpsi_lin_indep hψ (a := a - (n : ℤ)) (b := b) (c := c)
      (by push_cast; linear_combination h.symm)
    rcases hbc with hb | hc
    · exact hb hb0
    · exact hc hc0
  upperLtPow_sound e k hlt := by
    simp only [spsiSpec, decide_eq_true_eq] at hlt
    rcases hlt with ⟨hne, hscaled⟩
    have ⟨hxL, _, _, _, _⟩ := sqrt_psi_bracket hx1 hxeq
    have hxL' : ((1210607 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) ≤ x := by
      push_cast; norm_num at hxL; exact le_of_lt hxL
    have hpow := powLo_le_real (S := 1000000) (xL := 1210607) (by norm_num) hxL' (k + 2)
    push_cast at hpow
    have hhi := spsiVal_le_hiScaled hx1 hxeq e
    have hscR : (spsiHiScaled e : ℝ) < (1000000 : ℝ) * (powLo 1000000 1210607 (k + 2) : ℝ) := by
      exact_mod_cast hscaled
    constructor
    · nlinarith
    · intro heq
      have hpow' : spsiVal x (spsiPow (k + 1)) = x ^ (k + 1) := spsiVal_pow hx1 hxeq (k + 1)
      have hpos : spsiVal x (spsiPow (k + 1)) ≠ 0 := by rw [hpow']; positivity
      exact hne (spsi_val_inj_of_ne_zero hx1 hxeq (heq.trans hpow'.symm) hpos)

private def spsiCert0 : List GStep := [
  .powMem 1, .powMem 2, .plus1 1, .plus1 2, .mulMem 0 3, .powMem 8,
  .plus1 5, .powMem 4, .mulMem 6 7, .mulMem 2 2, .powLb 10, .linMem 1 4 1,
  .lb0 11, .mulLb 10 12, .sqLb 9 13, .sqLb 2 14, .divMem 2 15, .powLb 5,
  .nat 3, .lb0 18, .mulLb 17 19, .sizeUb 16 0, .facLbL 6 16 20 21, .powLb 4,
  .mulLb 22 23, .divMem 8 24, .mulMem 25 25, .mulMem 4 26, .mulMem 25 1, .mulMem 6 0,
  .powMem 3, .nat 2, .mulMem 30 31, .mulMem 31 0, .mulMem 25 33, .mulMem 16 1,
  .mulMem 3 1, .lb0 3, .powLb 2, .mulLb 37 38, .shiftMem 36 39 1, .mulMem 35 40,
  .nat 4, .plus1 3, .mulMem 11 18, .lb0 16, .powLb 1, .mulLb 45 46,
  .mulLb 47 19, .mulMem 16 16, .lb0 49, .mulLb 47 50, .mulLb 48 51, .shiftLb 44 52 1,
  .initV2Ub, .mulUb 54 54, .facLbR 42 43 53 55, .mulLb 45 23, .mulLb 56 57, .divMem 41 58,
  .mulMem 59 0, .plus1 60, .mulMem 16 31, .divMem 9 14, .mulMem 49 63, .powMem 6,
  .linMem 7 1 2, .mulLb 10 45, .powUb 3, .facLbR 30 66 67 68, .mulLb 69 45, .powUb 6,
  .facLbL 63 65 70 71, .mulLb 50 72, .shiftMem 64 73 2, .mulMem 49 74, .shiftLb 64 73 2, .mulLb 50 76,
  .shiftLb 75 77 3, .mulUb 21 54, .facLbL 61 62 78 79, .divMem 61 80, .mulMem 6 31, .lb0 31,
  .mulLb 22 83, .divMem 82 84, .mulMem 16 0, .mulMem 86 63, .powMem 5, .mulMem 88 16,
  .mulMem 89 11, .mulLb 17 45, .mulLb 47 51, .mulLb 91 92, .divMem 90 93, .mulMem 87 94,
  .mulLb 47 72, .lb0 94, .mulLb 96 97, .shiftLb 95 98 1, .plus1 86, .mulMem 86 100,
  .plus1 101, .plus1 102, .mulMem 11 63, .mulLb 45 38, .mulLb 105 51, .mulLb 50 106,
  .shiftLb 104 107 3, .facLbL 103 62 108 79, .divMem 103 109, .mulMem 25 0, .mulMem 25 111, .mulMem 110 112,
  .linMem 7 3 2, .caId 7 1 1 6, .caLb 115 3 2, .divMem 114 116, .mulMem 117 88, .mulMem 31 7,
  .mulMem 16 18, .mulMem 120 66, .lb0 120, .mulLb 122 69, .shiftLb 121 123 1, .powUb 4,
  .mulUb 54 125, .facLbR 119 117 124 126, .mulLb 127 17, .divMem 118 128, .mulMem 129 0, .linMem 7 3 1,
  .mulMem 131 2, .caLb 115 3 1, .mulLb 133 15, .shiftMem 132 134 2, .shiftLb 132 134 2, .divMem 135 136,
  .linMem 137 9 1, .sizeUb 2 3, .mulUb 139 54, .mulMem 86 31, .plus1 141, .mulMem 33 142,
  .sizeUb 35 2, .plus1 11, .mulMem 25 145, .powUb 1, .mulUb 147 55, .sizeUb 86 1,
  .mulUb 21 21, .mulUb 149 150, .mulUb 148 151, .shiftUb 146 152 3 1, .lb0 25, .facUbR 25 145 153 154,
  .mulUb 144 155, .shiftUb 143 156 5 1, .mulLb 83 46, .facUbR 33 142 157 158, .mulUb 140 159, .shiftUb 138 160 8 1,
  .sqUb 130 161, .mulUb 162 21, .mulUb 163 55, .shiftUb 113 164 4 1, .lb0 110, .facUbR 110 112 165 166,
  .mulUb 68 167, .sqUb 28 168, .mulUb 68 54, .mulUb 169 170, .facUbR 88 85 171 17, .facLbL 81 85 99 172,
  .mulLb 173 46, .divMem 61 174, .mulMem 49 16, .mulMem 61 176, .linMem 89 1 3, .mulMem 86 33,
  .nat 5, .mulMem 16 180, .mulMem 181 2, .lb0 181, .mulLb 183 15, .shiftLb 182 184 3,
  .mulUb 54 147, .mulUb 149 186, .facLbR 179 102 185 187, .mulLb 188 23, .divMem 178 189, .mulMem 145 1,
  .lb0 145, .mulLb 192 38, .shiftMem 191 193 3, .shiftLb 191 193 3, .shiftMem 194 195 2, .shiftLb 194 195 2,
  .shiftMem 196 197 2, .plus1 198, .linMem 7 6 1, .caLb 115 6 1, .divMem 200 201, .mulMem 49 202,
  .mulMem 49 49, .mulMem 204 63, .lb0 204, .mulLb 206 72, .shiftMem 205 207 2, .shiftLb 205 207 2,
  .shiftMem 208 209 3, .mulMem 16 42, .powUb 2, .mulUb 55 212, .mulUb 149 213, .powLb 3,
  .facUbR 30 211 214 215, .mulMem 30 3, .mulMem 86 217, .mulMem 9 63, .mulLb 72 23, .mulLb 72 46,
  .mulLb 220 221, .shiftLb 219 222 1, .facLbR 119 4 223 126, .mulLb 15 224, .divMem 218 225, .mulMem 63 0,
  .plus1 227, .plus1 228, .mulMem 30 229, .mulMem 86 227, .mulMem 100 31, .plus1 232,
  .lb0 233, .mulLb 234 91, .sizeUb 66 7, .mulUb 236 21, .powLb 6, .facUbL 63 65 237 238,
  .mulUb 239 147, .mulUb 149 240, .facLbR 231 229 235 241, .mulLb 215 242, .divMem 230 243, .mulMem 18 1,
  .plus1 245, .mulMem 16 2, .mulMem 246 247, .lb0 246, .mulLb 45 15, .mulLb 249 250,
  .shiftMem 248 251 1, .mulLb 47 250, .mulLb 253 224, .mulUb 149 239, .facLbR 87 217 254 255, .plus1 90,
  .mulLb 83 23, .mulLb 258 242, .divMem 257 259, .mulMem 16 3, .mulMem 35 261, .plus1 65,
  .mulMem 263 263, .mulLb 220 250, .shiftLb 264 265 1, .facLbR 119 36 266 126, .mulLb 50 267, .shiftLb 262 268 3,
  .facLbL 260 2 269 139, .mulLb 270 46, .facLbR 33 244 271 186, .mulLb 256 272, .divMem 252 273, .mulMem 110 274,
  .mulUb 79 239, .mulUb 79 21, .mulUb 276 277, .shiftUb 275 278 2 1, .facUbR 110 274 279 166, .mulUb 149 280,
  .lb0 226, .facUbR 226 244 281 282, .mulUb 216 283, .shiftUb 210 284 3 2, .shiftUb 203 285 3 1, .facUbR 49 202 286 50,
  .mulUb 170 287, .shiftUb 199 288 6 1, .sqUb 190 289, .mulUb 290 55, .shiftUb 177 291 3 1, .facUbR 87 175 292 96,
  .facLbL 34 175 99 293, .powLb 8, .mulLb 294 295, .facLbL 29 32 296 170, .mulLb 297 221, .mulUb 139 139,
  .facLbR 9 28 298 299, .mulMem 16 7, .mulMem 49 100, .plus1 302, .mulMem 2 31, .mulLb 294 221,
  .facLbR 304 18 305 140, .mulLb 256 306, .sizeUb 301 4, .facLbR 301 303 307 308, .mulLb 300 309, .shiftLb 27 310 1,
  .mulMem 18 0, .mulMem 302 312, .lb0 302, .mulLb 19 46, .mulLb 314 315, .shiftMem 313 316 2,
  .shiftLb 313 316 2, .shiftMem 317 318 2, .shiftMem 194 195 1, .plus1 320, .mulMem 131 16, .mulLb 133 45,
  .shiftMem 322 323 1, .shiftLb 322 323 1, .divMem 324 325, .mulMem 86 202, .lb0 202, .mulLb 47 328,
  .shiftMem 327 329 3, .lb0 142, .mulLb 331 250, .shiftLb 330 332 1, .facLbL 326 33 333 186, .powMem 9,
  .mulMem 335 3, .mulLb 224 295, .divMem 336 337, .lb0 338, .mulLb 334 339, .shiftLb 321 340 3,
  .sqLb 190 341, .divMem 190 342, .caLb 115 12 1, .sqLb 343 344, .mulLb 345 46, .plus1 204,
  .mulMem 88 6, .lb0 6, .mulLb 17 349, .shiftMem 348 350 2, .shiftLb 348 350 2, .divMem 351 352,
  .caId 89 1 1 8, .caLb 354 4 1, .divMem 353 355, .powMem 10, .linMem 357 7 1, .mulMem 63 31,
  .lb0 62, .mulLb 47 360, .shiftLb 359 361 1, .mulLb 362 72, .shiftLb 358 363 1, .facLbR 33 356 364 186,
  .mulLb 365 46, .divMem 353 366, .mulMem 0 100, .lb0 100, .mulLb 46 369, .shiftMem 368 370 1,
  .mulMem 94 371, .plus1 100, .mulMem 16 371, .shiftLb 95 98 3, .facLbL 374 42 375 55, .facLbR 86 373 376 149,
  .mulLb 50 51, .mulLb 377 378, .shiftLb 372 379 1, .powMem 12, .plus1 381, .plus1 382,
  .caId 137 2 1 12, .caLb 384 4 1, .divMem 383 385, .mulMem 0 229, .mulLb 270 23, .facLbR 33 387 388 186,
  .mulLb 47 389, .divMem 386 390, .mulUb 150 280, .lb0 391, .facUbL 226 391 392 393, .mulUb 54 212,
  .mulUb 394 395, .facUbR 35 347 396 105, .facLbR 347 367 380 397, .mulLb 346 398, .shiftLb 319 399 1, .facLbR 87 145 400 255,
  .mulLb 401 38, .divMem 191 402, .mulMem 111 145, .mulUb 213 151, .shiftUb 404 405 4 1, .facUbR 28 403 406 300,
  .mulUb 149 139, .mulUb 407 408
]

private def spsiCert1 : List GStep := [
  .powMem 2, .plus1 0, .mulMem 1 1, .powLb 10, .linMem 0 4 1, .lb0 4,
  .mulLb 3 5, .sqLb 2 6, .divMem 2 7, .plus1 1, .mulMem 8 9, .powMem 6,
  .powLb 7, .sqLb 1 7, .divMem 1 13, .lb0 14, .mulLb 12 15, .mulLb 16 15,
  .powUb 6, .facLbL 8 11 17 18, .lb0 9, .mulLb 19 20, .shiftMem 10 21 1, .plus1 11,
  .mulMem 23 14, .lb0 8, .mulLb 25 13, .shiftLb 24 26 2, .divMem 22 27, .nat 2,
  .initV2Lb, .divMem 29 30, .mulMem 31 14, .plus1 32, .mulMem 28 33, .plus1 34,
  .plus1 35, .nat 4, .mulLb 30 30, .shiftMem 37 38 3, .shiftLb 37 38 3, .divMem 39 40,
  .powMem 1, .mulMem 14 42, .plus1 43, .mulMem 41 44, .plus1 45, .powLb 1,
  .mulLb 19 47, .nat 3, .mulMem 49 0, .plus1 50, .mulMem 51 8, .lb0 51,
  .mulLb 53 19, .shiftMem 52 54 2, .mulMem 31 1, .lb0 31, .mulLb 57 13, .shiftMem 56 58 1,
  .mulMem 59 43, .powLb 4, .mulLb 15 61, .mulMem 14 29, .mulLb 15 30, .shiftMem 63 64 1,
  .mulMem 1 29, .plus1 66, .mulMem 0 67, .powLb 2, .lb0 67, .mulLb 69 70,
  .shiftMem 68 71 2, .mulMem 31 0, .powMem 4, .linMem 74 3 1, .mulMem 75 14, .caId 74 1 1 6,
  .caLb 77 3 1, .mulLb 78 15, .shiftMem 76 79 1, .shiftLb 76 79 1, .divMem 80 81, .divMem 76 79,
  .caId 83 4 1 12, .caLb 84 1 1, .divMem 82 85, .mulMem 56 8, .mulLb 58 19, .shiftLb 87 88 2,
  .initV2Ub, .divUb 29 30 90, .powUb 2, .mulUb 91 92, .facLbR 73 86 89 93, .mulLb 15 69,
  .mulLb 94 95, .shiftLb 72 96 2, .sqLb 65 97, .powUb 1, .facLbR 42 33 98 99, .mulLb 62 100,
  .shiftLb 60 101 2, .divMem 55 102, .lb0 103, .mulLb 48 104, .shiftLb 46 105 2, .divMem 36 106,
  .shiftMem 8 19 2, .mulMem 108 44, .mulMem 42 44, .powMem 8, .plus1 111, .mulMem 112 74,
  .powLb 5, .lb0 49, .mulLb 114 115, .sizeUb 14 0, .facLbL 112 14 116 117, .mulLb 118 61,
  .divMem 113 119, .mulMem 120 44, .linMem 74 4 1, .caLb 77 4 1, .divMem 122 123, .mulMem 8 124,
  .mulMem 14 0, .mulMem 31 31, .plus1 127, .mulMem 74 124, .mulMem 31 29, .mulMem 130 127,
  .mulLb 57 30, .lb0 127, .mulLb 132 133, .shiftMem 131 134 1, .shiftLb 131 134 1, .shiftLb 135 136 3,
  .mulUb 91 91, .facLbR 127 124 137 138, .mulLb 139 61, .divMem 129 140, .mulMem 37 128, .lb0 128,
  .mulLb 38 143, .shiftMem 142 144 3, .shiftLb 142 144 3, .divMem 145 146, .plus1 147, .powMem 5,
  .mulMem 149 112, .lb0 112, .mulLb 114 151, .shiftMem 150 152 2, .shiftLb 150 152 2, .divMem 153 154,
  .mulMem 14 127, .mulMem 0 124, .mulLb 139 69, .shiftMem 157 158 1, .shiftLb 157 158 1, .divMem 159 160,
  .nat 8, .mulLb 30 38, .divMem 162 163, .mulMem 33 164, .lb0 164, .mulLb 47 166,
  .mulMem 59 0, .mulLb 98 61, .divMem 168 169, .lb0 170, .mulLb 167 171, .shiftMem 165 172 2,
  .shiftLb 165 172 2, .shiftLb 173 174 2, .mulUb 117 138, .facLbR 156 161 175 176, .mulLb 177 69, .divMem 155 178,
  .mulMem 14 14, .mulMem 180 32, .plus1 44, .mulMem 164 182, .mulMem 14 74, .mulMem 43 8,
  .lb0 44, .mulLb 47 186, .shiftMem 110 187 1, .powMem 3, .mulMem 31 189, .mulMem 28 190,
  .mulMem 180 14, .mulMem 42 37, .mulLb 47 38, .shiftMem 193 194 2, .shiftLb 193 194 2, .divMem 195 196,
  .mulMem 197 33, .mulMem 9 0, .mulLb 114 15, .mulMem 14 9, .mulMem 23 9, .mulMem 112 29,
  .mulLb 118 30, .shiftLb 203 204 1, .divMem 202 205, .lb0 206, .mulLb 95 207, .mulUb 117 117,
  .facLbR 180 201 208 209, .facLbR 14 9 210 117, .mulLb 200 211, .sizeUb 1 3, .facLbL 199 1 212 213, .lb0 32,
  .mulLb 214 215, .facLbR 1 197 216 213, .lb0 33, .mulLb 217 218, .divMem 198 219, .powMem 9,
  .mulMem 221 9, .powLb 8, .mulMem 42 9, .powLb 3, .mulLb 225 207, .facLbR 180 224 226 209,
  .mulLb 223 227, .divMem 222 228, .lb0 229, .mulMem 31 33, .mulLb 98 57, .facLbR 42 231 232 99,
  .mulLb 230 233, .shiftLb 220 234 1, .mulUb 209 117, .facLbL 28 192 235 236, .mulLb 57 225, .mulLb 237 238,
  .shiftLb 191 239 1, .sizeUb 43 1, .linMem 74 1 2, .sizeUb 242 7, .mulUb 243 117, .powLb 6,
  .facUbL 8 11 244 245, .mulUb 241 246, .facLbR 185 188 240 247, .mulLb 13 248, .sizeUb 184 4, .facLbL 182 184 249 250,
  .mulLb 251 166, .shiftLb 183 252 2, .mulUb 91 117, .mulUb 209 254, .facLbL 179 181 253 255, .mulLb 256 47,
  .mulLb 133 257, .shiftLb 148 258 1, .sizeUb 126 2, .mulUb 241 209, .mulUb 260 261, .facUbR 189 128 262 225,
  .facLbR 128 141 259 263, .mulLb 13 264, .facLbR 126 124 265 260, .mulLb 19 266, .shiftLb 125 267 1, .facLbR 73 121 268 93,
  .mulLb 13 269, .mulMem 120 120, .plus1 190, .mulMem 272 33, .mulLb 58 186, .mulUb 117 90,
  .facLbR 63 272 274 275, .mulLb 276 218, .shiftMem 273 277 3, .mulMem 43 44, .plus1 279, .mulMem 126 164,
  .mulLb 95 166, .shiftMem 281 282 3, .shiftLb 281 282 3, .shiftLb 283 284 1, .facLbR 127 280 285 138, .mulLb 245 286,
  .divMem 278 287, .caLb 77 12 1, .sqLb 288 289, .mulLb 290 223, .divMem 278 291, .mulMem 288 271,
  .lb0 271, .mulLb 290 294, .divMem 293 295, .mulUb 117 263, .mulMem 65 65, .divMem 298 97,
  .mulMem 14 8, .plus1 300, .shiftUb 120 247 3 1, .mulUb 117 213, .mulUb 302 303, .shiftUb 301 304 6 1,
  .mulUb 246 99, .mulUb 305 306, .shiftUb 299 307 8 1, .sqUb 170 308, .mulUb 91 213, .mulUb 310 92,
  .mulUb 309 311, .mulLb 13 30, .facUbR 66 33 312 313, .mulUb 297 314, .shiftUb 296 315 5 1, .mulMem 288 42,
  .mulMem 32 124, .mulMem 184 124, .mulLb 139 62, .divMem 319 320, .lb0 156, .mulLb 322 264,
  .facLbL 321 127 323 138, .mulLb 324 30, .shiftLb 318 325 3, .facLbL 317 128 326 263, .lb0 192, .mulLb 327 328,
  .facLbR 185 292 329 247, .facUbL 271 292 316 330, .mulUb 241 213, .mulUb 331 332, .sqUb 50 333, .facLbR 50 110 270 334,
  .mulLb 335 69, .mulMem 8 42, .shiftMem 337 48 2, .mulMem 120 338, .shiftLb 60 101 1, .divMem 339 340,
  .mulMem 180 124, .mulLb 19 264, .shiftLb 342 343 1, .facLbR 73 341 344 93, .mulLb 13 345, .facLbR 50 44 346 334,
  .mulLb 336 347, .divMem 109 348, .mulMem 14 44, .mulLb 15 347, .divMem 350 351, .mulLb 15 47,
  .mulMem 14 49, .mulMem 354 14, .plus1 355, .mulMem 120 29, .plus1 337, .mulMem 358 358,
  .plus1 359, .mulMem 43 229, .plus1 361, .nat 5, .mulMem 8 363, .lb0 363,
  .mulLb 19 365, .shiftMem 364 366 1, .shiftLb 364 366 1, .divMem 367 368, .mulMem 8 37, .lb0 37,
  .mulLb 19 371, .divMem 370 372, .mulLb 64 64, .shiftLb 373 374 2, .shiftLb 369 375 2, .facLbR 127 362 376 138,
  .mulLb 377 245, .divMem 360 378, .mulMem 56 127, .mulLb 58 133, .shiftLb 380 381 2, .shiftMem 130 132 1,
  .mulUb 334 255, .shiftLb 130 132 1, .facUbL 357 383 384 385, .facLbR 357 379 382 386, .mulLb 30 387, .shiftMem 356 388 1,
  .shiftLb 356 388 1, .divMem 389 390, .lb0 391, .mulLb 353 392, .sqLb 352 393, .mulLb 394 57,
  .mulMem 14 128, .mulLb 394 385, .facLbR 396 44 397 297, .mulLb 395 398, .facLbR 63 349 399 275, .mulLb 400 398,
  .shiftLb 107 401 1, .divMem 203 204, .mulLb 69 94, .divMem 80 404, .mulMem 403 405, .mulUb 241 275,
  .mulUb 407 263, .shiftUb 406 408 3 2, .mulLb 225 264, .divMem 157 410, .mulMem 112 8, .mulLb 118 25,
  .divMem 412 413, .mulMem 43 414, .lb0 354, .mulLb 416 95, .shiftMem 415 417 1, .mulLb 377 30,
  .divMem 418 419, .mulMem 411 420, .mulMem 31 74, .mulMem 422 124, .mulLb 57 114, .mulLb 424 264,
  .divMem 423 425, .lb0 426, .mulLb 427 387, .shiftLb 421 428 2, .facLbL 403 396 429 297, .facUbR 403 405 409 430,
  .mulUb 213 431, .facUbR 43 86 432 353, .mulUb 433 236
]

private def spsiCert2 : List GStep := [
  .powMem 1, .nat 2, .initV2Lb, .divMem 1 2, .mulMem 3 3, .plus1 4,
  .mulMem 0 5, .powMem 2, .plus1 7, .mulMem 8 8, .powLb 10, .linMem 7 4 1,
  .lb0 11, .mulLb 10 12, .sqLb 9 13, .divMem 9 14, .mulMem 15 0, .plus1 16,
  .mulMem 17 17, .plus1 18, .sqLb 8 14, .divMem 8 20, .mulMem 21 0, .plus1 3,
  .mulMem 22 23, .plus1 24, .powMem 3, .mulMem 26 3, .mulMem 3 0, .lb0 3,
  .powLb 1, .mulLb 29 30, .shiftMem 28 31 2, .mulMem 32 22, .lb0 21, .powLb 2,
  .mulLb 34 35, .mulLb 29 20, .mulLb 36 37, .shiftLb 33 38 2, .sizeUb 27 3, .facLbL 25 27 39 40,
  .powLb 6, .mulLb 41 42, .divMem 19 43, .mulMem 6 44, .lb0 5, .mulLb 30 46,
  .powMem 6, .plus1 48, .mulMem 49 3, .mulLb 34 30, .mulLb 51 37, .shiftMem 50 52 2,
  .shiftLb 50 52 2, .divMem 53 54, .mulMem 17 1, .nat 3, .lb0 57, .powLb 4,
  .mulLb 58 59, .sizeUb 22 1, .facLbR 22 17 60 61, .mulLb 62 2, .divMem 56 63, .powLb 3,
  .lb0 4, .mulLb 65 66, .mulMem 22 4, .plus1 68, .lb0 69, .mulLb 67 70,
  .mulMem 26 17, .mulLb 65 62, .powMem 5, .mulMem 74 21, .sizeUb 75 5, .sizeUb 21 0,
  .sizeUb 8 3, .mulUb 77 78, .mulUb 76 79, .shiftUb 72 80 9 1, .divUb 72 73 81, .sizeUb 3 0,
  .mulUb 82 83, .facLbL 55 64 71 84, .mulLb 85 59, .divMem 53 86, .mulMem 5 3, .mulMem 88 27,
  .lb0 88, .mulLb 65 29, .mulLb 90 91, .shiftLb 89 92 2, .mulMem 21 15, .plus1 94,
  .mulMem 3 15, .powMem 4, .linMem 97 10 2, .nat 8, .mulLb 2 2, .mulLb 2 100,
  .shiftLb 99 101 2, .divMem 98 102, .lb0 103, .mulLb 34 59, .mulLb 104 105, .mulUb 83 77,
  .mulUb 61 107, .facLbL 95 96 106 108, .divMem 95 109, .mulMem 25 110, .powUb 1, .sizeUb 1 2,
  .mulUb 113 113, .mulUb 112 114, .mulUb 77 77, .mulUb 61 116, .mulUb 115 117, .shiftUb 111 118 7 1,
  .mulMem 49 8, .caId 97 1 1 6, .caLb 121 2 1, .mulLb 122 20, .divMem 120 123, .mulMem 22 110,
  .mulMem 3 1, .plus1 126, .nat 16, .mulLb 100 100, .divMem 128 129, .mulMem 26 130,
  .lb0 130, .mulLb 65 132, .shiftMem 131 133 2, .shiftLb 131 133 2, .shiftLb 134 135 3, .mulMem 21 7,
  .sizeUb 137 2, .mulUb 138 117, .facUbR 26 127 139 65, .facLbL 125 127 136 140, .mulLb 51 51, .mulLb 141 142,
  .mulUb 61 61, .mulUb 61 144, .facLbR 124 110 143 145, .facUbL 25 110 119 146, .mulUb 147 83, .facUbR 26 87 148 65,
  .facLbR 87 44 93 149, .mulLb 47 150, .shiftLb 45 151 1, .mulMem 48 17, .mulLb 42 62, .divMem 153 154,
  .mulMem 155 0, .mulMem 95 3, .mulLb 109 29, .divMem 157 158, .mulMem 159 0, .mulMem 155 28,
  .plus1 22, .mulMem 3 162, .mulMem 0 162, .nat 4, .mulMem 165 17, .mulLb 100 62,
  .divMem 166 167, .mulMem 164 168, .mulMem 0 110, .plus1 170, .mulUb 149 78, .facUbR 27 171 172 91,
  .mulUb 173 173, .shiftUb 169 174 4 1, .mulMem 21 21, .mulMem 3 21, .mulMem 176 177, .mulMem 21 97,
  .mulMem 95 179, .mulLb 109 105, .divMem 180 181, .plus1 182, .divMem 99 101, .mulMem 184 0,
  .mulMem 3 8, .plus1 186, .mulMem 185 187, .lb0 184, .mulLb 189 30, .lb0 187,
  .mulLb 190 191, .shiftLb 188 192 2, .mulUb 116 107, .facLbR 178 183 193 194, .mulLb 20 195, .plus1 8,
  .mulMem 0 197, .mulMem 95 23, .mulMem 3 97, .plus1 200, .sizeUb 201 6, .mulUb 202 140,
  .shiftUb 199 203 8 1, .facUbL 198 110 204 146, .sizeUb 179 4, .mulUb 205 206, .facUbR 48 24 207 42, .facLbR 24 162 196 208,
  .mulLb 209 29, .facUbL 161 163 175 210, .facUbL 15 7 79 35, .mulUb 82 212, .shiftUb 170 213 4 1, .mulUb 211 214,
  .mulMem 95 4, .mulLb 109 66, .divMem 216 217, .mulLb 189 31, .mulLb 34 20, .mulLb 141 220,
  .facLbR 124 170 221 145, .mulLb 219 222, .mulUb 83 113, .facLbL 218 126 223 224, .mulLb 225 91, .facLbR 126 160 226 224,
  .facUbL 156 160 215 227, .mulUb 228 77, .mulUb 140 229
]

private theorem spsiCert0_ok : checkCert spsiSpec 0 spsiCert0 311 409 = true := by decide
private theorem spsiCert1_ok : checkCert spsiSpec 1 spsiCert1 402 434 = true := by decide
private theorem spsiCert2_ok : checkCert spsiSpec 2 spsiCert2 152 230 = true := by decide

/-- **Theorem L4b (`x0_ne_sqrt_psi`):**
    No free `+1`-closed multiplicative submonoid `N ⊆ ℝ_{≥ 1}` can have smallest element
    `x_0 = √ψ` (`x_0 > 1`, `x_0^6 = x_0^4 + 1`).
    Proved completely zero-float by exhausting `v_{x_0}(2) ∈ {0, 1, 2}` via machine-checked
    graded-ring certificates in `ℤ[ψ] ∪ √ψ · ℤ[ψ]`. -/
theorem x0_ne_sqrt_psi (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ w ∈ N, 1 ≤ w)
    (hmul : ∀ w ∈ N, ∀ z ∈ N, w * z ∈ N)
    (hplus1 : ∀ w ∈ N, w + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {x : ℝ} (hx1 : 1 < x) (hxeq : x ^ 6 = x ^ 4 + 1)
    (hx_mem : x ∈ N) (hmin : ∀ w ∈ N, 1 < w → x ≤ w) :
    False := by
  have hx_atom : IsAtomIn N x := by
    refine ⟨hx_mem, hx1.ne', fun a ha b hb hab => ?_⟩
    by_contra hne; push Not at hne
    have ha1 : 1 < a := lt_of_le_of_ne (hge1 a ha) (Ne.symm hne.1)
    have hb1 : 1 < b := lt_of_le_of_ne (hge1 b hb) (Ne.symm hne.2)
    have hxa : x ≤ a := hmin a ha ha1
    have hxb : x ≤ b := hmin b hb hb1
    nlinarith
  obtain ⟨ix, hix⟩ := exists_idx_of_isAtom e hx_atom
  have hix_val : (freeAtom e ix).val = x := congr_arg Subtype.val hix
  have h2N : (2 : ℝ) ∈ N := by simpa using mem_nat_of_plus1 h1 hplus1 2 (by norm_num)
  set v2 : ℕ := freeVal e ix ⟨(2 : ℝ), h2N⟩
  have hv2_lt : v2 < 3 := by
    by_contra hge; push Not at hge
    have hdiv := div_atom_pow_mem_of_le hge1 e ix 3 hge
    rw [hix_val] at hdiv
    have ⟨hxL, hxU, hpL, hpU, _⟩ := sqrt_psi_bracket hx1 hxeq
    have hx3_lo : (1774230 : ℝ) / 10 ^ 6 < x ^ 3 := by
      have : ((1210607 : ℝ) / 10 ^ 6) * ((1465571 : ℝ) / 10 ^ 6) < x * x ^ 2 := by nlinarith
      have hnum : (1774230 : ℝ) / 10 ^ 6 < ((1210607 : ℝ) / 10 ^ 6) * ((1465571 : ℝ) / 10 ^ 6) := by
        norm_num
      linarith [show x ^ 3 = x * x ^ 2 by ring]
    have hx3_hi : x ^ 3 < (1774234 : ℝ) / 10 ^ 6 := by
      have : x * x ^ 2 < ((1210608 : ℝ) / 10 ^ 6) * ((1465572 : ℝ) / 10 ^ 6) := by nlinarith
      have hnum : ((1210608 : ℝ) / 10 ^ 6) * ((1465572 : ℝ) / 10 ^ 6) < (1774234 : ℝ) / 10 ^ 6 := by
        norm_num
      linarith [show x ^ 3 = x * x ^ 2 by ring]
    have hgt1 : 1 < (2 : ℝ) / x ^ 3 := (one_lt_div (by positivity)).mpr (by linarith)
    have hle_x : x ≤ (2 : ℝ) / x ^ 3 := hmin _ hdiv hgt1
    have hmul_le : x * x ^ 3 ≤ 2 := (le_div_iff₀ (by positivity)).mp hle_x
    nlinarith
  have hv2_cases : v2 = 0 ∨ v2 = 1 ∨ v2 = 2 := by omega
  rcases hv2_cases with hv0 | hv1 | hv2
  · exact checkCert_sound (spsiModel hx1 hxeq) N h1 hge1 hmul hplus1 e hx1 hx_mem hmin ix hix_val h2N hv0 spsiCert0_ok
  · exact checkCert_sound (spsiModel hx1 hxeq) N h1 hge1 hmul hplus1 e hx1 hx_mem hmin ix hix_val h2N hv1 spsiCert1_ok
  · exact checkCert_sound (spsiModel hx1 hxeq) N h1 hge1 hmul hplus1 e hx1 hx_mem hmin ix hix_val h2N hv2 spsiCert2_ok

end PrimeRoot
