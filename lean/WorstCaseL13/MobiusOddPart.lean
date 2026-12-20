/-
  WorstCaseL13/MobiusOddPart.lean
  ====================================================================
  Pillar 1 of Construction W1-B + B1 Ray Class Group Factoring:
    1. Non-Monic 1-Column Cancellation Lemma (`non_monic_one_column_cancellation`,
       `non_monic_projective_cancellation`).
    2. Algebraic Two-Field B1 Unit-Elimination Congruence
       (`two_field_ray_class_congruence`, `two_field_harvested_agreement`).
    3. Exact 2-adic valuation stripping & Deterministic Repeated-Squaring
       Möbius Odd-Part Splitting (`mobius_odd_part_splitting`).
    4. Non-Squarefree 2-Sylow Order Invariance (`card_ker_units_prime_pow`,
       `v2_orderOf_prime_pow_eq`): for every odd prime `p`, every `e ≥ 1`,
       and every unit `z : (ZMod (p ^ e))ˣ`,
         `v₂(ord_{p^e}(z)) = v₂(ord_p(z))`.
    5. QR/QNR Asymmetric Order Lemma (`qr_qnr_v2_order_gt`) and combined
       End-to-End Two-Field B1 Splitting Theorem (`two_field_b1_end_to_end_splitting`).
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace WorstCaseL13

/-! ### 1. Exact 2-adic valuation and odd-part stripping -/

/-- Exact 2-adic stripping `stripTwo D = (s, D_odd)` with `D = 2^s * D_odd`
    and `Odd D_odd` for every `D > 0`. -/
def stripTwo : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      let res := stripTwo ((n + 1) / 2)
      (res.1 + 1, res.2)
    else
      (0, n + 1)
termination_by n => n

theorem stripTwo_spec (D : ℕ) (hD : 0 < D) :
    D = 2 ^ (stripTwo D).1 * (stripTwo D).2 ∧ Odd (stripTwo D).2 := by
  match D with
  | 0 => omega
  | n + 1 =>
    rw [stripTwo]
    by_cases heven : (n + 1) % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hpos : 0 < (n + 1) / 2 := by omega
      have ih := stripTwo_spec ((n + 1) / 2) hpos
      refine ⟨?_, ih.2⟩
      have hdiv : n + 1 = 2 * ((n + 1) / 2) := by omega
      rw [pow_succ', mul_assoc, ← ih.1]
      exact hdiv
    · simp only [heven, ↓reduceIte]
      exact ⟨by omega, Nat.odd_iff.mpr (by omega)⟩
termination_by D

/-- The 2-adic valuation `v₂(n) := n.factorization 2`. -/
abbrev v2 (n : ℕ) : ℕ := n.factorization 2

theorem v2_of_odd {n : ℕ} (hn : Odd n) : v2 n = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rintro ⟨k, hk⟩
  rcases hn with ⟨m, hm⟩
  omega

theorem v2_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : v2 (a * b) = v2 a + v2 b := by
  simp [v2, Nat.factorization_mul ha hb]

theorem v2_two_pow (k : ℕ) : v2 (2 ^ k) = k := by
  simp [v2, Nat.Prime.factorization_pow Nat.prime_two]

theorem v2_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : v2 a ≤ v2 b := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb h
  exact (Nat.factorization_le_iff_dvd ha hb).mpr h 2

theorem stripTwo_fst_eq_v2 (D : ℕ) (hD : 0 < D) : (stripTwo D).1 = v2 D := by
  obtain ⟨hfac, hodd⟩ := stripTwo_spec D hD
  have hodd_ne : (stripTwo D).2 ≠ 0 := by
    rcases hodd with ⟨m, hm⟩; omega
  have hpow_ne : (2 : ℕ) ^ (stripTwo D).1 ≠ 0 := by positivity
  have h := congrArg v2 hfac
  rw [v2_mul hpow_ne hodd_ne, v2_two_pow, v2_of_odd hodd, add_zero] at h
  exact h.symm

theorem dvd_two_pow_mul_odd_of_dvd {a E : ℕ} (hE : 0 < E) (hdvd : a ∣ E)
    {k : ℕ} (hk : v2 a ≤ k) :
    a ∣ 2 ^ k * (stripTwo E).2 := by
  have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hdvd hE
  obtain ⟨ha_fac, ha_odd⟩ := stripTwo_spec a ha_pos
  obtain ⟨hE_fac, hE_odd⟩ := stripTwo_spec E hE
  have hva : (stripTwo a).1 = v2 a := stripTwo_fst_eq_v2 a ha_pos
  have ha_odd_dvd_E : (stripTwo a).2 ∣ E := dvd_trans ⟨2 ^ (stripTwo a).1, by linarith⟩ hdvd
  rw [hE_fac] at ha_odd_dvd_E
  have hcop : Nat.Coprime (stripTwo a).2 (2 ^ (stripTwo E).1) :=
    (Nat.coprime_two_right.mpr ha_odd).pow_right _
  have ha_odd_dvd_Eodd : (stripTwo a).2 ∣ (stripTwo E).2 :=
    (hcop.dvd_of_dvd_mul_left ha_odd_dvd_E)
  have hpow_dvd : 2 ^ (stripTwo a).1 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (hva ▸ hk)
  rw [ha_fac]
  exact mul_dvd_mul hpow_dvd ha_odd_dvd_Eodd

/-! ### 2. Non-Monic 1-Column Cancellation Lemma -/

/-- **Non-Monic 1-Column Cancellation Lemma (in any commutative group `G`):**
    Under the 1-column orthogonality constraint `∑ i ∈ s, w i = 0`, any fixed
    denominator factor `c ∈ G` (e.g. the fractional denominator ideal `𝔍_k⁻¹`
    or projective denominator `v⁻¹`) cancels identically from `∏ i ∈ s, (c * x i) ^ (w i)`. -/
theorem non_monic_one_column_cancellation {ι G : Type*} [CommGroup G]
    (s : Finset ι) (c : G) (x : ι → G) (w : ι → ℤ)
    (hsum : ∑ i ∈ s, w i = 0) :
    ∏ i ∈ s, (c * x i) ^ (w i) = ∏ i ∈ s, (x i) ^ (w i) := by
  have hpow : ∀ t : Finset ι, ∏ i ∈ t, c ^ (w i) = c ^ (∑ i ∈ t, w i) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a u hau ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
  calc
    ∏ i ∈ s, (c * x i) ^ (w i)
        = ∏ i ∈ s, (c ^ (w i) * (x i) ^ (w i)) := by
          refine Finset.prod_congr rfl fun i _ => mul_zpow c (x i) (w i)
    _ = (∏ i ∈ s, c ^ (w i)) * (∏ i ∈ s, (x i) ^ (w i)) := Finset.prod_mul_distrib
    _ = c ^ (∑ i ∈ s, w i) * (∏ i ∈ s, (x i) ^ (w i)) := by rw [hpow s]
    _ = c ^ (0 : ℤ) * (∏ i ∈ s, (x i) ^ (w i)) := by rw [hsum]
    _ = ∏ i ∈ s, (x i) ^ (w i) := by simp

/-- **Projective / Non-Monic Cancellation in any `CommGroupWithZero` (e.g. a number field `K`):**
    For any nonzero denominator `v ≠ 0` and nonzero factors `x i ≠ 0`,
    `∑ i ∈ s, w i = 0` implies `∏ i ∈ s, (x i / v) ^ (w i) = ∏ i ∈ s, (x i) ^ (w i)`. -/
theorem non_monic_projective_cancellation {ι K : Type*} [CommGroupWithZero K]
    (s : Finset ι) (v : K) (hv : v ≠ 0) (x : ι → K) (_hx : ∀ i ∈ s, x i ≠ 0)
    (w : ι → ℤ) (hsum : ∑ i ∈ s, w i = 0) :
    ∏ i ∈ s, (x i / v) ^ (w i) = ∏ i ∈ s, (x i) ^ (w i) := by
  have hpow : ∀ t : Finset ι, ∏ i ∈ t, (v⁻¹) ^ (w i) = (v⁻¹) ^ (∑ i ∈ t, w i) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a u hau ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (inv_ne_zero hv), ih]
  calc
    ∏ i ∈ s, (x i / v) ^ (w i)
        = ∏ i ∈ s, ((x i) ^ (w i) * (v⁻¹) ^ (w i)) := by
          refine Finset.prod_congr rfl fun i _ => by
            rw [div_eq_mul_inv, mul_zpow]
    _ = (∏ i ∈ s, (x i) ^ (w i)) * (∏ i ∈ s, (v⁻¹) ^ (w i)) := Finset.prod_mul_distrib
    _ = (∏ i ∈ s, (x i) ^ (w i)) * (v⁻¹) ^ (∑ i ∈ s, w i) := by rw [hpow s]
    _ = ∏ i ∈ s, (x i) ^ (w i) := by rw [hsum, zpow_zero, mul_one]

/-! ### 3. Algebraic Two-Field B1 Unit-Elimination Congruence -/

/-- **Two-Field B1 Unit-Elimination Congruence:**
    Given two commutative rings `R₁, R₂` with ring homomorphisms `φ₁ : R₁ →+* ZMod N`
    and `φ₂ : R₂ →+* ZMod N`, units `u₁, γ₀ : R₁ˣ`, `u₂ : R₂ˣ`, and kernel units
    `ε₁ : Fin r → R₁ˣ`, `ε₂ : Fin r → R₂ˣ` whose images mod `N` agree
    (`φ₁(u₁) = φ₂(u₂)` and `φ₁(ε₁ j) = φ₂(ε₂ j)`), if in `R₁` and `R₂` the
    Archimedean unit-elimination equations hold up to sign:
      `(u₁ * γ₀^(-D₀))^C * ∏ j, (ε₁ j)^(p j) = ±1`
      `u₂^C * ∏ j, (ε₂ j)^(p j) = ±1`,
    then `z₀ := Units.map φ₁.toMonoidHom γ₀ ∈ (ZMod N)ˣ` satisfies
      `z₀ ^ (2 * C * D₀) = 1` in `(ZMod N)ˣ` (and hence in `ZMod N`). -/
theorem two_field_ray_class_congruence {N r : ℕ}
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (φ₁ : R₁ →+* ZMod N) (φ₂ : R₂ →+* ZMod N)
    (u₁ γ₀ : R₁ˣ) (u₂ : R₂ˣ)
    (ε₁ : Fin r → R₁ˣ) (ε₂ : Fin r → R₂ˣ)
    (C D₀ : ℕ) (p : Fin r → ℤ)
    (hu_eq : φ₁ (u₁ : R₁) = φ₂ (u₂ : R₂))
    (hε_eq : ∀ j : Fin r, φ₁ (ε₁ j : R₁) = φ₂ (ε₂ j : R₂))
    (hfield1 : ((u₁ * γ₀ ^ (-(D₀ : ℤ))) ^ C * ∏ j : Fin r, (ε₁ j) ^ (p j) : R₁ˣ) = 1 ∨
               ((u₁ * γ₀ ^ (-(D₀ : ℤ))) ^ C * ∏ j : Fin r, (ε₁ j) ^ (p j) : R₁ˣ) = -1)
    (hfield2 : (u₂ ^ C * ∏ j : Fin r, (ε₂ j) ^ (p j) : R₂ˣ) = 1 ∨
               (u₂ ^ C * ∏ j : Fin r, (ε₂ j) ^ (p j) : R₂ˣ) = -1) :
    (Units.map φ₁.toMonoidHom γ₀) ^ (2 * C * D₀) = 1 := by
  let ψ₁ : R₁ˣ →* (ZMod N)ˣ := Units.map φ₁.toMonoidHom
  let ψ₂ : R₂ˣ →* (ZMod N)ˣ := Units.map φ₂.toMonoidHom
  have hψu : ψ₁ u₁ = ψ₂ u₂ := Units.ext hu_eq
  have hψε : ∀ j, ψ₁ (ε₁ j) = ψ₂ (ε₂ j) := fun j => Units.ext (hε_eq j)
  -- Helper: mapping `±1` via `Units.map φ` squares to `1` in `(ZMod N)ˣ`.
  have hsq1 : ((ψ₁ u₁ * (ψ₁ γ₀) ^ (-(D₀ : ℤ))) ^ C * ∏ j : Fin r, (ψ₁ (ε₁ j)) ^ (p j)) ^ 2 = 1 := by
    have hmap : ψ₁ ((u₁ * γ₀ ^ (-(D₀ : ℤ))) ^ C * ∏ j : Fin r, (ε₁ j) ^ (p j)) =
        (ψ₁ u₁ * (ψ₁ γ₀) ^ (-(D₀ : ℤ))) ^ C * ∏ j : Fin r, (ψ₁ (ε₁ j)) ^ (p j) := by
      simp [map_mul, map_pow, map_zpow, map_prod]
    rw [← hmap]
    rcases hfield1 with h | h
    · rw [h, map_one, one_pow]
    · rw [h]
      apply Units.ext
      simp [ψ₁, map_one]
  have hsq2 : ((ψ₂ u₂) ^ C * ∏ j : Fin r, (ψ₂ (ε₂ j)) ^ (p j)) ^ 2 = 1 := by
    have hmap : ψ₂ (u₂ ^ C * ∏ j : Fin r, (ε₂ j) ^ (p j)) =
        (ψ₂ u₂) ^ C * ∏ j : Fin r, (ψ₂ (ε₂ j)) ^ (p j) := by
      simp [map_mul, map_pow, map_zpow, map_prod]
    rw [← hmap]
    rcases hfield2 with h | h
    · rw [h, map_one, one_pow]
    · rw [h]
      apply Units.ext
      simp [ψ₂, map_one]
  -- Rewrite field 1 using `ψ₁ u₁ = ψ₂ u₂` and `ψ₁ (ε₁ j) = ψ₂ (ε₂ j)`
  rw [hψu] at hsq1
  simp_rw [hψε] at hsq1
  set B : (ZMod N)ˣ := (ψ₂ u₂) ^ C * ∏ j : Fin r, (ψ₂ (ε₂ j)) ^ (p j)
  have hrew : ((ψ₂ u₂ * (ψ₁ γ₀) ^ (-(D₀ : ℤ))) ^ C * ∏ j : Fin r, (ψ₂ (ε₂ j)) ^ (p j)) =
      B * ((ψ₁ γ₀) ^ (-(D₀ : ℤ))) ^ C := by
    simp only [B, mul_pow]
    ac_rfl
  rw [hrew, mul_pow, hsq2, one_mul] at hsq1
  -- Now `(((ψ₁ γ₀) ^ (-D₀)) ^ C) ^ 2 = 1`
  have hzpow : (ψ₁ γ₀) ^ (-(2 * C * D₀ : ℤ)) = 1 := by
    have h1 : (((ψ₁ γ₀) ^ (-(D₀ : ℤ))) ^ C) ^ 2 = (ψ₁ γ₀) ^ (-(2 * C * D₀ : ℤ)) := by
      rw [← zpow_natCast ((ψ₁ γ₀) ^ (-(D₀ : ℤ))) C, ← zpow_mul,
          ← zpow_natCast _ 2, ← zpow_mul]
      congr 1
      push_cast
      ring
    rwa [h1] at hsq1
  have hpos : (ψ₁ γ₀) ^ ((2 * C * D₀ : ℕ) : ℤ) = 1 := by
    have hinv := congrArg Inv.inv hzpow
    rw [zpow_neg, inv_inv, inv_one] at hinv
    have hcast : ((2 * C * D₀ : ℕ) : ℤ) = (2 * C * D₀ : ℤ) := by push_cast; ring
    rw [hcast]
    exact hinv
  rwa [zpow_natCast] at hpos

/-- Explicit harvested-pair corollary: when `u_k = ∏ i, α_k(a_i, b_i)^(w i)` and
    `ε_{j,k} = ∏ i, α_k(a_i, b_i)^(z j i)` with `φ₁(α₁(a, b)) = φ₂(α₂(a, b)) = a - b m (mod N)`,
    the agreement hypotheses `φ₁(u₁) = φ₂(u₂)` and `φ₁(ε₁ j) = φ₂(ε₂ j)` hold automatically! -/
theorem two_field_harvested_agreement {N numRel r : ℕ}
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (φ₁ : R₁ →+* ZMod N) (φ₂ : R₂ →+* ZMod N)
    (m : ZMod N) (a b : Fin numRel → ℤ)
    (α₁ : Fin numRel → R₁ˣ) (α₂ : Fin numRel → R₂ˣ)
    (hα₁ : ∀ i, φ₁ (α₁ i : R₁) = (a i : ZMod N) - (b i : ZMod N) * m)
    (hα₂ : ∀ i, φ₂ (α₂ i : R₂) = (a i : ZMod N) - (b i : ZMod N) * m)
    (w : Fin numRel → ℤ) (z : Fin r → Fin numRel → ℤ) :
    φ₁ ((∏ i : Fin numRel, (α₁ i) ^ (w i) : R₁ˣ) : R₁) =
      φ₂ ((∏ i : Fin numRel, (α₂ i) ^ (w i) : R₂ˣ) : R₂) ∧
    ∀ j : Fin r,
      φ₁ ((∏ i : Fin numRel, (α₁ i) ^ (z j i) : R₁ˣ) : R₁) =
        φ₂ ((∏ i : Fin numRel, (α₂ i) ^ (z j i) : R₂ˣ) : R₂) := by
  have hprod : ∀ e : Fin numRel → ℤ,
      φ₁ ((∏ i : Fin numRel, (α₁ i) ^ (e i) : R₁ˣ) : R₁) =
        φ₂ ((∏ i : Fin numRel, (α₂ i) ^ (e i) : R₂ˣ) : R₂) := by
    intro e
    have hunit : Units.map φ₁.toMonoidHom (∏ i : Fin numRel, (α₁ i) ^ (e i)) =
        Units.map φ₂.toMonoidHom (∏ i : Fin numRel, (α₂ i) ^ (e i)) := by
      simp only [map_prod, map_zpow]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      exact Units.ext (by simp [hα₁ i, hα₂ i])
    exact congrArg Units.val hunit
  exact ⟨hprod w, fun j => hprod (z j)⟩

/-! ### 4. Deterministic Repeated-Squaring Möbius Odd-Part Splitting -/

/-- **Möbius Odd-Part Splitting Theorem (General Composite `N`):**
    Let `A ∣ N` and `B ∣ N` be divisors with `1 < A` and `1 < B` (e.g. `A = p^a, B = q^b`
    for distinct prime powers dividing `N`). Let `z₀ : (ZMod N)ˣ` satisfy `z₀ ^ E = 1`
    for some `E > 0`, and let `z_A, z_B` be its reductions to `(ZMod A)ˣ` and `(ZMod B)ˣ`.
    If `v₂(orderOf z_A) ≠ v₂(orderOf z_B)`, then setting `s := (stripTwo E).1` and
    `E_odd := (stripTwo E).2`, there exists `k < s` such that
    `x := (z₀ : ZMod N) ^ (2 ^ k * E_odd)` satisfies
      `1 < Nat.gcd (x.val - 1) N ∧ Nat.gcd (x.val - 1) N < N ∧ Nat.gcd (x.val - 1) N ∣ N`.
    (In fact, `k = min (v₂(orderOf z_A)) (v₂(orderOf z_B))` works explicitly!) -/
theorem mobius_odd_part_splitting {N A B E : ℕ}
    (hA_gt : 1 < A) (hB_gt : 1 < B)
    (hA_dvd : A ∣ N) (hB_dvd : B ∣ N)
    (hN_pos : 0 < N)
    (hE_pos : 0 < E)
    (z₀ : (ZMod N)ˣ)
    (hkill : z₀ ^ E = 1)
    (hne : v2 (orderOf (Units.map (ZMod.castHom hA_dvd (ZMod A)).toMonoidHom z₀)) ≠
           v2 (orderOf (Units.map (ZMod.castHom hB_dvd (ZMod B)).toMonoidHom z₀))) :
    let s := (stripTwo E).1
    let E_odd := (stripTwo E).2
    ∃ k < s,
      let x : ZMod N := ((z₀ ^ E_odd) ^ (2 ^ k) : (ZMod N)ˣ)
      let g := Nat.gcd (x.val - 1) N
      1 < g ∧ g < N ∧ g ∣ N := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero A := ⟨by omega⟩
  have : NeZero B := ⟨by omega⟩
  have hN_gt1 : 1 < N := lt_of_lt_of_le hA_gt (Nat.le_of_dvd hN_pos hA_dvd)
  -- Symmetric helper: assume `v2(ord_P) < v2(ord_Q)` for divisors `P, Q ∣ N` with `1 < P, 1 < Q`.
  have hsplit : ∀ {P Q : ℕ} [NeZero P] [NeZero Q] (hP_gt : 1 < P) (hQ_gt : 1 < Q)
      (hP_dvd : P ∣ N) (hQ_dvd : Q ∣ N),
      v2 (orderOf (Units.map (ZMod.castHom hP_dvd (ZMod P)).toMonoidHom z₀)) <
        v2 (orderOf (Units.map (ZMod.castHom hQ_dvd (ZMod Q)).toMonoidHom z₀)) →
      ∃ k < (stripTwo E).1,
        let x : ZMod N := ((z₀ ^ (stripTwo E).2) ^ (2 ^ k) : (ZMod N)ˣ)
        let g := Nat.gcd (x.val - 1) N
        1 < g ∧ g < N ∧ g ∣ N := by
    intro P Q _ _ hP_gt hQ_gt hP_dvd hQ_dvd hlt
    let πP := Units.map (ZMod.castHom hP_dvd (ZMod P)).toMonoidHom
    let πQ := Units.map (ZMod.castHom hQ_dvd (ZMod Q)).toMonoidHom
    let oP := orderOf (πP z₀)
    let oQ := orderOf (πQ z₀)
    have hkillP : (πP z₀) ^ E = 1 := by rw [← map_pow, hkill, map_one]
    have hkillQ : (πQ z₀) ^ E = 1 := by rw [← map_pow, hkill, map_one]
    have hoP_dvd : oP ∣ E := orderOf_dvd_of_pow_eq_one hkillP
    have hoQ_dvd : oQ ∣ E := orderOf_dvd_of_pow_eq_one hkillQ
    have hvQ_le : v2 oQ ≤ (stripTwo E).1 := by
      rw [stripTwo_fst_eq_v2 E hE_pos]
      exact v2_le_of_dvd (by omega) hoQ_dvd
    refine ⟨v2 oP, lt_of_lt_of_le hlt hvQ_le, ?_⟩
    set k := v2 oP
    set u : (ZMod N)ˣ := (z₀ ^ (stripTwo E).2) ^ (2 ^ k)
    set x : ZMod N := (u : ZMod N)
    -- Step 1: `x ≠ 0` in `ZMod N`, so `1 ≤ x.val`
    have hx_ne0 : x ≠ 0 := by
      intro hx0
      have h10 : (1 : ZMod N) = 0 := by
        calc (1 : ZMod N) = x * (u⁻¹ : (ZMod N)ˣ) := by simp [x]
          _ = 0 * (u⁻¹ : (ZMod N)ˣ) := by rw [hx0]
          _ = 0 := zero_mul _
      have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
      exact one_ne_zero h10
    have hx_val_pos : 1 ≤ x.val := by
      by_contra h0
      have hv0 : x.val = 0 := by omega
      apply hx_ne0
      rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero]
    -- Step 2: `x ≡ 1 (mod P)`, hence `P ∣ (x.val - 1)`
    have hP_one : ZMod.castHom hP_dvd (ZMod P) x = 1 := by
      have hpow : (πP z₀) ^ (2 ^ k * (stripTwo E).2) = 1 := by
        rw [orderOf_dvd_iff_pow_eq_one.mp (dvd_two_pow_mul_odd_of_dvd hE_pos hoP_dvd le_rfl)]
      have hcast : ZMod.castHom hP_dvd (ZMod P) x = ((πP u : (ZMod P)ˣ) : ZMod P) := rfl
      rw [hcast]
      have huP : πP u = (πP z₀) ^ (2 ^ k * (stripTwo E).2) := by
        simp only [u, map_pow, ← pow_mul, mul_comm]
      rw [huP, hpow, Units.val_one]
    have hP_dvd_sub : P ∣ (x.val - 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_sub hx_val_pos, Nat.cast_one]
      have hcast_val : (x.val : ZMod P) = ZMod.castHom hP_dvd (ZMod P) x := by
        conv_rhs => rw [← ZMod.natCast_zmod_val x]
        rw [map_natCast]
      rw [hcast_val, hP_one, sub_self]
    -- Step 3: `x ≢ 1 (mod Q)`, hence `¬ Q ∣ (x.val - 1)`
    have hQ_ne_one : ZMod.castHom hQ_dvd (ZMod Q) x ≠ 1 := by
      intro hQ1
      have huQ : (πQ z₀) ^ (2 ^ k * (stripTwo E).2) = 1 := by
        apply Units.ext
        have huQ' : πQ u = (πQ z₀) ^ (2 ^ k * (stripTwo E).2) := by
          simp only [u, map_pow, ← pow_mul, mul_comm]
        rw [← huQ']
        exact hQ1
      have hoQ_dvd' : oQ ∣ 2 ^ k * (stripTwo E).2 := orderOf_dvd_of_pow_eq_one huQ
      have hoddE := (stripTwo_spec E hE_pos).2
      have hoddE_ne : (stripTwo E).2 ≠ 0 := by rcases hoddE with ⟨m, hm⟩; omega
      have hne_rhs : 2 ^ k * (stripTwo E).2 ≠ 0 := mul_ne_zero (by positivity) hoddE_ne
      have hv_le := v2_le_of_dvd hne_rhs hoQ_dvd'
      rw [v2_mul (by positivity) hoddE_ne, v2_two_pow, v2_of_odd hoddE, add_zero] at hv_le
      have hlt' : k < v2 oQ := hlt
      omega
    have hQ_not_dvd_sub : ¬ Q ∣ (x.val - 1) := by
      intro hQdvd
      apply hQ_ne_one
      have hz : ((x.val - 1 : ℕ) : ZMod Q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hQdvd
      rw [Nat.cast_sub hx_val_pos, Nat.cast_one, sub_eq_zero] at hz
      have hcast_val : (x.val : ZMod Q) = ZMod.castHom hQ_dvd (ZMod Q) x := by
        conv_rhs => rw [← ZMod.natCast_zmod_val x]
        rw [map_natCast]
      rwa [hcast_val] at hz
    -- Step 4: Conclude `1 < gcd(x.val - 1, N) < N` and `gcd ∣ N`
    set g := Nat.gcd (x.val - 1) N
    have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right _ _
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hN_pos
    have hP_dvd_g : P ∣ g := Nat.dvd_gcd hP_dvd_sub hP_dvd
    have hg_gt1 : 1 < g := lt_of_lt_of_le hP_gt (Nat.le_of_dvd hg_pos hP_dvd_g)
    have hg_lt_N : g < N := by
      have hg_le : g ≤ N := Nat.le_of_dvd hN_pos hg_dvd_N
      refine lt_of_le_of_ne hg_le ?_
      intro hg_eq
      have hQ_dvd_g : Q ∣ g := hg_eq ▸ hQ_dvd
      exact hQ_not_dvd_sub (dvd_trans hQ_dvd_g (Nat.gcd_dvd_left _ _))
    exact ⟨hg_gt1, hg_lt_N, hg_dvd_N⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hsplit hA_gt hB_gt hA_dvd hB_dvd hlt
  · exact hsplit hB_gt hA_gt hB_dvd hA_dvd hgt

/-! ### 5. Non-Squarefree 2-Sylow Order Invariance -/

/-- The canonical reduction homomorphism `(ZMod (p^e))ˣ →* (ZMod p)ˣ` for `e ≥ 1`
    is surjective. -/
theorem units_prime_pow_surjective {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    Function.Surjective
      (Units.map (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).toMonoidHom) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  intro y
  have hy_cop : Nat.Coprime y.val.val p := by
    have hunit : IsUnit (y.val.val : ZMod p) := by
      rw [ZMod.natCast_zmod_val]
      exact y.isUnit
    exact (ZMod.isUnit_iff_coprime y.val.val p).mp hunit
  have hy_cop_pe : Nat.Coprime y.val.val (p ^ e) := hy_cop.pow_right e
  let u : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime y.val.val hy_cop_pe
  refine ⟨u, ?_⟩
  apply Units.ext
  change ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (u : ZMod (p ^ e)) = y.val
  have hu : (u : ZMod (p ^ e)) = (y.val.val : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime _ _
  rw [hu, map_natCast, ZMod.natCast_zmod_val]

/-- The kernel of the reduction homomorphism `(ZMod (p^e))ˣ →* (ZMod p)ˣ` has
    exact cardinality `p ^ (e - 1)` (odd for every odd prime `p`). -/
theorem card_ker_units_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    Nat.card (MonoidHom.ker
      (Units.map (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).toMonoidHom)) =
      p ^ (e - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let π := Units.map (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).toMonoidHom
  have hsurj : Function.Surjective π := units_prime_pow_surjective hp he
  have hcard_pe : Nat.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  have hcard_p : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hlag := Subgroup.card_mul_index (MonoidHom.ker π)
  have hidx : (MonoidHom.ker π).index = Nat.card (ZMod p)ˣ := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
  rw [hidx, hcard_pe, hcard_p] at hlag
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.eq_of_mul_eq_mul_right hp1_pos hlag

/-- **Non-Squarefree 2-Sylow Order Invariance:**
    For every odd prime `p`, every `e ≥ 1`, and every unit `z : (ZMod (p ^ e))ˣ`,
    the 2-adic valuation of the multiplicative order is completely invariant under
    Hensel lifting `p ↦ p^e`:
      `v₂(orderOf z) = v₂(orderOf (z mod p))`. -/
theorem v2_orderOf_prime_pow_eq {p e : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (he : 1 ≤ e) (z : (ZMod (p ^ e))ˣ) :
    v2 (orderOf z) =
      v2 (orderOf (Units.map (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).toMonoidHom z)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let π := Units.map (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).toMonoidHom
  set o_pe := orderOf z
  set o_p := orderOf (π z)
  have ho_p_dvd : o_p ∣ o_pe := orderOf_map_dvd π z
  have hu_ker : z ^ o_p ∈ MonoidHom.ker π := by
    rw [MonoidHom.mem_ker, map_pow]
    exact pow_orderOf_eq_one (π z)
  have hu_pow : (⟨z ^ o_p, hu_ker⟩ : MonoidHom.ker π) ^ (p ^ (e - 1)) = 1 := by
    let : Fintype (MonoidHom.ker π) := Fintype.ofFinite _
    rw [← card_ker_units_prime_pow hp he, Nat.card_eq_fintype_card]
    exact pow_card_eq_one (x := (⟨z ^ o_p, hu_ker⟩ : MonoidHom.ker π))
  have hz_pow : z ^ (o_p * p ^ (e - 1)) = 1 := by
    rw [pow_mul]
    exact congrArg Subtype.val hu_pow
  have ho_pe_dvd : o_pe ∣ o_p * p ^ (e - 1) := orderOf_dvd_of_pow_eq_one hz_pow
  have ho_p_ne : o_p ≠ 0 := (orderOf_pos (π z)).ne'
  have ho_pe_ne : o_pe ≠ 0 := (orderOf_pos z).ne'
  have hodd_pow : Odd (p ^ (e - 1)) := hp_odd.pow
  have hle1 : v2 o_p ≤ v2 o_pe := v2_le_of_dvd ho_pe_ne ho_p_dvd
  have hle2 : v2 o_pe ≤ v2 (o_p * p ^ (e - 1)) :=
    v2_le_of_dvd (mul_ne_zero ho_p_ne (pow_ne_zero _ hp.ne_zero)) ho_pe_dvd
  rw [v2_mul ho_p_ne (pow_ne_zero _ hp.ne_zero), v2_of_odd hodd_pow, add_zero] at hle2
  exact le_antisymm hle2 hle1

/-! ### 6. QR/QNR Asymmetric Order Lemma -/

/-- In `(ZMod p)ˣ` for an odd prime `p`, a quadratic non-residue (`legendreSym p z = -1`)
    has maximal 2-adic order valuation `v₂(orderOf z) = v₂(p - 1)`. -/
theorem v2_orderOf_eq_of_legendre_neg_one {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (z : (ZMod p)ˣ) (hleg : legendreSym p (z.val.val : ℤ) = -1) :
    v2 (orderOf z) = v2 (p - 1) := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have htwo_le : 2 ≤ p := hp.two_le
  have hp1_even : Even (p - 1) := by
    have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
    rcases hp_odd' with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hp1_ne : p - 1 ≠ 0 := by omega
  -- `orderOf z ∣ p - 1` by Lagrange's theorem
  have hdvd_p1 : orderOf z ∣ p - 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rw [← hcard]
    exact orderOf_dvd_card
  have hle : v2 (orderOf z) ≤ v2 (p - 1) := v2_le_of_dvd hp1_ne hdvd_p1
  -- Euler's criterion: `z ^ (p / 2) = -1 ≠ 1`
  have hz_half : (z ^ (p / 2) : (ZMod p)ˣ) ≠ 1 := by
    intro h1
    have hcast : ((z.val.val : ℤ) : ZMod p) ^ (p / 2) = 1 := by
      have hv : ((z.val.val : ℤ) : ZMod p) = (z : ZMod p) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hv]
      simpa using congrArg Units.val h1
    have heuler := legendreSym.eq_pow p (z.val.val : ℤ)
    rw [hleg, hcast] at heuler
    -- `(-1 : ZMod p) = 1` implies `2 = 0` in `ZMod p`, contradicting `p ≠ 2`
    have h20 : (2 : ZMod p) = 0 := by
      have h' : (-1 : ZMod p) = 1 := by simpa using heuler
      linear_combination -h'
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by norm_num) hp2
    omega
  -- Hence `¬ orderOf z ∣ p / 2`, where `p - 1 = 2 * (p / 2)`
  have hndvd : ¬ orderOf z ∣ p / 2 := fun h => hz_half (orderOf_dvd_iff_pow_eq_one.mp h)
  have hhalf_eq : 2 * (p / 2) = p - 1 := by
    rcases hp1_even with ⟨k, hk⟩; omega
  have hhalf_ne : p / 2 ≠ 0 := by
    rcases hp1_even with ⟨k, hk⟩; omega
  have hv_p1 : v2 (p - 1) = v2 (p / 2) + 1 := by
    rw [← hhalf_eq, v2_mul (by norm_num) hhalf_ne]
    have h2 : v2 2 = 1 := by simpa using v2_two_pow 1
    omega
  -- If `v2 (orderOf z) < v2 (p - 1)`, then `v2 (orderOf z) ≤ v2 (p / 2)` and all odd prime
  -- factors divide `p / 2`, contradicting `¬ orderOf z ∣ p / 2`!
  by_contra hne
  have hlt : v2 (orderOf z) < v2 (p - 1) := lt_of_le_of_ne hle hne
  apply hndvd
  rw [← Nat.factorization_le_iff_dvd (orderOf_pos z).ne' hhalf_ne]
  intro q
  by_cases hq2 : q = 2
  · subst hq2
    change v2 (orderOf z) ≤ v2 (p / 2)
    omega
  · have hq_le := (Nat.factorization_le_iff_dvd (orderOf_pos z).ne' hp1_ne).mpr hdvd_p1 q
    rw [← hhalf_eq, Nat.factorization_mul (by norm_num) hhalf_ne, add_apply] at hq_le
    have h2q : (2 : ℕ).factorization q = 0 := by
      rw [Nat.Prime.factorization Nat.prime_two]
      exact Finsupp.single_eq_of_ne hq2
    omega

/-- In `(ZMod q)ˣ` for an odd prime `q`, a quadratic residue (`legendreSym q z = 1`)
    has strictly smaller 2-adic order valuation `v₂(orderOf z) < v₂(q - 1)`. -/
theorem v2_orderOf_lt_of_legendre_one {q : ℕ} [Fact q.Prime] (hq_odd : q ≠ 2)
    (z : (ZMod q)ˣ) (hleg : legendreSym q (z.val.val : ℤ) = 1) :
    v2 (orderOf z) < v2 (q - 1) := by
  have hq : Nat.Prime q := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have htwo_le : 2 ≤ q := hq.two_le
  have hq1_even : Even (q - 1) := by
    have hq_odd' : Odd q := hq.odd_of_ne_two hq_odd
    rcases hq_odd' with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hhalf_eq : 2 * (q / 2) = q - 1 := by
    rcases hq1_even with ⟨k, hk⟩; omega
  have hhalf_ne : q / 2 ≠ 0 := by
    rcases hq1_even with ⟨k, hk⟩; omega
  -- Euler's criterion: `z ^ (q / 2) = 1`
  have hz_half : z ^ (q / 2) = 1 := by
    apply Units.ext
    have heuler := legendreSym.eq_pow q (z.val.val : ℤ)
    rw [hleg] at heuler
    have hv : ((z.val.val : ℤ) : ZMod q) = (z : ZMod q) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hv] at heuler
    simpa using heuler.symm
  have hdvd : orderOf z ∣ q / 2 := orderOf_dvd_of_pow_eq_one hz_half
  have hle : v2 (orderOf z) ≤ v2 (q / 2) := v2_le_of_dvd hhalf_ne hdvd
  have hv_q1 : v2 (q - 1) = v2 (q / 2) + 1 := by
    rw [← hhalf_eq, v2_mul (by norm_num) hhalf_ne]
    have h2 : v2 2 = 1 := by simpa using v2_two_pow 1
    omega
  omega

/-- **QR/QNR Asymmetric Order Lemma:**
    For odd primes `p, q` with `v₂(p - 1) ≥ v₂(q - 1)`, if `z_p ∈ (ZMod p)ˣ` is a
    quadratic non-residue (`(z_p/p) = -1`) and `z_q ∈ (ZMod q)ˣ` is a quadratic
    residue (`(z_q/q) = +1`), then `v₂(orderOf z_p) > v₂(orderOf z_q)`. -/
theorem qr_qnr_v2_order_gt {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : p ≠ 2) (hq_odd : q ≠ 2)
    (hv2_ge : v2 (q - 1) ≤ v2 (p - 1))
    (z_p : (ZMod p)ˣ) (z_q : (ZMod q)ˣ)
    (hleg_p : legendreSym p (z_p.val.val : ℤ) = -1)
    (hleg_q : legendreSym q (z_q.val.val : ℤ) = 1) :
    v2 (orderOf z_q) < v2 (orderOf z_p) := by
  have hp_eq := v2_orderOf_eq_of_legendre_neg_one hp_odd z_p hleg_p
  have hq_lt := v2_orderOf_lt_of_legendre_one hq_odd z_q hleg_q
  omega

/-- **Non-Squarefree QR/QNR Asymmetric Splitting Theorem (Full Pillar 1 Assembly):**
    For ANY composite `N` divisible by prime powers `p^a ∣ N` and `q^b ∣ N` (`a, b ≥ 1`)
    of odd primes `p, q` with `v₂(p - 1) ≥ v₂(q - 1)`, and ANY `z₀ : (ZMod N)ˣ`
    satisfying `z₀ ^ E = 1` (`E > 0`, e.g. `E = 2 * C * D₀` from `two_field_ray_class_congruence`),
    if `legendreSym p (z₀ mod p) = -1` and `legendreSym q (z₀ mod q) = 1`, then:
    1. `v₂(orderOf (z₀ mod p^a)) > v₂(orderOf (z₀ mod q^b))` (unconditionally, even for
       non-squarefree `a > 1` or `b > 1`!), and
    2. Repeatedly squaring `z₀ ^ (stripTwo E).2` mod `N` deterministically produces a
       **non-trivial divisor `1 < g < N`, `g ∣ N`**! -/
theorem nonsquarefree_qr_qnr_mobius_splitting
    {N p q a b E : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : p ≠ 2) (hq_odd : q ≠ 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpa_dvd : p ^ a ∣ N) (hqb_dvd : q ^ b ∣ N)
    (hN_pos : 0 < N) (hE_pos : 0 < E)
    (hv2_ge : v2 (q - 1) ≤ v2 (p - 1))
    (z₀ : (ZMod N)ˣ) (hkill : z₀ ^ E = 1)
    (hleg_p : legendreSym p
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self p (by omega : a ≠ 0)) hpa_dvd)
        (ZMod p)).toMonoidHom z₀).val.val : ℤ) = -1)
    (hleg_q : legendreSym q
      ((Units.map (ZMod.castHom (dvd_trans (dvd_pow_self q (by omega : b ≠ 0)) hqb_dvd)
        (ZMod q)).toMonoidHom z₀).val.val : ℤ) = 1) :
    let s := (stripTwo E).1
    let E_odd := (stripTwo E).2
    ∃ k < s,
      let x : ZMod N := ((z₀ ^ E_odd) ^ (2 ^ k) : (ZMod N)ˣ)
      let g := Nat.gcd (x.val - 1) N
      1 < g ∧ g < N ∧ g ∣ N := by
  have hp : Nat.Prime p := Fact.out
  have hq : Nat.Prime q := Fact.out
  have hpa_gt : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
  have hqb_gt : 1 < q ^ b := one_lt_pow₀ hq.one_lt (by omega)
  have hinv_p := v2_orderOf_prime_pow_eq hp (hp.odd_of_ne_two hp_odd) ha
    (Units.map (ZMod.castHom hpa_dvd (ZMod (p ^ a))).toMonoidHom z₀)
  have hinv_q := v2_orderOf_prime_pow_eq hq (hq.odd_of_ne_two hq_odd) hb
    (Units.map (ZMod.castHom hqb_dvd (ZMod (q ^ b))).toMonoidHom z₀)
  have hcomp_p : Units.map (ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)).toMonoidHom
      (Units.map (ZMod.castHom hpa_dvd (ZMod (p ^ a))).toMonoidHom z₀) =
      Units.map (ZMod.castHom (dvd_trans (dvd_pow_self p (by omega : a ≠ 0)) hpa_dvd)
        (ZMod p)).toMonoidHom z₀ := by
    apply Units.ext
    change ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
      (ZMod.castHom hpa_dvd (ZMod (p ^ a)) (z₀ : ZMod N)) = _
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
    rfl
  have hcomp_q : Units.map (ZMod.castHom (dvd_pow_self q (by omega : b ≠ 0)) (ZMod q)).toMonoidHom
      (Units.map (ZMod.castHom hqb_dvd (ZMod (q ^ b))).toMonoidHom z₀) =
      Units.map (ZMod.castHom (dvd_trans (dvd_pow_self q (by omega : b ≠ 0)) hqb_dvd)
        (ZMod q)).toMonoidHom z₀ := by
    apply Units.ext
    change ZMod.castHom (dvd_pow_self q (by omega : b ≠ 0)) (ZMod q)
      (ZMod.castHom hqb_dvd (ZMod (q ^ b)) (z₀ : ZMod N)) = _
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
    rfl
  rw [hcomp_p] at hinv_p
  rw [hcomp_q] at hinv_q
  have hgt := qr_qnr_v2_order_gt hp_odd hq_odd hv2_ge _ _ hleg_p hleg_q
  have hne : v2 (orderOf (Units.map (ZMod.castHom hpa_dvd (ZMod (p ^ a))).toMonoidHom z₀)) ≠
             v2 (orderOf (Units.map (ZMod.castHom hqb_dvd (ZMod (q ^ b))).toMonoidHom z₀)) := by
    omega
  exact mobius_odd_part_splitting hpa_gt hqb_gt hpa_dvd hqb_dvd hN_pos hE_pos z₀ hkill hne

/-- **Complete Two-Field B1 Ray Class Group Factoring Theorem (End-to-End Pillar 1):**
    Composes `two_field_ray_class_congruence`, `v2_orderOf_prime_pow_eq`,
    `qr_qnr_v2_order_gt`, and `mobius_odd_part_splitting`:
    from the exact two-field unit-elimination equations
      `(u₁ * γ₀^(-D₀))^C * ∏ ε₁_j^(p_j) = ±1` and `u₂^C * ∏ ε₂_j^(p_j) = ±1`
    under ring homomorphisms `φ₁ : R₁ →+* ZMod N`, `φ₂ : R₂ →+* ZMod N` agreeing on `u`
    and `ε_j`, for ANY odd composite `N = p^a * q^b * M'` (`a, b ≥ 1`, `p, q` odd primes
    with `v₂(p - 1) ≥ v₂(q - 1)`) and target `z₀ = φ₁(γ₀)` with `(z₀/p) = -1, (z₀/q) = +1`,
    stripping powers of 2 from `E = 2 * C * D₀` (`C, D₀ > 0`) and repeatedly squaring
    `z₀ ^ (stripTwo (2 * C * D₀)).2` mod `N` deterministically outputs a non-trivial
    divisor `1 < g < N`, `g ∣ N`. -/
theorem two_field_b1_end_to_end_splitting
    {N p q a b M' r C D₀ : ℕ} [Fact p.Prime] [Fact q.Prime]
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (hp_odd : p ≠ 2) (hq_odd : q ≠ 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hM'_pos : 0 < M')
    (hN_eq : N = p ^ a * q ^ b * M')
    (hC_pos : 0 < C) (hD0_pos : 0 < D₀)
    (hv2_ge : v2 (q - 1) ≤ v2 (p - 1))
    (φ₁ : R₁ →+* ZMod N) (φ₂ : R₂ →+* ZMod N)
    (u₁ γ₀ : R₁ˣ) (u₂ : R₂ˣ)
    (ε₁ : Fin r → R₁ˣ) (ε₂ : Fin r → R₂ˣ)
    (p_exp : Fin r → ℤ)
    (hu_eq : φ₁ (u₁ : R₁) = φ₂ (u₂ : R₂))
    (hε_eq : ∀ j : Fin r, φ₁ (ε₁ j : R₁) = φ₂ (ε₂ j : R₂))
    (hfield1 : ((u₁ * γ₀ ^ (-(D₀ : ℤ))) ^ C * ∏ j : Fin r, (ε₁ j) ^ (p_exp j) : R₁ˣ) = 1 ∨
               ((u₁ * γ₀ ^ (-(D₀ : ℤ))) ^ C * ∏ j : Fin r, (ε₁ j) ^ (p_exp j) : R₁ˣ) = -1)
    (hfield2 : (u₂ ^ C * ∏ j : Fin r, (ε₂ j) ^ (p_exp j) : R₂ˣ) = 1 ∨
               (u₂ ^ C * ∏ j : Fin r, (ε₂ j) ^ (p_exp j) : R₂ˣ) = -1)
    (hleg_p : legendreSym p
      ((Units.map (ZMod.castHom
        (dvd_trans (dvd_pow_self p (by omega : a ≠ 0))
          (⟨q ^ b * M', by rw [hN_eq]; ring⟩ : p ^ a ∣ N))
        (ZMod p)).toMonoidHom (Units.map φ₁.toMonoidHom γ₀)).val.val : ℤ) = -1)
    (hleg_q : legendreSym q
      ((Units.map (ZMod.castHom
        (dvd_trans (dvd_pow_self q (by omega : b ≠ 0))
          (⟨p ^ a * M', by rw [hN_eq]; ring⟩ : q ^ b ∣ N))
        (ZMod q)).toMonoidHom (Units.map φ₁.toMonoidHom γ₀)).val.val : ℤ) = 1) :
    let z₀ : (ZMod N)ˣ := Units.map φ₁.toMonoidHom γ₀
    let E := 2 * C * D₀
    ∃ k < (stripTwo E).1,
      let x : ZMod N := ((z₀ ^ (stripTwo E).2) ^ (2 ^ k) : (ZMod N)ˣ)
      let g := Nat.gcd (x.val - 1) N
      1 < g ∧ g < N ∧ g ∣ N := by
  have hp : Nat.Prime p := Fact.out
  have hq : Nat.Prime q := Fact.out
  have hpa_dvd : p ^ a ∣ N := ⟨q ^ b * M', by rw [hN_eq]; ring⟩
  have hqb_dvd : q ^ b ∣ N := ⟨p ^ a * M', by rw [hN_eq]; ring⟩
  have hN_pos : 0 < N := by
    rw [hN_eq]
    have : 0 < p ^ a := pow_pos hp.pos a
    have : 0 < q ^ b := pow_pos hq.pos b
    positivity
  have hE_pos : 0 < 2 * C * D₀ := by positivity
  have hkill := two_field_ray_class_congruence φ₁ φ₂ u₁ γ₀ u₂ ε₁ ε₂ C D₀ p_exp
    hu_eq hε_eq hfield1 hfield2
  exact nonsquarefree_qr_qnr_mobius_splitting hp_odd hq_odd ha hb hpa_dvd hqb_dvd
    hN_pos hE_pos hv2_ge (Units.map φ₁.toMonoidHom γ₀) hkill hleg_p hleg_q

end WorstCaseL13
