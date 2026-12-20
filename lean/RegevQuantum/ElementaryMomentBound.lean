/-
  RegevQuantum/ElementaryMomentBound.lean
  ====================================================================
  Pillar 1 of Paper #6:
  The 5-Line Zero-L-Function 2k-th Moment Lemma & Pilatte Lemma 3.4.

    1. **Unique Prime Factorization Tuple-Collision Bound (`≤ k! |P|^k`):**
       - `multiset_prime_prod_eq`: two multisets of primes with equal product are equal.
       - `prime_tuple_prod_eq_iff_perm`: two `k`-tuples of primes have equal product
         iff they differ by a permutation `σ : Equiv.Perm (Fin k)`.
       - `card_prime_tuple_collisions_le`: exact integer collision count over `P^k × P^k`
         is `≤ k! * |P|^k`.
    2. **Strict `X ^ k < N` Congruence-to-Integer Lift (`prod_zmod_eq_implies_nat_eq`):**
       - When every `p ∈ P` satisfies `p ≤ X` and `X ^ k < N`, equality of `k`-fold
         products modulo `N` implies exact equality in `ℕ`.
    3. **Exact Character-Orthogonality `2k`-th Moment Identity & 5-Line Upper Bound:**
       - `dirichlet_moment_2k_exact_eq`: exact identity over all `φ(N)` Dirichlet
         characters `χ : DirichletCharacter ℂ N`.
       - `dirichlet_moment_2k_bound`: the 5-line zero-`L`-function bound
           `∑ χ, (‖∑ p ∈ P, χ p‖ / |P|)^(2k) ≤ φ(N) * k! / |P|^k`.
       - `badChars_card_le`: Markov bad-character set bound
           `|E_V| ≤ φ(N) * k! / (|P|^k * V^(2k))`.
    4. **Unified Pilatte Lemma 3.4 (`M_*` Subgroup Bound):**
       - Works uniformly for both fixed `d = ⌈√(ln N)⌉` and rebalanced
         `d = ⌈√(ln N / ln ln N)⌉`, proving both `M_*^(α₀ d) ≤ φ(N)` and
         `K(M_* h) / K(M_*) ≤ h^(α₀ d)` for every `h ≥ 1`.
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace RegevQuantum

/-! ### 1. Unique Prime Factorization & Permutation Collision Bound (`≤ k! |P|^k`) -/

/-- If a prime `a` divides the product of a multiset `t : Multiset ℕ`, then `a` divides some element of `t`. -/
private theorem nat_prime_dvd_multiset_prod {a : ℕ} (ha : Nat.Prime a) :
    ∀ t : Multiset ℕ, a ∣ t.prod → ∃ b ∈ t, a ∣ b := by
  intro t
  induction t using Multiset.induction_on with
  | empty =>
    intro h
    rw [Multiset.prod_zero] at h
    exact absurd (Nat.eq_one_of_dvd_one h) ha.ne_one
  | cons x s ih =>
    intro h
    rw [Multiset.prod_cons] at h
    rcases ha.dvd_mul.mp h with hax | has
    · exact ⟨x, Multiset.mem_cons_self x s, hax⟩
    · rcases ih has with ⟨b, hbs, hab⟩
      exact ⟨b, Multiset.mem_cons_of_mem hbs, hab⟩

/-- Two multisets of natural-number primes having the same product are equal. -/
theorem multiset_prime_prod_eq :
    ∀ s t : Multiset ℕ,
      (∀ p ∈ s, Nat.Prime p) → (∀ p ∈ t, Nat.Prime p) → s.prod = t.prod → s = t := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro t _ ht hprod
    rw [Multiset.prod_zero] at hprod
    by_contra ht0
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm ht0)
    have hdvd : p ∣ t.prod := Multiset.dvd_prod hp
    rw [← hprod] at hdvd
    exact (ht p hp).ne_one (Nat.eq_one_of_dvd_one hdvd)
  | cons a s ih =>
    intro t hs ht hprod
    have ha : Nat.Prime a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.prod_cons] at hprod
    have hadvd : a ∣ t.prod := ⟨s.prod, hprod.symm⟩
    obtain ⟨b, hbt, hab⟩ := nat_prime_dvd_multiset_prod ha t hadvd
    have hb : Nat.Prime b := ht b hbt
    have heq : a = b := (Nat.prime_dvd_prime_iff_eq ha hb).mp hab
    subst heq
    classical
    have ht_cons : a ::ₘ t.erase a = t := Multiset.cons_erase hbt
    have hprod' : s.prod = (t.erase a).prod := by
      have h1 : a * s.prod = a * (t.erase a).prod := by
        calc
          a * s.prod = t.prod := hprod
          _ = (a ::ₘ t.erase a).prod := by rw [ht_cons]
          _ = a * (t.erase a).prod := Multiset.prod_cons a (t.erase a)
      exact Nat.eq_of_mul_eq_mul_left ha.pos h1
    have ht' : ∀ p ∈ t.erase a, Nat.Prime p := fun p hp =>
      ht p (Multiset.mem_of_mem_erase hp)
    rw [← ht_cons, ih (t.erase a) hs' ht' hprod']

/-- Two functions `p, q : Fin k → α` induce the same multiset of values iff `q = p ∘ σ`
    for some permutation `σ : Equiv.Perm (Fin k)`. -/
theorem fin_map_multiset_eq_iff_perm {α : Type*} [DecidableEq α] {k : ℕ}
    (p q : Fin k → α) :
    Finset.univ.val.map p = Finset.univ.val.map q ↔ ∃ σ : Equiv.Perm (Fin k), q = p ∘ σ := by
  constructor
  · intro hmap
    have hcard : ∀ a : α, Fintype.card {i : Fin k // q i = a} = Fintype.card {i : Fin k // p i = a} := by
      intro a
      have hcnt := congrArg (Multiset.count a) hmap
      have hcount_eq : ∀ f : Fin k → α,
          Multiset.count a (Finset.univ.val.map f) = Fintype.card {i : Fin k // f i = a} := by
        intro f
        rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def]
        congr 1
        simp only [Finset.filter_val, eq_comm]
      rw [hcount_eq p, hcount_eq q] at hcnt
      exact hcnt.symm
    let e : ∀ a : α, {i : Fin k // q i = a} ≃ {i : Fin k // p i = a} :=
      fun a => Fintype.equivOfCardEq (hcard a)
    let σ : Equiv.Perm (Fin k) :=
      (Equiv.sigmaFiberEquiv q).symm.trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv p))
    refine ⟨σ, ?_⟩
    funext i
    change q i = p ((Equiv.sigmaFiberEquiv p) ((Equiv.sigmaCongrRight e) ((Equiv.sigmaFiberEquiv q).symm i)))
    have h1 : (Equiv.sigmaFiberEquiv q).symm i = ⟨q i, ⟨i, rfl⟩⟩ := rfl
    rw [h1]
    simp only [Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
    exact (e (q i) ⟨i, rfl⟩).2.symm
  · rintro ⟨σ, rfl⟩
    have hperm : Finset.univ.val.map (σ : Fin k → Fin k) = (Finset.univ : Finset (Fin k)).val := by
      simp
    rw [← Multiset.map_map, hperm]

/-- Two `k`-tuples of primes have the same product in `ℕ` iff one is a permutation of the other. -/
theorem prime_tuple_prod_eq_iff_perm {k : ℕ} (p q : Fin k → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hq : ∀ i, Nat.Prime (q i)) :
    (∏ i : Fin k, p i) = (∏ i : Fin k, q i) ↔ ∃ σ : Equiv.Perm (Fin k), q = p ∘ σ := by
  rw [← fin_map_multiset_eq_iff_perm]
  constructor
  · intro hprod
    apply multiset_prime_prod_eq
    · intro x hx
      rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact hp i
    · intro x hx
      rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact hq i
    · simpa [Finset.prod_eq_multiset_prod] using hprod
  · intro hmap
    simpa [Finset.prod_eq_multiset_prod] using congrArg Multiset.prod hmap

/-- Number of colliding pairs `(p, q) ∈ P^k × P^k` with `∏ p_i = ∏ q_i` in `ℕ`. -/
def primeCollisionCount (P : Finset ℕ) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin k → P) × (Fin k → P))).filter
    fun pq => (∏ i : Fin k, (pq.1 i : ℕ)) = (∏ i : Fin k, (pq.2 i : ℕ))).card

/-- **Combinatorial Heart of the 5-Line Lemma:**
    For any finite set `P` of primes and any `k : ℕ`, the exact number of colliding
    pairs `(p, q) ∈ P^k × P^k` with `∏ p_i = ∏ q_i` is at most `k! · |P|^k`. -/
theorem card_prime_tuple_collisions_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (k : ℕ) :
    primeCollisionCount P k ≤ Nat.factorial k * P.card ^ k := by
  unfold primeCollisionCount
  have hfib :
      ((Finset.univ : Finset ((Fin k → P) × (Fin k → P))).filter
        fun pq => (∏ i : Fin k, (pq.1 i : ℕ)) = (∏ i : Fin k, (pq.2 i : ℕ))).card =
      ∑ p : Fin k → P,
        ((Finset.univ : Finset (Fin k → P)).filter
          fun q => (∏ i : Fin k, (p i : ℕ)) = (∏ i : Fin k, (q i : ℕ))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1
    ext p
    rw [Finset.card_filter]
  rw [hfib]
  have hbound : ∀ p : Fin k → P,
      ((Finset.univ : Finset (Fin k → P)).filter
        fun q => (∏ i : Fin k, (p i : ℕ)) = (∏ i : Fin k, (q i : ℕ))).card ≤ Nat.factorial k := by
    intro p
    let img : Finset (Fin k → P) := Finset.univ.image (fun σ : Equiv.Perm (Fin k) => p ∘ σ)
    have hsub :
        ((Finset.univ : Finset (Fin k → P)).filter
          fun q => (∏ i : Fin k, (p i : ℕ)) = (∏ i : Fin k, (q i : ℕ))) ⊆ img := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hperm := (prime_tuple_prod_eq_iff_perm (fun i => (p i : ℕ)) (fun i => (q i : ℕ))
        (fun i => hP _ (p i).2) (fun i => hP _ (q i).2)).mp hq
      rcases hperm with ⟨σ, hσ⟩
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨σ, ?_⟩
      funext i
      exact Subtype.ext (congrFun hσ i).symm
    calc
      ((Finset.univ : Finset (Fin k → P)).filter _).card
          ≤ img.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
      _ = Nat.factorial k := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc
    ∑ p : Fin k → P,
        ((Finset.univ : Finset (Fin k → P)).filter
          fun q => (∏ i : Fin k, (p i : ℕ)) = (∏ i : Fin k, (q i : ℕ))).card
        ≤ ∑ _p : Fin k → P, Nat.factorial k := Finset.sum_le_sum (fun p _ => hbound p)
    _ = Fintype.card (Fin k → P) * Nat.factorial k := by simp
    _ = Nat.factorial k * P.card ^ k := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, mul_comm]

/-! ### 2. Strict `X ^ k < N` Congruence-to-Integer Lift -/

/-- When `X ^ k < N` and every entry of `p, q : Fin k → ℕ` is `≤ X`, equality of
    `k`-fold products in `ZMod N` forces exact equality in `ℕ`. -/
theorem prod_zmod_eq_implies_nat_eq {N X k : ℕ} (hXk : X ^ k < N)
    (p q : Fin k → ℕ) (hp : ∀ i, p i ≤ X) (hq : ∀ i, q i ≤ X)
    (hmod : (∏ i : Fin k, (p i : ZMod N)) = (∏ i : Fin k, (q i : ZMod N))) :
    (∏ i : Fin k, p i) = (∏ i : Fin k, q i) := by
  have hp_lt : (∏ i : Fin k, p i) < N := by
    calc
      (∏ i : Fin k, p i) ≤ ∏ _i : Fin k, X := Finset.prod_le_prod (fun i _ => hp i)
      _ = X ^ k := by simp
      _ < N := hXk
  have hq_lt : (∏ i : Fin k, q i) < N := by
    calc
      (∏ i : Fin k, q i) ≤ ∏ _i : Fin k, X := Finset.prod_le_prod (fun i _ => hq i)
      _ = X ^ k := by simp
      _ < N := hXk
  have hcast : ((∏ i : Fin k, p i : ℕ) : ZMod N) = ((∏ i : Fin k, q i : ℕ) : ZMod N) := by
    simpa [Nat.cast_prod] using hmod
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hp_lt, ZMod.val_natCast_of_lt hq_lt] at hval

/-! ### 3. The 5-Line Zero-`L`-Function `2k`-th Moment Theorem over `DirichletCharacter ℂ N` -/

/-- Product of units over a finset is a unit. -/
private theorem isUnit_finset_prod {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M)
    (hf : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Real power distributes over a finset product of nonnegative reals. -/
private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (α : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow ha0 ht0, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- For any Dirichlet character `χ : DirichletCharacter ℂ N` and any unit `a : ZMod N`,
    `star (χ a) = χ a⁻¹`. -/
theorem dirichlet_star_eq_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) :
    star (χ a) = χ a⁻¹ := by
  obtain ⟨u, rfl⟩ := ha
  have hpow : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← map_pow]
    have hu : (u : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [hu, map_one]
  have hnorm_pow : ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos
  have hnorm : ‖χ (u : ZMod N)‖ = 1 := by
    have hnn : 0 ≤ ‖χ (u : ZMod N)‖ := norm_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ < 1 ^ Fintype.card (ZMod N)ˣ :=
        pow_lt_pow_left₀ hlt hnn hcard_pos.ne'
      rw [hnorm_pow, one_pow] at h1
      exact lt_irrefl _ h1
    · have h1 : 1 ^ Fintype.card (ZMod N)ˣ < ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ :=
        pow_lt_pow_left₀ hgt zero_le_one hcard_pos.ne'
      rw [hnorm_pow, one_pow] at h1
      exact lt_irrefl _ h1
  have hmul_star : star (χ (u : ZMod N)) * χ (u : ZMod N) = 1 := by
    have hns : Complex.normSq (χ (u : ZMod N)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [mul_comm]
    have hmc : χ (u : ZMod N) * star (χ (u : ZMod N)) = (Complex.normSq (χ (u : ZMod N)) : ℂ) :=
      Complex.mul_conj (χ (u : ZMod N))
    rw [hmc, hns, Complex.ofReal_one]
  have hmul_inv : χ (u : ZMod N)⁻¹ * χ (u : ZMod N) = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit (u : ZMod N) u.isUnit, map_one]
  have hne0 : χ (u : ZMod N) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact mul_right_cancel₀ hne0 (hmul_star.trans hmul_inv.symm)

/-- Algebraic expansion `((‖z‖ : ℂ) ^ (2 * k)) = z ^ k * star (z ^ k)` in `ℂ`. -/
theorem complex_norm_pow_two_mul (z : ℂ) (k : ℕ) :
    ((‖z‖ ^ (2 * k) : ℝ) : ℂ) = z ^ k * star (z ^ k) := by
  have h1 : (‖z‖ : ℝ) ^ (2 * k) = (‖z ^ k‖ : ℝ) ^ 2 := by
    rw [norm_pow, ← pow_mul, mul_comm]
  rw [h1, ← Complex.normSq_eq_norm_sq]
  exact (Complex.mul_conj (z ^ k)).symm

/-- **Exact Character-Orthogonality `2k`-th Moment Identity:**
    For any `N ≥ 1`, any `k : ℕ`, and any finite set `P` of primes `≤ X` coprime to `N`
    with `X ^ k < N`,
      `∑ χ : DirichletCharacter ℂ N, ‖∑ p ∈ P, χ p‖ ^ (2 * k) = φ(N) · primeCollisionCount P k`. -/
theorem dirichlet_moment_2k_exact_eq {N X k : ℕ} [NeZero N] (hXk : X ^ k < N)
    (P : Finset ℕ) (hP_le : ∀ p ∈ P, p ≤ X)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p N) :
    ∑ χ : DirichletCharacter ℂ N, ‖∑ p ∈ P, χ (p : ZMod N)‖ ^ (2 * k) =
      (N.totient : ℝ) * (primeCollisionCount P k : ℝ) := by
  -- Prove the equality in ℂ and take real parts.
  have hC :
      ((∑ χ : DirichletCharacter ℂ N, ‖∑ p ∈ P, χ (p : ZMod N)‖ ^ (2 * k) : ℝ) : ℂ) =
      ((N.totient : ℝ) * (primeCollisionCount P k : ℝ) : ℂ) := by
    push_cast
    have hstep1 :
        ∑ χ : DirichletCharacter ℂ N, ((‖∑ p ∈ P, χ (p : ZMod N)‖ : ℂ) ^ (2 * k)) =
        ∑ χ : DirichletCharacter ℂ N,
          ∑ pq : (Fin k → P) × (Fin k → P),
            χ (∏ i : Fin k, ((pq.2 i : ℕ) : ZMod N))⁻¹ *
              χ (∏ i : Fin k, ((pq.1 i : ℕ) : ZMod N)) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hnorm_c : ((‖∑ p ∈ P, χ (p : ZMod N)‖ : ℂ) ^ (2 * k)) =
          (∑ p ∈ P, χ (p : ZMod N)) ^ k * star ((∑ p ∈ P, χ (p : ZMod N)) ^ k) := by
        simpa [Complex.ofReal_pow] using complex_norm_pow_two_mul (∑ p ∈ P, χ (p : ZMod N)) k
      rw [hnorm_c]
      have hpow_expand : (∑ p ∈ P, χ (p : ZMod N)) ^ k =
          ∑ t : Fin k → P, χ (∏ i : Fin k, ((t i : ℕ) : ZMod N)) := by
        have hcoe : (∑ p ∈ P, χ (p : ZMod N)) = ∑ p : P, χ ((p : ℕ) : ZMod N) :=
          (Finset.sum_coe_sort P (fun p => χ (p : ZMod N))).symm
        rw [hcoe, Fintype.sum_pow]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_prod]
      rw [hpow_expand, star_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun pq _ => ?_
      have hunit : IsUnit (∏ i : Fin k, ((pq.2 i : ℕ) : ZMod N)) :=
        isUnit_finset_prod Finset.univ _ fun i _ =>
          (ZMod.isUnit_iff_coprime (pq.2 i : ℕ) N).mpr (hP_cop _ (pq.2 i).2)
      rw [dirichlet_star_eq_inv χ hunit, mul_comm]
    rw [hstep1, Finset.sum_comm]
    have hstep2 :
        ∑ pq : (Fin k → P) × (Fin k → P),
          ∑ χ : DirichletCharacter ℂ N,
            χ (∏ i : Fin k, ((pq.2 i : ℕ) : ZMod N))⁻¹ *
              χ (∏ i : Fin k, ((pq.1 i : ℕ) : ZMod N)) =
        ∑ pq : (Fin k → P) × (Fin k → P),
          if (∏ i : Fin k, (pq.1 i : ℕ)) = (∏ i : Fin k, (pq.2 i : ℕ)) then
            (N.totient : ℂ)
          else 0 := by
      refine Finset.sum_congr rfl fun pq _ => ?_
      have hunit2 : IsUnit (∏ i : Fin k, ((pq.2 i : ℕ) : ZMod N)) :=
        isUnit_finset_prod Finset.univ _ fun i _ =>
          (ZMod.isUnit_iff_coprime _ N).mpr (hP_cop _ (pq.2 i).2)
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit2]
      have hiff : (∏ i : Fin k, ((pq.2 i : ℕ) : ZMod N)) = (∏ i : Fin k, ((pq.1 i : ℕ) : ZMod N)) ↔
          (∏ i : Fin k, (pq.1 i : ℕ)) = (∏ i : Fin k, (pq.2 i : ℕ)) := by
        constructor
        · intro hmod
          exact prod_zmod_eq_implies_nat_eq hXk
            (fun i => (pq.1 i : ℕ)) (fun i => (pq.2 i : ℕ))
            (fun i => hP_le _ (pq.1 i).2) (fun i => hP_le _ (pq.2 i).2) hmod.symm
        · intro heq
          have h1 : ((∏ i : Fin k, (pq.1 i : ℕ) : ℕ) : ZMod N) =
              ((∏ i : Fin k, (pq.2 i : ℕ) : ℕ) : ZMod N) := by rw [heq]
          simpa [Nat.cast_prod] using h1.symm
      simp only [hiff]
    rw [hstep2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  exact_mod_cast hC

/-- **THE 5-LINE ZERO-`L`-FUNCTION `2k`-TH MOMENT THEOREM (Headline Theorem 1.2a):**
    For any `N ≥ 1`, any `k : ℕ`, and any nonempty finite set `P` of primes `≤ X`
    coprime to `N` with `X ^ k < N`,
      `∑ χ : DirichletCharacter ℂ N, (‖∑ p ∈ P, χ p‖ / |P|) ^ (2 * k) ≤ φ(N) · k! / |P|^k`.
    Zero `L`-functions, zero zero-density estimates, zero Siegel zeros, 100% explicit. -/
theorem dirichlet_moment_2k_bound {N X k : ℕ} [NeZero N] (hXk : X ^ k < N)
    (P : Finset ℕ) (hP_ne : P.Nonempty)
    (hP_prime : ∀ p ∈ P, Nat.Prime p)
    (hP_le : ∀ p ∈ P, p ≤ X)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p N) :
    ∑ χ : DirichletCharacter ℂ N, (‖∑ p ∈ P, χ (p : ZMod N)‖ / (P.card : ℝ)) ^ (2 * k) ≤
      (N.totient : ℝ) * (Nat.factorial k : ℝ) / (P.card : ℝ) ^ k := by
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_ne.card_pos
  have hdiv :
      ∑ χ : DirichletCharacter ℂ N, (‖∑ p ∈ P, χ (p : ZMod N)‖ / (P.card : ℝ)) ^ (2 * k) =
      (∑ χ : DirichletCharacter ℂ N, ‖∑ p ∈ P, χ (p : ZMod N)‖ ^ (2 * k)) / (P.card : ℝ) ^ (2 * k) := by
    simp only [div_pow, ← Finset.sum_div]
  rw [hdiv, dirichlet_moment_2k_exact_eq hXk P hP_le hP_cop]
  have hcoll : (primeCollisionCount P k : ℝ) ≤ (Nat.factorial k : ℝ) * (P.card : ℝ) ^ k := by
    exact_mod_cast card_prime_tuple_collisions_le P hP_prime k
  have hpow2 : (P.card : ℝ) ^ (2 * k) = (P.card : ℝ) ^ k * (P.card : ℝ) ^ k := by
    rw [two_mul, pow_add]
  rw [hpow2]
  have hpk_pos : (0 : ℝ) < (P.card : ℝ) ^ k := pow_pos hP_pos k
  calc
    (N.totient : ℝ) * (primeCollisionCount P k : ℝ) / ((P.card : ℝ) ^ k * (P.card : ℝ) ^ k)
        ≤ (N.totient : ℝ) * ((Nat.factorial k : ℝ) * (P.card : ℝ) ^ k) /
            ((P.card : ℝ) ^ k * (P.card : ℝ) ^ k) := by
          gcongr
    _ = (N.totient : ℝ) * (Nat.factorial k : ℝ) / (P.card : ℝ) ^ k := by
          field_simp [hpk_pos.ne']

/-- **Markov Bad-Character Set Bound (`|E_V|`):**
    For any threshold `V > 0`, the set `E_V = {χ mod N : |E_{p ∈ P}[χ(p)]| > V}` satisfies
      `|E_V| ≤ φ(N) · k! / (|P|^k · V^(2k))`. -/
theorem badChars_card_le {N X k : ℕ} [NeZero N] (hXk : X ^ k < N)
    (P : Finset ℕ) (hP_ne : P.Nonempty)
    (hP_prime : ∀ p ∈ P, Nat.Prime p)
    (hP_le : ∀ p ∈ P, p ≤ X)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p N)
    {V : ℝ} (hV : 0 < V) :
    let E_V := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
      fun χ => V < ‖∑ p ∈ P, χ (p : ZMod N)‖ / (P.card : ℝ)
    (E_V.card : ℝ) ≤
      (N.totient : ℝ) * (Nat.factorial k : ℝ) / ((P.card : ℝ) ^ k * V ^ (2 * k)) := by
  intro E_V
  have hVpow : (0 : ℝ) < V ^ (2 * k) := pow_pos hV (2 * k)
  have hmarkov : (E_V.card : ℝ) * V ^ (2 * k) ≤
      ∑ χ : DirichletCharacter ℂ N, (‖∑ p ∈ P, χ (p : ZMod N)‖ / (P.card : ℝ)) ^ (2 * k) := by
    calc
      (E_V.card : ℝ) * V ^ (2 * k)
          = ∑ _χ ∈ E_V, V ^ (2 * k) := by simp
      _ ≤ ∑ χ ∈ E_V, (‖∑ p ∈ P, χ (p : ZMod N)‖ / (P.card : ℝ)) ^ (2 * k) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          simp only [E_V, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
          exact pow_le_pow_left₀ hV.le hχ.le (2 * k)
      _ ≤ ∑ χ : DirichletCharacter ℂ N, (‖∑ p ∈ P, χ (p : ZMod N)‖ / (P.card : ℝ)) ^ (2 * k) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
  have hmom := dirichlet_moment_2k_bound hXk P hP_ne hP_prime hP_le hP_cop
  have hcomb : (E_V.card : ℝ) * V ^ (2 * k) ≤
      (N.totient : ℝ) * (Nat.factorial k : ℝ) / (P.card : ℝ) ^ k :=
    hmarkov.trans hmom
  rw [le_div_iff₀ (mul_pos (pow_pos (Nat.cast_pos.mpr hP_ne.card_pos) k) hVpow)]
  have h1 := (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hP_ne.card_pos) k)).mp hcomb
  linarith

/-! ### 4. Unified Pilatte Lemma 3.4 (`M_*` Subgroup Bound for Arbitrary Scale) -/

/-- **Unified Pilatte Lemma 3.4 (General Exponent `α > 0`):**
    Let `K : ℕ → ℕ` be a multiplicative kernel-cardinality function (`K(a*b) = K(a)*K(b)`
    for coprime `a, b`, `K(h) ≥ 1`, `K(h) ≤ Φ`), and let `S` be a finite set of primes
    with exponents `m : ℕ → ℕ` chosen maximally so that for every `p ∈ S`,
    `(p : ℝ) ^ (α * m p) ≤ K (p ^ m p)` and for every prime `p` and `e ≥ 1`,
    `(K (p ^ (m p + e)) : ℝ) ≤ (p : ℝ) ^ (α * (m p + e))` (with `m p = 0` for `p ∉ S`).
    Setting `M_* := ∏ p ∈ S, p ^ m p` gives:
      (1) `(M_* : ℝ) ^ α ≤ K M_* ≤ Φ` (so `M_* ≤ Φ^(1/α)`), and
      (2) `(K (M_* * h) : ℝ) / (K M_* : ℝ) ≤ (h : ℝ) ^ α` for every `h ≥ 1`. -/
theorem pilatte_lemma_3_4_bound
    (K : ℕ → ℕ) (hK_one : K 1 = 1)
    (hK_mul : ∀ a b, Nat.Coprime a b → K (a * b) = K a * K b)
    (hK_pos : ∀ n, 1 ≤ n → 0 < K n)
    (Φ : ℕ) (hK_le : ∀ n, K n ≤ Φ)
    (α : ℝ)
    (S : Finset ℕ) (hS_prime : ∀ p ∈ S, Nat.Prime p)
    (m : ℕ → ℕ)
    (hm_zero : ∀ p, p ∉ S → m p = 0)
    (hm_lower : ∀ p, Nat.Prime p → ((p : ℝ) ^ (m p : ℝ)) ^ α ≤ (K (p ^ m p) : ℝ))
    (hm_upper : ∀ p e, Nat.Prime p → 1 ≤ e →
      (K (p ^ (m p + e)) : ℝ) ≤ ((p : ℝ) ^ ((m p + e : ℕ) : ℝ)) ^ α) :
    let M := ∏ p ∈ S, p ^ m p
    ((M : ℝ) ^ α ≤ (Φ : ℝ)) ∧
      (∀ h : ℕ, 1 ≤ h → (K (M * h) : ℝ) / (K M : ℝ) ≤ (h : ℝ) ^ α) := by
  intro M
  have hK_prod : ∀ (T : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ T, Nat.Prime p) →
      K (∏ p ∈ T, p ^ f p) = ∏ p ∈ T, K (p ^ f p) := by
    intro T f hT
    classical
    induction T using Finset.induction_on with
    | empty => simp [hK_one]
    | @insert a T' ha ih =>
      have haP : Nat.Prime a := hT a (Finset.mem_insert_self a T')
      have hT' : ∀ p ∈ T', Nat.Prime p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ T', p ^ f p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact ((Nat.coprime_primes haP (hT' p hp)).mpr hne).pow _ _
      rw [hK_mul _ _ hcop, ih hT']
  have hM_pos : 1 ≤ M := by
    refine Finset.one_le_prod fun p hp => ?_
    exact Nat.one_le_pow _ _ (hS_prime p hp).pos
  have hpart1 : (M : ℝ) ^ α ≤ (Φ : ℝ) := by
    have hM_eq : (M : ℝ) ^ α = ∏ p ∈ S, ((p : ℝ) ^ (m p : ℝ)) ^ α := by
      have hcast : (M : ℝ) = ∏ p ∈ S, ((p : ℝ) ^ (m p : ℝ)) := by
        simp [M, Real.rpow_natCast]
      rw [hcast, finset_prod_rpow S _ α (fun p _ => by positivity)]
    rw [hM_eq]
    calc
      ∏ p ∈ S, ((p : ℝ) ^ (m p : ℝ)) ^ α
          ≤ ∏ p ∈ S, (K (p ^ m p) : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => hm_lower p (hS_prime p hp))
      _ = (K M : ℝ) := by
            rw [← Nat.cast_prod, ← hK_prod S m hS_prime]
      _ ≤ (Φ : ℝ) := Nat.cast_le.mpr (hK_le M)
  refine ⟨hpart1, ?_⟩
  intro h hh
  -- Express M * h over the union T = S ∪ h.primeFactors!
  let T : Finset ℕ := S ∪ h.primeFactors
  have hT_prime : ∀ p ∈ T, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpH
    · exact hS_prime p hpS
    · exact Nat.prime_of_mem_primeFactors hpH
  have hM_T : M = ∏ p ∈ T, p ^ m p := by
    have hsub : S ⊆ T := Finset.subset_union_left
    exact Finset.prod_subset hsub fun p _ hpnot => by rw [hm_zero p hpnot, pow_zero]
  have hh_T : h = ∏ p ∈ T, p ^ (h.factorization p) := by
    have hfac := Nat.prod_factorization_pow_eq_self (Nat.pos_iff_ne_zero.mp hh)
    have hsub : h.primeFactors ⊆ T := Finset.subset_union_right
    have h1 : ∏ p ∈ h.primeFactors, p ^ (h.factorization p) = h := by
      simpa [Finsupp.prod, Nat.support_factorization] using hfac
    conv_lhs => rw [← h1]
    exact Finset.prod_subset hsub fun p _ hpnot => by
      have h0 : h.factorization p = 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpnot
        exact hpnot
      rw [h0, pow_zero]
  have hMh_T : M * h = ∏ p ∈ T, p ^ (m p + h.factorization p) := by
    conv_lhs => rw [hM_T, hh_T]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => (pow_add p _ _).symm
  have hKM_pos : (0 : ℝ) < (K M : ℝ) := Nat.cast_pos.mpr (hK_pos M hM_pos)
  rw [div_le_iff₀ hKM_pos]
  rw [hMh_T, hM_T, hK_prod T _ hT_prime, hK_prod T _ hT_prime]
  have hh_rpow : (h : ℝ) ^ α = ∏ p ∈ T, ((p : ℝ) ^ (h.factorization p : ℝ)) ^ α := by
    have hcast : (h : ℝ) = ∏ p ∈ T, (p : ℝ) ^ (h.factorization p : ℝ) := by
      conv_lhs => rw [hh_T]
      simp [Real.rpow_natCast]
    rw [hcast, finset_prod_rpow T _ α (fun p _ => by positivity)]
  rw [hh_rpow, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) fun p hp => ?_
  by_cases he : h.factorization p = 0
  · simp [he]
  · have he1 : 1 ≤ h.factorization p := Nat.one_le_iff_ne_zero.mpr he
    have hpP : Nat.Prime p := hT_prime p hp
    have hup := hm_upper p (h.factorization p) hpP he1
    have hlo := hm_lower p hpP
    have hsplit : ((p : ℝ) ^ ((m p + h.factorization p : ℕ) : ℝ)) ^ α =
        ((p : ℝ) ^ (h.factorization p : ℝ)) ^ α * ((p : ℝ) ^ (m p : ℝ)) ^ α := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpP.pos
      rw [Nat.cast_add, Real.rpow_add hp_pos, Real.mul_rpow (by positivity) (by positivity), mul_comm]
    calc
      (K (p ^ (m p + h.factorization p)) : ℝ)
          ≤ ((p : ℝ) ^ ((m p + h.factorization p : ℕ) : ℝ)) ^ α := hup
      _ = ((p : ℝ) ^ (h.factorization p : ℝ)) ^ α * ((p : ℝ) ^ (m p : ℝ)) ^ α := hsplit
      _ ≤ ((p : ℝ) ^ (h.factorization p : ℝ)) ^ α * (K (p ^ m p) : ℝ) := by gcongr

end RegevQuantum
