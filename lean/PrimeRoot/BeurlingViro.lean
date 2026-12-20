/-
  PrimeRoot/BeurlingViro.lean
  ====================================================================
  Module 2 of Paper #5 (`PrimeRoot.*`):
  Characteristic Trichotomy on Strict Free Commutative Monoids, Open/Closed
  Viro Triangle Hyperadditions, Zero-UFD Open-Viro `+1`-Uniqueness of `ℕ_{>0}`,
  Exact 4-vs-3 Prime-Omission Classification, 8-Line 2-Adic Free-Monoid
  `+1`-Impossibility, Monoid Distributivity Obstruction, and Horner's Lemma.

  Headline Theorems (Table 6 of Paper #5):
    1. `characteristic_trichotomy`: on any strict free commutative monoid
       `M ≅ ⨁_I ℤ_{≥ 0}` with distributive addition on `M ∪ {0}`, either
       `1 + 1 = 1` (idempotent), `χ : ℕ → S` is injective (char 0), or
       `1 + 1 = 0` (char 2 uniquely).
    2. `viro_open_assoc_nat`: `(ℤ_{≥ 0}, ⊞_<)` is strictly hyper-associative.
    3. `viro_closed_assoc_add_submonoid`: every additive submonoid `H ⊆ ℝ_{≥ 0}`
       is strictly `⊞_≤`-associative.
    4. `open_viro_plus1_uniqueness_nat`: ZERO-UFD theorem — any discrete
       multiplicative submonoid `N ⊆ ℝ_{≥ 1}` closed under `x ↦ x + 1` is
       open-Viro `⊞_<`-associative iff `N = ℕ_{>0}`.
    5. `prime_omission_4_vs_3`: for finite `S ⊆ ℙ` and `H_S = {0} ∪ ⟨ℙ \ S⟩`,
       `(H_S, ⊞_<)` is associative iff `S ⊆ {2, 3}` (4 monoids), whereas
       `(H_S, ⊞_≤)` is associative iff `S ∈ {∅, {2}, {2, 3}}` (3 monoids).
    6. `two_adic_free_monoid_plus1_impossible`: no free commutative submonoid
       `N ⊆ ℤ[1/2] ∩ [1, ∞)` strictly containing `ℕ_{>0}` is closed under `+1`.
    7. `monoid_distributivity_obstruction`: for any nontrivial Beurling monoid
       `M ⊆ ℝ_{≥ 1}`, weak distributivity holds while strict distributivity
       fails for `⊞_≤`, `⊞_<`, and `⊞_trop` at `1 ∈ (d ⊞ d) \ d(1 ⊞ 1)`.
    Bonus: `horner_semiring_lemma`: `+1`-closed multiplicative submonoids
       `N ⊆ ℝ_{≥ 1}` contain `ℤ_{≥ 0}[α] \ {0}` for every `α ∈ N`.
-/
module

public import PrimeRoot.Lattice
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PrimeRoot

/-! ### 1. Headline Theorem 1: Unconditional Characteristic Trichotomy -/

/-- The multiplicative submonoid of nonzero elements of a nontrivial commutative
    semiring without zero divisors. -/
def nonzeroSubmonoid (S : Type*) [CommSemiring S] [Nontrivial S] [NoZeroDivisors S] :
    Submonoid S where
  carrier := {x : S | x ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := fun ha hb => mul_ne_zero ha hb

/-- **Headline Theorem 1 (`characteristic_trichotomy`):**
    Let `S` be a nontrivial commutative semiring without zero divisors whose
    nonzero multiplicative monoid is freely generated (`nonzeroSubmonoid S ≃*
    Multiplicative (I →₀ ℕ)`). Then exactly one of three regimes holds:
      (1) Idempotent: `1 + 1 = 1`;
      (2) Characteristic `0`: `Nat.cast : ℕ → S` is injective;
      (3) Characteristic `2` uniquely: `1 + 1 = 0`. -/
theorem characteristic_trichotomy
    {S : Type*} [CommSemiring S] [Nontrivial S] [NoZeroDivisors S]
    {I : Type*} (e : nonzeroSubmonoid S ≃* Multiplicative (I →₀ ℕ)) :
    ((1 : S) + 1 = 1 ∧ ¬ Function.Injective (Nat.cast : ℕ → S) ∧ (1 : S) + 1 ≠ 0) ∨
    (Function.Injective (Nat.cast : ℕ → S) ∧ (1 : S) + 1 ≠ 1 ∧ (1 : S) + 1 ≠ 0) ∨
    ((1 : S) + 1 = 0 ∧ ¬ Function.Injective (Nat.cast : ℕ → S) ∧ (1 : S) + 1 ≠ 1) := by
  -- Total coordinate degree on the free commutative monoid
  let deg : nonzeroSubmonoid S → ℕ := fun x => (Multiplicative.toAdd (e x)).sum (fun _ k => k)
  have hdeg_mul : ∀ x y : nonzeroSubmonoid S, deg (x * y) = deg x + deg y := by
    intro x y
    simp only [deg, map_mul, toAdd_mul]
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hdeg_one : deg 1 = 0 := by
    simp [deg]
  have hdeg_pow : ∀ (x : nonzeroSubmonoid S) (k : ℕ), deg (x ^ k) = k * deg x := by
    intro x k
    induction k with
    | zero => simp [hdeg_one]
    | succ k ih =>
      rw [pow_succ, hdeg_mul, ih, Nat.succ_mul]
  have hdeg_eq_zero : ∀ x : nonzeroSubmonoid S, deg x = 0 → x = 1 := by
    intro x hx
    have hsupp : Multiplicative.toAdd (e x) = 0 := by
      ext i
      by_contra hne
      have hmem : i ∈ (Multiplicative.toAdd (e x)).support := Finsupp.mem_support_iff.mpr hne
      have hpos : 0 < (Multiplicative.toAdd (e x)) i := Nat.pos_of_ne_zero hne
      have hle : (Multiplicative.toAdd (e x)) i ≤ deg x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    have he1 : e x = e 1 := by
      rw [map_one]
      exact Equiv.injective Multiplicative.toAdd (by simpa using hsupp)
    exact e.injective he1
  have hsq_one : ∀ x : nonzeroSubmonoid S, x * x = 1 → x = 1 := by
    intro x hxx
    have h0 : deg x + deg x = 0 := by rw [← hdeg_mul, hxx, hdeg_one]
    exact hdeg_eq_zero x (by omega)
  by_cases hinj : Function.Injective (Nat.cast : ℕ → S)
  · -- Regime 2: Characteristic 0
    right; left
    refine ⟨hinj, ?_, ?_⟩
    · intro h
      have h21 : ((2 : ℕ) : S) = ((1 : ℕ) : S) := by simpa [one_add_one_eq_two] using h
      exact absurd (hinj h21) (by decide)
    · intro h
      have h20 : ((2 : ℕ) : S) = ((0 : ℕ) : S) := by simpa [one_add_one_eq_two] using h
      exact absurd (hinj h20) (by decide)
  · by_cases hzero : ∃ k : ℕ, 0 < k ∧ (k : S) = 0
    · -- Regime 3: Characteristic 2 uniquely
      classical
      set p := Nat.find hzero
      have hp_spec : 0 < p ∧ (p : S) = 0 := Nat.find_spec hzero
      have hp_ge2 : 2 ≤ p := by
        by_contra hlt
        have hp1 : p = 1 := by omega
        rw [hp1, Nat.cast_one] at hp_spec
        exact one_ne_zero hp_spec.2
      have hp1_ne0 : ((p - 1 : ℕ) : S) ≠ 0 := by
        intro h0
        have hlt : p - 1 < p := by omega
        exact Nat.find_min hzero hlt ⟨by omega, h0⟩
      let u : nonzeroSubmonoid S := ⟨((p - 1 : ℕ) : S), hp1_ne0⟩
      have huu : u * u = 1 := by
        apply Subtype.ext
        change ((p - 1 : ℕ) : S) * ((p - 1 : ℕ) : S) = 1
        have hnat : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
          zify [show 1 ≤ p by omega, show 2 ≤ p by omega]
          ring
        calc
          ((p - 1 : ℕ) : S) * ((p - 1 : ℕ) : S)
              = (((p - 1) * (p - 1) : ℕ) : S) := by push_cast; rfl
          _ = ((p * (p - 2) + 1 : ℕ) : S) := by rw [hnat]
          _ = (p : S) * ((p - 2 : ℕ) : S) + 1 := by push_cast; rfl
          _ = 1 := by rw [hp_spec.2, zero_mul, zero_add]
      have hu1 : u = 1 := hsq_one u huu
      have hp1_eq1 : ((p - 1 : ℕ) : S) = 1 := congr_arg Subtype.val hu1
      have h11 : (1 : S) + 1 = 0 := by
        calc
          (1 : S) + 1 = ((p - 1 : ℕ) : S) + 1 := by rw [hp1_eq1]
          _ = (((p - 1) + 1 : ℕ) : S) := by push_cast; rfl
          _ = (p : S) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
          _ = 0 := hp_spec.2
      right; right
      exact ⟨h11, hinj, by rw [h11]; exact zero_ne_one⟩
    · -- Regime 1: Idempotent (`1 + 1 = 1`)
      push Not at hzero
      have hnotinj : ∃ m n : ℕ, m < n ∧ (m : S) = (n : S) := by
        unfold Function.Injective at hinj
        push Not at hinj
        rcases hinj with ⟨a, b, hab, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨a, b, hlt, hab⟩
        · exact ⟨b, a, hgt, hab.symm⟩
      rcases hnotinj with ⟨m, n, hmn, hcast⟩
      set d := n - m
      have hd_pos : 0 < d := by omega
      have hper : ∀ k : ℕ, m ≤ k → ((k + d : ℕ) : S) = (k : S) := by
        intro k hk
        calc
          ((k + d : ℕ) : S) = (((k - m) + n : ℕ) : S) := by
            congr 1; omega
          _ = ((k - m : ℕ) : S) + (n : S) := by push_cast; rfl
          _ = ((k - m : ℕ) : S) + (m : S) := by rw [hcast]
          _ = (((k - m) + m : ℕ) : S) := by push_cast; rfl
          _ = (k : S) := by congr 1; omega
      have hrep : ∀ t : ℕ, ∃ r : ℕ, r < m + d ∧ (t : S) = (r : S) := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          by_cases hlt : t < m + d
          · exact ⟨t, hlt, rfl⟩
          · have hsub_lt : t - d < t := by omega
            have hge : m ≤ t - d := by omega
            obtain ⟨r, hr_lt, hr_eq⟩ := ih (t - d) hsub_lt
            refine ⟨r, hr_lt, ?_⟩
            have ht_eq : t = (t - d) + d := by omega
            rw [ht_eq, hper (t - d) hge, hr_eq]
      let x : nonzeroSubmonoid S := ⟨((2 : ℕ) : S), hzero 2 (by norm_num)⟩
      have hx_pow_cast : ∀ k : ℕ, (x ^ k).val = ((2 ^ k : ℕ) : S) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Submonoid.coe_mul, ih]
          change ((2 ^ k : ℕ) : S) * ((2 : ℕ) : S) = ((2 ^ (k + 1) : ℕ) : S)
          rw [pow_succ]; push_cast; rfl
      classical
      let f : Fin (m + d + 1) → Fin (m + d) := fun k =>
        ⟨Classical.choose (hrep (2 ^ k.val)), (Classical.choose_spec (hrep (2 ^ k.val))).1⟩
      have hcard : Fintype.card (Fin (m + d)) < Fintype.card (Fin (m + d + 1)) := by simp
      obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpow_eq : x ^ i.val = x ^ j.val := by
        apply Subtype.ext
        rw [hx_pow_cast i.val, hx_pow_cast j.val]
        have hi := (Classical.choose_spec (hrep (2 ^ i.val))).2
        have hj := (Classical.choose_spec (hrep (2 ^ j.val))).2
        have hval : (f i).val = (f j).val := congr_arg Fin.val hfij
        rw [hi, hj]
        exact congr_arg (Nat.cast : ℕ → S) hval
      have hdeg_eq : i.val * deg x = j.val * deg x := by
        rw [← hdeg_pow, ← hdeg_pow, hpow_eq]
      have hdeg0 : deg x = 0 := by
        by_contra hpos
        have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        exact hne_val (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hpos) hdeg_eq)
      have hx1 : x = 1 := hdeg_eq_zero x hdeg0
      have h11 : (1 : S) + 1 = 1 := by
        have h21 : ((2 : ℕ) : S) = 1 := congr_arg Subtype.val hx1
        simpa [one_add_one_eq_two] using h21
      left
      exact ⟨h11, hinj, by rw [h11]; exact one_ne_zero⟩

/-! ### 2. Viro Triangle Hyperadditions (`⊞_≤`, `⊞_<`, `⊞_trop`) and Hyper-Associativity -/

/-- Closed Viro triangle hyperaddition `⊞_≤` on `H ⊆ ℝ_{≥ 0}` with neutral `0`. -/
noncomputable def viroClosed (H : Set ℝ) (a b : ℝ) : Set ℝ :=
  if a = 0 then {b}
  else if b = 0 then {a}
  else {c ∈ H | |a - b| ≤ c ∧ c ≤ a + b}

/-- Open Viro triangle hyperaddition `⊞_<` on `H ⊆ ℝ_{≥ 0}` with neutral `0`. -/
noncomputable def viroOpen (H : Set ℝ) (a b : ℝ) : Set ℝ :=
  if a = 0 then {b}
  else if b = 0 then {a}
  else if a = b then {c ∈ H | 0 ≤ c ∧ c < 2 * a}
  else {c ∈ H | |a - b| < c ∧ c < a + b}

/-- Tropical Krasner hyperaddition `⊞_trop` on `H ⊆ ℝ_{≥ 0}` with neutral `0`. -/
noncomputable def viroTrop (H : Set ℝ) (a b : ℝ) : Set ℝ :=
  if a = 0 then {b}
  else if b = 0 then {a}
  else if a = b then {c ∈ H | 0 ≤ c ∧ c ≤ a}
  else {max a b}

/-- Strict hyper-associativity `(a ⊞ b) ⊞ c = a ⊞ (b ⊞ c)` on `H`. -/
def HyperAssoc (op : ℝ → ℝ → Set ℝ) (H : Set ℝ) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H,
    (⋃ u ∈ op a b, op u c) = (⋃ v ∈ op b c, op a v)

/-- The canonical nonnegative integers `ℤ_{≥ 0} ⊂ ℝ`. -/
def natH : Set ℝ :=
  Set.range (Nat.cast : ℕ → ℝ)

private theorem viroOpen_zero_left (H : Set ℝ) (b : ℝ) : viroOpen H 0 b = {b} := by
  simp [viroOpen]

private theorem viroOpen_zero_right (H : Set ℝ) (a : ℝ) : viroOpen H a 0 = {a} := by
  unfold viroOpen; by_cases h : a = 0 <;> simp [h]

private theorem viroOpen_comm (H : Set ℝ) (a b : ℝ) :
    viroOpen H a b = viroOpen H b a := by
  unfold viroOpen
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · by_cases hab : a = b
    · simp [hb, hab]
    · have hba : b ≠ a := Ne.symm hab
      simp only [ha, hb, hab, hba, ↓reduceIte]
      ext c
      simp [abs_sub_comm, add_comm]

private theorem viroClosed_eq_Icc {H : Set ℝ} (hnn : ∀ x ∈ H, 0 ≤ x)
    {a b : ℝ} (ha : a ∈ H) (hb : b ∈ H) :
    viroClosed H a b = {c ∈ H | |a - b| ≤ c ∧ c ≤ a + b} := by
  unfold viroClosed
  have ha0 := hnn a ha
  have hb0 := hnn b hb
  by_cases h1 : a = 0
  · subst h1
    simp only [↓reduceIte]
    ext c
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, zero_sub, abs_neg, abs_of_nonneg hb0,
      zero_add]
    constructor
    · rintro rfl; exact ⟨hb, le_rfl, le_rfl⟩
    · rintro ⟨_, hle, hge⟩; linarith
  · by_cases h2 : b = 0
    · subst h2
      simp only [h1, ↓reduceIte]
      ext c
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, sub_zero, abs_of_nonneg ha0, add_zero]
      constructor
      · rintro rfl; exact ⟨ha, le_rfl, le_rfl⟩
      · rintro ⟨_, hle, hge⟩; linarith
    · simp [h1, h2]

/-! ### 3. Headline Theorem 3: Additive Submonoids Pass Closed Viro `⊞_≤` -/

/-- **Headline Theorem 3 (`viro_closed_assoc_add_submonoid`):**
    Every additive submonoid `H ⊆ ℝ_{≥ 0}` is strictly `⊞_≤`-associative. -/
theorem viro_closed_assoc_add_submonoid (H : Set ℝ)
    (h0 : (0 : ℝ) ∈ H) (hnn : ∀ x ∈ H, 0 ≤ x)
    (hadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) :
    HyperAssoc (viroClosed H) H := by
  have _ := h0
  have hcrit : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ x : ℝ,
      (x ∈ ⋃ u ∈ viroClosed H a b, viroClosed H u c) ↔
        x ∈ H ∧ 2 * max (max a b) (max c x) ≤ a + b + c + x := by
    intro a ha b hb c hc x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu_mem, hx_mem⟩
      rw [viroClosed_eq_Icc hnn ha hb] at hu_mem
      have huH : u ∈ H := hu_mem.1
      rw [viroClosed_eq_Icc hnn huH hc] at hx_mem
      refine ⟨hx_mem.1, ?_⟩
      have h1 := hu_mem.2.1
      have h2 := hu_mem.2.2
      have h3 := hx_mem.2.1
      have h4 := hx_mem.2.2
      rw [abs_le] at h1 h3
      have hM : max (max a b) (max c x) ≤ (a + b + c + x) / 2 :=
        max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
      linarith
    · rintro ⟨hxH, hineq⟩
      let u := min (a + b) (c + x)
      have huH : u ∈ H := by
        rcases le_total (a + b) (c + x) with h | h
        · simp [u, min_eq_left h, hadd a ha b hb]
        · simp [u, min_eq_right h, hadd c hc x hxH]
      refine ⟨u, ?_, ?_⟩
      · rw [viroClosed_eq_Icc hnn ha hb]
        refine ⟨huH, ?_, min_le_left _ _⟩
        rw [abs_le]
        have haM : a ≤ max (max a b) (max c x) := le_trans (le_max_left a b) (le_max_left _ _)
        have hbM : b ≤ max (max a b) (max c x) := le_trans (le_max_right a b) (le_max_left _ _)
        have hcM : c ≤ max (max a b) (max c x) := le_trans (le_max_left c x) (le_max_right _ _)
        have hxM : x ≤ max (max a b) (max c x) := le_trans (le_max_right c x) (le_max_right _ _)
        constructor
        · have hle : b - a ≤ u := le_min (by linarith [hnn a ha, hnn b hb]) (by linarith)
          linarith
        · exact le_min (by linarith [hnn a ha, hnn b hb]) (by linarith)
      · rw [viroClosed_eq_Icc hnn huH hc]
        refine ⟨hxH, ?_, ?_⟩
        · rw [abs_le]
          have haM : a ≤ max (max a b) (max c x) := le_trans (le_max_left a b) (le_max_left _ _)
          have hbM : b ≤ max (max a b) (max c x) := le_trans (le_max_right a b) (le_max_left _ _)
          have hcM : c ≤ max (max a b) (max c x) := le_trans (le_max_left c x) (le_max_right _ _)
          have hxM : x ≤ max (max a b) (max c x) := le_trans (le_max_right c x) (le_max_right _ _)
          have hule1 : u ≤ a + b := min_le_left _ _
          have hule2 : u ≤ c + x := min_le_right _ _
          constructor
          · rcases le_total (a + b) (c + x) with h | h
            · simp only [u, min_eq_left h]; linarith
            · simp only [u, min_eq_right h]; linarith [hnn c hc, hnn x hxH]
          · linarith
        · rcases le_total (a + b) (c + x) with h | h
          · simp only [u, min_eq_left h]
            have hxM : x ≤ max (max a b) (max c x) := le_trans (le_max_right c x) (le_max_right _ _)
            linarith
          · simp only [u, min_eq_right h]; linarith [hnn c hc]
  intro a ha b hb c hc
  ext x
  have hL := hcrit a ha b hb c hc x
  have hR : (x ∈ ⋃ v ∈ viroClosed H b c, viroClosed H a v) ↔
      (x ∈ ⋃ v ∈ viroClosed H b c, viroClosed H v a) := by
    simp only [Set.mem_iUnion, exists_prop]
    constructor <;> rintro ⟨v, hv, hx⟩ <;> refine ⟨v, hv, ?_⟩
    · have hvH : v ∈ H := by rw [viroClosed_eq_Icc hnn hb hc] at hv; exact hv.1
      rw [viroClosed_eq_Icc hnn ha hvH] at hx
      rw [viroClosed_eq_Icc hnn hvH ha]
      simpa [abs_sub_comm, add_comm] using hx
    · have hvH : v ∈ H := by rw [viroClosed_eq_Icc hnn hb hc] at hv; exact hv.1
      rw [viroClosed_eq_Icc hnn hvH ha] at hx
      rw [viroClosed_eq_Icc hnn ha hvH]
      simpa [abs_sub_comm, add_comm] using hx
  rw [hL, hR, hcrit b hb c hc a ha x]
  have hsym : max (max a b) (max c x) = max (max b c) (max a x) := by
    simp only [max_assoc]
    rw [max_comm a (max b (max c x))]
    simp only [max_assoc]
    congr 1
    rw [max_comm x a]
  rw [hsym]
  have hadd_eq : a + b + c + x = b + c + a + x := by ring
  rw [hadd_eq]

/-! ### 4. Headline Theorem 2: Open Viro on `ℤ_{≥ 0}` (`viro_open_assoc_nat`) -/

private theorem viroOpen_mem_nat_iff {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((k : ℝ) ∈ viroOpen natH (a : ℝ) (b : ℝ)) ↔
      (if a = b then k < 2 * a else (a : ℤ) - (b : ℤ) < (k : ℤ) ∧
        (b : ℤ) - (a : ℤ) < (k : ℤ) ∧ (k : ℤ) < (a : ℤ) + (b : ℤ)) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  unfold viroOpen
  simp only [ha0, hb0, ↓reduceIte]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Set.mem_ofPred_eq, Nat.cast_nonneg, true_and]
    constructor
    · rintro ⟨_, hlt⟩; exact_mod_cast hlt
    · intro hlt; exact ⟨⟨k, rfl⟩, by exact_mod_cast hlt⟩
  · have habR : (a : ℝ) ≠ (b : ℝ) := by exact_mod_cast hab
    simp only [hab, habR, ↓reduceIte, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨_, ⟨h1, h2⟩, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · have : ((a : ℤ) - (b : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : ((b : ℤ) - (a : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : (k : ℝ) < ((a : ℤ) + (b : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨k, rfl⟩, ⟨?_, ?_⟩, ?_⟩
      · have : ((b : ℤ) - (a : ℤ) : ℝ) < (k : ℝ) := by exact_mod_cast h2
        push_cast at this; linarith
      · have : ((a : ℤ) - (b : ℤ) : ℝ) < (k : ℝ) := by exact_mod_cast h1
        push_cast at this; linarith
      · have : (k : ℝ) < ((a : ℤ) + (b : ℤ) : ℝ) := by exact_mod_cast h3
        push_cast at this; linarith

private theorem viroOpen_nat_subset (a b : ℝ) (ha : a ∈ natH) (hb : b ∈ natH) :
    viroOpen natH a b ⊆ natH := by
  unfold viroOpen
  split_ifs
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hb
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ha
  · intro x hx; exact hx.1
  · intro x hx; exact hx.1

private theorem viroOpen_nat_criterion_pos {a b c x : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    ((x : ℝ) ∈ ⋃ u ∈ viroOpen natH (a : ℝ) (b : ℝ), viroOpen natH u (c : ℝ)) ↔
      2 * max (max a b) (max c x) + 2 ≤ a + b + c + x := by
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u, hu, hxu⟩
    have hu_nat : u ∈ natH := viroOpen_nat_subset _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hu
    rcases hu_nat with ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk
      have h0 := (viroOpen_mem_nat_iff ha hb).mp hu
      have hab : a = b := by
        by_contra hne
        simp only [hne, ↓reduceIte] at h0
        omega
      have hxc : x = c := by
        simp only [viroOpen, Nat.cast_zero, ↓reduceIte, Set.mem_singleton_iff] at hxu
        exact_mod_cast hxu
      subst hab; subst hxc; omega
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      have h1 := (viroOpen_mem_nat_iff ha hb).mp hu
      have h2 := (viroOpen_mem_nat_iff hk_pos hc).mp hxu
      split_ifs at h1 h2 <;> omega
  · intro hineq
    by_cases hdiag : a = b ∧ c = x
    · refine ⟨(0 : ℕ), ?_, ?_⟩
      · rw [viroOpen_mem_nat_iff ha hb]
        simp only [hdiag.1, ↓reduceIte]
        omega
      · simp [viroOpen, hdiag.2]
    · let k : ℕ := min (a + b) (c + x) - 1
      have hk_pos : 0 < k := by omega
      refine ⟨(k : ℝ), ?_, ?_⟩
      · rw [viroOpen_mem_nat_iff ha hb]
        split_ifs <;> omega
      · rw [viroOpen_mem_nat_iff hk_pos hc]
        split_ifs <;> omega

private theorem viroOpen_nat_criterion_zero {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((0 : ℝ) ∈ ⋃ u ∈ viroOpen natH (a : ℝ) (b : ℝ), viroOpen natH u (c : ℝ)) ↔
      2 * max (max a b) c < a + b + c := by
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u, hu, h0u⟩
    have hu_nat : u ∈ natH := viroOpen_nat_subset _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hu
    rcases hu_nat with ⟨k, rfl⟩
    have hkc : k = c := by
      by_cases hk : k = 0
      · subst hk
        simp only [viroOpen, Nat.cast_zero, ↓reduceIte, Set.mem_singleton_iff] at h0u
        have : c = 0 := by exact_mod_cast h0u.symm
        omega
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
        have h0 := (viroOpen_mem_nat_iff (k := 0) hk_pos hc).mp (by simpa using h0u)
        by_contra hne
        simp only [hne, ↓reduceIte] at h0
        omega
    subst hkc
    have h1 := (viroOpen_mem_nat_iff ha hb).mp hu
    split_ifs at h1 <;> omega
  · intro hlt
    refine ⟨(c : ℝ), ?_, ?_⟩
    · rw [viroOpen_mem_nat_iff ha hb]
      split_ifs <;> omega
    · have h0 : ((0 : ℕ) : ℝ) ∈ viroOpen natH (c : ℝ) (c : ℝ) := by
        rw [viroOpen_mem_nat_iff hc hc]; simp; omega
      simpa using h0

/-- **Headline Theorem 2 (`viro_open_assoc_nat`):**
    `(ℤ_{≥ 0}, ⊞_<)` is strictly hyper-associative. -/
theorem viro_open_assoc_nat : HyperAssoc (viroOpen natH) natH := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  by_cases ha : a = 0
  · subst ha; simp [viroOpen_zero_left]
  · by_cases hb : b = 0
    · subst hb; simp [viroOpen_zero_left, viroOpen_zero_right]
    · by_cases hc : c = 0
      · subst hc; simp [viroOpen_zero_right]
      · have ha' : 0 < a := Nat.pos_of_ne_zero ha
        have hb' : 0 < b := Nat.pos_of_ne_zero hb
        have hc' : 0 < c := Nat.pos_of_ne_zero hc
        ext y
        by_cases hy : y ∈ natH
        · rcases hy with ⟨x, rfl⟩
          have hR_comm : ((x : ℝ) ∈ ⋃ v ∈ viroOpen natH (b : ℝ) (c : ℝ), viroOpen natH (a : ℝ) v) ↔
              ((x : ℝ) ∈ ⋃ v ∈ viroOpen natH (b : ℝ) (c : ℝ), viroOpen natH v (a : ℝ)) := by
            simp [viroOpen_comm]
          rw [hR_comm]
          by_cases hx : x = 0
          · subst hx
            rw [Nat.cast_zero, viroOpen_nat_criterion_zero ha' hb' hc',
                viroOpen_nat_criterion_zero hb' hc' ha']
            omega
          · have hx' : 0 < x := Nat.pos_of_ne_zero hx
            rw [viroOpen_nat_criterion_pos ha' hb' hc' hx',
                viroOpen_nat_criterion_pos hb' hc' ha' hx']
            omega
        · constructor
          · intro h
            simp only [Set.mem_iUnion, exists_prop] at h
            rcases h with ⟨u, hu, hyu⟩
            have huH : u ∈ natH := viroOpen_nat_subset _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hu
            exact absurd (viroOpen_nat_subset _ _ huH ⟨c, rfl⟩ hyu) hy
          · intro h
            simp only [Set.mem_iUnion, exists_prop] at h
            rcases h with ⟨v, hv, hyv⟩
            have hvH : v ∈ natH := viroOpen_nat_subset _ _ ⟨b, rfl⟩ ⟨c, rfl⟩ hv
            exact absurd (viroOpen_nat_subset _ _ ⟨a, rfl⟩ hvH hyv) hy

/-! ### 5. Headline Theorem 4: Zero-UFD Open-Viro `+1`-Uniqueness of `ℕ_{>0}` -/

/-- Elementary pigeonhole Kronecker lemma: for any irrational `θ ∈ (0, 1)`,
    there exists `n ≥ 1` with `Int.fract (n * θ) > θ`. -/
private theorem irrational_fract_gt {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hirr : Irrational θ) : ∃ n : ℕ, 0 < n ∧ θ < Int.fract ((n : ℝ) * θ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - θ))
  have h1θ : 0 < 1 - θ := by linarith
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0] at hK
    have : 0 < 1 / (1 - θ) := by positivity
    simp at hK; linarith
  have hK_real : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hinv_lt : 1 / (K : ℝ) < 1 - θ := by
    rw [div_lt_iff₀ hK_real]
    rw [div_lt_iff₀ h1θ] at hK
    linarith
  -- Pigeonhole on j ↦ ⌊K * fract(j * θ)⌋ : Fin (K + 1) → Fin K
  let bin : Fin (K + 1) → Fin K := fun j =>
    ⟨Nat.floor ((K : ℝ) * Int.fract ((j.val : ℝ) * θ)), by
      have hf_lt : Int.fract ((j.val : ℝ) * θ) < 1 := Int.fract_lt_one _
      have hmul : (K : ℝ) * Int.fract ((j.val : ℝ) * θ) < (K : ℝ) := by nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hmul⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨i₀, j₀, hij_ne, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hlt_or : i₀.val < j₀.val ∨ j₀.val < i₀.val :=
    lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h))
  have hex : ∃ i j : ℕ, i < j ∧
      |Int.fract ((j : ℝ) * θ) - Int.fract ((i : ℝ) * θ)| < 1 / (K : ℝ) := by
    have hclose : ∀ a b : Fin (K + 1), bin a = bin b →
        |Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ)| < 1 / (K : ℝ) := by
      intro a b hab
      set m : ℕ := (bin a).val
      have ha_lo : (m : ℝ) ≤ (K : ℝ) * Int.fract ((a.val : ℝ) * θ) :=
        Nat.floor_le (by positivity)
      have ha_hi : (K : ℝ) * Int.fract ((a.val : ℝ) * θ) < (m : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hm_eq : m = (bin b).val := congr_arg Fin.val hab
      have hb_lo : (m : ℝ) ≤ (K : ℝ) * Int.fract ((b.val : ℝ) * θ) := by
        rw [hm_eq]; exact Nat.floor_le (by positivity)
      have hb_hi : (K : ℝ) * Int.fract ((b.val : ℝ) * θ) < (m : ℝ) + 1 := by
        rw [hm_eq]; exact Nat.lt_floor_add_one _
      rw [abs_lt, lt_div_iff₀ hK_real, ← neg_div, div_lt_iff₀ hK_real]
      constructor <;> linarith
    rcases hlt_or with hlt | hgt
    · exact ⟨i₀.val, j₀.val, hlt, hclose i₀ j₀ hbin_eq⟩
    · exact ⟨j₀.val, i₀.val, hgt, hclose j₀ i₀ hbin_eq.symm⟩
  rcases hex with ⟨i, j, hij, hdist⟩
  set d : ℕ := j - i
  have hd_pos : 0 < d := by omega
  set δ : ℝ := Int.fract ((j : ℝ) * θ) - Int.fract ((i : ℝ) * θ)
  set z : ℤ := ⌊(j : ℝ) * θ⌋ - ⌊(i : ℝ) * θ⌋
  have hd_eq : (d : ℝ) * θ = (z : ℝ) + δ := by
    have hji : (d : ℝ) = (j : ℝ) - (i : ℝ) := by
      have : i ≤ j := hij.le
      rw [Nat.cast_sub this]
    simp only [z, δ, Int.fract, Int.cast_sub]
    rw [hji]
    ring
  have hδ_ne0 : δ ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hd_eq
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    exact hirr ⟨(z : ℚ) / (d : ℚ), by push_cast; field_simp [hdR]; linarith⟩
  have hδ_abs : |δ| < 1 - θ := hdist.trans hinv_lt
  rcases lt_or_gt_of_ne hδ_ne0 with hδ_neg | hδ_pos
  · -- δ < 0: 1 + δ ∈ (θ, 1) and d * θ = (z - 1) + (1 + δ)
    refine ⟨d, hd_pos, ?_⟩
    have hgt : θ < 1 + δ := by
      have := (abs_lt.mp hδ_abs).1; linarith
    have hlt1 : 1 + δ < 1 := by linarith
    have hfrac : Int.fract ((d : ℝ) * θ) = 1 + δ := by
      have h1 : (d : ℝ) * θ = ((z - 1 : ℤ) : ℝ) + (1 + δ) := by push_cast; linarith
      rw [h1, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, hlt1⟩]
    rw [hfrac]; exact hgt
  · -- δ > 0: pick r = ⌊1 / δ⌋ ≥ 1; then r * δ ∈ (θ, 1)
    set r : ℕ := Nat.floor (1 / δ)
    have hδ_lt1 : δ < 1 := by linarith [(abs_lt.mp hδ_abs).2]
    have hr_pos : 0 < r := by
      have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_lt1.le
      exact Nat.floor_pos.mpr h1
    have hr_le : (r : ℝ) * δ ≤ 1 := by
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / δ)
      exact (le_div_iff₀ hδ_pos).mp this
    have hr_gt : 1 < ((r : ℝ) + 1) * δ := by
      have := Nat.lt_floor_add_one (1 / δ)
      exact (div_lt_iff₀ hδ_pos).mp this
    have hr_lt1 : (r : ℝ) * δ < 1 := by
      rcases lt_or_eq_of_le hr_le with hlt | heq
      · exact hlt
      · exfalso
        have hrd_pos : 0 < r * d := Nat.mul_pos hr_pos hd_pos
        have hrdR : ((r * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrd_pos.ne'
        have hmul : ((r * d : ℕ) : ℝ) * θ = ((r * z + 1 : ℤ) : ℝ) := by
          push_cast
          calc (r : ℝ) * (d : ℝ) * θ = (r : ℝ) * ((z : ℝ) + δ) := by rw [mul_assoc, hd_eq]
            _ = (r : ℝ) * (z : ℝ) + (r : ℝ) * δ := by ring
            _ = (r : ℝ) * (z : ℝ) + 1 := by rw [heq]
        exact hirr ⟨((r * z + 1 : ℤ) : ℚ) / ((r * d : ℕ) : ℚ), by
          push_cast at hmul ⊢; field_simp [hrdR]; linarith⟩
    refine ⟨r * d, Nat.mul_pos hr_pos hd_pos, ?_⟩
    have hgt : θ < (r : ℝ) * δ := by
      have hδ_bound : δ < 1 - θ := (abs_lt.mp hδ_abs).2
      linarith
    have hfrac : Int.fract (((r * d : ℕ) : ℝ) * θ) = (r : ℝ) * δ := by
      have h1 : ((r * d : ℕ) : ℝ) * θ = (((r : ℤ) * z : ℤ) : ℝ) + (r : ℝ) * δ := by
        push_cast; rw [mul_assoc, hd_eq]; ring
      rw [h1, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by positivity, hr_lt1⟩]
    rw [hfrac]; exact hgt

private theorem exists_mul_mod_eq_pred {a b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime a b) :
    ∃ n : ℕ, 0 < n ∧ (n * a) % b = b - 1 := by
  have : NeZero b := ⟨by omega⟩
  let u : (ZMod b)ˣ := ZMod.unitOfCoprime a hcop
  let y : ZMod b := ((b - 1 : ℕ) : ZMod b) * (u⁻¹ : (ZMod b)ˣ)
  refine ⟨y.val, ?_, ?_⟩
  · by_contra h0
    have hy0 : y.val = 0 := by omega
    have hyz : y = 0 := by rw [← ZMod.natCast_zmod_val y, hy0, Nat.cast_zero]
    have hmul : ((b - 1 : ℕ) : ZMod b) = 0 := by
      calc ((b - 1 : ℕ) : ZMod b) = y * (u : ZMod b) := by
            simp only [y, mul_assoc, Units.inv_mul, mul_one]
        _ = 0 := by rw [hyz, zero_mul]
    have hdvd : b ∣ (b - 1) := (ZMod.natCast_eq_zero_iff (b - 1) b).mp hmul
    have hle : b ≤ b - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hmod : ((y.val * a : ℕ) : ZMod b) = ((b - 1 : ℕ) : ZMod b) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hu : (u : ZMod b) = (a : ZMod b) := ZMod.coe_unitOfCoprime a hcop
      rw [← hu]
      simp [y, mul_assoc]
    have hEq : (y.val * a) % b = (b - 1) % b := (ZMod.natCast_eq_natCast_iff' _ _ b).mp hmod
    rw [hEq, Nat.mod_eq_of_lt (by omega)]

/-- **Headline Theorem 4 (`open_viro_plus1_uniqueness_nat` — ZERO UFD Assumption):**
    Let `N ⊆ ℝ_{≥ 1}` be ANY discrete multiplicative submonoid (NOT assumed free)
    closed under `x ↦ x + 1`. Then `(N ∪ {0}, ⊞_<)` is strictly hyper-associative
    if and only if `N = ℕ_{>0}`. -/
theorem open_viro_plus1_uniqueness_nat (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N)
    (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    (hdisc : ∀ R : ℝ, (N ∩ Set.Icc 1 R).Finite) :
    HyperAssoc (viroOpen (N ∪ {0})) (N ∪ {0}) ↔
      N = {x : ℝ | ∃ n : ℕ, 0 < n ∧ (n : ℝ) = x} := by
  constructor
  · intro hassoc
    set H : Set ℝ := N ∪ {0}
    have hnat_sub : ∀ n : ℕ, 0 < n → (n : ℝ) ∈ N := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simpa using h1
        · have hk' : 0 < k := Nat.pos_of_ne_zero hk
          simpa [Nat.cast_succ] using hplus1 (k : ℝ) (ih hk')
    have hadd_nat : ∀ x ∈ N, ∀ k : ℕ, x + (k : ℝ) ∈ N := by
      intro x hx k
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        have hstep := hplus1 (x + (k : ℝ)) ih
        convert hstep using 1
        push_cast; ring
    have hH_ge1 : ∀ u ∈ H, u = 0 ∨ 1 ≤ u := by
      rintro u (hu | rfl)
      · exact Or.inr (hge1 u hu)
      · exact Or.inl rfl
    apply Set.Subset.antisymm _ (by rintro x ⟨n, hn, rfl⟩; exact hnat_sub n hn)
    -- Assume for contradiction ∃ z ∈ N \ ℕ_{>0}
    by_contra hnsub
    rw [Set.not_subset] at hnsub
    rcases hnsub with ⟨z, hzN, hz_not_nat⟩
    have hz_not_natH : z ∉ natH := by
      rintro ⟨n, rfl⟩
      by_cases hn : n = 0
      · subst hn; linarith [hge1 0 (by simpa using hzN)]
      · exact hz_not_nat ⟨n, Nat.pos_of_ne_zero hn, rfl⟩
    by_cases h12 : (N ∩ Set.Ioo 1 2).Nonempty
    · -- Case 2: N ∩ (1, 2) is nonempty
      classical
      have hfin12 : (N ∩ Set.Ioo 1 2).Finite :=
        (hdisc 2).subset (fun x hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩)
      let F := hfin12.toFinset
      have hF_ne : F.Nonempty := by
        rcases h12 with ⟨w, hw⟩
        exact ⟨w, hfin12.mem_toFinset.mpr hw⟩
      set M₁ : ℝ := F.max' hF_ne
      have hM₁_mem : M₁ ∈ N ∩ Set.Ioo 1 2 := hfin12.mem_toFinset.mp (Finset.max'_mem F hF_ne)
      have hM₁_N : M₁ ∈ N := hM₁_mem.1
      have hM₁_gt1 : 1 < M₁ := hM₁_mem.2.1
      have hM₁_lt2 : M₁ < 2 := hM₁_mem.2.2
      have hM₁_max : ∀ u ∈ N, u < 2 → u ≤ M₁ := by
        intro u huN hu2
        by_cases hu1 : u = 1
        · linarith
        · have hu_gt1 : 1 < u := lt_of_le_of_ne (hge1 u huN) (Ne.symm hu1)
          exact Finset.le_max' F u (hfin12.mem_toFinset.mpr ⟨huN, hu_gt1, hu2⟩)
      set θ : ℝ := M₁ - 1
      have hθ0 : 0 < θ := by linarith
      have hθ1 : θ < 1 := by linarith
      -- Key claim: ∀ x ∈ N, Int.fract x ≤ θ
      have hfrac_le : ∀ x ∈ N, Int.fract x ≤ θ := by
        intro x hxN
        by_contra hgt
        push Not at hgt
        have hx_gt2 : 2 < x := by
          by_contra hle2
          push Not at hle2
          by_cases hx2 : x = 2
          · subst hx2
            have : Int.fract (2 : ℝ) = 0 := by norm_num
            linarith
          · have hx_lt2 : x < 2 := lt_of_le_of_ne hle2 hx2
            have hx_leM : x ≤ M₁ := hM₁_max x hxN hx_lt2
            have hx_ge1 : 1 ≤ x := hge1 x hxN
            have hfl : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
            have hfr : Int.fract x = x - 1 := by simp [Int.fract, hfl]
            linarith
        set m : ℕ := Nat.floor x
        have hm_ge2 : 2 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
        have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
        have hm_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
        have hfl_eq : (⌊x⌋ : ℝ) = (m : ℝ) := by
          have : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hm_le, by exact_mod_cast hm_lt⟩
          exact_mod_cast this
        have hδ_eq : Int.fract x = x - (m : ℝ) := by rw [Int.fract, hfl_eq]
        set y : ℝ := M₁ + (m : ℝ)
        have hyN : y ∈ N := hadd_nat M₁ hM₁_N m
        have hyH : y ∈ H := Or.inl hyN
        have h1H : (1 : ℝ) ∈ H := Or.inl h1
        have hmH : (m : ℝ) ∈ H := Or.inl (hnat_sub m (by omega))
        have heq_assoc := hassoc 1 h1H 1 h1H (m : ℝ) hmH
        -- Show y ∈ 1 ⊞_< (1 ⊞_< m) via v = x
        have hy_R : y ∈ ⋃ v ∈ viroOpen H 1 (m : ℝ), viroOpen H 1 v := by
          simp only [Set.mem_iUnion, exists_prop]
          refine ⟨x, ?_, ?_⟩
          · unfold viroOpen
            have h10 : (1 : ℝ) ≠ 0 := by norm_num
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have h1m : (1 : ℝ) ≠ (m : ℝ) := by
              have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
              linarith
            simp only [h10, hm0, h1m, ↓reduceIte, Set.mem_ofPred_eq]
            refine ⟨Or.inl hxN, ?_, hm_lt.trans_le (by linarith)⟩
            rw [abs_lt]
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
            constructor <;> linarith
          · unfold viroOpen
            have h10 : (1 : ℝ) ≠ 0 := by norm_num
            have hx0 : x ≠ 0 := by linarith
            have h1x : (1 : ℝ) ≠ x := by linarith
            simp only [h10, hx0, h1x, ↓reduceIte, Set.mem_ofPred_eq]
            refine ⟨hyH, ?_, ?_⟩
            · rw [abs_lt]
              have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
              constructor <;> linarith
            · linarith
        -- Show y ∉ (1 ⊞_< 1) ⊞_< m
        have hy_not_L : y ∉ ⋃ u ∈ viroOpen H 1 1, viroOpen H u (m : ℝ) := by
          simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
          intro u hu hyu
          have hu_bound : u = 0 ∨ (u ≠ 0 ∧ u ≤ M₁) := by
            simp only [viroOpen, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hu
            rcases hu.1 with huN | rfl
            · exact Or.inr ⟨by linarith [hge1 u huN], hM₁_max u huN (by linarith [hu.2.2])⟩
            · exact Or.inl rfl
          rcases hu_bound with rfl | ⟨hu0, huM⟩
          · simp only [viroOpen, ↓reduceIte, Set.mem_singleton_iff] at hyu
            linarith
          · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hum : u ≠ (m : ℝ) := by
              have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
              linarith
            simp only [viroOpen, hu0, hm0, hum, ↓reduceIte, Set.mem_ofPred_eq] at hyu
            linarith [hyu.2.2]
        rw [heq_assoc] at hy_not_L
        exact hy_not_L hy_R
      -- Refute hfrac_le using irrationality / rationality of θ
      by_cases hirr : Irrational θ
      · obtain ⟨n, hn_pos, hn_gt⟩ := irrational_fract_gt hθ0 hθ1 hirr
        have hnM : (n : ℝ) * M₁ ∈ N := hmul (n : ℝ) (hnat_sub n hn_pos) M₁ hM₁_N
        have hfr : Int.fract ((n : ℝ) * M₁) = Int.fract ((n : ℝ) * θ) := by
          have h1 : (n : ℝ) * M₁ = ((n : ℤ) : ℝ) + (n : ℝ) * θ := by push_cast [θ]; ring
          rw [h1, Int.fract_intCast_add]
        linarith [hfrac_le _ hnM]
      · rw [Irrational] at hirr
        push Not at hirr
        rcases hirr with ⟨q, hq⟩
        have hq_pos : 0 < q := by exact_mod_cast (hq.symm ▸ hθ0)
        have hq_lt1 : q < 1 := by exact_mod_cast (hq.symm ▸ hθ1)
        have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
        set a : ℕ := q.num.natAbs
        set b : ℕ := q.den
        have ha_eq : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
        have hcop : Nat.Coprime a b := q.reduced
        have hθ_eq : θ = (a : ℝ) / (b : ℝ) := by
          rw [← hq, ← Rat.num_div_den q]
          push_cast
          rw [← ha_eq]
          rfl
        have hb_ge2 : 2 ≤ b := by
          have hb_pos : 0 < b := q.pos
          have ha_lt_b : a < b := by
            have : (a : ℝ) / (b : ℝ) < 1 := hθ_eq ▸ hθ1
            have hlt : (a : ℝ) < (b : ℝ) := (div_lt_one (Nat.cast_pos.mpr hb_pos)).mp this
            exact_mod_cast hlt
          have ha_pos : 0 < a := by omega
          omega
        -- Step 1: pick n₁ with n₁ * a ≡ b - 1 (mod b), forcing a = b - 1
        obtain ⟨n₁, hn₁_pos, hn₁_mod⟩ := exists_mul_mod_eq_pred hb_ge2 hcop
        have hn₁M : (n₁ : ℝ) * M₁ ∈ N := hmul (n₁ : ℝ) (hnat_sub n₁ hn₁_pos) M₁ hM₁_N
        have hfr₁ : Int.fract ((n₁ : ℝ) * M₁) = ((b - 1 : ℕ) : ℝ) / (b : ℝ) := by
          let q₁ : ℕ := n₁ * a / b
          have hdiv : b * q₁ + (b - 1) = n₁ * a := by
            have := Nat.div_add_mod (n₁ * a) b; rw [hn₁_mod] at this; exact this
          have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h1 : (n₁ : ℝ) * M₁ = (((n₁ + q₁ : ℕ) : ℤ) : ℝ) +
              ((b - 1 : ℕ) : ℝ) / (b : ℝ) := by
            have hM : M₁ = 1 + (a : ℝ) / (b : ℝ) := by linarith [hθ_eq]
            rw [hM]
            have hcast : (b : ℝ) * (q₁ : ℝ) + ((b - 1 : ℕ) : ℝ) = (n₁ : ℝ) * (a : ℝ) := by
              exact_mod_cast hdiv
            push_cast
            field_simp [hbR]
            linarith
          rw [h1, Int.fract_intCast_add, Int.fract_eq_self.mpr]
          constructor
          · positivity
          · rw [div_lt_one (Nat.cast_pos.mpr (by omega : 0 < b))]
            exact_mod_cast (by omega : b - 1 < b)
        have ha_ge : b - 1 ≤ a := by
          have hle := hfrac_le _ hn₁M
          rw [hfr₁, hθ_eq] at hle
          have hb_posR : 0 < (b : ℝ) := Nat.cast_pos.mpr (by omega)
          have hle' : ((b - 1 : ℕ) : ℝ) ≤ (a : ℝ) := (div_le_div_iff_of_pos_right hb_posR).mp hle
          exact_mod_cast hle'
        have ha_lt_b : a < b := by
          have hb_posR : 0 < (b : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (a : ℝ) < (b : ℝ) := (div_lt_one hb_posR).mp (hθ_eq ▸ hθ1)
          exact_mod_cast this
        have ha_val : a = b - 1 := by omega
        -- Step 2: M₁^2 = (2b - 1)^2 / b^2 ∈ N, pick n₂ with n₂*(2b-1)^2 ≡ b^2 - 1 (mod b^2)
        have hcop2 : Nat.Coprime ((2 * b - 1) ^ 2) (b ^ 2) := by
          have hc : Nat.Coprime (2 * b - 1) b := by
            have h1 : 2 * b - 1 = b + (b - 1) := by omega
            rw [h1]
            have hba : Nat.Coprime (b - 1) b := ha_val ▸ hcop
            exact (Nat.coprime_self_add_right.mpr hba.symm).symm
          exact (hc.pow_left 2).pow_right 2
        have hb2_ge2 : 2 ≤ b ^ 2 := by nlinarith
        obtain ⟨n₂, hn₂_pos, hn₂_mod⟩ := exists_mul_mod_eq_pred hb2_ge2 hcop2
        have hM₁_sq : M₁ ^ 2 = ((2 * b - 1 : ℕ) : ℝ) ^ 2 / ((b ^ 2 : ℕ) : ℝ) := by
          have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hM : M₁ = ((2 * b - 1 : ℕ) : ℝ) / (b : ℝ) := by
            have h1 : M₁ = 1 + ((b - 1 : ℕ) : ℝ) / (b : ℝ) := by rw [← ha_val, ← hθ_eq]; ring
            rw [h1]
            have h2 : ((2 * b - 1 : ℕ) : ℝ) = (b : ℝ) + ((b - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * b - 1 = b + (b - 1))
            rw [h2]; field_simp [hbR]
          rw [hM, div_pow]; push_cast; rfl
        have hn₂M : (n₂ : ℝ) * (M₁ * M₁) ∈ N :=
          hmul (n₂ : ℝ) (hnat_sub n₂ hn₂_pos) (M₁ * M₁) (hmul M₁ hM₁_N M₁ hM₁_N)
        have hfr₂ : Int.fract ((n₂ : ℝ) * (M₁ * M₁)) = ((b ^ 2 - 1 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ) := by
          let q₂ : ℕ := n₂ * (2 * b - 1) ^ 2 / b ^ 2
          have hdiv : b ^ 2 * q₂ + (b ^ 2 - 1) = n₂ * (2 * b - 1) ^ 2 := by
            have := Nat.div_add_mod (n₂ * (2 * b - 1) ^ 2) (b ^ 2); rw [hn₂_mod] at this; exact this
          have hb2R : ((b ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
          have h1 : (n₂ : ℝ) * (M₁ * M₁) =
              ((q₂ : ℤ) : ℝ) + ((b ^ 2 - 1 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ) := by
            rw [← sq, hM₁_sq]
            have hcast : ((b ^ 2 : ℕ) : ℝ) * (q₂ : ℝ) + ((b ^ 2 - 1 : ℕ) : ℝ) =
                (n₂ : ℝ) * ((2 * b - 1 : ℕ) : ℝ) ^ 2 := by
              exact_mod_cast hdiv
            push_cast at hcast ⊢
            field_simp [hb2R]
            linarith
          rw [h1, Int.fract_intCast_add, Int.fract_eq_self.mpr]
          constructor
          · positivity
          · rw [div_lt_one (Nat.cast_pos.mpr (by nlinarith : 0 < b ^ 2))]
            have hsub : b ^ 2 - 1 < b ^ 2 := Nat.sub_lt (by nlinarith) Nat.one_pos
            exact_mod_cast hsub
        have hle₂ := hfrac_le _ hn₂M
        rw [hfr₂, hθ_eq, ha_val] at hle₂
        have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        have hb2R : (0 : ℝ) < ((b ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
        have hnum1 : ((b ^ 2 - 1 : ℕ) : ℝ) = (b : ℝ) ^ 2 - 1 := by
          rw [Nat.cast_sub (by nlinarith : 1 ≤ b ^ 2)]; push_cast; rfl
        have hnum2 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; rfl
        rw [hnum1, hnum2] at hle₂
        have hcross : ((b : ℝ) ^ 2 - 1) * (b : ℝ) ≤ ((b : ℝ) - 1) * ((b ^ 2 : ℕ) : ℝ) :=
          (div_le_div_iff₀ hb2R hbR).mp hle₂
        push_cast at hcross
        have hb2_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge2
        nlinarith
    · -- Case 1: N ∩ (1, 2) = ∅
      classical
      have h12_empty : ∀ u ∈ N, ¬ (1 < u ∧ u < 2) := by
        intro u huN h
        exact h12 ⟨u, huN, h⟩
      have hfinS : ((N ∩ Set.Icc 1 z) \ natH).Finite := (hdisc z).subset Set.sdiff_subset
      let F := hfinS.toFinset
      have hzF : z ∈ F := hfinS.mem_toFinset.mpr ⟨⟨hzN, hge1 z hzN, le_rfl⟩, hz_not_natH⟩
      set α : ℝ := F.min' ⟨z, hzF⟩
      have hα_mem : α ∈ (N ∩ Set.Icc 1 z) \ natH :=
        hfinS.mem_toFinset.mp (Finset.min'_mem F ⟨z, hzF⟩)
      have hαN : α ∈ N := hα_mem.1.1
      have hα_not_nat : α ∉ natH := hα_mem.2
      have hα_gt2 : 2 < α := by
        have hge : 1 ≤ α := hge1 α hαN
        have hne1 : α ≠ 1 := fun h => hα_not_nat ⟨1, by simpa using h.symm⟩
        have hne2 : α ≠ 2 := fun h => hα_not_nat ⟨2, by simpa using h.symm⟩
        have hgt1 : 1 < α := lt_of_le_of_ne hge (Ne.symm hne1)
        by_contra hle2
        push Not at hle2
        exact h12_empty α hαN ⟨hgt1, lt_of_le_of_ne hle2 hne2⟩
      set m : ℕ := Nat.floor α
      have hm_ge2 : 2 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
      have hm_lt : (m : ℝ) < α := by
        have hle := Nat.floor_le (by linarith : 0 ≤ α)
        exact lt_of_le_of_ne hle (fun h => hα_not_nat ⟨m, h⟩)
      have hm_succ : α < (m : ℝ) + 1 := Nat.lt_floor_add_one α
      have h1H : (1 : ℝ) ∈ H := Or.inl h1
      have hmH : (m : ℝ) ∈ H := Or.inl (hnat_sub m (by omega))
      have hm1H : ((m : ℝ) + 1) ∈ H := Or.inl (by
        simpa [Nat.cast_succ] using hnat_sub (m + 1) (by omega))
      have heq_assoc := hassoc 1 h1H 1 h1H (m : ℝ) hmH
      -- Show m + 1 ∈ 1 ⊞_< (1 ⊞_< m) via witness α
      have hR : ((m : ℝ) + 1) ∈ ⋃ v ∈ viroOpen H 1 (m : ℝ), viroOpen H 1 v := by
        simp only [Set.mem_iUnion, exists_prop]
        refine ⟨α, ?_, ?_⟩
        · unfold viroOpen
          have h10 : (1 : ℝ) ≠ 0 := by norm_num
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h1m : (1 : ℝ) ≠ (m : ℝ) := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
            linarith
          simp only [h10, hm0, h1m, ↓reduceIte, Set.mem_ofPred_eq]
          refine ⟨Or.inl hαN, ?_, hm_succ.trans_le (by linarith)⟩
          rw [abs_lt]
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          constructor <;> linarith
        · unfold viroOpen
          have h10 : (1 : ℝ) ≠ 0 := by norm_num
          have hα0 : α ≠ 0 := by linarith
          have h1α : (1 : ℝ) ≠ α := by linarith
          simp only [h10, hα0, h1α, ↓reduceIte, Set.mem_ofPred_eq]
          refine ⟨hm1H, ?_, ?_⟩
          · rw [abs_lt]; constructor <;> linarith
          · linarith
      -- Show m + 1 ∉ (1 ⊞_< 1) ⊞_< m because 1 ⊞_< 1 = {0, 1}
      have hL : ((m : ℝ) + 1) ∉ ⋃ u ∈ viroOpen H 1 1, viroOpen H u (m : ℝ) := by
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro u hu hm1u
        have hu01 : u = 0 ∨ u = 1 := by
          simp only [viroOpen, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hu
          rcases hu.1 with huN | rfl
          · right
            have hge := hge1 u huN
            by_contra hne1
            exact h12_empty u huN ⟨lt_of_le_of_ne hge (Ne.symm hne1), by linarith [hu.2.2]⟩
          · left; rfl
        rcases hu01 with rfl | rfl
        · simp only [viroOpen, ↓reduceIte, Set.mem_singleton_iff] at hm1u; linarith
        · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h1m : (1 : ℝ) ≠ (m : ℝ) := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
            linarith
          simp only [viroOpen, one_ne_zero, hm0, h1m, ↓reduceIte, Set.mem_ofPred_eq] at hm1u
          linarith [hm1u.2.2]
      rw [heq_assoc] at hL
      exact hL hR
  · intro hN
    have hH : N ∪ {0} = natH := by
      rw [hN]
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, natH, Set.mem_range]
      constructor
      · rintro (⟨n, _, rfl⟩ | rfl)
        · exact ⟨n, rfl⟩
        · exact ⟨0, by simp⟩
      · rintro ⟨n, rfl⟩
        by_cases hn : n = 0
        · right; simp [hn]
        · left; exact ⟨n, Nat.pos_of_ne_zero hn, rfl⟩
    rw [hH]
    exact viro_open_assoc_nat

/-! ### 6. Headline Theorem 5: Exact 4-vs-3 Prime-Omission Classification -/

/-- The prime-omission monoid `H_S = {0} ∪ ⟨ℙ \ S⟩ ⊂ ℝ` for a finite prime set `S`. -/
def primeOmissionMonoid (S : Finset ℕ) : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, 0 < n ∧ (∀ p ∈ S, ¬ p ∣ n) ∧ (n : ℝ) = x}

private theorem mem_primeOmission_nat_iff {S : Finset ℕ} {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ∈ primeOmissionMonoid S ↔ ∀ p ∈ S, ¬ p ∣ n := by
  simp only [primeOmissionMonoid, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (h0 | ⟨m, _, hm, hEq⟩)
    · have : n = 0 := by exact_mod_cast h0
      omega
    · have : m = n := by exact_mod_cast hEq
      subst this; exact hm
  · intro h; right; exact ⟨n, hn, h, rfl⟩

private theorem primeOmission_subset_natH (S : Finset ℕ) :
    primeOmissionMonoid S ⊆ natH := by
  rintro x (rfl | ⟨n, _, _, rfl⟩)
  · exact ⟨0, by simp⟩
  · exact ⟨n, rfl⟩

private theorem viroOpen_primeOmission_subset (S : Finset ℕ) {a b : ℝ}
    (ha : a ∈ primeOmissionMonoid S) (hb : b ∈ primeOmissionMonoid S) :
    viroOpen (primeOmissionMonoid S) a b ⊆ primeOmissionMonoid S := by
  unfold viroOpen
  split_ifs
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hb
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ha
  · intro x hx; exact hx.1
  · intro x hx; exact hx.1

private theorem viroOpen_primeOmission_mem_iff {S : Finset ℕ} {a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    ((k : ℝ) ∈ viroOpen (primeOmissionMonoid S) (a : ℝ) (b : ℝ)) ↔
      (k = 0 ∨ ∀ p ∈ S, ¬ p ∣ k) ∧
      (if a = b then k < 2 * a else (a : ℤ) - (b : ℤ) < (k : ℤ) ∧
        (b : ℤ) - (a : ℤ) < (k : ℤ) ∧ (k : ℤ) < (a : ℤ) + (b : ℤ)) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hk_mem : (k : ℝ) ∈ primeOmissionMonoid S ↔ (k = 0 ∨ ∀ p ∈ S, ¬ p ∣ k) := by
    by_cases hk : k = 0
    · subst hk; simp [primeOmissionMonoid]
    · simp only [hk, false_or]
      exact mem_primeOmission_nat_iff (Nat.pos_of_ne_zero hk)
  unfold viroOpen
  simp only [ha0, hb0, ↓reduceIte]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Set.mem_ofPred_eq, Nat.cast_nonneg, true_and, hk_mem]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
  · have habR : (a : ℝ) ≠ (b : ℝ) := by exact_mod_cast hab
    simp only [hab, habR, ↓reduceIte, Set.mem_ofPred_eq, abs_lt, hk_mem]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      refine ⟨h1, ?_, ?_, ?_⟩
      · have : ((a : ℤ) - (b : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : ((b : ℤ) - (a : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : (k : ℝ) < ((a : ℤ) + (b : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ⟨?_, ?_⟩, ?_⟩
      · have : ((b : ℤ) - (a : ℤ) : ℝ) < (k : ℝ) := by exact_mod_cast h3
        push_cast at this; linarith
      · have : ((a : ℤ) - (b : ℤ) : ℝ) < (k : ℝ) := by exact_mod_cast h2
        push_cast at this; linarith
      · have : (k : ℝ) < ((a : ℤ) + (b : ℤ) : ℝ) := by exact_mod_cast h4
        push_cast at this; linarith

/-- When `2 ∈ S`, all nonzero elements of `H_S` are odd, so `⊞_≤` and `⊞_<` coincide on `H_S`. -/
private theorem viroClosed_eq_viroOpen_of_two_mem {S : Finset ℕ} (h2 : 2 ∈ S)
    {a b : ℝ} (ha : a ∈ primeOmissionMonoid S) (hb : b ∈ primeOmissionMonoid S) :
    viroClosed (primeOmissionMonoid S) a b = viroOpen (primeOmissionMonoid S) a b := by
  have hodd : ∀ x ∈ primeOmissionMonoid S, x = 0 ∨ ∃ n : ℕ, n % 2 = 1 ∧ (n : ℝ) = x := by
    rintro x (rfl | ⟨n, hn, hnd, rfl⟩)
    · exact Or.inl rfl
    · right; exact ⟨n, by have := hnd 2 h2; omega, rfl⟩
  unfold viroClosed viroOpen
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases hb0 : b = 0
    · simp [ha0, hb0]
    · simp only [ha0, hb0, ↓reduceIte]
      rcases hodd a ha with rfl | ⟨na, hna, rfl⟩
      · exact absurd rfl ha0
      rcases hodd b hb with rfl | ⟨nb, hnb, rfl⟩
      · exact absurd rfl hb0
      ext c
      by_cases hab : (na : ℝ) = (nb : ℝ)
      · have habN : na = nb := by exact_mod_cast hab
        subst habN
        simp only [↓reduceIte, Set.mem_ofPred_eq, sub_self, abs_zero]
        constructor
        · rintro ⟨hc, h0, hle⟩
          refine ⟨hc, h0, ?_⟩
          rcases hodd c hc with rfl | ⟨nc, hnc, rfl⟩
          · have : (0 : ℝ) < (na : ℝ) := by exact_mod_cast (by omega : 0 < na)
            linarith
          · have hleN : nc ≤ na + na := by exact_mod_cast hle
            have hltN : nc < 2 * na := by omega
            exact_mod_cast hltN
        · rintro ⟨hc, h0, hlt⟩; exact ⟨hc, h0, by linarith⟩
      · simp only [hab, ↓reduceIte, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hc, h1, h2⟩
          refine ⟨hc, ?_, ?_⟩
          · rcases hodd c hc with rfl | ⟨nc, hnc, rfl⟩
            · have : (0 : ℝ) < |(na : ℝ) - (nb : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hab)
              linarith
            · rw [abs_le] at h1; rw [abs_lt]
              have h1a : (na : ℤ) - (nb : ℤ) ≤ (nc : ℤ) := by
                exact_mod_cast (show ((na : ℤ) - (nb : ℤ) : ℝ) ≤ (nc : ℝ) by push_cast; linarith)
              have h1b : (nb : ℤ) - (na : ℤ) ≤ (nc : ℤ) := by
                exact_mod_cast (show ((nb : ℤ) - (na : ℤ) : ℝ) ≤ (nc : ℝ) by push_cast; linarith)
              have h1a' : (na : ℤ) - (nb : ℤ) < (nc : ℤ) := by omega
              have h1b' : (nb : ℤ) - (na : ℤ) < (nc : ℤ) := by omega
              constructor
              · have : ((nb : ℤ) - (na : ℤ) : ℝ) < (nc : ℝ) := by exact_mod_cast h1b'
                push_cast at this; linarith
              · have : ((na : ℤ) - (nb : ℤ) : ℝ) < (nc : ℝ) := by exact_mod_cast h1a'
                push_cast at this; linarith
          · rcases hodd c hc with rfl | ⟨nc, hnc, rfl⟩
            · have : (0 : ℝ) < (na : ℝ) + (nb : ℝ) := by
                exact_mod_cast (by omega : 0 < na + nb)
              linarith
            · have h2N : nc ≤ na + nb := by exact_mod_cast h2
              have h2N' : nc < na + nb := by omega
              exact_mod_cast h2N'
        · rintro ⟨hc, h1, h2⟩; exact ⟨hc, h1.le, h2.le⟩

/-- Helper: `H_{2}` (`{0} ∪ ℕ_odd`) is strictly `⊞_<`-associative. -/
private theorem viroOpen_assoc_two :
    HyperAssoc (viroOpen (primeOmissionMonoid {2})) (primeOmissionMonoid {2}) := by
  have hcrit_pos : ∀ a b c x : ℕ, a % 2 = 1 → b % 2 = 1 → c % 2 = 1 → x % 2 = 1 →
      (((x : ℝ) ∈ ⋃ u ∈ viroOpen (primeOmissionMonoid {2}) (a : ℝ) (b : ℝ),
        viroOpen (primeOmissionMonoid {2}) u (c : ℝ)) ↔
      2 * max (max a b) (max c x) < a + b + c + x) := by
    intro a b c x ha hb hc hx
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hc0 : 0 < c := by omega
    have hx0 : 0 < x := by omega
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, hxu⟩
      have huH : u ∈ primeOmissionMonoid {2} :=
        viroOpen_primeOmission_subset {2}
          ((mem_primeOmission_nat_iff ha0).mpr (by intro p hp; simp at hp; subst hp; omega))
          ((mem_primeOmission_nat_iff hb0).mpr (by intro p hp; simp at hp; subst hp; omega)) hu
      rcases primeOmission_subset_natH {2} huH with ⟨k, rfl⟩
      by_cases hk : k = 0
      · subst hk
        have h1 := (viroOpen_primeOmission_mem_iff ha0 hb0).mp hu
        have hab : a = b := by by_contra hne; simp only [hne, ↓reduceIte] at h1; omega
        have hxc : x = c := by
          simp only [viroOpen, Nat.cast_zero, ↓reduceIte, Set.mem_singleton_iff] at hxu
          exact_mod_cast hxu
        subst hab; subst hxc; omega
      · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
        have h1 := (viroOpen_primeOmission_mem_iff ha0 hb0).mp hu
        have h2 := (viroOpen_primeOmission_mem_iff hk0 hc0).mp hxu
        split_ifs at h1 h2 <;> omega
    · intro hlt
      by_cases hdiag : a = b ∧ c = x
      · refine ⟨(0 : ℕ), ?_, ?_⟩
        · rw [viroOpen_primeOmission_mem_iff ha0 hb0]; simp [hdiag.1]; omega
        · simp [viroOpen, hdiag.2]
      · let k : ℕ := min (a + b) (c + x) - 1
        have hk_odd : k % 2 = 1 := by omega
        have hk0 : 0 < k := by omega
        refine ⟨(k : ℝ), ?_, ?_⟩
        · rw [viroOpen_primeOmission_mem_iff ha0 hb0]
          refine ⟨Or.inr (fun p hp => by simp at hp; subst hp; omega), ?_⟩
          split_ifs <;> omega
        · rw [viroOpen_primeOmission_mem_iff hk0 hc0]
          refine ⟨Or.inr (fun p hp => by simp at hp; subst hp; omega), ?_⟩
          split_ifs <;> omega
  have hcrit_zero : ∀ a b c : ℕ, a % 2 = 1 → b % 2 = 1 → c % 2 = 1 →
      (((0 : ℝ) ∈ ⋃ u ∈ viroOpen (primeOmissionMonoid {2}) (a : ℝ) (b : ℝ),
        viroOpen (primeOmissionMonoid {2}) u (c : ℝ)) ↔
      2 * max (max a b) c < a + b + c) := by
    intro a b c ha hb hc
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hc0 : 0 < c := by omega
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, h0u⟩
      have huH := viroOpen_primeOmission_subset {2}
        ((mem_primeOmission_nat_iff ha0).mpr (by intro p hp; simp at hp; subst hp; omega))
        ((mem_primeOmission_nat_iff hb0).mpr (by intro p hp; simp at hp; subst hp; omega)) hu
      rcases primeOmission_subset_natH {2} huH with ⟨k, rfl⟩
      have hkc : k = c := by
        by_cases hk : k = 0
        · subst hk; simp only [viroOpen, Nat.cast_zero, ↓reduceIte, Set.mem_singleton_iff] at h0u
          have : c = 0 := by exact_mod_cast h0u.symm
          omega
        · have h1 := (viroOpen_primeOmission_mem_iff (k := 0) (Nat.pos_of_ne_zero hk) hc0).mp (by simpa using h0u)
          by_contra hne; simp only [hne, ↓reduceIte] at h1; omega
      subst hkc
      have h1 := (viroOpen_primeOmission_mem_iff ha0 hb0).mp hu
      split_ifs at h1 <;> omega
    · intro hlt
      refine ⟨(c : ℝ), ?_, ?_⟩
      · rw [viroOpen_primeOmission_mem_iff ha0 hb0]
        refine ⟨Or.inr (fun p hp => by simp at hp; subst hp; omega), ?_⟩
        split_ifs <;> omega
      · have h0 : ((0 : ℕ) : ℝ) ∈ viroOpen (primeOmissionMonoid {2}) (c : ℝ) (c : ℝ) := by
          rw [viroOpen_primeOmission_mem_iff hc0 hc0]; simp; omega
        simpa using h0
  intro a ha b hb c hc
  by_cases ha0 : a = 0
  · subst ha0; simp [viroOpen_zero_left]
  · by_cases hb0 : b = 0
    · subst hb0; simp [viroOpen_zero_left, viroOpen_zero_right]
    · by_cases hc0 : c = 0
      · subst hc0; simp [viroOpen_zero_right]
      · rcases ha with rfl | ⟨na, hna0, hna_nd, rfl⟩
        · exact absurd rfl ha0
        rcases hb with rfl | ⟨nb, hnb0, hnb_nd, rfl⟩
        · exact absurd rfl hb0
        rcases hc with rfl | ⟨nc, hnc0, hnc_nd, rfl⟩
        · exact absurd rfl hc0
        have ha_odd : na % 2 = 1 := by have := hna_nd 2 (by simp); omega
        have hb_odd : nb % 2 = 1 := by have := hnb_nd 2 (by simp); omega
        have hc_odd : nc % 2 = 1 := by have := hnc_nd 2 (by simp); omega
        ext y
        by_cases hy : y ∈ primeOmissionMonoid {2}
        · have hR : (y ∈ ⋃ v ∈ viroOpen (primeOmissionMonoid {2}) (nb : ℝ) (nc : ℝ),
              viroOpen (primeOmissionMonoid {2}) (na : ℝ) v) ↔
              (y ∈ ⋃ v ∈ viroOpen (primeOmissionMonoid {2}) (nb : ℝ) (nc : ℝ),
              viroOpen (primeOmissionMonoid {2}) v (na : ℝ)) := by simp [viroOpen_comm]
          rw [hR]
          rcases hy with rfl | ⟨nx, hnx0, hnx_nd, rfl⟩
          · rw [hcrit_zero na nb nc ha_odd hb_odd hc_odd,
                hcrit_zero nb nc na hb_odd hc_odd ha_odd]; omega
          · have hx_odd : nx % 2 = 1 := by have := hnx_nd 2 (by simp); omega
            rw [hcrit_pos na nb nc nx ha_odd hb_odd hc_odd hx_odd,
                hcrit_pos nb nc na nx hb_odd hc_odd ha_odd hx_odd]; omega
        · constructor <;> intro h <;> simp only [Set.mem_iUnion, exists_prop] at h
          · rcases h with ⟨u, hu, hyu⟩
            have huH := viroOpen_primeOmission_subset {2}
              ((mem_primeOmission_nat_iff hna0).mpr hna_nd)
              ((mem_primeOmission_nat_iff hnb0).mpr hnb_nd) hu
            exact absurd (viroOpen_primeOmission_subset {2} huH
              ((mem_primeOmission_nat_iff hnc0).mpr hnc_nd) hyu) hy
          · rcases h with ⟨v, hv, hyv⟩
            have hvH := viroOpen_primeOmission_subset {2}
              ((mem_primeOmission_nat_iff hnb0).mpr hnb_nd)
              ((mem_primeOmission_nat_iff hnc0).mpr hnc_nd) hv
            exact absurd (viroOpen_primeOmission_subset {2}
              ((mem_primeOmission_nat_iff hna0).mpr hna_nd) hvH hyv) hy

/-- Symmetric mod-3 width-2 predicate: true iff NOT three of `(a, b, c, x)` are `≡ 2 (mod 3)`. -/
private def notThreeTwoMod3 (a b c x : ℕ) : Prop :=
  ¬ ((a % 3 = 2 ∧ b % 3 = 2 ∧ c % 3 = 2) ∨
     (a % 3 = 2 ∧ b % 3 = 2 ∧ x % 3 = 2) ∨
     (a % 3 = 2 ∧ c % 3 = 2 ∧ x % 3 = 2) ∨
     (b % 3 = 2 ∧ c % 3 = 2 ∧ x % 3 = 2))

private theorem notThreeTwoMod3_swap12 (a b c x : ℕ) :
    notThreeTwoMod3 a b c x ↔ notThreeTwoMod3 b a c x := by
  unfold notThreeTwoMod3; tauto

private theorem notThreeTwoMod3_swap13_24 (a b c x : ℕ) :
    notThreeTwoMod3 a b c x ↔ notThreeTwoMod3 c x a b := by
  unfold notThreeTwoMod3; tauto

private theorem notThreeTwoMod3_swap14_23 (a b c x : ℕ) :
    notThreeTwoMod3 a b c x ↔ notThreeTwoMod3 x c a b := by
  unfold notThreeTwoMod3; tauto

private theorem notThreeTwoMod3_cycle (a b c x : ℕ) :
    notThreeTwoMod3 a b c x ↔ notThreeTwoMod3 b c a x := by
  unfold notThreeTwoMod3; tauto

/-- Exact algebraic width identity for the open-Viro overlap interval
    `(max(|a - b|, |c - x|), min(a + b, c + x))`:
    `U - L = min(2 * min(a, b, c, x), a + b + c + x - 2 * max(a, b, c, x))`. -/
private theorem openViroWidth_eq (a b c x : ℕ) :
    ((min (a + b) (c + x) : ℕ) : ℤ) -
      max (max ((a : ℤ) - b) ((b : ℤ) - a)) (max ((c : ℤ) - x) ((x : ℤ) - c)) =
    min (2 * ((min (min a b) (min c x) : ℕ) : ℤ))
        ((a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ)) := by
  simp only [Nat.cast_min, Nat.cast_max, Nat.cast_add]
  omega

/-- Canonical ordering helper for `width_two_mod3_iff` when `a` is the maximum. -/
private theorem width_two_mod3_aux {a b c x : ℕ}
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (hc : c % 3 ≠ 0) (hx : x % 3 ≠ 0)
    (hc2 : 2 ≤ c) (hx2 : 2 ≤ x) (hsum : b + c + x = a + 2) :
    (c + x - 1) % 3 ≠ 0 ↔ notThreeTwoMod3 a b c x := by
  unfold notThreeTwoMod3
  have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hc' : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hx' : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have h1 : a % 3 = (b % 3 + c % 3 + x % 3 + 1) % 3 := by omega
  have h2 : (c + x - 1) % 3 = (c % 3 + x % 3 + 2) % 3 := by omega
  rw [h1] at ha ⊢
  rw [h2]
  rcases hb' with hb' | hb' <;> rcases hc' with hc' | hc' <;> rcases hx' with hx' | hx' <;>
    simp_all

/-- Pure-`ℕ` mod-3 width-2 symmetry lemma: when `a, b, c, x ≢ 0 (mod 3)`, `min(a,b,c,x) ≥ 2`,
    and the overlap width `W = 2`, the unique interior integer `k₁ = min(a + b, c + x) - 1`
    satisfies `k₁ % 3 ≠ 0 ↔ notThreeTwoMod3 a b c x`. -/
private theorem width_two_mod3_iff {a b c x : ℕ}
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (hc : c % 3 ≠ 0) (hx : x % 3 ≠ 0)
    (hm2 : 2 ≤ min (min a b) (min c x))
    (hW2 : (a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ) = 2) :
    (min (a + b) (c + x) - 1) % 3 ≠ 0 ↔ notThreeTwoMod3 a b c x := by
  set M := max (max a b) (max c x)
  have hM_cases : a = M ∨ b = M ∨ c = M ∨ x = M := by
    have h1 := max_choice a b; have h2 := max_choice c x; have h3 := max_choice (max a b) (max c x)
    omega
  have haM : a ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbM : b ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcM : c ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hxM : x ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmin_ge : 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ x := by omega
  have hsum_M : a + b + c + x = 2 * M + 2 := by omega
  rcases hM_cases with h | h | h | h
  · have hU : min (a + b) (c + x) = c + x := by omega
    rw [hU]
    exact width_two_mod3_aux ha hb hc hx hmin_ge.2.2.1 hmin_ge.2.2.2 (by omega)
  · have hU : min (a + b) (c + x) = c + x := by omega
    rw [hU, notThreeTwoMod3_swap12]
    exact width_two_mod3_aux hb ha hc hx hmin_ge.2.2.1 hmin_ge.2.2.2 (by omega)
  · have hU : min (a + b) (c + x) = a + b := by omega
    rw [hU, notThreeTwoMod3_swap13_24]
    exact width_two_mod3_aux hc hx ha hb hmin_ge.1 hmin_ge.2.1 (by omega)
  · have hU : min (a + b) (c + x) = a + b := by omega
    rw [hU, notThreeTwoMod3_swap14_23]
    exact width_two_mod3_aux hx hc ha hb hmin_ge.1 hmin_ge.2.1 (by omega)

/-- Pure-`ℕ` width-2 with `min(a, b, c, x) = 1`: when `a, b, c, x ≢ 0 (mod 3)`,
    `min(a,b,c,x) = 1`, and `U - L = 2`, the unique interior integer `U - 1`
    equals the partner of `1`, hence lies in `{a, b, c, x}` and is `≢ 0 (mod 3)`. -/
private theorem width_two_min_one_mod3 {a b c x : ℕ}
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (hc : c % 3 ≠ 0) (hx : x % 3 ≠ 0)
    (hm1 : min (min a b) (min c x) = 1)
    (hW2 : 2 ≤ (a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ)) :
    (min (a + b) (c + x) - 1) % 3 ≠ 0 := by
  simp only [Nat.cast_max] at hW2
  have hm_cases : a = 1 ∨ b = 1 ∨ c = 1 ∨ x = 1 := by
    have h1 := min_choice a b; have h2 := min_choice c x
    have h3 := min_choice (min a b) (min c x)
    omega
  have ha0 : 1 ≤ a := by omega
  have hb0 : 1 ≤ b := by omega
  have hc0 : 1 ≤ c := by omega
  have hx0 : 1 ≤ x := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · rcases min_choice (1 + b) (c + x) with hU | hU
    · rw [hU]; omega
    · have : c + x = b + 1 := by omega
      rw [hU, this]; omega
  · rcases min_choice (a + 1) (c + x) with hU | hU
    · rw [hU]; omega
    · have : c + x = a + 1 := by omega
      rw [hU, this]; omega
  · rcases min_choice (a + b) (1 + x) with hU | hU
    · have : a + b = x + 1 := by omega
      rw [hU, this]; omega
    · rw [hU]; omega
  · rcases min_choice (a + b) (c + 1) with hU | hU
    · have : a + b = c + 1 := by omega
      rw [hU, this]; omega
    · rw [hU]; omega

private theorem not_dvd_of_mod_ne_zero {p n : ℕ} (h : n % p ≠ 0) : ¬ p ∣ n :=
  fun hd => h (Nat.mod_eq_zero_of_dvd hd)

private theorem openViroWidth_even_of_odd {a b c x : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (hx : x % 2 = 1) :
    (min (2 * ((min (min a b) (min c x) : ℕ) : ℤ))
      ((a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ))) % 2 = 0 := by
  generalize min (min a b) (min c x) = m
  generalize max (max a b) (max c x) = M
  rcases min_choice (2 * (m : ℤ)) ((a : ℤ) + b + c + x - 2 * (M : ℤ)) with h | h <;>
    rw [h] <;> omega

private theorem viroOpen_three_crit_pos {a b c x : ℕ}
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (hc : c % 3 ≠ 0) (hx : x % 3 ≠ 0) :
    (((x : ℝ) ∈ ⋃ u ∈ viroOpen (primeOmissionMonoid {3}) (a : ℝ) (b : ℝ),
      viroOpen (primeOmissionMonoid {3}) u (c : ℝ)) ↔
    let m := min (min a b) (min c x)
    let M := max (max a b) (max c x)
    let W : ℤ := min (2 * (m : ℤ)) ((a : ℤ) + b + c + x - 2 * M)
    3 ≤ W ∨ (W = 2 ∧ (m = 1 ∨ notThreeTwoMod3 a b c x))) := by
  dsimp only
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hx0 : 0 < x := by omega
  obtain ⟨L, hL_def⟩ : ∃ L : ℤ, L = max (max ((a : ℤ) - b) ((b : ℤ) - a)) (max ((c : ℤ) - x) ((x : ℤ) - c)) := ⟨_, rfl⟩
  obtain ⟨Un, hUn_def⟩ : ∃ Un : ℕ, Un = min (a + b) (c + x) := ⟨_, rfl⟩
  have hL0 : (0 : ℤ) ≤ L := by rw [hL_def]; exact le_max_of_le_left (le_max_iff.mpr (by omega))
  have hUL : (Un : ℤ) - L = min (2 * ((min (min a b) (min c x) : ℕ) : ℤ))
      ((a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ)) := by
    rw [hUn_def, hL_def]; exact openViroWidth_eq a b c x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u, hu, hxu⟩
    have huH := viroOpen_primeOmission_subset {3}
      ((mem_primeOmission_nat_iff ha0).mpr (fun p hp => by simp at hp; subst hp; exact not_dvd_of_mod_ne_zero ha))
      ((mem_primeOmission_nat_iff hb0).mpr (fun p hp => by simp at hp; subst hp; exact not_dvd_of_mod_ne_zero hb)) hu
    rcases primeOmission_subset_natH {3} huH with ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk
      have h1 := (viroOpen_primeOmission_mem_iff ha0 hb0).mp hu
      have hab : a = b := by by_contra hne; simp only [hne, ↓reduceIte] at h1; omega
      have hxc : x = c := by
        simp only [viroOpen, Nat.cast_zero, ↓reduceIte, Set.mem_singleton_iff] at hxu
        exact_mod_cast hxu
      subst hab; subst hxc
      rw [← hUL]
      have hm_eq : min (min a a) (min x x) = min a x := by omega
      have hM_eq : max (max a a) (max x x) = max a x := by omega
      have hUL_eq : (Un : ℤ) - L = 2 * ((min a x : ℕ) : ℤ) := by
        have h2 : (a : ℤ) + a + x + x - 2 * ((max a x : ℕ) : ℤ) = 2 * ((min a x : ℕ) : ℤ) := by
          simp only [Nat.cast_max, Nat.cast_min]; omega
        rw [hUL, hm_eq, hM_eq, h2, min_self]
      rw [hUL_eq, hm_eq]
      by_cases hm1 : min a x = 1
      · right; exact ⟨by omega, Or.inl hm1⟩
      · left; omega
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      have h1 := (viroOpen_primeOmission_mem_iff ha0 hb0).mp hu
      have h2 := (viroOpen_primeOmission_mem_iff hk0 hc0).mp hxu
      have hk3 : k % 3 ≠ 0 := by
        rcases h1.1 with hk0' | hnd
        · exact absurd hk0' hk
        · exact fun hm => hnd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
      have h1' : (a : ℤ) - b < k ∧ (b : ℤ) - a < k ∧ (k : ℤ) < a + b := by
        split_ifs at h1 <;> omega
      have h2' : (c : ℤ) - x < k ∧ (x : ℤ) - c < k ∧ (k : ℤ) < c + x := by
        split_ifs at h2 <;> omega
      have hk_bounds : L < (k : ℤ) ∧ (k : ℤ) < (Un : ℤ) := by
        rw [hL_def, hUn_def, Nat.cast_min, Nat.cast_add, Nat.cast_add]
        exact ⟨max_lt (max_lt h1'.1 h1'.2.1) (max_lt h2'.1 h2'.2.1), lt_min h1'.2.2 h2'.2.2⟩
      rw [← hUL]
      by_cases hW3 : 3 ≤ (Un : ℤ) - L
      · exact Or.inl hW3
      · have hW2 : (Un : ℤ) - L = 2 := by omega
        right; refine ⟨hW2, ?_⟩
        by_cases hm1 : min (min a b) (min c x) = 1
        · exact Or.inl hm1
        · right
          have hm2 : 2 ≤ min (min a b) (min c x) := by omega
          have hS2 : (a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ) = 2 := by
            have h2m : (4 : ℤ) ≤ 2 * ((min (min a b) (min c x) : ℕ) : ℤ) := by
              exact_mod_cast (by omega : 4 ≤ 2 * min (min a b) (min c x))
            have hmin := hUL.symm.trans hW2
            rcases min_choice (2 * ((min (min a b) (min c x) : ℕ) : ℤ))
                ((a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ)) with hm | hm <;>
              linarith
          have hk_eq : k = Un - 1 := by omega
          rw [hk_eq, hUn_def] at hk3
          exact (width_two_mod3_iff ha hb hc hx hm2 hS2).mp hk3
  · intro hcond
    rw [← hUL] at hcond
    have hmem_of_bounds : ∀ k : ℕ, 0 < k → k % 3 ≠ 0 → L < (k : ℤ) → (k : ℤ) < (Un : ℤ) →
        (k : ℝ) ∈ viroOpen (primeOmissionMonoid {3}) (a : ℝ) (b : ℝ) ∧
        (x : ℝ) ∈ viroOpen (primeOmissionMonoid {3}) (k : ℝ) (c : ℝ) := by
      intro k hk0 hk3 hkL hkU
      rw [hL_def] at hkL
      rw [hUn_def] at hkU
      have h1L : (a : ℤ) - b < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hkL
      have h2L : (b : ℤ) - a < k := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hkL
      have h3L : (c : ℤ) - x < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hkL
      have h4L : (x : ℤ) - c < k := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hkL
      have h1U : (k : ℤ) < a + b := lt_of_lt_of_le hkU (by exact_mod_cast min_le_left (a + b) (c + x))
      have h2U : (k : ℤ) < c + x := lt_of_lt_of_le hkU (by exact_mod_cast min_le_right (a + b) (c + x))
      constructor
      · rw [viroOpen_primeOmission_mem_iff ha0 hb0]
        refine ⟨Or.inr (fun p hp => by simp at hp; subst hp; exact not_dvd_of_mod_ne_zero hk3), ?_⟩
        split_ifs <;> omega
      · rw [viroOpen_primeOmission_mem_iff hk0 hc0]
        refine ⟨Or.inr (fun p hp => by simp at hp; subst hp; exact not_dvd_of_mod_ne_zero hx), ?_⟩
        split_ifs <;> omega
    rcases hcond with hge3 | ⟨heq2, hmin_or⟩
    · by_cases hk1 : (Un - 1) % 3 ≠ 0
      · exact ⟨((Un - 1 : ℕ) : ℝ), hmem_of_bounds (Un - 1) (by omega) hk1 (by omega) (by omega)⟩
      · exact ⟨((Un - 2 : ℕ) : ℝ), hmem_of_bounds (Un - 2) (by omega) (by omega) (by omega) (by omega)⟩
    · have hS_ge2 : 2 ≤ (a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ) :=
        (le_of_eq heq2.symm).trans (hUL.le.trans (min_le_right _ _))
      have hk1 : (Un - 1) % 3 ≠ 0 := by
        rw [hUn_def]
        rcases hmin_or with hm1 | hnot3
        · exact width_two_min_one_mod3 ha hb hc hx hm1 hS_ge2
        · by_cases hm1 : min (min a b) (min c x) = 1
          · exact width_two_min_one_mod3 ha hb hc hx hm1 hS_ge2
          · have hm2 : 2 ≤ min (min a b) (min c x) := by omega
            have hS2 : (a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ) = 2 := by
              have h2m : (4 : ℤ) ≤ 2 * ((min (min a b) (min c x) : ℕ) : ℤ) := by
                exact_mod_cast (by omega : 4 ≤ 2 * min (min a b) (min c x))
              have hmin := hUL.symm.trans heq2
              rcases min_choice (2 * ((min (min a b) (min c x) : ℕ) : ℤ))
                  ((a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ)) with hm | hm <;>
                linarith
            exact (width_two_mod3_iff ha hb hc hx hm2 hS2).mpr hnot3
      exact ⟨((Un - 1 : ℕ) : ℝ), hmem_of_bounds (Un - 1) (by omega) hk1 (by omega) (by omega)⟩

/-- Helper: `H_{3}` (`{0} ∪ ⟨ℙ \ {3}⟩`) is strictly `⊞_<`-associative.
    Uses the exact symmetric open-Viro width identity `openViroWidth_eq`
    and `width_two_mod3_iff` / `width_two_min_one_mod3`. -/
private theorem viroOpen_assoc_three :
    HyperAssoc (viroOpen (primeOmissionMonoid {3})) (primeOmissionMonoid {3}) := by
  have hcrit_zero : ∀ a b c : ℕ, a % 3 ≠ 0 → b % 3 ≠ 0 → c % 3 ≠ 0 →
      (((0 : ℝ) ∈ ⋃ u ∈ viroOpen (primeOmissionMonoid {3}) (a : ℝ) (b : ℝ),
        viroOpen (primeOmissionMonoid {3}) u (c : ℝ)) ↔
      2 * max (max a b) c < a + b + c) := by
    intro a b c ha hb hc
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hc0 : 0 < c := by omega
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, h0u⟩
      have huH := viroOpen_primeOmission_subset {3}
        ((mem_primeOmission_nat_iff ha0).mpr (fun p hp => by simp at hp; subst hp; exact not_dvd_of_mod_ne_zero ha))
        ((mem_primeOmission_nat_iff hb0).mpr (fun p hp => by simp at hp; subst hp; exact not_dvd_of_mod_ne_zero hb)) hu
      rcases primeOmission_subset_natH {3} huH with ⟨k, rfl⟩
      have hkc : k = c := by
        by_cases hk : k = 0
        · subst hk; simp only [viroOpen, Nat.cast_zero, ↓reduceIte, Set.mem_singleton_iff] at h0u
          have : c = 0 := by exact_mod_cast h0u.symm
          omega
        · have h1 := (viroOpen_primeOmission_mem_iff (k := 0) (Nat.pos_of_ne_zero hk) hc0).mp (by simpa using h0u)
          by_contra hne; simp only [hne, ↓reduceIte] at h1; omega
      subst hkc
      have h1 := (viroOpen_primeOmission_mem_iff ha0 hb0).mp hu
      split_ifs at h1 <;> omega
    · intro hlt
      refine ⟨(c : ℝ), ?_, ?_⟩
      · rw [viroOpen_primeOmission_mem_iff ha0 hb0]
        refine ⟨Or.inr (fun p hp => by simp at hp; subst hp; exact not_dvd_of_mod_ne_zero hc), ?_⟩
        split_ifs <;> omega
      · have h0 : ((0 : ℕ) : ℝ) ∈ viroOpen (primeOmissionMonoid {3}) (c : ℝ) (c : ℝ) := by
          rw [viroOpen_primeOmission_mem_iff hc0 hc0]; simp; omega
        simpa using h0
  intro a ha b hb c hc
  by_cases ha0 : a = 0
  · subst ha0; simp [viroOpen_zero_left]
  · by_cases hb0 : b = 0
    · subst hb0; simp [viroOpen_zero_left, viroOpen_zero_right]
    · by_cases hc0 : c = 0
      · subst hc0; simp [viroOpen_zero_right]
      · rcases ha with rfl | ⟨na, hna0, hna_nd, rfl⟩
        · exact absurd rfl ha0
        rcases hb with rfl | ⟨nb, hnb0, hnb_nd, rfl⟩
        · exact absurd rfl hb0
        rcases hc with rfl | ⟨nc, hnc0, hnc_nd, rfl⟩
        · exact absurd rfl hc0
        have ha3 : na % 3 ≠ 0 := fun hm => hna_nd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
        have hb3 : nb % 3 ≠ 0 := fun hm => hnb_nd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
        have hc3 : nc % 3 ≠ 0 := fun hm => hnc_nd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
        ext y
        by_cases hy : y ∈ primeOmissionMonoid {3}
        · have hR : (y ∈ ⋃ v ∈ viroOpen (primeOmissionMonoid {3}) (nb : ℝ) (nc : ℝ),
              viroOpen (primeOmissionMonoid {3}) (na : ℝ) v) ↔
              (y ∈ ⋃ v ∈ viroOpen (primeOmissionMonoid {3}) (nb : ℝ) (nc : ℝ),
              viroOpen (primeOmissionMonoid {3}) v (na : ℝ)) := by simp [viroOpen_comm]
          rw [hR]
          rcases hy with rfl | ⟨nx, hnx0, hnx_nd, rfl⟩
          · rw [hcrit_zero na nb nc ha3 hb3 hc3,
                hcrit_zero nb nc na hb3 hc3 ha3]; omega
          · have hx3 : nx % 3 ≠ 0 := fun hm => hnx_nd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
            rw [viroOpen_three_crit_pos ha3 hb3 hc3 hx3,
                viroOpen_three_crit_pos hb3 hc3 ha3 hx3]
            dsimp only
            have hm : min (min na nb) (min nc nx) = min (min nb nc) (min na nx) := by omega
            have hM : max (max na nb) (max nc nx) = max (max nb nc) (max na nx) := by omega
            have hS : (na : ℤ) + nb + nc + nx = (nb : ℤ) + nc + na + nx := by omega
            rw [hm, hM, hS, notThreeTwoMod3_cycle na nb nc nx]
        · constructor <;> intro h <;> simp only [Set.mem_iUnion, exists_prop] at h
          · rcases h with ⟨u, hu, hyu⟩
            have huH := viroOpen_primeOmission_subset {3}
              ((mem_primeOmission_nat_iff hna0).mpr hna_nd)
              ((mem_primeOmission_nat_iff hnb0).mpr hnb_nd) hu
            exact absurd (viroOpen_primeOmission_subset {3} huH
              ((mem_primeOmission_nat_iff hnc0).mpr hnc_nd) hyu) hy
          · rcases h with ⟨v, hv, hyv⟩
            have hvH := viroOpen_primeOmission_subset {3}
              ((mem_primeOmission_nat_iff hnb0).mpr hnb_nd)
              ((mem_primeOmission_nat_iff hnc0).mpr hnc_nd) hv
            exact absurd (viroOpen_primeOmission_subset {3}
              ((mem_primeOmission_nat_iff hna0).mpr hna_nd) hvH hyv) hy

private theorem not_dvd_two_three {n : ℕ} (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    ∀ p ∈ ({2, 3} : Finset ℕ), ¬ p ∣ n := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact not_dvd_of_mod_ne_zero (by rw [h2]; decide)
  · exact not_dvd_of_mod_ne_zero h3

private theorem viroOpen_two_three_crit_pos {a b c x : ℕ}
    (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0) (hb2 : b % 2 = 1) (hb3 : b % 3 ≠ 0)
    (hc2 : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hx2 : x % 2 = 1) (hx3 : x % 3 ≠ 0) :
    (((x : ℝ) ∈ ⋃ u ∈ viroOpen (primeOmissionMonoid {2, 3}) (a : ℝ) (b : ℝ),
      viroOpen (primeOmissionMonoid {2, 3}) u (c : ℝ)) ↔
    let m := min (min a b) (min c x)
    let M := max (max a b) (max c x)
    let W : ℤ := min (2 * (m : ℤ)) ((a : ℤ) + b + c + x - 2 * M)
    4 ≤ W ∨ (W = 2 ∧ (m = 1 ∨ notThreeTwoMod3 a b c x))) := by
  dsimp only
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hx0 : 0 < x := by omega
  obtain ⟨L, hL_def⟩ : ∃ L : ℤ, L = max (max ((a : ℤ) - b) ((b : ℤ) - a)) (max ((c : ℤ) - x) ((x : ℤ) - c)) := ⟨_, rfl⟩
  obtain ⟨Un, hUn_def⟩ : ∃ Un : ℕ, Un = min (a + b) (c + x) := ⟨_, rfl⟩
  have hL0 : (0 : ℤ) ≤ L := by rw [hL_def]; exact le_max_of_le_left (le_max_iff.mpr (by omega))
  have hUL : (Un : ℤ) - L = min (2 * ((min (min a b) (min c x) : ℕ) : ℤ))
      ((a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ)) := by
    rw [hUn_def, hL_def]; exact openViroWidth_eq a b c x
  have hUL_even : ((Un : ℤ) - L) % 2 = 0 := by
    rw [hUL]; exact openViroWidth_even_of_odd ha2 hb2 hc2 hx2
  have hUn_even : Un % 2 = 0 := by
    rw [hUn_def]; rcases min_choice (a + b) (c + x) with h | h <;> rw [h] <;> omega
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u, hu, hxu⟩
    have huH := viroOpen_primeOmission_subset {2, 3}
      ((mem_primeOmission_nat_iff ha0).mpr (not_dvd_two_three ha2 ha3))
      ((mem_primeOmission_nat_iff hb0).mpr (not_dvd_two_three hb2 hb3)) hu
    rcases primeOmission_subset_natH {2, 3} huH with ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk
      have h1 := (viroOpen_primeOmission_mem_iff ha0 hb0).mp hu
      have hab : a = b := by by_contra hne; simp only [hne, ↓reduceIte] at h1; omega
      have hxc : x = c := by
        simp only [viroOpen, Nat.cast_zero, ↓reduceIte, Set.mem_singleton_iff] at hxu
        exact_mod_cast hxu
      subst hab; subst hxc
      rw [← hUL]
      have hm_eq : min (min a a) (min x x) = min a x := by omega
      have hM_eq : max (max a a) (max x x) = max a x := by omega
      have hUL_eq : (Un : ℤ) - L = 2 * ((min a x : ℕ) : ℤ) := by
        have h2 : (a : ℤ) + a + x + x - 2 * ((max a x : ℕ) : ℤ) = 2 * ((min a x : ℕ) : ℤ) := by
          simp only [Nat.cast_max, Nat.cast_min]; omega
        rw [hUL, hm_eq, hM_eq, h2, min_self]
      rw [hUL_eq, hm_eq]
      by_cases hm1 : min a x = 1
      · right; exact ⟨by omega, Or.inl hm1⟩
      · left; omega
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      have h1 := (viroOpen_primeOmission_mem_iff ha0 hb0).mp hu
      have h2 := (viroOpen_primeOmission_mem_iff hk0 hc0).mp hxu
      have hk3 : k % 3 ≠ 0 := by
        rcases h1.1 with hk0' | hnd
        · exact absurd hk0' hk
        · exact fun hm => hnd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
      have h1' : (a : ℤ) - b < k ∧ (b : ℤ) - a < k ∧ (k : ℤ) < a + b := by
        split_ifs at h1 <;> omega
      have h2' : (c : ℤ) - x < k ∧ (x : ℤ) - c < k ∧ (k : ℤ) < c + x := by
        split_ifs at h2 <;> omega
      have hk_bounds : L < (k : ℤ) ∧ (k : ℤ) < (Un : ℤ) := by
        rw [hL_def, hUn_def, Nat.cast_min, Nat.cast_add, Nat.cast_add]
        exact ⟨max_lt (max_lt h1'.1 h1'.2.1) (max_lt h2'.1 h2'.2.1), lt_min h1'.2.2 h2'.2.2⟩
      rw [← hUL]
      by_cases hW4 : 4 ≤ (Un : ℤ) - L
      · exact Or.inl hW4
      · have hW2 : (Un : ℤ) - L = 2 := by omega
        right; refine ⟨hW2, ?_⟩
        by_cases hm1 : min (min a b) (min c x) = 1
        · exact Or.inl hm1
        · right
          have hm2 : 2 ≤ min (min a b) (min c x) := by omega
          have hS2 : (a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ) = 2 := by
            have h2m : (4 : ℤ) ≤ 2 * ((min (min a b) (min c x) : ℕ) : ℤ) := by
              exact_mod_cast (by omega : 4 ≤ 2 * min (min a b) (min c x))
            have hmin := hUL.symm.trans hW2
            rcases min_choice (2 * ((min (min a b) (min c x) : ℕ) : ℤ))
                ((a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ)) with hm | hm <;>
              linarith
          have hk_eq : k = Un - 1 := by omega
          rw [hk_eq, hUn_def] at hk3
          exact (width_two_mod3_iff ha3 hb3 hc3 hx3 hm2 hS2).mp hk3
  · intro hcond
    rw [← hUL] at hcond
    have hmem_of_bounds : ∀ k : ℕ, 0 < k → k % 2 = 1 → k % 3 ≠ 0 → L < (k : ℤ) → (k : ℤ) < (Un : ℤ) →
        (k : ℝ) ∈ viroOpen (primeOmissionMonoid {2, 3}) (a : ℝ) (b : ℝ) ∧
        (x : ℝ) ∈ viroOpen (primeOmissionMonoid {2, 3}) (k : ℝ) (c : ℝ) := by
      intro k hk0 hk2 hk3 hkL hkU
      rw [hL_def] at hkL
      rw [hUn_def] at hkU
      have h1L : (a : ℤ) - b < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hkL
      have h2L : (b : ℤ) - a < k := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hkL
      have h3L : (c : ℤ) - x < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hkL
      have h4L : (x : ℤ) - c < k := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hkL
      have h1U : (k : ℤ) < a + b := lt_of_lt_of_le hkU (by exact_mod_cast min_le_left (a + b) (c + x))
      have h2U : (k : ℤ) < c + x := lt_of_lt_of_le hkU (by exact_mod_cast min_le_right (a + b) (c + x))
      constructor
      · rw [viroOpen_primeOmission_mem_iff ha0 hb0]
        refine ⟨Or.inr (not_dvd_two_three hk2 hk3), ?_⟩
        split_ifs <;> omega
      · rw [viroOpen_primeOmission_mem_iff hk0 hc0]
        refine ⟨Or.inr (not_dvd_two_three hx2 hx3), ?_⟩
        split_ifs <;> omega
    rcases hcond with hge4 | ⟨heq2, hmin_or⟩
    · by_cases hk1 : (Un - 1) % 3 ≠ 0
      · exact ⟨((Un - 1 : ℕ) : ℝ), hmem_of_bounds (Un - 1) (by omega) (by omega) hk1 (by omega) (by omega)⟩
      · exact ⟨((Un - 3 : ℕ) : ℝ), hmem_of_bounds (Un - 3) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · have hS_ge2 : 2 ≤ (a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ) :=
        (le_of_eq heq2.symm).trans (hUL.le.trans (min_le_right _ _))
      have hk1 : (Un - 1) % 3 ≠ 0 := by
        rw [hUn_def]
        rcases hmin_or with hm1 | hnot3
        · exact width_two_min_one_mod3 ha3 hb3 hc3 hx3 hm1 hS_ge2
        · by_cases hm1 : min (min a b) (min c x) = 1
          · exact width_two_min_one_mod3 ha3 hb3 hc3 hx3 hm1 hS_ge2
          · have hm2 : 2 ≤ min (min a b) (min c x) := by omega
            have hS2 : (a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ) = 2 := by
              have h2m : (4 : ℤ) ≤ 2 * ((min (min a b) (min c x) : ℕ) : ℤ) := by
                exact_mod_cast (by omega : 4 ≤ 2 * min (min a b) (min c x))
              have hmin := hUL.symm.trans heq2
              rcases min_choice (2 * ((min (min a b) (min c x) : ℕ) : ℤ))
                  ((a : ℤ) + b + c + x - 2 * ((max (max a b) (max c x) : ℕ) : ℤ)) with hm | hm <;>
                linarith
            exact (width_two_mod3_iff ha3 hb3 hc3 hx3 hm2 hS2).mpr hnot3
      exact ⟨((Un - 1 : ℕ) : ℝ), hmem_of_bounds (Un - 1) (by omega) (by omega) hk1 (by omega) (by omega)⟩

/-- Helper: `H_{2,3}` (`{0} ∪ ⟨ℙ \ {2, 3}⟩`) is strictly `⊞_<`-associative. -/
private theorem viroOpen_assoc_two_three :
    HyperAssoc (viroOpen (primeOmissionMonoid {2, 3})) (primeOmissionMonoid {2, 3}) := by
  have hcrit_zero : ∀ a b c : ℕ,
      a % 2 = 1 → a % 3 ≠ 0 → b % 2 = 1 → b % 3 ≠ 0 → c % 2 = 1 → c % 3 ≠ 0 →
      (((0 : ℝ) ∈ ⋃ u ∈ viroOpen (primeOmissionMonoid {2, 3}) (a : ℝ) (b : ℝ),
        viroOpen (primeOmissionMonoid {2, 3}) u (c : ℝ)) ↔
      2 * max (max a b) c < a + b + c) := by
    intro a b c ha2 ha3 hb2 hb3 hc2 hc3
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hc0 : 0 < c := by omega
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, h0u⟩
      have huH := viroOpen_primeOmission_subset {2, 3}
        ((mem_primeOmission_nat_iff ha0).mpr (not_dvd_two_three ha2 ha3))
        ((mem_primeOmission_nat_iff hb0).mpr (not_dvd_two_three hb2 hb3)) hu
      rcases primeOmission_subset_natH {2, 3} huH with ⟨k, rfl⟩
      have hkc : k = c := by
        by_cases hk : k = 0
        · subst hk; simp only [viroOpen, Nat.cast_zero, ↓reduceIte, Set.mem_singleton_iff] at h0u
          have : c = 0 := by exact_mod_cast h0u.symm
          omega
        · have h1 := (viroOpen_primeOmission_mem_iff (k := 0) (Nat.pos_of_ne_zero hk) hc0).mp (by simpa using h0u)
          by_contra hne; simp only [hne, ↓reduceIte] at h1; omega
      subst hkc
      have h1 := (viroOpen_primeOmission_mem_iff ha0 hb0).mp hu
      split_ifs at h1 <;> omega
    · intro hlt
      refine ⟨(c : ℝ), ?_, ?_⟩
      · rw [viroOpen_primeOmission_mem_iff ha0 hb0]
        refine ⟨Or.inr (not_dvd_two_three hc2 hc3), ?_⟩
        split_ifs <;> omega
      · have h0 : ((0 : ℕ) : ℝ) ∈ viroOpen (primeOmissionMonoid {2, 3}) (c : ℝ) (c : ℝ) := by
          rw [viroOpen_primeOmission_mem_iff hc0 hc0]; simp; omega
        simpa using h0
  intro a ha b hb c hc
  by_cases ha0 : a = 0
  · subst ha0; simp [viroOpen_zero_left]
  · by_cases hb0 : b = 0
    · subst hb0; simp [viroOpen_zero_left, viroOpen_zero_right]
    · by_cases hc0 : c = 0
      · subst hc0; simp [viroOpen_zero_right]
      · rcases ha with rfl | ⟨na, hna0, hna_nd, rfl⟩
        · exact absurd rfl ha0
        rcases hb with rfl | ⟨nb, hnb0, hnb_nd, rfl⟩
        · exact absurd rfl hb0
        rcases hc with rfl | ⟨nc, hnc0, hnc_nd, rfl⟩
        · exact absurd rfl hc0
        have ha2 : na % 2 = 1 := by have := hna_nd 2 (by simp); omega
        have ha3 : na % 3 ≠ 0 := fun hm => hna_nd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
        have hb2 : nb % 2 = 1 := by have := hnb_nd 2 (by simp); omega
        have hb3 : nb % 3 ≠ 0 := fun hm => hnb_nd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
        have hc2 : nc % 2 = 1 := by have := hnc_nd 2 (by simp); omega
        have hc3 : nc % 3 ≠ 0 := fun hm => hnc_nd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
        ext y
        by_cases hy : y ∈ primeOmissionMonoid {2, 3}
        · have hR : (y ∈ ⋃ v ∈ viroOpen (primeOmissionMonoid {2, 3}) (nb : ℝ) (nc : ℝ),
              viroOpen (primeOmissionMonoid {2, 3}) (na : ℝ) v) ↔
              (y ∈ ⋃ v ∈ viroOpen (primeOmissionMonoid {2, 3}) (nb : ℝ) (nc : ℝ),
              viroOpen (primeOmissionMonoid {2, 3}) v (na : ℝ)) := by simp [viroOpen_comm]
          rw [hR]
          rcases hy with rfl | ⟨nx, hnx0, hnx_nd, rfl⟩
          · rw [hcrit_zero na nb nc ha2 ha3 hb2 hb3 hc2 hc3,
                hcrit_zero nb nc na hb2 hb3 hc2 hc3 ha2 ha3]; omega
          · have hx2 : nx % 2 = 1 := by have := hnx_nd 2 (by simp); omega
            have hx3 : nx % 3 ≠ 0 := fun hm => hnx_nd 3 (by simp) (Nat.dvd_of_mod_eq_zero hm)
            rw [viroOpen_two_three_crit_pos ha2 ha3 hb2 hb3 hc2 hc3 hx2 hx3,
                viroOpen_two_three_crit_pos hb2 hb3 hc2 hc3 ha2 ha3 hx2 hx3]
            dsimp only
            have hm : min (min na nb) (min nc nx) = min (min nb nc) (min na nx) := by omega
            have hM : max (max na nb) (max nc nx) = max (max nb nc) (max na nx) := by omega
            have hS : (na : ℤ) + nb + nc + nx = (nb : ℤ) + nc + na + nx := by omega
            rw [hm, hM, hS, notThreeTwoMod3_cycle na nb nc nx]
        · constructor <;> intro h <;> simp only [Set.mem_iUnion, exists_prop] at h
          · rcases h with ⟨u, hu, hyu⟩
            have huH := viroOpen_primeOmission_subset {2, 3}
              ((mem_primeOmission_nat_iff hna0).mpr hna_nd)
              ((mem_primeOmission_nat_iff hnb0).mpr hnb_nd) hu
            exact absurd (viroOpen_primeOmission_subset {2, 3} huH
              ((mem_primeOmission_nat_iff hnc0).mpr hnc_nd) hyu) hy
          · rcases h with ⟨v, hv, hyv⟩
            have hvH := viroOpen_primeOmission_subset {2, 3}
              ((mem_primeOmission_nat_iff hnb0).mpr hnb_nd)
              ((mem_primeOmission_nat_iff hnc0).mpr hnc_nd) hv
            exact absurd (viroOpen_primeOmission_subset {2, 3}
              ((mem_primeOmission_nat_iff hna0).mpr hna_nd) hvH hyv) hy

/-- Universal CRT odd-witness refutation of `⊞_<`-associativity whenever `S` contains a prime `p ≥ 5`. -/
private theorem viroOpen_not_assoc_of_prime_ge_five {S : Finset ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p) {p₀ : ℕ} (hp₀ : p₀ ∈ S) (hp₀5 : 5 ≤ p₀) :
    ¬ HyperAssoc (viroOpen (primeOmissionMonoid S)) (primeOmissionMonoid S) := by
  intro hassoc
  let S5 : Finset ℕ := S.filter (fun q => 5 ≤ q)
  set Q' : ℕ := ∏ q ∈ S5, q
  have hQ'_pos : 0 < Q' := Finset.prod_pos fun q hq => (hprime q (Finset.mem_filter.mp hq).1).pos
  have hp₀_dvd_Q' : p₀ ∣ Q' :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp₀, hp₀5⟩)
  have hQ'_ge5 : 5 ≤ Q' := le_trans hp₀5 (Nat.le_of_dvd hQ'_pos hp₀_dvd_Q')
  have hcop6Q : Nat.Coprime 6 Q' := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hqp := hprime q (Finset.mem_filter.mp hq).1
    have hq5 := (Finset.mem_filter.mp hq).2
    refine hqp.coprime_iff_not_dvd.mpr ?_ |>.symm
    intro hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    have hq_ne6 : q ≠ 6 := by intro h6; subst h6; exact absurd hqp (by decide)
    have hq5' : q = 5 := by omega
    subst hq5'; norm_num at hdvd
  -- CRT witnesses b, h, m with b ≥ 2, h > 2b, m > 3h
  let b₀ := (Nat.chineseRemainder hcop6Q 1 4).val
  let hb₀ := (Nat.chineseRemainder hcop6Q 1 4).property
  let h₀ := (Nat.chineseRemainder hcop6Q 5 2).val
  let hh₀ := (Nat.chineseRemainder hcop6Q 5 2).property
  let m₀ := (Nat.chineseRemainder hcop6Q 5 0).val
  let hm₀ := (Nat.chineseRemainder hcop6Q 5 0).property
  set M : ℕ := 6 * Q'
  have hM_pos : 0 < M := Nat.mul_pos (by norm_num) hQ'_pos
  set b : ℕ := b₀ + M
  set h : ℕ := h₀ + (2 * b + 1) * M
  set m : ℕ := m₀ + (3 * h + 1) * M
  have hb_ge2 : 2 ≤ b := by omega
  have hh_gt : 2 * b < h := by
    have : 2 * b + 1 ≤ (2 * b + 1) * M := Nat.le_mul_of_pos_right _ hM_pos
    omega
  have hm_gt : 3 * h < m := by
    have : 3 * h + 1 ≤ (3 * h + 1) * M := Nat.le_mul_of_pos_right _ hM_pos
    omega
  have hb6 : b % 6 = 1 := by
    have : b ≡ b₀ [MOD 6] := by
      simp [b, M, Nat.ModEq, Nat.add_mul_mod_self_left]
    have h1 := this.trans hb₀.1
    simpa [Nat.ModEq] using h1
  have hbQ : b % Q' = 4 := by
    have : b ≡ b₀ [MOD Q'] := by
      simp [b, M, Nat.ModEq, Nat.add_mul_mod_self_right]
    have h1 := this.trans hb₀.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 4 < Q')] at h1
    exact h1
  have hh6 : h % 6 = 5 := by
    have : h ≡ h₀ [MOD 6] := by
      simp only [h, M, Nat.ModEq]
      rw [show (2 * b + 1) * (6 * Q') = 6 * ((2 * b + 1) * Q') by ring, Nat.add_mul_mod_self_left]
    have h1 := this.trans hh₀.1
    simpa [Nat.ModEq] using h1
  have hhQ : h % Q' = 2 := by
    have : h ≡ h₀ [MOD Q'] := by
      simp only [h, M, Nat.ModEq]
      rw [show (2 * b + 1) * (6 * Q') = ((2 * b + 1) * 6) * Q' by ring, Nat.add_mul_mod_self_right]
    have h1 := this.trans hh₀.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 < Q')] at h1
    exact h1
  have hm6 : m % 6 = 5 := by
    have : m ≡ m₀ [MOD 6] := by
      simp only [m, M, Nat.ModEq]
      rw [show (3 * h + 1) * (6 * Q') = 6 * ((3 * h + 1) * Q') by ring, Nat.add_mul_mod_self_left]
    have h1 := this.trans hm₀.1
    simpa [Nat.ModEq] using h1
  have hmQ : m % Q' = 0 := by
    have : m ≡ m₀ [MOD Q'] := by
      simp only [m, M, Nat.ModEq]
      rw [show (3 * h + 1) * (6 * Q') = ((3 * h + 1) * 6) * Q' by ring, Nat.add_mul_mod_self_right]
    have h1 := this.trans hm₀.2
    simpa [Nat.ModEq] using h1
  -- Define a, c, x
  set a : ℕ := m + b - 1
  set c : ℕ := h + 1 - b
  set x : ℕ := m - h + b
  -- Membership of a, b, c, x, h in H_S
  have hmem_of_mod : ∀ n : ℕ, 0 < n → n % 6 ∈ ({1, 5} : Finset ℕ) →
      (∀ q ∈ S5, n % q ≠ 0) → (n : ℝ) ∈ primeOmissionMonoid S := by
    intro n hn0 hn6 hnq
    rw [mem_primeOmission_nat_iff hn0]
    intro p hpS hdvd
    have hp := hprime p hpS
    by_cases hp5 : 5 ≤ p
    · exact hnq p (Finset.mem_filter.mpr ⟨hpS, hp5⟩) (Nat.mod_eq_zero_of_dvd hdvd)
    · have hp23 : p = 2 ∨ p = 3 := by
        have := hp.two_le
        have hp4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn6
      have hmod0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rcases hp23 with rfl | rfl <;> omega
  have hmod_q : ∀ {n r q : ℕ}, q ∈ S5 → n % Q' = r → n % q = r % q := by
    intro n r q hq hnQ
    have hq_dvd : q ∣ Q' := Finset.dvd_prod_of_mem _ hq
    rw [← hnQ]
    exact (Nat.mod_mod_of_dvd n hq_dvd).symm
  have hb_mem : (b : ℝ) ∈ primeOmissionMonoid S := hmem_of_mod b (by omega) (by simp [hb6]) fun q hq => by
    have hq5 := (Finset.mem_filter.mp hq).2
    rw [hmod_q hq hbQ, Nat.mod_eq_of_lt (by omega : 4 < q)]; omega
  have hh_mem : (h : ℝ) ∈ primeOmissionMonoid S := hmem_of_mod h (by omega) (by simp [hh6]) fun q hq => by
    have hq5 := (Finset.mem_filter.mp hq).2
    rw [hmod_q hq hhQ, Nat.mod_eq_of_lt (by omega : 2 < q)]; omega
  have ha_mem : (a : ℝ) ∈ primeOmissionMonoid S := hmem_of_mod a (by omega) (by
    have : a % 6 = 5 := by omega
    simp [this]) fun q hq => by
    have hq5 := (Finset.mem_filter.mp hq).2
    have hq_dvd : q ∣ Q' := Finset.dvd_prod_of_mem _ hq
    have hm_q : m % q = 0 := by rw [hmod_q hq hmQ]; simp
    have hb_q : b % q = 4 := by rw [hmod_q hq hbQ, Nat.mod_eq_of_lt (by omega)]
    have ha_q : a % q = 3 := by
      have h1 : a + 1 = m + b := by omega
      have hmod : (a + 1) % q = (m + b) % q := congr_arg (· % q) h1
      rw [Nat.add_mod m b, hm_q, hb_q, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 4 < q),
          Nat.add_mod a 1, Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
      have hmod_lt : a % q < q := Nat.mod_lt a (by omega : 0 < q)
      by_cases hlt : a % q + 1 < q
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · have heq : a % q + 1 = q := by omega
        rw [heq, Nat.mod_self] at hmod; omega
    omega
  have hc_mem : (c : ℝ) ∈ primeOmissionMonoid S := hmem_of_mod c (by omega) (by
    have : c % 6 = 5 := by omega
    simp [this]) fun q hq => by
    have hq5 := (Finset.mem_filter.mp hq).2
    have hh_q : h % q = 2 := by rw [hmod_q hq hhQ, Nat.mod_eq_of_lt (by omega)]
    have hb_q : b % q = 4 := by rw [hmod_q hq hbQ, Nat.mod_eq_of_lt (by omega)]
    intro hc0
    have h1 : c + b = h + 1 := by omega
    have hmod : (c + b) % q = (h + 1) % q := congr_arg (· % q) h1
    rw [Nat.add_mod, hc0, hb_q, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 4 < q),
        Nat.add_mod, hh_q, Nat.mod_eq_of_lt (by omega : 1 < q),
        Nat.mod_eq_of_lt (by omega : 2 + 1 < q)] at hmod
    omega
  have hx_mem : (x : ℝ) ∈ primeOmissionMonoid S := hmem_of_mod x (by omega) (by
    have : x % 6 = 1 := by omega
    simp [this]) fun q hq => by
    have hq5 := (Finset.mem_filter.mp hq).2
    have hm_q : m % q = 0 := by rw [hmod_q hq hmQ]; simp
    have hh_q : h % q = 2 := by rw [hmod_q hq hhQ, Nat.mod_eq_of_lt (by omega)]
    have hb_q : b % q = 4 := by rw [hmod_q hq hbQ, Nat.mod_eq_of_lt (by omega)]
    intro hx0
    have h1 : x + h = m + b := by omega
    have hmod : (x + h) % q = (m + b) % q := congr_arg (· % q) h1
    rw [Nat.add_mod, hx0, hh_q, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 < q),
        Nat.add_mod, hm_q, hb_q, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 4 < q)] at hmod
    omega
  have hm_not_mem : (m : ℝ) ∉ primeOmissionMonoid S := by
    rw [mem_primeOmission_nat_iff (by omega : 0 < m)]
    push Not
    exact ⟨p₀, hp₀, dvd_trans hp₀_dvd_Q' (Nat.dvd_of_mod_eq_zero hmQ)⟩
  -- Show x ∈ a ⊞_< (b ⊞_< c) via witness h
  have hx_R : (x : ℝ) ∈ ⋃ v ∈ viroOpen (primeOmissionMonoid S) (b : ℝ) (c : ℝ),
      viroOpen (primeOmissionMonoid S) (a : ℝ) v := by
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨(h : ℝ), ?_, ?_⟩
    · rw [viroOpen_primeOmission_mem_iff (by omega : 0 < b) (by omega : 0 < c)]
      refine ⟨Or.inr ((mem_primeOmission_nat_iff (by omega : 0 < h)).mp hh_mem), ?_⟩
      have hbc : b ≠ c := by omega
      simp only [hbc, ↓reduceIte]; omega
    · rw [viroOpen_primeOmission_mem_iff (by omega : 0 < a) (by omega : 0 < h)]
      refine ⟨Or.inr ((mem_primeOmission_nat_iff (by omega : 0 < x)).mp hx_mem), ?_⟩
      have hah : a ≠ h := by omega
      simp only [hah, ↓reduceIte]; omega
  -- Show x ∉ (a ⊞_< b) ⊞_< c (unique candidate u = m ∉ H_S)
  have hx_not_L : (x : ℝ) ∉ ⋃ u ∈ viroOpen (primeOmissionMonoid S) (a : ℝ) (b : ℝ),
      viroOpen (primeOmissionMonoid S) u (c : ℝ) := by
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro u hu hxu
    have huH := viroOpen_primeOmission_subset S ha_mem hb_mem hu
    rcases primeOmission_subset_natH S huH with ⟨k, rfl⟩
    have h1 := (viroOpen_primeOmission_mem_iff (by omega : 0 < a) (by omega : 0 < b)).mp hu
    have hab : a ≠ b := by omega
    simp only [hab, ↓reduceIte] at h1
    have hk_gt_c : c < k := by omega
    have hk_pos : 0 < k := by omega
    have h2 := (viroOpen_primeOmission_mem_iff hk_pos (by omega : 0 < c)).mp hxu
    have hkc : k ≠ c := by omega
    simp only [hkc, ↓reduceIte] at h2
    have hkm : k = m := by omega
    subst hkm
    exact hm_not_mem huH
  rw [hassoc (a : ℝ) ha_mem (b : ℝ) hb_mem (c : ℝ) hc_mem] at hx_not_L
  exact hx_not_L hx_R

/-- **Headline Theorem 5 (`prime_omission_4_vs_3`):**
    For any finite set of primes `S ⊆ ℙ`, letting `H_S = {0} ∪ ⟨ℙ \ S⟩`:
      - `(H_S, ⊞_<)` is strictly hyper-associative iff `S ⊆ {2, 3}` (4 monoids);
      - `(H_S, ⊞_≤)` is strictly hyper-associative iff `S = ∅ ∨ S = {2} ∨ S = {2, 3}` (3 monoids). -/
theorem prime_omission_4_vs_3 (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p) :
    (HyperAssoc (viroOpen (primeOmissionMonoid S)) (primeOmissionMonoid S) ↔
      S ⊆ ({2, 3} : Finset ℕ)) ∧
    (HyperAssoc (viroClosed (primeOmissionMonoid S)) (primeOmissionMonoid S) ↔
      S = ∅ ∨ S = {2} ∨ S = {2, 3}) := by
  have hS_empty : primeOmissionMonoid ∅ = natH := by
    ext x
    simp only [primeOmissionMonoid, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and, natH, Set.mem_range]
    constructor
    · rintro (rfl | ⟨n, _, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      by_cases hn : n = 0
      · left; simp [hn]
      · right; exact ⟨n, Nat.pos_of_ne_zero hn, rfl⟩
  have hclosed_empty : HyperAssoc (viroClosed (primeOmissionMonoid ∅)) (primeOmissionMonoid ∅) := by
    rw [hS_empty]
    exact viro_closed_assoc_add_submonoid natH ⟨0, by simp⟩
      (by rintro _ ⟨n, rfl⟩; exact Nat.cast_nonneg n)
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, by push_cast; rfl⟩)
  have hclosed_two : HyperAssoc (viroClosed (primeOmissionMonoid {2})) (primeOmissionMonoid {2}) := by
    intro a ha b hb c hc
    have hL : (⋃ u ∈ viroClosed (primeOmissionMonoid {2}) a b,
        viroClosed (primeOmissionMonoid {2}) u c) =
        (⋃ u ∈ viroOpen (primeOmissionMonoid {2}) a b,
        viroOpen (primeOmissionMonoid {2}) u c) := by
      rw [viroClosed_eq_viroOpen_of_two_mem (by simp) ha hb]
      refine Set.iUnion₂_congr fun u hu => ?_
      exact viroClosed_eq_viroOpen_of_two_mem (by simp)
        (viroOpen_primeOmission_subset {2} ha hb hu) hc
    have hR : (⋃ v ∈ viroClosed (primeOmissionMonoid {2}) b c,
        viroClosed (primeOmissionMonoid {2}) a v) =
        (⋃ v ∈ viroOpen (primeOmissionMonoid {2}) b c,
        viroOpen (primeOmissionMonoid {2}) a v) := by
      rw [viroClosed_eq_viroOpen_of_two_mem (by simp) hb hc]
      refine Set.iUnion₂_congr fun v hv => ?_
      exact viroClosed_eq_viroOpen_of_two_mem (by simp) ha
        (viroOpen_primeOmission_subset {2} hb hc hv)
    rw [hL, hR]
    exact viroOpen_assoc_two a ha b hb c hc
  have hclosed_two_three :
      HyperAssoc (viroClosed (primeOmissionMonoid {2, 3})) (primeOmissionMonoid {2, 3}) := by
    intro a ha b hb c hc
    have hL : (⋃ u ∈ viroClosed (primeOmissionMonoid {2, 3}) a b,
        viroClosed (primeOmissionMonoid {2, 3}) u c) =
        (⋃ u ∈ viroOpen (primeOmissionMonoid {2, 3}) a b,
        viroOpen (primeOmissionMonoid {2, 3}) u c) := by
      rw [viroClosed_eq_viroOpen_of_two_mem (by simp) ha hb]
      refine Set.iUnion₂_congr fun u hu => ?_
      exact viroClosed_eq_viroOpen_of_two_mem (by simp)
        (viroOpen_primeOmission_subset {2, 3} ha hb hu) hc
    have hR : (⋃ v ∈ viroClosed (primeOmissionMonoid {2, 3}) b c,
        viroClosed (primeOmissionMonoid {2, 3}) a v) =
        (⋃ v ∈ viroOpen (primeOmissionMonoid {2, 3}) b c,
        viroOpen (primeOmissionMonoid {2, 3}) a v) := by
      rw [viroClosed_eq_viroOpen_of_two_mem (by simp) hb hc]
      refine Set.iUnion₂_congr fun v hv => ?_
      exact viroClosed_eq_viroOpen_of_two_mem (by simp) ha
        (viroOpen_primeOmission_subset {2, 3} hb hc hv)
    rw [hL, hR]
    exact viroOpen_assoc_two_three a ha b hb c hc
  -- Helper: if 2 ∉ S and 3 ∈ S, closed Viro fails at (1, 1, 2) ↦ 4
  have hclosed_fail_three : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) → 2 ∉ T → 3 ∈ T →
      ¬ HyperAssoc (viroClosed (primeOmissionMonoid T)) (primeOmissionMonoid T) := by
    intro T hT h2 h3 hassoc
    have h1T : (1 : ℝ) ∈ primeOmissionMonoid T := by
      simpa using (mem_primeOmission_nat_iff (S := T) (n := 1) (by norm_num)).mpr
        (fun p hp => (hT p hp).not_dvd_one)
    have h2T : (2 : ℝ) ∈ primeOmissionMonoid T := by
      simpa using (mem_primeOmission_nat_iff (S := T) (n := 2) (by norm_num)).mpr fun p hp hd => by
        have := (Nat.prime_dvd_prime_iff_eq (hT p hp) Nat.prime_two).mp hd
        exact h2 (this ▸ hp)
    have h4T : (4 : ℝ) ∈ primeOmissionMonoid T := by
      simpa using (mem_primeOmission_nat_iff (S := T) (n := 4) (by norm_num)).mpr fun p hp hd => by
        have hd2 : p ∣ 2 ^ 2 := by simpa using hd
        have := (Nat.prime_dvd_prime_iff_eq (hT p hp) Nat.prime_two).mp ((hT p hp).dvd_of_dvd_pow hd2)
        exact h2 (this ▸ hp)
    have h3nT : (3 : ℝ) ∉ primeOmissionMonoid T := by
      intro hmem
      have := (mem_primeOmission_nat_iff (S := T) (n := 3) (by norm_num)).mp (by simpa using hmem)
      exact this 3 h3 (dvd_refl 3)
    have h4L : (4 : ℝ) ∈ ⋃ u ∈ viroClosed (primeOmissionMonoid T) 1 1,
        viroClosed (primeOmissionMonoid T) u 2 := by
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨2, ?_, ?_⟩
      · simp [viroClosed, h2T]; norm_num
      · simp [viroClosed, h4T]; norm_num
    have h4nR : (4 : ℝ) ∉ ⋃ v ∈ viroClosed (primeOmissionMonoid T) 1 2,
        viroClosed (primeOmissionMonoid T) 1 v := by
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro v hv h4v
      simp only [viroClosed, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hv
      have hv_nat := primeOmission_subset_natH T hv.1
      rcases hv_nat with ⟨k, rfl⟩
      have hk_le3 : k ≤ 3 := by
        have : (k : ℝ) ≤ 3 := by linarith [hv.2.2]
        exact_mod_cast this
      have hk_ne3 : k ≠ 3 := fun h => h3nT (by simpa [h] using hv.1)
      have hk_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
      by_cases hk0 : k = 0
      · subst hk0; simp [viroClosed] at h4v
      · have hk0R : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        simp only [viroClosed, one_ne_zero, hk0R, ↓reduceIte, Set.mem_ofPred_eq] at h4v
        linarith [h4v.2.2]
    rw [hassoc 1 h1T 1 h1T 2 h2T] at h4L
    exact h4nR h4L
  -- Part 1: Open Viro ↔ S ⊆ {2, 3}
  have hpart1 : HyperAssoc (viroOpen (primeOmissionMonoid S)) (primeOmissionMonoid S) ↔
      S ⊆ ({2, 3} : Finset ℕ) := by
    constructor
    · intro hassoc p hpS
      by_contra hnot23
      have hp := hprime p hpS
      have hp5 : 5 ≤ p := by
        have h2 : p ≠ 2 := fun h => hnot23 (by simp [h])
        have h3 : p ≠ 3 := fun h => hnot23 (by simp [h])
        have h4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
        have := hp.two_le; omega
      exact viroOpen_not_assoc_of_prime_ge_five hprime hpS hp5 hassoc
    · intro hsub
      have hcases : S = ∅ ∨ S = {2} ∨ S = {3} ∨ S = {2, 3} := by
        by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S
        · right; right; right
          ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hq => by simpa using hsub hq, by rintro (rfl | rfl) <;> assumption⟩
        · right; left
          ext q; simp only [Finset.mem_singleton]
          exact ⟨fun hq => by
            have := Finset.mem_insert.mp (hsub hq)
            rcases this with rfl | hq3
            · rfl
            · exact absurd (Finset.mem_singleton.mp hq3 ▸ hq) h3,
            by rintro rfl; exact h2⟩
        · right; right; left
          ext q; simp only [Finset.mem_singleton]
          exact ⟨fun hq => by
            have := Finset.mem_insert.mp (hsub hq)
            rcases this with rfl | hq3
            · exact absurd hq h2
            · exact Finset.mem_singleton.mp hq3,
            by rintro rfl; exact h3⟩
        · left
          ext q; simp only [Finset.notMem_empty, iff_false]
          intro hq
          rcases Finset.mem_insert.mp (hsub hq) with rfl | hq3
          · exact h2 hq
          · exact h3 (Finset.mem_singleton.mp hq3 ▸ hq)
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hS_empty]; exact viro_open_assoc_nat
      · exact viroOpen_assoc_two
      · exact viroOpen_assoc_three
      · exact viroOpen_assoc_two_three
  -- Part 2: Closed Viro ↔ S = ∅ ∨ S = {2} ∨ S = {2, 3}
  have hpart2 : HyperAssoc (viroClosed (primeOmissionMonoid S)) (primeOmissionMonoid S) ↔
      S = ∅ ∨ S = {2} ∨ S = {2, 3} := by
    constructor
    · intro hassoc
      by_cases hsub : S ⊆ ({2, 3} : Finset ℕ)
      · by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S
        · right; right
          ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hq => by simpa using hsub hq, by rintro (rfl | rfl) <;> assumption⟩
        · right; left
          ext q; simp only [Finset.mem_singleton]
          exact ⟨fun hq => by
            rcases Finset.mem_insert.mp (hsub hq) with rfl | hq3
            · rfl
            · exact absurd (Finset.mem_singleton.mp hq3 ▸ hq) h3,
            by rintro rfl; exact h2⟩
        · exfalso; exact hclosed_fail_three S hprime h2 h3 hassoc
        · left
          ext q; simp only [Finset.notMem_empty, iff_false]
          intro hq
          rcases Finset.mem_insert.mp (hsub hq) with rfl | hq3
          · exact h2 hq
          · exact h3 (Finset.mem_singleton.mp hq3 ▸ hq)
      · exfalso
        rw [Finset.not_subset] at hsub
        rcases hsub with ⟨p₁, hp₁S, hp₁_not23⟩
        have hp₁5 : 5 ≤ p₁ := by
          have hp := hprime p₁ hp₁S
          have h2 : p₁ ≠ 2 := fun h => hp₁_not23 (by simp [h])
          have h3 : p₁ ≠ 3 := fun h => hp₁_not23 (by simp [h])
          have h4 : p₁ ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
          have := hp.two_le; omega
        by_cases h2 : 2 ∈ S
        · -- 2 ∈ S: closed = open, apply CRT witness
          have hopen : HyperAssoc (viroOpen (primeOmissionMonoid S)) (primeOmissionMonoid S) := by
            intro a ha b hb c hc
            have hL : (⋃ u ∈ viroOpen (primeOmissionMonoid S) a b,
                viroOpen (primeOmissionMonoid S) u c) =
                (⋃ u ∈ viroClosed (primeOmissionMonoid S) a b,
                viroClosed (primeOmissionMonoid S) u c) := by
              rw [viroClosed_eq_viroOpen_of_two_mem h2 ha hb]
              refine Set.iUnion₂_congr fun u hu => ?_
              exact (viroClosed_eq_viroOpen_of_two_mem h2
                (viroOpen_primeOmission_subset S ha hb hu) hc).symm
            have hR : (⋃ v ∈ viroOpen (primeOmissionMonoid S) b c,
                viroOpen (primeOmissionMonoid S) a v) =
                (⋃ v ∈ viroClosed (primeOmissionMonoid S) b c,
                viroClosed (primeOmissionMonoid S) a v) := by
              rw [viroClosed_eq_viroOpen_of_two_mem h2 hb hc]
              refine Set.iUnion₂_congr fun v hv => ?_
              exact (viroClosed_eq_viroOpen_of_two_mem h2 ha
                (viroOpen_primeOmission_subset S hb hc hv)).symm
            rw [hL, hR]
            exact hassoc a ha b hb c hc
          exact viroOpen_not_assoc_of_prime_ge_five hprime hp₁S hp₁5 hopen
        · by_cases h3 : 3 ∈ S
          · exact hclosed_fail_three S hprime h2 h3 hassoc
          · -- 2 ∉ S, 3 ∉ S: minimal element p₀ = min(S) ≥ 5 gives failure at (1, 1, p₀ - 1) ↦ p₀ + 1
            have hSne : S.Nonempty := ⟨p₁, hp₁S⟩
            set p₀ := S.min' hSne
            have hp₀S : p₀ ∈ S := Finset.min'_mem S hSne
            have hp₀ := hprime p₀ hp₀S
            have hp₀_min : ∀ q ∈ S, p₀ ≤ q := fun q hq => Finset.min'_le S q hq
            have hp₀5 : 5 ≤ p₀ := by
              have h2' : p₀ ≠ 2 := fun h => h2 (h ▸ hp₀S)
              have h3' : p₀ ≠ 3 := fun h => h3 (h ▸ hp₀S)
              have h4' : p₀ ≠ 4 := fun h => absurd (h ▸ hp₀) (by decide)
              have := hp₀.two_le; omega
            have h1S : (1 : ℝ) ∈ primeOmissionMonoid S := by
              simpa using (mem_primeOmission_nat_iff (S := S) (n := 1) (by norm_num)).mpr
                (fun p hp => (hprime p hp).not_dvd_one)
            have h2S : (2 : ℝ) ∈ primeOmissionMonoid S := by
              simpa using (mem_primeOmission_nat_iff (S := S) (n := 2) (by norm_num)).mpr fun p hp hd => by
                have := (Nat.prime_dvd_prime_iff_eq (hprime p hp) Nat.prime_two).mp hd
                exact h2 (this ▸ hp)
            have hpmS : ((p₀ - 1 : ℕ) : ℝ) ∈ primeOmissionMonoid S := by
              rw [mem_primeOmission_nat_iff (by omega : 0 < p₀ - 1)]
              intro q hqS hdvd
              have hle1 : q ≤ p₀ - 1 := Nat.le_of_dvd (by omega) hdvd
              have hle2 : p₀ ≤ q := hp₀_min q hqS
              omega
            have hppS : ((p₀ + 1 : ℕ) : ℝ) ∈ primeOmissionMonoid S := by
              rw [mem_primeOmission_nat_iff (by omega : 0 < p₀ + 1)]
              intro q hqS hdvd
              have hq := hprime q hqS
              have hq_ge : p₀ ≤ q := hp₀_min q hqS
              have hp₀_odd : p₀ % 2 = 1 := by
                rcases hp₀.eq_two_or_odd with h | h <;> omega
              have h2mul : p₀ + 1 = 2 * ((p₀ + 1) / 2) := by omega
              rw [h2mul] at hdvd
              rcases hq.dvd_mul.mp hdvd with hq2 | hqhalf
              · have := Nat.le_of_dvd (by norm_num) hq2; omega
              · have := Nat.le_of_dvd (by omega) hqhalf; omega
            have hp₀nS : (p₀ : ℝ) ∉ primeOmissionMonoid S := by
              rw [mem_primeOmission_nat_iff (by omega : 0 < p₀)]
              push Not; exact ⟨p₀, hp₀S, dvd_refl p₀⟩
            have hL : ((p₀ + 1 : ℕ) : ℝ) ∈ ⋃ u ∈ viroClosed (primeOmissionMonoid S) 1 1,
                viroClosed (primeOmissionMonoid S) u ((p₀ - 1 : ℕ) : ℝ) := by
              simp only [Set.mem_iUnion, exists_prop]
              refine ⟨2, ?_, ?_⟩
              · simp [viroClosed, h2S]; norm_num
              · have hpm0 : ((p₀ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                simp only [viroClosed, OfNat.ofNat_ne_zero, hpm0, ↓reduceIte, Set.mem_ofPred_eq]
                refine ⟨hppS, ?_, ?_⟩
                · rw [abs_le]
                  have h1 : ((p₀ - 1 : ℕ) : ℝ) = (p₀ : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ p₀)]; simp
                  have h2' : ((p₀ + 1 : ℕ) : ℝ) = (p₀ : ℝ) + 1 := by push_cast; rfl
                  have hp5R : (5 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀5
                  rw [h1, h2']; constructor <;> linarith
                · have h1 : ((p₀ - 1 : ℕ) : ℝ) = (p₀ : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ p₀)]; simp
                  have h2' : ((p₀ + 1 : ℕ) : ℝ) = (p₀ : ℝ) + 1 := by push_cast; rfl
                  rw [h1, h2']; linarith
            have hnR : ((p₀ + 1 : ℕ) : ℝ) ∉ ⋃ v ∈ viroClosed (primeOmissionMonoid S) 1 ((p₀ - 1 : ℕ) : ℝ),
                viroClosed (primeOmissionMonoid S) 1 v := by
              simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
              intro v hv hppv
              have hpm0 : ((p₀ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              simp only [viroClosed, one_ne_zero, hpm0, ↓reduceIte, Set.mem_ofPred_eq] at hv
              rcases primeOmission_subset_natH S hv.1 with ⟨k, rfl⟩
              have hk_le : k ≤ p₀ := by
                have h1 : (k : ℝ) ≤ 1 + ((p₀ - 1 : ℕ) : ℝ) := hv.2.2
                have h2' : 1 + ((p₀ - 1 : ℕ) : ℝ) = (p₀ : ℝ) := by
                  rw [Nat.cast_sub (by omega : 1 ≤ p₀)]; push_cast; ring
                rw [h2'] at h1
                exact_mod_cast h1
              have hk_ne : k ≠ p₀ := fun h => hp₀nS (h ▸ hv.1)
              have hk_lt : k ≤ p₀ - 1 := by omega
              by_cases hk0 : k = 0
              · subst hk0
                simp only [viroClosed, one_ne_zero, Nat.cast_zero, ↓reduceIte,
                  Set.mem_singleton_iff] at hppv
                have : p₀ + 1 = 1 := by exact_mod_cast hppv
                omega
              · have hk0R : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
                simp only [viroClosed, one_ne_zero, hk0R, ↓reduceIte, Set.mem_ofPred_eq] at hppv
                have hle : p₀ + 1 ≤ 1 + k := by exact_mod_cast hppv.2.2
                omega
            rw [hassoc 1 h1S 1 h1S ((p₀ - 1 : ℕ) : ℝ) hpmS] at hL
            exact hnR hL
    · rintro (rfl | rfl | rfl)
      · exact hclosed_empty
      · exact hclosed_two
      · exact hclosed_two_three
  exact ⟨hpart1, hpart2⟩

/-! ### 7. Headline Theorem 6: 8-Line 2-Adic Free-Monoid `+1`-Impossibility -/

/-- The multiplicative submonoid bundled from a subset `N ⊆ ℝ`. -/
def realSubmonoid (N : Set ℝ) (h1 : (1 : ℝ) ∈ N)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) : Submonoid ℝ where
  carrier := N
  one_mem' := h1
  mul_mem' := fun ha hb => hmul _ ha _ hb

/-- Factor any positive integer as `2^k * m` with `m` odd. -/
private theorem exists_odd_mul_two_pow (n : ℕ) (hn : 0 < n) :
    ∃ (k m : ℕ), m % 2 = 1 ∧ n = 2 ^ k * m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨k, m, hm, heq⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨k + 1, m, hm, ?_⟩
      calc n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ k * m) := by rw [heq]
        _ = 2 ^ (k + 1) * m := by rw [pow_succ']; ring
    · exact ⟨0, n, by omega, by simp⟩

/-- **Headline Theorem 6 (`two_adic_free_monoid_plus1_impossible`):**
    No free commutative multiplicative submonoid `N ⊆ ℤ[1/2] ∩ [1, ∞)` strictly
    containing `ℕ_{>0}` is closed under `x ↦ x + 1`. -/
theorem two_adic_free_monoid_plus1_impossible
    (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N)
    (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    (h2adic : ∀ x ∈ N, ∃ m k : ℕ, 0 < m ∧ x = (m : ℝ) / (2 : ℝ) ^ k)
    (hstrict : ∃ x ∈ N, ∀ n : ℕ, (n : ℝ) ≠ x)
    {I : Type*}
    (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)) :
    False := by
  classical
  let M := realSubmonoid N h1 hmul
  have hnat : ∀ n : ℕ, 0 < n → (n : ℝ) ∈ N := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simpa using h1
      · simpa [Nat.cast_succ] using hplus1 (k : ℝ) (ih (Nat.pos_of_ne_zero hk))
  -- Total coordinate degree on the free monoid M
  let deg : M → ℕ := fun x => (Multiplicative.toAdd (e x)).sum (fun _ k => k)
  have hdeg_mul : ∀ x y : M, deg (x * y) = deg x + deg y := by
    intro x y
    simp only [deg, map_mul, toAdd_mul]
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hdeg_eq_zero : ∀ x : M, deg x = 0 → x = 1 := by
    intro x hx
    have hsupp : Multiplicative.toAdd (e x) = 0 := by
      ext i
      by_contra hne
      have hmem : i ∈ (Multiplicative.toAdd (e x)).support := Finsupp.mem_support_iff.mpr hne
      have hpos : 0 < (Multiplicative.toAdd (e x)) i := Nat.pos_of_ne_zero hne
      have hle : (Multiplicative.toAdd (e x)) i ≤ deg x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    exact e.injective (by rw [map_one]; exact Equiv.injective Multiplicative.toAdd (by simpa using hsupp))
  -- Every atom a of M has deg a = 1, i.e., e a = ofAdd (single i 1)
  have hatom_single : ∀ a : M, a ≠ 1 → (∀ u v : M, u * v = a → u = 1 ∨ v = 1) →
      ∃ i : I, Multiplicative.toAdd (e a) = Finsupp.single i 1 := by
    intro a ha1 hatom
    have hne0 : Multiplicative.toAdd (e a) ≠ 0 := by
      intro h0
      exact ha1 (e.injective (by rw [map_one]; exact Equiv.injective Multiplicative.toAdd (by simpa using h0)))
    have hsupp_ne : (Multiplicative.toAdd (e a)).support.Nonempty := Finsupp.support_nonempty_iff.mpr hne0
    obtain ⟨i, hi⟩ := hsupp_ne
    have hi_pos : 1 ≤ (Multiplicative.toAdd (e a)) i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let f₁ : I →₀ ℕ := Finsupp.single i 1
    let f₂ : I →₀ ℕ := Multiplicative.toAdd (e a) - f₁
    have hf_sum : f₁ + f₂ = Multiplicative.toAdd (e a) := by
      ext j
      simp only [f₁, f₂, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp; omega
      · simp [Ne.symm hji]
    let u : M := e.symm (Multiplicative.ofAdd f₁)
    let v : M := e.symm (Multiplicative.ofAdd f₂)
    have huv : u * v = a := by
      apply e.injective
      simp only [u, v, map_mul, MulEquiv.apply_symm_apply]
      rw [← ofAdd_add, hf_sum]
      exact Equiv.symm_apply_apply Multiplicative.toAdd (e a)
    have hu1 : u ≠ 1 := by
      intro h
      have hf10 : f₁ = 0 := by
        have := congr_arg (fun z => Multiplicative.toAdd (e z)) h
        simpa [u] using this
      have : f₁ i = 0 := by rw [hf10]; simp
      simp only [f₁, Finsupp.single_eq_same] at this
      exact one_ne_zero this
    rcases hatom u v huv with hu | hv
    · exact absurd hu hu1
    · refine ⟨i, ?_⟩
      have hf20 : f₂ = 0 := by
        have := congr_arg (fun z => Multiplicative.toAdd (e z)) hv
        simpa [v] using this
      rw [← hf_sum, hf20, add_zero]
  -- Canonical odd-numerator representation of any x ∈ N: x = m / 2^a or x = m * 2^b with m odd
  have h2adic_odd : ∀ x ∈ N, ∃ (m : ℕ) (z : ℤ), m % 2 = 1 ∧ x = (m : ℝ) * (2 : ℝ) ^ z := by
    intro x hxN
    obtain ⟨n, k, hn_pos, rfl⟩ := h2adic x hxN
    obtain ⟨j, m, hm_odd, rfl⟩ := exists_odd_mul_two_pow n hn_pos
    refine ⟨m, (j : ℤ) - (k : ℤ), hm_odd, ?_⟩
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    push_cast; ring
  -- 1. Show 2 ∈ M is an atom
  let m2 : M := ⟨2, show (2 : ℝ) ∈ N by simpa using hnat 2 (by norm_num)⟩
  have hm2_atom : ∀ u v : M, u * v = m2 → u = 1 ∨ v = 1 := by
    intro u v huv
    obtain ⟨m₁, z₁, hm₁, hu_eq⟩ := h2adic_odd u.val u.property
    obtain ⟨m₂, z₂, hm₂, hv_eq⟩ := h2adic_odd v.val v.property
    have hprod : (m₁ : ℝ) * (m₂ : ℝ) * (2 : ℝ) ^ (z₁ + z₂) = (2 : ℝ) ^ (1 : ℤ) := by
      have hval : u.val * v.val = 2 := congr_arg Subtype.val huv
      rw [hu_eq, hv_eq] at hval
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      linarith
    have hm1m2_eq : m₁ = 1 ∧ m₂ = 1 := by
      have hz_int : (m₁ * m₂ : ℝ) = (2 : ℝ) ^ (1 - (z₁ + z₂)) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hpos : (2 : ℝ) ^ (z₁ + z₂) ≠ 0 := zpow_ne_zero _ (by norm_num)
        field_simp [hpos]; linarith
      have hge : 1 - (z₁ + z₂) ≥ 0 := by
        by_contra hlt
        push Not at hlt
        have hlt1 : (2 : ℝ) ^ (1 - (z₁ + z₂)) < 1 := by
          have hpos : 0 < (z₁ + z₂) - 1 := by omega
          have hinv : (2 : ℝ) ^ (1 - (z₁ + z₂)) = ((2 : ℝ) ^ ((z₁ + z₂) - 1))⁻¹ := by
            rw [← zpow_neg]; congr 1; omega
          rw [hinv]
          have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((z₁ + z₂) - 1) := by
            lift ((z₁ + z₂) - 1) to ℕ using (by omega) with t ht
            rw [zpow_natCast]
            have ht_pos : 0 < t := by omega
            have : 1 < 2 ^ t := one_lt_pow₀ (by norm_num) ht_pos.ne'
            exact_mod_cast this
          exact inv_lt_one_of_one_lt₀ hgt1
        have hge1' : (1 : ℝ) ≤ (m₁ * m₂ : ℝ) := by
          have hm1 : 1 ≤ m₁ := by omega
          have hm2 : 1 ≤ m₂ := by omega
          exact_mod_cast (by nlinarith : 1 ≤ m₁ * m₂)
        linarith
      lift (1 - (z₁ + z₂)) to ℕ using hge with t ht
      rw [zpow_natCast] at hz_int
      have hnat_eq : m₁ * m₂ = 2 ^ t := by exact_mod_cast hz_int
      have ht0 : t = 0 := by
        by_contra htne
        have heven : (2 ^ t) % 2 = 0 := by
          have : 2 ∣ 2 ^ t := dvd_pow_self 2 htne
          exact Nat.mod_eq_zero_of_dvd this
        have hodd : (m₁ * m₂) % 2 = 1 := by rw [Nat.mul_mod, hm₁, hm₂]
        omega
      rw [ht0, pow_zero] at hnat_eq
      have hm1_pos : 1 ≤ m₁ := by omega
      have hm2_pos : 1 ≤ m₂ := by omega
      exact ⟨by nlinarith, by nlinarith⟩
    rcases hm1m2_eq with ⟨rfl, rfl⟩
    simp only [Nat.cast_one, one_mul] at hu_eq hv_eq hprod
    have hz1_ge : 0 ≤ z₁ := by
      by_contra hlt; push Not at hlt
      have hle := hge1 u.val u.property
      rw [hu_eq] at hle
      lift (-z₁) to ℕ using (by omega) with t ht
      have h1 : (2 : ℝ) ^ z₁ = ((2 : ℝ) ^ t)⁻¹ := by
        rw [← zpow_natCast, ← zpow_neg, show -(t : ℤ) = z₁ by omega]
      rw [h1] at hle
      have ht_pos : 0 < t := by omega
      have hgt1 : (1 : ℝ) < (2 : ℝ) ^ t := by
        exact_mod_cast one_lt_pow₀ (by norm_num : 1 < 2) ht_pos.ne'
      linarith [inv_lt_one_of_one_lt₀ hgt1]
    have hz2_ge : 0 ≤ z₂ := by
      by_contra hlt; push Not at hlt
      have hle := hge1 v.val v.property
      rw [hv_eq] at hle
      lift (-z₂) to ℕ using (by omega) with t ht
      have h1 : (2 : ℝ) ^ z₂ = ((2 : ℝ) ^ t)⁻¹ := by
        rw [← zpow_natCast, ← zpow_neg, show -(t : ℤ) = z₂ by omega]
      rw [h1] at hle
      have ht_pos : 0 < t := by omega
      have hgt1 : (1 : ℝ) < (2 : ℝ) ^ t := by
        exact_mod_cast one_lt_pow₀ (by norm_num : 1 < 2) ht_pos.ne'
      linarith [inv_lt_one_of_one_lt₀ hgt1]
    have hsum : z₁ + z₂ = 1 := by
      have hinj : Function.Injective (fun z : ℤ => (2 : ℝ) ^ z) :=
        StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))
      exact hinj hprod
    have hcases : z₁ = 0 ∨ z₂ = 0 := by omega
    rcases hcases with rfl | rfl
    · left; apply Subtype.ext; simpa using hu_eq
    · right; apply Subtype.ext; simpa using hv_eq
  obtain ⟨i₂, hi₂⟩ := hatom_single m2 (by intro h; have := congr_arg Subtype.val h; norm_num at this) hm2_atom
  -- Define the i₂-coordinate valuation v₂ : M → ℕ
  let v₂ : M → ℕ := fun x => (Multiplicative.toAdd (e x)) i₂
  have hv₂_mul : ∀ x y : M, v₂ (x * y) = v₂ x + v₂ y := by
    intro x y; simp [v₂, map_mul, toAdd_mul, add_apply]
  have hv₂_one : v₂ 1 = 0 := by simp [v₂]
  have hv₂_pow : ∀ (x : M) (k : ℕ), v₂ (x ^ k) = k * v₂ x := by
    intro x k
    induction k with
    | zero => simp [hv₂_one]
    | succ k ih => rw [pow_succ, hv₂_mul, ih, Nat.succ_mul]
  have hv₂_two : v₂ m2 = 1 := by simp [v₂, hi₂]
  -- 2. For every odd prime p, define f_p(p) = max {k < p : p / 2^k ∈ N} and show p / 2^{f_p(p)} is an atom ≠ 2
  let fp (p : ℕ) : ℕ :=
    if h : ((Finset.range p).filter (fun k => (p : ℝ) / (2 : ℝ) ^ k ∈ N)).Nonempty then
      ((Finset.range p).filter (fun k => (p : ℝ) / (2 : ℝ) ^ k ∈ N)).max' h
    else 0
  have hfp_spec : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 →
      (p : ℝ) / (2 : ℝ) ^ (fp p) ∈ N ∧
      2 ^ (fp p) < p ∧
      (∀ k : ℕ, (p : ℝ) / (2 : ℝ) ^ k ∈ N → k ≤ fp p) := by
    intro p hp hp_odd
    have hp_pos : 0 < p := hp.pos
    have h0_mem : 0 ∈ (Finset.range p).filter (fun k => (p : ℝ) / (2 : ℝ) ^ k ∈ N) := by
      simp only [Finset.mem_filter, Finset.mem_range, pow_zero, div_one]
      exact ⟨hp_pos, hnat p hp_pos⟩
    have hne : ((Finset.range p).filter (fun k => (p : ℝ) / (2 : ℝ) ^ k ∈ N)).Nonempty := ⟨0, h0_mem⟩
    have hmem := Finset.max'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    have hfp_eq : fp p = ((Finset.range p).filter (fun k => (p : ℝ) / (2 : ℝ) ^ k ∈ N)).max' hne := by
      simp only [fp, hne, ↓reduceDIte]
    rw [hfp_eq]
    refine ⟨hmem.2, ?_, ?_⟩
    · have hge := hge1 _ hmem.2
      have hle : (2 : ℝ) ^ (((Finset.range p).filter (fun k => (p : ℝ) / (2 : ℝ) ^ k ∈ N)).max' hne) ≤ (p : ℝ) :=
        (one_le_div (by positivity)).mp hge
      have hleN : 2 ^ (((Finset.range p).filter (fun k => (p : ℝ) / (2 : ℝ) ^ k ∈ N)).max' hne) ≤ p := by
        exact_mod_cast hle
      have hne_pow : 2 ^ (((Finset.range p).filter (fun k => (p : ℝ) / (2 : ℝ) ^ k ∈ N)).max' hne) ≠ p := by
        intro heq
        by_cases h0 : ((Finset.range p).filter (fun k => (p : ℝ) / (2 : ℝ) ^ k ∈ N)).max' hne = 0
        · rw [h0, pow_zero] at heq; have := hp.two_le; omega
        · have heven : 2 ∣ p := heq ▸ dvd_pow_self 2 h0
          omega
      omega
    · intro k hkN
      have hge := hge1 _ hkN
      have hle : (2 : ℝ) ^ k ≤ (p : ℝ) := (one_le_div (by positivity)).mp hge
      have hleN : 2 ^ k ≤ p := by exact_mod_cast hle
      have hk_lt : k < p := lt_of_lt_of_le (Nat.lt_two_pow_self) hleN
      exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hkN⟩)
  -- Show v₂(p / 2^{fp p}) = 0 for every odd prime p
  have hv₂_atom_p : ∀ (p : ℕ) (hp : Nat.Prime p) (hp_odd : p % 2 = 1),
      v₂ ⟨(p : ℝ) / (2 : ℝ) ^ (fp p), (hfp_spec p hp hp_odd).1⟩ = 0 := by
    intro p hp hp_odd
    have hsp := hfp_spec p hp hp_odd
    let ap : M := ⟨(p : ℝ) / (2 : ℝ) ^ (fp p), hsp.1⟩
    have hap_ne1 : ap ≠ 1 := by
      intro h1'
      have hval : (p : ℝ) / (2 : ℝ) ^ (fp p) = 1 := congr_arg Subtype.val h1'
      have hEq : (p : ℝ) = (2 : ℝ) ^ (fp p) := by field_simp at hval; linarith
      have : p = 2 ^ (fp p) := by exact_mod_cast hEq
      omega
    have hap_atom : ∀ u v : M, u * v = ap → u = 1 ∨ v = 1 := by
      intro u v huv
      obtain ⟨m₁, z₁, hm₁, hu_eq⟩ := h2adic_odd u.val u.property
      obtain ⟨m₂, z₂, hm₂, hv_eq⟩ := h2adic_odd v.val v.property
      have hval : u.val * v.val = (p : ℝ) / (2 : ℝ) ^ (fp p) := congr_arg Subtype.val huv
      rw [hu_eq, hv_eq] at hval
      -- Show m₁ * m₂ = p
      have hprod_p : m₁ * m₂ = p := by
        have hz_eq : ((m₁ * m₂ : ℕ) : ℝ) * (2 : ℝ) ^ (z₁ + z₂ + (fp p : ℤ)) = (p : ℝ) := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              zpow_natCast]
          have h20 : (2 : ℝ) ^ (fp p) ≠ 0 := by positivity
          push_cast; field_simp [h20] at hval ⊢; linarith
        by_cases hsign : 0 ≤ z₁ + z₂ + (fp p : ℤ)
        · lift (z₁ + z₂ + (fp p : ℤ)) to ℕ using hsign with t ht
          rw [zpow_natCast] at hz_eq
          have hN : m₁ * m₂ * 2 ^ t = p := by exact_mod_cast hz_eq
          have ht0 : t = 0 := by
            by_contra htne
            have : 2 ∣ p := by rw [← hN]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 htne) _
            omega
          rw [ht0, pow_zero, mul_one] at hN; exact hN
        · push Not at hsign
          lift (-(z₁ + z₂ + (fp p : ℤ))) to ℕ using (by omega) with t ht
          have h1 : (2 : ℝ) ^ (z₁ + z₂ + (fp p : ℤ)) = ((2 : ℝ) ^ t)⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg, show -(t : ℤ) = z₁ + z₂ + (fp p : ℤ) by omega]
          rw [h1] at hz_eq
          have h20 : (2 : ℝ) ^ t ≠ 0 := by positivity
          have hN : m₁ * m₂ = p * 2 ^ t := by
            have : ((m₁ * m₂ : ℕ) : ℝ) = ((p * 2 ^ t : ℕ) : ℝ) := by
              push_cast at hz_eq ⊢; field_simp [h20] at hz_eq ⊢; linarith
            exact_mod_cast this
          have ht0 : t = 0 := by
            by_contra htne
            have h2d : 2 ∣ m₁ * m₂ := by rw [hN]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 htne) _
            have hodd : (m₁ * m₂) % 2 = 1 := by rw [Nat.mul_mod, hm₁, hm₂]
            omega
          rw [ht0, pow_zero, mul_one] at hN; exact hN
      have hcases : (m₁ = 1 ∧ m₂ = p) ∨ (m₁ = p ∧ m₂ = 1) := by
        rcases hp.eq_one_or_self_of_dvd m₁ ⟨m₂, hprod_p.symm⟩ with hm1_1 | hm1_p
        · left; exact ⟨hm1_1, by rw [hm1_1, one_mul] at hprod_p; exact hprod_p⟩
        · right; refine ⟨hm1_p, ?_⟩
          rw [hm1_p] at hprod_p
          exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hprod_p)
      have hfactor_one : ∀ w x : M, ∀ zw zx : ℤ,
          w.val = (2 : ℝ) ^ zw → x.val = (p : ℝ) * (2 : ℝ) ^ zx →
          w.val * x.val = (p : ℝ) / (2 : ℝ) ^ (fp p) → w = 1 := by
        intro w x zw zx hw_eq hx_eq hwx
        have hzw_ge : 0 ≤ zw := by
          by_contra hlt; push Not at hlt
          have hle := hge1 w.val w.property
          rw [hw_eq] at hle
          lift (-zw) to ℕ using (by omega) with t ht
          have h1 : (2 : ℝ) ^ zw = ((2 : ℝ) ^ t)⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg, show -(t : ℤ) = zw by omega]
          rw [h1] at hle
          have hgt1 : (1 : ℝ) < (2 : ℝ) ^ t := by
            exact_mod_cast one_lt_pow₀ (by norm_num : 1 < 2) (by omega : t ≠ 0)
          linarith [inv_lt_one_of_one_lt₀ hgt1]
        lift zw to ℕ using hzw_ge with t ht
        have hx_val : x.val = (p : ℝ) / (2 : ℝ) ^ (fp p + t) := by
          rw [hw_eq, zpow_natCast] at hwx
          have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
          rw [pow_add]; field_simp [h2t] at hwx ⊢; linarith
        have hle_fp : fp p + t ≤ fp p := hsp.2.2 (fp p + t) (hx_val ▸ x.property)
        have ht0 : t = 0 := by omega
        apply Subtype.ext; rw [hw_eq, ht0]; simp
      rcases hcases with ⟨hm1_1, hm2_p⟩ | ⟨hm1_p, hm2_1⟩
      · left
        rw [hm1_1, Nat.cast_one, one_mul] at hu_eq
        rw [hm2_p] at hv_eq
        exact hfactor_one u v z₁ z₂ hu_eq hv_eq (congr_arg Subtype.val huv)
      · right
        rw [hm2_1, Nat.cast_one, one_mul] at hv_eq
        rw [hm1_p] at hu_eq
        exact hfactor_one v u z₂ z₁ hv_eq hu_eq (by rw [mul_comm]; exact congr_arg Subtype.val huv)
    obtain ⟨ip, hip⟩ := hatom_single ap hap_ne1 hap_atom
    have hip_ne : ip ≠ i₂ := by
      intro heq
      have hsame : ap = m2 := by
        apply e.injective
        exact Equiv.injective Multiplicative.toAdd (by rw [hip, hi₂, heq])
      have hval : (p : ℝ) / (2 : ℝ) ^ (fp p) = 2 := congr_arg Subtype.val hsame
      have hEq : (p : ℝ) = (2 : ℝ) ^ (fp p + 1) := by
        rw [pow_succ]; field_simp at hval ⊢; linarith
      have hN : p = 2 ^ (fp p + 1) := by exact_mod_cast hEq
      have : 2 ∣ p := hN ▸ dvd_pow_self 2 (by omega)
      omega
    simp [v₂, ap, hip, hip_ne]
  -- 3. Define additive f(n) = ∑_{p ∣ n} v_p(n) * fp(p) for odd n, and prove n / 2^a ∈ N ↔ a ≤ f(n)
  let f (n : ℕ) : ℕ := ∑ p ∈ n.factorization.support, n.factorization p * fp p
  have hf_mul : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b := by
    intro a b ha hb
    simp only [f]
    rw [Nat.factorization_mul ha.ne' hb.ne']
    have hadd : ∀ p : ℕ, (a.factorization + b.factorization) p * fp p =
        a.factorization p * fp p + b.factorization p * fp p := fun p => by
      rw [add_apply, add_mul]
    have h1 : ∑ p ∈ (a.factorization + b.factorization).support,
        (a.factorization + b.factorization) p * fp p =
        ∑ p ∈ a.factorization.support ∪ b.factorization.support,
        (a.factorization p * fp p + b.factorization p * fp p) := by
      refine Finset.sum_subset_zero_on_sdiff Finsupp.support_add ?_ (fun p _ => hadd p)
      intro p hp
      have hnot : p ∉ (a.factorization + b.factorization).support := (Finset.mem_sdiff.mp hp).2
      have h0 : (a.factorization + b.factorization) p = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [add_apply] at h0
      have ha0 : a.factorization p = 0 := by omega
      have hb0 : b.factorization p = 0 := by omega
      simp [ha0, hb0]
    rw [h1, Finset.sum_add_distrib]
    congr 1
    · refine (Finset.sum_subset Finset.subset_union_left fun p _ hp => ?_).symm
      simp [Finsupp.notMem_support_iff.mp hp]
    · refine (Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_).symm
      simp [Finsupp.notMem_support_iff.mp hp]
  have hf_prime : ∀ p : ℕ, Nat.Prime p → f p = fp p := by
    intro p hp
    simp only [f, hp.factorization]
    have hsupp : (Finsupp.single p 1).support = {p} := by
      ext q; simp [eq_comm]
    rw [hsupp]; simp
  have hv₂_odd : ∀ (n : ℕ) (hn_odd : n % 2 = 1),
      v₂ ⟨(n : ℝ), hnat n (by omega)⟩ = f n ∧
      (n : ℝ) / (2 : ℝ) ^ (f n) ∈ N := by
    intro n hn_odd
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn1 : n = 1
      · subst hn1
        simp only [f, Nat.factorization_one, Finsupp.support_zero, Finset.sum_empty, pow_zero,
          div_one, Nat.cast_one]
        exact ⟨hv₂_one, h1⟩
      · have hn_ge2 : 2 ≤ n := by omega
        set p := Nat.minFac n
        have hp : Nat.Prime p := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        have hp_odd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h2 | hodd
          · rw [h2] at hp_dvd; omega
          · exact hodd
        set r := n / p
        have hpr : p * r = n := Nat.mul_div_cancel' hp_dvd
        have hr_pos : 0 < r :=
          Nat.pos_of_ne_zero fun hr0 => by rw [hr0, mul_zero] at hpr; omega
        have hr_lt : r < n := by
          have hp2 := hp.two_le; nlinarith
        have hr_odd : r % 2 = 1 := by
          by_contra h
          have hev : r % 2 = 0 := by omega
          have : n % 2 = 0 := by rw [← hpr, Nat.mul_mod, hev]; simp
          omega
        obtain ⟨ih_v2, ih_mem⟩ := ih r hr_lt hr_odd
        have hsp := hfp_spec p hp hp_odd
        have hmul_p : (⟨(p : ℝ), hnat p hp.pos⟩ : M) =
            m2 ^ (fp p) * ⟨(p : ℝ) / (2 : ℝ) ^ (fp p), hsp.1⟩ := by
          apply Subtype.ext
          change (p : ℝ) = (2 : ℝ) ^ (fp p) * ((p : ℝ) / (2 : ℝ) ^ (fp p))
          have h20 : (2 : ℝ) ^ (fp p) ≠ 0 := by positivity
          field_simp [h20]
        have hv₂_p : v₂ ⟨(p : ℝ), hnat p hp.pos⟩ = fp p := by
          rw [hmul_p, hv₂_mul, hv₂_pow, hv₂_two, mul_one, hv₂_atom_p p hp hp_odd, add_zero]
        have hmul_n : (⟨(n : ℝ), hnat n (by omega)⟩ : M) =
            ⟨(p : ℝ), hnat p hp.pos⟩ * ⟨(r : ℝ), hnat r hr_pos⟩ := by
          apply Subtype.ext; change (n : ℝ) = (p : ℝ) * (r : ℝ); exact_mod_cast hpr.symm
        have hfn : f n = fp p + f r := by
          rw [← hpr, hf_mul p r hp.pos hr_pos, hf_prime p hp]
        constructor
        · rw [hmul_n, hv₂_mul, hv₂_p, ih_v2, hfn]
        · rw [hfn, pow_add]
          have hEq : (n : ℝ) / ((2 : ℝ) ^ (fp p) * (2 : ℝ) ^ (f r)) =
              ((p : ℝ) / (2 : ℝ) ^ (fp p)) * ((r : ℝ) / (2 : ℝ) ^ (f r)) := by
            have hprR : (n : ℝ) = (p : ℝ) * (r : ℝ) := by exact_mod_cast hpr.symm
            rw [hprR]; ring
          rw [hEq]
          exact hmul _ hsp.1 _ ih_mem
  -- Exact equivalence: n / 2^a ∈ N ↔ a ≤ f n (for odd n)
  have hmem_iff : ∀ (n a : ℕ), n % 2 = 1 → ((n : ℝ) / (2 : ℝ) ^ a ∈ N ↔ a ≤ f n) := by
    intro n a hn_odd
    obtain ⟨hv2_n, hfn_mem⟩ := hv₂_odd n hn_odd
    constructor
    · intro hmem
      have hmul_eq : m2 ^ a * ⟨(n : ℝ) / (2 : ℝ) ^ a, hmem⟩ = ⟨(n : ℝ), hnat n (by omega)⟩ := by
        apply Subtype.ext
        change (2 : ℝ) ^ a * ((n : ℝ) / (2 : ℝ) ^ a) = (n : ℝ)
        have h20 : (2 : ℝ) ^ a ≠ 0 := by positivity
        field_simp [h20]
      have h2 := congr_arg v₂ hmul_eq
      rw [hv₂_mul, hv₂_pow, hv₂_two, mul_one, hv2_n] at h2
      omega
    · intro hle
      have hEq : (n : ℝ) / (2 : ℝ) ^ a = (2 : ℝ) ^ (f n - a) * ((n : ℝ) / (2 : ℝ) ^ (f n)) := by
        have hpow : (2 : ℝ) ^ (f n) = (2 : ℝ) ^ (f n - a) * (2 : ℝ) ^ a := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h20 : (2 : ℝ) ^ (f n - a) ≠ 0 := by positivity
        have h2a : (2 : ℝ) ^ a ≠ 0 := by positivity
        rw [hpow]; field_simp [h20, h2a]
      rw [hEq]
      have hpow_mem : (2 : ℝ) ^ (f n - a) ∈ N := by
        have h1' : (m2 ^ (f n - a)).val ∈ N := (m2 ^ (f n - a)).property
        simpa [m2] using h1'
      exact hmul _ hpow_mem _ hfn_mem
  -- Key +1 rule: for odd n and 1 ≤ a ≤ f n, f (n + 2^a) ≥ a
  have hrule : ∀ (n a : ℕ), n % 2 = 1 → 1 ≤ a → a ≤ f n → a ≤ f (n + 2 ^ a) := by
    intro n a hn_odd ha1 hle
    have hmem : (n : ℝ) / (2 : ℝ) ^ a ∈ N := (hmem_iff n a hn_odd).mpr hle
    have hplus : (n : ℝ) / (2 : ℝ) ^ a + 1 ∈ N := hplus1 _ hmem
    have hEq : (n : ℝ) / (2 : ℝ) ^ a + 1 = ((n + 2 ^ a : ℕ) : ℝ) / (2 : ℝ) ^ a := by
      have h20 : (2 : ℝ) ^ a ≠ 0 := by positivity
      push_cast; field_simp [h20]
    rw [hEq] at hplus
    have hodd' : (n + 2 ^ a) % 2 = 1 := by
      have heven : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    exact (hmem_iff (n + 2 ^ a) a hodd').mp hplus
  -- Step 1: Some odd prime q has fp q ≥ 1, hence EVERY odd prime p has fp p ≥ 1, so fp 3 = 1
  rcases hstrict with ⟨x₀, hx₀N, hx₀_not_nat⟩
  obtain ⟨m₀, z₀, hm₀_odd, hx₀_eq⟩ := h2adic_odd x₀ hx₀N
  have hz₀_neg : z₀ < 0 := by
    by_contra hge; push Not at hge
    lift z₀ to ℕ using hge with t ht
    rw [zpow_natCast] at hx₀_eq
    exact hx₀_not_nat (m₀ * 2 ^ t) (by push_cast; linarith)
  lift (-z₀) to ℕ using (by omega) with a₀ ha₀
  have ha₀_pos : 1 ≤ a₀ := by omega
  have hx₀_div : x₀ = (m₀ : ℝ) / (2 : ℝ) ^ a₀ := by
    rw [hx₀_eq, show z₀ = -(a₀ : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hfm₀ : 1 ≤ f m₀ := le_trans ha₀_pos ((hmem_iff m₀ a₀ hm₀_odd).mp (hx₀_div ▸ hx₀N))
  have hall_pos : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → 1 ≤ fp p := by
    intro p hp hp_odd
    -- Iterate +1 from m₀ / 2 ∈ N to get (m₀ + 2k) / 2 ∈ N for all k
    have hm₀_half : (m₀ : ℝ) / (2 : ℝ) ^ 1 ∈ N := (hmem_iff m₀ 1 hm₀_odd).mpr hfm₀
    have hadd_k : ∀ k : ℕ, ((m₀ + 2 * k : ℕ) : ℝ) / (2 : ℝ) ^ 1 ∈ N := by
      intro k
      induction k with
      | zero => simpa using hm₀_half
      | succ k ih =>
        have hstep := hplus1 _ ih
        convert hstep using 1
        push_cast; ring
    -- Pick r ≥ 1 with p^r ≥ m₀
    obtain ⟨r, hr⟩ : ∃ r : ℕ, 1 ≤ r ∧ m₀ ≤ p ^ r := by
      refine ⟨m₀ + 1, by omega, ?_⟩
      have h2le : 2 ^ (m₀ + 1) ≤ p ^ (m₀ + 1) := Nat.pow_le_pow_left hp.two_le (m₀ + 1)
      have hm_lt : m₀ < 2 ^ (m₀ + 1) := lt_trans (by omega) Nat.lt_two_pow_self
      omega
    have hpr_odd : (p ^ r) % 2 = 1 := by
      rw [Nat.pow_mod, hp_odd]; simp
    have hk_eq : p ^ r = m₀ + 2 * ((p ^ r - m₀) / 2) := by omega
    have hpr_mem : ((p ^ r : ℕ) : ℝ) / (2 : ℝ) ^ 1 ∈ N := hk_eq ▸ hadd_k ((p ^ r - m₀) / 2)
    have hfpr : 1 ≤ f (p ^ r) := (hmem_iff (p ^ r) 1 hpr_odd).mp hpr_mem
    have hf_pow : f (p ^ r) = r * fp p := by
      clear hpr_mem hfpr hk_eq hpr_odd hr
      induction r with
      | zero => simp [f]
      | succ t iht =>
        rw [pow_succ, hf_mul (p ^ t) p (pow_pos hp.pos t) hp.pos, iht, hf_prime p hp, Nat.succ_mul]
    rw [hf_pow] at hfpr
    by_contra h0
    have hfp0 : fp p = 0 := by omega
    rw [hfp0, mul_zero] at hfpr
    omega
  -- Helper to evaluate f on products of primes
  have hf_pow_prime : ∀ (p r : ℕ), Nat.Prime p → f (p ^ r) = r * fp p := by
    intro p r hp
    induction r with
    | zero => simp [f]
    | succ t ih => rw [pow_succ, hf_mul (p ^ t) p (pow_pos hp.pos t) hp.pos, ih, hf_prime p hp, Nat.succ_mul]
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp37 : Nat.Prime 37 := by decide
  -- Upper bounds 2^(fp p) < p
  have hu3 := (hfp_spec 3 hp3 (by decide)).2.1
  have hu5 := (hfp_spec 5 hp5 (by decide)).2.1
  have hu7 := (hfp_spec 7 hp7 (by decide)).2.1
  have hu11 := (hfp_spec 11 hp11 (by decide)).2.1
  have hu13 := (hfp_spec 13 hp13 (by decide)).2.1
  have hu37 := (hfp_spec 37 hp37 (by decide)).2.1
  -- Lower bounds fp p ≥ 1
  have hl3 := hall_pos 3 hp3 (by decide)
  have hl5 := hall_pos 5 hp5 (by decide)
  -- Step 1: fp 3 = 1
  have hfp3 : fp 3 = 1 := by
    by_contra hne
    have h2 : 2 ≤ fp 3 := by omega
    have : 4 ≤ 2 ^ fp 3 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) h2)
    omega
  -- Bounds fp 7 ≤ 2, fp 13 ≤ 3, fp 11 ≤ 3, fp 37 ≤ 5
  have hle7 : fp 7 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have : 8 ≤ 2 ^ fp 7 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hgt)
    omega
  have hle13 : fp 13 ≤ 3 := by
    by_contra hgt; push Not at hgt
    have : 16 ≤ 2 ^ fp 13 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hgt)
    omega
  have hle11 : fp 11 ≤ 3 := by
    by_contra hgt; push Not at hgt
    have : 16 ≤ 2 ^ fp 11 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hgt)
    omega
  have hle37 : fp 37 ≤ 5 := by
    by_contra hgt; push Not at hgt
    have : 64 ≤ 2 ^ fp 37 := le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hgt)
    omega
  -- Step 2: fp 5 = 1 (if fp 5 ≥ 2 then 5^3 + 2^6 = 189 = 3^3 * 7 forces fp 7 ≥ 3)
  have hfp5 : fp 5 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ fp 5 := by omega
    have h125 : 6 ≤ f (5 ^ 3) := by rw [hf_pow_prime 5 3 hp5]; omega
    have h189 := hrule (5 ^ 3) 6 (by decide) (by norm_num) h125
    have h189_eq : 5 ^ 3 + 2 ^ 6 = 3 ^ 3 * 7 := by norm_num
    rw [h189_eq, hf_mul (3 ^ 3) 7 (by norm_num) (by norm_num),
        hf_pow_prime 3 3 hp3, hf_prime 7 hp7, hfp3] at h189
    omega
  -- Step 3: 3^3 + 2^3 = 35 = 5 * 7 ⇒ fp 7 = 2
  have hfp7 : fp 7 = 2 := by
    have h27 : 3 ≤ f (3 ^ 3) := by rw [hf_pow_prime 3 3 hp3, hfp3]
    have h35 := hrule (3 ^ 3) 3 (by decide) (by norm_num) h27
    have h35_eq : 3 ^ 3 + 2 ^ 3 = 5 * 7 := by norm_num
    rw [h35_eq, hf_mul 5 7 (by norm_num) (by norm_num),
        hf_prime 5 hp5, hf_prime 7 hp7, hfp5] at h35
    omega
  -- Step 4: 7^2 + 2^4 = 65 = 5 * 13 ⇒ fp 13 = 3
  have hfp13 : fp 13 = 3 := by
    have h49 : 4 ≤ f (7 ^ 2) := by rw [hf_pow_prime 7 2 hp7, hfp7]
    have h65 := hrule (7 ^ 2) 4 (by decide) (by norm_num) h49
    have h65_eq : 7 ^ 2 + 2 ^ 4 = 5 * 13 := by norm_num
    rw [h65_eq, hf_mul 5 13 (by norm_num) (by norm_num),
        hf_prime 5 hp5, hf_prime 13 hp13, hfp5] at h65
    omega
  -- Step 5: 3 * 13 + 2^4 = 55 = 5 * 11 ⇒ fp 11 = 3
  have hfp11 : fp 11 = 3 := by
    have h39 : 4 ≤ f (3 * 13) := by
      rw [hf_mul 3 13 (by norm_num) (by norm_num), hf_prime 3 hp3, hf_prime 13 hp13, hfp3, hfp13]
    have h55 := hrule (3 * 13) 4 (by decide) (by norm_num) h39
    have h55_eq : 3 * 13 + 2 ^ 4 = 5 * 11 := by norm_num
    rw [h55_eq, hf_mul 5 11 (by norm_num) (by norm_num),
        hf_prime 5 hp5, hf_prime 11 hp11, hfp5] at h55
    omega
  -- Step 6: 11^2 + 2^6 = 185 = 5 * 37 ⇒ fp 37 = 5
  have hfp37 : fp 37 = 5 := by
    have h121 : 6 ≤ f (11 ^ 2) := by rw [hf_pow_prime 11 2 hp11, hfp11]
    have h185 := hrule (11 ^ 2) 6 (by decide) (by norm_num) h121
    have h185_eq : 11 ^ 2 + 2 ^ 6 = 5 * 37 := by norm_num
    rw [h185_eq, hf_mul 5 37 (by norm_num) (by norm_num),
        hf_prime 5 hp5, hf_prime 37 hp37, hfp5] at h185
    omega
  -- Step 7: 3 * 37 + 2^6 = 175 = 5^2 * 7 ⇒ 6 ≤ 2*1 + 2 = 4, contradiction!
  have h111 : 6 ≤ f (3 * 37) := by
    rw [hf_mul 3 37 (by norm_num) (by norm_num), hf_prime 3 hp3, hf_prime 37 hp37, hfp3, hfp37]
  have h175 := hrule (3 * 37) 6 (by decide) (by norm_num) h111
  have h175_eq : 3 * 37 + 2 ^ 6 = 5 ^ 2 * 7 := by norm_num
  rw [h175_eq, hf_mul (5 ^ 2) 7 (by norm_num) (by norm_num),
      hf_pow_prime 5 2 hp5, hf_prime 7 hp7, hfp5, hfp7] at h175
  omega

/-! ### 8. Headline Theorem 7: Monoid Distributivity Obstruction -/

/-- **Headline Theorem 7 (`monoid_distributivity_obstruction`):**
    For any nontrivial Beurling monoid `M ⊆ ℝ_{≥ 1}` with `d ∈ M \ {1}`, setting
    `H := M ∪ {0}`:
      - Weak distributivity `d • (a ⊞ b) ⊆ (d * a) ⊞ (d * b)` holds for all three
        hyperadditions `⊞_≤`, `⊞_<`, `⊞_trop`;
      - Strict distributivity FAILS for ALL THREE at `(1, 1)` with witness
        `1 ∈ (d ⊞ d) \ d • (1 ⊞ 1)`. -/
theorem monoid_distributivity_obstruction (M : Set ℝ)
    (h1 : (1 : ℝ) ∈ M) (hge1 : ∀ x ∈ M, 1 ≤ x)
    (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M)
    {d : ℝ} (hd : d ∈ M) (hd1 : d ≠ 1) :
    let H := M ∪ {0}
    -- Weak distributivity holds for all three hyperadditions
    (∀ a ∈ H, ∀ b ∈ H, (fun x => d * x) '' (viroClosed H a b) ⊆ viroClosed H (d * a) (d * b)) ∧
    (∀ a ∈ H, ∀ b ∈ H, (fun x => d * x) '' (viroOpen H a b) ⊆ viroOpen H (d * a) (d * b)) ∧
    (∀ a ∈ H, ∀ b ∈ H, (fun x => d * x) '' (viroTrop H a b) ⊆ viroTrop H (d * a) (d * b)) ∧
    -- Strict distributivity fails at 1 ∈ (d ⊞ d) \ d(1 ⊞ 1) for all three!
    ((1 : ℝ) ∈ viroClosed H d d ∧ (1 : ℝ) ∉ (fun x => d * x) '' (viroClosed H 1 1)) ∧
    ((1 : ℝ) ∈ viroOpen H d d ∧ (1 : ℝ) ∉ (fun x => d * x) '' (viroOpen H 1 1)) ∧
    ((1 : ℝ) ∈ viroTrop H d d ∧ (1 : ℝ) ∉ (fun x => d * x) '' (viroTrop H 1 1)) := by
  dsimp only
  set H := M ∪ {0}
  have hd_gt1 : 1 < d := lt_of_le_of_ne (hge1 d hd) (Ne.symm hd1)
  have hd_pos : 0 < d := by linarith
  have hd0 : d ≠ 0 := hd_pos.ne'
  have hmulH : ∀ x ∈ H, d * x ∈ H := by
    rintro x (hxM | rfl)
    · exact Or.inl (hmul d hd x hxM)
    · right; simp
  have hnot_img : ∀ S : Set ℝ, S ⊆ H → (1 : ℝ) ∉ (fun x => d * x) '' S := by
    intro S hSH
    rintro ⟨y, hyS, hdy⟩
    rcases hSH hyS with hyM | rfl
    · have hy1 : 1 ≤ y := hge1 y hyM
      nlinarith
    · simp at hdy
  have h1H : (1 : ℝ) ∈ H := Or.inl h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Weak distributivity for viroClosed
    intro a _ b _
    rintro _ ⟨c, hc, rfl⟩
    unfold viroClosed at hc ⊢
    by_cases ha0 : a = 0
    · subst ha0; simp only [↓reduceIte, Set.mem_singleton_iff] at hc
      subst hc; simp
    · by_cases hb0 : b = 0
      · subst hb0; simp only [ha0, ↓reduceIte, Set.mem_singleton_iff] at hc
        subst hc; simp [mul_eq_zero, ha0, hd0]
      · simp only [ha0, hb0, ↓reduceIte, Set.mem_ofPred_eq] at hc
        simp only [mul_eq_zero, ha0, hb0, hd0, or_self, ↓reduceIte, Set.mem_ofPred_eq]
        refine ⟨hmulH c hc.1, ?_, ?_⟩
        · rw [← mul_sub, abs_mul, abs_of_pos hd_pos]
          exact mul_le_mul_of_nonneg_left hc.2.1 hd_pos.le
        · rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hc.2.2 hd_pos.le
  · -- Weak distributivity for viroOpen
    intro a _ b _
    rintro _ ⟨c, hc, rfl⟩
    unfold viroOpen at hc ⊢
    by_cases ha0 : a = 0
    · subst ha0; simp only [↓reduceIte, Set.mem_singleton_iff] at hc
      subst hc; simp
    · by_cases hb0 : b = 0
      · subst hb0; simp only [ha0, ↓reduceIte, Set.mem_singleton_iff] at hc
        subst hc; simp [mul_eq_zero, ha0, hd0]
      · by_cases hab : a = b
        · subst hab
          simp only [ha0, ↓reduceIte, Set.mem_ofPred_eq] at hc
          simp only [mul_eq_zero, ha0, hd0, or_self, ↓reduceIte, Set.mem_ofPred_eq]
          refine ⟨hmulH c hc.1, mul_nonneg hd_pos.le hc.2.1, ?_⟩
          have : d * c < d * (2 * a) := mul_lt_mul_of_pos_left hc.2.2 hd_pos
          linarith
        · have hdab : d * a ≠ d * b := fun h => hab (mul_left_cancel₀ hd0 h)
          simp only [ha0, hb0, hab, ↓reduceIte, Set.mem_ofPred_eq] at hc
          simp only [mul_eq_zero, ha0, hb0, hd0, or_self, hdab, ↓reduceIte, Set.mem_ofPred_eq]
          refine ⟨hmulH c hc.1, ?_, ?_⟩
          · rw [← mul_sub, abs_mul, abs_of_pos hd_pos]
            exact mul_lt_mul_of_pos_left hc.2.1 hd_pos
          · rw [← mul_add]
            exact mul_lt_mul_of_pos_left hc.2.2 hd_pos
  · -- Weak distributivity for viroTrop
    intro a _ b _
    rintro _ ⟨c, hc, rfl⟩
    unfold viroTrop at hc ⊢
    by_cases ha0 : a = 0
    · subst ha0; simp only [↓reduceIte, Set.mem_singleton_iff] at hc
      subst hc; simp
    · by_cases hb0 : b = 0
      · subst hb0; simp only [ha0, ↓reduceIte, Set.mem_singleton_iff] at hc
        subst hc; simp [mul_eq_zero, ha0, hd0]
      · by_cases hab : a = b
        · subst hab
          simp only [ha0, ↓reduceIte, Set.mem_ofPred_eq] at hc
          simp only [mul_eq_zero, ha0, hd0, or_self, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨hmulH c hc.1, mul_nonneg hd_pos.le hc.2.1,
            mul_le_mul_of_nonneg_left hc.2.2 hd_pos.le⟩
        · have hdab : d * a ≠ d * b := fun h => hab (mul_left_cancel₀ hd0 h)
          simp only [ha0, hb0, hab, ↓reduceIte, Set.mem_singleton_iff] at hc
          subst hc
          simp only [mul_eq_zero, ha0, hb0, hd0, or_self, hdab, ↓reduceIte, Set.mem_singleton_iff]
          exact mul_max_of_nonneg a b hd_pos.le
  · -- Strict distributivity fails for viroClosed
    refine ⟨?_, hnot_img _ (fun x hx => by simp only [viroClosed, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hx; exact hx.1)⟩
    simp only [viroClosed, hd0, ↓reduceIte, Set.mem_ofPred_eq, sub_self, abs_zero]
    exact ⟨h1H, by norm_num, by linarith⟩
  · -- Strict distributivity fails for viroOpen
    refine ⟨?_, hnot_img _ (fun x hx => by simp only [viroOpen, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hx; exact hx.1)⟩
    simp only [viroOpen, hd0, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨h1H, by norm_num, by linarith⟩
  · -- Strict distributivity fails for viroTrop
    refine ⟨?_, hnot_img _ (fun x hx => by simp only [viroTrop, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hx; exact hx.1)⟩
    simp only [viroTrop, hd0, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨h1H, by norm_num, by linarith⟩

/-! ### 9. Bonus: Horner Semiring Lemma (`horner_semiring_lemma`) -/

/-- **Bonus (`horner_semiring_lemma`):**
    If `N ⊆ ℝ_{≥ 1}` is a multiplicative submonoid closed under `x ↦ x + 1`,
    then for every `α ∈ N` and every nonzero `P ∈ ℕ[X]`, `P(α) ∈ N`. -/
theorem horner_semiring_lemma (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {α : ℝ} (hα : α ∈ N) {P : Polynomial ℕ} (hP : P ≠ 0) :
    Polynomial.eval₂ (Nat.castRingHom ℝ) α P ∈ N := by
  have hadd_nat : ∀ x ∈ N, ∀ k : ℕ, x + (k : ℝ) ∈ N := by
    intro x hx k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      convert hplus1 _ ih using 1; push_cast; ring
  have hnat : ∀ k : ℕ, 0 < k → (k : ℝ) ∈ N := by
    intro k hk
    have := hadd_nat 1 h1 (k - 1)
    convert this using 1
    rw [Nat.cast_sub hk]; push_cast; ring
  induction hdeg : P.natDegree generalizing P with
  | zero =>
    have hP0 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0 : 0 < P.coeff 0 := by
      by_contra h0
      have : P.coeff 0 = 0 := by omega
      rw [this, map_zero] at hP0
      exact hP hP0
    rw [hP0, Polynomial.eval₂_C]
    exact hnat (P.coeff 0) hc0
  | succ d ih =>
    -- Horner split: P = P.divX * X + C (P.coeff 0)
    have hsplit : P = P.divX * Polynomial.X + Polynomial.C (P.coeff 0) :=
      (Polynomial.divX_mul_X_add P).symm
    have hdiv_ne : P.divX ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hsplit
      have : P.natDegree = 0 := by rw [hsplit]; simp
      omega
    have hdiv_deg : P.divX.natDegree = d := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hdeg]
      simp
    have hQ : Polynomial.eval₂ (Nat.castRingHom ℝ) α P.divX ∈ N := ih hdiv_ne hdiv_deg
    have hmulQ : Polynomial.eval₂ (Nat.castRingHom ℝ) α P.divX * α ∈ N := hmul _ hQ α hα
    rw [hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact hadd_nat _ hmulQ (P.coeff 0)

end PrimeRoot
