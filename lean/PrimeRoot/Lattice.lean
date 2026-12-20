/-
  PrimeRoot/Lattice.lean
  ====================================================================
  Module 1 (Root Module) of Paper #5 (`PrimeRoot.*`):
  Prime-Root Lattice Geometry, Orthogonal `+1`-Jumps, Tropical-Orthogonal
  Factorization, Radical Arithmetic, and Translation-Invariant Radical Metric.

  Headline Theorems (Table 6 of Paper #5):
    1. `orthogonality_succ`: for all `n ≥ 1`, `gcd(n, n + 1) = 1`, with disjoint
       prime-factor supports (`v_p(n) = 0 ∨ v_p(n + 1) = 0` for all `p`).
    2. `tropical_orthogonal_factorization`: for `a, b ≥ 1` with `g = gcd(a, b)`,
       `u = a / g`, `v = b / g`,
         `v_p(a + b) = min(v_p(a), v_p(b)) + v_p(u + v)`
       and `supp(v(u))`, `supp(v(v))`, `supp(v(u + v))` are pairwise disjoint.
    3. `d_rad_metric_axioms`: the radical distance
         `d_rad(a, b) = ∑_{v_p(a) ≠ v_p(b)} log p`
       satisfies non-negativity, identity of indiscernibles, symmetry, triangle
       inequality, and multiplicative translation invariance
       `d_rad(c * a, c * b) = d_rad(a, b)` for `a, b, c ≥ 1`.
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PrimeRoot

/-! ### 1. Radical Function and Fundamental Properties -/

/-- The radical `rad(n) = ∏_{p ∣ n} p` of a natural number (with `rad(0) = rad(1) = 1`). -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.factorization.support, p

theorem rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  refine Finset.prod_pos fun p hp => ?_
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hp)
  exact hprime.pos

theorem rad_one : rad 1 = 1 := by
  simp [rad]

theorem rad_zero : rad 0 = 1 := by
  simp [rad]

theorem rad_dvd_self (n : ℕ) : rad n ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact dvd_zero _
  · have hprod : ∏ p ∈ n.factorization.support, p ^ (n.factorization p) = n := by
      simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hn)
    conv_rhs => rw [← hprod]
    unfold rad
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact dvd_pow_self p hpos.ne'

theorem rad_le_self {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (rad_dvd_self n)

theorem rad_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) : rad (p ^ k) = p := by
  unfold rad
  rw [hp.factorization_pow]
  have hsupp : (Finsupp.single p k).support = {p} := by
    ext q
    simp [hk.ne', eq_comm]
  rw [hsupp]
  simp

theorem rad_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    rad (a * b) = rad a * rad b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa [Nat.Coprime] using hab
    subst hb
    simp [rad]
  · by_cases hb : b = 0
    · subst hb
      have ha1 : a = 1 := by simpa [Nat.Coprime] using hab
      subst ha1
      simp [rad]
    · unfold rad
      have hdisj : Disjoint a.factorization.support b.factorization.support := by
        rw [Finset.disjoint_left]
        intro p hpa hpb
        have hpa' : p ∣ a := (Nat.mem_primeFactors.mp (by simpa using hpa)).2.1
        have hpb' : p ∣ b := (Nat.mem_primeFactors.mp (by simpa using hpb)).2.1
        have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hpa)
        have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa' hpb'
        rw [hab.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      have hsupp : (a * b).factorization.support =
          a.factorization.support ∪ b.factorization.support := by
        rw [Nat.factorization_mul ha hb]
        ext p
        simp only [Finset.mem_union, Finsupp.mem_support_iff, add_apply]
        omega
      rw [hsupp, Finset.prod_union hdisj]

theorem rad_eq_mul_of_prime_pow_mul {p k u : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (hu : ¬ p ∣ u) : rad (p ^ k * u) = p * rad u := by
  have hcop : Nat.Coprime (p ^ k) u := (hp.coprime_iff_not_dvd.mpr hu).pow_left k
  rw [rad_mul_of_coprime hcop, rad_prime_pow hp hk]

/-! ### 2. Headline Theorem 1: Orthogonal `+1`-Jumps (`orthogonality_succ`) -/

/-- **Headline Theorem 1 (`orthogonality_succ`):**
    For every `n ≥ 1`, `gcd(n, n + 1) = 1`, the prime-root coordinate supports
    `supp(v(n))` and `supp(v(n + 1))` are disjoint, and for every `p`,
    `v_p(n) = 0 ∨ v_p(n + 1) = 0`. -/
theorem orthogonality_succ (n : ℕ) (_hn : 1 ≤ n) :
    Nat.gcd n (n + 1) = 1 ∧
    Disjoint n.factorization.support (n + 1).factorization.support ∧
    ∀ p : ℕ, n.factorization p = 0 ∨ (n + 1).factorization p = 0 := by
  have hcop : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hgcd : Nat.gcd n (n + 1) = 1 := hcop.gcd_eq_one
  have hdisj : Disjoint n.factorization.support (n + 1).factorization.support := by
    rw [Finset.disjoint_left]
    intro p hpn hpn1
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hpn)
    have h1 : p ∣ n := (Nat.mem_primeFactors.mp (by simpa using hpn)).2.1
    have h2 : p ∣ n + 1 := (Nat.mem_primeFactors.mp (by simpa using hpn1)).2.1
    have hd : p ∣ Nat.gcd n (n + 1) := Nat.dvd_gcd h1 h2
    rw [hgcd] at hd
    exact hp.not_dvd_one hd
  refine ⟨hgcd, hdisj, fun p => ?_⟩
  by_cases h0 : n.factorization p = 0
  · exact Or.inl h0
  · right
    have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr h0
    have hnot : p ∉ (n + 1).factorization.support := Finset.disjoint_left.mp hdisj hmem
    exact Finsupp.notMem_support_iff.mp hnot

/-! ### 3. Headline Theorem 2: Tropical-Orthogonal Factorization -/

private theorem disjoint_support_of_coprime {x y : ℕ} (h : Nat.Coprime x y) :
    Disjoint x.factorization.support y.factorization.support := by
  rw [Finset.disjoint_left]
  intro p hpx hpy
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hpx)
  have h1 : p ∣ x := (Nat.mem_primeFactors.mp (by simpa using hpx)).2.1
  have h2 : p ∣ y := (Nat.mem_primeFactors.mp (by simpa using hpy)).2.1
  have hd : p ∣ Nat.gcd x y := Nat.dvd_gcd h1 h2
  rw [h.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

/-- **Headline Theorem 2 (`tropical_orthogonal_factorization`):**
    For all `a, b ≥ 1`, letting `g = gcd(a, b)`, `u = a / g`, `v = b / g`, we have
    `a = g * u`, `b = g * v`, `gcd(u, v) = 1`, the exact tropical-orthogonal identity
      `v_p(a + b) = min(v_p(a), v_p(b)) + v_p(u + v)` for all `p`,
    and pairwise disjoint prime-root supports of `u`, `v`, and `u + v`. -/
theorem tropical_orthogonal_factorization (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let g := Nat.gcd a b
    let u := a / g
    let v := b / g
    a = g * u ∧ b = g * v ∧ Nat.gcd u v = 1 ∧
    (∀ p : ℕ, (a + b).factorization p =
      min (a.factorization p) (b.factorization p) + (u + v).factorization p) ∧
    Disjoint u.factorization.support v.factorization.support ∧
    Disjoint u.factorization.support (u + v).factorization.support ∧
    Disjoint v.factorization.support (u + v).factorization.support := by
  dsimp only
  set g := Nat.gcd a b
  set u := a / g
  set v := b / g
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hg0 : g ≠ 0 := hg_pos.ne'
  have hgu : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgv : g * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hu0 : u ≠ 0 := by
    intro h; rw [h, mul_zero] at hgu; exact ha0 hgu.symm
  have huv0 : u + v ≠ 0 := fun h => hu0 (Nat.eq_zero_of_add_eq_zero_right h)
  have hcop_uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_u_uv : Nat.Coprime u (u + v) := Nat.coprime_self_add_right.mpr hcop_uv
  have hcop_v_uv : Nat.Coprime v (u + v) := by
    rw [add_comm]
    exact Nat.coprime_self_add_right.mpr hcop_uv.symm
  refine ⟨hgu.symm, hgv.symm, hcop_uv.gcd_eq_one, ?_,
    disjoint_support_of_coprime hcop_uv,
    disjoint_support_of_coprime hcop_u_uv,
    disjoint_support_of_coprime hcop_v_uv⟩
  intro p
  have hab : a + b = g * (u + v) := by rw [mul_add, hgu, hgv]
  rw [hab, Nat.factorization_mul hg0 huv0, add_apply]
  have hgcd_fac : g.factorization p = min (a.factorization p) (b.factorization p) := by
    rw [Nat.factorization_gcd ha0 hb0]
    rfl
  rw [hgcd_fac]

/-! ### 4. Headline Theorem 3: Translation-Invariant Radical Metric (`d_rad_metric_axioms`) -/

/-- The finite set of primes at which `a` and `b` have distinct valuations. -/
def diffPrimes (a b : ℕ) : Finset ℕ :=
  (a.factorization.support ∪ b.factorization.support).filter
    (fun p => a.factorization p ≠ b.factorization p)

theorem mem_diffPrimes_iff {a b p : ℕ} :
    p ∈ diffPrimes a b ↔ a.factorization p ≠ b.factorization p := by
  simp only [diffPrimes, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff,
    and_iff_right_iff_imp]
  intro hne
  by_contra h
  push Not at h
  exact hne (h.1.trans h.2.symm)

theorem prime_of_mem_diffPrimes {a b p : ℕ} (hp : p ∈ diffPrimes a b) : Nat.Prime p := by
  have hmem : p ∈ a.factorization.support ∪ b.factorization.support :=
    (Finset.mem_filter.mp hp).1
  rcases Finset.mem_union.mp hmem with h | h
  · exact Nat.prime_of_mem_primeFactors (by simpa using h)
  · exact Nat.prime_of_mem_primeFactors (by simpa using h)

/-- The translation-invariant radical metric
    `d_rad(a, b) = ∑_{v_p(a) ≠ v_p(b)} log p`. -/
noncomputable def d_rad (a b : ℕ) : ℝ :=
  ∑ p ∈ diffPrimes a b, Real.log (p : ℝ)

theorem log_prime_pos {p : ℕ} (hp : Nat.Prime p) : 0 < Real.log (p : ℝ) := by
  apply Real.log_pos
  exact_mod_cast hp.one_lt

/-- **Headline Theorem 3 (`d_rad_metric_axioms`):**
    On `ℕ_{>0}`, `d_rad` obeys all metric axioms (non-negativity, identity of
    indiscernibles, symmetry, triangle inequality) plus exact multiplicative
    translation invariance `d_rad(c * a, c * b) = d_rad(a, b)`. -/
theorem d_rad_metric_axioms :
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 0 ≤ d_rad a b) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (d_rad a b = 0 ↔ a = b)) ∧
    (∀ a b : ℕ, d_rad a b = d_rad b a) ∧
    (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → d_rad a c ≤ d_rad a b + d_rad b c) ∧
    (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → d_rad (c * a) (c * b) = d_rad a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Non-negativity
    intro a b _ _
    unfold d_rad
    exact Finset.sum_nonneg fun p hp => (log_prime_pos (prime_of_mem_diffPrimes hp)).le
  · -- Identity of indiscernibles
    intro a b ha hb
    constructor
    · intro hzero
      have hall : ∀ p ∈ diffPrimes a b, Real.log (p : ℝ) = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg fun p hp =>
          (log_prime_pos (prime_of_mem_diffPrimes hp)).le).mp hzero
      have hfac : a.factorization = b.factorization := by
        ext p
        by_contra hne
        have hp : p ∈ diffPrimes a b := mem_diffPrimes_iff.mpr hne
        have hpos : 0 < Real.log (p : ℝ) := log_prime_pos (prime_of_mem_diffPrimes hp)
        linarith [hall p hp]
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      exact Nat.factorization_inj ha0 hb0 hfac
    · intro hab
      subst hab
      have hempty : diffPrimes a a = ∅ := by
        ext p; simp [mem_diffPrimes_iff]
      simp [d_rad, hempty]
  · -- Symmetry
    intro a b
    unfold d_rad
    congr 1
    ext p
    simp [mem_diffPrimes_iff, ne_comm]
  · -- Triangle inequality
    intro a b c _ _ _
    unfold d_rad
    have hsub : diffPrimes a c ⊆ diffPrimes a b ∪ diffPrimes b c := by
      intro p hp
      rw [mem_diffPrimes_iff] at hp
      rw [Finset.mem_union, mem_diffPrimes_iff, mem_diffPrimes_iff]
      by_cases hab : a.factorization p = b.factorization p
      · right; intro hbc; exact hp (hab.trans hbc)
      · left; exact hab
    have hnonneg : ∀ p ∈ diffPrimes a b ∪ diffPrimes b c, 0 ≤ Real.log (p : ℝ) := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact (log_prime_pos (prime_of_mem_diffPrimes h)).le
      · exact (log_prime_pos (prime_of_mem_diffPrimes h)).le
    calc
      ∑ p ∈ diffPrimes a c, Real.log (p : ℝ)
          ≤ ∑ p ∈ diffPrimes a b ∪ diffPrimes b c, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnonneg p hp
      _ ≤ (∑ p ∈ diffPrimes a b, Real.log (p : ℝ)) +
          (∑ p ∈ diffPrimes b c, Real.log (p : ℝ)) := by
            have h1 : ∀ p ∈ diffPrimes a b ∩ diffPrimes b c, 0 ≤ Real.log (p : ℝ) := fun p hp =>
              (log_prime_pos (prime_of_mem_diffPrimes (Finset.mem_inter.mp hp).1)).le
            have h2 := Finset.sum_union_inter (s₁ := diffPrimes a b) (s₂ := diffPrimes b c)
              (f := fun p => Real.log (p : ℝ))
            have h3 : 0 ≤ ∑ p ∈ diffPrimes a b ∩ diffPrimes b c, Real.log (p : ℝ) :=
              Finset.sum_nonneg h1
            linarith
  · -- Multiplicative translation invariance
    intro a b c ha hb hc
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hc0 : c ≠ 0 := by omega
    unfold d_rad
    congr 1
    ext p
    simp only [mem_diffPrimes_iff, Nat.factorization_mul hc0 ha0, Nat.factorization_mul hc0 hb0,
      add_apply, ne_eq, add_right_inj]

/-- Along any `+1`-jump, `d_rad(n, n + 1) = log(rad(n)) + log(rad(n + 1)) = log(rad(n * (n + 1)))`. -/
theorem d_rad_succ_eq_log_rad (n : ℕ) (hn : 1 ≤ n) :
    d_rad n (n + 1) = Real.log (rad (n * (n + 1)) : ℝ) := by
  have ⟨hgcd, hdisj, horth⟩ := orthogonality_succ n hn
  have hcop : Nat.Coprime n (n + 1) := hgcd
  have hdiff : diffPrimes n (n + 1) = n.factorization.support ∪ (n + 1).factorization.support := by
    ext p
    rw [mem_diffPrimes_iff, Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    rcases horth p with h0 | h1
    · rw [h0]; simp [ne_comm]
    · rw [h1]; simp
  have hrad_mul : rad (n * (n + 1)) = ∏ p ∈ diffPrimes n (n + 1), p := by
    rw [rad_mul_of_coprime hcop, rad, rad, hdiff, Finset.prod_union hdisj]
  rw [hrad_mul, d_rad]
  push_cast
  rw [Real.log_prod]
  intro p hp
  exact_mod_cast (prime_of_mem_diffPrimes hp).ne_zero

end PrimeRoot
