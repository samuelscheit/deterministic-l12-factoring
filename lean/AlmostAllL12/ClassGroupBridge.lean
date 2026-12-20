/-
  AlmostAllL12/ClassGroupBridge.lean
  =========================================
  Concrete primitive positive-definite binary quadratic forms `PosDefBQF Δ`
  and the bridge to Mathlib's `ClassGroup (NumberField.RingOfIntegers K)` for
  the imaginary quadratic field `K = ℚ(√(-kN))`.

  Includes the fully proved divisor-extraction theorem for reduced ambiguous
  forms (Theorem 6.3(ii) of the paper).
-/
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import Mathlib.Data.Int.GCD
import AlmostAllL12.Basic

namespace AlmostAllL12

/-- Primitive positive-definite binary quadratic form `a X² + b X Y + c Y²`
    of negative discriminant `Δ = b² - 4ac < 0`. -/
structure PosDefBQF (Δ : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  ha_pos : 0 < a
  hdiscr : b * b - 4 * a * c = Δ
  hprim : Int.gcd (Int.gcd a b) c = 1

/-- Lagrange-reduced condition: `-a < b ≤ a ≤ c` and (`a = c → 0 ≤ b`). -/
def PosDefBQF.IsReduced {Δ : ℤ} (f : PosDefBQF Δ) : Prop :=
  -f.a < f.b ∧ f.b ≤ f.a ∧ f.a ≤ f.c ∧ (f.a = f.c → 0 ≤ f.b)

/-- Ambiguous form condition (representing a 2-torsion class in `Cl(Δ)`):
    `b = 0`, `b = a`, or `a = c`. -/
def PosDefBQF.IsAmbiguous {Δ : ℤ} (f : PosDefBQF Δ) : Prop :=
  f.b = 0 ∨ f.b = f.a ∨ f.a = f.c

/-- The four candidate divisor integers `{a, 4c - a, |2a - b|, 2a + b}` tested
    in Algorithm 1 Step 3.5(d) and Theorem 6.3(ii). -/
def PosDefBQF.splittingCandidates {Δ : ℤ} (f : PosDefBQF Δ) : List ℕ :=
  [f.a.natAbs, (4 * f.c - f.a).natAbs, (2 * f.a - f.b).natAbs, (2 * f.a + f.b).natAbs]

/-- Canonical ordered factor pair `(d₁, d₂)` extracted from a reduced ambiguous form
    of odd negative discriminant: `(a, 4c - a)` when `b = a`, and `(2a - b, 2a + b)`
    when `a = c` (with `b ≠ a`). -/
def PosDefBQF.ambiguousFactorPair {Δ : ℤ} (f : PosDefBQF Δ) : ℕ × ℕ :=
  if f.b = f.a then (f.a.natAbs, (4 * f.c - f.a).natAbs)
  else ((2 * f.a - f.b).natAbs, (2 * f.a + f.b).natAbs)

/-- For an odd negative discriminant `Δ = -kN` (`Odd (k * N)`), a reduced ambiguous
    primitive form `(a, b, c)` has `b ≠ 0`, and therefore produces an exact
    factorization `kN = d₁ * d₂` with `d₁, d₂ ∈ splittingCandidates f`:
    - if `b = a`, then `a * (4c - a) = kN`;
    - if `a = c`, then `(2a - b) * (2a + b) = kN`. -/
theorem PosDefBQF.ambiguous_factorization_of_odd_discr
    {k N : ℕ} (hkN_odd : Odd (k * N))
    (f : PosDefBQF (-(k * N : ℤ)))
    (hred : f.IsReduced) (hamb : f.IsAmbiguous) :
    (f.b = f.a ∧ f.a * (4 * f.c - f.a) = (k * N : ℤ) ∧ 0 < 4 * f.c - f.a) ∨
    (f.a = f.c ∧ (2 * f.a - f.b) * (2 * f.a + f.b) = (k * N : ℤ) ∧
      0 < 2 * f.a - f.b ∧ 0 < 2 * f.a + f.b) := by
  have hb_ne_zero : f.b ≠ 0 := by
    intro hb0
    have hd := f.hdiscr
    rw [hb0] at hd
    rcases hkN_odd with ⟨m, hm⟩
    have hmZ : ((k * N : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    push_cast at hmZ
    set ac : ℤ := f.a * f.c
    have hlin : -4 * ac = -(2 * (m : ℤ) + 1) := by linarith
    omega
  rcases hamb with hb0 | hba | hac
  · exact absurd hb0 hb_ne_zero
  · left
    refine ⟨hba, ?_, ?_⟩
    · have hd := f.hdiscr
      rw [hba] at hd
      linarith
    · have ha := f.ha_pos
      have hac' := hred.2.2.1
      omega
  · right
    refine ⟨hac, ?_, ?_, ?_⟩
    · have hd := f.hdiscr
      rw [← hac] at hd
      linarith
    · have ha := f.ha_pos
      have hba := hred.2.1
      omega
    · have ha := f.ha_pos
      have hnb := hred.1
      omega

/-- **Exact Coprime Factorization from Reduced Ambiguous Primitive Form (Theorem 6.3(ii)):**
    Every reduced primitive ambiguous form `f : PosDefBQF (-kN)` of odd discriminant
    produces via `f.ambiguousFactorPair = (d₁, d₂)` two entries of `f.splittingCandidates`
    satisfying `d₁ * d₂ = k * N`, `1 ≤ d₁ < d₂`, and `Nat.Coprime d₁ d₂`. -/
theorem PosDefBQF.ambiguousFactorPair_spec
    {k N : ℕ} (hkN_odd : Odd (k * N))
    (f : PosDefBQF (-(k * N : ℤ)))
    (hred : f.IsReduced) (hamb : f.IsAmbiguous) :
    let d₁ := f.ambiguousFactorPair.1
    let d₂ := f.ambiguousFactorPair.2
    d₁ ∈ f.splittingCandidates ∧ d₂ ∈ f.splittingCandidates ∧
    d₁ * d₂ = k * N ∧ 1 ≤ d₁ ∧ d₁ < d₂ ∧ Nat.Coprime d₁ d₂ := by
  have hfac := f.ambiguous_factorization_of_odd_discr hkN_odd hred hamb
  have hodd_dvd : ∀ g : ℕ, g ∣ k * N → Nat.Coprime g 2 := by
    intro g hg
    have hnot2 : ¬ 2 ∣ g := fun h2 => by
      obtain ⟨m, hm⟩ := hkN_odd
      obtain ⟨s, hs⟩ := dvd_trans h2 hg
      omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
  have hprim_gcd : ∀ g : ℕ, g ∣ f.a.natAbs → g ∣ f.b.natAbs → g ∣ f.c.natAbs → g = 1 := by
    intro g hga hgb hgc
    have hgab : g ∣ Int.gcd f.a f.b := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd hga hgb
    have hgabc : g ∣ Int.gcd (Int.gcd f.a f.b) f.c := by
      rw [Int.gcd_def, Int.natAbs_natCast]
      exact Nat.dvd_gcd hgab hgc
    rw [f.hprim] at hgabc
    exact Nat.dvd_one.mp hgabc
  by_cases hba : f.b = f.a
  · simp only [ambiguousFactorPair, hba, ↓reduceIte]
    have hmulZ : f.a * (4 * f.c - f.a) = (k * N : ℤ) := by
      have hd := f.hdiscr; rw [hba] at hd; linarith
    have hpos1 : 0 < f.a := f.ha_pos
    have hpos2 : 0 < 4 * f.c - f.a := by have := hred.2.2.1; omega
    have hmul : f.a.natAbs * (4 * f.c - f.a).natAbs = k * N := by
      have hcast : ((f.a.natAbs * (4 * f.c - f.a).natAbs : ℕ) : ℤ) = ((k * N : ℕ) : ℤ) := by
        push_cast
        rw [abs_of_pos hpos1, abs_of_pos hpos2]
        exact hmulZ
      exact_mod_cast hcast
    have hcop : Nat.Coprime f.a.natAbs (4 * f.c - f.a).natAbs := by
      set g := Nat.gcd f.a.natAbs (4 * f.c - f.a).natAbs
      change g = 1
      have hga : g ∣ f.a.natAbs := Nat.gcd_dvd_left _ _
      have hgd2 : g ∣ (4 * f.c - f.a).natAbs := Nat.gcd_dvd_right _ _
      have hgkN : g ∣ k * N := hmul ▸ dvd_mul_of_dvd_left hga _
      have hg2 : Nat.Coprime g 2 := hodd_dvd g hgkN
      have hg4 : Nat.Coprime g 4 := by
        have h := hg2.mul_right hg2
        norm_num at h
        exact h
      have hgaZ : (g : ℤ) ∣ f.a := Int.natCast_dvd.mpr hga
      have hgd2Z : (g : ℤ) ∣ (4 * f.c - f.a) := Int.natCast_dvd.mpr hgd2
      have hg4cZ : (g : ℤ) ∣ (4 * f.c) := by
        have hsum := dvd_add hgd2Z hgaZ
        simpa using hsum
      have hg4c : g ∣ 4 * f.c.natAbs := by
        have h := Int.natCast_dvd.mp hg4cZ
        rwa [Int.natAbs_mul] at h
      have hgc : g ∣ f.c.natAbs := hg4.dvd_of_dvd_mul_left hg4c
      have hgb : g ∣ f.b.natAbs := hba ▸ hga
      exact hprim_gcd g hga hgb hgc
    refine ⟨by simp [splittingCandidates], by simp [splittingCandidates], hmul, ?_, ?_, hcop⟩
    · omega
    · have := hred.2.2.1; omega
  · simp only [ambiguousFactorPair, hba, ↓reduceIte]
    rcases hfac with ⟨hba', _, _⟩ | ⟨hac, hmulZ, hpos1, hpos2⟩
    · exact absurd hba' hba
    · have hb_ne0 : f.b ≠ 0 := by
        intro hb0
        have hd := f.hdiscr
        rw [hb0] at hd
        rcases hkN_odd with ⟨m, hm⟩
        have hmZ : ((k * N : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
        push_cast at hmZ
        set ac : ℤ := f.a * f.c
        have hlin : -4 * ac = -(2 * (m : ℤ) + 1) := by linarith
        omega
      have hb_pos : 0 < f.b := lt_of_le_of_ne (hred.2.2.2 hac) (Ne.symm hb_ne0)
      have hmul : (2 * f.a - f.b).natAbs * (2 * f.a + f.b).natAbs = k * N := by
        have hcast : (((2 * f.a - f.b).natAbs * (2 * f.a + f.b).natAbs : ℕ) : ℤ) = ((k * N : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_pos hpos1, abs_of_pos hpos2]
          exact hmulZ
        exact_mod_cast hcast
      have hcop : Nat.Coprime (2 * f.a - f.b).natAbs (2 * f.a + f.b).natAbs := by
        set g := Nat.gcd (2 * f.a - f.b).natAbs (2 * f.a + f.b).natAbs
        change g = 1
        have hgd1 : g ∣ (2 * f.a - f.b).natAbs := Nat.gcd_dvd_left _ _
        have hgd2 : g ∣ (2 * f.a + f.b).natAbs := Nat.gcd_dvd_right _ _
        have hgkN : g ∣ k * N := hmul ▸ dvd_mul_of_dvd_left hgd1 _
        have hg2 : Nat.Coprime g 2 := hodd_dvd g hgkN
        have hg4 : Nat.Coprime g 4 := by
          have h := hg2.mul_right hg2
          norm_num at h
          exact h
        have hgd1Z : (g : ℤ) ∣ (2 * f.a - f.b) := Int.natCast_dvd.mpr hgd1
        have hgd2Z : (g : ℤ) ∣ (2 * f.a + f.b) := Int.natCast_dvd.mpr hgd2
        have hg4aZ : (g : ℤ) ∣ (4 * f.a) := by
          have hsum := dvd_add hgd1Z hgd2Z
          have heq : (2 * f.a - f.b) + (2 * f.a + f.b) = 4 * f.a := by ring
          rwa [heq] at hsum
        have hg2bZ : (g : ℤ) ∣ (2 * f.b) := by
          have hsub := dvd_sub hgd2Z hgd1Z
          have heq : (2 * f.a + f.b) - (2 * f.a - f.b) = 2 * f.b := by ring
          rwa [heq] at hsub
        have hg4a : g ∣ 4 * f.a.natAbs := by
          have h := Int.natCast_dvd.mp hg4aZ
          rwa [Int.natAbs_mul] at h
        have hg2b : g ∣ 2 * f.b.natAbs := by
          have h := Int.natCast_dvd.mp hg2bZ
          rwa [Int.natAbs_mul] at h
        have hga : g ∣ f.a.natAbs := hg4.dvd_of_dvd_mul_left hg4a
        have hgb : g ∣ f.b.natAbs := hg2.dvd_of_dvd_mul_left hg2b
        have hgc : g ∣ f.c.natAbs := hac ▸ hga
        exact hprim_gcd g hga hgb hgc
      refine ⟨by simp [splittingCandidates], by simp [splittingCandidates], hmul, ?_, ?_, hcop⟩
      · omega
      · omega

/-- **Concrete Factor Extraction (Theorem 6.3(ii)):**
    If a reduced ambiguous form `f : PosDefBQF (-kN)` for an odd semiprime `N = p * q`
    (with `p, q` distinct odd primes and `k` an odd prime coprime to `N`) corresponds
    to a splitting factorization (i.e., neither the trivial `1 · (kN)` nor `k · N`),
    then one of `f.splittingCandidates` has non-trivial `Nat.gcd` with `N`. -/
theorem PosDefBQF.ambiguous_splits_semiprime
    {k p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (f : PosDefBQF (-(k * (p * q) : ℤ)))
    (hseparates : ∃ v ∈ f.splittingCandidates, (p ∣ v ∧ ¬ q ∣ v) ∨ (q ∣ v ∧ ¬ p ∣ v)) :
    ∃ v ∈ f.splittingCandidates,
      let d := Nat.gcd v (p * q)
      1 < d ∧ d < p * q ∧ d ∣ (p * q) := by
  obtain ⟨v, hv_mem, hsep⟩ := hseparates
  refine ⟨v, hv_mem, ?_⟩
  dsimp only
  have hdv : Nat.gcd v (p * q) ∣ p * q := Nat.gcd_dvd_right v (p * q)
  have hgcd_pos : 0 < Nat.gcd v (p * q) := Nat.gcd_pos_of_pos_right v (Nat.mul_pos hp.pos hq.pos)
  rcases hsep with ⟨hpv, hnqv⟩ | ⟨hqv, hnpv⟩
  · have hpd : p ∣ Nat.gcd v (p * q) := Nat.dvd_gcd hpv (dvd_mul_right p q)
    have hnqd : ¬ q ∣ Nat.gcd v (p * q) := fun h => hnqv (h.trans (Nat.gcd_dvd_left v (p * q)))
    refine ⟨lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hgcd_pos hpd), ?_, hdv⟩
    by_contra hge
    have heq : Nat.gcd v (p * q) = p * q :=
      le_antisymm (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) hdv) (Nat.le_of_not_lt hge)
    rw [heq] at hnqd
    exact hnqd (dvd_mul_left q p)
  · have hqd : q ∣ Nat.gcd v (p * q) := Nat.dvd_gcd hqv (dvd_mul_left q p)
    have hnpd : ¬ p ∣ Nat.gcd v (p * q) := fun h => hnpv (h.trans (Nat.gcd_dvd_left v (p * q)))
    refine ⟨lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hgcd_pos hqd), ?_, hdv⟩
    by_contra hge
    have heq : Nat.gcd v (p * q) = p * q :=
      le_antisymm (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) hdv) (Nat.le_of_not_lt hge)
    rw [heq] at hnpd
    exact hnpd (dvd_mul_right p q)

/-- **Full Derivation of Semiprime Splitting from Reduced Ambiguous Primitive Form (Theorem 6.3(ii)):**
    Connects `ambiguous_factorization_of_odd_discr` and `ambiguousFactorPair_spec` directly to
    `ambiguous_splits_semiprime`: for distinct odd primes `k, p, q`, any reduced primitive
    ambiguous form `f : PosDefBQF (-k·pq)` whose coprime factorization `d₁ * d₂ = k·pq` is
    neither `1 · (kpq)` nor `k · (pq)` automatically separates `p` from `q` and produces a
    non-trivial divisor `1 < d < p * q ∧ d ∣ p * q` among `f.splittingCandidates`. -/
theorem PosDefBQF.ambiguous_form_non_trivial_factor_splits
    {k p q : ℕ} (hk : Nat.Prime k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hko : Odd k) (hpo : Odd p) (hqo : Odd q)
    (hpq : p ≠ q)
    (f : PosDefBQF (-(k * (p * q) : ℤ)))
    (hred : f.IsReduced) (hamb : f.IsAmbiguous)
    (hnt : f.ambiguousFactorPair.1 ≠ 1 ∧ f.ambiguousFactorPair.1 ≠ k ∧
           f.ambiguousFactorPair.2 ≠ 1 ∧ f.ambiguousFactorPair.2 ≠ k) :
    ∃ v ∈ f.splittingCandidates,
      let d := Nat.gcd v (p * q)
      1 < d ∧ d < p * q ∧ d ∣ (p * q) := by
  have hkN_odd : Odd (k * (p * q)) := hko.mul (hpo.mul hqo)
  obtain ⟨hd₁_mem, _, hmul, _, _, hcop⟩ := f.ambiguousFactorPair_spec hkN_odd hred hamb
  set d₁ := f.ambiguousFactorPair.1
  set d₂ := f.ambiguousFactorPair.2
  have hpd : p ∣ d₁ ∨ p ∣ d₂ := hp.dvd_mul.mp (hmul ▸ ⟨k * q, by ring⟩)
  have hqd : q ∣ d₁ ∨ q ∣ d₂ := hq.dvd_mul.mp (hmul ▸ ⟨k * p, by ring⟩)
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hnot_both1 : ¬ (p ∣ d₁ ∧ q ∣ d₁) := by
    rintro ⟨hp1, hq1⟩
    have hpq1 : p * q ∣ d₁ := hcop_pq.mul_dvd_of_dvd_of_dvd hp1 hq1
    rcases hpq1 with ⟨m, hm⟩
    have hkd2 : m * d₂ = k := by
      apply Nat.eq_of_mul_eq_mul_left hpq_pos
      calc (p * q) * (m * d₂) = ((p * q) * m) * d₂ := by ring
        _ = d₁ * d₂ := by rw [← hm]
        _ = k * (p * q) := hmul
        _ = (p * q) * k := mul_comm _ _
    have hd2k : d₂ ∣ k := ⟨m, by linarith⟩
    rcases hk.eq_one_or_self_of_dvd d₂ hd2k with h1 | hk'
    · exact hnt.2.2.1 h1
    · exact hnt.2.2.2 hk'
  have hnot_both2 : ¬ (p ∣ d₂ ∧ q ∣ d₂) := by
    rintro ⟨hp2, hq2⟩
    have hpq2 : p * q ∣ d₂ := hcop_pq.mul_dvd_of_dvd_of_dvd hp2 hq2
    rcases hpq2 with ⟨m, hm⟩
    have hkd1 : d₁ * m = k := by
      apply Nat.eq_of_mul_eq_mul_left hpq_pos
      calc (p * q) * (d₁ * m) = d₁ * ((p * q) * m) := by ring
        _ = d₁ * d₂ := by rw [← hm]
        _ = k * (p * q) := hmul
        _ = (p * q) * k := mul_comm _ _
    have hd1k : d₁ ∣ k := ⟨m, by linarith⟩
    rcases hk.eq_one_or_self_of_dvd d₁ hd1k with h1 | hk'
    · exact hnt.1 h1
    · exact hnt.2.1 hk'
  have hsep : (p ∣ d₁ ∧ ¬ q ∣ d₁) ∨ (q ∣ d₁ ∧ ¬ p ∣ d₁) := by
    rcases hpd with hp1 | hp2
    · left
      exact ⟨hp1, fun hq1 => hnot_both1 ⟨hp1, hq1⟩⟩
    · rcases hqd with hq1 | hq2
      · right
        refine ⟨hq1, fun hp1 => hp.not_dvd_one ?_⟩
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd hp1 hp2
      · exact absurd ⟨hp2, hq2⟩ hnot_both2
  exact f.ambiguous_splits_semiprime hp hq ⟨d₁, hd₁_mem, hsep⟩

/-- Abstract bridge packaging Mathlib's `ClassGroup (NumberField.RingOfIntegers K)`
    for the imaginary quadratic field `K` of discriminant `Δ = -kN`, together with
    its canonical isomorphism to reduced primitive binary quadratic forms `PosDefBQF Δ`
    and its genus / ramified-prime 2-torsion structure (Gauss genus theory + Rédei). -/
structure QuadraticClassGroupData (k p q : ℕ) where
  /-- The imaginary quadratic field `K = ℚ(√(-kN))`. -/
  K : Type
  [instField : Field K]
  [instNF : NumberField K]
  [instQuad : Algebra.IsQuadraticExtension ℚ K]
  hdiscr : NumberField.discr K = -(k * (p * q) : ℤ)
  /-- Unique reduced primitive form representing each ideal class in `Cl(𝓞 K)`. -/
  toReducedBQF : ClassGroup (NumberField.RingOfIntegers K) → PosDefBQF (-(k * (p * q) : ℤ))
  htoReducedBQF_red : ∀ c, (toReducedBQF c).IsReduced
  /-- The three ramified prime ideal classes `[𝔭_p], [𝔭_q], [𝔭_k] ∈ Cl(𝓞 K)[2]`. -/
  classP : ClassGroup (NumberField.RingOfIntegers K)
  classQ : ClassGroup (NumberField.RingOfIntegers K)
  classK : ClassGroup (NumberField.RingOfIntegers K)
  hclassP_sq : classP ^ 2 = 1
  hclassQ_sq : classQ ^ 2 = 1
  hclassK_sq : classK ^ 2 = 1
  hclass_prod : classP * classQ * classK = 1
  hclassP_ne_one : classP ≠ 1
  hclassQ_ne_one : classQ ≠ 1
  hclassK_ne_one : classK ≠ 1
  hclassP_ne_K : classP ≠ classK
  hclassQ_ne_K : classQ ≠ classK
  /-- Reduced forms of `[𝔭_p]` and `[𝔭_q]` are ambiguous and separate `p` from `q`. -/
  hclassP_amb : (toReducedBQF classP).IsAmbiguous
  hclassQ_amb : (toReducedBQF classQ).IsAmbiguous
  hclassP_sep : ∃ v ∈ (toReducedBQF classP).splittingCandidates, p ∣ v ∧ ¬ q ∣ v
  hclassQ_sep : ∃ v ∈ (toReducedBQF classQ).splittingCandidates, q ∣ v ∧ ¬ p ∣ v

attribute [instance] QuadraticClassGroupData.instField
attribute [instance] QuadraticClassGroupData.instNF
attribute [instance] QuadraticClassGroupData.instQuad

end AlmostAllL12
