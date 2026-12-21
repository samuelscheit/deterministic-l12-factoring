/-
  PrimeRoot/UnimodularCones.lean
  ====================================================================
  Module 6 of Paper #5 (`PrimeRoot.*`):
  Machine-checked formalization of Theorem J:
    - `frobenius_coin_representation`:
        For coprime integers `A > B ≥ 2` and every `n > A * B`, there exist
        positive integers `c ≥ 1` and `1 ≤ d ≤ B` with `c * B + d * A = n`.
    - `frobenius_denom_divides_all_large`:
        If `A / B ∈ N` in a free `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}`, then
        `B ∣_N n` for every `n > A * B`, and every atom dividing `B` divides
        every integer `k ≥ 2` in `N`.
    - `frobenius_pmin_barrier`:
        Universal 3-line Frobenius `p_min`-Barrier: for any distinct primes
        `q₁, q₂` and unimodular exponents `u * w - v * z = 1` (`u, v, w, z ≥ 1`),
        if `a = q₁^u / q₂^v > 1` and `b = q₂^w / q₁^z > 1` are atoms of a free
        `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}`, then `a * b < p` for EVERY prime
        `p ∉ {q₁, q₂}` (in particular `a * b < p_min ∈ {2, 3, 5}`).
    - `unimodular_cones_18_impossible`:
        Complete zero-float elimination of all 18 unimodular 2-prime cones
        across 9 prime pairs (9 by the 3-line Frobenius `p_min`-Barrier,
        `<4/3, 3/2>` via `cone_43_32_impossible`, 4 instant 1-line cones,
        and 4 zero-branch propagation cones).
-/
module

public import PrimeRoot.PhiWindowClosure
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PrimeRoot

/-! ### 1. Frobenius Coin Representation & Universal `p_min`-Barrier -/

/-- **Theorem J1 (`frobenius_coin_representation`):**
    For coprime integers `A > B ≥ 2` and every integer `n > A * B`, there exist
    integers `c ≥ 1` and `1 ≤ d ≤ B` such that `c * B + d * A = n`. -/
theorem frobenius_coin_representation {A B n : ℕ}
    (hcop : Nat.Coprime A B) (hB : 2 ≤ B) (hgt : A * B < n) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ d ≤ B ∧ c * B + d * A = n := by
  have hBpos : 0 < B := by omega
  -- Find `d ∈ {1, …, B}` with `B ∣ (n - d * A)` via Bézout on `gcd A B = 1`
  have hbez : (1 : ℤ) = (A : ℤ) * Nat.gcdA A B + (B : ℤ) * Nat.gcdB A B := by
    have h := Nat.gcd_eq_gcd_ab A B
    rw [hcop.gcd_eq_one] at h
    simpa using h
  let r : ℤ := ((n : ℤ) * Nat.gcdA A B) % (B : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < (B : ℤ) := Int.emod_lt_of_pos _ (by omega)
  let d0 : ℕ := r.toNat
  have hd0Z : (d0 : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hd0_lt : d0 < B := by omega
  let d : ℕ := if d0 = 0 then B else d0
  have hd_lo : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
  have hd_hi : d ≤ B := by dsimp [d]; split_ifs <;> omega
  have hd_mod : ((d : ℤ) * (A : ℤ) - (n : ℤ)) % (B : ℤ) = 0 := by
    have hd_cong : (d : ℤ) % (B : ℤ) = ((n : ℤ) * Nat.gcdA A B) % (B : ℤ) := by
      dsimp [d]
      split_ifs with h0
      · have hr0 : r = 0 := by omega
        rw [Int.emod_self]; exact hr0.symm
      · rw [hd0Z]; exact Int.emod_emod _ _
    have hmul_cong : ((d : ℤ) * (A : ℤ)) % (B : ℤ) = ((n : ℤ) * ((A : ℤ) * Nat.gcdA A B)) % (B : ℤ) := by
      rw [Int.mul_emod, hd_cong, ← Int.mul_emod]
      congr 1; ring
    have h1_cong : ((A : ℤ) * Nat.gcdA A B) % (B : ℤ) = 1 % (B : ℤ) := by
      have heq : (A : ℤ) * Nat.gcdA A B = 1 + (B : ℤ) * (-Nat.gcdB A B) := by linarith
      rw [heq, Int.add_mul_emod_self_left]
    have hRHS : ((n : ℤ) * ((A : ℤ) * Nat.gcdA A B)) % (B : ℤ) = (n : ℤ) % (B : ℤ) := by
      rw [Int.mul_emod, h1_cong, ← Int.mul_emod, mul_one]
    rw [Int.sub_emod, hmul_cong, hRHS, sub_self, Int.zero_emod]
  have hdA_lt : d * A < n := lt_of_le_of_lt (Nat.mul_le_mul_right A hd_hi) (by rwa [mul_comm])
  have hdivZ : (B : ℤ) ∣ ((n : ℤ) - (d : ℤ) * (A : ℤ)) := by
    have h1' : (B : ℤ) ∣ ((d : ℤ) * (A : ℤ) - (n : ℤ)) := Int.dvd_of_emod_eq_zero hd_mod
    simpa [neg_sub] using dvd_neg.mpr h1'
  obtain ⟨cZ, hcZ⟩ := hdivZ
  have hcZ_pos : 0 < cZ := by
    by_contra hle; push Not at hle
    have : (B : ℤ) * cZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    have : (d : ℤ) * (A : ℤ) < (n : ℤ) := by exact_mod_cast hdA_lt
    linarith
  refine ⟨cZ.toNat, d, by omega, hd_lo, hd_hi, ?_⟩
  have hcEq : (cZ.toNat : ℤ) = cZ := Int.toNat_of_nonneg (by omega)
  have hZ : (cZ.toNat : ℤ) * (B : ℤ) + (d : ℤ) * (A : ℤ) = (n : ℤ) := by
    rw [hcEq]; linarith
  exact_mod_cast hZ

/-- **Theorem J2 (`frobenius_denom_divides_all_large`):**
    If `A, B ∈ ℕ` satisfy `Nat.Coprime A B`, `2 ≤ B`, and `(A : ℝ) / B ∈ N` in a free
    `+1`-closed submonoid `N ⊆ ℝ_{≥ 1}`, then for every integer `n > A * B` we have
    `B ∣_N n`, and EVERY atom `i : I` with `1 ≤ freeVal e i ⟨B, _⟩` divides EVERY integer
    `k ≥ 2` in `N`. -/
theorem frobenius_denom_divides_all_large (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (_hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {A B : ℕ} (hcop : Nat.Coprime A B) (hB : 2 ≤ B)
    (hAB : (A : ℝ) / (B : ℝ) ∈ N) :
    (∀ (n : ℕ) (_hn : A * B < n), ∃ q ∈ N, (B : ℝ) * q = (n : ℝ)) ∧
    (∀ (i : I), 1 ≤ freeVal e i ⟨(B : ℝ), mem_nat_of_plus1 h1 hplus1 B (by omega)⟩ →
      ∀ (k : ℕ) (hk : 2 ≤ k),
        1 ≤ freeVal e i ⟨(k : ℝ), mem_nat_of_plus1 h1 hplus1 k (by omega)⟩) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hdvd : ∀ (n : ℕ) (_hn : A * B < n), ∃ q ∈ N, (B : ℝ) * q = (n : ℝ) := by
    intro n hn
    obtain ⟨c, d, hc, hd, _, hcd⟩ := frobenius_coin_representation hcop hB hn
    have hqN : (c : ℝ) + (d : ℝ) * ((A : ℝ) / (B : ℝ)) ∈ N :=
      lin_comb_mem h1 hmul hplus1 hc hd hAB
    refine ⟨(c : ℝ) + (d : ℝ) * ((A : ℝ) / (B : ℝ)), hqN, ?_⟩
    have hcdR : (c : ℝ) * (B : ℝ) + (d : ℝ) * (A : ℝ) = (n : ℝ) := by exact_mod_cast hcd
    field_simp [hBpos.ne']
    linarith
  refine ⟨hdvd, ?_⟩
  intro i hi k hk
  let r := A * B + 1
  have hkr_gt : A * B < k ^ r := by
    have h1' : r < 2 ^ r := Nat.lt_two_pow_self
    have h2' : 2 ^ r ≤ k ^ r := Nat.pow_le_pow_left hk r
    omega
  obtain ⟨q, hqN, hq_eq⟩ := hdvd (k ^ r) hkr_gt
  let M := realSubmonoid N h1 hmul
  have hM : (⟨(B : ℝ), mem_nat_of_plus1 h1 hplus1 B (by omega)⟩ : M) * ⟨q, hqN⟩ =
      (⟨(k : ℝ), mem_nat_of_plus1 h1 hplus1 k (by omega)⟩ : M) ^ r := by
    apply Subtype.ext
    change (B : ℝ) * q = (k : ℝ) ^ r
    rw [hq_eq]; push_cast; rfl
  have hv := congr_arg (freeVal e i) hM
  rw [freeVal_mul, freeVal_pow] at hv
  by_contra h0; push Not at h0
  have hz : freeVal e i ⟨(k : ℝ), mem_nat_of_plus1 h1 hplus1 k (by omega)⟩ = 0 := by omega
  rw [hz, mul_zero] at hv
  omega

/-- **Theorem J3 (`frobenius_pmin_barrier`):**
    Universal 3-line Frobenius `p_min`-Barrier:
    Let `q₁, q₂` be distinct primes and `u, v, w, z ≥ 1` satisfy `u * w = v * z + 1`,
    with `a := q₁^u / q₂^v > 1` and `b := q₂^w / q₁^z > 1`. If a free `+1`-closed
    submonoid `N ⊆ ℝ_{≥ 1}` contains `a` and `b` as atoms (`IsAtomIn N a`, `IsAtomIn N b`),
    then `a * b < p` for EVERY rational prime `p ∉ {q₁, q₂}`!
    In particular:
      - for any two odd primes `q₁, q₂`, necessarily `a * b < 2`;
      - for `{q₁, q₂} = {2, q}` (`q ≥ 5`), necessarily `a * b < 3`;
      - for `{q₁, q₂} = {2, 3}`, necessarily `a * b < 5`. -/
theorem frobenius_pmin_barrier (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {q₁ q₂ u v w z : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hqne : q₁ ≠ q₂)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z)
    (hunim : u * w = v * z + 1)
    (ha_atom : IsAtomIn N ((q₁ ^ u : ℕ) / (q₂ ^ v : ℕ) : ℝ))
    (hb_atom : IsAtomIn N ((q₂ ^ w : ℕ) / (q₁ ^ z : ℕ) : ℝ)) :
    ∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ →
      ((q₁ ^ u : ℕ) / (q₂ ^ v : ℕ) : ℝ) * ((q₂ ^ w : ℕ) / (q₁ ^ z : ℕ) : ℝ) < (p : ℝ) := by
  let a : ℝ := (q₁ ^ u : ℕ) / (q₂ ^ v : ℕ)
  let b : ℝ := (q₂ ^ w : ℕ) / (q₁ ^ z : ℕ)
  obtain ⟨ia, hia⟩ := exists_idx_of_isAtom e ha_atom
  obtain ⟨ib, hib⟩ := exists_idx_of_isAtom e hb_atom
  have hia_val : (freeAtom e ia).val = a := congr_arg Subtype.val hia
  have hib_val : (freeAtom e ib).val = b := congr_arg Subtype.val hib
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  -- Exact unimodular factorizations `q₁ = a^w * b^v` and `q₂ = a^z * b^u`
  have hq1_eq : (q₁ : ℝ) = a ^ w * b ^ v := by
    dsimp [a, b]; push_cast
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hne1 : (q₁ : ℝ) ^ (z * v) ≠ 0 := pow_ne_zero _ hq1_pos.ne'
    have hne2 : (q₂ : ℝ) ^ (v * w) ≠ 0 := pow_ne_zero _ hq2_pos.ne'
    have hcomm : w * v = v * w := mul_comm w v
    have hpow1 : (q₁ : ℝ) ^ (u * w) = (q₁ : ℝ) * (q₁ : ℝ) ^ (z * v) := by
      rw [hunim, mul_comm z v, pow_succ']
    rw [hcomm, hpow1]
    field_simp [hne1, hne2]
  have hq2_eq : (q₂ : ℝ) = a ^ z * b ^ u := by
    dsimp [a, b]; push_cast
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hne1 : (q₁ : ℝ) ^ (u * z) ≠ 0 := pow_ne_zero _ hq1_pos.ne'
    have hne2 : (q₂ : ℝ) ^ (v * z) ≠ 0 := pow_ne_zero _ hq2_pos.ne'
    have hcomm : z * u = u * z := mul_comm z u
    have hpow2 : (q₂ : ℝ) ^ (w * u) = (q₂ : ℝ) * (q₂ : ℝ) ^ (v * z) := by
      rw [mul_comm w u, hunim, pow_succ']
    rw [hcomm, hpow2]
    field_simp [hne1, hne2]
  -- `ia ≠ ib` (else `a = b ⇒ q₁^(u+z) = q₂^(v+w)`, impossible for distinct primes `q₁ ≠ q₂`!)
  have hiab : ia ≠ ib := by
    intro heq
    have hab : a = b := hia_val.symm.trans ((congr_arg (fun j => (freeAtom e j).val) heq).trans hib_val)
    have hcross : (q₁ ^ (u + z) : ℕ) = (q₂ ^ (v + w) : ℕ) := by
      have hR : ((q₁ ^ u : ℕ) : ℝ) * ((q₁ ^ z : ℕ) : ℝ) =
          ((q₂ ^ w : ℕ) : ℝ) * ((q₂ ^ v : ℕ) : ℝ) := by
        have h1' : (0 : ℝ) < ((q₂ ^ v : ℕ) : ℝ) := by exact_mod_cast pow_pos hq₂.pos v
        have h2' : (0 : ℝ) < ((q₁ ^ z : ℕ) : ℝ) := by exact_mod_cast pow_pos hq₁.pos z
        have hab' : ((q₁ ^ u : ℕ) : ℝ) / ((q₂ ^ v : ℕ) : ℝ) =
            ((q₂ ^ w : ℕ) : ℝ) / ((q₁ ^ z : ℕ) : ℝ) := hab
        rw [div_eq_div_iff h1'.ne' h2'.ne'] at hab'
        exact hab'
      have hN : q₁ ^ u * q₁ ^ z = q₂ ^ w * q₂ ^ v := by exact_mod_cast hR
      rw [← pow_add, ← pow_add, add_comm w v] at hN
      exact hN
    have hdvd1 : q₁ ∣ q₂ ^ (v + w) := by
      rw [← hcross]; exact dvd_pow_self q₁ (by omega)
    exact hqne ((hq₂.dvd_iff_eq hq₁.ne_one).mp (hq₁.dvd_of_dvd_pow hdvd1)).symm
  let M := realSubmonoid N h1 hmul
  -- `v_a(q₁^z) ≥ 1` and `v_b(q₂^v) ≥ 1`
  have hq1_M : (⟨(q₁ : ℝ), mem_nat_of_plus1 h1 hplus1 q₁ hq₁.pos⟩ : M) =
      freeAtom e ia ^ w * freeAtom e ib ^ v := by
    apply Subtype.ext
    change (q₁ : ℝ) = (freeAtom e ia).val ^ w * (freeAtom e ib).val ^ v
    rw [hia_val, hib_val, hq1_eq]
  have hq2_M : (⟨(q₂ : ℝ), mem_nat_of_plus1 h1 hplus1 q₂ hq₂.pos⟩ : M) =
      freeAtom e ia ^ z * freeAtom e ib ^ u := by
    apply Subtype.ext
    change (q₂ : ℝ) = (freeAtom e ia).val ^ z * (freeAtom e ib).val ^ u
    rw [hia_val, hib_val, hq2_eq]
  have hvb_q2v : 1 ≤ freeVal e ib ⟨((q₂ ^ v : ℕ) : ℝ),
      mem_nat_of_plus1 h1 hplus1 (q₂ ^ v) (pow_pos hq₂.pos v)⟩ := by
    have hM : (⟨((q₂ ^ v : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 (q₂ ^ v) (pow_pos hq₂.pos v)⟩ : M) =
        (⟨(q₂ : ℝ), mem_nat_of_plus1 h1 hplus1 q₂ hq₂.pos⟩ : M) ^ v := by
      apply Subtype.ext; simp
    rw [hM, freeVal_pow, hq2_M, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_ne e hiab, freeVal_freeAtom_self]
    nlinarith
  have hva_q1z : 1 ≤ freeVal e ia ⟨((q₁ ^ z : ℕ) : ℝ),
      mem_nat_of_plus1 h1 hplus1 (q₁ ^ z) (pow_pos hq₁.pos z)⟩ := by
    have hM : (⟨((q₁ ^ z : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 (q₁ ^ z) (pow_pos hq₁.pos z)⟩ : M) =
        (⟨(q₁ : ℝ), mem_nat_of_plus1 h1 hplus1 q₁ hq₁.pos⟩ : M) ^ z := by
      apply Subtype.ext; simp
    rw [hM, freeVal_pow, hq1_M, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_self, freeVal_freeAtom_ne e hiab.symm]
    nlinarith
  -- Apply Frobenius Prime-Divisor Lemma to `a = q₁^u / q₂^v` (giving `b ∣_N p`) and `b = q₂^w / q₁^z` (giving `a ∣_N p`)!
  have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hqne
  have hcop_a : Nat.Coprime (q₁ ^ u) (q₂ ^ v) := (hcop12.pow_left u).pow_right v
  have hcop_b : Nat.Coprime (q₂ ^ w) (q₁ ^ z) := (hcop12.symm.pow_left w).pow_right z
  have hq2v_ge2 : 2 ≤ q₂ ^ v := le_trans hq₂.two_le (Nat.le_self_pow (by omega) q₂)
  have hq1z_ge2 : 2 ≤ q₁ ^ z := le_trans hq₁.two_le (Nat.le_self_pow (by omega) q₁)
  have hfb := (frobenius_denom_divides_all_large N h1 hge1 hmul hplus1 e hcop_a hq2v_ge2 ha_atom.1).2 ib hvb_q2v
  have hfa := (frobenius_denom_divides_all_large N h1 hge1 hmul hplus1 e hcop_b hq1z_ge2 hb_atom.1).2 ia hva_q1z
  -- Now for any prime `p ∉ {q₁, q₂}`: both `v_a(p) ≥ 1` and `v_b(p) ≥ 1`, so `a * b ∣_N p`, giving `a * b ≤ p`,
  -- and strict inequality follows because `a * b` has prime support ⊆ `{q₁, q₂}`!
  intro p hp hp1 hp2
  have hva_p := hfa p hp.two_le
  have hvb_p := hfb p hp.two_le
  have hle_ab_p : ∀ j : I, freeVal e j (freeAtom e ia * freeAtom e ib) ≤
      freeVal e j ⟨(p : ℝ), mem_nat_of_plus1 h1 hplus1 p hp.pos⟩ := by
    intro j
    rw [freeVal_mul]
    by_cases hja : ia = j
    · subst hja; rw [freeVal_freeAtom_self, freeVal_freeAtom_ne e hiab.symm, add_zero]; exact hva_p
    · by_cases hjb : ib = j
      · subst hjb; rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_self, zero_add]; exact hvb_p
      · rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_ne e hjb]; omega
  have hquotN : (p : ℝ) / (a * b) ∈ N := by
    have h := div_mem_of_freeVal_le hge1 e hle_ab_p
    simpa [hia_val, hib_val] using h
  have hab_pos : 0 < a * b :=
    mul_pos (lt_of_lt_of_le zero_lt_one (hge1 a ha_atom.1))
      (lt_of_lt_of_le zero_lt_one (hge1 b hb_atom.1))
  have hab_le : a * b ≤ (p : ℝ) := (one_le_div hab_pos).mp (hge1 _ hquotN)
  refine lt_of_le_of_ne hab_le ?_
  intro heq
  have hN : q₁ ^ u * q₂ ^ w = p * (q₂ ^ v * q₁ ^ z) := by
    have h1' : (0 : ℝ) < ((q₂ ^ v : ℕ) : ℝ) := by exact_mod_cast pow_pos hq₂.pos v
    have h2' : (0 : ℝ) < ((q₁ ^ z : ℕ) : ℝ) := by exact_mod_cast pow_pos hq₁.pos z
    have hR : ((q₁ ^ u : ℕ) : ℝ) * ((q₂ ^ w : ℕ) : ℝ) =
        (p : ℝ) * (((q₂ ^ v : ℕ) : ℝ) * ((q₁ ^ z : ℕ) : ℝ)) := by
      have heq' : ((q₁ ^ u : ℕ) : ℝ) / ((q₂ ^ v : ℕ) : ℝ) *
          (((q₂ ^ w : ℕ) : ℝ) / ((q₁ ^ z : ℕ) : ℝ)) = (p : ℝ) := heq
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h1'.ne' h2'.ne')] at heq'
      exact heq'
    exact_mod_cast hR
  have hp_dvd : p ∣ q₁ ^ u * q₂ ^ w := ⟨q₂ ^ v * q₁ ^ z, by linarith⟩
  rcases hp.dvd_mul.mp hp_dvd with hd1 | hd2
  · exact hp1 ((hq₁.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd1)).symm
  · exact hp2 ((hq₂.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd2)).symm

/-! ### 2. Generic Unimodular 2-Prime Cone Engine (Zero-Branch Propagation) -/

/-- Reusable valuation engine for any unimodular 2-prime cone `⟨a, b⟩` with
    `a = q₁^u / q₂^v`, `b = q₂^w / q₁^z`, `u * w = v * z + 1`:
    packages `X, Y : ℕ → ℕ` (the `a`- and `b`-valuations), additivity,
    base values, geometric prime ceilings, forced-valuation rules, and `+1`-shifts. -/
private theorem unimodular_cone_engine (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    {q₁ q₂ u v w z : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hqne : q₁ ≠ q₂)
    (_hu : 1 ≤ u) (_hv : 1 ≤ v) (_hw : 1 ≤ w) (_hz : 1 ≤ z)
    (hunim : u * w = v * z + 1)
    (ha_atom : IsAtomIn N ((q₁ ^ u : ℕ) / (q₂ ^ v : ℕ) : ℝ))
    (hb_atom : IsAtomIn N ((q₂ ^ w : ℕ) / (q₁ ^ z : ℕ) : ℝ)) :
    let a : ℝ := (q₁ ^ u : ℕ) / (q₂ ^ v : ℕ)
    let b : ℝ := (q₂ ^ w : ℕ) / (q₁ ^ z : ℕ)
    ∃ X Y : ℕ → ℕ,
      (∀ {m n : ℕ} [NeZero m] [NeZero n], X (m * n) = X m + X n) ∧
      (∀ {m n : ℕ} [NeZero m] [NeZero n], Y (m * n) = Y m + Y n) ∧
      (∀ {m : ℕ} (k : ℕ) [NeZero m], X (m ^ k) = k * X m) ∧
      (∀ {m : ℕ} (k : ℕ) [NeZero m], Y (m ^ k) = k * Y m) ∧
      X q₁ = w ∧ Y q₁ = v ∧ X q₂ = z ∧ Y q₂ = u ∧
      (∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → a ^ X p * b ^ Y p < (p : ℝ)) ∧
      (∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → ∀ k : ℕ, (p : ℝ) ≤ a ^ (k + 1) → X p ≤ k) ∧
      (∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → ∀ k : ℕ, (p : ℝ) ≤ b ^ (k + 1) → Y p ≤ k) ∧
      (∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → ∀ (k : ℕ) {ylo : ℕ},
        ylo ≤ Y p → (p : ℝ) ≤ a ^ (k + 1) * b ^ ylo → X p ≤ k) ∧
      (∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → ∀ (k : ℕ) {xlo : ℕ},
        xlo ≤ X p → (p : ℝ) ≤ a ^ xlo * b ^ (k + 1) → Y p ≤ k) ∧
      (∀ i j c d rq sq n : ℕ, 0 < c → 0 < d →
        (c : ℝ) * ((q₁ : ℝ) ^ rq * (q₂ : ℝ) ^ sq) +
          (d : ℝ) * (((q₁ : ℝ) ^ rq * (q₂ : ℝ) ^ sq) * (a ^ i * b ^ j)) = (n : ℝ) →
        0 < n → rq * w + sq * z ≤ X n ∧ rq * v + sq * u ≤ Y n) ∧
      (∀ A rD sD C : ℕ, 0 < A → A + q₁ ^ rD * q₂ ^ sD = C →
        rD * w + sD * z ≤ X A → rD * v + sD * u ≤ Y A →
        rD * w + sD * z ≤ X C ∧ rD * v + sD * u ≤ Y C) := by
  dsimp only
  let a : ℝ := (q₁ ^ u : ℕ) / (q₂ ^ v : ℕ)
  let b : ℝ := (q₂ ^ w : ℕ) / (q₁ ^ z : ℕ)
  obtain ⟨ia, hia⟩ := exists_idx_of_isAtom e ha_atom
  obtain ⟨ib, hib⟩ := exists_idx_of_isAtom e hb_atom
  have hia_val : (freeAtom e ia).val = a := congr_arg Subtype.val hia
  have hib_val : (freeAtom e ib).val = b := congr_arg Subtype.val hib
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  have ha_ge1 : 1 ≤ a := hge1 a ha_atom.1
  have hb_ge1 : 1 ≤ b := hge1 b hb_atom.1
  have hq1_eq : (q₁ : ℝ) = a ^ w * b ^ v := by
    dsimp [a, b]; push_cast
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hne1 : (q₁ : ℝ) ^ (z * v) ≠ 0 := pow_ne_zero _ hq1_pos.ne'
    have hne2 : (q₂ : ℝ) ^ (v * w) ≠ 0 := pow_ne_zero _ hq2_pos.ne'
    have hcomm : w * v = v * w := mul_comm w v
    have hpow1 : (q₁ : ℝ) ^ (u * w) = (q₁ : ℝ) * (q₁ : ℝ) ^ (z * v) := by
      rw [hunim, mul_comm z v, pow_succ']
    rw [hcomm, hpow1]; field_simp [hne1, hne2]
  have hq2_eq : (q₂ : ℝ) = a ^ z * b ^ u := by
    dsimp [a, b]; push_cast
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hne1 : (q₁ : ℝ) ^ (u * z) ≠ 0 := pow_ne_zero _ hq1_pos.ne'
    have hne2 : (q₂ : ℝ) ^ (v * z) ≠ 0 := pow_ne_zero _ hq2_pos.ne'
    have hcomm : z * u = u * z := mul_comm z u
    have hpow2 : (q₂ : ℝ) ^ (w * u) = (q₂ : ℝ) * (q₂ : ℝ) ^ (v * z) := by
      rw [mul_comm w u, hunim, pow_succ']
    rw [hcomm, hpow2]; field_simp [hne1, hne2]
  have hiab : ia ≠ ib := by
    intro heq
    have hab : a = b := hia_val.symm.trans ((congr_arg (fun j => (freeAtom e j).val) heq).trans hib_val)
    have hcross : q₁ ^ (u + z) = q₂ ^ (v + w) := by
      have h1' : (0 : ℝ) < ((q₂ ^ v : ℕ) : ℝ) := by exact_mod_cast pow_pos hq₂.pos v
      have h2' : (0 : ℝ) < ((q₁ ^ z : ℕ) : ℝ) := by exact_mod_cast pow_pos hq₁.pos z
      have hab' : ((q₁ ^ u : ℕ) : ℝ) / ((q₂ ^ v : ℕ) : ℝ) =
          ((q₂ ^ w : ℕ) : ℝ) / ((q₁ ^ z : ℕ) : ℝ) := hab
      rw [div_eq_div_iff h1'.ne' h2'.ne'] at hab'
      have hN : q₁ ^ u * q₁ ^ z = q₂ ^ w * q₂ ^ v := by exact_mod_cast hab'
      rw [← pow_add, ← pow_add, add_comm w v] at hN; exact hN
    exact hqne ((hq₂.dvd_iff_eq hq₁.ne_one).mp
      (hq₁.dvd_of_dvd_pow (hcross ▸ dvd_pow_self q₁ (by omega)))).symm
  let M := realSubmonoid N h1 hmul
  let X : ℕ → ℕ := fun n => if h : 0 < n then freeVal e ia ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n h⟩ else 0
  let Y : ℕ → ℕ := fun n => if h : 0 < n then freeVal e ib ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n h⟩ else 0
  have hX_def : ∀ (n : ℕ) (hn : 0 < n), X n = freeVal e ia ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n hn⟩ :=
    fun n hn => by simp [X, hn]
  have hY_def : ∀ (n : ℕ) (hn : 0 < n), Y n = freeVal e ib ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n hn⟩ :=
    fun n hn => by simp [Y, hn]
  have hX_mul : ∀ {m n : ℕ} [NeZero m] [NeZero n], X (m * n) = X m + X n := by
    intro m n hm hn
    have hm' : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn' : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [hX_def (m * n) (Nat.mul_pos hm' hn'), hX_def m hm', hX_def n hn', ← freeVal_mul]
    congr 1; apply Subtype.ext; simp
  have hY_mul : ∀ {m n : ℕ} [NeZero m] [NeZero n], Y (m * n) = Y m + Y n := by
    intro m n hm hn
    have hm' : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn' : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [hY_def (m * n) (Nat.mul_pos hm' hn'), hY_def m hm', hY_def n hn', ← freeVal_mul]
    congr 1; apply Subtype.ext; simp
  have hX_pow : ∀ {m : ℕ} (k : ℕ) [NeZero m], X (m ^ k) = k * X m := by
    intro m k hm
    induction k with
    | zero =>
      rw [pow_zero, zero_mul, hX_def 1 one_pos]
      have : (⟨((1 : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 1 one_pos⟩ : M) = 1 := by
        apply Subtype.ext; simp
      rw [this, freeVal_one]
    | succ k ih => rw [pow_succ, hX_mul, ih, Nat.succ_mul]
  have hY_pow : ∀ {m : ℕ} (k : ℕ) [NeZero m], Y (m ^ k) = k * Y m := by
    intro m k hm
    induction k with
    | zero =>
      rw [pow_zero, zero_mul, hY_def 1 one_pos]
      have : (⟨((1 : ℕ) : ℝ), mem_nat_of_plus1 h1 hplus1 1 one_pos⟩ : M) = 1 := by
        apply Subtype.ext; simp
      rw [this, freeVal_one]
    | succ k ih => rw [pow_succ, hY_mul, ih, Nat.succ_mul]
  have hq1_M : (⟨(q₁ : ℝ), mem_nat_of_plus1 h1 hplus1 q₁ hq₁.pos⟩ : M) =
      freeAtom e ia ^ w * freeAtom e ib ^ v := by
    apply Subtype.ext
    change (q₁ : ℝ) = (freeAtom e ia).val ^ w * (freeAtom e ib).val ^ v
    rw [hia_val, hib_val, hq1_eq]
  have hq2_M : (⟨(q₂ : ℝ), mem_nat_of_plus1 h1 hplus1 q₂ hq₂.pos⟩ : M) =
      freeAtom e ia ^ z * freeAtom e ib ^ u := by
    apply Subtype.ext
    change (q₂ : ℝ) = (freeAtom e ia).val ^ z * (freeAtom e ib).val ^ u
    rw [hia_val, hib_val, hq2_eq]
  have hXq1 : X q₁ = w := by
    rw [hX_def q₁ hq₁.pos, hq1_M, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_self, freeVal_freeAtom_ne e hiab.symm]; ring
  have hYq1 : Y q₁ = v := by
    rw [hY_def q₁ hq₁.pos, hq1_M, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_ne e hiab, freeVal_freeAtom_self]; ring
  have hXq2 : X q₂ = z := by
    rw [hX_def q₂ hq₂.pos, hq2_M, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_self, freeVal_freeAtom_ne e hiab.symm]; ring
  have hYq2 : Y q₂ = u := by
    rw [hY_def q₂ hq₂.pos, hq2_M, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_ne e hiab, freeVal_freeAtom_self]; ring
  have hgeom : ∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → a ^ X p * b ^ Y p < (p : ℝ) := by
    intro p hp hp1 hp2
    have hle : ∀ j : I, freeVal e j (freeAtom e ia ^ X p * freeAtom e ib ^ Y p) ≤
        freeVal e j ⟨(p : ℝ), mem_nat_of_plus1 h1 hplus1 p hp.pos⟩ := by
      intro j
      rw [freeVal_mul, freeVal_pow, freeVal_pow]
      by_cases hja : ia = j
      · subst hja; rw [freeVal_freeAtom_self, freeVal_freeAtom_ne e hiab.symm, mul_one, mul_zero, add_zero]
        exact le_of_eq (hX_def p hp.pos)
      · by_cases hjb : ib = j
        · subst hjb; rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_self, mul_zero, mul_one, zero_add]
          exact le_of_eq (hY_def p hp.pos)
        · rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_ne e hjb]; omega
    have hqN : (p : ℝ) / (a ^ X p * b ^ Y p) ∈ N := by
      simpa [hia_val, hib_val] using div_mem_of_freeVal_le hge1 e hle
    have hden_pos : 0 < a ^ X p * b ^ Y p := mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
    have hleR : a ^ X p * b ^ Y p ≤ (p : ℝ) := (one_le_div hden_pos).mp (hge1 _ hqN)
    refine lt_of_le_of_ne hleR ?_
    intro heq
    have hN : q₁ ^ (u * X p) * q₂ ^ (w * Y p) = p * (q₂ ^ (v * X p) * q₁ ^ (z * Y p)) := by
      have heq' : ((q₁ ^ u : ℕ) : ℝ) ^ X p / ((q₂ ^ v : ℕ) : ℝ) ^ X p *
          (((q₂ ^ w : ℕ) : ℝ) ^ Y p / ((q₁ ^ z : ℕ) : ℝ) ^ Y p) = (p : ℝ) := by
        simpa [a, b, div_pow] using heq
      have hd1 : (0 : ℝ) < ((q₂ ^ v : ℕ) : ℝ) ^ X p := pow_pos (by exact_mod_cast pow_pos hq₂.pos v) _
      have hd2 : (0 : ℝ) < ((q₁ ^ z : ℕ) : ℝ) ^ Y p := pow_pos (by exact_mod_cast pow_pos hq₁.pos z) _
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hd1.ne' hd2.ne')] at heq'
      have hN' : (q₁ ^ u) ^ X p * (q₂ ^ w) ^ Y p = p * ((q₂ ^ v) ^ X p * (q₁ ^ z) ^ Y p) := by
        exact_mod_cast heq'
      simpa [pow_mul] using hN'
    have hpd : p ∣ q₁ ^ (u * X p) * q₂ ^ (w * Y p) := ⟨q₂ ^ (v * X p) * q₁ ^ (z * Y p), by linarith⟩
    rcases hp.dvd_mul.mp hpd with hd1 | hd2
    · exact hp1 ((hq₁.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd1)).symm
    · exact hp2 ((hq₂.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd2)).symm
  have hgeom_xhi : ∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → ∀ k : ℕ, (p : ℝ) ≤ a ^ (k + 1) → X p ≤ k := by
    intro p hp hp1 hp2 k hge
    by_contra hgt; push Not at hgt
    have h1' : a ^ (k + 1) ≤ a ^ X p := pow_le_pow_right₀ ha_ge1 hgt
    have h2' : 1 ≤ b ^ Y p := one_le_pow₀ hb_ge1
    have h3' : a ^ X p ≤ a ^ X p * b ^ Y p := le_mul_of_one_le_right (pow_nonneg (by linarith) _) h2'
    linarith [hgeom p hp hp1 hp2]
  have hgeom_yhi : ∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → ∀ k : ℕ, (p : ℝ) ≤ b ^ (k + 1) → Y p ≤ k := by
    intro p hp hp1 hp2 k hge
    by_contra hgt; push Not at hgt
    have h1' : b ^ (k + 1) ≤ b ^ Y p := pow_le_pow_right₀ hb_ge1 hgt
    have h2' : 1 ≤ a ^ X p := one_le_pow₀ ha_ge1
    have h3' : b ^ Y p ≤ a ^ X p * b ^ Y p := le_mul_of_one_le_left (pow_nonneg (by linarith) _) h2'
    linarith [hgeom p hp hp1 hp2]
  have hgeom_xy_xhi : ∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → ∀ (k : ℕ) {ylo : ℕ},
      ylo ≤ Y p → (p : ℝ) ≤ a ^ (k + 1) * b ^ ylo → X p ≤ k := by
    intro p hp hp1 hp2 k ylo hy hge
    by_contra hgt; push Not at hgt
    have h1' : a ^ (k + 1) * b ^ ylo ≤ a ^ X p * b ^ Y p :=
      mul_le_mul (pow_le_pow_right₀ ha_ge1 hgt) (pow_le_pow_right₀ hb_ge1 hy)
        (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    linarith [hgeom p hp hp1 hp2]
  have hgeom_xy_yhi : ∀ p : ℕ, Nat.Prime p → p ≠ q₁ → p ≠ q₂ → ∀ (k : ℕ) {xlo : ℕ},
      xlo ≤ X p → (p : ℝ) ≤ a ^ xlo * b ^ (k + 1) → Y p ≤ k := by
    intro p hp hp1 hp2 k xlo hx hge
    by_contra hgt; push Not at hgt
    have h1' : a ^ xlo * b ^ (k + 1) ≤ a ^ X p * b ^ Y p :=
      mul_le_mul (pow_le_pow_right₀ ha_ge1 hx) (pow_le_pow_right₀ hb_ge1 hgt)
        (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    linarith [hgeom p hp hp1 hp2]
  have hpow_mem : ∀ {x : ℝ}, x ∈ N → ∀ k : ℕ, x ^ k ∈ N := by
    intro x hx k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ hx
  have hforced : ∀ i j c d rq sq n : ℕ, 0 < c → 0 < d →
      (c : ℝ) * ((q₁ : ℝ) ^ rq * (q₂ : ℝ) ^ sq) +
        (d : ℝ) * (((q₁ : ℝ) ^ rq * (q₂ : ℝ) ^ sq) * (a ^ i * b ^ j)) = (n : ℝ) →
      0 < n → rq * w + sq * z ≤ X n ∧ rq * v + sq * u ≤ Y n := by
    intro i j c d rq sq n hc hd heq hn
    have habN : a ^ i * b ^ j ∈ N := hmul _ (hpow_mem ha_atom.1 i) _ (hpow_mem hb_atom.1 j)
    have hlinN : (c : ℝ) + (d : ℝ) * (a ^ i * b ^ j) ∈ N := lin_comb_mem h1 hmul hplus1 hc hd habN
    let D : ℕ := q₁ ^ rq * q₂ ^ sq
    have hD_pos : 0 < D := Nat.mul_pos (pow_pos hq₁.pos rq) (pow_pos hq₂.pos sq)
    have hM : (⟨(D : ℝ), mem_nat_of_plus1 h1 hplus1 D hD_pos⟩ : M) * ⟨_, hlinN⟩ =
        ⟨(n : ℝ), mem_nat_of_plus1 h1 hplus1 n hn⟩ := by
      apply Subtype.ext
      change (D : ℝ) * ((c : ℝ) + (d : ℝ) * (a ^ i * b ^ j)) = (n : ℝ)
      have hDR : (D : ℝ) = (q₁ : ℝ) ^ rq * (q₂ : ℝ) ^ sq := by dsimp [D]; push_cast; rfl
      rw [hDR]; linarith
    have hXD : X D = rq * w + sq * z := by
      have : NeZero q₁ := ⟨hq₁.ne_zero⟩
      have : NeZero q₂ := ⟨hq₂.ne_zero⟩
      dsimp [D]
      rw [hX_mul, hX_pow rq, hX_pow sq, hXq1, hXq2]
    have hYD : Y D = rq * v + sq * u := by
      have : NeZero q₁ := ⟨hq₁.ne_zero⟩
      have : NeZero q₂ := ⟨hq₂.ne_zero⟩
      dsimp [D]
      rw [hY_mul, hY_pow rq, hY_pow sq, hYq1, hYq2]
    have hva := congr_arg (freeVal e ia) hM
    have hvb := congr_arg (freeVal e ib) hM
    rw [freeVal_mul] at hva hvb
    rw [hX_def n hn, hY_def n hn, ← hva, ← hvb, ← hX_def D hD_pos, ← hY_def D hD_pos, hXD, hYD]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  have hshift : ∀ A rD sD C : ℕ, 0 < A → A + q₁ ^ rD * q₂ ^ sD = C →
      rD * w + sD * z ≤ X A → rD * v + sD * u ≤ Y A →
      rD * w + sD * z ≤ X C ∧ rD * v + sD * u ≤ Y C := by
    intro A rD sD C hA hsum hXA hYA
    let D : ℕ := q₁ ^ rD * q₂ ^ sD
    have hD_pos : 0 < D := Nat.mul_pos (pow_pos hq₁.pos rD) (pow_pos hq₂.pos sD)
    have hC_pos : 0 < C := by omega
    have hDM : (⟨(D : ℝ), mem_nat_of_plus1 h1 hplus1 D hD_pos⟩ : M) =
        freeAtom e ia ^ (rD * w + sD * z) * freeAtom e ib ^ (rD * v + sD * u) := by
      have h1' : (⟨(D : ℝ), mem_nat_of_plus1 h1 hplus1 D hD_pos⟩ : M) =
          (⟨(q₁ : ℝ), mem_nat_of_plus1 h1 hplus1 q₁ hq₁.pos⟩ : M) ^ rD *
          (⟨(q₂ : ℝ), mem_nat_of_plus1 h1 hplus1 q₂ hq₂.pos⟩ : M) ^ sD := by
        apply Subtype.ext; dsimp [D]; push_cast; rfl
      rw [h1', hq1_M, hq2_M, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, mul_comm w rD, mul_comm z sD,
        mul_comm v rD, mul_comm u sD]
    have hle_DA : ∀ j : I, freeVal e j ⟨(D : ℝ), mem_nat_of_plus1 h1 hplus1 D hD_pos⟩ ≤
        freeVal e j ⟨(A : ℝ), mem_nat_of_plus1 h1 hplus1 A hA⟩ := by
      intro j
      rw [hDM, freeVal_mul, freeVal_pow, freeVal_pow]
      by_cases hja : ia = j
      · subst hja; rw [freeVal_freeAtom_self, freeVal_freeAtom_ne e hiab.symm, mul_one, mul_zero, add_zero]
        rwa [← hX_def A hA]
      · by_cases hjb : ib = j
        · subst hjb; rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_self, mul_zero, mul_one, zero_add]
          rwa [← hY_def A hA]
        · rw [freeVal_freeAtom_ne e hja, freeVal_freeAtom_ne e hjb]; omega
    have hAD_mem : (A : ℝ) / (D : ℝ) ∈ N := div_mem_of_freeVal_le hge1 e hle_DA
    have hAD1_mem : (A : ℝ) / (D : ℝ) + 1 ∈ N := hplus1 _ hAD_mem
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hM : (⟨(D : ℝ), mem_nat_of_plus1 h1 hplus1 D hD_pos⟩ : M) * ⟨_, hAD1_mem⟩ =
        ⟨(C : ℝ), mem_nat_of_plus1 h1 hplus1 C hC_pos⟩ := by
      apply Subtype.ext
      change (D : ℝ) * ((A : ℝ) / (D : ℝ) + 1) = (C : ℝ)
      have hsumR : (A : ℝ) + (D : ℝ) = (C : ℝ) := by exact_mod_cast hsum
      field_simp [hD_posR.ne']; linarith
    have hva := congr_arg (freeVal e ia) hM
    have hvb := congr_arg (freeVal e ib) hM
    rw [freeVal_mul, hDM, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_self, freeVal_freeAtom_ne e hiab.symm] at hva
    rw [freeVal_mul, hDM, freeVal_mul, freeVal_pow, freeVal_pow,
      freeVal_freeAtom_ne e hiab, freeVal_freeAtom_self] at hvb
    rw [hX_def C hC_pos, hY_def C hC_pos, ← hva, ← hvb]
    exact ⟨by omega, by omega⟩
  exact ⟨X, Y, hX_mul, hY_mul, hX_pow, hY_pow, hXq1, hYq1, hXq2, hYq2,
    hgeom, hgeom_xhi, hgeom_yhi, hgeom_xy_xhi, hgeom_xy_yhi, hforced, hshift⟩

/-! ### 3. Elimination of the 8 New Non-Barrier Propagation Cones -/

-- 4 instant 1-line cones: `<8/7, 7/4>`, `<8/7, 49/32>`, `<8/7, 343/256>`, `<9/7, 343/243>`

private theorem cone_87_74_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ha : IsAtomIn N ((8 : ℝ) / 7)) (hb : IsAtomIn N ((7 : ℝ) / 4)) : False := by
  obtain ⟨_, Y, _, hY_mul, _, hY_pow, _, hYq1, _, _, _, _, hgeom_yhi, _, _, hforced, _⟩ :=
    unimodular_cone_engine N h1 hge1 hmul hplus1 e (q₁ := 2) (q₂ := 7) (u := 3) (v := 1) (w := 1) (z := 2)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb)
  have hY3_le : Y 3 ≤ 1 := hgeom_yhi 3 (by decide) (by omega) (by omega) 1 (by norm_num)
  have hf := (hforced 2 0 2 1 0 2 162 (by omega) (by omega) (by norm_num) (by norm_num)).2
  have heq : Y 162 = Y 2 + 4 * Y 3 := by
    rw [show (162 : ℕ) = 2 * 3 ^ 4 by norm_num]
    simp only [hY_mul, hY_pow]
  omega

private theorem cone_87_4932_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ha : IsAtomIn N ((8 : ℝ) / 7)) (hb : IsAtomIn N ((49 : ℝ) / 32)) : False := by
  obtain ⟨X, Y, _, _, hX_pow, hY_pow, _, _, _, _, hgeom, _, _, _, _, hforced, _⟩ :=
    unimodular_cone_engine N h1 hge1 hmul hplus1 e (q₁ := 2) (q₂ := 7) (u := 3) (v := 1) (w := 2) (z := 5)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb)
  have hf := hforced 0 1 1 1 5 0 81 (by omega) (by omega) (by norm_num) (by norm_num)
  have hX81 : X 81 = 4 * X 3 := by rw [show (81 : ℕ) = 3 ^ 4 by norm_num]; exact hX_pow 4
  have hY81 : Y 81 = 4 * Y 3 := by rw [show (81 : ℕ) = 3 ^ 4 by norm_num]; exact hY_pow 4
  have hX3 : 3 ≤ X 3 := by omega
  have hY3 : 2 ≤ Y 3 := by omega
  have hg := hgeom 3 (by decide) (by omega) (by omega)
  have h1' : ((8 : ℝ) / 7) ^ 3 * ((49 : ℝ) / 32) ^ 2 ≤ ((8 : ℝ) / 7) ^ X 3 * ((49 : ℝ) / 32) ^ Y 3 :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hX3) (pow_le_pow_right₀ (by norm_num) hY3)
      (by positivity) (by positivity)
  norm_num at hg h1'; linarith

private theorem cone_87_343256_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ha : IsAtomIn N ((8 : ℝ) / 7)) (hb : IsAtomIn N ((343 : ℝ) / 256)) : False := by
  obtain ⟨X, Y, hX_mul, hY_mul, hX_pow, hY_pow, hXq1, hYq1, _, _, hgeom, _, _, _, _, hforced, _⟩ :=
    unimodular_cone_engine N h1 hge1 hmul hplus1 e (q₁ := 2) (q₂ := 7) (u := 3) (v := 1) (w := 3) (z := 8)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb)
  have hf := hforced 2 0 2 1 0 2 162 (by omega) (by omega) (by norm_num) (by norm_num)
  have hX162 : X 162 = X 2 + 4 * X 3 := by
    rw [show (162 : ℕ) = 2 * 3 ^ 4 by norm_num]; simp only [hX_mul, hX_pow]
  have hY162 : Y 162 = Y 2 + 4 * Y 3 := by
    rw [show (162 : ℕ) = 2 * 3 ^ 4 by norm_num]; simp only [hY_mul, hY_pow]
  have hX3 : 4 ≤ X 3 := by omega
  have hY3 : 2 ≤ Y 3 := by omega
  have hg := hgeom 3 (by decide) (by omega) (by omega)
  have h1' : ((8 : ℝ) / 7) ^ 4 * ((343 : ℝ) / 256) ^ 2 ≤ ((8 : ℝ) / 7) ^ X 3 * ((343 : ℝ) / 256) ^ Y 3 :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hX3) (pow_le_pow_right₀ (by norm_num) hY3)
      (by positivity) (by positivity)
  norm_num at hg h1'; linarith

private theorem cone_97_343243_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ha : IsAtomIn N ((9 : ℝ) / 7)) (hb : IsAtomIn N ((343 : ℝ) / 243)) : False := by
  obtain ⟨X, Y, _, _, hX_pow, hY_pow, _, _, _, _, hgeom, _, _, _, _, hforced, _⟩ :=
    unimodular_cone_engine N h1 hge1 hmul hplus1 e (q₁ := 3) (q₂ := 7) (u := 2) (v := 1) (w := 3) (z := 5)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb)
  have hf := hforced 1 0 1 1 0 1 16 (by omega) (by omega) (by norm_num) (by norm_num)
  have hX16 : X 16 = 4 * X 2 := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num]; exact hX_pow 4
  have hY16 : Y 16 = 4 * Y 2 := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num]; exact hY_pow 4
  have hX2 : 2 ≤ X 2 := by omega
  have hY2 : 1 ≤ Y 2 := by omega
  have hg := hgeom 2 (by decide) (by omega) (by omega)
  have h1' : ((9 : ℝ) / 7) ^ 2 * ((343 : ℝ) / 243) ^ 1 ≤ ((9 : ℝ) / 7) ^ X 2 * ((343 : ℝ) / 243) ^ Y 2 :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hX2) (pow_le_pow_right₀ (by norm_num) hY2)
      (by positivity) (by positivity)
  norm_num at hg h1'; linarith

-- 4 zero-branch propagation cones: `<5/4, 8/5>`, `<5/4, 32/25>`, `<27/25, 5/3>`, `<16/11, 11/8>`

private theorem cone_54_85_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ha : IsAtomIn N ((5 : ℝ) / 4)) (hb : IsAtomIn N ((8 : ℝ) / 5)) : False := by
  obtain ⟨X, Y, hX_mul, hY_mul, hX_pow, hY_pow, hXq1, hYq1, hXq2, hYq2,
      _, _, _, _, hgeom_xy_yhi, hforced, hshift⟩ :=
    unimodular_cone_engine N h1 hge1 hmul hplus1 e (q₁ := 5) (q₂ := 2) (u := 1) (v := 2) (w := 3) (z := 1)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb)
  have h_xlo_5_3 : 3 ≤ X 5 := le_of_eq hXq1.symm
  have h_ylo_5_2 : 2 ≤ Y 5 := le_of_eq hYq1.symm
  have h_xhi_2_1 : X 2 ≤ 1 := le_of_eq hXq2
  have h_xlo_3_1 : 1 ≤ X 3 := by
    have hf := (hforced 0 1 2 1 1 0 18 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 18 = X 2 + 2 * X 3 := by rw [show (18 : ℕ) = 2 * 3 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_yhi_3_1 : Y 3 ≤ 1 := hgeom_xy_yhi 3 (by decide) (by omega) (by omega) 1 h_xlo_3_1 (by norm_num)
  have h_ylo_7_3 : 3 ≤ Y 7 := by
    have hf := (hforced 3 0 1 1 0 6 189 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 189 = 3 * Y 3 + Y 7 := by rw [show (189 : ℕ) = 3 ^ 3 * 7 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_xhi_7_2 : X 7 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hXA : X 49 = 2 * X 7 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact hX_pow 2
    have hYA : Y 49 = 2 * Y 7 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact hY_pow 2
    have hC := (hshift 49 0 5 81 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 81 = 4 * Y 3 := by rw [show (81 : ℕ) = 3 ^ 4 by norm_num]; exact hY_pow 4
    omega
  have h_xlo_3_2 : 2 ≤ X 3 := by
    have hXA : X 125 = 3 * X 5 := by rw [show (125 : ℕ) = 5 ^ 3 by norm_num]; exact hX_pow 3
    have hYA : Y 125 = 3 * Y 5 := by rw [show (125 : ℕ) = 5 ^ 3 by norm_num]; exact hY_pow 3
    have hC := (hshift 125 0 6 189 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 189 = 3 * X 3 + X 7 := by rw [show (189 : ℕ) = 3 ^ 3 * 7 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_xlo_17_3 : 3 ≤ X 17 := by
    have hf := (hforced 0 2 18 2 2 0 578 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 578 = X 2 + 2 * X 17 := by rw [show (578 : ℕ) = 2 * 17 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_yhi_2_1 : Y 2 ≤ 1 := le_of_eq hYq2
  have h_ylo_3_1 : 1 ≤ Y 3 := by
    have hf := (hforced 0 1 2 1 1 0 18 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 18 = Y 2 + 2 * Y 3 := by rw [show (18 : ℕ) = 2 * 3 ^ 2 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_ylo_17_3 : 3 ≤ Y 17 := by
    have hXA : X 225 = 2 * X 3 + 2 * X 5 := by rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 225 = 2 * Y 3 + 2 * Y 5 := by rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 225 0 6 289 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 289 = 2 * Y 17 := by rw [show (289 : ℕ) = 17 ^ 2 by norm_num]; exact hY_pow 2
    omega
  have h_xlo_2_1 : 1 ≤ X 2 := le_of_eq hXq2.symm
  have h_ylo_2_1 : 1 ≤ Y 2 := le_of_eq hYq2.symm
  have h_xlo_23_3 : 3 ≤ X 23 := by
    have hf := (hforced 0 1 3 1 1 0 23 (by omega) (by omega) (by norm_num) (by norm_num)).1
    omega
  have h_xlo_7_2 : 2 ≤ X 7 := by
    have hf := (hforced 2 0 3 2 0 4 98 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 98 = X 2 + 2 * X 7 := by rw [show (98 : ℕ) = 2 * 7 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_ylo_7_2 : 2 ≤ Y 7 := by
    have hf := (hforced 2 0 3 2 0 4 98 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 98 = Y 2 + 2 * Y 7 := by rw [show (98 : ℕ) = 2 * 7 ^ 2 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_xlo_31_4 : 4 ≤ X 31 := by
    have hXA : X 833 = 2 * X 7 + X 17 := by rw [show (833 : ℕ) = 7 ^ 2 * 17 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 833 = 2 * Y 7 + Y 17 := by rw [show (833 : ℕ) = 7 ^ 2 * 17 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 833 0 7 961 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 961 = 2 * X 31 := by rw [show (961 : ℕ) = 31 ^ 2 by norm_num]; exact hX_pow 2
    omega
  have h_ylo_23_3 : 3 ≤ Y 23 := by
    have hXA : X 15 = X 3 + X 5 := by rw [show (15 : ℕ) = 3 * 5 by norm_num]; exact hX_mul
    have hYA : Y 15 = Y 3 + Y 5 := by rw [show (15 : ℕ) = 3 * 5 by norm_num]; exact hY_mul
    have hC := (hshift 15 0 3 23 (by omega) (by norm_num) (by omega) (by omega)).2
    omega
  have h_ylo_31_4 : 4 ≤ Y 31 := by
    have hXA : X 833 = 2 * X 7 + X 17 := by rw [show (833 : ℕ) = 7 ^ 2 * 17 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 833 = 2 * Y 7 + Y 17 := by rw [show (833 : ℕ) = 7 ^ 2 * 17 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 833 0 7 961 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 961 = 2 * Y 31 := by rw [show (961 : ℕ) = 31 ^ 2 by norm_num]; exact hY_pow 2
    omega
  have h_ylo_29_4 : 4 ≤ Y 29 := by
    have hXA : X 1426 = X 2 + X 23 + X 31 := by rw [show (1426 : ℕ) = 2 * 23 * 31 by norm_num]; simp only [hX_mul]
    have hYA : Y 1426 = Y 2 + Y 23 + Y 31 := by rw [show (1426 : ℕ) = 2 * 23 * 31 by norm_num]; simp only [hY_mul]
    have hC := (hshift 1426 0 8 1682 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 1682 = Y 2 + 2 * Y 29 := by rw [show (1682 : ℕ) = 2 * 29 ^ 2 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_xhi_29_4 : X 29 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hXA : X 58 = X 2 + X 29 := by rw [show (58 : ℕ) = 2 * 29 by norm_num]; exact hX_mul
    have hYA : Y 58 = Y 2 + Y 29 := by rw [show (58 : ℕ) = 2 * 29 by norm_num]; exact hY_mul
    have hC := (hshift 58 1 3 98 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 98 = X 2 + 2 * X 7 := by rw [show (98 : ℕ) = 2 * 7 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have hXA : X 153 = 2 * X 3 + X 17 := by rw [show (153 : ℕ) = 3 ^ 2 * 17 by norm_num]; simp only [hX_mul, hX_pow]
  have hYA : Y 153 = 2 * Y 3 + Y 17 := by rw [show (153 : ℕ) = 3 ^ 2 * 17 by norm_num]; simp only [hY_mul, hY_pow]
  have hC := (hshift 153 2 1 203 (by omega) (by norm_num) (by omega) (by omega)).1
  have hXC : X 203 = X 7 + X 29 := by rw [show (203 : ℕ) = 7 * 29 by norm_num]; exact hX_mul
  omega

private theorem cone_54_3225_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ha : IsAtomIn N ((5 : ℝ) / 4)) (hb : IsAtomIn N ((32 : ℝ) / 25)) : False := by
  obtain ⟨X, Y, hX_mul, hY_mul, hX_pow, hY_pow, hXq1, hYq1, hXq2, hYq2,
      _, hgeom_xhi, _, hgeom_xy_xhi, hgeom_xy_yhi, hforced, hshift⟩ :=
    unimodular_cone_engine N h1 hge1 hmul hplus1 e (q₁ := 5) (q₂ := 2) (u := 1) (v := 2) (w := 5) (z := 2)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb)
  have h_xlo_2_2 : 2 ≤ X 2 := le_of_eq hXq2.symm
  have h_xhi_7_8 : X 7 ≤ 8 := hgeom_xhi 7 (by decide) (by omega) (by omega) 8 (by norm_num)
  have h_xlo_3_2 : 2 ≤ X 3 := by
    have hf := (hforced 3 0 1 1 0 6 189 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 189 = 3 * X 3 + X 7 := by rw [show (189 : ℕ) = 3 ^ 3 * 7 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_xlo_13_5 : 5 ≤ X 13 := by
    have hf := (hforced 1 1 1 1 1 0 13 (by omega) (by omega) (by norm_num) (by norm_num)).1
    omega
  have h_yhi_2_1 : Y 2 ≤ 1 := le_of_eq hYq2
  have h_yhi_5_2 : Y 5 ≤ 2 := le_of_eq hYq1
  have h_ylo_3_1 : 1 ≤ Y 3 := by
    have hf := (hforced 0 1 26 5 2 0 810 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 810 = Y 2 + 4 * Y 3 + Y 5 := by rw [show (810 : ℕ) = 2 * 3 ^ 4 * 5 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_ylo_13_2 : 2 ≤ Y 13 := by
    have hf := (hforced 0 1 2 9 2 0 338 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 338 = Y 2 + 2 * Y 13 := by rw [show (338 : ℕ) = 2 * 13 ^ 2 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_xlo_7_4 : 4 ≤ X 7 := by
    have hXA : X 39 = X 3 + X 13 := by rw [show (39 : ℕ) = 3 * 13 by norm_num]; exact hX_mul
    have hYA : Y 39 = Y 3 + Y 13 := by rw [show (39 : ℕ) = 3 * 13 by norm_num]; exact hY_mul
    have hC := (hshift 39 1 1 49 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 49 = 2 * X 7 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact hX_pow 2
    omega
  have h_ylo_2_1 : 1 ≤ Y 2 := le_of_eq hYq2.symm
  have h_ylo_7_2 : 2 ≤ Y 7 := by
    have hf := (hforced 4 1 3 1 0 3 49 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 49 = 2 * Y 7 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact hY_pow 2
    omega
  have h_xlo_3_3 : 3 ≤ X 3 := by
    have hXA : X 56 = 3 * X 2 + X 7 := by rw [show (56 : ℕ) = 2 ^ 3 * 7 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 56 = 3 * Y 2 + Y 7 := by rw [show (56 : ℕ) = 2 ^ 3 * 7 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 56 2 0 81 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 81 = 4 * X 3 := by rw [show (81 : ℕ) = 3 ^ 4 by norm_num]; exact hX_pow 4
    omega
  have h_xlo_11_5 : 5 ≤ X 11 := by
    have hf := (hforced 0 1 1 3 2 0 121 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 121 = 2 * X 11 := by rw [show (121 : ℕ) = 11 ^ 2 by norm_num]; exact hX_pow 2
    omega
  have h_yhi_3_1 : Y 3 ≤ 1 := hgeom_xy_yhi 3 (by decide) (by omega) (by omega) 1 h_xlo_3_3 (by norm_num)
  have h_ylo_11_3 : 3 ≤ Y 11 := by
    have hf := (hforced 0 2 1 2 4 0 2673 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 2673 = 5 * Y 3 + Y 11 := by rw [show (2673 : ℕ) = 3 ^ 5 * 11 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_ylo_7_3 : 3 ≤ Y 7 := by
    have hf := (hforced 3 0 1 1 0 6 189 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 189 = 3 * Y 3 + Y 7 := by rw [show (189 : ℕ) = 3 ^ 3 * 7 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_xhi_7_4 : X 7 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hXA : X 49 = 2 * X 7 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact hX_pow 2
    have hYA : Y 49 = 2 * Y 7 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact hY_pow 2
    have hC := (hshift 49 0 5 81 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 81 = 4 * Y 3 := by rw [show (81 : ℕ) = 3 ^ 4 by norm_num]; exact hY_pow 4
    omega
  have h_xlo_13_6 : 6 ≤ X 13 := by
    have hXA : X 66 = X 2 + X 3 + X 11 := by rw [show (66 : ℕ) = 2 * 3 * 11 by norm_num]; simp only [hX_mul]
    have hYA : Y 66 = Y 2 + Y 3 + Y 11 := by rw [show (66 : ℕ) = 2 * 3 * 11 by norm_num]; simp only [hY_mul]
    have hC := (hshift 66 2 0 91 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 91 = X 7 + X 13 := by rw [show (91 : ℕ) = 7 * 13 by norm_num]; exact hX_mul
    omega
  have h_ylo_13_3 : 3 ≤ Y 13 := by
    have hf := (hforced 6 1 7 1 0 7 1521 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 1521 = 2 * Y 3 + 2 * Y 13 := by rw [show (1521 : ℕ) = 3 ^ 2 * 13 ^ 2 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_xhi_2_2 : X 2 ≤ 2 := le_of_eq hXq2
  have h_xlo_11_6 : 6 ≤ X 11 := by
    have hXA : X 104 = 3 * X 2 + X 13 := by rw [show (104 : ℕ) = 2 ^ 3 * 13 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 104 = 3 * Y 2 + Y 13 := by rw [show (104 : ℕ) = 2 ^ 3 * 13 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 104 2 1 154 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 154 = X 2 + X 7 + X 11 := by rw [show (154 : ℕ) = 2 * 7 * 11 by norm_num]; simp only [hX_mul]
    omega
  have h_xhi_3_3 : X 3 ≤ 3 := hgeom_xy_xhi 3 (by decide) (by omega) (by omega) 3 h_ylo_3_1 (by norm_num)
  have h_xlo_19_7 : 7 ≤ X 19 := by
    have hf := (hforced 0 1 1 1 2 0 57 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 57 = X 3 + X 19 := by rw [show (57 : ℕ) = 3 * 19 by norm_num]; exact hX_mul
    omega
  have h_xlo_37_7 : 7 ≤ X 37 := by
    have hXA : X 108 = 2 * X 2 + 3 * X 3 := by rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 108 = 2 * Y 2 + 3 * Y 3 := by rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 108 1 3 148 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 148 = 2 * X 2 + X 37 := by rw [show (148 : ℕ) = 2 ^ 2 * 37 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_xlo_29_6 : 6 ≤ X 29 := by
    have hXA : X 42 = X 2 + X 3 + X 7 := by rw [show (42 : ℕ) = 2 * 3 * 7 by norm_num]; simp only [hX_mul]
    have hYA : Y 42 = Y 2 + Y 3 + Y 7 := by rw [show (42 : ℕ) = 2 * 3 * 7 by norm_num]; simp only [hY_mul]
    have hC := (hshift 42 0 4 58 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 58 = X 2 + X 29 := by rw [show (58 : ℕ) = 2 * 29 by norm_num]; exact hX_mul
    omega
  have h_ylo_29_3 : 3 ≤ Y 29 := by
    have hXA : X 42 = X 2 + X 3 + X 7 := by rw [show (42 : ℕ) = 2 * 3 * 7 by norm_num]; simp only [hX_mul]
    have hYA : Y 42 = Y 2 + Y 3 + Y 7 := by rw [show (42 : ℕ) = 2 * 3 * 7 by norm_num]; simp only [hY_mul]
    have hC := (hshift 42 0 4 58 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 58 = Y 2 + Y 29 := by rw [show (58 : ℕ) = 2 * 29 by norm_num]; exact hY_mul
    omega
  have h_ylo_37_3 : 3 ≤ Y 37 := by
    have hXA : X 58 = X 2 + X 29 := by rw [show (58 : ℕ) = 2 * 29 by norm_num]; exact hX_mul
    have hYA : Y 58 = Y 2 + Y 29 := by rw [show (58 : ℕ) = 2 * 29 by norm_num]; exact hY_mul
    have hC := (hshift 58 0 4 74 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 74 = Y 2 + Y 37 := by rw [show (74 : ℕ) = 2 * 37 by norm_num]; exact hY_mul
    omega
  have h_xlo_47_7 : 7 ≤ X 47 := by
    have hXA : X 148 = 2 * X 2 + X 37 := by rw [show (148 : ℕ) = 2 ^ 2 * 37 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 148 = 2 * Y 2 + Y 37 := by rw [show (148 : ℕ) = 2 ^ 2 * 37 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 148 1 3 188 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 188 = 2 * X 2 + X 47 := by rw [show (188 : ℕ) = 2 ^ 2 * 47 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_ylo_47_3 : 3 ≤ Y 47 := by
    have hXA : X 39 = X 3 + X 13 := by rw [show (39 : ℕ) = 3 * 13 by norm_num]; exact hX_mul
    have hYA : Y 39 = Y 3 + Y 13 := by rw [show (39 : ℕ) = 3 * 13 by norm_num]; exact hY_mul
    have hC := (hshift 39 0 3 47 (by omega) (by norm_num) (by omega) (by omega)).2
    omega
  have h_ylo_19_3 : 3 ≤ Y 19 := by
    have hXA : X 329 = X 7 + X 47 := by rw [show (329 : ℕ) = 7 * 47 by norm_num]; exact hX_mul
    have hYA : Y 329 = Y 7 + Y 47 := by rw [show (329 : ℕ) = 7 * 47 by norm_num]; exact hY_mul
    have hC := (hshift 329 0 5 361 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 361 = 2 * Y 19 := by rw [show (361 : ℕ) = 19 ^ 2 by norm_num]; exact hY_pow 2
    omega
  have h_xlo_17_7 : 7 ≤ X 17 := by
    have hXA : X 209 = X 11 + X 19 := by rw [show (209 : ℕ) = 11 * 19 by norm_num]; exact hX_mul
    have hYA : Y 209 = Y 11 + Y 19 := by rw [show (209 : ℕ) = 11 * 19 by norm_num]; exact hY_mul
    have hC := (hshift 209 1 4 289 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 289 = 2 * X 17 := by rw [show (289 : ℕ) = 17 ^ 2 by norm_num]; exact hX_pow 2
    omega
  have h_xlo_5_5 : 5 ≤ X 5 := le_of_eq hXq1.symm
  have h_ylo_5_2 : 2 ≤ Y 5 := le_of_eq hYq1.symm
  have h_ylo_17_3 : 3 ≤ Y 17 := by
    have hXA : X 225 = 2 * X 3 + 2 * X 5 := by rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 225 = 2 * Y 3 + 2 * Y 5 := by rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 225 0 6 289 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 289 = 2 * Y 17 := by rw [show (289 : ℕ) = 17 ^ 2 by norm_num]; exact hY_pow 2
    omega
  have h_xlo_43_9 : 9 ≤ X 43 := by
    have hXA : X 221 = X 13 + X 17 := by rw [show (221 : ℕ) = 13 * 17 by norm_num]; exact hX_mul
    have hYA : Y 221 = Y 13 + Y 17 := by rw [show (221 : ℕ) = 13 * 17 by norm_num]; exact hY_mul
    have hC := (hshift 221 1 4 301 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 301 = X 7 + X 43 := by rw [show (301 : ℕ) = 7 * 43 by norm_num]; exact hX_mul
    omega
  have h_ylo_19_4 : 4 ≤ Y 19 := by
    have hXA : X 385 = X 5 + X 7 + X 11 := by rw [show (385 : ℕ) = 5 * 7 * 11 by norm_num]; simp only [hX_mul]
    have hYA : Y 385 = Y 5 + Y 7 + Y 11 := by rw [show (385 : ℕ) = 5 * 7 * 11 by norm_num]; simp only [hY_mul]
    have hC := (hshift 385 0 7 513 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 513 = 3 * Y 3 + Y 19 := by rw [show (513 : ℕ) = 3 ^ 3 * 19 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_yhi_43_4 : Y 43 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hXA : X 430 = X 2 + X 5 + X 43 := by rw [show (430 : ℕ) = 2 * 5 * 43 by norm_num]; simp only [hX_mul]
    have hYA : Y 430 = Y 2 + Y 5 + Y 43 := by rw [show (430 : ℕ) = 2 * 5 * 43 by norm_num]; simp only [hY_mul]
    have hC := (hshift 430 0 8 686 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 686 = X 2 + 3 * X 7 := by rw [show (686 : ℕ) = 2 * 7 ^ 3 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_ylo_17_4 : 4 ≤ Y 17 := by
    have hXA : X 475 = 2 * X 5 + X 19 := by rw [show (475 : ℕ) = 5 ^ 2 * 19 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 475 = 2 * Y 5 + Y 19 := by rw [show (475 : ℕ) = 5 ^ 2 * 19 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 475 0 8 731 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 731 = Y 17 + Y 43 := by rw [show (731 : ℕ) = 17 * 43 by norm_num]; exact hY_mul
    omega
  have h_ylo_43_4 : 4 ≤ Y 43 := by
    have hXA : X 323 = X 17 + X 19 := by rw [show (323 : ℕ) = 17 * 19 by norm_num]; exact hX_mul
    have hYA : Y 323 = Y 17 + Y 19 := by rw [show (323 : ℕ) = 17 * 19 by norm_num]; exact hY_mul
    have hC := (hshift 323 0 6 387 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 387 = 2 * Y 3 + Y 43 := by rw [show (387 : ℕ) = 3 ^ 2 * 43 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_ylo_23_4 : 4 ≤ Y 23 := by
    have hXA : X 143 = X 11 + X 13 := by rw [show (143 : ℕ) = 11 * 13 by norm_num]; exact hX_mul
    have hYA : Y 143 = Y 11 + Y 13 := by rw [show (143 : ℕ) = 11 * 13 by norm_num]; exact hY_mul
    have hC := (hshift 143 0 6 207 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 207 = 2 * Y 3 + Y 23 := by rw [show (207 : ℕ) = 3 ^ 2 * 23 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_xhi_23_7 : X 23 ≤ 7 := by
    by_contra hgt; push Not at hgt
    have hXA : X 529 = 2 * X 23 := by rw [show (529 : ℕ) = 23 ^ 2 by norm_num]; exact hX_pow 2
    have hYA : Y 529 = 2 * Y 23 := by rw [show (529 : ℕ) = 23 ^ 2 by norm_num]; exact hY_pow 2
    have hC := (hshift 529 2 3 729 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 729 = 6 * Y 3 := by rw [show (729 : ℕ) = 3 ^ 6 by norm_num]; exact hY_pow 6
    omega
  have h_xhi_19_7 : X 19 ≤ 7 := by
    by_contra hgt; push Not at hgt
    have hXA : X 646 = X 2 + X 17 + X 19 := by rw [show (646 : ℕ) = 2 * 17 * 19 by norm_num]; simp only [hX_mul]
    have hYA : Y 646 = Y 2 + Y 17 + Y 19 := by rw [show (646 : ℕ) = 2 * 17 * 19 by norm_num]; simp only [hY_mul]
    have hC := (hshift 646 1 6 966 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 966 = X 2 + X 3 + X 7 + X 23 := by rw [show (966 : ℕ) = 2 * 3 * 7 * 23 by norm_num]; simp only [hX_mul]
    omega
  have hXA : X 731 = X 17 + X 43 := by rw [show (731 : ℕ) = 17 * 43 by norm_num]; exact hX_mul
  have hYA : Y 731 = Y 17 + Y 43 := by rw [show (731 : ℕ) = 17 * 43 by norm_num]; exact hY_mul
  have hC := (hshift 731 2 3 931 (by omega) (by norm_num) (by omega) (by omega)).1
  have hXC : X 931 = 2 * X 7 + X 19 := by rw [show (931 : ℕ) = 7 ^ 2 * 19 by norm_num]; simp only [hX_mul, hX_pow]
  omega

private theorem cone_2725_53_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ha : IsAtomIn N ((27 : ℝ) / 25)) (hb : IsAtomIn N ((5 : ℝ) / 3)) : False := by
  obtain ⟨X, Y, hX_mul, hY_mul, hX_pow, hY_pow, hXq1, hYq1, hXq2, _,
      _, _, hgeom_yhi, _, _, hforced, hshift⟩ :=
    unimodular_cone_engine N h1 hge1 hmul hplus1 e (q₁ := 3) (q₂ := 5) (u := 3) (v := 2) (w := 1) (z := 1)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb)
  have h_xlo_2_1 : 1 ≤ X 2 := by
    have hf := (hforced 0 1 1 1 1 0 8 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 8 = 3 * X 2 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact hX_pow 3
    omega
  have h_xhi_5_1 : X 5 ≤ 1 := le_of_eq hXq2
  have h_xlo_7_1 : 1 ≤ X 7 := by
    have hf := (hforced 0 2 5 8 2 0 245 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 245 = X 5 + 2 * X 7 := by rw [show (245 : ℕ) = 5 * 7 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_ylo_2_1 : 1 ≤ Y 2 := by
    have hf := (hforced 0 1 1 1 1 0 8 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 8 = 3 * Y 2 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact hY_pow 3
    omega
  have h_xlo_3_1 : 1 ≤ X 3 := le_of_eq hXq1.symm
  have h_xlo_11_2 : 2 ≤ X 11 := by
    have hf := (hforced 0 4 1 2 4 0 1331 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 1331 = 3 * X 11 := by rw [show (1331 : ℕ) = 11 ^ 3 by norm_num]; exact hX_pow 3
    omega
  have h_yhi_7_3 : Y 7 ≤ 3 := hgeom_yhi 7 (by decide) (by omega) (by omega) 3 (by norm_num)
  have h_ylo_11_3 : 3 ≤ Y 11 := by
    have hf := (hforced 1 0 2 1 0 2 77 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 77 = Y 7 + Y 11 := by rw [show (77 : ℕ) = 7 * 11 by norm_num]; exact hY_mul
    omega
  have h_xlo_23_2 : 2 ≤ X 23 := by
    have hXA : X 88 = 3 * X 2 + X 11 := by rw [show (88 : ℕ) = 2 ^ 3 * 11 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 88 = 3 * Y 2 + Y 11 := by rw [show (88 : ℕ) = 2 ^ 3 * 11 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 88 3 0 115 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 115 = X 5 + X 23 := by rw [show (115 : ℕ) = 5 * 23 by norm_num]; exact hX_mul
    omega
  have h_ylo_3_2 : 2 ≤ Y 3 := le_of_eq hYq1.symm
  have h_yhi_2_1 : Y 2 ≤ 1 := hgeom_yhi 2 (by decide) (by omega) (by omega) 1 (by norm_num)
  have h_ylo_23_5 : 5 ≤ Y 23 := by
    have hf := (hforced 2 1 1 1 0 3 368 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 368 = 4 * Y 2 + Y 23 := by rw [show (368 : ℕ) = 2 ^ 4 * 23 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_yhi_11_4 : Y 11 ≤ 4 := hgeom_yhi 11 (by decide) (by omega) (by omega) 4 (by norm_num)
  have h_ylo_7_3 : 3 ≤ Y 7 := by
    have hXA : X 414 = X 2 + 2 * X 3 + X 23 := by rw [show (414 : ℕ) = 2 * 3 ^ 2 * 23 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 414 = Y 2 + 2 * Y 3 + Y 23 := by rw [show (414 : ℕ) = 2 * 3 ^ 2 * 23 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 414 0 3 539 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 539 = 2 * Y 7 + Y 11 := by rw [show (539 : ℕ) = 7 ^ 2 * 11 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_xlo_37_2 : 2 ≤ X 37 := by
    have hXA : X 28 = 2 * X 2 + X 7 := by rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 28 = 2 * Y 2 + Y 7 := by rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 28 2 0 37 (by omega) (by norm_num) (by omega) (by omega)).1
    omega
  have h_xlo_29_2 : 2 ≤ X 29 := by
    have hf := (hforced 0 3 8 5 3 0 841 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 841 = 2 * X 29 := by rw [show (841 : ℕ) = 29 ^ 2 by norm_num]; exact hX_pow 2
    omega
  have h_yhi_29_5 : Y 29 ≤ 5 := by
    by_contra hgt; push Not at hgt
    have hXA : X 783 = 3 * X 3 + X 29 := by rw [show (783 : ℕ) = 3 ^ 3 * 29 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 783 = 3 * Y 3 + Y 29 := by rw [show (783 : ℕ) = 3 ^ 3 * 29 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 783 0 4 1408 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 1408 = 7 * Y 2 + Y 11 := by rw [show (1408 : ℕ) = 2 ^ 7 * 11 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_yhi_37_5 : Y 37 ≤ 5 := by
    by_contra hgt; push Not at hgt
    have hXA : X 999 = 3 * X 3 + X 37 := by rw [show (999 : ℕ) = 3 ^ 3 * 37 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 999 = 3 * Y 3 + Y 37 := by rw [show (999 : ℕ) = 3 ^ 3 * 37 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 999 0 4 1624 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 1624 = 3 * Y 2 + Y 7 + Y 29 := by rw [show (1624 : ℕ) = 2 ^ 3 * 7 * 29 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_yhi_11_3 : Y 11 ≤ 3 := by
    by_contra hgt; push Not at hgt
    have hXA : X 1188 = 2 * X 2 + 3 * X 3 + X 11 := by rw [show (1188 : ℕ) = 2 ^ 2 * 3 ^ 3 * 11 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 1188 = 2 * Y 2 + 3 * Y 3 + Y 11 := by rw [show (1188 : ℕ) = 2 ^ 2 * 3 ^ 3 * 11 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 1188 0 4 1813 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 1813 = 2 * Y 7 + Y 37 := by rw [show (1813 : ℕ) = 7 ^ 2 * 37 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_xlo_47_2 : 2 ≤ X 47 := by
    have hXA : X 32 = 5 * X 2 := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num]; exact hX_pow 5
    have hYA : Y 32 = 5 * Y 2 := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num]; exact hY_pow 5
    have hC := (hshift 32 1 1 47 (by omega) (by norm_num) (by omega) (by omega)).1
    omega
  have h_yhi_47_5 : Y 47 ≤ 5 := by
    by_contra hgt; push Not at hgt
    have hXA : X 282 = X 2 + X 3 + X 47 := by rw [show (282 : ℕ) = 2 * 3 * 47 by norm_num]; simp only [hX_mul]
    have hYA : Y 282 = Y 2 + Y 3 + Y 47 := by rw [show (282 : ℕ) = 2 * 3 * 47 by norm_num]; simp only [hY_mul]
    have hC := (hshift 282 0 3 407 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 407 = Y 11 + Y 37 := by rw [show (407 : ℕ) = 11 * 37 by norm_num]; exact hY_mul
    omega
  have hXA : X 392 = 3 * X 2 + 2 * X 7 := by rw [show (392 : ℕ) = 2 ^ 3 * 7 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
  have hYA : Y 392 = 3 * Y 2 + 2 * Y 7 := by rw [show (392 : ℕ) = 2 ^ 3 * 7 ^ 2 by norm_num]; simp only [hY_mul, hY_pow]
  have hC := (hshift 392 0 3 517 (by omega) (by norm_num) (by omega) (by omega)).2
  have hYC : Y 517 = Y 11 + Y 47 := by rw [show (517 : ℕ) = 11 * 47 by norm_num]; exact hY_mul
  omega

private theorem cone_1611_118_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
    (ha : IsAtomIn N ((16 : ℝ) / 11)) (hb : IsAtomIn N ((11 : ℝ) / 8)) : False := by
  obtain ⟨X, Y, hX_mul, hY_mul, hX_pow, hY_pow, hXq1, hYq1, hXq2, hYq2,
      _, hgeom_xhi, _, hgeom_xy_xhi, _, hforced, hshift⟩ :=
    unimodular_cone_engine N h1 hge1 hmul hplus1 e (q₁ := 2) (q₂ := 11) (u := 4) (v := 1) (w := 1) (z := 3)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb)
  have h_xhi_3_2 : X 3 ≤ 2 := hgeom_xhi 3 (by decide) (by omega) (by omega) 2 (by norm_num)
  have h_xlo_5_1 : 1 ≤ X 5 := by
    have hf := (hforced 1 0 1 4 0 1 75 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 75 = X 3 + 2 * X 5 := by rw [show (75 : ℕ) = 3 * 5 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_xlo_7_2 : 2 ≤ X 7 := by
    have hf := (hforced 1 0 3 1 0 1 49 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 49 = 2 * X 7 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact hX_pow 2
    omega
  have h_ylo_5_2 : 2 ≤ Y 5 := by
    have hf := (hforced 1 0 7 3 0 1 125 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 125 = 3 * Y 5 := by rw [show (125 : ℕ) = 5 ^ 3 by norm_num]; exact hY_pow 3
    omega
  have h_ylo_7_2 : 2 ≤ Y 7 := by
    have hf := (hforced 1 0 3 1 0 1 49 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 49 = 2 * Y 7 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact hY_pow 2
    omega
  have h_xlo_17_3 : 3 ≤ X 17 := by
    have hXA : X 245 = X 5 + 2 * X 7 := by rw [show (245 : ℕ) = 5 * 7 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 245 = Y 5 + 2 * Y 7 := by rw [show (245 : ℕ) = 5 * 7 ^ 2 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 245 2 1 289 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 289 = 2 * X 17 := by rw [show (289 : ℕ) = 17 ^ 2 by norm_num]; exact hX_pow 2
    omega
  have h_ylo_3_2 : 2 ≤ Y 3 := by
    have hf := (hforced 1 0 1 1 0 1 27 (by omega) (by omega) (by norm_num) (by norm_num)).2
    have heq : Y 27 = 3 * Y 3 := by rw [show (27 : ℕ) = 3 ^ 3 by norm_num]; exact hY_pow 3
    omega
  have h_xhi_3_1 : X 3 ≤ 1 := hgeom_xy_xhi 3 (by decide) (by omega) (by omega) 1 h_ylo_3_2 (by norm_num)
  have h_xlo_23_4 : 4 ≤ X 23 := by
    have hf := (hforced 1 4 1 1 8 0 1587 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 1587 = X 3 + 2 * X 23 := by rw [show (1587 : ℕ) = 3 * 23 ^ 2 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_xlo_2_1 : 1 ≤ X 2 := le_of_eq hXq1.symm
  have h_xlo_3_1 : 1 ≤ X 3 := by
    have hf := (hforced 1 0 1 1 0 1 27 (by omega) (by omega) (by norm_num) (by norm_num)).1
    have heq : X 27 = 3 * X 3 := by rw [show (27 : ℕ) = 3 ^ 3 by norm_num]; exact hX_pow 3
    omega
  have h_ylo_2_1 : 1 ≤ Y 2 := le_of_eq hYq1.symm
  have h_xlo_11_3 : 3 ≤ X 11 := le_of_eq hXq2.symm
  have h_ylo_11_4 : 4 ≤ Y 11 := le_of_eq hYq2.symm
  have h_ylo_23_4 : 4 ≤ Y 23 := by
    have hXA : X 12 = 2 * X 2 + X 3 := by rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 12 = 2 * Y 2 + Y 3 := by rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 12 0 1 23 (by omega) (by norm_num) (by omega) (by omega)).2
    omega
  have h_yhi_2_1 : Y 2 ≤ 1 := le_of_eq hYq1
  have h_ylo_17_3 : 3 ≤ Y 17 := by
    have hC := (hshift 23 0 1 34 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 34 = Y 2 + Y 17 := by rw [show (34 : ℕ) = 2 * 17 by norm_num]; exact hY_mul
    omega
  have h_xhi_2_1 : X 2 ≤ 1 := le_of_eq hXq1
  have h_xhi_11_3 : X 11 ≤ 3 := le_of_eq hXq2
  have h_xlo_5_2 : 2 ≤ X 5 := by
    have hXA : X 374 = X 2 + X 11 + X 17 := by rw [show (374 : ℕ) = 2 * 11 * 17 by norm_num]; simp only [hX_mul]
    have hYA : Y 374 = Y 2 + Y 11 + Y 17 := by rw [show (374 : ℕ) = 2 * 11 * 17 by norm_num]; simp only [hY_mul]
    have hC := (hshift 374 4 1 550 (by omega) (by norm_num) (by omega) (by omega)).1
    have hXC : X 550 = X 2 + 2 * X 5 + X 11 := by rw [show (550 : ℕ) = 2 * 5 ^ 2 * 11 by norm_num]; simp only [hX_mul, hX_pow]
    omega
  have h_ylo_7_3 : 3 ≤ Y 7 := by
    have hXA : X 510 = X 2 + X 3 + X 5 + X 17 := by rw [show (510 : ℕ) = 2 * 3 * 5 * 17 by norm_num]; simp only [hX_mul]
    have hYA : Y 510 = Y 2 + Y 3 + Y 5 + Y 17 := by rw [show (510 : ℕ) = 2 * 3 * 5 * 17 by norm_num]; simp only [hY_mul]
    have hC := (hshift 510 4 1 686 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 686 = Y 2 + 3 * Y 7 := by rw [show (686 : ℕ) = 2 * 7 ^ 3 by norm_num]; simp only [hY_mul, hY_pow]
    omega
  have h_ylo_17_4 : 4 ≤ Y 17 := by
    have hXA : X 168 = 3 * X 2 + X 3 + X 7 := by rw [show (168 : ℕ) = 2 ^ 3 * 3 * 7 by norm_num]; simp only [hX_mul, hX_pow]
    have hYA : Y 168 = 3 * Y 2 + Y 3 + Y 7 := by rw [show (168 : ℕ) = 2 ^ 3 * 3 * 7 by norm_num]; simp only [hY_mul, hY_pow]
    have hC := (hshift 168 0 2 289 (by omega) (by norm_num) (by omega) (by omega)).2
    have hYC : Y 289 = 2 * Y 17 := by rw [show (289 : ℕ) = 17 ^ 2 by norm_num]; exact hY_pow 2
    omega
  have h_xhi_7_2 : X 7 ≤ 2 := hgeom_xy_xhi 7 (by decide) (by omega) (by omega) 2 h_ylo_7_3 (by norm_num)
  have hXA : X 391 = X 17 + X 23 := by rw [show (391 : ℕ) = 17 * 23 by norm_num]; exact hX_mul
  have hYA : Y 391 = Y 17 + Y 23 := by rw [show (391 : ℕ) = 17 * 23 by norm_num]; exact hY_mul
  have hC := (hshift 391 4 1 567 (by omega) (by norm_num) (by omega) (by omega)).1
  have hXC : X 567 = 4 * X 3 + X 7 := by rw [show (567 : ℕ) = 3 ^ 4 * 7 by norm_num]; simp only [hX_mul, hX_pow]
  omega

/-- **Theorem J4 (`unimodular_cones_18_impossible`):**
    Complete zero-float elimination of all 18 concrete unimodular 2-prime cones
    across 9 prime pairs (9 eliminated in 1 line each by the Frobenius `p_min`-Barrier,
    `<4/3, 3/2>` by `cone_43_32_impossible`, 4 instant 1-line cones, and 4 zero-branch
    propagation cones). Zero assumption that `N ⊆ ℤ[1/q₁, 1/q₂]`! -/
theorem unimodular_cones_18_impossible (N : Set ℝ)
    (h1 : (1 : ℝ) ∈ N) (hge1 : ∀ x ∈ N, 1 ≤ x)
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hplus1 : ∀ x ∈ N, x + 1 ∈ N)
    {I : Type*} (e : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)) :
    -- 9 non-barrier cones:
    ¬ (IsAtomIn N ((4 : ℝ) / 3) ∧ IsAtomIn N ((3 : ℝ) / 2)) ∧
    ¬ (IsAtomIn N ((5 : ℝ) / 4) ∧ IsAtomIn N ((8 : ℝ) / 5)) ∧
    ¬ (IsAtomIn N ((5 : ℝ) / 4) ∧ IsAtomIn N ((32 : ℝ) / 25)) ∧
    ¬ (IsAtomIn N ((27 : ℝ) / 25) ∧ IsAtomIn N ((5 : ℝ) / 3)) ∧
    ¬ (IsAtomIn N ((8 : ℝ) / 7) ∧ IsAtomIn N ((7 : ℝ) / 4)) ∧
    ¬ (IsAtomIn N ((8 : ℝ) / 7) ∧ IsAtomIn N ((49 : ℝ) / 32)) ∧
    ¬ (IsAtomIn N ((8 : ℝ) / 7) ∧ IsAtomIn N ((343 : ℝ) / 256)) ∧
    ¬ (IsAtomIn N ((9 : ℝ) / 7) ∧ IsAtomIn N ((343 : ℝ) / 243)) ∧
    ¬ (IsAtomIn N ((16 : ℝ) / 11) ∧ IsAtomIn N ((11 : ℝ) / 8)) ∧
    -- 9 Frobenius p_min-barrier cones (`ab ≥ 2 = p_min`):
    ¬ (IsAtomIn N ((5 : ℝ) / 3) ∧ IsAtomIn N ((9 : ℝ) / 5)) ∧
    ¬ (IsAtomIn N ((7 : ℝ) / 3) ∧ IsAtomIn N ((9 : ℝ) / 7)) ∧
    ¬ (IsAtomIn N ((9 : ℝ) / 7) ∧ IsAtomIn N ((49 : ℝ) / 27)) ∧
    ¬ (IsAtomIn N ((7 : ℝ) / 5) ∧ IsAtomIn N ((25 : ℝ) / 7)) ∧
    ¬ (IsAtomIn N ((7 : ℝ) / 5) ∧ IsAtomIn N ((125 : ℝ) / 49)) ∧
    ¬ (IsAtomIn N ((27 : ℝ) / 11) ∧ IsAtomIn N ((11 : ℝ) / 9)) ∧
    ¬ (IsAtomIn N ((243 : ℝ) / 121) ∧ IsAtomIn N ((11 : ℝ) / 9)) ∧
    ¬ (IsAtomIn N ((25 : ℝ) / 11) ∧ IsAtomIn N ((11 : ℝ) / 5)) ∧
    ¬ (IsAtomIn N ((125 : ℝ) / 121) ∧ IsAtomIn N ((11 : ℝ) / 5)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨ha, hb⟩; exact cone_43_32_impossible N h1 hge1 hmul hplus1 e ha hb
  · rintro ⟨ha, hb⟩; exact cone_54_85_impossible N h1 hge1 hmul hplus1 e ha hb
  · rintro ⟨ha, hb⟩; exact cone_54_3225_impossible N h1 hge1 hmul hplus1 e ha hb
  · rintro ⟨ha, hb⟩; exact cone_2725_53_impossible N h1 hge1 hmul hplus1 e ha hb
  · rintro ⟨ha, hb⟩; exact cone_87_74_impossible N h1 hge1 hmul hplus1 e ha hb
  · rintro ⟨ha, hb⟩; exact cone_87_4932_impossible N h1 hge1 hmul hplus1 e ha hb
  · rintro ⟨ha, hb⟩; exact cone_87_343256_impossible N h1 hge1 hmul hplus1 e ha hb
  · rintro ⟨ha, hb⟩; exact cone_97_343243_impossible N h1 hge1 hmul hplus1 e ha hb
  · rintro ⟨ha, hb⟩; exact cone_1611_118_impossible N h1 hge1 hmul hplus1 e ha hb
  · rintro ⟨ha, hb⟩
    have h := frobenius_pmin_barrier N h1 hge1 hmul hplus1 e (q₁ := 5) (q₂ := 3) (u := 1) (v := 1) (w := 2) (z := 1)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb) 2 (by decide) (by omega) (by omega)
    norm_num at h
  · rintro ⟨ha, hb⟩
    have h := frobenius_pmin_barrier N h1 hge1 hmul hplus1 e (q₁ := 7) (q₂ := 3) (u := 1) (v := 1) (w := 2) (z := 1)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb) 2 (by decide) (by omega) (by omega)
    norm_num at h
  · rintro ⟨ha, hb⟩
    have h := frobenius_pmin_barrier N h1 hge1 hmul hplus1 e (q₁ := 3) (q₂ := 7) (u := 2) (v := 1) (w := 2) (z := 3)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb) 2 (by decide) (by omega) (by omega)
    norm_num at h
  · rintro ⟨ha, hb⟩
    have h := frobenius_pmin_barrier N h1 hge1 hmul hplus1 e (q₁ := 7) (q₂ := 5) (u := 1) (v := 1) (w := 2) (z := 1)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb) 2 (by decide) (by omega) (by omega)
    norm_num at h
  · rintro ⟨ha, hb⟩
    have h := frobenius_pmin_barrier N h1 hge1 hmul hplus1 e (q₁ := 7) (q₂ := 5) (u := 1) (v := 1) (w := 3) (z := 2)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb) 2 (by decide) (by omega) (by omega)
    norm_num at h
  · rintro ⟨ha, hb⟩
    have h := frobenius_pmin_barrier N h1 hge1 hmul hplus1 e (q₁ := 3) (q₂ := 11) (u := 3) (v := 1) (w := 1) (z := 2)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb) 2 (by decide) (by omega) (by omega)
    norm_num at h
  · rintro ⟨ha, hb⟩
    have h := frobenius_pmin_barrier N h1 hge1 hmul hplus1 e (q₁ := 3) (q₂ := 11) (u := 5) (v := 2) (w := 1) (z := 2)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb) 2 (by decide) (by omega) (by omega)
    norm_num at h
  · rintro ⟨ha, hb⟩
    have h := frobenius_pmin_barrier N h1 hge1 hmul hplus1 e (q₁ := 5) (q₂ := 11) (u := 2) (v := 1) (w := 1) (z := 1)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb) 2 (by decide) (by omega) (by omega)
    norm_num at h
  · rintro ⟨ha, hb⟩
    have h := frobenius_pmin_barrier N h1 hge1 hmul hplus1 e (q₁ := 5) (q₂ := 11) (u := 3) (v := 2) (w := 1) (z := 1)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using ha) (by simpa using hb) 2 (by decide) (by omega) (by omega)
    norm_num at h

end PrimeRoot
