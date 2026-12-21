/-
  PrimeRoot/Main.lean
  ====================================================================
  Module 11 (Master Bundle & Axiom Audit) of Paper #5 (`PrimeRoot.*`):
  Unified re-export of all 10 pillars (`Lattice`, `BeurlingViro`,
  `PhiWindowClosure`, `PentagonWindow`, `UnitsAndSqrt2`, `UnimodularCones`,
  `Sqrt2AndTwoPrimeClosure`, `RadicalTrinomials`, `Radical26`,
  `ShiftSpectral`) into `paper5_master_bundle`,
  plus `#print axioms` audit on every single headline theorem (all 89 audited
  theorems), certifying zero `sorry`, zero custom axioms, and zero `native_decide`.
-/
module

public import PrimeRoot.Lattice
public import PrimeRoot.BeurlingViro
public import PrimeRoot.PhiWindowClosure
public import PrimeRoot.PentagonWindow
public import PrimeRoot.UnitsAndSqrt2
public import PrimeRoot.UnimodularCones
public import PrimeRoot.Sqrt2AndTwoPrimeClosure
public import PrimeRoot.RadicalTrinomials
public import PrimeRoot.Radical26
public import PrimeRoot.ShiftSpectral

@[expose] public section

namespace PrimeRoot

/-! ### 1. Master Bundle (`paper5_master_bundle`) -/

/-- **Master Bundle (`paper5_master_bundle`):**
    Unified Paper #5 master theorem bundling all ten unconditional pillars
    (re-exported across the 11-module `PrimeRoot.*` library, with all 89
    headline theorems `#print axioms`-audited below):
      1. **Lattice Geometry (`PrimeRoot.Lattice`)**: orthogonal `+1`-jumps,
         tropical-orthogonal factorization, and translation-invariant radical metric;
      2. **Beurling–Viro Rigidity (`PrimeRoot.BeurlingViro`)**: open-Viro associativity
         on `ℤ_{≥ 0}`, zero-UFD `+1`-uniqueness of `ℕ_{>0}`, exact 4-vs-3 finite
         prime-omission classification, and 2-adic free-monoid `+1`-impossibility;
      3. **Exact 26-Element Pure-Radical `+1`-Theorem (`PrimeRoot.Radical26`)**:
         circle-intersection bound, empty real locus, totient rigidity, imaginary
         quadratic roots of unity, exact cardinality `26 = 6 + 20`, and `{2, 3}`
         prime-norm support;
      4. **Spectral Dynamics of `T_{+1}` (`PrimeRoot.ShiftSpectral`)**: unitary
         weighted shift & `‖K₂‖_{HS}² = π²/6`, exact `B`-smooth nilpotency &
         singular values, Størmer spectral radius & `B = 5` level crossing,
         infinite Cauchy bipartition entanglement, and unconditional LTE
         curvature `κ_+(2^{3^{m-1}}) > 1`;
      5. **Phi-Window Closure (`PrimeRoot.PhiWindowClosure`)**: bivariate
         Poincaré–Meissner universal common atom, `x_0 ≠ φ`, universal rational
         exclusion, `ℤ[1/p]` and `⟨4/3, 3/2⟩` impossibility, pure-radical rigidity,
         `|F| ≥ 5` on `(3/2, φ)`, `A_2` pentagon identities, and arc exclusion;
      6. **Pentagon / Lyness Elimination & `|F| ≥ 6` (`PrimeRoot.PentagonWindow`)**:
         mutual-divisibility involution, cycle parity obstruction, elimination of
         the `A_2` pentagon and all Lyness cycles `C_m`, MVT slope bounds, Farkas
         soundness, all `2 + 11 + 1` symbolic/boundary kills, and `|F| = 6` curve kill;
      7. **Primitive Trinomials & `x_0 = √2` Isolation (`PrimeRoot.UnitsAndSqrt2`)**:
         supergolden `ψ`, plastic `ρ`, Perron–Dirichlet unit-certificate theorem,
         all 13 unit-rank `≥ 2` degree `4 ≤ d ≤ 7` trinomials, strict Perron
         dominance, cyclotomic classification, and `x_0 = √2` Subcases B1–B3a + B3b norm cone;
      8. **Frobenius `p_min`-Barrier & 18 Cones (`PrimeRoot.UnimodularCones`)**:
         Frobenius coin representation, denominator divisibility, `ab < p_min`
         barrier, and unconditional elimination of 18 unimodular 2-prime cones;
      9. **Complete `x_0 = √2`, All `ℤ[1/q₁, 1/q₂]`, & Zero 2-Cycles (`PrimeRoot.Sqrt2AndTwoPrimeClosure`)**:
         4-line zero-gap coprimality lemma, `x_0 ≠ √2`, rational exclusion on `x_0 ≥ √2`,
         Base-`B` Horner–Frobenius, complete `ℤ[1/q₁, 1/q₂]` impossibility for all
         distinct primes `q₁ ≠ q₂`, Universal Zero 2-Cycle Law, and Möbius soundness;
     10. **Non-Primitive Radical Trinomials & `√φ, √ψ` (`PrimeRoot.RadicalTrinomials`)**:
         Smyth Mahler-measure reduction, non-reciprocity and `3 < ρ^4` threshold,
         zero-gap `φ ∈ N → √5 ∈ N`, and complete graded-ring kills of `x_0 ≠ √φ, √ψ`. -/
theorem paper5_master_bundle :
    -- Pillar 1: Lattice
    (∀ n : ℕ, 1 ≤ n →
      Nat.gcd n (n + 1) = 1 ∧
      Disjoint n.factorization.support (n + 1).factorization.support ∧
      ∀ p : ℕ, n.factorization p = 0 ∨ (n + 1).factorization p = 0) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      let g := Nat.gcd a b
      let u := a / g
      let v := b / g
      a = g * u ∧ b = g * v ∧ Nat.gcd u v = 1 ∧
      (∀ p : ℕ, (a + b).factorization p =
        min (a.factorization p) (b.factorization p) + (u + v).factorization p) ∧
      Disjoint u.factorization.support v.factorization.support ∧
      Disjoint u.factorization.support (u + v).factorization.support ∧
      Disjoint v.factorization.support (u + v).factorization.support) ∧
    -- Pillar 2: Beurling-Viro
    HyperAssoc (viroOpen natH) natH ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      (HyperAssoc (viroOpen (primeOmissionMonoid S)) (primeOmissionMonoid S) ↔
        S ⊆ ({2, 3} : Finset ℕ)) ∧
      (HyperAssoc (viroClosed (primeOmissionMonoid S)) (primeOmissionMonoid S) ↔
        S = ∅ ∨ S = {2} ∨ S = {2, 3})) ∧
    -- Pillar 3: Exact 26-Element Pure-Radical Theorem
    (Sporadic26Set ∩ PureRadicalR = ∅) ∧
    (Sporadic26Set.Finite ∧
      Sporadic26Set.ncard = 26 ∧
      (Sporadic26Set ∩ quadFieldC 1).ncard = 6 ∧
      (Sporadic26Set ∩ quadFieldC 3).ncard = 20) ∧
    -- Pillar 4: Spectral Dynamics & LTE Curvature
    HasSum (fun n : ℕ => if n = 0 then (0 : ℝ)
        else ((1 + (1 : ℝ) / (n : ℝ)) ^ ((2 : ℝ) / 2) - 1) ^ 2)
      (Real.pi ^ 2 / 6) ∧
    (2 * Real.cos (2 * Real.pi / 7) < Real.sqrt 2) ∧
    (∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ i, 0 < a i) → (∀ j, 0 < b j) → StrictMono a → StrictMono b →
      Matrix.det (Matrix.of fun i j : Fin k => (a i * b j + 1)⁻¹) ≠ 0) ∧
    (∀ m : ℕ, 2 ≤ m →
      rad (lteSeq m * (lteSeq m + 1)) < lteSeq m + 1 ∧ 1 < kappaPlus (lteSeq m)) ∧
    -- Pillar 5: Phi-Window Closure & Structural Rigidity on (1, φ)
    (∀ x₀ x₄ : ℝ, 0 < x₀ → 0 < x₄ →
      let x₁ := (1 + x₀) / x₄
      let x₂ := (1 + x₀ + x₄) / (x₀ * x₄)
      let x₃ := (1 + x₄) / x₀
      1 + x₀ = x₄ * x₁ ∧ 1 + x₁ = x₀ * x₂ ∧ 1 + x₂ = x₁ * x₃ ∧
      1 + x₃ = x₂ * x₄ ∧ 1 + x₄ = x₃ * x₀ ∧
      ∀ k : ℕ, 1 + ((k + 1 : ℕ) : ℝ) * x₀ + x₄ = x₀ * (((k + 1 : ℕ) : ℝ) + x₃)) ∧
    -- Pillar 6: A_2 Pentagon / Lyness Cycle Impossibility & Window |F| >= 6 Rigidity
    (∀ (m : ℕ), 3 ≤ m → ¬ 4 ∣ m →
      ∀ (π : ZMod m → ZMod m),
        (∀ k, π k = k - 1 ∨ π k = k + 1) →
        (∀ k, π k = k - 1 → π (k - 2) = k - 1) →
        (∀ k, π k = k + 1 → π (k + 2) = k + 1) → False) ∧
    -- Pillar 7: Primitive Trinomial Perron Rigidity & x_0 = √2 B3a Zero-Discreteness Kill
    (∀ (d k : ℕ), 1 ≤ k → k < d → Nat.Coprime d k →
      ∀ (r : ℝ), 1 < r → r ^ d = r ^ k + 1 →
      ∀ (z : ℂ), z ^ d = z ^ k + 1 → z ≠ (r : ℂ) → ‖z‖ < r) ∧
    -- Pillar 8: Frobenius Coin Representation (Root of Universal p_min-Barrier)
    (∀ (A B n : ℕ), Nat.Coprime A B → 2 ≤ B → A * B < n →
      ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ d ≤ B ∧ c * B + d * A = n) ∧
    -- Pillar 9: Complete x_0 = √2 Closure, Universal ℤ[1/q₁, 1/q₂] Impossibility, & Zero 2-Cycle Law
    ((∀ (N : Set ℝ) (h1 : (1 : ℝ) ∈ N) (_ : ∀ x ∈ N, 1 ≤ x)
        (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) (_ : ∀ x ∈ N, x + 1 ∈ N) {I : Type}
        (_ : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)),
        (∀ w ∈ N, 1 < w → Real.sqrt 2 ≤ w) → Real.sqrt 2 ∉ N) ∧
      (∀ (q₁ q₂ : ℕ), Nat.Prime q₁ → Nat.Prime q₂ → q₁ ≠ q₂ →
        ∀ (N : Set ℝ) (h1 : (1 : ℝ) ∈ N) (_ : ∀ x ∈ N, 1 ≤ x)
        (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) (_ : ∀ x ∈ N, x + 1 ∈ N),
        (∀ x ∈ N, ∃ m k₁ k₂ : ℕ, 0 < m ∧ x = (m : ℝ) / ((q₁ : ℝ) ^ k₁ * (q₂ : ℝ) ^ k₂)) →
        (∃ x ∈ N, ∀ n : ℕ, (n : ℝ) ≠ x) →
        ∀ {I : Type}, (realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)) → False) ∧
      (∀ (N : Set ℝ) (h1 : (1 : ℝ) ∈ N) (_ : ∀ x ∈ N, 1 ≤ x)
        (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) (_ : ∀ x ∈ N, x + 1 ∈ N) {I : Type}
        (_ : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
        {ψ x₀ : ℝ}, 1 < ψ → ψ ^ 3 = ψ ^ 2 + 1 → ψ < x₀ → x₀ < goldenPhi →
        (∀ w ∈ N, 1 < w → x₀ ≤ w) →
        ∀ {a b : ℝ}, a ≠ b →
        a ∈ N → x₀ ≤ a → a ≤ 1 / (x₀ - 1) →
        b ∈ N → x₀ ≤ b → b ≤ 1 / (x₀ - 1) →
        (∃ e_val ∈ N, a * e_val = 1 + b) → (∃ c_val ∈ N, b * c_val = 1 + a) → False)) ∧
    -- Pillar 10: Non-Primitive Radical Trinomial Units, φ → √5, and x_0 ≠ √φ, √ψ
    ((∀ (d k : ℕ) (r : ℝ), 1 ≤ k → k < d → 1 < r → r ^ d = r ^ k + 1 →
        (1 / r) ^ d - (1 / r) ^ k - 1 < 0) ∧
      (∀ ρ : ℝ, 1 < ρ → ρ ^ 3 = ρ + 1 → (3 : ℝ) < ρ ^ 4) ∧
      (∀ (N : Set ℝ) (h1 : (1 : ℝ) ∈ N) (_ : ∀ x ∈ N, 1 ≤ x)
        (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) (_ : ∀ x ∈ N, x + 1 ∈ N) {I : Type}
        (_ : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ)),
        goldenPhi ∈ N → Real.sqrt 5 ∈ N) ∧
      (∀ (N : Set ℝ) (h1 : (1 : ℝ) ∈ N) (_ : ∀ w ∈ N, 1 ≤ w)
        (hmul : ∀ w ∈ N, ∀ z ∈ N, w * z ∈ N) (_ : ∀ w ∈ N, w + 1 ∈ N) {I : Type}
        (_ : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
        {x : ℝ}, 1 < x → x ^ 4 = x ^ 2 + 1 → x ∈ N → (∀ w ∈ N, 1 < w → x ≤ w) → False) ∧
      (∀ (N : Set ℝ) (h1 : (1 : ℝ) ∈ N) (_ : ∀ w ∈ N, 1 ≤ w)
        (hmul : ∀ w ∈ N, ∀ z ∈ N, w * z ∈ N) (_ : ∀ w ∈ N, w + 1 ∈ N) {I : Type}
        (_ : realSubmonoid N h1 hmul ≃* Multiplicative (I →₀ ℕ))
        {x : ℝ}, 1 < x → x ^ 6 = x ^ 4 + 1 → x ∈ N → (∀ w ∈ N, 1 < w → x ≤ w) → False)) := by
  have h26 := sporadic_26_classification
  have hshift := shift_unitary_equivalence
  have hstorm := stormer_adjacency_spectral_radius
  have hcauchy := cauchy_bipartition_entanglement
  have hlte := lte_curvature_gt_one
  have hsmyth := trinomial_non_reciprocal_and_smyth_threshold
  exact ⟨orthogonality_succ, tropical_orthogonal_factorization, viro_open_assoc_nat,
    prime_omission_4_vs_3, real_radical_plus1_empty,
    ⟨h26.1, h26.2.1, h26.2.2.1, h26.2.2.2.1⟩,
    hshift.2.2, hstorm.2.2.2.2.2.2.2.2, hcauchy.1, hlte.2, a2_pentagon_identities.1,
    fun _ hm3 h4 π h1 h2 h3 => cycle_involution_parity_obstruction hm3 h4 π h1 h2 h3,
    fun _ _ hk hdk hcop _ hr1 hreq _ hz hne =>
      trinomial_perron_property hk hdk hcop hr1 hreq hz hne,
    fun _ _ _ hcop hB hgt => frobenius_coin_representation hcop hB hgt,
    ⟨fun N h1 hge1 hmul hplus1 _ e hmin => x0_ne_sqrt2 N h1 hge1 hmul hplus1 e hmin,
     fun q₁ q₂ hq₁ hq₂ hne N h1 hge1 hmul hplus1 htwop hstrict _ e =>
       z_inv_q1_q2_impossibility q₁ q₂ hq₁ hq₂ hne N h1 hge1 hmul hplus1 htwop hstrict e,
     fun N h1 hge1 hmul hplus1 _ e _ _ hψ1 hψeq hlo hhi hgap _ _ hab haN hal hah hbN hbl hbh had hbd =>
       no_mutual_divisibility_two_cycle N h1 hge1 hmul hplus1 e hψ1 hψeq hlo hhi hgap hab
         haN hal hah hbN hbl hbh had hbd⟩,
    ⟨hsmyth.1, hsmyth.2,
     fun N h1 hge1 hmul hplus1 _ e hphi => phi_mem_implies_sqrt5_mem N h1 hge1 hmul hplus1 e hphi,
     fun N h1 hge1 hmul hplus1 _ e _ hx1 hxeq hxN hmin =>
       x0_ne_sqrt_phi N h1 hge1 hmul hplus1 e hx1 hxeq hxN hmin,
     fun N h1 hge1 hmul hplus1 _ e _ hx1 hxeq hxN hmin =>
       x0_ne_sqrt_psi N h1 hge1 hmul hplus1 e hx1 hxeq hxN hmin⟩⟩

/-! ### 2. Complete `#print axioms` Audit Across All 11 Modules (89 Audited Theorems) -/

-- Module 1: PrimeRoot.Lattice (3 headline theorems)
#print axioms PrimeRoot.orthogonality_succ
#print axioms PrimeRoot.tropical_orthogonal_factorization
#print axioms PrimeRoot.d_rad_metric_axioms

-- Module 2: PrimeRoot.BeurlingViro (8 headline theorems)
#print axioms PrimeRoot.characteristic_trichotomy
#print axioms PrimeRoot.viro_open_assoc_nat
#print axioms PrimeRoot.viro_closed_assoc_add_submonoid
#print axioms PrimeRoot.open_viro_plus1_uniqueness_nat
#print axioms PrimeRoot.prime_omission_4_vs_3
#print axioms PrimeRoot.two_adic_free_monoid_plus1_impossible
#print axioms PrimeRoot.monoid_distributivity_obstruction
#print axioms PrimeRoot.horner_semiring_lemma

-- Module 3: PrimeRoot.PhiWindowClosure (17 headline theorems: Theorems A–E)
#print axioms PrimeRoot.bivariate_poincare_meissner
#print axioms PrimeRoot.universal_common_atom
#print axioms PrimeRoot.phi_not_mem_of_gap
#print axioms PrimeRoot.x0_ne_phi
#print axioms PrimeRoot.x0_lt_phi
#print axioms PrimeRoot.two_atom_implies_no_nonint_rational
#print axioms PrimeRoot.no_nonint_rational_above_sqrt2
#print axioms PrimeRoot.z_inv_p_impossibility
#print axioms PrimeRoot.cone_43_32_impossible
#print axioms PrimeRoot.sqrt2_atom_case_impossible
#print axioms PrimeRoot.pure_radical_numerator_rigidity
#print axioms PrimeRoot.zero_shifted_atoms
#print axioms PrimeRoot.square_factorization_law
#print axioms PrimeRoot.infinitely_many_nonint_atoms
#print axioms PrimeRoot.card_F_ge_five_on_32_phi
#print axioms PrimeRoot.a2_pentagon_identities
#print axioms PrimeRoot.fractional_part_arc_exclusion

-- Module 4: PrimeRoot.PentagonWindow (13 headline theorems: Theorems F–G)
#print axioms PrimeRoot.supergoldenPsi_bracket
#print axioms PrimeRoot.exists_supergoldenPsi
#print axioms PrimeRoot.mutual_divisibility_transfer
#print axioms PrimeRoot.mutual_divisibility_involution
#print axioms PrimeRoot.window_closure_on_psi_phi
#print axioms PrimeRoot.cycle_involution_parity_obstruction
#print axioms PrimeRoot.a2_pentagon_impossible
#print axioms PrimeRoot.lyness_cycle_impossible
#print axioms PrimeRoot.window_ratio_law
#print axioms PrimeRoot.log_slope_bounds_on_psi_phi
#print axioms PrimeRoot.farkas_dual_certificate_sound
#print axioms PrimeRoot.all_F4_F5_symbolic_survivors_impossible
#print axioms PrimeRoot.canonical_F6_curve_impossible

-- Module 5: PrimeRoot.UnitsAndSqrt2 (13 headline theorems: Theorems H–I)
#print axioms PrimeRoot.supergolden_psi_impossible
#print axioms PrimeRoot.x0_ne_psi
#print axioms PrimeRoot.plastic_rho_bracket
#print axioms PrimeRoot.x0_ne_rho
#print axioms PrimeRoot.perron_dirichlet_unit_cert_impossible
#print axioms PrimeRoot.primitive_trinomial_deg4_to_7_impossible
#print axioms PrimeRoot.trinomial_perron_property
#print axioms PrimeRoot.trinomial_cyclotomic_classification
#print axioms PrimeRoot.sqrt2_subcase_B1_impossible
#print axioms PrimeRoot.sqrt2_subcase_B2_impossible
#print axioms PrimeRoot.sqrt2_subcase_B3a_impossible
#print axioms PrimeRoot.sqrt2_subcase_B3b_norm_cone_obstruction
#print axioms PrimeRoot.x0_eq_sqrt2_isolates_B3b

-- Module 6: PrimeRoot.UnimodularCones (4 headline theorems: Theorem J)
#print axioms PrimeRoot.frobenius_coin_representation
#print axioms PrimeRoot.frobenius_denom_divides_all_large
#print axioms PrimeRoot.frobenius_pmin_barrier
#print axioms PrimeRoot.unimodular_cones_18_impossible

-- Module 7: PrimeRoot.Sqrt2AndTwoPrimeClosure (10 headline theorems: Theorems K, M, N)
#print axioms PrimeRoot.sqrt2_coprimality_lemma
#print axioms PrimeRoot.sqrt2_not_mem_of_gap
#print axioms PrimeRoot.x0_ne_sqrt2
#print axioms PrimeRoot.no_nonint_rational_ge_sqrt2
#print axioms PrimeRoot.horner_frobenius_base_B_lemma
#print axioms PrimeRoot.unimodular_2prime_cone_impossible
#print axioms PrimeRoot.z_inv_q1_q2_impossibility
#print axioms PrimeRoot.no_mutual_divisibility_two_cycle
#print axioms PrimeRoot.convex_split_log_slope_bounds
#print axioms PrimeRoot.mobius_sign_cert_sound

-- Module 8: PrimeRoot.RadicalTrinomials (7 headline theorems: Theorem L)
#print axioms PrimeRoot.nonprimitive_trinomial_smyth_reduction
#print axioms PrimeRoot.trinomial_non_reciprocal_and_smyth_threshold
#print axioms PrimeRoot.phi_mem_implies_sqrt5_mem
#print axioms PrimeRoot.sqrt_phi_bracket
#print axioms PrimeRoot.x0_ne_sqrt_phi
#print axioms PrimeRoot.sqrt_psi_bracket
#print axioms PrimeRoot.x0_ne_sqrt_psi

-- Module 9: PrimeRoot.Radical26 (6 headline theorems)
#print axioms PrimeRoot.circle_intersection_card_le_two
#print axioms PrimeRoot.real_radical_plus1_empty
#print axioms PrimeRoot.totient_le_two_iff
#print axioms PrimeRoot.imag_quad_roots_of_unity
#print axioms PrimeRoot.sporadic_26_classification
#print axioms PrimeRoot.sporadic_26_prime_support

-- Module 10: PrimeRoot.ShiftSpectral (7 headline theorems)
#print axioms PrimeRoot.shift_unitary_equivalence
#print axioms PrimeRoot.smooth_compression_nilpotent
#print axioms PrimeRoot.smooth_singular_values
#print axioms PrimeRoot.stormer_adjacency_spectral_radius
#print axioms PrimeRoot.cauchy_bipartition_entanglement
#print axioms PrimeRoot.lte_curvature_gt_one
#print axioms PrimeRoot.jacobi_tent_variational_pos

-- Module 11: PrimeRoot.Main (1 master bundle)
#print axioms PrimeRoot.paper5_master_bundle

end PrimeRoot
