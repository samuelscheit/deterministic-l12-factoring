/-
  RegevQuantum/WitnessAndAxioms.lean
  ====================================================================
  Pillar 4 of Paper #6:
  Concrete Kernel-Checked Relation Lattice Witnesses (ZERO `native_decide`)
  & Complete `#print axioms` Audit Across All 4 Pillars.

    1. **Small-`N` Relation Lattice Witnesses (`N = 15, 21, 77`):**
       - `witness_lattice_15`: exact full-rank basis `[[4,0],[2,2]]` (`det = 8 = φ(15)`)
         for `⟨2, 7⟩ ⊆ (ℤ/15ℤ)ˣ` and certified split `gcd(7² - 1, 15) = 3`.
       - `witness_lattice_21`: exact full-rank basis `[[6,0],[4,2]]` (`det = 12 = φ(21)`)
         for `⟨2, 5⟩ ⊆ (ℤ/21ℤ)ˣ` and certified split `gcd(2³ - 1, 21) = 7`.
       - `witness_lattice_77`: exact full-rank short basis `[[4,-1,1],[2,3,1],[0,-2,4]]`
         (`det = 60 = φ(77)`) for `⟨2, 3, 5⟩ ⊆ (ℤ/77ℤ)ˣ`.
    2. **QR-Adversary `N = 71 · 239 = 16,969` Lockout & Pilatte Adjoining-`x` Split:**
       - `witness_qr_adversary_16969_lockout`: proves `2, 3, 5` are ALL quadratic
         residues mod both `71` and `239` (`71 ≡ 239 ≡ 3 mod 4`), so EVERY square root
         of unity in `⟨2, 3, 5⟩ ⊆ (ℤ/16969ℤ)ˣ` equals `1` (100% pure-Regev lockout!).
       - `witness_qr_adversary_16969_adjoin_11_splits`: adjoining `x = 11` gives
         `11^1190 ≡ 1 (mod 16969)` and `gcd(11^595 - 1, 16969) = 239 | 16969`
         (via structurally recursive `powModFuel`, ZERO `native_decide`!).
    3. **Concrete `k = 2` Prime-Tuple Collision & `2k`-th Moment Instantiation:**
       - `witness_collision_count_235_k2`: certifies exact `primeCollisionCount {2,3,5} 2 = 15 < 18 = 2! · 3²`
         (demonstrating strict repetition reduction).
       - `witness_moment_2k_77_235`: instantiates `dirichlet_moment_2k_bound` at
         `N = 77, X = 5, k = 2, P = {2, 3, 5}`.
    4. **`#print axioms` audit** on all 36 headline theorems across all 4 pillars.
-/
module

public import RegevQuantum.ElementaryMomentBound
public import RegevQuantum.GaussianLatticeBounds
public import RegevQuantum.RebalancedCircuitTradeoffs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace RegevQuantum

/-! ### 1. Kernel-Checked Modular Powering (Zero `native_decide`) -/

/-- Fast binary modular exponentiation by structural recursion on `fuel`
    (reduces directly inside the Lean kernel with ZERO `native_decide`). -/
def powModFuel (N a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % N
  | fuel + 1, k =>
    if k = 0 then 1 % N
    else
      let half := powModFuel N a fuel (k / 2)
      let sq := (half * half) % N
      if k % 2 = 0 then sq else (sq * (a % N)) % N

theorem powModFuel_spec (N a fuel k : ℕ) (hk : k < 2 ^ fuel) :
    ((powModFuel N a fuel k : ℕ) : ZMod N) = (a : ZMod N) ^ k := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [powModFuel]
  | succ fuel ih =>
    simp only [powModFuel]
    split_ifs with hk0 he
    · subst hk0; simp
    · have hk2 : k / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hk; omega
      have hih := ih (k / 2) hk2
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add]
      congr 1
      omega
    · have hk2 : k / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hk; omega
      have hih := ih (k / 2) hk2
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, ← pow_succ]
      congr 1
      omega

/-! ### 2. Small-`N` Relation Lattice Witnesses (`N = 15, 21, 77`) -/

/-- **Concrete Relation Lattice Witness at `N = 15 = 3 · 5` (`φ(15) = 8`):**
    Generators `(2, 7)` in `(ℤ/15ℤ)ˣ` have exact short basis `[[4, 0], [2, 2]]`
    of determinant `8 = φ(15)` and splitting relation `gcd(7² - 1, 15) = 3`. -/
theorem witness_lattice_15 :
    let u2 : (ZMod 15)ˣ := Units.mkOfMulEqOne 2 8 (by decide)
    let u7 : (ZMod 15)ˣ := Units.mkOfMulEqOne 7 13 (by decide)
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![4, 0; 2, 2]
    u2 ^ (4 : ℤ) * u7 ^ (0 : ℤ) = 1 ∧
    u2 ^ (2 : ℤ) * u7 ^ (2 : ℤ) = 1 ∧
    Matrix.det B = 8 ∧
    Nat.gcd (7 ^ 2 - 1) 15 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext; decide
  · ext; decide
  · decide
  · decide

/-- **Concrete Relation Lattice Witness at `N = 21 = 3 · 7` (`φ(21) = 12`):**
    Generators `(2, 5)` in `(ℤ/21ℤ)ˣ` have exact short basis `[[6, 0], [4, 2]]`
    of determinant `12 = φ(21)` and splitting relation `gcd(2³ - 1, 21) = 7`. -/
theorem witness_lattice_21 :
    let u2 : (ZMod 21)ˣ := Units.mkOfMulEqOne 2 11 (by decide)
    let u5 : (ZMod 21)ˣ := Units.mkOfMulEqOne 5 17 (by decide)
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![6, 0; 4, 2]
    u2 ^ (6 : ℤ) * u5 ^ (0 : ℤ) = 1 ∧
    u2 ^ (4 : ℤ) * u5 ^ (2 : ℤ) = 1 ∧
    Matrix.det B = 12 ∧
    Nat.gcd (2 ^ 3 - 1) 21 = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext; decide
  · ext; decide
  · decide
  · decide

/-- **Concrete 3D Relation Lattice Witness at `N = 77 = 7 · 11` (`φ(77) = 60`):**
    Generators `(2, 3, 5)` in `(ℤ/77ℤ)ˣ` have exact short basis
    `[[4, -1, 1], [2, 3, 1], [0, -2, 4]]` of exact determinant `60 = φ(77)`
    and squared Euclidean norms `18, 14, 20`. -/
theorem witness_lattice_77 :
    let u2 : (ZMod 77)ˣ := Units.mkOfMulEqOne 2 39 (by decide)
    let u3 : (ZMod 77)ˣ := Units.mkOfMulEqOne 3 26 (by decide)
    let u5 : (ZMod 77)ˣ := Units.mkOfMulEqOne 5 31 (by decide)
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![4, -1, 1; 2, 3, 1; 0, -2, 4]
    u2 ^ (4 : ℤ) * u3 ^ (-1 : ℤ) * u5 ^ (1 : ℤ) = 1 ∧
    u2 ^ (2 : ℤ) * u3 ^ (3 : ℤ) * u5 ^ (1 : ℤ) = 1 ∧
    u2 ^ (0 : ℤ) * u3 ^ (-2 : ℤ) * u5 ^ (4 : ℤ) = 1 ∧
    Matrix.det B = 60 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext; decide
  · ext; decide
  · ext; decide
  · decide

/-! ### 3. QR-Adversary `N = 71 · 239 = 16,969`: Pure-Regev Lockout & Pilatte Adjoining-`11` Split -/

/-- Auxiliary lemma: if `p` is an odd prime with `(-1)^(p/2) = -1` and `x = w²` in `ZMod p`
    (`w ≠ 0`) satisfies `x² = 1`, then `x = 1`. -/
private theorem sq_eq_one_and_isSquare_eq_one_mod_prime {p : ℕ} [Fact p.Prime]
    (hp_odd : p % 2 = 1)
    (hodd : (-1 : ZMod p) ^ (p / 2) = -1)
    (h1ne : (1 : ZMod p) ≠ -1)
    {x w : ZMod p} (hw0 : w ≠ 0) (hx_sq : x = w ^ 2) (hsq1 : x ^ 2 = 1) :
    x = 1 := by
  have h2 : p - 1 = 2 * (p / 2) := by omega
  have hfermat : w ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw0
  have hx_pow : x ^ (p / 2) = 1 := by
    rw [hx_sq, ← pow_mul, ← h2, hfermat]
  have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hsq1
  rcases mul_eq_zero.mp hfac with h1 | hm1
  · exact sub_eq_zero.mp h1
  · exfalso
    have hx_neg1 : x = -1 := eq_neg_of_add_eq_zero_left hm1
    rw [hx_neg1, hodd] at hx_pow
    exact h1ne hx_pow.symm

/-- **QR-Adversary `N = 71 · 239 = 16,969` Lockout Theorem:**
    Both `71` and `239` are primes `≡ 3 (mod 4)`, and `2, 3, 5` are ALL quadratic
    residues modulo BOTH `71` and `239`. Consequently, EVERY element
    `u = 2^{e₁} · 3^{e₂} · 5^{e₃} ∈ ⟨2, 3, 5⟩ ⊆ (ℤ/16969ℤ)ˣ` satisfying `u² = 1`
    MUST satisfy `u = 1` — proving pure small-prime Regev lattices are 100% locked
    out of non-trivial square roots on `N = 16969`! -/
theorem witness_qr_adversary_16969_lockout :
    let u2 : (ZMod 16969)ˣ := Units.mkOfMulEqOne 2 8485 (by decide)
    let u3 : (ZMod 16969)ˣ := Units.mkOfMulEqOne 3 11313 (by decide)
    let u5 : (ZMod 16969)ˣ := Units.mkOfMulEqOne 5 3394 (by decide)
    Nat.Prime 71 ∧ Nat.Prime 239 ∧ 71 * 239 = 16969 ∧
    (∀ e₁ e₂ e₃ : ℤ,
      let u : (ZMod 16969)ˣ := u2 ^ e₁ * u3 ^ e₂ * u5 ^ e₃
      u ^ 2 = 1 → u = 1) := by
  have hp71 : Nat.Prime 71 := by norm_num
  have hp239 : Nat.Prime 239 := by norm_num
  have hodd71 : (-1 : ZMod 71) ^ (71 / 2) = -1 := by decide
  have h1ne71 : (1 : ZMod 71) ≠ -1 := by decide
  have hodd239 : (-1 : ZMod 239) ^ (239 / 2) = -1 := by decide
  have h1ne239 : (1 : ZMod 239) ≠ -1 := by decide
  -- Square roots of 2, 3, 5 in `(ZMod 71)ˣ`: `12² = 2, 28² = 3, 17² = 5`.
  let r71_2 : (ZMod 71)ˣ := Units.mkOfMulEqOne 12 6 (by decide)
  let r71_3 : (ZMod 71)ˣ := Units.mkOfMulEqOne 28 33 (by decide)
  let r71_5 : (ZMod 71)ˣ := Units.mkOfMulEqOne 17 46 (by decide)
  -- Square roots of 2, 3, 5 in `(ZMod 239)ˣ`: `99² = 2, 106² = 3, 31² = 5`.
  let r239_2 : (ZMod 239)ˣ := Units.mkOfMulEqOne 99 169 (by decide)
  let r239_3 : (ZMod 239)ˣ := Units.mkOfMulEqOne 106 115 (by decide)
  let r239_5 : (ZMod 239)ˣ := Units.mkOfMulEqOne 31 54 (by decide)
  have hsq71_2 : (ZMod.cast (2 : ZMod 16969) : ZMod 71) = (12 : ZMod 71) ^ 2 := by decide
  have hsq71_3 : (ZMod.cast (3 : ZMod 16969) : ZMod 71) = (28 : ZMod 71) ^ 2 := by decide
  have hsq71_5 : (ZMod.cast (5 : ZMod 16969) : ZMod 71) = (17 : ZMod 71) ^ 2 := by decide
  have hsq239_2 : (ZMod.cast (2 : ZMod 16969) : ZMod 239) = (99 : ZMod 239) ^ 2 := by decide
  have hsq239_3 : (ZMod.cast (3 : ZMod 16969) : ZMod 239) = (106 : ZMod 239) ^ 2 := by decide
  have hsq239_5 : (ZMod.cast (5 : ZMod 16969) : ZMod 239) = (31 : ZMod 239) ^ 2 := by decide
  have _ : Fact (Nat.Prime 71) := ⟨hp71⟩
  have _ : Fact (Nat.Prime 239) := ⟨hp239⟩
  refine ⟨hp71, hp239, by norm_num, ?_⟩
  intro e₁ e₂ e₃ u hsq
  let π71 : (ZMod 16969)ˣ →* (ZMod 71)ˣ := Units.map (ZMod.castHom (by norm_num : 71 ∣ 16969) (ZMod 71)).toMonoidHom
  let π239 : (ZMod 16969)ˣ →* (ZMod 239)ˣ := Units.map (ZMod.castHom (by norm_num : 239 ∣ 16969) (ZMod 239)).toMonoidHom
  have h71_u : (π71 u : ZMod 71) = ((r71_2 ^ e₁ * r71_3 ^ e₂ * r71_5 ^ e₃ : (ZMod 71)ˣ) : ZMod 71) ^ 2 := by
    have h_eq : π71 u = (r71_2 ^ e₁ * r71_3 ^ e₂ * r71_5 ^ e₃) ^ 2 := by
      have h2 : π71 (Units.mkOfMulEqOne 2 8485 (by decide)) = r71_2 ^ 2 := by
        ext; simpa [π71, r71_2] using hsq71_2
      have h3 : π71 (Units.mkOfMulEqOne 3 11313 (by decide)) = r71_3 ^ 2 := by
        ext; simpa [π71, r71_3] using hsq71_3
      have h5 : π71 (Units.mkOfMulEqOne 5 3394 (by decide)) = r71_5 ^ 2 := by
        ext; simpa [π71, r71_5] using hsq71_5
      simp only [u, map_mul, map_zpow, h2, h3, h5, mul_pow]
      have hcomm : ∀ (a : (ZMod 71)ˣ) (k : ℤ), (a ^ 2) ^ k = (a ^ k) ^ 2 := fun a k => by
        rw [← zpow_natCast a 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      rw [hcomm, hcomm, hcomm]
    rw [h_eq, Units.val_pow_eq_pow_val]
  have h239_u : (π239 u : ZMod 239) = ((r239_2 ^ e₁ * r239_3 ^ e₂ * r239_5 ^ e₃ : (ZMod 239)ˣ) : ZMod 239) ^ 2 := by
    have h_eq : π239 u = (r239_2 ^ e₁ * r239_3 ^ e₂ * r239_5 ^ e₃) ^ 2 := by
      have h2 : π239 (Units.mkOfMulEqOne 2 8485 (by decide)) = r239_2 ^ 2 := by
        ext; simpa [π239, r239_2] using hsq239_2
      have h3 : π239 (Units.mkOfMulEqOne 3 11313 (by decide)) = r239_3 ^ 2 := by
        ext; simpa [π239, r239_3] using hsq239_3
      have h5 : π239 (Units.mkOfMulEqOne 5 3394 (by decide)) = r239_5 ^ 2 := by
        ext; simpa [π239, r239_5] using hsq239_5
      simp only [u, map_mul, map_zpow, h2, h3, h5, mul_pow]
      have hcomm : ∀ (a : (ZMod 239)ˣ) (k : ℤ), (a ^ 2) ^ k = (a ^ k) ^ 2 := fun a k => by
        rw [← zpow_natCast a 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      rw [hcomm, hcomm, hcomm]
    rw [h_eq, Units.val_pow_eq_pow_val]
  have hsq71 : ((π71 u : ZMod 71)) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hsq, map_one, Units.val_one]
  have hsq239 : ((π239 u : ZMod 239)) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hsq, map_one, Units.val_one]
  have hu71 : (π71 u : ZMod 71) = 1 :=
    sq_eq_one_and_isSquare_eq_one_mod_prime (p := 71) (by norm_num) hodd71 h1ne71
      (Units.ne_zero _) h71_u hsq71
  have hu239 : (π239 u : ZMod 239) = 1 :=
    sq_eq_one_and_isSquare_eq_one_mod_prime (p := 239) (by norm_num) hodd239 h1ne239
      (Units.ne_zero _) h239_u hsq239
  -- Combine `u ≡ 1 (mod 71)` and `u ≡ 1 (mod 239)` via CRT (`ZMod.chineseRemainder`)!
  ext
  have hcrt := (ZMod.chineseRemainder (by norm_num : Nat.Coprime 71 239)).injective
  have heq_cast : (u : ZMod 16969) = (1 : ZMod 16969) := by
    apply hcrt
    refine Prod.ext ?_ ?_
    · simpa [π71, ZMod.chineseRemainder] using hu71
    · simpa [π239, ZMod.chineseRemainder] using hu239
  exact heq_cast

/-- **Pilatte Adjoining-`x` Split on QR-Adversary `N = 16,969 = 71 · 239`:**
    Adjoining `x = 11` yields the relation `(0, 0, 0, 1190) ∈ L(2, 3, 5, 11)`
    (`11^1190 ≡ 1 mod 16969`) and certified non-trivial factor `gcd(11^595 - 1, 16969) = 239`.
    Verified directly in the Lean kernel via `powModFuel` (ZERO `native_decide`). -/
theorem witness_qr_adversary_16969_adjoin_11_splits :
    ((11 : ZMod 16969) ^ 1190 = 1) ∧
    (let half := powModFuel 16969 11 10 595
     ((half : ℕ) : ZMod 16969) = (11 : ZMod 16969) ^ 595 ∧
     1 < Nat.gcd (half - 1) 16969 ∧
     Nat.gcd (half - 1) 16969 < 16969 ∧
     Nat.gcd (half - 1) 16969 = 239) := by
  have h1190 : ((powModFuel 16969 11 11 1190 : ℕ) : ZMod 16969) = (11 : ZMod 16969) ^ 1190 :=
    powModFuel_spec 16969 11 11 1190 (by norm_num)
  have h1190_val : powModFuel 16969 11 11 1190 = 1 := by decide
  have h595 : ((powModFuel 16969 11 10 595 : ℕ) : ZMod 16969) = (11 : ZMod 16969) ^ 595 :=
    powModFuel_spec 16969 11 10 595 (by norm_num)
  refine ⟨?_, h595, ?_, ?_, ?_⟩
  · rw [← h1190, h1190_val]; rfl
  · decide
  · decide
  · decide

/-! ### 4. Exact `k = 2` Prime-Tuple Collision & `2k`-th Moment Instantiation -/

/-- **Concrete `k = 2` Prime-Tuple Collision Verification (`P = {2, 3, 5}`):**
    Exact collision count is `15` (`3` squares with multiplicity `1` + `3` distinct products
    with multiplicity `2`: `3 · 1² + 3 · 2² = 15`), strictly below `2! · 3² = 18`. -/
theorem witness_collision_count_235_k2 :
    primeCollisionCount ({2, 3, 5} : Finset ℕ) 2 = 15 ∧
    primeCollisionCount ({2, 3, 5} : Finset ℕ) 2 < Nat.factorial 2 * ({2, 3, 5} : Finset ℕ).card ^ 2 := by
  constructor <;> decide

/-- **Concrete Instantiation of Headline `dirichlet_moment_2k_bound` at `N = 77, X = 5, k = 2, P = {2, 3, 5}`:**
    Confirms non-vacuity of all hypotheses (`5² = 25 < 77`, primes coprime to `77`) and
    yields `∑ χ mod 77, (‖∑ p ∈ {2,3,5}, χ p‖ / 3)^4 ≤ 40 / 3`. -/
theorem witness_moment_2k_77_235 :
    ∑ χ : DirichletCharacter ℂ 77,
      (‖∑ p ∈ ({2, 3, 5} : Finset ℕ), χ (p : ZMod 77)‖ / (({2, 3, 5} : Finset ℕ).card : ℝ)) ^ (2 * 2) ≤
      (40 : ℝ) / 3 := by
  have h := dirichlet_moment_2k_bound (N := 77) (X := 5) (k := 2) (by norm_num)
    ({2, 3, 5} : Finset ℕ) (by decide) (by decide) (by decide) (by decide)
  have htot : Nat.totient 77 = 60 := by decide
  have hcard : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  have hfac : Nat.factorial 2 = 2 := by decide
  rw [htot, hcard, hfac] at h
  rw [hcard]
  norm_num at h ⊢
  linarith

/-! ### 5. Complete `#print axioms` Audit Across All 4 Pillars (36 Headline Theorems) -/

-- Pillar 1: 5-Line Zero-L-Function 2k-th Moment Lemma & Pilatte Lemma 3.4
#print axioms RegevQuantum.multiset_prime_prod_eq
#print axioms RegevQuantum.prime_tuple_prod_eq_iff_perm
#print axioms RegevQuantum.card_prime_tuple_collisions_le
#print axioms RegevQuantum.prod_zmod_eq_implies_nat_eq
#print axioms RegevQuantum.dirichlet_moment_2k_exact_eq
#print axioms RegevQuantum.dirichlet_moment_2k_bound
#print axioms RegevQuantum.badChars_card_le
#print axioms RegevQuantum.pilatte_lemma_3_4_bound

-- Pillar 2: Discrete Gaussian Positivity, L^1 Markov Decoupling, Lemma 3.8 & Banaszczyk Transfer
#print axioms RegevQuantum.summable_int_exp_neg_sq
#print axioms RegevQuantum.gaussDual_pos
#print axioms RegevQuantum.gaussPrimal_le_zero
#print axioms RegevQuantum.gaussDual_off_zero_le
#print axioms RegevQuantum.expect_prod_eq_pow_expect
#print axioms RegevQuantum.l1_markov_decoupling_prob
#print axioms RegevQuantum.l1_markov_decoupling_exists
#print axioms RegevQuantum.sublattice_trivial_of_nontrivial_sum_lt_one
#print axioms RegevQuantum.injective_binomial_tail_le
#print axioms RegevQuantum.l1_geom_tail_eq
#print axioms RegevQuantum.covering_radius_to_span_top
#print axioms RegevQuantum.covering_radius_to_linIndep_short_vectors

-- Pillar 3: Tight 3-Way Barrier, Rebalanced Tradeoffs, Obstruction B, L^1 Constants & RV Identity
#print axioms RegevQuantum.three_way_barrier_sq
#print axioms RegevQuantum.three_way_barrier_rpow
#print axioms RegevQuantum.rebalanced_achieves_barrier
#print axioms RegevQuantum.obstruction_b_regev_eps_blocked
#print axioms RegevQuantum.l1_basis_exponent_lower_bound_two
#print axioms RegevQuantum.l1_explicit_params_valid
#print axioms RegevQuantum.rv_inverse_bit_product
#print axioms RegevQuantum.blocked_product_factorization
#print axioms RegevQuantum.vkg_mask_tv_error_after_stripping

-- Pillar 4: Concrete Kernel-Checked Witnesses
#print axioms RegevQuantum.witness_lattice_15
#print axioms RegevQuantum.witness_lattice_21
#print axioms RegevQuantum.witness_lattice_77
#print axioms RegevQuantum.witness_qr_adversary_16969_lockout
#print axioms RegevQuantum.witness_qr_adversary_16969_adjoin_11_splits
#print axioms RegevQuantum.witness_collision_count_235_k2
#print axioms RegevQuantum.witness_moment_2k_77_235

end RegevQuantum
