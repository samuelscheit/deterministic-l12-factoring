/-
  PrimeRoot/ShiftSpectral.lean
  ====================================================================
  Module 4 of Paper #5 (`PrimeRoot.*`):
  Spectral Theory of the Weighted `+1`-Shift `T_{+1}`, Finite-Rank
  `B`-Smooth Størmer Compressions, Path-Graph Adjacency Spectrum and
  `B = 5` Level Crossing, Infinite Prime-Bipartition Cauchy Entanglement,
  Unconditional LTE Curvature `κ_+(2^{3^{m-1}}) > 1`, and Coulomb–Rydberg
  Triangle-Tent Variational Positivity.

  Headline Theorems (Table 6 of Paper #5):
    1. `shift_unitary_equivalence`: under `(U f)(n) = n^{-σ/2} f(n)`,
       `(U T_{+1} U^{-1} g)(n) = (1 + 1/n)^{σ/2} g(n + 1)` and at `σ = 2`
       the Hilbert–Schmidt defect satisfies `‖K₂‖_{HS}² = ∑_{n≥1} n^{-2} = π²/6`.
    2. `smooth_compression_nilpotent`: for `B ≥ 2` and `q = p_{r+1}` the
       smallest prime `> B`, `T_{+1}^{(B)}` has exact nilpotency index `q - 1`
       (`(T_{+1}^{(B)})^{q-1} = 0` and `(T_{+1}^{(B)})^{q-2} ≠ 0`).
    3. `smooth_singular_values`: `(T_{+1}^{(B)})^* T_{+1}^{(B)}` is diagonal
       in the `B`-smooth orthonormal basis with exact singular values
       `(1 + 1/n)^{σ/2}` on active Størmer edges `n ∈ E_B`.
    4. `stormer_adjacency_spectral_radius`: exact path-graph `P_m` eigenvalues
       `2 cos(π ℓ / (m + 1))`, exact Rayleigh spectral-radius bound
       `ρ(P_m) = 2 cos(π / (m + 1))` (hence `ρ(G_B) = 2 cos(π / p_{r+1})`),
       and the `B = 5` level crossing `√2 > 2 cos(2π / 7)`.
    5. `cauchy_bipartition_entanglement`: Cauchy's determinant identity
       `det((a_i b_j + 1)^{-1}) ≠ 0` for strictly increasing positive
       sequences, proving arbitrarily large nonvanishing Schmidt minors across
       every infinite prime bipartition `ℙ = A ⊔ B`.
    6. `lte_curvature_gt_one`: for `n_m = 2^{3^{m-1}}`, exact LTE
       `3^m ∥ (n_m + 1)` for all `m ≥ 1`, and `rad(n_m (n_m + 1)) < n_m + 1`,
       hence `κ_+(n_m) > 1` for every `m ≥ 2`.
    Bonus: `jacobi_tent_variational_pos`: exact triangle-tent variational
       positivity `⟨ψ_M, (J_σ - 2) ψ_M⟩ > 0` for all `σ > 0` and even
       `M > 36 / σ + 2`, proving infinitely many bound states of `H_∞^{(σ)}`.
-/
module

public import PrimeRoot.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators Matrix Classical

namespace PrimeRoot

/-! ### 1. Headline Theorem 1: Unitary Equivalence & Hilbert–Schmidt Defect `π² / 6` -/

/-- The unweighted `+1`-shift `(T_{+1} f)(n) = f(n + 1)`. -/
def T_shift (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n + 1)

/-- The unitary diagonal weight map `(U_σ f)(n) = n^{-σ/2} f(n)`. -/
noncomputable def U_weight (σ : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-σ / 2) * f n

/-- The inverse unitary diagonal weight map `(U_σ^{-1} g)(n) = n^{σ/2} g(n)`. -/
noncomputable def U_weight_inv (σ : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (σ / 2) * g n

/-- **Headline Theorem 1 (`shift_unitary_equivalence`):**
    1. `U_σ` and `U_σ^{-1}` are inverse isometries between `ℓ²(ℕ_{>0}, n^{-σ})`
       and `ℓ²(ℕ_{>0})` (pointwise `(U_σ f n)² = (f n)² * n^{-σ}`);
    2. For every `σ : ℝ`, `g : ℕ → ℝ`, and `n ≥ 1`,
         `(U_σ T_{+1} U_σ^{-1} g)(n) = (1 + 1 / n)^{σ/2} g(n + 1)`;
    3. At `σ = 2`, the Hilbert–Schmidt squared norm of the defect `K₂ = U₂ T_{+1} U₂^{-1} - S*`
       equals `∑_{n=1}^∞ ((1 + 1/n) - 1)² = ∑_{n=1}^∞ 1/n² = π² / 6`. -/
theorem shift_unitary_equivalence :
    (∀ (σ : ℝ) (f : ℕ → ℝ) (n : ℕ), 1 ≤ n →
      U_weight σ (U_weight_inv σ f) n = f n ∧
      U_weight_inv σ (U_weight σ f) n = f n ∧
      (U_weight σ f n) ^ 2 = (f n) ^ 2 * (n : ℝ) ^ (-σ)) ∧
    (∀ (σ : ℝ) (g : ℕ → ℝ) (n : ℕ), 1 ≤ n →
      U_weight σ (T_shift (U_weight_inv σ g)) n =
        (1 + (1 : ℝ) / (n : ℝ)) ^ (σ / 2) * g (n + 1)) ∧
    HasSum (fun n : ℕ => if n = 0 then (0 : ℝ)
        else ((1 + (1 : ℝ) / (n : ℝ)) ^ ((2 : ℝ) / 2) - 1) ^ 2)
      (Real.pi ^ 2 / 6) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ f n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨?_, ?_, ?_⟩
    · simp only [U_weight, U_weight_inv, ← mul_assoc, ← Real.rpow_add hn_pos]
      have h0 : -σ / 2 + σ / 2 = 0 := by ring
      rw [h0, Real.rpow_zero, one_mul]
    · simp only [U_weight, U_weight_inv, ← mul_assoc, ← Real.rpow_add hn_pos]
      have h0 : σ / 2 + -σ / 2 = 0 := by ring
      rw [h0, Real.rpow_zero, one_mul]
    · simp only [U_weight, mul_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have h2 : -σ / 2 * (2 : ℕ) = -σ := by push_cast; ring
      rw [h2, mul_comm]
  · intro σ g n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [U_weight, T_shift, U_weight_inv, ← mul_assoc]
    congr 1
    have hdiv : (1 : ℝ) + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    rw [hdiv, Real.div_rpow hn1_pos.le hn_pos.le, show -σ / 2 = -(σ / 2) by ring,
        Real.rpow_neg hn_pos.le, inv_mul_eq_div]
  · have hzeta := hasSum_zeta_two
    refine hzeta.congr_fun fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      have h1 : (2 : ℝ) / 2 = 1 := by norm_num
      rw [h1, Real.rpow_one, add_sub_cancel_left, div_pow, one_pow]

/-! ### 2. Headline Theorems 2 & 3: `B`-Smooth Compression Nilpotency & Singular Values -/

/-- A positive integer `n` is `B`-smooth iff every prime divisor `p ∣ n` satisfies `p ≤ B`. -/
def IsBSmooth (B n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ B

/-- Active Størmer edge predicate `n ∈ E_B`: both `n` and `n + 1` are `B`-smooth. -/
def IsStormerEdge (B n : ℕ) : Prop :=
  IsBSmooth B n ∧ IsBSmooth B (n + 1)

/-- Standard orthonormal basis vector `δ_k` on `ℕ`. -/
def deltaVec (k : ℕ) : ℕ → ℝ :=
  fun n => if n = k then 1 else 0

/-- The `B`-smooth compression `T_{+1}^{(B)}` in the orthonormal basis. -/
noncomputable def T_smooth (B : ℕ) (σ : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if IsStormerEdge B n then (1 + (1 : ℝ) / (n : ℝ)) ^ (σ / 2) * f (n + 1) else 0

/-- The adjoint `(T_{+1}^{(B)})^*` in the orthonormal basis. -/
noncomputable def T_smooth_adj (B : ℕ) (σ : ℝ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if 1 ≤ m ∧ IsStormerEdge B (m - 1) then
    (1 + (1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (σ / 2) * f (m - 1)
  else 0

private theorem T_smooth_iterate_smooth (B : ℕ) (σ : ℝ) (k : ℕ) :
    ∀ (f : ℕ → ℝ) (n : ℕ),
      (∀ j : ℕ, j ≤ k → IsBSmooth B (n + j)) →
        (T_smooth B σ)^[k] f n = (((n + k : ℕ) : ℝ) / (n : ℝ)) ^ (σ / 2) * f (n + k) := by
  induction k with
  | zero =>
    intro f n h
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h 0 (le_refl 0)).1
    simp [div_self hn_pos.ne']
  | succ k ih =>
    intro f n h
    rw [Function.iterate_succ_apply']
    have hedge : IsStormerEdge B n := ⟨h 0 (by omega), h 1 (by omega)⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hedge.1.1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [T_smooth, hedge, ↓reduceIte]
    have ih' := ih f (n + 1) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show n + 1 + j = n + (j + 1) by omega])
    rw [ih', ← mul_assoc]
    have hadd : n + 1 + k = n + (k + 1) := by omega
    rw [hadd]
    congr 1
    have h1 : (1 : ℝ) + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    rw [h1, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [hn_pos.ne', hn1_pos.ne']

private theorem T_smooth_iterate_eq_zero_of_gap (B : ℕ) (σ : ℝ) (k : ℕ) :
    ∀ (f : ℕ → ℝ) (n : ℕ),
      (∃ j : ℕ, j ≤ k + 1 ∧ ¬ IsBSmooth B (n + j)) →
        (T_smooth B σ)^[k + 1] f n = 0 := by
  induction k with
  | zero =>
    intro f n ⟨j, hj, hnot⟩
    rw [Function.iterate_one]
    unfold T_smooth
    have hne : ¬ IsStormerEdge B n := by
      intro hedge
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · exact hnot (by simpa using hedge.1)
      · exact hnot hedge.2
    simp [hne]
  | succ k ih =>
    intro f n ⟨j, hj, hnot⟩
    rw [Function.iterate_succ_apply']
    by_cases hedge : IsStormerEdge B n
    · simp only [T_smooth, hedge, ↓reduceIte]
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0; exact hnot (by simpa using hedge.1)
      have hih : (T_smooth B σ)^[k + 1] f (n + 1) = 0 :=
        ih f (n + 1) ⟨j - 1, by omega, by rwa [show n + 1 + (j - 1) = n + j by omega]⟩
      rw [hih, mul_zero]
    · simp [T_smooth, hedge]

/-- **Headline Theorem 2 (`smooth_compression_nilpotent`):**
    For any smoothness bound `B ≥ 2` and `q = p_{r+1}` the smallest prime strictly
    greater than `B`, the `B`-smooth compression `T_{+1}^{(B)}` has exact nilpotency
    index `q - 1`:
      - `(T_{+1}^{(B)})^{q - 1} = 0` identically (every `q` consecutive integers
        contain a multiple of `q`);
      - `(T_{+1}^{(B)})^{q - 2} ≠ 0` (the initial chain `{1, …, q - 1}` is `B`-smooth). -/
theorem smooth_compression_nilpotent (B q : ℕ) (σ : ℝ)
    (hB : 2 ≤ B) (hq_prime : Nat.Prime q) (hBq : B < q)
    (hq_min : ∀ p : ℕ, Nat.Prime p → B < p → q ≤ p) :
    (∀ (f : ℕ → ℝ) (n : ℕ), (T_smooth B σ)^[q - 1] f n = 0) ∧
    (∃ (f : ℕ → ℝ) (n : ℕ), (T_smooth B σ)^[q - 2] f n ≠ 0) := by
  have hq3 : 3 ≤ q := by omega
  constructor
  · intro f n
    have hq_succ : q - 1 = (q - 2) + 1 := by omega
    rw [hq_succ]
    refine T_smooth_iterate_eq_zero_of_gap B σ (q - 2) f n ?_
    by_cases hn : n = 0
    · refine ⟨0, by omega, ?_⟩
      subst hn
      intro h; exact lt_irrefl 0 h.1
    · set j : ℕ := (q - n % q) % q
      refine ⟨j, ?_, ?_⟩
      · have : j < q := Nat.mod_lt _ hq_prime.pos
        omega
      · intro hsm
        have hdvd : q ∣ (n + j) := by
          apply Nat.dvd_of_mod_eq_zero
          by_cases hm : n % q = 0
          · have hj0 : j = 0 := by simp [j, hm]
            rw [hj0, add_zero, hm]
          · have hlt : n % q < q := Nat.mod_lt n hq_prime.pos
            have hj_eq : j = q - n % q := Nat.mod_eq_of_lt (by omega)
            rw [hj_eq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : q - n % q < q)]
            have : n % q + (q - n % q) = q := by omega
            rw [this, Nat.mod_self]
        have hle := hsm.2 q hq_prime hdvd
        omega
  · refine ⟨deltaVec (q - 1), 1, ?_⟩
    have hall : ∀ j : ℕ, j ≤ q - 2 → IsBSmooth B (1 + j) := by
      intro j hj
      refine ⟨by omega, fun p hp hdvd => ?_⟩
      have hple : p ≤ 1 + j := Nat.le_of_dvd (by omega) hdvd
      by_contra hgt
      push Not at hgt
      have := hq_min p hp hgt
      omega
    rw [T_smooth_iterate_smooth B σ (q - 2) (deltaVec (q - 1)) 1 hall]
    have h1q : 1 + (q - 2) = q - 1 := by omega
    rw [h1q]
    simp only [deltaVec, ↓reduceIte, mul_one, Nat.cast_one, div_one]
    have hpos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (Real.rpow_pos_of_pos hpos (σ / 2)).ne'

/-- **Headline Theorem 3 (`smooth_singular_values`):**
    1. Adjoint pairing: `f(n) * (T_{+1}^{(B)} g)(n) = (T_{+1}^{(B)*} f)(n + 1) * g(n + 1)`;
    2. `(T_{+1}^{(B)})^* T_{+1}^{(B)}` is diagonal on the orthonormal basis `{δ_m}`:
       for every active Størmer edge `n ∈ E_B`, `δ_{n+1}` is an eigenvector with
       eigenvalue `(1 + 1/n)^σ` (singular value `(1 + 1/n)^{σ/2}`), and all other
       basis vectors lie in the kernel. -/
theorem smooth_singular_values (B : ℕ) (σ : ℝ) :
    (∀ (f g : ℕ → ℝ) (n : ℕ),
      f n * T_smooth B σ g n = T_smooth_adj B σ f (n + 1) * g (n + 1)) ∧
    (∀ (f : ℕ → ℝ) (m : ℕ),
      T_smooth_adj B σ (T_smooth B σ f) m =
        if 1 ≤ m ∧ IsStormerEdge B (m - 1) then
          (1 + (1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ σ * f m
        else 0) ∧
    (∀ n : ℕ, IsStormerEdge B n →
      T_smooth_adj B σ (T_smooth B σ (deltaVec (n + 1))) =
        fun m => ((1 + (1 : ℝ) / (n : ℝ)) ^ (σ / 2)) ^ 2 * deltaVec (n + 1) m) ∧
    (∀ m : ℕ, ¬ (1 ≤ m ∧ IsStormerEdge B (m - 1)) →
      T_smooth_adj B σ (T_smooth B σ (deltaVec m)) = 0) := by
  have hdiag : ∀ (f : ℕ → ℝ) (m : ℕ),
      T_smooth_adj B σ (T_smooth B σ f) m =
        if 1 ≤ m ∧ IsStormerEdge B (m - 1) then
          (1 + (1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ σ * f m
        else 0 := by
    intro f m
    unfold T_smooth_adj
    split_ifs with h
    · rcases h with ⟨hm1, hedge⟩
      simp only [T_smooth, hedge, ↓reduceIte, Nat.sub_add_cancel hm1, ← mul_assoc]
      congr 1
      have hpos : (0 : ℝ) < 1 + 1 / ((m - 1 : ℕ) : ℝ) := by
        have h0 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hedge.1.1
        positivity
      rw [← Real.rpow_add hpos]
      congr 1; ring
    · rfl
  refine ⟨?_, hdiag, ?_, ?_⟩
  · intro f g n
    simp only [T_smooth, T_smooth_adj, Nat.add_sub_cancel, show 1 ≤ n + 1 by omega, true_and]
    split_ifs <;> ring
  · intro n hedge
    ext m
    rw [hdiag (deltaVec (n + 1)) m]
    by_cases hm : m = n + 1
    · subst hm
      simp only [show 1 ≤ n + 1 by omega, Nat.add_sub_cancel, hedge, and_self, ↓reduceIte,
        deltaVec, mul_one]
      have hpos : (0 : ℝ) < 1 + 1 / (n : ℝ) := by
        have h0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hedge.1.1
        positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      congr 1; push_cast; ring
    · simp only [deltaVec, hm, ↓reduceIte, mul_zero, ite_self]
  · intro m hnot
    ext k
    rw [hdiag (deltaVec m) k]
    simp only [Pi.zero_apply]
    by_cases hk : k = m
    · subst hk; simp [hnot]
    · simp [deltaVec, hk]

/-! ### 3. Headline Theorem 4: Path-Graph Adjacency Spectrum & `B = 5` Level Crossing -/

/-- The `m × m` adjacency matrix of the path graph `P_m`. -/
def pathAdj (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- Exact Chebyshev sine eigenvector `v_ℓ(i) = sin((i + 1) ℓ π / (m + 1))` of `P_m`. -/
noncomputable def pathEigvec (m ℓ : ℕ) : Fin m → ℝ :=
  fun i => Real.sin (((i.val + 1 : ℕ) : ℝ) * (ℓ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))

private theorem pathAdj_mulVec_apply (m : ℕ) (v : Fin m → ℝ) (i : Fin m) :
    (pathAdj m).mulVec v i =
      (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, pathAdj, Matrix.of_apply]
  have hsplit : ∀ j : Fin m,
      (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0) * v j =
      (if j.val + 1 = i.val then v j else 0) + (if i.val + 1 = j.val then v j else 0) := by
    intro j
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ (j.val + 1 = i.val) := by omega
      simp [h1, h2]
    · by_cases h2 : j.val + 1 = i.val
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : 0 < i.val
    · simp only [hi, ↓reduceDIte]
      let p : Fin m := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single p]
      · simp [p]; omega
      · intro j _ hjp
        have hjne : j.val + 1 ≠ i.val := by
          intro heq; exact hjp (Fin.ext (by simp [p]; omega))
        simp [hjne]
      · intro h; exact absurd (Finset.mem_univ p) h
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : j.val + 1 ≠ i.val := by omega
      simp [this]
  · by_cases hi : i.val + 1 < m
    · simp only [hi, ↓reduceDIte]
      let q : Fin m := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single q]
      · simp [q]
      · intro j _ hjq
        have hjne : i.val + 1 ≠ j.val := by
          intro heq; exact hjq (Fin.ext (by simp [q]; omega))
        simp [hjne]
      · intro h; exact absurd (Finset.mem_univ q) h
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : i.val + 1 ≠ j.val := by omega
      simp [this]

private theorem pathAdj_eigvec (m ℓ : ℕ) (hm : 1 ≤ m) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    (pathAdj m).mulVec (pathEigvec m ℓ) =
      (2 * Real.cos ((ℓ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) • (pathEigvec m ℓ) ∧
    pathEigvec m ℓ ≠ 0 := by
  set θ : ℝ := (ℓ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)
  constructor
  · ext i
    rw [pathAdj_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hleft : (if h : 0 < i.val then pathEigvec m ℓ ⟨i.val - 1, by omega⟩ else 0) =
        Real.sin ((i.val : ℝ) * θ) := by
      by_cases hi : 0 < i.val
      · simp only [hi, ↓reduceDIte]
        unfold pathEigvec
        congr 1
        have h1 : ((i.val - 1 + 1 : ℕ) : ℝ) = (i.val : ℝ) := by
          rw [Nat.sub_add_cancel hi]
        rw [h1]; simp only [θ]; ring
      · simp only [hi, ↓reduceDIte]
        have hi0 : i.val = 0 := by omega
        simp [hi0]
    have hright : (if h : i.val + 1 < m then pathEigvec m ℓ ⟨i.val + 1, h⟩ else 0) =
        Real.sin (((i.val + 2 : ℕ) : ℝ) * θ) := by
      by_cases hi : i.val + 1 < m
      · simp only [hi, ↓reduceDIte]
        unfold pathEigvec
        congr 1
        simp only [θ]; push_cast; ring
      · simp only [hi, ↓reduceDIte]
        have him : i.val + 2 = m + 1 := by omega
        have hm10 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : ((i.val + 2 : ℕ) : ℝ) * θ = (ℓ : ℝ) * Real.pi := by
          rw [him]; simp only [θ]; field_simp [hm10]
        rw [harg, Real.sin_nat_mul_pi]
    rw [hleft, hright]
    have hmid : pathEigvec m ℓ i = Real.sin (((i.val + 1 : ℕ) : ℝ) * θ) := by
      unfold pathEigvec; congr 1; simp only [θ]; ring
    rw [hmid]
    have ha1 : (i.val : ℝ) * θ = ((i.val + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have ha2 : ((i.val + 2 : ℕ) : ℝ) * θ = ((i.val + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    rw [ha1, ha2, Real.sin_sub, Real.sin_add]
    ring
  · intro h0
    have hval := congr_fun h0 ⟨0, hm⟩
    simp only [pathEigvec, Pi.zero_apply, zero_add, Nat.cast_one, one_mul] at hval
    have hpos : 0 < (ℓ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) := by
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpi := Real.pi_pos
      positivity
    have hlt : (ℓ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) < Real.pi := by
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_iff₀ hmpos]
      have hℓlt : (ℓ : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ < m + 1)
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hval

/-- Exact Rayleigh spectral-radius bound for `P_m`:
    `|⟨v, A(P_m) v⟩| ≤ 2 cos(π / (m + 1)) ‖v‖²` for every `v : Fin m → ℝ`. -/
private theorem pathAdj_rayleigh_bound (m : ℕ) (hm : 1 ≤ m) (v : Fin m → ℝ) :
    |dotProduct v ((pathAdj m).mulVec v)| ≤
      2 * Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) * dotProduct v v := by
  let u := pathEigvec m 1
  set lam : ℝ := 2 * Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ))
  have hu_pos : ∀ i : Fin m, 0 < u i := by
    intro i
    unfold u pathEigvec
    have hpos : 0 < ((i.val + 1 : ℕ) : ℝ) * (1 : ℕ) * Real.pi / ((m + 1 : ℕ) : ℝ) := by
      have hi_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpi := Real.pi_pos
      positivity
    have hlt : ((i.val + 1 : ℕ) : ℝ) * (1 : ℕ) * Real.pi / ((m + 1 : ℕ) : ℝ) < Real.pi := by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_iff₀ hm_pos]
      have hilt : ((i.val + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i.val + 1 < m + 1)
      simp only [Nat.cast_one, mul_one]
      nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hu_eig : (pathAdj m).mulVec u = lam • u := by
    simpa [u, lam] using (pathAdj_eigvec m 1 hm (le_refl 1) hm).1
  -- Pointwise AM-GM weighted by u: A_{ij} |v_i v_j| ≤ A_{ij} * ((u_j / u_i) v_i^2 + (u_i / u_j) v_j^2) / 2
  have hstep1 : |dotProduct v ((pathAdj m).mulVec v)| ≤
      ∑ i : Fin m, ∑ j : Fin m, pathAdj m i j * |v i * v j| := by
    have hexp : dotProduct v ((pathAdj m).mulVec v) =
        ∑ i : Fin m, ∑ j : Fin m, pathAdj m i j * (v i * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    calc
      |∑ i : Fin m, ∑ j : Fin m, pathAdj m i j * (v i * v j)|
          ≤ ∑ i : Fin m, |∑ j : Fin m, pathAdj m i j * (v i * v j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |pathAdj m i j * (v i * v j)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, ∑ j : Fin m, pathAdj m i j * |v i * v j| := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hnn : 0 ≤ pathAdj m i j := by unfold pathAdj; simp; split_ifs <;> norm_num
            rw [abs_mul, abs_of_nonneg hnn]
  have hstep2 : ∑ i : Fin m, ∑ j : Fin m, pathAdj m i j * |v i * v j| ≤
      ∑ i : Fin m, ∑ j : Fin m,
        pathAdj m i j * (((u j / u i) * v i ^ 2 + (u i / u j) * v j ^ 2) / 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hnn : 0 ≤ pathAdj m i j := by unfold pathAdj; simp; split_ifs <;> norm_num
    refine mul_le_mul_of_nonneg_left ?_ hnn
    have hui := hu_pos i
    have huj := hu_pos j
    have hsq : 0 ≤ (u j * |v i| - u i * |v j|) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (u j * |v i| - u i * |v j|) ^ 2 / (2 * u i * u j) :=
      div_nonneg hsq (by positivity)
    have hident : (u j * |v i| - u i * |v j|) ^ 2 / (2 * u i * u j) =
        ((u j / u i) * v i ^ 2 + (u i / u j) * v j ^ 2) / 2 - |v i * v j| := by
      rw [abs_mul, ← sq_abs (v i), ← sq_abs (v j)]
      field_simp [hui.ne', huj.ne']
      ring
    linarith
  have hsym : ∀ i j : Fin m, pathAdj m i j = pathAdj m j i := by
    intro i j; unfold pathAdj; simp [or_comm]
  have hstep3 : ∑ i : Fin m, ∑ j : Fin m,
        pathAdj m i j * (((u j / u i) * v i ^ 2 + (u i / u j) * v j ^ 2) / 2) =
      lam * dotProduct v v := by
    have hsplit : ∑ i : Fin m, ∑ j : Fin m,
        pathAdj m i j * (((u j / u i) * v i ^ 2 + (u i / u j) * v j ^ 2) / 2) =
        (∑ i : Fin m, ∑ j : Fin m, pathAdj m i j * (u j / u i) * v i ^ 2) / 2 +
        (∑ i : Fin m, ∑ j : Fin m, pathAdj m i j * (u i / u j) * v j ^ 2) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hswap : (∑ i : Fin m, ∑ j : Fin m, pathAdj m i j * (u i / u j) * v j ^ 2) =
        (∑ i : Fin m, ∑ j : Fin m, pathAdj m i j * (u j / u i) * v i ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
    rw [hsplit, hswap, add_halves]
    have hrow : ∀ i : Fin m,
        (∑ j : Fin m, pathAdj m i j * (u j / u i) * v i ^ 2) = lam * (v i * v i) := by
      intro i
      have hui := (hu_pos i).ne'
      have hmul := congr_fun hu_eig i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmul
      calc
        ∑ j : Fin m, pathAdj m i j * (u j / u i) * v i ^ 2
            = (∑ j : Fin m, pathAdj m i j * u j) * (v i ^ 2 / u i) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (lam * u i) * (v i ^ 2 / u i) := by rw [hmul]
        _ = lam * (v i * v i) := by field_simp [hui]
    simp_rw [hrow, ← Finset.mul_sum, dotProduct]
  linarith

/-- **Headline Theorem 4 (`stormer_adjacency_spectral_radius`):**
    1. Exact path-graph `P_m` eigenvalues `2 cos(π ℓ / (m + 1))` (`1 ≤ ℓ ≤ m`);
    2. Exact spectral radius `ρ(P_m) = 2 cos(π / (m + 1))` (Rayleigh upper bound
       + attained at `ℓ = 1`, monotone in `m`, yielding `ρ(G_B) = 2 cos(π / p_{r+1})`);
    3. The `B = 5` Størmer level crossing: `{1..6}` and `{8..10}` are 5-smooth
       (with `7` and `11` non-5-smooth), and the secondary chain `{8, 9, 10}`
       top eigenvalue `2 cos(π / 4) = √2` strictly exceeds `2 cos(2π / 7)`. -/
theorem stormer_adjacency_spectral_radius :
    (∀ (m ℓ : ℕ), 1 ≤ m → 1 ≤ ℓ → ℓ ≤ m →
      (pathAdj m).mulVec (pathEigvec m ℓ) =
        (2 * Real.cos ((ℓ : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))) • (pathEigvec m ℓ) ∧
      pathEigvec m ℓ ≠ 0) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ v : Fin m → ℝ,
      |dotProduct v ((pathAdj m).mulVec v)| ≤
        2 * Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) * dotProduct v v) ∧
    (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ ≤ m₂ →
      2 * Real.cos (Real.pi / ((m₁ + 1 : ℕ) : ℝ)) ≤
        2 * Real.cos (Real.pi / ((m₂ + 1 : ℕ) : ℝ))) ∧
    ((∀ k ∈ Finset.Icc 1 6, IsBSmooth 5 k) ∧ ¬ IsBSmooth 5 7 ∧
     (∀ k ∈ Finset.Icc 8 10, IsBSmooth 5 k) ∧ ¬ IsBSmooth 5 11 ∧
     2 * Real.cos (Real.pi / 4) = Real.sqrt 2 ∧
     2 * Real.cos (2 * Real.pi / 7) < Real.sqrt 2) := by
  refine ⟨fun m ℓ hm hℓ1 hℓm => pathAdj_eigvec m ℓ hm hℓ1 hℓm,
          fun m hm v => pathAdj_rayleigh_bound m hm v, ?_, ?_⟩
  · -- Monotonicity in m
    intro m₁ m₂ hm₁ hle
    have hanti := Real.strictAntiOn_cos.antitoneOn
    have hm₁_pos : (0 : ℝ) < ((m₁ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm₂_pos : (0 : ℝ) < ((m₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hleR : ((m₁ + 1 : ℕ) : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m₁ + 1 ≤ m₂ + 1)
    have hdiv : Real.pi / ((m₂ + 1 : ℕ) : ℝ) ≤ Real.pi / ((m₁ + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hm₁_pos hleR
    have hmem₁ : Real.pi / ((m₁ + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hm₁_pos]
      have : (1 : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₁ + 1)
      nlinarith [Real.pi_pos]
    have hmem₂ : Real.pi / ((m₂ + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hm₂_pos]
      have : (1 : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₂ + 1)
      nlinarith [Real.pi_pos]
    linarith [hanti hmem₂ hmem₁ hdiv]
  · -- B = 5 level crossing
    have hsm_check : ∀ k : ℕ, 0 < k → (∀ p : ℕ, Nat.Prime p → p ∣ k → p ≤ 5) → IsBSmooth 5 k :=
      fun _ h1 h2 => ⟨h1, h2⟩
    have h16 : ∀ k ∈ Finset.Icc 1 6, IsBSmooth 5 k := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, fun p hp hd => absurd hd hp.not_dvd_one⟩
      · exact ⟨by norm_num, fun p _ hd => by have := Nat.le_of_dvd (by norm_num) hd; omega⟩
      · exact ⟨by norm_num, fun p _ hd => by have := Nat.le_of_dvd (by norm_num) hd; omega⟩
      · exact ⟨by norm_num, fun p _ hd => by have := Nat.le_of_dvd (by norm_num) hd; omega⟩
      · exact ⟨by norm_num, fun p _ hd => by have := Nat.le_of_dvd (by norm_num) hd; omega⟩
      · exact ⟨by norm_num, fun p hp hd => by
          have hle := Nat.le_of_dvd (by norm_num) hd
          have hne6 : p ≠ 6 := fun h => absurd (h ▸ hp) (by decide)
          omega⟩
    have hn7 : ¬ IsBSmooth 5 7 := fun h => by
      have := h.2 7 (by decide) (dvd_refl 7); omega
    have h810 : ∀ k ∈ Finset.Icc 8 10, IsBSmooth 5 k := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_cases : k = 8 ∨ k = 9 ∨ k = 10 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · exact ⟨by norm_num, fun p hp hd => by
          have h23 : p ∣ 2 ^ 3 := by simpa using hd
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h23)
          omega⟩
      · exact ⟨by norm_num, fun p hp hd => by
          have h32 : p ∣ 3 ^ 2 := by simpa using hd
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h32)
          omega⟩
      · exact ⟨by norm_num, fun p hp hd => by
          have h10 : p ∣ 2 * 5 := by simpa using hd
          rcases hp.dvd_mul.mp h10 with h2 | h5
          · have := Nat.le_of_dvd (by norm_num) h2; omega
          · have := Nat.le_of_dvd (by norm_num) h5; omega⟩
    have hn11 : ¬ IsBSmooth 5 11 := fun h => by
      have := h.2 11 (by decide) (dvd_refl 11); omega
    have hcos4 : 2 * Real.cos (Real.pi / 4) = Real.sqrt 2 := by
      rw [Real.cos_pi_div_four]; ring
    have hcross : 2 * Real.cos (2 * Real.pi / 7) < Real.sqrt 2 := by
      rw [← hcos4]
      have hlt : Real.cos (2 * Real.pi / 7) < Real.cos (Real.pi / 4) := by
        apply Real.strictAntiOn_cos
        · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
        · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
        · linarith [Real.pi_pos]
      linarith
    exact ⟨h16, hn7, h810, hn11, hcos4, hcross⟩

/-! ### 4. Headline Theorem 5: Cauchy Determinant & Infinite Prime-Bipartition Entanglement -/

/-- Exact Cauchy determinant identity:
    `det((x_i + y_j)⁻¹) * ∏_{i,j} (x_i + y_j) = ∏_{i < j} (x_j - x_i)(y_j - y_i)`. -/
theorem cauchy_det_identity : ∀ (k : ℕ) (x y : Fin k → ℝ), (∀ i j, x i + y j ≠ 0) →
    Matrix.det (Matrix.of fun i j : Fin k => (x i + y j)⁻¹) *
      (∏ i : Fin k, ∏ j : Fin k, (x i + y j)) =
    ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
      (x j - x i) * (y j - y i) := by
  intro k
  induction k with
  | zero =>
    intro x y _
    simp
  | succ k ih =>
    intro x y hxy
    let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j => (x i + y j)⁻¹
    -- Unit lower-triangular row-elimination matrix L (subtracts row 0 from rows i ≥ 1)
    let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j =>
      if i = j then 1 else if j = 0 then -1 else 0
    -- Unit upper-triangular column-elimination matrix R
    let R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j =>
      if i = j then 1 else if i = 0 then -(x 0 + y 0) / (x 0 + y j) else 0
    have hL_det : L.det = 1 := by
      have htri : L.BlockTriangular (fun i : Fin (k + 1) => OrderDual.toDual i) := by
        intro i j hij
        have hlt : i < j := hij
        have hne : i ≠ j := ne_of_lt hlt
        have hj0 : j ≠ 0 := by intro h0; subst h0; exact Fin.not_lt_zero i hlt
        simp [L, hne, hj0]
      rw [Matrix.BlockTriangular.det htri]
      have h1 : ∀ a : (Fin (k + 1))ᵒᵈ, (L.toSquareBlock (fun i => OrderDual.toDual i) a).det = 1 := by
        intro a
        have hsub : (L.toSquareBlock (fun i => OrderDual.toDual i) a) = 1 := by
          ext ⟨i, hi⟩ ⟨j, hj⟩
          have heq : i = j := hi.trans hj.symm
          subst heq
          simp [Matrix.toSquareBlock, L]
        rw [hsub, Matrix.det_one]
      simp [h1]
    have hR_det : R.det = 1 := by
      have htri : R.BlockTriangular id := by
        intro i j hij
        have hne : i ≠ j := ne_of_gt hij
        have hi0 : i ≠ 0 := by intro h0; subst h0; exact Fin.not_lt_zero j hij
        simp [R, hne, hi0]
      rw [Matrix.BlockTriangular.det htri]
      simp [R]
    -- Compute entries of M := L * C * R
    set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := L * C * R
    have hLC_apply : ∀ i j : Fin (k + 1),
        (L * C) i j = if i = 0 then (x 0 + y j)⁻¹ else (x i + y j)⁻¹ - (x 0 + y j)⁻¹ := by
      intro i j
      simp only [Matrix.mul_apply, L, C, Matrix.of_apply]
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp
        · intro r _ hr; simp [hr, hr.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
        have hi_mem : i ∈ Finset.univ.erase (0 : Fin (k + 1)) := by simp [hi]
        rw [Finset.sum_eq_single i]
        · simp [hi]; ring
        · intro r hr hri
          have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
          simp [Ne.symm hri, hr0]
        · intro h; exact absurd hi_mem h
    have hM_row0 : ∀ j : Fin (k + 1), M 0 j = if j = 0 then (x 0 + y 0)⁻¹ else 0 := by
      intro j
      simp only [M, Matrix.mul_apply, hLC_apply 0, ↓reduceIte, R, Matrix.of_apply]
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
        have hj_mem : j ∈ Finset.univ.erase (0 : Fin (k + 1)) := by simp [hj]
        rw [Finset.sum_eq_single j]
        · simp only [Ne.symm hj, ↓reduceIte, mul_one]
          have h00 := hxy 0 0
          have h0j := hxy 0 j
          field_simp [h00, h0j]; ring
        · intro r hr hrj
          have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
          simp [hrj, hr0]
        · intro h; exact absurd hj_mem h
    let dRow : Fin k → ℝ := fun i => (x i.succ - x 0) / (x i.succ + y 0)
    let dCol : Fin k → ℝ := fun j => (y j.succ - y 0) / (x 0 + y j.succ)
    let Ck : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (x i.succ + y j.succ)⁻¹
    have hM_sub : M.submatrix Fin.succ Fin.succ =
        Matrix.diagonal dRow * Ck * Matrix.diagonal dCol := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply, Ck, dRow, dCol,
        Matrix.of_apply, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [M, Matrix.mul_apply, hLC_apply i.succ, Fin.succ_ne_zero, ↓reduceIte, R,
        Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
      have hj_mem : j.succ ∈ Finset.univ.erase (0 : Fin (k + 1)) := by simp
      rw [Finset.sum_eq_single j.succ]
      · simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte, mul_one]
        have h00 := hxy 0 0
        have h0j := hxy 0 j.succ
        have hi0 := hxy i.succ 0
        have hij := hxy i.succ j.succ
        field_simp [h00, h0j, hi0, hij]
        ring
      · intro r hr hrj
        have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
        simp [hrj, hr0]
      · intro h; exact absurd hj_mem h
    -- Expand det M along row 0!
    have hM_det : M.det = (x 0 + y 0)⁻¹ * (∏ i : Fin k, dRow i) * Ck.det * (∏ j : Fin k, dCol j) := by
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp only [Fin.val_zero, pow_zero, one_mul, hM_row0 0, ↓reduceIte, Fin.succAbove_zero]
        have hsub : M.submatrix Fin.succ Fin.succ =
            Matrix.diagonal dRow * Ck * Matrix.diagonal dCol := hM_sub
        rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
        ring
      · intro j _ hj
        simp [hM_row0 j, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hC_det : C.det = M.det := by
      simp only [M, Matrix.det_mul, hL_det, hR_det, one_mul, mul_one]
    -- Apply inductive hypothesis to Ck
    have hih := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun i j => hxy i.succ j.succ)
    -- Split the denominator product ∏_{i,j : Fin (k+1)} (x i + y j)
    have hprod_den : (∏ i : Fin (k + 1), ∏ j : Fin (k + 1), (x i + y j)) =
        (x 0 + y 0) * (∏ j : Fin k, (x 0 + y j.succ)) *
        (∏ i : Fin k, (x i.succ + y 0)) *
        (∏ i : Fin k, ∏ j : Fin k, (x i.succ + y j.succ)) := by
      rw [Fin.prod_univ_succ]
      rw [Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ]
      rw [Finset.prod_mul_distrib]
      ring
    -- Split the numerator product ∏_{i < j} (x j - x i)(y j - y i)
    have hprod_num : (∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i < j),
          (x j - x i) * (y j - y i)) =
        (∏ j : Fin k, (x j.succ - x 0) * (y j.succ - y 0)) *
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (x j.succ - x i.succ) * (y j.succ - y i.succ)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · symm
        refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.pred (ne_of_gt hj), Finset.mem_univ _, Fin.succ_pred _ _⟩
        · intro j _; rfl
      · refine Finset.prod_congr rfl fun i _ => ?_
        symm
        refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact Fin.succ_lt_succ_iff.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj0 : j ≠ 0 := by intro h0; subst h0; exact Fin.not_lt_zero i.succ hj
          refine ⟨j.pred hj0, ?_, Fin.succ_pred _ _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred])
        · intro j _; rfl
    -- Combine algebraically!
    have hrow_prod : (∏ i : Fin k, dRow i) * (∏ i : Fin k, (x i.succ + y 0)) =
        ∏ i : Fin k, (x i.succ - x 0) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [dRow]; field_simp [hxy i.succ 0]
    have hcol_prod : (∏ j : Fin k, dCol j) * (∏ j : Fin k, (x 0 + y j.succ)) =
        ∏ j : Fin k, (y j.succ - y 0) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [dCol]; field_simp [hxy 0 j.succ]
    change C.det * (∏ i : Fin (k + 1), ∏ j : Fin (k + 1), (x i + y j)) = _
    rw [hC_det, hM_det, hprod_den, hprod_num]
    have h00 : (x 0 + y 0)⁻¹ * (x 0 + y 0) = 1 := inv_mul_cancel₀ (hxy 0 0)
    have hCk : Ck.det * (∏ i : Fin k, ∏ j : Fin k, (x i.succ + y j.succ)) =
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (x j.succ - x i.succ) * (y j.succ - y i.succ) := hih
    calc
      (x 0 + y 0)⁻¹ * (∏ i : Fin k, dRow i) * Ck.det * (∏ j : Fin k, dCol j) *
        ((x 0 + y 0) * (∏ j : Fin k, (x 0 + y j.succ)) * (∏ i : Fin k, (x i.succ + y 0)) *
         (∏ i : Fin k, ∏ j : Fin k, (x i.succ + y j.succ)))
          = ((x 0 + y 0)⁻¹ * (x 0 + y 0)) *
            ((∏ i : Fin k, dRow i) * (∏ i : Fin k, (x i.succ + y 0))) *
            ((∏ j : Fin k, dCol j) * (∏ j : Fin k, (x 0 + y j.succ))) *
            (Ck.det * (∏ i : Fin k, ∏ j : Fin k, (x i.succ + y j.succ))) := by ring
      _ = 1 * (∏ i : Fin k, (x i.succ - x 0)) * (∏ j : Fin k, (y j.succ - y 0)) *
            (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
              (x j.succ - x i.succ) * (y j.succ - y i.succ)) := by
            rw [h00, hrow_prod, hcol_prod, hCk]
      _ = (∏ j : Fin k, (x j.succ - x 0) * (y j.succ - y 0)) *
            (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
              (x j.succ - x i.succ) * (y j.succ - y i.succ)) := by
            rw [one_mul, ← Finset.prod_mul_distrib]

/-- **Headline Theorem 5 (`cauchy_bipartition_entanglement`):**
    1. For ANY strictly increasing positive sequences `a₁ < ⋯ < a_k` and `b₁ < ⋯ < b_k`,
       `det((a_i b_j + 1)⁻¹) ≠ 0`;
    2. Consequently, across EVERY infinite prime bipartition `A, B` (`A.Infinite`,
       `B.Infinite`, `Disjoint A B`) and EVERY order `k ≥ 1` and weight `σ : ℝ`,
       there exist `k` `A`-smooth integers `a_1 < ⋯ < a_k` and `k` `B`-smooth
       integers `b_1 < ⋯ < b_k` whose weighted Schmidt minor
       `det(a_i^{-σ/2} b_j^{-σ/2} (a_i b_j + 1)⁻¹)` is strictly nonzero
       (proving infinite Schmidt rank!). -/
theorem cauchy_bipartition_entanglement :
    (∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ i, 0 < a i) → (∀ j, 0 < b j) → StrictMono a → StrictMono b →
      Matrix.det (Matrix.of fun i j : Fin k => (a i * b j + 1)⁻¹) ≠ 0) ∧
    (∀ (A B : Set ℕ), A.Infinite → B.Infinite → Disjoint A B →
      (∀ p ∈ A, Nat.Prime p) → (∀ q ∈ B, Nat.Prime q) →
      ∀ (k : ℕ) (σ : ℝ),
        ∃ (a b : Fin k → ℕ),
          StrictMono a ∧ StrictMono b ∧
          (∀ i, 0 < a i ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a i → p ∈ A) ∧
          (∀ j, 0 < b j ∧ ∀ q : ℕ, Nat.Prime q → q ∣ b j → q ∈ B) ∧
          Matrix.det (Matrix.of fun i j : Fin k =>
            ((a i : ℝ) ^ (-σ / 2)) * ((b j : ℝ) ^ (-σ / 2)) *
              ((a i : ℝ) * (b j : ℝ) + 1)⁻¹) ≠ 0) := by
  have hdet_ne : ∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ i, 0 < a i) → (∀ j, 0 < b j) → StrictMono a → StrictMono b →
      Matrix.det (Matrix.of fun i j : Fin k => (a i * b j + 1)⁻¹) ≠ 0 := by
    intro k a b ha hb ha_mono hb_mono
    let x : Fin k → ℝ := fun i => (a i)⁻¹
    let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (x i + b j)⁻¹
    have hfac : (Matrix.of fun i j : Fin k => (a i * b j + 1)⁻¹) =
        Matrix.diagonal x * C := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, C, x]
      have hai := (ha i).ne'
      have hpos : a i * b j + 1 ≠ 0 := by nlinarith [ha i, hb j]
      have hpos2 : (a i)⁻¹ + b j ≠ 0 := by
        have := ha i; have := hb j; positivity
      have heq : (a i)⁻¹ * ((a i)⁻¹ + b j)⁻¹ = (a i * ((a i)⁻¹ + b j))⁻¹ := by
        rw [mul_inv]
      rw [heq]
      congr 1
      field_simp [hai]
      ring
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ha i).ne') ?_
    have hxy : ∀ i j : Fin k, x i + b j ≠ 0 := fun i j => by
      have : 0 < x i := inv_pos.mpr (ha i)
      linarith [hb j]
    have hc := cauchy_det_identity k x b hxy
    intro h0
    rw [h0, zero_mul] at hc
    have hprod_ne : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (x j - x i) * (b j - b i)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have h1 : x j - x i ≠ 0 := by
        have hlt : a i < a j := ha_mono hij
        have hinv : (a j)⁻¹ < (a i)⁻¹ := inv_strictAnti₀ (ha i) hlt
        simp only [x]; linarith
      have h2 : b j - b i ≠ 0 := by
        have hlt : b i < b j := hb_mono hij
        linarith
      exact mul_ne_zero h1 h2
    exact hprod_ne hc.symm
  refine ⟨hdet_ne, ?_⟩
  intro A B hA_inf hB_inf _ hA_prime hB_prime k σ
  obtain ⟨p, hpA⟩ := hA_inf.nonempty
  obtain ⟨q, hqB⟩ := hB_inf.nonempty
  have hp : Nat.Prime p := hA_prime p hpA
  have hq : Nat.Prime q := hB_prime q hqB
  let a : Fin k → ℕ := fun i => p ^ (i.val + 1)
  let b : Fin k → ℕ := fun j => q ^ (j.val + 1)
  have ha_mono : StrictMono a := fun i j hij =>
    Nat.pow_lt_pow_right hp.one_lt (by omega : i.val + 1 < j.val + 1)
  have hb_mono : StrictMono b := fun i j hij =>
    Nat.pow_lt_pow_right hq.one_lt (by omega : i.val + 1 < j.val + 1)
  have ha_sm : ∀ i : Fin k, 0 < a i ∧ ∀ r : ℕ, Nat.Prime r → r ∣ a i → r ∈ A := by
    intro i
    refine ⟨pow_pos hp.pos _, fun r hr hdvd => ?_⟩
    have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdvd)
    exact hrp ▸ hpA
  have hb_sm : ∀ j : Fin k, 0 < b j ∧ ∀ r : ℕ, Nat.Prime r → r ∣ b j → r ∈ B := by
    intro j
    refine ⟨pow_pos hq.pos _, fun r hr hdvd => ?_⟩
    have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdvd)
    exact hrq ▸ hqB
  refine ⟨a, b, ha_mono, hb_mono, ha_sm, hb_sm, ?_⟩
  let dA : Fin k → ℝ := fun i => (a i : ℝ) ^ (-σ / 2)
  let dB : Fin k → ℝ := fun j => (b j : ℝ) ^ (-σ / 2)
  let M₀ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ((a i : ℝ) * (b j : ℝ) + 1)⁻¹
  have hfac : (Matrix.of fun i j : Fin k =>
        ((a i : ℝ) ^ (-σ / 2)) * ((b j : ℝ) ^ (-σ / 2)) * ((a i : ℝ) * (b j : ℝ) + 1)⁻¹) =
      Matrix.diagonal dA * M₀ * Matrix.diagonal dB := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      dA, dB, M₀]
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (ha_sm i).1) _).ne'
  · exact hdet_ne k (fun i => (a i : ℝ)) (fun j => (b j : ℝ))
      (fun i => Nat.cast_pos.mpr (ha_sm i).1)
      (fun j => Nat.cast_pos.mpr (hb_sm j).1)
      (fun i j hij => Nat.cast_lt.mpr (ha_mono hij))
      (fun i j hij => Nat.cast_lt.mpr (hb_mono hij))
  · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hb_sm j).1) _).ne'

/-! ### 5. Headline Theorem 6: Unconditional LTE Curvature `κ_+(2^{3^{m-1}}) > 1` -/

/-- The Lifting-the-Exponent sequence `n_m = 2^{3^{m - 1}}`. -/
def lteSeq (m : ℕ) : ℕ :=
  2 ^ (3 ^ (m - 1))

/-- Radical compression curvature `κ_+(n) = log(n + 1) / log(rad(n (n + 1)))`. -/
noncomputable def kappaPlus (n : ℕ) : ℝ :=
  Real.log ((n + 1 : ℕ) : ℝ) / Real.log (rad (n * (n + 1)) : ℝ)

private theorem lte_exact_three_pow : ∀ m : ℕ, 1 ≤ m →
    3 ^ m ∣ (lteSeq m + 1) ∧ ¬ (3 ^ (m + 1) ∣ (lteSeq m + 1)) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [lteSeq, Nat.sub_self, pow_zero, pow_one]
      norm_num
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨hdvd, hndvd⟩ := ih hm1
      rcases hdvd with ⟨u, hu⟩
      have hu3 : ¬ (3 ∣ u) := by
        intro h3u
        rcases h3u with ⟨w, rfl⟩
        apply hndvd
        exact ⟨w, by rw [hu, pow_succ]; ring⟩
      have hN_eq : lteSeq (m + 1) = (lteSeq m) ^ 3 := by
        simp only [lteSeq, Nat.add_sub_cancel]
        have hpow : 3 ^ m = 3 ^ (m - 1) * 3 := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        rw [hpow, pow_mul]
      have hN_pos : 1 ≤ lteSeq m := Nat.one_le_pow _ _ (by norm_num)
      have hcube : ((lteSeq (m + 1) + 1 : ℕ) : ℤ) =
          ((lteSeq m + 1 : ℕ) : ℤ) * ((lteSeq m : ℤ) ^ 2 - (lteSeq m : ℤ) + 1) := by
        rw [hN_eq]; push_cast; ring
      have hu_pos : 1 ≤ u := by
        by_contra h0; have : u = 0 := by omega
        rw [this, mul_zero] at hu; exact Nat.succ_ne_zero _ hu
      have h3m_pos : 1 ≤ 3 ^ (2 * m - 1) := Nat.one_le_pow _ _ (by norm_num)
      have hfactor_int : (lteSeq m : ℤ) ^ 2 - (lteSeq m : ℤ) + 1 =
          3 * ((3 : ℤ) ^ (2 * m - 1) * (u : ℤ) ^ 2 - (3 : ℤ) ^ m * (u : ℤ) + 1) := by
        have hNint : (lteSeq m : ℤ) = (3 : ℤ) ^ m * (u : ℤ) - 1 := by
          have : ((lteSeq m + 1 : ℕ) : ℤ) = ((3 ^ m * u : ℕ) : ℤ) := by exact_mod_cast hu
          push_cast at this; linarith
        have h3pow : (3 : ℤ) * (3 : ℤ) ^ (2 * m - 1) = (3 : ℤ) ^ (2 * m) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        have h3sq : ((3 : ℤ) ^ m) ^ 2 = (3 : ℤ) ^ (2 * m) := by
          rw [← pow_mul, mul_comm]
        rw [hNint]
        linear_combination (u : ℤ) ^ 2 * (h3sq - h3pow)
      -- Show the cofactor is positive in ℕ and ≡ 1 (mod 3)
      have h3ge : (3 : ℤ) ^ m * (u : ℤ) ≤ (3 : ℤ) ^ (2 * m - 1) * (u : ℤ) ^ 2 := by
        have h1 : (3 : ℤ) ^ m ≤ (3 : ℤ) ^ (2 * m - 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : m ≤ 2 * m - 1)
        have h2 : (u : ℤ) ≤ (u : ℤ) ^ 2 := by nlinarith
        have h3 : (0 : ℤ) ≤ (3 : ℤ) ^ m := by positivity
        nlinarith
      set vZ : ℤ := (3 : ℤ) ^ (2 * m - 1) * (u : ℤ) ^ 2 - (3 : ℤ) ^ m * (u : ℤ) + 1
      have hvZ_pos : 0 < vZ := by linarith
      lift vZ to ℕ using hvZ_pos.le with v hv
      have hfac_nat : lteSeq (m + 1) + 1 = 3 ^ (m + 1) * (u * v) := by
        have hZ : ((lteSeq (m + 1) + 1 : ℕ) : ℤ) = ((3 ^ (m + 1) * (u * v) : ℕ) : ℤ) := by
          rw [hcube, hfactor_int]
          have huZ : ((lteSeq m + 1 : ℕ) : ℤ) = (3 : ℤ) ^ m * (u : ℤ) := by
            exact_mod_cast hu
          rw [huZ]; push_cast; rw [pow_succ]; ring
        exact_mod_cast hZ
      have hv_not3 : ¬ (3 ∣ v) := by
        intro h3v
        rcases h3v with ⟨w, rfl⟩
        have hmod : (vZ : ℤ) % 3 = 1 := by
          dsimp only [vZ]
          have h1 : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * m - 1) := dvd_pow_self 3 (by omega)
          have h2 : (3 : ℤ) ∣ (3 : ℤ) ^ m := dvd_pow_self 3 (by omega)
          rcases h1 with ⟨c₁, hc₁⟩
          rcases h2 with ⟨c₂, hc₂⟩
          rw [hc₁, hc₂]
          have hEq : 3 * c₁ * (u : ℤ) ^ 2 - 3 * c₂ * (u : ℤ) + 1 =
              1 + 3 * (c₁ * (u : ℤ) ^ 2 - c₂ * (u : ℤ)) := by ring
          rw [hEq, Int.add_mul_emod_self_left]
          norm_num
        rw [← hv] at hmod
        push_cast at hmod
        omega
      constructor
      · exact ⟨u * v, hfac_nat⟩
      · intro hdiv
        rcases hdiv with ⟨w, hw⟩
        have h3_dvd_uv : 3 ∣ u * v := by
          refine ⟨w, ?_⟩
          have hpos : 0 < 3 ^ (m + 1) := pow_pos (by norm_num) _
          have hEq : 3 ^ (m + 1) * (u * v) = 3 ^ (m + 1) * (3 * w) := by
            rw [← hfac_nat, hw, pow_succ]; ring
          exact Nat.eq_of_mul_eq_mul_left hpos hEq
        rcases Nat.prime_three.dvd_mul.mp h3_dvd_uv with h3u | h3v
        · exact hu3 h3u
        · exact hv_not3 h3v

/-- **Headline Theorem 6 (`lte_curvature_gt_one`):**
    Along the infinite sequence `n_m = 2^{3^{m-1}}`:
      1. Exact Lifting-the-Exponent: `3^m ∥ (n_m + 1)` for all `m ≥ 1`;
      2. For every `m ≥ 2`, `rad(n_m (n_m + 1)) < n_m + 1`, hence
         exact radical compression curvature `κ_+(n_m) > 1`. -/
theorem lte_curvature_gt_one :
    (∀ m : ℕ, 1 ≤ m → 3 ^ m ∣ (lteSeq m + 1) ∧ ¬ (3 ^ (m + 1) ∣ (lteSeq m + 1))) ∧
    (∀ m : ℕ, 2 ≤ m → rad (lteSeq m * (lteSeq m + 1)) < lteSeq m + 1 ∧ 1 < kappaPlus (lteSeq m)) := by
  refine ⟨lte_exact_three_pow, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨⟨u, hu⟩, hndvd⟩ := lte_exact_three_pow m hm1
  have hu3 : ¬ (3 ∣ u) := by
    intro ⟨w, hw⟩
    apply hndvd
    exact ⟨w, by rw [hu, hw, pow_succ]; ring⟩
  have hu_pos : 0 < u := by
    by_contra h0; have : u = 0 := by omega
    rw [this, mul_zero] at hu; exact Nat.succ_ne_zero _ hu
  have hcop : Nat.Coprime (lteSeq m) (lteSeq m + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hrad_nm : rad (lteSeq m) = 2 := by
    unfold lteSeq
    exact rad_prime_pow Nat.prime_two (pow_pos (by norm_num) _)
  have hrad_nm1 : rad (lteSeq m + 1) = 3 * rad u := by
    rw [hu]
    exact rad_eq_mul_of_prime_pow_mul Nat.prime_three hm1 hu3
  have hrad_prod : rad (lteSeq m * (lteSeq m + 1)) = 6 * rad u := by
    rw [rad_mul_of_coprime hcop, hrad_nm, hrad_nm1]; ring
  have hrad_lt : rad (lteSeq m * (lteSeq m + 1)) < lteSeq m + 1 := by
    rw [hrad_prod, hu]
    have hru : rad u ≤ u := rad_le_self hu_pos
    have h3m : 9 ≤ 3 ^ m :=
      le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by norm_num) hm)
    nlinarith
  have hrad_gt1 : 1 < rad (lteSeq m * (lteSeq m + 1)) := by
    rw [hrad_prod]
    have := rad_pos u
    omega
  refine ⟨hrad_lt, ?_⟩
  unfold kappaPlus
  have hlog_pos : 0 < Real.log (rad (lteSeq m * (lteSeq m + 1)) : ℝ) :=
    Real.log_pos (by exact_mod_cast hrad_gt1)
  rw [one_lt_div hlog_pos]
  exact Real.log_lt_log (by positivity) (by exact_mod_cast hrad_lt)

/-! ### 6. Bonus: Coulomb–Rydberg Triangle-Tent Variational Positivity -/

/-- Triangle-tent test vector `ψ_M` supported on `[M, 2M]` with `ψ_M(M + j) = min(j, M - j)`. -/
def tentVec (M n : ℕ) : ℝ :=
  if M ≤ n ∧ n ≤ 2 * M then ((min (n - M) (2 * M - n) : ℕ) : ℝ) else 0

/-- Elementary uniform lower bound `(1 + x)^{σ/2} - 1 ≥ (σ / 3) * x` for all `σ > 0`
    and `0 ≤ x ≤ 1 / 2` (4-line proof via `log(1 + x) ≥ x / (1 + x)` and `exp(y) ≥ 1 + y`). -/
private theorem rpow_one_add_sub_one_ge {σ x : ℝ} (hσ : 0 < σ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (σ / 3) * x ≤ (1 + x) ^ (σ / 2) - 1 := by
  have h1x : 0 < 1 + x := by linarith
  have hlog_ge : x / (1 + x) ≤ Real.log (1 + x) := by
    have hexp := Real.add_one_le_exp (-(x / (1 + x)))
    have h1 : -(x / (1 + x)) + 1 = (1 + x)⁻¹ := by field_simp [h1x.ne']; ring
    rw [h1, Real.exp_neg] at hexp
    have h2 : Real.exp (x / (1 + x)) ≤ 1 + x := by
      have hexp_pos : 0 < Real.exp (x / (1 + x)) := Real.exp_pos _
      have := (inv_le_inv₀ h1x hexp_pos).mp hexp
      exact this
    calc
      x / (1 + x) = Real.log (Real.exp (x / (1 + x))) := (Real.log_exp _).symm
      _ ≤ Real.log (1 + x) := Real.log_le_log (Real.exp_pos _) h2
  have hfrac : (2 / 3 : ℝ) * x ≤ x / (1 + x) := by
    rw [le_div_iff₀ h1x]; nlinarith
  have hlog23 : (2 / 3 : ℝ) * x ≤ Real.log (1 + x) := le_trans hfrac hlog_ge
  have hrpow : (1 + x) ^ (σ / 2) = Real.exp ((σ / 2) * Real.log (1 + x)) := by
    rw [Real.rpow_def_of_pos h1x, mul_comm]
  rw [hrpow]
  have hexp2 := Real.add_one_le_exp ((σ / 2) * Real.log (1 + x))
  nlinarith

private theorem tentVec_diff_sum (L : ℕ) (hL : 1 ≤ L) :
    ∑ n ∈ Finset.Icc 1 (2 * (2 * L)),
      (tentVec (2 * L) (n + 1) - tentVec (2 * L) n) ^ 2 = ((2 * L : ℕ) : ℝ) := by
  set M := 2 * L
  have hsplit : ∑ n ∈ Finset.Icc 1 (2 * M), (tentVec M (n + 1) - tentVec M n) ^ 2 =
      ∑ n ∈ Finset.Icc M (2 * M - 1), (tentVec M (n + 1) - tentVec M n) ^ 2 := by
    symm
    refine Finset.sum_subset (by intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega) ?_
    intro n hn hnot
    simp only [Finset.mem_Icc] at hn hnot
    have hlt_or : n < M ∨ n = 2 * M := by omega
    rcases hlt_or with hlt | rfl
    · have h1 : tentVec M n = 0 := by
        unfold tentVec; simp only [show ¬ (M ≤ n ∧ n ≤ 2 * M) by omega, ↓reduceIte]
      have h2 : tentVec M (n + 1) = 0 := by
        unfold tentVec; split_ifs with h
        · have : n + 1 = M := by omega
          simp [this]
        · rfl
      rw [h1, h2]; ring
    · have h1 : tentVec M (2 * M) = 0 := by unfold tentVec; simp
      have h2 : tentVec M (2 * M + 1) = 0 := by
        unfold tentVec; simp only [show ¬ (M ≤ 2 * M + 1 ∧ 2 * M + 1 ≤ 2 * M) by omega, ↓reduceIte]
      rw [h1, h2]; ring
  rw [hsplit]
  have hterm : ∀ n ∈ Finset.Icc M (2 * M - 1),
      (tentVec M (n + 1) - tentVec M n) ^ 2 = 1 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    unfold tentVec
    have h1 : M ≤ n ∧ n ≤ 2 * M := by omega
    have h2 : M ≤ n + 1 ∧ n + 1 ≤ 2 * M := by omega
    simp only [h1, h2, and_self, ↓reduceIte]
    by_cases hmid : n < M + L
    · have ha : min (n - M) (2 * M - n) = n - M := by omega
      have hb : min (n + 1 - M) (2 * M - (n + 1)) = n - M + 1 := by omega
      rw [ha, hb]; push_cast; ring
    · have ha : min (n - M) (2 * M - n) = 2 * M - n := by omega
      have hb : min (n + 1 - M) (2 * M - (n + 1)) = 2 * M - n - 1 := by omega
      rw [ha, hb]
      have hsub : ((2 * M - n - 1 : ℕ) : ℝ) = ((2 * M - n : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * M - n)]; simp
      rw [hsub]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
  have hcard : 2 * M - 1 + 1 - M = M := by omega
  rw [hcard]; simp

private theorem sum_k_mul_succ (L : ℕ) :
    ∑ k ∈ Finset.range L, ((k : ℝ) * ((k : ℝ) + 1)) =
      (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) / 3 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private theorem tentVec_prod_sum (L : ℕ) (hL : 1 ≤ L) :
    ∑ n ∈ Finset.Icc 1 (2 * (2 * L)),
      tentVec (2 * L) n * tentVec (2 * L) (n + 1) =
      (((2 * L : ℕ) : ℝ) ^ 3 - 4 * ((2 * L : ℕ) : ℝ)) / 12 := by
  set M := 2 * L
  have hsplit : ∑ n ∈ Finset.Icc 1 (2 * M), tentVec M n * tentVec M (n + 1) =
      ∑ n ∈ Finset.Icc M (2 * M - 1), tentVec M n * tentVec M (n + 1) := by
    symm
    refine Finset.sum_subset (by intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega) ?_
    intro n hn hnot
    simp only [Finset.mem_Icc] at hn hnot
    rcases (by omega : n < M ∨ n = 2 * M) with hlt | rfl
    · have h1 : tentVec M n = 0 := by
        unfold tentVec; simp only [show ¬ (M ≤ n ∧ n ≤ 2 * M) by omega, ↓reduceIte]
      rw [h1, zero_mul]
    · have h1 : tentVec M (2 * M) = 0 := by unfold tentVec; simp
      rw [h1, zero_mul]
  rw [hsplit]
  -- Split [M, 2M - 1] into rising half [M, M + L - 1] and falling half [M + L, 2M - 1]
  have hunion : Finset.Icc M (2 * M - 1) =
      Finset.Icc M (M + L - 1) ∪ Finset.Icc (M + L) (2 * M - 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc M (M + L - 1)) (Finset.Icc (M + L) (2 * M - 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]
  have hrise : ∑ n ∈ Finset.Icc M (M + L - 1), tentVec M n * tentVec M (n + 1) =
      ∑ k ∈ Finset.range L, ((k : ℝ) * ((k : ℝ) + 1)) := by
    refine Finset.sum_bij (fun n _ => n - M) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      refine ⟨M + k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      unfold tentVec
      have h1 : M ≤ n ∧ n ≤ 2 * M := by omega
      have h2 : M ≤ n + 1 ∧ n + 1 ≤ 2 * M := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      have ha : min (n - M) (2 * M - n) = n - M := by omega
      have hb : min (n + 1 - M) (2 * M - (n + 1)) = n - M + 1 := by omega
      rw [ha, hb]; push_cast; ring
  have hfall : ∑ n ∈ Finset.Icc (M + L) (2 * M - 1), tentVec M n * tentVec M (n + 1) =
      ∑ k ∈ Finset.range L, ((k : ℝ) * ((k : ℝ) + 1)) := by
    refine Finset.sum_bij (fun n _ => 2 * M - 1 - n) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      refine ⟨2 * M - 1 - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      unfold tentVec
      have h1 : M ≤ n ∧ n ≤ 2 * M := by omega
      have h2 : M ≤ n + 1 ∧ n + 1 ≤ 2 * M := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      have ha : min (n - M) (2 * M - n) = (2 * M - 1 - n) + 1 := by omega
      have hb : min (n + 1 - M) (2 * M - (n + 1)) = 2 * M - 1 - n := by omega
      rw [ha, hb]; push_cast; ring
  rw [hrise, hfall, sum_k_mul_succ]
  push_cast [M]; ring

/-- **Bonus (`jacobi_tent_variational_pos`):**
    For every `σ > 0` and every even `M = 2L ≥ 4` with `M > 36 / σ + 2`, the
    triangle-tent Rayleigh form `⟨ψ_M, (J_σ - 2) ψ_M⟩` is strictly positive
    (establishing infinitely many discrete Coulomb–Rydberg bound states of
    `H_∞^{(σ)} = T_{+1} + T_{+1}^*` above the essential spectrum `[-2, 2]`). -/
theorem jacobi_tent_variational_pos (σ : ℝ) (hσ : 0 < σ) (L : ℕ) (hL : 2 ≤ L)
    (hM : 36 / σ + 2 < ((2 * L : ℕ) : ℝ)) :
    let M := 2 * L
    0 < 2 * (∑ n ∈ Finset.Icc 1 (2 * M),
          (((1 + (1 : ℝ) / (n : ℝ)) ^ (σ / 2) - 1) * tentVec M n * tentVec M (n + 1))) -
        ∑ n ∈ Finset.Icc 1 (2 * M), (tentVec M (n + 1) - tentVec M n) ^ 2 := by
  dsimp only
  set M := 2 * L
  have hM_ge4 : 4 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Lower bound each active term: (1 + 1/n)^{σ/2} - 1 ≥ σ / (6 M) on [M, 2M]
  have hsum_ge :
      (σ / (6 * (M : ℝ))) * (∑ n ∈ Finset.Icc 1 (2 * M), tentVec M n * tentVec M (n + 1)) ≤
      ∑ n ∈ Finset.Icc 1 (2 * M),
        (((1 + (1 : ℝ) / (n : ℝ)) ^ (σ / 2) - 1) * tentVec M n * tentVec M (n + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    by_cases hnM : M ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn.2
      have hx_le : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      have hrpow := rpow_one_add_sub_one_ge hσ (by positivity) hx_le
      have h1n : (1 : ℝ) / (2 * (M : ℝ)) ≤ 1 / (n : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hn_pos hn_le
      have hcoeff : σ / (6 * (M : ℝ)) ≤ (1 + (1 : ℝ) / (n : ℝ)) ^ (σ / 2) - 1 := by
        have hstep : σ / (6 * (M : ℝ)) = (σ / 3) * (1 / (2 * (M : ℝ))) := by ring
        rw [hstep]
        exact le_trans (mul_le_mul_of_nonneg_left h1n (by positivity)) hrpow
      have hnn : 0 ≤ tentVec M n * tentVec M (n + 1) := by
        unfold tentVec; split_ifs <;> positivity
      calc
        σ / (6 * (M : ℝ)) * (tentVec M n * tentVec M (n + 1))
            ≤ ((1 + (1 : ℝ) / (n : ℝ)) ^ (σ / 2) - 1) * (tentVec M n * tentVec M (n + 1)) :=
              mul_le_mul_of_nonneg_right hcoeff hnn
        _ = ((1 + (1 : ℝ) / (n : ℝ)) ^ (σ / 2) - 1) * tentVec M n * tentVec M (n + 1) := by ring
    · have h0 : tentVec M n = 0 := by
        unfold tentVec; simp only [show ¬ (M ≤ n ∧ n ≤ 2 * M) by omega, ↓reduceIte]
      simp [h0]
  rw [tentVec_prod_sum L (by omega)] at hsum_ge
  rw [tentVec_diff_sum L (by omega)]
  have hquad : (σ / 36) * (M : ℝ) ^ 2 - (M : ℝ) - σ / 9 ≤
      2 * (∑ n ∈ Finset.Icc 1 (2 * M),
        (((1 + (1 : ℝ) / (n : ℝ)) ^ (σ / 2) - 1) * tentVec M n * tentVec M (n + 1))) - (M : ℝ) := by
    have h1 : 2 * (σ / (6 * (M : ℝ)) * (((M : ℝ) ^ 3 - 4 * (M : ℝ)) / 12)) =
        (σ / 36) * (M : ℝ) ^ 2 - σ / 9 := by
      field_simp [hM_pos.ne']; ring
    linarith
  have hpos_quad : 0 < (σ / 36) * (M : ℝ) ^ 2 - (M : ℝ) - σ / 9 := by
    have hM_mul : 36 + 2 * σ < σ * (M : ℝ) := by
      have := (lt_sub_iff_add_lt.mpr hM)
      have := (div_lt_iff₀ hσ).mp (show 36 / σ < (M : ℝ) - 2 by linarith)
      linarith
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
    nlinarith
  linarith

end PrimeRoot
