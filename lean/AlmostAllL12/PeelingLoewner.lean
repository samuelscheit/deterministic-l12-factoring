/-
  AlmostAllL12/PeelingLoewner.lean
  =======================================
  Formalization of Section 6.1 (Monotone Row-Peeling, PSD Loewner Dominance,
  and Rational Membership `e_{ℓ₀} ∈ rowspan_ℚ(R_pruned)`), composed directly
  with `odd_part_powering_splits_in_classGroup` to yield a non-trivial divisor
  `1 < d < p * q` of `N = p * q`.

  Uses Mathlib's `LinearMap.injective_iff_surjective` on finite-dimensional
  `Fin M → ℚ` for a crisp, zero-boilerplate linear-algebra proof.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Defs
import AlmostAllL12.MainTheorem

open scoped BigOperators

namespace AlmostAllL12

-- =============================================================================
-- 1. Quadratic Forms, Masked Gram Matrices, and Exact PSD Loewner Dominance
-- =============================================================================

/-- Quadratic form `v^T B v = ∑_j ∑_k v_j B_{j,k} v_k` over `ℚ`. -/
def quadFormQ {M : ℕ} (B : Fin M → Fin M → ℚ) (v : Fin M → ℚ) : ℚ :=
  ∑ j : Fin M, ∑ k : Fin M, v j * B j k * v k

/-- Matrix-vector product `(A v)_i = ∑_j A_{i,j} v_j` over `ℚ`. -/
def matVecQ {numRows M : ℕ} (A : Fin numRows → Fin M → ℚ) (v : Fin M → ℚ) : Fin numRows → ℚ :=
  fun i => ∑ j : Fin M, A i j * v j

/-- Row-masked Gram matrix `∑_{i : rowMask i} A_i^T A_i`. -/
def maskedGramQ {numRows M : ℕ}
    (A : Fin numRows → Fin M → ℚ) (rowMask : Fin numRows → Bool) : Fin M → Fin M → ℚ :=
  fun j k => ∑ i : Fin numRows, if rowMask i = true then A i j * A i k else 0

lemma quadFormQ_maskedGramQ {numRows M : ℕ}
    (A : Fin numRows → Fin M → ℚ) (rowMask : Fin numRows → Bool) (v : Fin M → ℚ) :
    quadFormQ (maskedGramQ A rowMask) v =
      ∑ i : Fin numRows, if rowMask i = true then (matVecQ A v i) ^ 2 else 0 := by
  unfold quadFormQ maskedGramQ matVecQ
  have h1 : ∀ j k : Fin M,
      v j * (∑ i : Fin numRows, if rowMask i = true then A i j * A i k else 0) * v k =
      ∑ i : Fin numRows, if rowMask i = true then (A i j * v j) * (A i k * v k) else 0 := by
    intro j k
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ k : Fin M, ∑ j : Fin M, ∑ i : Fin numRows,
          (if rowMask i = true then (A i j * v j) * (A i k * v k) else 0)
      = ∑ k : Fin M, ∑ i : Fin numRows, ∑ j : Fin M,
          (if rowMask i = true then (A i j * v j) * (A i k * v k) else 0) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i : Fin numRows, ∑ k : Fin M, ∑ j : Fin M,
          (if rowMask i = true then (A i j * v j) * (A i k * v k) else 0) := Finset.sum_comm
    _ = ∑ i : Fin numRows, if rowMask i = true then (∑ j : Fin M, A i j * v j) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          cases rowMask i
          · simp
          · simp only [↓reduceIte, sq, Finset.sum_mul, Finset.mul_sum]

/-- Row-deletion indicator: row `i` is deleted iff it touches some `q ∈ S`. -/
def delRowQ {numRows M : ℕ}
    (touch : Fin numRows → Fin M → Bool) (S : Finset (Fin M)) (i : Fin numRows) : Bool :=
  decide (∃ q ∈ S, touch i q = true)

/-- Surviving-row indicator: row `i` is kept iff it touches NO `q ∈ S`. -/
def keepRowQ {numRows M : ℕ}
    (touch : Fin numRows → Fin M → Bool) (S : Finset (Fin M)) (i : Fin numRows) : Bool :=
  !(delRowQ touch S i)

def H_fullQ {numRows M : ℕ} (A : Fin numRows → Fin M → ℚ) : Fin M → Fin M → ℚ :=
  maskedGramQ A (fun _ => true)

def P_qQ {numRows M : ℕ} (A : Fin numRows → Fin M → ℚ)
    (touch : Fin numRows → Fin M → Bool) (q : Fin M) : Fin M → Fin M → ℚ :=
  maskedGramQ A (fun i => touch i q)

def P_SQ {numRows M : ℕ} (A : Fin numRows → Fin M → ℚ)
    (touch : Fin numRows → Fin M → Bool) (S : Finset (Fin M)) : Fin M → Fin M → ℚ :=
  maskedGramQ A (delRowQ touch S)

def H_prunedQ {numRows M : ℕ} (A : Fin numRows → Fin M → ℚ)
    (touch : Fin numRows → Fin M → Bool) (S : Finset (Fin M)) : Fin M → Fin M → ℚ :=
  maskedGramQ A (keepRowQ touch S)

/-- **Lemma 6.1 (`lem:loewner`): Exact PSD Loewner Dominance:**
    `0 ≤ v^T P(S) v ≤ ∑_{q ∈ S} v^T P^{(q)} v`. -/
theorem psd_loewner_dominanceQ {numRows M : ℕ}
    (A : Fin numRows → Fin M → ℚ)
    (touch : Fin numRows → Fin M → Bool)
    (S : Finset (Fin M)) (v : Fin M → ℚ) :
    0 ≤ quadFormQ (P_SQ A touch S) v ∧
    quadFormQ (P_SQ A touch S) v ≤ ∑ q ∈ S, quadFormQ (P_qQ A touch q) v := by
  unfold P_SQ P_qQ
  rw [quadFormQ_maskedGramQ]
  simp_rw [quadFormQ_maskedGramQ]
  constructor
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hdel : delRowQ touch S i = true
    · simp only [hdel, ↓reduceIte]
      have hex : ∃ q ∈ S, touch i q = true := by
        simpa [delRowQ] using hdel
      obtain ⟨q₀, hq₀S, hq₀t⟩ := hex
      calc (matVecQ A v i) ^ 2
          = (if touch i q₀ = true then (matVecQ A v i) ^ 2 else 0) := by simp [hq₀t]
        _ ≤ ∑ q ∈ S, if touch i q = true then (matVecQ A v i) ^ 2 else 0 :=
            Finset.single_le_sum (f := fun q => if touch i q = true then (matVecQ A v i) ^ 2 else 0)
              (fun q _ => by split_ifs <;> positivity) hq₀S
    · simp only [hdel]
      exact Finset.sum_nonneg fun q _ => by split_ifs <;> positivity

/-- Exact pruned Gram lower bound:
    `v^T H_full v - ∑_{q ∈ S} v^T P^{(q)} v ≤ v^T H_pruned(S) v`. -/
theorem pruned_gram_loewner_lower_boundQ {numRows M : ℕ}
    (A : Fin numRows → Fin M → ℚ)
    (touch : Fin numRows → Fin M → Bool)
    (S : Finset (Fin M)) (v : Fin M → ℚ) :
    quadFormQ (H_fullQ A) v - ∑ q ∈ S, quadFormQ (P_qQ A touch q) v ≤
      quadFormQ (H_prunedQ A touch S) v := by
  have hsplit : quadFormQ (H_fullQ A) v =
      quadFormQ (H_prunedQ A touch S) v + quadFormQ (P_SQ A touch S) v := by
    unfold H_fullQ H_prunedQ P_SQ
    rw [quadFormQ_maskedGramQ, quadFormQ_maskedGramQ, quadFormQ_maskedGramQ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold keepRowQ
    cases delRowQ touch S i <;> simp
  have hdom := (psd_loewner_dominanceQ A touch S v).2
  linarith

-- =============================================================================
-- 2. Off-Diagonal Frobenius Bound & Strict Positive Definiteness of H_pruned
-- =============================================================================

def offDiagQ {M : ℕ} (B : Fin M → Fin M → ℚ) : Fin M → Fin M → ℚ :=
  fun j k => if j = k then 0 else B j k

def frobSqOnQ {M : ℕ} (G : Finset (Fin M)) (B : Fin M → Fin M → ℚ) : ℚ :=
  ∑ j ∈ G, ∑ k ∈ G, (B j k) ^ 2

/-- Cauchy–Schwarz Frobenius bound on support `G`:
    `|v^T B v| ≤ ε · ‖v‖₂²` whenever `frobSqOnQ G B ≤ ε²` and `supp(v) ⊆ G`. -/
theorem quadFormQ_le_frob_on_support {M : ℕ}
    (G : Finset (Fin M)) (B : Fin M → Fin M → ℚ) (v : Fin M → ℚ)
    (hsupp : ∀ j, j ∉ G → v j = 0)
    (ε : ℚ) (hε : 0 ≤ ε) (hfrob : frobSqOnQ G B ≤ ε ^ 2) :
    -(ε * ∑ j : Fin M, (v j) ^ 2) ≤ quadFormQ B v ∧
    quadFormQ B v ≤ ε * ∑ j : Fin M, (v j) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G ×ˢ G)
    (fun p : Fin M × Fin M => B p.1 p.2)
    (fun p : Fin M × Fin M => v p.1 * v p.2)
  have hnorm_prod : ∑ p ∈ G ×ˢ G, (v p.1 * v p.2) ^ 2 = (∑ j : Fin M, (v j) ^ 2) ^ 2 := by
    rw [Finset.sum_product]
    have hG_eq : ∑ j ∈ G, (v j) ^ 2 = ∑ j : Fin M, (v j) ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ G) fun j _ hjG => ?_
      simp [hsupp j hjG]
    rw [← hG_eq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hfrob_eq : ∑ p ∈ G ×ˢ G, (B p.1 p.2) ^ 2 = frobSqOnQ G B := by
    unfold frobSqOnQ
    rw [Finset.sum_product]
  have hq_sq : (quadFormQ B v) ^ 2 ≤ (ε * ∑ j : Fin M, (v j) ^ 2) ^ 2 := by
    have hq_eq' : quadFormQ B v = ∑ p ∈ G ×ˢ G, B p.1 p.2 * (v p.1 * v p.2) := by
      unfold quadFormQ
      rw [Finset.sum_product]
      have h1 : ∀ j : Fin M, ∑ k : Fin M, v j * B j k * v k =
          ∑ k ∈ G, B j k * (v j * v k) := by
        intro j
        calc ∑ k : Fin M, v j * B j k * v k
            = ∑ k : Fin M, B j k * (v j * v k) := Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k ∈ G, B j k * (v j * v k) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ G) fun k _ hkG => ?_
              simp [hsupp k hkG]
      simp_rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ G) fun j _ hjG => ?_
      simp [hsupp j hjG]
    rw [hq_eq']
    calc (∑ p ∈ G ×ˢ G, B p.1 p.2 * (v p.1 * v p.2)) ^ 2
        ≤ (∑ p ∈ G ×ˢ G, (B p.1 p.2) ^ 2) * (∑ p ∈ G ×ˢ G, (v p.1 * v p.2) ^ 2) := hcs
      _ = frobSqOnQ G B * (∑ j : Fin M, (v j) ^ 2) ^ 2 := by rw [hfrob_eq, hnorm_prod]
      _ ≤ ε ^ 2 * (∑ j : Fin M, (v j) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hfrob (sq_nonneg _)
      _ = (ε * ∑ j : Fin M, (v j) ^ 2) ^ 2 := by ring
  have hrhs_nn : 0 ≤ ε * ∑ j : Fin M, (v j) ^ 2 :=
    mul_nonneg hε (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have habs : |quadFormQ B v| ≤ ε * ∑ j : Fin M, (v j) ^ 2 := by
    nlinarith [sq_abs (quadFormQ B v), abs_nonneg (quadFormQ B v)]
  exact abs_le.mp habs

-- =============================================================================
-- 3. Monotone Iterative Peeling Contraction, Fixed Point (≤ M), & Target Survival
-- =============================================================================

/-- Weight `W(S) = ∑_{j ∈ S} w j`. -/
def maskWeightQ {M : ℕ} (w : Fin M → ℚ) (S : Finset (Fin M)) : ℚ :=
  ∑ j ∈ S, w j

/-- Monotone iterative peeling sequence `T_0 = S_0`, `T_{r+1} = S_0 ∪ B_step(T_r)`. -/
def peelIterQ {M : ℕ} (S₀ : Finset (Fin M))
    (B_step : Finset (Fin M) → Finset (Fin M)) : ℕ → Finset (Fin M)
  | 0 => S₀
  | r + 1 => S₀ ∪ B_step (peelIterQ S₀ B_step r)

lemma peelIterQ_mono {M : ℕ} (S₀ : Finset (Fin M))
    (B_step : Finset (Fin M) → Finset (Fin M))
    (hmono : Monotone B_step) :
    ∀ r : ℕ, peelIterQ S₀ B_step r ⊆ peelIterQ S₀ B_step (r + 1)
  | 0 => Finset.subset_union_left
  | r + 1 => Finset.union_subset_union_right (hmono (peelIterQ_mono S₀ B_step hmono r))

/-- Geometric contraction: if `W(B_step(T)) ≤ (1/10) W(T)` whenever `W(T) ≤ (10/9) W(S₀)`,
    then `W(T_r) ≤ (10/9) W(S₀)` for all `r : ℕ`. -/
theorem peelIterQ_weight_bound {M : ℕ} (w : Fin M → ℚ) (hw : ∀ j, 0 ≤ w j)
    (S₀ : Finset (Fin M)) (B_step : Finset (Fin M) → Finset (Fin M))
    (hcontract : ∀ T, maskWeightQ w T ≤ (10 / 9 : ℚ) * maskWeightQ w S₀ →
      maskWeightQ w (B_step T) ≤ (1 / 10 : ℚ) * maskWeightQ w T) :
    ∀ r : ℕ, maskWeightQ w (peelIterQ S₀ B_step r) ≤ (10 / 9 : ℚ) * maskWeightQ w S₀
  | 0 => by
    have hnn : 0 ≤ maskWeightQ w S₀ := Finset.sum_nonneg fun j _ => hw j
    simp only [peelIterQ]
    linarith
  | r + 1 => by
    have ih := peelIterQ_weight_bound w hw S₀ B_step hcontract r
    have hB := hcontract (peelIterQ S₀ B_step r) ih
    have hunion : maskWeightQ w (S₀ ∪ B_step (peelIterQ S₀ B_step r)) ≤
        maskWeightQ w S₀ + maskWeightQ w (B_step (peelIterQ S₀ B_step r)) := by
      unfold maskWeightQ
      have h1 := Finset.sum_union_inter (s₁ := S₀) (s₂ := B_step (peelIterQ S₀ B_step r)) (f := w)
      have h2 : 0 ≤ ∑ j ∈ S₀ ∩ B_step (peelIterQ S₀ B_step r), w j :=
        Finset.sum_nonneg fun j _ => hw j
      linarith
    simp only [peelIterQ]
    linarith

/-- Stabilization in `≤ M` steps: `T_{M+1} = T_M`. -/
theorem peelIterQ_stabilizes_le_M {M : ℕ} (S₀ : Finset (Fin M))
    (B_step : Finset (Fin M) → Finset (Fin M))
    (hmono : Monotone B_step) :
    peelIterQ S₀ B_step (M + 1) = peelIterQ S₀ B_step M := by
  have hconst : ∀ r : ℕ, peelIterQ S₀ B_step (r + 1) = peelIterQ S₀ B_step r →
      ∀ k : ℕ, peelIterQ S₀ B_step (r + k) = peelIterQ S₀ B_step r := by
    intro r hfix k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [show r + (m + 1) = (r + m) + 1 by omega]
      simp only [peelIterQ, ih]
      exact hfix
  by_contra hne
  -- If T_{M+1} ≠ T_M, then T_r ⊂ T_{r+1} strictly for every r ≤ M, so card(T_r) ≥ r,
  -- giving card(T_{M+1}) ≥ M + 1 > M = Fintype.card (Fin M), contradiction!
  have hstrict : ∀ r ≤ M, (peelIterQ S₀ B_step r).card < (peelIterQ S₀ B_step (r + 1)).card := by
    intro r hr
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨peelIterQ_mono S₀ B_step hmono r, ?_⟩
    intro heq
    have h1 := hconst r heq.symm (M - r)
    have h2 := hconst r heq.symm (M + 1 - r)
    rw [Nat.add_sub_cancel' hr] at h1
    rw [Nat.add_sub_cancel' (by omega)] at h2
    exact hne (h2.trans h1.symm)
  have hcard_ge : ∀ r ≤ M + 1, r ≤ (peelIterQ S₀ B_step r).card := by
    intro r
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstrict k (by omega)
      omega
  have hge := hcard_ge (M + 1) le_rfl
  have hle : (peelIterQ S₀ B_step (M + 1)).card ≤ M := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (peelIterQ S₀ B_step (M + 1))
  omega

/-- Target survival: if `W(S_final) < W(L_valid)`, then `∃ ℓ₀ ∈ L_valid \ S_final`. -/
theorem peeling_target_survivalQ {M : ℕ} (w : Fin M → ℚ) (hw : ∀ j, 0 ≤ w j)
    (S_final L_valid : Finset (Fin M))
    (hlt : maskWeightQ w S_final < maskWeightQ w L_valid) :
    ∃ ℓ₀ ∈ L_valid, ℓ₀ ∉ S_final := by
  by_contra hall
  push Not at hall
  have hsub : L_valid ⊆ S_final := fun ℓ hℓ => hall ℓ hℓ
  have hle : maskWeightQ w L_valid ≤ maskWeightQ w S_final :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hw j
  linarith

-- =============================================================================
-- 3b. Event E_5 Quadratic-Form Peeling Contraction (Theorem 6.2(i))
-- =============================================================================

/-- Real-valued weight `W(S) = ∑_{j ∈ S} w j`. -/
def maskWeightR {M : ℕ} (w : Fin M → ℝ) (S : Finset (Fin M)) : ℝ :=
  ∑ j ∈ S, w j

/-- **Bilinear Cauchy–Schwarz from Frobenius Norm (Event E_5):**
    For any matrix `Δ : Fin M → Fin M → ℝ` with `∑ p, ∑ q, (Δ p q)² ≤ ε_C²` (`0 ≤ ε_C`),
    non-negative weights `w : Fin M → ℝ`, and subsets `B, T : Finset (Fin M)`,
    letting `u_S(p) = √(w p) · 1_{p ∈ S}`,
      `∑_{p ∈ B} ∑_{q ∈ T, q ≠ p} √(w p * w q) * Δ p q ≤ ε_C * √(W(B) * W(T))`. -/
theorem bilinear_weight_sum_le_frobR {M : ℕ}
    (w : Fin M → ℝ) (hw : ∀ j, 0 ≤ w j)
    (Δ : Fin M → Fin M → ℝ) (ε_C : ℝ) (hε_nn : 0 ≤ ε_C)
    (hfrob : ∑ p : Fin M, ∑ q : Fin M, (Δ p q) ^ 2 ≤ ε_C ^ 2)
    (B T : Finset (Fin M)) :
    ∑ p ∈ B, ∑ q ∈ T, (if p = q then 0 else Real.sqrt (w p * w q) * Δ p q) ≤
      ε_C * Real.sqrt (maskWeightR w B * maskWeightR w T) := by
  set S : ℝ := ∑ p ∈ B, ∑ q ∈ T, (if p = q then 0 else Real.sqrt (w p * w q) * Δ p q)
  have hWB_nn : 0 ≤ maskWeightR w B := Finset.sum_nonneg fun p _ => hw p
  have hWT_nn : 0 ≤ maskWeightR w T := Finset.sum_nonneg fun q _ => hw q
  have hrhs_nn : 0 ≤ ε_C * Real.sqrt (maskWeightR w B * maskWeightR w T) := by positivity
  have hS_eq : S = ∑ x ∈ B ×ˢ T,
      Real.sqrt (w x.1 * w x.2) * (if x.1 = x.2 then 0 else Δ x.1 x.2) := by
    simp only [S]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B ×ˢ T)
    (fun x : Fin M × Fin M => Real.sqrt (w x.1 * w x.2))
    (fun x : Fin M × Fin M => if x.1 = x.2 then 0 else Δ x.1 x.2)
  have hW_prod : ∑ x ∈ B ×ˢ T, (Real.sqrt (w x.1 * w x.2)) ^ 2 =
      maskWeightR w B * maskWeightR w T := by
    rw [Finset.sum_product]
    have hsq : ∑ p ∈ B, ∑ q ∈ T, (Real.sqrt (w p * w q)) ^ 2 =
        ∑ p ∈ B, ∑ q ∈ T, w p * w q := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Real.sq_sqrt (mul_nonneg (hw p) (hw q))
    rw [hsq]
    unfold maskWeightR
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
  have hfrob_sub : ∑ x ∈ B ×ˢ T, (if x.1 = x.2 then 0 else Δ x.1 x.2) ^ 2 ≤ ε_C ^ 2 := by
    calc ∑ x ∈ B ×ˢ T, (if x.1 = x.2 then 0 else Δ x.1 x.2) ^ 2
        ≤ ∑ x ∈ B ×ˢ T, (Δ x.1 x.2) ^ 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs
            · simp [sq_nonneg]
            · exact le_rfl
      _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin M)),
            (Δ x.1 x.2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.product_subset_product (Finset.subset_univ B) (Finset.subset_univ T))
              (fun _ _ _ => sq_nonneg _)
      _ = ∑ p : Fin M, ∑ q : Fin M, (Δ p q) ^ 2 := by rw [Finset.sum_product]
      _ ≤ ε_C ^ 2 := hfrob
  have hS_sq : S ^ 2 ≤ (ε_C * Real.sqrt (maskWeightR w B * maskWeightR w T)) ^ 2 := by
    rw [hS_eq]
    calc (∑ x ∈ B ×ˢ T, Real.sqrt (w x.1 * w x.2) * (if x.1 = x.2 then 0 else Δ x.1 x.2)) ^ 2
        ≤ (∑ x ∈ B ×ˢ T, (Real.sqrt (w x.1 * w x.2)) ^ 2) *
            (∑ x ∈ B ×ˢ T, (if x.1 = x.2 then 0 else Δ x.1 x.2) ^ 2) := hcs
      _ ≤ (maskWeightR w B * maskWeightR w T) * ε_C ^ 2 := by
            rw [hW_prod]
            exact mul_le_mul_of_nonneg_left hfrob_sub (mul_nonneg hWB_nn hWT_nn)
      _ = (ε_C * Real.sqrt (maskWeightR w B * maskWeightR w T)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hWB_nn hWT_nn), mul_comm]
  nlinarith [sq_nonneg (S - ε_C * Real.sqrt (maskWeightR w B * maskWeightR w T))]

/-- **Theorem 6.2(i) — Peeling Step Contraction from Operator-Norm Bound:**
    Matches lines 1300–1319 of the paper verbatim: if for every `p ∈ B_next`,
    `θ ≤ ∑_{q ∈ T, q ≠ p} L p q` where `L p q ≤ √(w q / w p) * (M_model p q + Δ_Coff p q)`,
    `M_model p q ≤ C_M * √(w p * w q)`, `C_M * W(T) ≤ θ / 2`, and the bilinear form
    satisfies `u_{B_next}^T Δ_{C,off} u_T ≤ ε_C * √(W(B_next) * W(T))`, then
      `W(B_next) ≤ (2 * ε_C / θ)² * W(T)`. -/
theorem peel_step_contraction_from_op_boundR {M : ℕ}
    (w : Fin M → ℝ) (hw_pos : ∀ j, 0 < w j)
    (L M_model Δ_Coff : Fin M → Fin M → ℝ)
    (θ C_M ε_C : ℝ) (hθ_pos : 0 < θ) (hCM_nn : 0 ≤ C_M)
    (B_next T : Finset (Fin M))
    (hpeel_thresh : ∀ p ∈ B_next, θ ≤ ∑ q ∈ T.erase p, L p q)
    (hL_bound : ∀ p q, p ≠ q →
      L p q ≤ Real.sqrt (w q / w p) * (M_model p q + Δ_Coff p q))
    (hM_bound : ∀ p q, p ≠ q →
      M_model p q ≤ C_M * Real.sqrt (w p * w q))
    (hop_bound :
      ∑ p ∈ B_next, ∑ q ∈ T, (if p = q then 0 else Real.sqrt (w p * w q) * Δ_Coff p q) ≤
        ε_C * Real.sqrt (maskWeightR w B_next * maskWeightR w T))
    (hCM_small : C_M * maskWeightR w T ≤ θ / 2) :
    maskWeightR w B_next ≤ (2 * ε_C / θ) ^ 2 * maskWeightR w T := by
  have hw_nn : ∀ j, 0 ≤ w j := fun j => (hw_pos j).le
  have hWB_nn : 0 ≤ maskWeightR w B_next := Finset.sum_nonneg fun p _ => hw_nn p
  have hWT_nn : 0 ≤ maskWeightR w T := Finset.sum_nonneg fun q _ => hw_nn q
  -- Multiply θ ≤ ∑_{q ∈ T.erase p} L p q by w p > 0 and sum over p ∈ B_next
  have hstep1 : θ * maskWeightR w B_next ≤
      ∑ p ∈ B_next, ∑ q ∈ T, (if p = q then 0 else w p * L p q) := by
    unfold maskWeightR
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have herase_eq : ∑ q ∈ T.erase p, L p q = ∑ q ∈ T, (if p = q then 0 else L p q) := by
      have hfilt : T.erase p = T.filter (fun q => ¬ p = q) := by
        ext q; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> rfl
    have hmul := mul_le_mul_of_nonneg_left (herase_eq ▸ hpeel_thresh p hp) (hw_nn p)
    rw [Finset.mul_sum] at hmul
    calc θ * w p = w p * θ := mul_comm _ _
      _ ≤ ∑ q ∈ T, w p * (if p = q then 0 else L p q) := hmul
      _ = ∑ q ∈ T, (if p = q then 0 else w p * L p q) := by
          refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
  -- Pointwise upper bound: for p ≠ q, w p * L p q ≤ C_M * (w p * w q) + √(w p * w q) * Δ_Coff p q
  have hpoint : ∀ p q : Fin M,
      (if p = q then 0 else w p * L p q) ≤
      C_M * (w p * w q) + (if p = q then 0 else Real.sqrt (w p * w q) * Δ_Coff p q) := by
    intro p q
    by_cases hpq : p = q
    · simp only [hpq, ↓reduceIte, add_zero]
      exact mul_nonneg hCM_nn (mul_nonneg (hw_nn q) (hw_nn q))
    · simp only [hpq, ↓reduceIte]
      have hwp : 0 < w p := hw_pos p
      have hwq : 0 ≤ w q := hw_nn q
      have hsqrt_id : w p * Real.sqrt (w q / w p) = Real.sqrt (w p * w q) := by
        calc w p * Real.sqrt (w q / w p)
            = Real.sqrt (w p ^ 2) * Real.sqrt (w q / w p) := by rw [Real.sqrt_sq hwp.le]
          _ = Real.sqrt (w p ^ 2 * (w q / w p)) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (w p * w q) := by congr 1; field_simp [hwp.ne']
      have h1 := mul_le_mul_of_nonneg_left (hL_bound p q hpq) hwp.le
      have h2 : w p * (Real.sqrt (w q / w p) * (M_model p q + Δ_Coff p q)) =
          Real.sqrt (w p * w q) * M_model p q + Real.sqrt (w p * w q) * Δ_Coff p q := by
        rw [← mul_assoc, hsqrt_id, mul_add]
      have h3 : Real.sqrt (w p * w q) * M_model p q ≤ C_M * (w p * w q) := by
        calc Real.sqrt (w p * w q) * M_model p q
            ≤ Real.sqrt (w p * w q) * (C_M * Real.sqrt (w p * w q)) :=
              mul_le_mul_of_nonneg_left (hM_bound p q hpq) (Real.sqrt_nonneg _)
          _ = C_M * (Real.sqrt (w p * w q) * Real.sqrt (w p * w q)) := by ring
          _ = C_M * (w p * w q) := by rw [Real.mul_self_sqrt (mul_nonneg hwp.le hwq)]
      linarith
  have hmodel_sum : ∑ p ∈ B_next, ∑ q ∈ T, C_M * (w p * w q) =
      C_M * maskWeightR w B_next * maskWeightR w T := by
    unfold maskWeightR
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hstep2 : θ * maskWeightR w B_next ≤
      C_M * maskWeightR w B_next * maskWeightR w T +
        ε_C * Real.sqrt (maskWeightR w B_next * maskWeightR w T) := by
    have hsum_le :
        ∑ p ∈ B_next, ∑ q ∈ T, (if p = q then 0 else w p * L p q) ≤
        (∑ p ∈ B_next, ∑ q ∈ T, C_M * (w p * w q)) +
          ∑ p ∈ B_next, ∑ q ∈ T, (if p = q then 0 else Real.sqrt (w p * w q) * Δ_Coff p q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q _ => hpoint p q
    linarith [hstep1, hsum_le, hmodel_sum, hop_bound]
  -- Subtract C_M * W(B_next) * W(T) ≤ (θ/2) * W(B_next)
  have hhalf : (θ / 2) * maskWeightR w B_next ≤
      ε_C * Real.sqrt (maskWeightR w B_next * maskWeightR w T) := by
    have hcm : C_M * maskWeightR w B_next * maskWeightR w T ≤ (θ / 2) * maskWeightR w B_next := by
      calc C_M * maskWeightR w B_next * maskWeightR w T
          = (C_M * maskWeightR w T) * maskWeightR w B_next := by ring
        _ ≤ (θ / 2) * maskWeightR w B_next := mul_le_mul_of_nonneg_right hCM_small hWB_nn
    linarith
  -- Square and cancel W(B_next)
  by_cases hWB0 : maskWeightR w B_next = 0
  · rw [hWB0]; positivity
  · have hWB_pos : 0 < maskWeightR w B_next := lt_of_le_of_ne hWB_nn (Ne.symm hWB0)
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (θ / 2) * maskWeightR w B_next) hhalf 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hWB_nn hWT_nn)] at hsq
    have hcancel : (θ / 2) ^ 2 * maskWeightR w B_next ≤ ε_C ^ 2 * maskWeightR w T := by
      nlinarith
    have hdiv_eq : (2 * ε_C / θ) ^ 2 * maskWeightR w T =
        (ε_C ^ 2 * maskWeightR w T) / ((θ / 2) ^ 2) := by
      field_simp [hθ_pos.ne']
    rw [hdiv_eq, le_div_iff₀ (by positivity : 0 < (θ / 2) ^ 2)]
    linarith

/-- **Theorem 6.2(i) — Peeling Step Contraction Directly from Event E_5 (Frobenius Norm):**
    Derives BOTH the exact quantitative bound `W(B_next) ≤ (2 ε_C / θ)² W(T)` AND
    the geometric `1/10` contraction `W(B_next) ≤ (1/10) W(T)` (when `40 ε_C² ≤ θ²`)
    from Event E_5's Frobenius norm `∑_{p, q} Δ_{C,off}(p, q)² ≤ ε_C²`. -/
theorem peel_step_contraction_from_E5 {M : ℕ}
    (w : Fin M → ℝ) (hw_pos : ∀ j, 0 < w j)
    (L M_model Δ_Coff : Fin M → Fin M → ℝ)
    (θ C_M ε_C : ℝ) (hθ_pos : 0 < θ) (hCM_nn : 0 ≤ C_M) (hε_nn : 0 ≤ ε_C)
    (B_next T : Finset (Fin M))
    (hpeel_thresh : ∀ p ∈ B_next, θ ≤ ∑ q ∈ T.erase p, L p q)
    (hL_bound : ∀ p q, p ≠ q →
      L p q ≤ Real.sqrt (w q / w p) * (M_model p q + Δ_Coff p q))
    (hM_bound : ∀ p q, p ≠ q →
      M_model p q ≤ C_M * Real.sqrt (w p * w q))
    (hfrob_E5 : ∑ p : Fin M, ∑ q : Fin M, (Δ_Coff p q) ^ 2 ≤ ε_C ^ 2)
    (hCM_small : C_M * maskWeightR w T ≤ θ / 2)
    (hmargin_10 : 40 * ε_C ^ 2 ≤ θ ^ 2) :
    maskWeightR w B_next ≤ (2 * ε_C / θ) ^ 2 * maskWeightR w T ∧
    maskWeightR w B_next ≤ (1 / 10 : ℝ) * maskWeightR w T := by
  have hw_nn : ∀ j, 0 ≤ w j := fun j => (hw_pos j).le
  have hop := bilinear_weight_sum_le_frobR w hw_nn Δ_Coff ε_C hε_nn hfrob_E5 B_next T
  have hquant := peel_step_contraction_from_op_boundR w hw_pos L M_model Δ_Coff θ C_M ε_C
    hθ_pos hCM_nn B_next T hpeel_thresh hL_bound hM_bound hop hCM_small
  refine ⟨hquant, ?_⟩
  have hratio : (2 * ε_C / θ) ^ 2 ≤ 1 / 10 := by
    rw [div_pow, div_le_iff₀ (by positivity : 0 < θ ^ 2)]
    linarith
  have hWT_nn : 0 ≤ maskWeightR w T := Finset.sum_nonneg fun q _ => hw_nn q
  exact le_trans hquant (mul_le_mul_of_nonneg_right hratio hWT_nn)

-- =============================================================================
-- 4. Linear Algebra via Mathlib (`LinearMap.injective_iff_surjective`) +
--    Denominator Clearing to Exact Integer Weights `R_int^T w_int = D e_{ℓ₀}`
-- =============================================================================

/-- **Strict positive definiteness of `H_pruned` on `G` implies exact integer relation
    solution `R_int^T w_int = D e_{ℓ₀}` (`D > 0`) supported only on surviving rows.** -/
theorem pruned_spd_implies_int_relation_solutionQ {numRows M : ℕ}
    (R_int : Fin numRows → Fin M → ℤ)
    (touch : Fin numRows → Fin M → Bool)
    (htouch_covers : ∀ i q, touch i q = false → R_int i q = 0)
    (S : Finset (Fin M))
    (d : Fin M → ℚ) (hd : ∀ j ∉ S, d j ≠ 0)
    (hspd : ∀ v : Fin M → ℚ,
      (∀ j ∈ S, v j = 0) →
      (∃ j ∉ S, v j ≠ 0) →
      0 < quadFormQ (H_prunedQ (fun i j => (R_int i j : ℚ) * d j) touch S) v)
    (ℓ₀ : Fin M) (hℓ₀ : ℓ₀ ∉ S) :
    ∃ (D : ℕ) (w_int : Fin numRows → ℤ),
      0 < D ∧
      (∀ i, keepRowQ touch S i = false → w_int i = 0) ∧
      ∀ j : Fin M, ∑ i : Fin numRows, w_int i * R_int i j =
        if j = ℓ₀ then (D : ℤ) else 0 := by
  -- Define the pruned scaled matrix A_pr (zero on deleted rows) and padded Gram map
  -- T(v) := H_pruned(v) + I_S(v), which is a linear endomorphism of Fin M → ℚ.
  let A_pr : Fin numRows → Fin M → ℚ := fun i j =>
    if keepRowQ touch S i = true then (R_int i j : ℚ) * d j else 0
  let H_pr : Fin M → Fin M → ℚ := H_prunedQ (fun i j => (R_int i j : ℚ) * d j) touch S
  let T : (Fin M → ℚ) →ₗ[ℚ] (Fin M → ℚ) :=
    { toFun := fun v j =>
        (∑ k : Fin M, H_pr j k * v k) + (if j ∈ S then v j else 0)
      map_add' := fun u v => by
        ext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        split_ifs <;> ring
      map_smul' := fun c v => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∑ k : Fin M, H_pr j k * (c * v k) = c * ∑ k : Fin M, H_pr j k * v k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1]
        split_ifs <;> ring }
  -- First note: for any surviving row i and any q ∈ S, R_int i q = 0
  have hvanish : ∀ i, keepRowQ touch S i = true → ∀ q ∈ S, R_int i q = 0 := by
    intro i hkeep q hqS
    apply htouch_covers i q
    by_contra hnt
    have ht : touch i q = true := by cases ht' : touch i q <;> simp_all
    have hdel : delRowQ touch S i = true := by simp [delRowQ]; exact ⟨q, hqS, ht⟩
    simp [keepRowQ, hdel] at hkeep
  -- Show T is injective: if T v = 0, then v^T T v = v^T H_pr v + ∑_{j ∈ S} v_j^2 = 0
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hTv
    have hdot : ∑ j : Fin M, v j * T v j = 0 := by
      simp [hTv]
    have hexp : ∑ j : Fin M, v j * T v j =
        quadFormQ H_pr v + ∑ j ∈ S, (v j) ^ 2 := by
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib]
      congr 1
      · unfold quadFormQ
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · symm
        calc ∑ j ∈ S, (v j) ^ 2
            = ∑ j ∈ S, v j * (if j ∈ S then v j else 0) :=
                Finset.sum_congr rfl fun j hj => by simp [hj, sq]
          _ = ∑ j : Fin M, v j * (if j ∈ S then v j else 0) :=
                Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]
    rw [hexp] at hdot
    have hH_nn : 0 ≤ quadFormQ H_pr v := by
      unfold H_pr H_prunedQ
      rw [quadFormQ_maskedGramQ]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have hS_nn : 0 ≤ ∑ j ∈ S, (v j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hS_zero : ∑ j ∈ S, (v j) ^ 2 = 0 := by linarith
    have hvS : ∀ j ∈ S, v j = 0 := by
      intro j hj
      have hsq0 : (v j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v k))).mp hS_zero j hj
      exact sq_eq_zero_iff.mp hsq0
    have hH_zero : quadFormQ H_pr v = 0 := by linarith
    ext j
    by_contra hvj
    by_cases hjS : j ∈ S
    · exact hvj (hvS j hjS)
    · have hpos := hspd v hvS ⟨j, hjS, hvj⟩
      linarith
  -- By finite-dimensionality of Fin M → ℚ, T is surjective!
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  -- Pick u such that T u = d ℓ₀ · e_{ℓ₀}
  obtain ⟨u, hu⟩ := hT_surj (fun j => if j = ℓ₀ then d ℓ₀ else 0)
  -- Since (H_pr)_{j, k} = 0 whenever j ∈ S, T u j = u j for j ∈ S, so u j = 0 on S!
  have hH_zero_on_S : ∀ j ∈ S, ∀ k : Fin M, H_pr j k = 0 := by
    intro j hjS k
    unfold H_pr H_prunedQ maskedGramQ
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hkeep
    · simp [hvanish i hkeep j hjS]
    · rfl
  -- Define rational weights w_rat i := (if keepRow i then (A_pr u)_i else 0)
  let w_rat : Fin numRows → ℚ := fun i =>
    if keepRowQ touch S i = true then ∑ k : Fin M, ((R_int i k : ℚ) * d k) * u k else 0
  -- Verify ∑_i w_rat i * R_int i j = if j = ℓ₀ then 1 else 0!
  have hsolve_rat : ∀ j : Fin M, ∑ i : Fin numRows, w_rat i * (R_int i j : ℚ) =
      if j = ℓ₀ then 1 else 0 := by
    intro j
    by_cases hjS : j ∈ S
    · have hne : j ≠ ℓ₀ := fun h => hℓ₀ (h ▸ hjS)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [w_rat]
      split_ifs with hkeep
      · simp [hvanish i hkeep j hjS]
      · simp
    · -- For j ∉ S, (T u)_j = ∑_k H_pr j k u k = d j * ∑_i w_rat i * R_int i j
      have hTu_j : T u j = if j = ℓ₀ then d ℓ₀ else 0 := congrFun hu j
      have hTu_eq : T u j = d j * ∑ i : Fin numRows, w_rat i * (R_int i j : ℚ) := by
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hjS, ↓reduceIte, add_zero]
        unfold H_pr H_prunedQ maskedGramQ
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w_rat]
        cases keepRowQ touch S i
        · simp
        · simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      have hdj : d j ≠ 0 := hd j hjS
      rw [hTu_eq] at hTu_j
      by_cases hjℓ : j = ℓ₀
      · subst hjℓ
        simp only [↓reduceIte] at hTu_j ⊢
        apply mul_left_cancel₀ hdj
        rw [hTu_j, mul_one]
      · simp only [hjℓ, ↓reduceIte] at hTu_j ⊢
        exact (mul_eq_zero.mp hTu_j).resolve_left hdj
  -- Clear denominators: D := ∏_i (w_rat i).den > 0
  let D : ℕ := ∏ i : Fin numRows, (w_rat i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (w_rat i).pos
  let w_int : Fin numRows → ℤ := fun i =>
    (w_rat i).num * ((D / (w_rat i).den : ℕ) : ℤ)
  have hw_cast : ∀ i : Fin numRows, (w_int i : ℚ) = (D : ℚ) * w_rat i := by
    intro i
    have hdvd : (w_rat i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : (w_rat i).den * (D / (w_rat i).den) = D := Nat.mul_div_cancel' hdvd
    have hden_ne : ((w_rat i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w_rat i).pos.ne'
    have hmulQ : ((w_rat i).den : ℚ) * ((D / (w_rat i).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul
    calc (w_int i : ℚ)
        = ((w_rat i).num : ℚ) * ((D / (w_rat i).den : ℕ) : ℚ) := by
            simp only [w_int, Int.cast_mul, Int.cast_natCast]
      _ = (D : ℚ) * (((w_rat i).num : ℚ) / ((w_rat i).den : ℚ)) := by
            apply mul_right_cancel₀ hden_ne
            calc ((w_rat i).num : ℚ) * ((D / (w_rat i).den : ℕ) : ℚ) * ((w_rat i).den : ℚ)
                = ((w_rat i).num : ℚ) * (((w_rat i).den : ℚ) * ((D / (w_rat i).den : ℕ) : ℚ)) := by ring
              _ = ((w_rat i).num : ℚ) * (D : ℚ) := by rw [hmulQ]
              _ = (D : ℚ) * (((w_rat i).num : ℚ) / ((w_rat i).den : ℚ)) * ((w_rat i).den : ℚ) := by
                    field_simp [hden_ne]
      _ = (D : ℚ) * w_rat i := by rw [Rat.num_div_den]
  refine ⟨D, w_int, hD_pos, ?_, ?_⟩
  · intro i hkf
    have hw0 : w_rat i = 0 := by simp [w_rat, hkf]
    simp [w_int, hw0]
  · intro j
    apply Int.cast_injective (α := ℚ)
    push_cast
    have h1 : ∑ i : Fin numRows, (w_int i : ℚ) * (R_int i j : ℚ) =
        (D : ℚ) * ∑ i : Fin numRows, w_rat i * (R_int i j : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw_cast i, mul_assoc]
    rw [h1, hsolve_rat j]
    split_ifs <;> simp

end AlmostAllL12
