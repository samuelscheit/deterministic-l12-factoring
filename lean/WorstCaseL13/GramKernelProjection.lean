/-
  WorstCaseL13/GramKernelProjection.lean
  ====================================================================
  Pillar 3 of Construction W1-B (Audits 2 & 5 Core):
  Exact Integer Bin-Pair Kernel Projection, Principal Minor Extraction,
  and Hilbert-Space Orthogonalization Duality.

    1. Gram Matrix Kernel & Rowspace Equivalence over any `LinearOrderedField`
       (instantiated for both `ℚ` and `ℝ`):
         `ker(Aᵀ A) = ker(A)` and `range(Aᵀ A) = range(Aᵀ)`.
    2. Positive determinant of every nonsingular principal minor `G_{J, J}`
       of `G = Aᵀ A` (`det_gram_pos_of_det_ne_zero`).
    3. Exact Integer Bin-Pair Kernel Projection (`int_binpair_kernel_projection`):
       for any integer matrix `A : Matrix (Fin R) (Fin M) ℤ` and any maximal-rank
       invertible principal minor `G_{J, J}` with `D_G = det(G_{J, J}) ≠ 0`,
       every integer bin-pair vector `ψ : Fin R → ℤ` projects to
         `z := D_G • ψ - A_{:, J} *ᵥ (adj(G_{J, J}) *ᵥ (A_{:, J}ᵀ *ᵥ ψ)) ∈ ℤ^R`
       satisfying `Aᵀ *ᵥ z = 0` IDENTICALLY over `ℤ`!
    4. Exact Integer Target Solve via Gram Principal Minor (`int_target_solve_via_gram`):
       `e_target ∈ range_ℚ(Aᵀ)` iff `w⁰ := A_{:, J} *ᵥ (adj(G_{J, J}) *ᵥ (e_target)_J) ∈ ℤ^R`
       satisfies `Aᵀ *ᵥ w⁰ = D_G • e_target` IDENTICALLY over `ℤ`!
    5. Exact Hilbert-Space Orthogonalization Duality Identity (`hilbert_orth_duality`):
       if `Ψ_raw` has orthonormal columns spanning `V`, and `Ψ_tilde` has orthonormal
       columns spanning `V ∩ W^⊥`, then for every `x`:
         `‖Ψ_tildeᵀ *ᵥ (L *ᵥ x)‖₂ = sInf { ‖Ψ_rawᵀ *ᵥ (L *ᵥ x + W *ᵥ λ)‖₂ | λ }`.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import WorstCaseL13.ToeplitzDecoupling
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators Matrix

namespace WorstCaseL13

/-! ### 1. Gram Matrix Kernel & Rowspace Equivalence (Universal over any `LinearOrderedField`) -/

/-- Exact Gram quadratic form identity `v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ∑ i, ((A *ᵥ v) i)^2`
    over any commutative ring. -/
theorem gram_quadForm_eq_sum_sq {ι κ K : Type*} [Fintype ι] [Fintype κ] [CommRing K]
    (A : Matrix ι κ K) (v : κ → K) :
    v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ∑ i : ι, ((A *ᵥ v) i) ^ 2 := by
  calc
    v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
    _ = (v ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ v) := Matrix.dotProduct_mulVec v Aᵀ (A *ᵥ v)
    _ = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = ∑ i : ι, ((A *ᵥ v) i) ^ 2 := by simp [dotProduct, sq]

/-- Over any linearly ordered field `K` (e.g. `ℚ` or `ℝ`),
    `ker(Aᵀ * A) = ker(A)` identically. -/
theorem gram_ker_eq_ker {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι κ K) :
    LinearMap.ker (Aᵀ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hGv
    have hsum : ∑ i : ι, ((A *ᵥ v) i) ^ 2 = 0 := by
      rw [← gram_quadForm_eq_sum_sq, hGv, dotProduct_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((A *ᵥ v) i))).mp hsum
    ext i
    exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  · intro hAv
    rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]

/-- Over any linearly ordered field `K` (e.g. `ℚ` or `ℝ`),
    `range(Aᵀ * A) = range(Aᵀ)` identically (since `(Aᵀ * A)ᵀ = Aᵀ * A`, this is also
    `rowspan(Aᵀ * A) = rowspan(A)`). -/
theorem gram_rowspan_eq_rowspan {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι κ K) :
    LinearMap.range (Aᵀ * A).mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨x, rfl⟩
    exact ⟨A *ᵥ x, by simp⟩
  · have hrG := LinearMap.finrank_range_add_finrank_ker (Aᵀ * A).mulVecLin
    have hrA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [gram_ker_eq_ker A] at hrG
    have hfin_eq : Module.finrank K (LinearMap.range (Aᵀ * A).mulVecLin) =
        Module.finrank K (LinearMap.range A.mulVecLin) := by omega
    rw [hfin_eq, Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    exact (Matrix.rank_transpose A).symm

/-- Casting an integer matrix to `ℚ` commutes with transpose, multiplication, and `mulVec`. -/
def castMatQ {ι κ : Type*} (A : Matrix ι κ ℤ) : Matrix ι κ ℚ :=
  A.map (Int.castRingHom ℚ)

theorem castMatQ_transpose {ι κ : Type*} (A : Matrix ι κ ℤ) :
    castMatQ Aᵀ = (castMatQ A)ᵀ := by
  ext i j; rfl

theorem castMatQ_mul {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ) :
    castMatQ (A * B) = castMatQ A * castMatQ B := by
  ext i j
  simp [castMatQ, Matrix.mul_apply]

theorem castMatQ_mulVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    castMatQ A *ᵥ (fun j => (v j : ℚ)) = fun i => ((A *ᵥ v) i : ℚ) := by
  ext i
  simp [castMatQ, Matrix.mulVec, dotProduct]

/-- **Positive Determinant of Nonsingular Principal Minor:**
    For any integer matrix `B : Matrix (Fin R) J ℤ`, if `(Bᵀ * B).det ≠ 0`, then
    `0 < (Bᵀ * B).det`. -/
theorem det_gram_pos_of_det_ne_zero {R : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix (Fin R) J ℤ) (hdet : (Bᵀ * B).det ≠ 0) :
    0 < (Bᵀ * B).det := by
  let BR : Matrix (Fin R) J ℝ := B.map (Int.castRingHom ℝ)
  let GR : Matrix J J ℝ := BRᵀ * BR
  have hGR_eq : GR = (Bᵀ * B).map (Int.castRingHom ℝ) := by
    ext i j; simp [GR, BR, Matrix.mul_apply]
  have hGR_det : GR.det = ((Bᵀ * B).det : ℝ) := by
    rw [hGR_eq]
    exact (RingHom.map_det (Int.castRingHom ℝ) (Bᵀ * B)).symm
  have hGR_det_ne : GR.det ≠ 0 := by
    rw [hGR_det]; exact_mod_cast hdet
  have hGR_herm : GR.IsHermitian := by
    ext i j
    simp [GR, Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have hGR_posdef : GR.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hGR_herm, fun x hx => ?_⟩
    have hquad : star x ⬝ᵥ (GR *ᵥ x) = ∑ i : Fin R, ((BR *ᵥ x) i) ^ 2 := by
      simpa [GR] using gram_quadForm_eq_sum_sq BR x
    rw [hquad]
    have hnn : 0 ≤ ∑ i : Fin R, ((BR *ᵥ x) i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((BR *ᵥ x) i))).mp h0.symm
    have hBx0 : BR *ᵥ x = 0 := by
      ext i; exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    have hGx0 : GR *ᵥ x = 0 := by
      rw [show GR = BRᵀ * BR from rfl, ← Matrix.mulVec_mulVec, hBx0, Matrix.mulVec_zero]
    have hdx0 : GR.det • x = 0 := by
      calc GR.det • x = (GR.adjugate * GR) *ᵥ x := by
            rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = GR.adjugate *ᵥ (GR *ᵥ x) := (Matrix.mulVec_mulVec x GR.adjugate GR).symm
        _ = 0 := by rw [hGx0, Matrix.mulVec_zero]
    exact hx ((smul_eq_zero.mp hdx0).resolve_left hGR_det_ne)
  have hposR : (0 : ℝ) < GR.det := hGR_posdef.det_pos
  rw [hGR_det] at hposR
  exact_mod_cast hposR

/-! ### 2. Exact Integer Bin-Pair Kernel Projection & Principal Minor Target Solve -/

/-- Helper: if `J : Finset (Fin M)` indexes a maximal-rank invertible principal minor
    of `A : Matrix (Fin R) (Fin M) ℚ` (`det(A_Jᵀ A_J) ≠ 0` and `J.card = A.rank`),
    then `A_J` spans the full column space of `A`. -/
theorem submatrix_range_eq_of_max_rank {R M : ℕ}
    (A : Matrix (Fin R) (Fin M) ℚ) (J : Finset (Fin M))
    (hdet : ((A.submatrix id (Subtype.val : J → Fin M))ᵀ *
              A.submatrix id (Subtype.val : J → Fin M)).det ≠ 0)
    (hcard : J.card = A.rank) :
    LinearMap.range (A.submatrix id (Subtype.val : J → Fin M)).mulVecLin =
      LinearMap.range A.mulVecLin := by
  let AJ : Matrix (Fin R) J ℚ := A.submatrix id Subtype.val
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨u, rfl⟩
    let v : Fin M → ℚ := fun c => if hc : c ∈ J then u ⟨c, hc⟩ else 0
    refine ⟨v, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, v]
    have hfilt : ∑ c : Fin M, A i c * (if hc : c ∈ J then u ⟨c, hc⟩ else 0) =
        ∑ c ∈ Finset.univ.filter (· ∈ J), A i c * (if hc : c ∈ J then u ⟨c, hc⟩ else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c ∈ J <;> simp [hc]
    rw [hfilt]
    refine (Finset.sum_bij (fun (j : J) _ => j.val) ?_ ?_ ?_ ?_).symm
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro c hc
      have hcJ : c ∈ J := (Finset.mem_filter.mp hc).2
      exact ⟨⟨c, hcJ⟩, Finset.mem_univ _, rfl⟩
    · intro j _; simp [j.property]
  · have hkerG : LinearMap.ker (AJᵀ * AJ).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
      have hdu : (AJᵀ * AJ).det • u = 0 := by
        calc (AJᵀ * AJ).det • u = ((AJᵀ * AJ).adjugate * (AJᵀ * AJ)) *ᵥ u := by
              rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = (AJᵀ * AJ).adjugate *ᵥ ((AJᵀ * AJ) *ᵥ u) := (Matrix.mulVec_mulVec u _ _).symm
          _ = 0 := by rw [hu, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp hdu).resolve_left hdet
    have hkerA : LinearMap.ker AJ.mulVecLin = ⊥ := by
      rw [← gram_ker_eq_ker AJ, hkerG]
    have hrn := LinearMap.finrank_range_add_finrank_ker AJ.mulVecLin
    rw [hkerA, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_coe] at hrn
    rw [hrn, hcard, Matrix.finrank_range_mulVecLin]

/-- **Exact Integer Bin-Pair Kernel Projection (Audit 5 Core):**
    For any integer matrix `A : Matrix (Fin R) (Fin M) ℤ`, Gram matrix `G = Aᵀ * A`,
    and any maximal-rank invertible principal submatrix `G_{J, J}` (`D_G = det(G_{J, J}) ≠ 0`,
    `J.card = rank_ℚ(A)`), for EVERY integer bin-pair vector `ψ : Fin R → ℤ`:
      `z := D_G • ψ - A_{:, J} *ᵥ (adj(G_{J, J}) *ᵥ (A_{:, J}ᵀ *ᵥ ψ)) ∈ ℤ^R`
    satisfies **`Aᵀ *ᵥ z = 0` identically over `ℤ`** (and `0 < D_G`)! -/
theorem int_binpair_kernel_projection {R M : ℕ}
    (A : Matrix (Fin R) (Fin M) ℤ) (J : Finset (Fin M))
    (hdet : ((Aᵀ * A).submatrix (Subtype.val : J → Fin M) (Subtype.val : J → Fin M)).det ≠ 0)
    (hcard : J.card = (castMatQ A).rank)
    (ψ : Fin R → ℤ) :
    let G := Aᵀ * A
    let G_JJ : Matrix J J ℤ := G.submatrix Subtype.val Subtype.val
    let A_J : Matrix (Fin R) J ℤ := A.submatrix id Subtype.val
    let D_G : ℤ := G_JJ.det
    let z : Fin R → ℤ := D_G • ψ - A_J *ᵥ (G_JJ.adjugate *ᵥ (A_Jᵀ *ᵥ ψ))
    0 < D_G ∧ Aᵀ *ᵥ z = 0 := by
  intro G G_JJ A_J D_G z
  have hGJJ_eq : G_JJ = A_Jᵀ * A_J := by
    ext j₁ j₂
    simp [G_JJ, G, A_J, Matrix.mul_apply]
  have hDG_pos : 0 < D_G := by
    rw [show D_G = (A_Jᵀ * A_J).det by rw [← hGJJ_eq]]
    exact det_gram_pos_of_det_ne_zero A_J (by rwa [← hGJJ_eq])
  refine ⟨hDG_pos, ?_⟩
  -- Step 1: `A_Jᵀ *ᵥ z = 0` directly from `G_JJ * adj(G_JJ) = D_G • 1`
  have hAJ_z : A_Jᵀ *ᵥ z = 0 := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [Matrix.mulVec_mulVec, ← hGJJ_eq, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  -- Step 2: Lift to `ℚ` and use `range(A_{:, J, ℚ}) = range(A_ℚ)` to kill ALL columns `c : Fin M`!
  let AQ := castMatQ A
  let AJQ : Matrix (Fin R) J ℚ := AQ.submatrix id Subtype.val
  have hAJQ_eq : AJQ = castMatQ A_J := by ext i j; rfl
  have hdetQ : (AJQᵀ * AJQ).det ≠ 0 := by
    have hmul : AJQᵀ * AJQ = castMatQ G_JJ := by
      rw [hAJQ_eq, ← castMatQ_transpose, ← castMatQ_mul, ← hGJJ_eq]
    rw [hmul, show (castMatQ G_JJ).det = (G_JJ.det : ℚ) from by
      simpa [castMatQ] using (RingHom.map_det (Int.castRingHom ℚ) G_JJ).symm]
    exact_mod_cast hdet
  have hrange := submatrix_range_eq_of_max_rank AQ J hdetQ hcard
  ext c
  -- Write column `c` of `AQ` as `AJQ *ᵥ u` for some `u : J → ℚ`
  have hcol_mem : AQ *ᵥ Pi.single c 1 ∈ LinearMap.range AJQ.mulVecLin := by
    rw [hrange]
    exact ⟨Pi.single c 1, rfl⟩
  obtain ⟨u, hu⟩ := hcol_mem
  have hcol_eq : (fun i => AQ i c) = AJQ *ᵥ u := by
    have h1 : AQ *ᵥ Pi.single c 1 = fun i => AQ i c := by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← h1]
    exact hu.symm
  -- Compute `(AQᵀ *ᵥ zQ) c = (col_c AQ) ⬝ᵥ zQ = (AJQ *ᵥ u) ⬝ᵥ zQ = u ⬝ᵥ (AJQᵀ *ᵥ zQ) = 0`
  have hzQ : ((Aᵀ *ᵥ z) c : ℚ) = 0 := by
    calc ((Aᵀ *ᵥ z) c : ℚ)
        = (AQᵀ *ᵥ (fun i => (z i : ℚ))) c := by
          rw [← castMatQ_transpose, castMatQ_mulVec]
      _ = (fun i => AQ i c) ⬝ᵥ (fun i => (z i : ℚ)) := by
          simp [Matrix.mulVec, dotProduct]
      _ = (AJQ *ᵥ u) ⬝ᵥ (fun i => (z i : ℚ)) := by rw [hcol_eq]
      _ = (u ᵥ* AJQᵀ) ⬝ᵥ (fun i => (z i : ℚ)) := by rw [Matrix.vecMul_transpose]
      _ = u ⬝ᵥ (AJQᵀ *ᵥ (fun i => (z i : ℚ))) := (Matrix.dotProduct_mulVec u AJQᵀ _).symm
      _ = u ⬝ᵥ (fun j => ((A_Jᵀ *ᵥ z) j : ℚ)) := by
          rw [hAJQ_eq, ← castMatQ_transpose, castMatQ_mulVec]
      _ = 0 := by rw [hAJ_z]; simp
  exact_mod_cast hzQ

/-- **Exact Integer Target Solve via Gram Principal Minor (Audit 5 Core):**
    Under the same maximal-rank principal minor hypotheses (`D_G = det(G_{J, J}) ≠ 0`,
    `J.card = rank_ℚ(A)`), for any target integer vector `e_target : Fin M → ℤ`, define
      `w⁰ := A_{:, J} *ᵥ (adj(G_{J, J}) *ᵥ (e_target)_J) ∈ ℤ^R`.
    Then:
    1. `Aᵀ *ᵥ w⁰ = G_{:, J} *ᵥ (adj(G_{J, J}) *ᵥ (e_target)_J)` identically over `ℤ`, and
    2. `e_target ∈ range_ℚ(Aᵀ)` IF AND ONLY IF **`Aᵀ *ᵥ w⁰ = D_G • e_target` over `ℤ`**! -/
theorem int_target_solve_via_gram {R M : ℕ}
    (A : Matrix (Fin R) (Fin M) ℤ) (J : Finset (Fin M))
    (hdet : ((Aᵀ * A).submatrix (Subtype.val : J → Fin M) (Subtype.val : J → Fin M)).det ≠ 0)
    (hcard : J.card = (castMatQ A).rank)
    (e_target : Fin M → ℤ) :
    let G := Aᵀ * A
    let G_JJ : Matrix J J ℤ := G.submatrix Subtype.val Subtype.val
    let A_J : Matrix (Fin R) J ℤ := A.submatrix id Subtype.val
    let D_G : ℤ := G_JJ.det
    let e_J : J → ℤ := fun j => e_target j.val
    let w₀ : Fin R → ℤ := A_J *ᵥ (G_JJ.adjugate *ᵥ e_J)
    Aᵀ *ᵥ w₀ = G.submatrix id Subtype.val *ᵥ (G_JJ.adjugate *ᵥ e_J) ∧
    ((fun c => (e_target c : ℚ)) ∈ LinearMap.range (castMatQ A)ᵀ.mulVecLin ↔
      Aᵀ *ᵥ w₀ = D_G • e_target) := by
  intro G G_JJ A_J D_G e_J w₀
  have hGJJ_eq : G_JJ = A_Jᵀ * A_J := by
    ext j₁ j₂; simp [G_JJ, G, A_J, Matrix.mul_apply]
  have hGJ_eq : G.submatrix id Subtype.val = Aᵀ * A_J := by
    ext c j; simp [G, A_J, Matrix.mul_apply]
  have hmat_id : Aᵀ *ᵥ w₀ = G.submatrix id Subtype.val *ᵥ (G_JJ.adjugate *ᵥ e_J) := by
    rw [hGJ_eq, Matrix.mulVec_mulVec]
  refine ⟨hmat_id, ?_⟩
  let AQ := castMatQ A
  let AJQ : Matrix (Fin R) J ℚ := AQ.submatrix id Subtype.val
  have hAJQ_eq : AJQ = castMatQ A_J := by ext i j; rfl
  have hdetQ : (AJQᵀ * AJQ).det ≠ 0 := by
    have hmul : AJQᵀ * AJQ = castMatQ G_JJ := by
      rw [hAJQ_eq, ← castMatQ_transpose, ← castMatQ_mul, ← hGJJ_eq]
    rw [hmul, show (castMatQ G_JJ).det = (G_JJ.det : ℚ) from by
      simpa [castMatQ] using (RingHom.map_det (Int.castRingHom ℚ) G_JJ).symm]
    exact_mod_cast hdet
  constructor
  · rintro ⟨x, hx⟩
    -- On `J`: `A_Jᵀ *ᵥ w₀ = D_G • e_J`
    have hAJ_w0 : A_Jᵀ *ᵥ w₀ = D_G • e_J := by
      calc A_Jᵀ *ᵥ w₀ = (A_Jᵀ * A_J) *ᵥ (G_JJ.adjugate *ᵥ e_J) := Matrix.mulVec_mulVec _ _ _
        _ = (G_JJ * G_JJ.adjugate) *ᵥ e_J := by rw [← hGJJ_eq, Matrix.mulVec_mulVec]
        _ = D_G • e_J := by rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    -- Residual `y := w₀_Q - D_G • x` satisfies `AJQᵀ *ᵥ y = 0`
    let y : Fin R → ℚ := (fun i => (w₀ i : ℚ)) - (D_G : ℚ) • x
    have hAJQ_y : AJQᵀ *ᵥ y = 0 := by
      ext j
      have h1 : (AJQᵀ *ᵥ (fun i => (w₀ i : ℚ))) j = (D_G : ℚ) * (e_target j.val : ℚ) := by
        rw [hAJQ_eq, ← castMatQ_transpose, castMatQ_mulVec]
        simp [hAJ_w0, e_J]
      have h2 : (AJQᵀ *ᵥ x) j = (e_target j.val : ℚ) := by
        have hxj : (AQᵀ *ᵥ x) j.val = (e_target j.val : ℚ) := congrFun hx j.val
        simpa [AJQ, Matrix.mulVec, dotProduct] using hxj
      simp [y, Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h2]
    -- Lift from `J` to all columns `c : Fin M` using `range(AJQ) = range(AQ)`
    have hrange := submatrix_range_eq_of_max_rank AQ J hdetQ hcard
    ext c
    have hcol_mem : AQ *ᵥ Pi.single c 1 ∈ LinearMap.range AJQ.mulVecLin := by
      rw [hrange]; exact ⟨Pi.single c 1, rfl⟩
    obtain ⟨u, hu⟩ := hcol_mem
    have hcol_eq : (fun i => AQ i c) = AJQ *ᵥ u := by
      have h1 : AQ *ᵥ Pi.single c 1 = fun i => AQ i c := by
        ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← h1]; exact hu.symm
    have hyc : (AQᵀ *ᵥ y) c = 0 := by
      calc (AQᵀ *ᵥ y) c = (fun i => AQ i c) ⬝ᵥ y := by simp [Matrix.mulVec, dotProduct]
        _ = (AJQ *ᵥ u) ⬝ᵥ y := by rw [hcol_eq]
        _ = (u ᵥ* AJQᵀ) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
        _ = u ⬝ᵥ (AJQᵀ *ᵥ y) := (Matrix.dotProduct_mulVec u AJQᵀ y).symm
        _ = 0 := by rw [hAJQ_y, dotProduct_zero]
    have heqQ : ((Aᵀ *ᵥ w₀) c : ℚ) = ((D_G • e_target) c : ℚ) := by
      have hsplit : (AQᵀ *ᵥ y) c = ((Aᵀ *ᵥ w₀) c : ℚ) - (D_G : ℚ) * (e_target c : ℚ) := by
        have hxc : (AQᵀ *ᵥ x) c = (e_target c : ℚ) := congrFun hx c
        simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [hxc, ← castMatQ_transpose, castMatQ_mulVec]
      rw [hyc] at hsplit
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      linarith
    exact_mod_cast heqQ
  · intro heq
    have hDG_neQ : (D_G : ℚ) ≠ 0 := by exact_mod_cast hdet
    refine ⟨(D_G : ℚ)⁻¹ • (fun i => (w₀ i : ℚ)), ?_⟩
    ext c
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [← castMatQ_transpose, castMatQ_mulVec, heq]
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    field_simp

/-! ### 3. Hilbert-Space Orthogonalization Duality Identity (Audit 2 Core) -/

/-- For any matrix `Ψ` with orthonormal columns (`Ψᵀ * Ψ = 1`), `Ψ` is an `ℓ₂`-isometry:
    `l2Norm (Ψ *ᵥ c) = l2Norm c`. -/
theorem l2Norm_mulVec_of_orthonormal {R k : ℕ} (Ψ : Matrix (Fin R) (Fin k) ℝ)
    (horth : Ψᵀ * Ψ = 1) (c : Fin k → ℝ) :
    l2Norm (Ψ *ᵥ c) = l2Norm c := by
  unfold l2Norm
  congr 1
  rw [← gram_quadForm_eq_sum_sq, horth, Matrix.one_mulVec]
  simp [dotProduct, sq]

/-- **Exact Hilbert-Space Orthogonalization Duality Identity (Audit 2 Core):**
    Let `Ψ_raw : Matrix (Fin R) (Fin k) ℝ` have orthonormal columns (`Ψ_rawᵀ * Ψ_raw = 1`)
    spanning `V = col(Ψ_raw)`, and let `Ψ_tilde : Matrix (Fin R) (Fin m) ℝ` have orthonormal
    columns (`Ψ_tildeᵀ * Ψ_tilde = 1`) spanning `V ∩ W^⊥` (i.e., `u ∈ range Ψ_tilde ↔
    u ∈ range Ψ_raw ∧ Wᵀ *ᵥ u = 0`).
    Then for EVERY matrix `L : Matrix (Fin R) (Fin t) ℝ` and EVERY vector `x : Fin t → ℝ`:
      1. `∀ λ, ‖Ψ_tildeᵀ *ᵥ (L *ᵥ x)‖₂ ≤ ‖Ψ_rawᵀ *ᵥ (L *ᵥ x + W *ᵥ λ)‖₂`,
      2. `∃ λ*, ‖Ψ_tildeᵀ *ᵥ (L *ᵥ x)‖₂ = ‖Ψ_rawᵀ *ᵥ (L *ᵥ x + W *ᵥ λ*)‖₂`, and
      3. `‖Ψ_tildeᵀ *ᵥ (L *ᵥ x)‖₂ = sInf (Set.range fun λ => ‖Ψ_rawᵀ *ᵥ (L *ᵥ x + W *ᵥ λ)‖₂)`. -/
theorem hilbert_orth_duality {R k m s t : ℕ}
    (Ψ_raw : Matrix (Fin R) (Fin k) ℝ)
    (Ψ_tilde : Matrix (Fin R) (Fin m) ℝ)
    (W : Matrix (Fin R) (Fin s) ℝ)
    (L : Matrix (Fin R) (Fin t) ℝ)
    (hraw_orth : Ψ_rawᵀ * Ψ_raw = 1)
    (htilde_orth : Ψ_tildeᵀ * Ψ_tilde = 1)
    (hspan : ∀ u : Fin R → ℝ,
      u ∈ LinearMap.range Ψ_tilde.mulVecLin ↔
        (u ∈ LinearMap.range Ψ_raw.mulVecLin ∧ Wᵀ *ᵥ u = 0))
    (x : Fin t → ℝ) :
    let v : Fin R → ℝ := L *ᵥ x
    (∀ lam : Fin s → ℝ,
      l2Norm (Ψ_tildeᵀ *ᵥ v) ≤ l2Norm (Ψ_rawᵀ *ᵥ (v + W *ᵥ lam))) ∧
    (∃ lam_opt : Fin s → ℝ,
      l2Norm (Ψ_tildeᵀ *ᵥ v) = l2Norm (Ψ_rawᵀ *ᵥ (v + W *ᵥ lam_opt))) ∧
    l2Norm (Ψ_tildeᵀ *ᵥ v) =
      sInf (Set.range fun lam : Fin s → ℝ => l2Norm (Ψ_rawᵀ *ᵥ (v + W *ᵥ lam))) := by
  intro v
  -- Helper: `Ψ_raw * Ψ_rawᵀ` acts as identity on `range Ψ_raw`
  have hproj_raw : ∀ u ∈ LinearMap.range Ψ_raw.mulVecLin, Ψ_raw *ᵥ (Ψ_rawᵀ *ᵥ u) = u := by
    rintro u ⟨c, rfl⟩
    simp [Matrix.mulVec_mulVec, hraw_orth]
  -- Helper: `Ψ_tildeᵀ *ᵥ (W *ᵥ lam) = 0` for all `lam`
  have htilde_W : ∀ lam : Fin s → ℝ, Ψ_tildeᵀ *ᵥ (W *ᵥ lam) = 0 := by
    intro lam
    ext j
    have hcol_mem : Ψ_tilde *ᵥ Pi.single j 1 ∈ LinearMap.range Ψ_tilde.mulVecLin :=
      ⟨Pi.single j 1, rfl⟩
    have hW_col : Wᵀ *ᵥ (Ψ_tilde *ᵥ Pi.single j 1) = 0 := ((hspan _).mp hcol_mem).2
    have hcol_eq : (fun i => Ψ_tilde i j) = Ψ_tilde *ᵥ Pi.single j 1 := by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    calc (Ψ_tildeᵀ *ᵥ (W *ᵥ lam)) j
        = (fun i => Ψ_tilde i j) ⬝ᵥ (W *ᵥ lam) := by simp [Matrix.mulVec, dotProduct]
      _ = (Ψ_tilde *ᵥ Pi.single j 1) ⬝ᵥ (W *ᵥ lam) := by rw [hcol_eq]
      _ = ((Ψ_tilde *ᵥ Pi.single j 1) ᵥ* W) ⬝ᵥ lam := Matrix.dotProduct_mulVec _ W lam
      _ = (Wᵀ *ᵥ (Ψ_tilde *ᵥ Pi.single j 1)) ⬝ᵥ lam := by rw [Matrix.mulVec_transpose]
      _ = 0 := by rw [hW_col, zero_dotProduct]
  -- Helper: `(Ψ_tildeᵀ * Ψ_raw) *ᵥ (Ψ_rawᵀ *ᵥ y) = Ψ_tildeᵀ *ᵥ y` for all `y`
  have htilde_proj : ∀ y : Fin R → ℝ, Ψ_tildeᵀ *ᵥ (Ψ_raw *ᵥ (Ψ_rawᵀ *ᵥ y)) = Ψ_tildeᵀ *ᵥ y := by
    intro y
    ext j
    have hcol_mem : Ψ_tilde *ᵥ Pi.single j 1 ∈ LinearMap.range Ψ_raw.mulVecLin :=
      ((hspan _).mp ⟨Pi.single j 1, rfl⟩).1
    have hcol_fix := hproj_raw _ hcol_mem
    have hcol_eq : (fun i => Ψ_tilde i j) = Ψ_tilde *ᵥ Pi.single j 1 := by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    calc (Ψ_tildeᵀ *ᵥ (Ψ_raw *ᵥ (Ψ_rawᵀ *ᵥ y))) j
        = (fun i => Ψ_tilde i j) ⬝ᵥ (Ψ_raw *ᵥ (Ψ_rawᵀ *ᵥ y)) := by
          simp [Matrix.mulVec, dotProduct]
      _ = (Ψ_tilde *ᵥ Pi.single j 1) ⬝ᵥ (Ψ_raw *ᵥ (Ψ_rawᵀ *ᵥ y)) := by rw [hcol_eq]
      _ = (Ψ_rawᵀ *ᵥ (Ψ_tilde *ᵥ Pi.single j 1)) ⬝ᵥ (Ψ_rawᵀ *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (Ψ_raw *ᵥ (Ψ_rawᵀ *ᵥ (Ψ_tilde *ᵥ Pi.single j 1))) ⬝ᵥ y := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = (Ψ_tilde *ᵥ Pi.single j 1) ⬝ᵥ y := by rw [hcol_fix]
      _ = (fun i => Ψ_tilde i j) ⬝ᵥ y := by rw [← hcol_eq]
      _ = (Ψ_tildeᵀ *ᵥ y) j := by simp [Matrix.mulVec, dotProduct]
  -- Part 1: Lower bound for every `lam : Fin s → ℝ`
  have hlb : ∀ lam : Fin s → ℝ,
      l2Norm (Ψ_tildeᵀ *ᵥ v) ≤ l2Norm (Ψ_rawᵀ *ᵥ (v + W *ᵥ lam)) := by
    intro lam
    set a := Ψ_tildeᵀ *ᵥ v
    set u := Ψ_tilde *ᵥ a
    have hu_mem : u ∈ LinearMap.range Ψ_raw.mulVecLin ∧ Wᵀ *ᵥ u = 0 :=
      (hspan u).mp ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hu_mem.1
    have hc' : Ψ_raw *ᵥ c = u := hc
    have hc_norm : l2Norm c = l2Norm a := by
      rw [← l2Norm_mulVec_of_orthonormal Ψ_raw hraw_orth c, hc',
          l2Norm_mulVec_of_orthonormal Ψ_tilde htilde_orth a]
    have hdot_eq : c ⬝ᵥ (Ψ_rawᵀ *ᵥ (v + W *ᵥ lam)) = (l2Norm a) ^ 2 := by
      have h1 : c ⬝ᵥ (Ψ_rawᵀ *ᵥ (v + W *ᵥ lam)) = u ⬝ᵥ (v + W *ᵥ lam) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hc']
      have h2 : u ⬝ᵥ (W *ᵥ lam) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu_mem.2, zero_dotProduct]
      have h3 : u ⬝ᵥ v = (l2Norm a) ^ 2 := by
        rw [show u ⬝ᵥ v = a ⬝ᵥ a from by
          calc (Ψ_tilde *ᵥ a) ⬝ᵥ v = (a ᵥ* Ψ_tildeᵀ) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
            _ = a ⬝ᵥ (Ψ_tildeᵀ *ᵥ v) := (Matrix.dotProduct_mulVec a Ψ_tildeᵀ v).symm]
        unfold l2Norm
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        simp [dotProduct, sq]
      rw [h1, dotProduct_add, h2, add_zero, h3]
    have hcs := abs_dotProduct_le_l2Norm c (Ψ_rawᵀ *ᵥ (v + W *ᵥ lam))
    rw [hdot_eq, abs_of_nonneg (sq_nonneg _), hc_norm] at hcs
    by_cases ha0 : l2Norm a = 0
    · rw [ha0]; exact l2Norm_nonneg _
    · have ha_pos : 0 < l2Norm a := lt_of_le_of_ne (l2Norm_nonneg a) (Ne.symm ha0)
      nlinarith
  -- Part 2: Attainment via `gram_rowspan_eq_rowspan` on `M = Ψ_rawᵀ * W`!
  have hatt : ∃ lam_opt : Fin s → ℝ,
      l2Norm (Ψ_tildeᵀ *ᵥ v) = l2Norm (Ψ_rawᵀ *ᵥ (v + W *ᵥ lam_opt)) := by
    let M : Matrix (Fin k) (Fin s) ℝ := Ψ_rawᵀ * W
    let b : Fin k → ℝ := Ψ_rawᵀ *ᵥ v
    have hmem : Mᵀ *ᵥ b ∈ LinearMap.range (Mᵀ * M).mulVecLin := by
      rw [gram_rowspan_eq_rowspan M]
      exact ⟨b, rfl⟩
    obtain ⟨μ, hμ⟩ := hmem
    have hμ' : (Mᵀ * M) *ᵥ μ = Mᵀ *ᵥ b := hμ
    refine ⟨-μ, ?_⟩
    set r : Fin k → ℝ := Ψ_rawᵀ *ᵥ (v + W *ᵥ (-μ))
    have hr_eq : r = b - M *ᵥ μ := by
      simp [r, b, M, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_add_neg]
    have hMr0 : Mᵀ *ᵥ r = 0 := by
      rw [hr_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec μ Mᵀ M, hμ', sub_self]
    have hWu0 : Wᵀ *ᵥ (Ψ_raw *ᵥ r) = 0 := by
      have hMT : Mᵀ = Wᵀ * Ψ_raw := by simp [M, Matrix.transpose_mul]
      rw [Matrix.mulVec_mulVec, ← hMT]
      exact hMr0
    have hu_tilde : Ψ_raw *ᵥ r ∈ LinearMap.range Ψ_tilde.mulVecLin :=
      (hspan (Ψ_raw *ᵥ r)).mpr ⟨⟨r, rfl⟩, hWu0⟩
    obtain ⟨d, hd⟩ := hu_tilde
    have hd' : Ψ_tilde *ᵥ d = Ψ_raw *ᵥ r := hd
    have hd_eq : d = Ψ_tildeᵀ *ᵥ v := by
      calc d = Ψ_tildeᵀ *ᵥ (Ψ_tilde *ᵥ d) := by
            rw [Matrix.mulVec_mulVec, htilde_orth, Matrix.one_mulVec]
        _ = Ψ_tildeᵀ *ᵥ (Ψ_raw *ᵥ r) := by rw [hd']
        _ = Ψ_tildeᵀ *ᵥ (v + W *ᵥ (-μ)) := htilde_proj (v + W *ᵥ (-μ))
        _ = Ψ_tildeᵀ *ᵥ v := by rw [Matrix.mulVec_add, htilde_W (-μ), add_zero]
    rw [← hd_eq, ← l2Norm_mulVec_of_orthonormal Ψ_tilde htilde_orth d, hd',
        l2Norm_mulVec_of_orthonormal Ψ_raw hraw_orth r]
  -- Part 3: Conclude `sInf` equality
  refine ⟨hlb, hatt, ?_⟩
  obtain ⟨lam_opt, hopt⟩ := hatt
  apply le_antisymm
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨lam, rfl⟩
    exact hlb lam
  · rw [hopt]
    exact csInf_le ⟨0, by rintro _ ⟨lam, rfl⟩; exact l2Norm_nonneg _⟩ ⟨lam_opt, rfl⟩

/-! ### 4. 2-Line Centered Cauchy–Schwarz Loewner Dominance (Clean-Smooth Peeling Core) -/

/-- **Rank-1 Centered Outer-Product Loewner Inequality:**
    For all vectors `u, v, x : Fin m → ℝ`,
      `((u - v) ⬝ᵥ x)² ≤ 2 (u ⬝ᵥ x)² + 2 (v ⬝ᵥ x)²`,
    since the residual is identically `((u + v) ⬝ᵥ x)² ≥ 0`
    (equivalently `(u - v)(u - v)ᵀ ⪯ 2 u uᵀ + 2 v vᵀ` in the Loewner order). -/
theorem centered_outer_loewner_le {m : ℕ} (u v x : Fin m → ℝ) :
    ((u - v) ⬝ᵥ x) ^ 2 ≤ 2 * (u ⬝ᵥ x) ^ 2 + 2 * (v ⬝ᵥ x) ^ 2 := by
  have hsub : (u - v) ⬝ᵥ x = u ⬝ᵥ x - v ⬝ᵥ x := by
    simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  nlinarith [sq_nonneg (u ⬝ᵥ x + v ⬝ᵥ x)]

/-- **2-Line Centered Cauchy–Schwarz Loewner Dominance (Clean-Smooth `Q_max = B²` Peeling):**
    For any row matrix `R_mat : Matrix (Fin n) (Fin m) ℝ`, deleted-row subset `S_del : Finset (Fin n)`
    whose rows each have at most `ω_max` nonzero entries, and any centering vector `μ : Fin m → ℝ`,
    every `x : Fin m → ℝ` satisfies the exact Loewner quadratic-form bound:
      `∑ i ∈ S_del, ((R_mat i - μ) ⬝ᵥ x)²
        ≤ 2 ω_max ∑ j, (∑ i ∈ S_del, (R_mat i j)²) (x j)² + 2 |S_del| (μ ⬝ᵥ x)²`.
    Thus `P_cent(S)_{G,G} ⪯ 2 ω_max diag(∑_{i ∈ S_del} u_{i,p}²) + 2 η_del ē_G ē_Gᵀ`,
    eliminating all 3-ideal off-diagonal observables completely! -/
theorem centered_cauchy_schwarz_loewner_le {n m : ℕ}
    (R_mat : Matrix (Fin n) (Fin m) ℝ) (S_del : Finset (Fin n)) (ω_max : ℕ)
    (hsupp : ∀ i ∈ S_del, (Finset.univ.filter (fun j : Fin m => R_mat i j ≠ 0)).card ≤ ω_max)
    (μ x : Fin m → ℝ) :
    ∑ i ∈ S_del, ((R_mat i - μ) ⬝ᵥ x) ^ 2 ≤
      2 * (ω_max : ℝ) * (∑ j : Fin m, (∑ i ∈ S_del, (R_mat i j) ^ 2) * (x j) ^ 2) +
      2 * (S_del.card : ℝ) * (μ ⬝ᵥ x) ^ 2 := by
  -- Step 1 (Line 1): Apply `centered_outer_loewner_le` row by row
  have hline1 : ∀ i ∈ S_del,
      ((R_mat i - μ) ⬝ᵥ x) ^ 2 ≤
        2 * (ω_max : ℝ) * (∑ j : Fin m, (R_mat i j) ^ 2 * (x j) ^ 2) +
        2 * (μ ⬝ᵥ x) ^ 2 := by
    intro i hi
    have h1 := centered_outer_loewner_le (R_mat i) μ x
    -- Step 2 (Line 2): Support-restricted Cauchy–Schwarz `(R_mat i ⬝ᵥ x)² ≤ ω_max ∑_j (R_mat i j)² (x j)²`
    let supp_i : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => R_mat i j ≠ 0)
    have hdot_supp : R_mat i ⬝ᵥ x = ∑ j ∈ supp_i, R_mat i j * x j := by
      unfold dotProduct
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : R_mat i j = 0 <;> simp [h0]
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq supp_i (fun _ => (1 : ℝ)) (fun j => R_mat i j * x j)
    have hcs : (∑ j ∈ supp_i, R_mat i j * x j) ^ 2 ≤
        (supp_i.card : ℝ) * ∑ j ∈ supp_i, (R_mat i j * x j) ^ 2 := by
      simpa [Finset.sum_const, nsmul_eq_mul] using hcs_raw
    have hsum_sub :
        ∑ j ∈ supp_i, (R_mat i j * x j) ^ 2 ≤ ∑ j : Fin m, (R_mat i j) ^ 2 * (x j) ^ 2 := by
      calc ∑ j ∈ supp_i, (R_mat i j * x j) ^ 2
          = ∑ j ∈ supp_i, (R_mat i j) ^ 2 * (x j) ^ 2 :=
            Finset.sum_congr rfl fun j _ => mul_pow _ _ 2
        _ ≤ ∑ j : Fin m, (R_mat i j) ^ 2 * (x j) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
              mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hcard_le : (supp_i.card : ℝ) ≤ (ω_max : ℝ) := Nat.cast_le.mpr (hsupp i hi)
    have h2 : (R_mat i ⬝ᵥ x) ^ 2 ≤ (ω_max : ℝ) * ∑ j : Fin m, (R_mat i j) ^ 2 * (x j) ^ 2 := by
      rw [hdot_supp]
      calc (∑ j ∈ supp_i, R_mat i j * x j) ^ 2
          ≤ (supp_i.card : ℝ) * ∑ j ∈ supp_i, (R_mat i j * x j) ^ 2 := hcs
        _ ≤ (ω_max : ℝ) * ∑ j ∈ supp_i, (R_mat i j * x j) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun j _ => sq_nonneg _)
        _ ≤ (ω_max : ℝ) * ∑ j : Fin m, (R_mat i j) ^ 2 * (x j) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sub (Nat.cast_nonneg ω_max)
    linarith
  -- Sum over `i ∈ S_del` and exchange summation order
  calc ∑ i ∈ S_del, ((R_mat i - μ) ⬝ᵥ x) ^ 2
      ≤ ∑ i ∈ S_del, (2 * (ω_max : ℝ) * (∑ j : Fin m, (R_mat i j) ^ 2 * (x j) ^ 2) +
          2 * (μ ⬝ᵥ x) ^ 2) := Finset.sum_le_sum hline1
    _ = 2 * (ω_max : ℝ) * (∑ i ∈ S_del, ∑ j : Fin m, (R_mat i j) ^ 2 * (x j) ^ 2) +
        2 * (S_del.card : ℝ) * (μ ⬝ᵥ x) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
    _ = 2 * (ω_max : ℝ) * (∑ j : Fin m, (∑ i ∈ S_del, (R_mat i j) ^ 2) * (x j) ^ 2) +
        2 * (S_del.card : ℝ) * (μ ⬝ᵥ x) ^ 2 := by
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

end WorstCaseL13
