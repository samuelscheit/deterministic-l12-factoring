/-
  Paper4Det/WalshHadamardPositivity.lean
  ====================================================================
  Pillar 1 of Paper #4:
  Exact Walsh-Hadamard Transform on `𝔽₂^K`, Bochner / Schur PSD Matrix
  Inequality on `W_w`, Exact 4-Term Odd-Prime `r` WH Positivity, and
  Exact 8-Term `r = 2` (`BONUS-4A-4`) WH Positivity (Zero Inclusion-Exclusion).

    1. Walsh characters `walshChar u x = (-1)^(u · x)` on `F2 K := Fin K → ZMod 2`,
       multiplicativity, orthogonality, Walsh-Hadamard inversion, and Parseval.
    2. Bochner quadratic form factorization on any finite subset `S ⊆ 𝔽₂^K`
       (in particular the Hamming ball `W_w = hammingBall K w`):
         `vᵀ M_S(b) v = ∑ u, b̂(u) * (∑ x ∈ S, v x * (-1)^(u · x))²`,
       implying `(xorMatrix b S).PosSemidef` whenever `∀ u, 0 ≤ b̂(u)`, and
       `(|S| : ℝ)² ≤ 1ᵀ M_S(b) 1` whenever additionally `1 ≤ b̂(0)`.
    3. Exact 4-term Walsh-Hadamard decomposition of the odd-prime factor
       `b_odd e u_r g_r` for every exponent `e ≥ 1`:
         `b̂(u) ≥ 0` for all `u`, `b̂(0) ≥ 1`, `M^{(r)} ≥ 0`, `1ᵀ M^{(r)} 1 ≥ |S|²`.
    4. Exact 8-term Walsh-Hadamard decomposition of the `r = 2` factor
       `b_two e v_2 a_4 b_8` (`BONUS-4A-4`) for every exponent `e ≥ 1`:
         `b̂(u) ≥ 0` for all `u`, `b̂(0) ≥ 1`, `M^{(2)} ≥ 0`, `1ᵀ M^{(2)} 1 ≥ |S|²`.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators Matrix

namespace Paper4Det

/-! ### 1. The Vector Space `𝔽₂^K`, Hamming Weight, and Walsh Characters -/

/-- The `K`-dimensional vector space `𝔽₂^K = Fin K → ZMod 2`. -/
abbrev F2 (K : ℕ) := Fin K → ZMod 2

/-- Standard basis vector `e_i ∈ 𝔽₂^K`. -/
def f2Basis {K : ℕ} (i : Fin K) : F2 K := Pi.single i 1

/-- Hamming support of `x ∈ 𝔽₂^K`. -/
def hammingSupp {K : ℕ} (x : F2 K) : Finset (Fin K) :=
  Finset.univ.filter fun i => x i ≠ 0

/-- Hamming weight `wt(x) = |{i | x i ≠ 0}|`. -/
def hammingWeight {K : ℕ} (x : F2 K) : ℕ :=
  (hammingSupp x).card

/-- Hamming ball `W_w = {x ∈ 𝔽₂^K | wt(x) ≤ w}`. -/
def hammingBall (K w : ℕ) : Finset (F2 K) :=
  Finset.univ.filter fun x => hammingWeight x ≤ w

/-- Standard `𝔽₂` dot product `u · x = ∑ i, u i * x i`. -/
def f2Dot {K : ℕ} (u x : F2 K) : ZMod 2 :=
  ∑ i : Fin K, u i * x i

/-- Walsh character `χ_u(x) = (-1)^(u · x) ∈ {+1, -1} ⊂ ℝ`. -/
def walshChar {K : ℕ} (u x : F2 K) : ℝ :=
  if f2Dot u x = 0 then 1 else -1

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem f2_add_self {K : ℕ} (x : F2 K) : x + x = 0 := by
  ext i
  change x i + x i = 0
  rcases zmod2_cases (x i) with h | h <;> rw [h] <;> decide

theorem f2_sub_eq_add {K : ℕ} (x y : F2 K) : x - y = x + y := by
  ext i
  change x i - y i = x i + y i
  rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
    rw [hx, hy] <;> decide

theorem f2Dot_comm {K : ℕ} (u x : F2 K) : f2Dot u x = f2Dot x u := by
  simp only [f2Dot, mul_comm]

theorem f2Dot_zero_left {K : ℕ} (x : F2 K) : f2Dot 0 x = 0 := by
  simp [f2Dot]

theorem f2Dot_zero_right {K : ℕ} (u : F2 K) : f2Dot u 0 = 0 := by
  simp [f2Dot]

theorem f2Dot_add_right {K : ℕ} (u x y : F2 K) :
    f2Dot u (x + y) = f2Dot u x + f2Dot u y := by
  simp only [f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem f2Dot_add_left {K : ℕ} (u v x : F2 K) :
    f2Dot (u + v) x = f2Dot u x + f2Dot v x := by
  simp only [f2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem f2Dot_basis_right {K : ℕ} (u : F2 K) (i : Fin K) :
    f2Dot u (f2Basis i) = u i := by
  simp [f2Dot, f2Basis, Pi.single_apply]

theorem f2Dot_basis_left {K : ℕ} (i : Fin K) (x : F2 K) :
    f2Dot (f2Basis i) x = x i := by
  rw [f2Dot_comm, f2Dot_basis_right]

theorem walshChar_comm {K : ℕ} (u x : F2 K) : walshChar u x = walshChar x u := by
  simp [walshChar, f2Dot_comm]

theorem walshChar_zero_left {K : ℕ} (x : F2 K) : walshChar 0 x = 1 := by
  simp [walshChar, f2Dot_zero_left]

theorem walshChar_zero_right {K : ℕ} (u : F2 K) : walshChar u 0 = 1 := by
  simp [walshChar, f2Dot_zero_right]

theorem walshChar_sq {K : ℕ} (u x : F2 K) : walshChar u x * walshChar u x = 1 := by
  unfold walshChar
  split_ifs <;> norm_num

theorem walshChar_add_right {K : ℕ} (u x y : F2 K) :
    walshChar u (x + y) = walshChar u x * walshChar u y := by
  simp only [walshChar, f2Dot_add_right]
  rcases zmod2_cases (f2Dot u x) with ha | ha <;> rcases zmod2_cases (f2Dot u y) with hb | hb
  · rw [ha, hb]; simp
  · rw [ha, hb]; simp
  · rw [ha, hb]; simp
  · rw [ha, hb]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]; simp

theorem walshChar_add_left {K : ℕ} (u v x : F2 K) :
    walshChar (u + v) x = walshChar u x * walshChar v x := by
  rw [walshChar_comm, walshChar_add_right, walshChar_comm x u, walshChar_comm x v]

theorem card_F2 (K : ℕ) : Fintype.card (F2 K) = 2 ^ K := by
  simp [F2, ZMod.card]

/-- **Walsh Character Orthogonality:**
    `∑ x : 𝔽₂^K, (-1)^(u · x) = 2^K` if `u = 0`, and `0` otherwise. -/
theorem walsh_orthogonality {K : ℕ} (u : F2 K) :
    (∑ x : F2 K, walshChar u x) = if u = 0 then (2 : ℝ) ^ K else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [walshChar_zero_left]
  · simp only [hu, ↓reduceIte]
    have hne : ∃ i : Fin K, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    rcases hne with ⟨i, hi⟩
    have hui : u i = 1 := by
      rcases zmod2_cases (u i) with h | h
      · exact absurd h hi
      · exact h
    let e : F2 K ≃ F2 K :=
      { toFun := fun x => x + f2Basis i
        invFun := fun x => x + f2Basis i
        left_inv := fun x => by dsimp only; rw [add_assoc, f2_add_self, add_zero]
        right_inv := fun x => by dsimp only; rw [add_assoc, f2_add_self, add_zero] }
    have hneg : ∀ x : F2 K, walshChar u (e x) = -walshChar u x := by
      intro x
      change walshChar u (x + f2Basis i) = -walshChar u x
      rw [walshChar_add_right]
      have hbi : walshChar u (f2Basis i) = -1 := by
        simp [walshChar, f2Dot_basis_right, hui]
      rw [hbi]; ring
    have hsum : (∑ x : F2 K, walshChar u x) = -(∑ x : F2 K, walshChar u x) := by
      calc
        ∑ x : F2 K, walshChar u x = ∑ x : F2 K, walshChar u (e x) := (Equiv.sum_comp e _).symm
        _ = ∑ x : F2 K, -walshChar u x := Finset.sum_congr rfl fun x _ => hneg x
        _ = -(∑ x : F2 K, walshChar u x) := by simp [Finset.sum_neg_distrib]
    linarith

/-! ### 2. Walsh-Hadamard Transform, Inversion & Parseval -/

/-- Normalized Walsh-Hadamard transform `b̂(u) = 2^{-K} ∑ x, b(x) (-1)^(u · x)`. -/
noncomputable def walshTransform {K : ℕ} (b : F2 K → ℝ) (u : F2 K) : ℝ :=
  ((2 : ℝ) ^ K)⁻¹ * ∑ x : F2 K, b x * walshChar u x

theorem walshTransform_add {K : ℕ} (b₁ b₂ : F2 K → ℝ) (u : F2 K) :
    walshTransform (fun x => b₁ x + b₂ x) u = walshTransform b₁ u + walshTransform b₂ u := by
  simp only [walshTransform, add_mul, Finset.sum_add_distrib, mul_add]

theorem walshTransform_smul {K : ℕ} (c : ℝ) (b : F2 K → ℝ) (u : F2 K) :
    walshTransform (fun x => c * b x) u = c * walshTransform b u := by
  simp only [walshTransform, mul_assoc, ← Finset.mul_sum]
  ring

theorem walshTransform_walshChar {K : ℕ} (v u : F2 K) :
    walshTransform (walshChar v) u = if u = v then 1 else 0 := by
  unfold walshTransform
  have hrew : (∑ x : F2 K, walshChar v x * walshChar u x) =
      ∑ x : F2 K, walshChar (u + v) x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [walshChar_add_left]; ring
  rw [hrew, walsh_orthogonality]
  have hiff : u + v = 0 ↔ u = v := by
    constructor
    · intro h
      have := congrArg (· + v) h
      simpa [add_assoc, f2_add_self] using this
    · intro h; subst h; exact f2_add_self u
  simp only [hiff]
  split_ifs
  · have hpos : (2 : ℝ) ^ K ≠ 0 := by positivity
    exact inv_mul_cancel₀ hpos
  · ring

/-- **Walsh-Hadamard Inversion Formula:**
    `b(x) = ∑ u : 𝔽₂^K, b̂(u) * (-1)^(u · x)`. -/
theorem walsh_inversion {K : ℕ} (b : F2 K → ℝ) (x : F2 K) :
    b x = ∑ u : F2 K, walshTransform b u * walshChar u x := by
  have h2ne : (2 : ℝ) ^ K ≠ 0 := by positivity
  unfold walshTransform
  calc
    b x = ((2 : ℝ) ^ K)⁻¹ * (b x * (2 : ℝ) ^ K) := by field_simp [h2ne]
    _ = ((2 : ℝ) ^ K)⁻¹ * ∑ y : F2 K, b y * (if y + x = 0 then (2 : ℝ) ^ K else 0) := by
      congr 1
      have huniq : ∀ y : F2 K, (y + x = 0) ↔ y = x := by
        intro y
        constructor
        · intro h
          have := congrArg (· + x) h
          simpa [add_assoc, f2_add_self] using this
        · intro h; rw [h]; exact f2_add_self x
      simp [huniq]
    _ = ((2 : ℝ) ^ K)⁻¹ * ∑ y : F2 K, b y * (∑ u : F2 K, walshChar (y + x) u) := by
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [walsh_orthogonality]
    _ = ((2 : ℝ) ^ K)⁻¹ * ∑ u : F2 K, (∑ y : F2 K, b y * walshChar u y) * walshChar u x := by
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
      rw [walshChar_comm (y + x) u, walshChar_add_right]
      ring
    _ = ∑ u : F2 K, (((2 : ℝ) ^ K)⁻¹ * ∑ y : F2 K, b y * walshChar u y) * walshChar u x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring

/-- **Walsh-Hadamard Parseval Identity:**
    `∑ x : 𝔽₂^K, b(x)² = 2^K * ∑ u : 𝔽₂^K, b̂(u)²`. -/
theorem walsh_parseval {K : ℕ} (b : F2 K → ℝ) :
    ∑ x : F2 K, (b x) ^ 2 = (2 : ℝ) ^ K * ∑ u : F2 K, (walshTransform b u) ^ 2 := by
  have h1 : ∀ x : F2 K, (b x) ^ 2 = b x * ∑ u : F2 K, walshTransform b u * walshChar u x := by
    intro x; rw [sq, ← walsh_inversion b x]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hpull : (∑ x : F2 K, b x * (walshTransform b u * walshChar u x)) =
      walshTransform b u * ∑ x : F2 K, b x * walshChar u x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hpull]
  have h2ne : (2 : ℝ) ^ K ≠ 0 := by positivity
  have hsum : ∑ x : F2 K, b x * walshChar u x = (2 : ℝ) ^ K * walshTransform b u := by
    unfold walshTransform
    field_simp [h2ne]
  rw [hsum]; ring

/-! ### 3. Bochner / Schur PSD Matrix Inequality on Any Subset `S ⊆ 𝔽₂^K` -/

/-- The XOR-Toeplitz (group convolution) matrix `M_S(b)_{x, y} = b(x + y)` on `S ⊆ 𝔽₂^K`. -/
def xorMatrix {K : ℕ} (b : F2 K → ℝ) (S : Finset (F2 K)) : Matrix S S ℝ :=
  Matrix.of fun x y => b (x.1 + y.1)

theorem xorMatrix_isHermitian {K : ℕ} (b : F2 K → ℝ) (S : Finset (F2 K)) :
    (xorMatrix b S).IsHermitian := by
  ext x y
  simp [xorMatrix, add_comm]

/-- **Exact Bochner Quadratic-Form Factorization on `S ⊆ 𝔽₂^K`:**
    `vᵀ M_S(b) v = ∑ u : 𝔽₂^K, b̂(u) * (∑ x ∈ S, v(x) (-1)^(u · x))²`. -/
theorem bochner_quadForm_eq {K : ℕ} (b : F2 K → ℝ) (S : Finset (F2 K)) (v : S → ℝ) :
    v ⬝ᵥ (xorMatrix b S *ᵥ v) =
      ∑ u : F2 K, walshTransform b u * (∑ x : S, v x * walshChar u x.1) ^ 2 := by
  have hstep1 : v ⬝ᵥ (xorMatrix b S *ᵥ v) =
      ∑ x : S, ∑ y : S, v x * b (x.1 + y.1) * v y := by
    simp only [dotProduct, Matrix.mulVec, xorMatrix, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hstep1]
  have hstep2 : (∑ x : S, ∑ y : S, v x * b (x.1 + y.1) * v y) =
      ∑ x : S, ∑ y : S, ∑ u : F2 K,
        walshTransform b u * (v x * walshChar u x.1) * (v y * walshChar u y.1) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [walsh_inversion b (x.1 + y.1), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [walshChar_add_right]
    ring
  rw [hstep2]
  calc
    ∑ x : S, ∑ y : S, ∑ u : F2 K,
        walshTransform b u * (v x * walshChar u x.1) * (v y * walshChar u y.1)
      = ∑ x : S, ∑ u : F2 K, ∑ y : S,
        walshTransform b u * (v x * walshChar u x.1) * (v y * walshChar u y.1) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u : F2 K, ∑ x : S, ∑ y : S,
        walshTransform b u * (v x * walshChar u x.1) * (v y * walshChar u y.1) := Finset.sum_comm
    _ = ∑ u : F2 K, walshTransform b u * (∑ x : S, v x * walshChar u x.1) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **Bochner PSD Theorem on `S ⊆ 𝔽₂^K`:**
    If every Walsh-Hadamard coefficient satisfies `b̂(u) ≥ 0`, then `M_S(b)` is positive semidefinite. -/
theorem bochner_posSemidef_of_nonneg_wh {K : ℕ} (b : F2 K → ℝ) (S : Finset (F2 K))
    (hnonneg : ∀ u : F2 K, 0 ≤ walshTransform b u) :
    (xorMatrix b S).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨xorMatrix_isHermitian b S, ?_⟩
  intro v
  simpa only [star_trivial, bochner_quadForm_eq] using
    Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => mul_nonneg (hnonneg u) (sq_nonneg _)

/-- **Bochner All-Ones Lower Bound on `S ⊆ 𝔽₂^K`:**
    If `∀ u, 0 ≤ b̂(u)` and `1 ≤ b̂(0)`, then `1ᵀ M_S(b) 1 ≥ |S|²`. -/
theorem bochner_ones_lower_bound {K : ℕ} (b : F2 K → ℝ) (S : Finset (F2 K))
    (hnonneg : ∀ u : F2 K, 0 ≤ walshTransform b u)
    (hzero : 1 ≤ walshTransform b 0) :
    (S.card : ℝ) ^ 2 ≤
      (fun _ : S => (1 : ℝ)) ⬝ᵥ (xorMatrix b S *ᵥ (fun _ : S => (1 : ℝ))) := by
  rw [bochner_quadForm_eq]
  have hsingle : walshTransform b 0 * (∑ x : S, (1 : ℝ) * walshChar 0 x.1) ^ 2 ≤
      ∑ u : F2 K, walshTransform b u * (∑ x : S, (1 : ℝ) * walshChar u x.1) ^ 2 :=
    Finset.single_le_sum
      (f := fun u : F2 K => walshTransform b u * (∑ x : S, (1 : ℝ) * walshChar u x.1) ^ 2)
      (fun u _ => mul_nonneg (hnonneg u) (sq_nonneg _)) (Finset.mem_univ 0)
  have hcard : (∑ x : S, (1 : ℝ) * walshChar 0 x.1) = (S.card : ℝ) := by
    simp [walshChar_zero_left]
  rw [hcard] at hsingle
  have h1 : (S.card : ℝ) ^ 2 ≤ walshTransform b 0 * (S.card : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (S.card : ℝ)]
  exact le_trans h1 hsingle

/-! ### 4. Exact 4-Term Odd-Prime `r` Walsh-Hadamard Positivity -/

/-- Exact local prime-power factor `b_odd(ℓ)` for an odd prime `r`, exponent `e ≥ 1`,
    ramification vector `u_r`, and Legendre splitting vector `g_r`. -/
def bOdd {K : ℕ} (e : ℕ) (u_r g_r : F2 K) (x : F2 K) : ℝ :=
  if f2Dot u_r x ≠ 0 then 1
  else if f2Dot g_r x = 0 then (e : ℝ) + 1
  else if Even e then 1 else 0

/-- Exact 4-term Walsh-Hadamard expansion of `bOdd`. -/
theorem bOdd_eq_four_term_wh {K : ℕ} (e : ℕ) (u_r g_r x : F2 K) :
    let δ : ℝ := if Even e then 1 else 0
    bOdd e u_r g_r x =
      ((e : ℝ) + 3 + δ) / 4 * walshChar 0 x +
      ((e : ℝ) - 1 + δ) / 4 * walshChar u_r x +
      ((e : ℝ) + 1 - δ) / 4 * walshChar g_r x +
      ((e : ℝ) + 1 - δ) / 4 * walshChar (u_r + g_r) x := by
  intro δ
  have hsum : walshChar (u_r + g_r) x = walshChar u_r x * walshChar g_r x :=
    walshChar_add_left u_r g_r x
  rw [hsum, walshChar_zero_left]
  unfold bOdd walshChar
  rcases zmod2_cases (f2Dot u_r x) with ha | ha <;>
    rcases zmod2_cases (f2Dot g_r x) with hb | hb <;>
    by_cases he : Even e <;>
    simp [ha, hb, δ, he] <;> ring

/-- Exact Walsh-Hadamard transform of `bOdd` (explicit 4-term sum of point masses). -/
theorem walshTransform_bOdd {K : ℕ} (e : ℕ) (u_r g_r u : F2 K) :
    let δ : ℝ := if Even e then 1 else 0
    walshTransform (bOdd e u_r g_r) u =
      ((e : ℝ) + 3 + δ) / 4 * (if u = 0 then 1 else 0) +
      ((e : ℝ) - 1 + δ) / 4 * (if u = u_r then 1 else 0) +
      ((e : ℝ) + 1 - δ) / 4 * (if u = g_r then 1 else 0) +
      ((e : ℝ) + 1 - δ) / 4 * (if u = u_r + g_r then 1 else 0) := by
  intro δ
  have hfun : bOdd e u_r g_r = fun x =>
      (((e : ℝ) + 3 + δ) / 4 * walshChar 0 x +
       ((e : ℝ) - 1 + δ) / 4 * walshChar u_r x) +
      (((e : ℝ) + 1 - δ) / 4 * walshChar g_r x +
       ((e : ℝ) + 1 - δ) / 4 * walshChar (u_r + g_r) x) := by
    ext x; rw [bOdd_eq_four_term_wh]; ring
  rw [hfun, walshTransform_add, walshTransform_add, walshTransform_add,
      walshTransform_smul, walshTransform_smul, walshTransform_smul, walshTransform_smul,
      walshTransform_walshChar, walshTransform_walshChar,
      walshTransform_walshChar, walshTransform_walshChar]
  ring

/-- Every Walsh-Hadamard coefficient of `bOdd` is nonnegative for every `e ≥ 1`. -/
theorem walshTransform_bOdd_nonneg {K : ℕ} {e : ℕ} (he : 1 ≤ e) (u_r g_r u : F2 K) :
    0 ≤ walshTransform (bOdd e u_r g_r) u := by
  rw [walshTransform_bOdd]
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  by_cases hev : Even e <;>
    simp only [hev, ↓reduceIte] <;>
    split_ifs <;> linarith

/-- The zero-frequency Walsh-Hadamard coefficient of `bOdd` is at least `1` for every `e ≥ 1`. -/
theorem walshTransform_bOdd_zero_ge_one {K : ℕ} {e : ℕ} (he : 1 ≤ e) (u_r g_r : F2 K) :
    1 ≤ walshTransform (bOdd e u_r g_r) 0 := by
  rw [walshTransform_bOdd]
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  by_cases hev : Even e <;>
    simp only [hev, ↓reduceIte] <;>
    split_ifs <;> linarith

/-- **Exact Odd-Prime `r` PSD & Quadratic-Form Lower Bound on `W_w`:**
    `M^{(r)} ≥ 0` and `1ᵀ M^{(r)} 1 ≥ |W_w|²` (zero inclusion-exclusion!). -/
theorem odd_prime_wh_positivity {K w e : ℕ} (he : 1 ≤ e) (u_r g_r : F2 K) :
    (xorMatrix (bOdd e u_r g_r) (hammingBall K w)).PosSemidef ∧
    ((hammingBall K w).card : ℝ) ^ 2 ≤
      (fun _ : hammingBall K w => (1 : ℝ)) ⬝ᵥ
        (xorMatrix (bOdd e u_r g_r) (hammingBall K w) *ᵥ (fun _ : hammingBall K w => (1 : ℝ))) :=
  ⟨bochner_posSemidef_of_nonneg_wh _ _ (walshTransform_bOdd_nonneg he u_r g_r),
   bochner_ones_lower_bound _ _ (walshTransform_bOdd_nonneg he u_r g_r)
     (walshTransform_bOdd_zero_ge_one he u_r g_r)⟩

/-! ### 5. Exact 8-Term `r = 2` (`BONUS-4A-4`) Walsh-Hadamard Positivity -/

/-- Exact local prime-power factor `bTwo(ℓ)` for `r = 2` (`BONUS-4A-4`), exponent `e ≥ 1`,
    parity vector `v_2` (`2 ∣ d_ℓ`), mod-4 character vector `a_4` (`d_ℓ ≡ 1 mod 4`),
    and mod-8 character vector `b_8` (`d_ℓ ≡ ±1 mod 8`).
    - Ramified (`2 ∣ d_ℓ` or `d_ℓ ≡ 3 mod 4`): `1`;
    - Split (`d_ℓ ≡ 1 mod 8`): `e + 1`;
    - Inert (`d_ℓ ≡ 5 mod 8`): `1` if `Even e`, else `0`. -/
def bTwo {K : ℕ} (e : ℕ) (v_2 a_4 b_8 : F2 K) (x : F2 K) : ℝ :=
  if f2Dot v_2 x ≠ 0 then 1
  else if f2Dot a_4 x ≠ 0 then 1
  else if f2Dot b_8 x = 0 then (e : ℝ) + 1
  else if Even e then 1 else 0

/-- Exact 8-term Walsh-Hadamard expansion of `bTwo` (`BONUS-4A-4`). -/
theorem bTwo_eq_eight_term_wh {K : ℕ} (e : ℕ) (v_2 a_4 b_8 x : F2 K) :
    let δ : ℝ := if Even e then 1 else 0
    bTwo e v_2 a_4 b_8 x =
      ((e : ℝ) + 7 + δ) / 8 * walshChar 0 x +
      ((e : ℝ) - 1 + δ) / 8 * walshChar v_2 x +
      ((e : ℝ) - 1 + δ) / 8 * walshChar a_4 x +
      ((e : ℝ) - 1 + δ) / 8 * walshChar (v_2 + a_4) x +
      ((e : ℝ) + 1 - δ) / 8 * walshChar b_8 x +
      ((e : ℝ) + 1 - δ) / 8 * walshChar (v_2 + b_8) x +
      ((e : ℝ) + 1 - δ) / 8 * walshChar (a_4 + b_8) x +
      ((e : ℝ) + 1 - δ) / 8 * walshChar (v_2 + a_4 + b_8) x := by
  intro δ
  simp only [walshChar_zero_left, walshChar_add_left]
  unfold bTwo walshChar
  rcases zmod2_cases (f2Dot v_2 x) with c2 | c2 <;>
    rcases zmod2_cases (f2Dot a_4 x) with c4 | c4 <;>
    rcases zmod2_cases (f2Dot b_8 x) with c8 | c8 <;>
    by_cases he : Even e <;>
    simp [c2, c4, c8, δ, he] <;> ring

/-- Exact 8-term Walsh-Hadamard transform of `bTwo` (`BONUS-4A-4`). -/
theorem walshTransform_bTwo {K : ℕ} (e : ℕ) (v_2 a_4 b_8 u : F2 K) :
    let δ : ℝ := if Even e then 1 else 0
    walshTransform (bTwo e v_2 a_4 b_8) u =
      ((e : ℝ) + 7 + δ) / 8 * (if u = 0 then 1 else 0) +
      ((e : ℝ) - 1 + δ) / 8 * (if u = v_2 then 1 else 0) +
      ((e : ℝ) - 1 + δ) / 8 * (if u = a_4 then 1 else 0) +
      ((e : ℝ) - 1 + δ) / 8 * (if u = v_2 + a_4 then 1 else 0) +
      ((e : ℝ) + 1 - δ) / 8 * (if u = b_8 then 1 else 0) +
      ((e : ℝ) + 1 - δ) / 8 * (if u = v_2 + b_8 then 1 else 0) +
      ((e : ℝ) + 1 - δ) / 8 * (if u = a_4 + b_8 then 1 else 0) +
      ((e : ℝ) + 1 - δ) / 8 * (if u = v_2 + a_4 + b_8 then 1 else 0) := by
  intro δ
  have hfun : bTwo e v_2 a_4 b_8 = fun x =>
      ((((e : ℝ) + 7 + δ) / 8 * walshChar 0 x +
        ((e : ℝ) - 1 + δ) / 8 * walshChar v_2 x) +
       (((e : ℝ) - 1 + δ) / 8 * walshChar a_4 x +
        ((e : ℝ) - 1 + δ) / 8 * walshChar (v_2 + a_4) x)) +
      ((((e : ℝ) + 1 - δ) / 8 * walshChar b_8 x +
        ((e : ℝ) + 1 - δ) / 8 * walshChar (v_2 + b_8) x) +
       (((e : ℝ) + 1 - δ) / 8 * walshChar (a_4 + b_8) x +
        ((e : ℝ) + 1 - δ) / 8 * walshChar (v_2 + a_4 + b_8) x)) := by
    ext x; rw [bTwo_eq_eight_term_wh]; ring
  rw [hfun]
  repeat rw [walshTransform_add]
  repeat rw [walshTransform_smul]
  repeat rw [walshTransform_walshChar]
  ring

/-- Every Walsh-Hadamard coefficient of `bTwo` (`BONUS-4A-4`) is nonnegative for every `e ≥ 1`. -/
theorem walshTransform_bTwo_nonneg {K : ℕ} {e : ℕ} (he : 1 ≤ e) (v_2 a_4 b_8 u : F2 K) :
    0 ≤ walshTransform (bTwo e v_2 a_4 b_8) u := by
  rw [walshTransform_bTwo]
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  by_cases hev : Even e
  · simp only [hev, ↓reduceIte]
    have h0 : 0 ≤ ((e : ℝ) + 7 + 1) / 8 * (if u = 0 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h1 : 0 ≤ ((e : ℝ) - 1 + 1) / 8 * (if u = v_2 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h2 : 0 ≤ ((e : ℝ) - 1 + 1) / 8 * (if u = a_4 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h3 : 0 ≤ ((e : ℝ) - 1 + 1) / 8 * (if u = v_2 + a_4 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h4 : 0 ≤ ((e : ℝ) + 1 - 1) / 8 * (if u = b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h5 : 0 ≤ ((e : ℝ) + 1 - 1) / 8 * (if u = v_2 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h6 : 0 ≤ ((e : ℝ) + 1 - 1) / 8 * (if u = a_4 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h7 : 0 ≤ ((e : ℝ) + 1 - 1) / 8 * (if u = v_2 + a_4 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    linarith
  · simp only [hev, ↓reduceIte]
    have h0 : 0 ≤ ((e : ℝ) + 7 + 0) / 8 * (if u = 0 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h1 : 0 ≤ ((e : ℝ) - 1 + 0) / 8 * (if u = v_2 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h2 : 0 ≤ ((e : ℝ) - 1 + 0) / 8 * (if u = a_4 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h3 : 0 ≤ ((e : ℝ) - 1 + 0) / 8 * (if u = v_2 + a_4 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h4 : 0 ≤ ((e : ℝ) + 1 - 0) / 8 * (if u = b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h5 : 0 ≤ ((e : ℝ) + 1 - 0) / 8 * (if u = v_2 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h6 : 0 ≤ ((e : ℝ) + 1 - 0) / 8 * (if u = a_4 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h7 : 0 ≤ ((e : ℝ) + 1 - 0) / 8 * (if u = v_2 + a_4 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    linarith

/-- The zero-frequency Walsh-Hadamard coefficient of `bTwo` (`BONUS-4A-4`) is at least `1`
    for every `e ≥ 1`. -/
theorem walshTransform_bTwo_zero_ge_one {K : ℕ} {e : ℕ} (he : 1 ≤ e) (v_2 a_4 b_8 : F2 K) :
    1 ≤ walshTransform (bTwo e v_2 a_4 b_8) 0 := by
  rw [walshTransform_bTwo]
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  by_cases hev : Even e
  · simp only [hev, ↓reduceIte]
    have h0 : 1 ≤ ((e : ℝ) + 7 + 1) / 8 * 1 := by linarith
    have h1 : 0 ≤ ((e : ℝ) - 1 + 1) / 8 * (if (0 : F2 K) = v_2 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h2 : 0 ≤ ((e : ℝ) - 1 + 1) / 8 * (if (0 : F2 K) = a_4 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h3 : 0 ≤ ((e : ℝ) - 1 + 1) / 8 * (if (0 : F2 K) = v_2 + a_4 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h4 : 0 ≤ ((e : ℝ) + 1 - 1) / 8 * (if (0 : F2 K) = b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h5 : 0 ≤ ((e : ℝ) + 1 - 1) / 8 * (if (0 : F2 K) = v_2 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h6 : 0 ≤ ((e : ℝ) + 1 - 1) / 8 * (if (0 : F2 K) = a_4 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h7 : 0 ≤ ((e : ℝ) + 1 - 1) / 8 * (if (0 : F2 K) = v_2 + a_4 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    linarith
  · simp only [hev, ↓reduceIte]
    have h0 : 1 ≤ ((e : ℝ) + 7 + 0) / 8 * 1 := by linarith
    have h1 : 0 ≤ ((e : ℝ) - 1 + 0) / 8 * (if (0 : F2 K) = v_2 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h2 : 0 ≤ ((e : ℝ) - 1 + 0) / 8 * (if (0 : F2 K) = a_4 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h3 : 0 ≤ ((e : ℝ) - 1 + 0) / 8 * (if (0 : F2 K) = v_2 + a_4 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h4 : 0 ≤ ((e : ℝ) + 1 - 0) / 8 * (if (0 : F2 K) = b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h5 : 0 ≤ ((e : ℝ) + 1 - 0) / 8 * (if (0 : F2 K) = v_2 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h6 : 0 ≤ ((e : ℝ) + 1 - 0) / 8 * (if (0 : F2 K) = a_4 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have h7 : 0 ≤ ((e : ℝ) + 1 - 0) / 8 * (if (0 : F2 K) = v_2 + a_4 + b_8 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    linarith

/-- **Exact `r = 2` (`BONUS-4A-4`) PSD & Quadratic-Form Lower Bound on `W_w`:**
    `M^{(2)} ≥ 0` and `1ᵀ M^{(2)} 1 ≥ |W_w|²` (zero inclusion-exclusion!). -/
theorem prime_two_wh_positivity {K w e : ℕ} (he : 1 ≤ e) (v_2 a_4 b_8 : F2 K) :
    (xorMatrix (bTwo e v_2 a_4 b_8) (hammingBall K w)).PosSemidef ∧
    ((hammingBall K w).card : ℝ) ^ 2 ≤
      (fun _ : hammingBall K w => (1 : ℝ)) ⬝ᵥ
        (xorMatrix (bTwo e v_2 a_4 b_8) (hammingBall K w) *ᵥ
          (fun _ : hammingBall K w => (1 : ℝ))) :=
  ⟨bochner_posSemidef_of_nonneg_wh _ _ (walshTransform_bTwo_nonneg he v_2 a_4 b_8),
   bochner_ones_lower_bound _ _ (walshTransform_bTwo_nonneg he v_2 a_4 b_8)
     (walshTransform_bTwo_zero_ge_one he v_2 a_4 b_8)⟩

end Paper4Det
