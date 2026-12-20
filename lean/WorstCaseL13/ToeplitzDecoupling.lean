/-
  WorstCaseL13/ToeplitzDecoupling.lean
  ====================================================================
  Pillar 2 of Construction W1-B:
  Exact 3-Tap Toeplitz Annihilator & Universal 2-Point Dual-Lattice Decoupling.
    1. Exact 3-tap Toeplitz polynomial-multiplication operator `toeplitz3Mat`:
       for degree `d = n + 2`, `A₁₂ : Matrix (Fin (n + 3)) (Fin (n + 1)) R`
       maps `h(X) = ∑_{j=0}^{d-2} h_j X^j` to `(b₁ X - a₁)(b₂ X - a₂) h(X) = ∑_{k=0}^d c_k X^k`.
    2. Exact homogeneous evaluation identity:
         `evalHomog (A₁₂ *ᵥ h) a b = (b₁ * a - a₁ * b) * (b₂ * a - a₂ * b) * evalHomog h a b`,
       yielding immediate vanishing `F_c(a₁, b₁) = 0`, `F_c(a₂, b₂) = 0`,
       and `F_c(m, 1) = (b₁ * m - a₁) * (b₂ * m - a₂) * evalPoly h m`.
    3. Exact Universal 2-Point Dual-Lattice Decoupling Inequality over `ℝ`:
       for every `y : Fin (n + 3) → ℝ`, every `Q > 0`, every dual lattice shift
       `w : Fin (n + 3) → ℤ` (including `w = 0`), and every `θ₁, θ₂ : ℝ`:
         `‖y - Q⁻¹ • w - θ₁ • v₁ - θ₂ • v₂‖₂ ≥ dist_ℤ(Q * (A₁₂ h · y)) / (Q * ‖A₁₂ h‖₂)`.
    4. Exact norm bounds:
         `|(A₁₂ h)_k| ≤ 4 * A² * ‖h‖_∞` and `‖A₁₂ h‖₂ ≤ 4 * A² * √(d + 1) * ‖h‖_∞`.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators Matrix

namespace WorstCaseL13

/-! ### 1. Homogeneous Polynomial Evaluation & 3-Tap Toeplitz Operator -/

/-- Homogeneous evaluation `F_c(a, b) = ∑_{k=0}^{d} c_k a^k b^{d - k}` for a degree-`d`
    coefficient vector `c : Fin (d + 1) → R`. -/
def evalHomog {d : ℕ} {R : Type*} [CommRing R] (c : Fin (d + 1) → R) (a b : R) : R :=
  ∑ k : Fin (d + 1), c k * a ^ (k : ℕ) * b ^ (d - (k : ℕ))

/-- Monomial evaluation vector `v(a, b)_k = a^k * b^{d - k}` so `evalHomog c a b = c ⬝ᵥ v(a, b)`. -/
def homogVec {d : ℕ} {R : Type*} [CommRing R] (a b : R) : Fin (d + 1) → R :=
  fun k => a ^ (k : ℕ) * b ^ (d - (k : ℕ))

theorem evalHomog_eq_dotProduct {d : ℕ} {R : Type*} [CommRing R]
    (c : Fin (d + 1) → R) (a b : R) :
    evalHomog c a b = c ⬝ᵥ homogVec a b := by
  simp [evalHomog, homogVec, dotProduct, mul_assoc]

/-- Univariate polynomial evaluation `f(m) = ∑_{k=0}^d c_k m^k = evalHomog c m 1`. -/
def evalPoly {d : ℕ} {R : Type*} [CommRing R] (c : Fin (d + 1) → R) (m : R) : R :=
  ∑ k : Fin (d + 1), c k * m ^ (k : ℕ)

theorem evalHomog_one {d : ℕ} {R : Type*} [CommRing R] (c : Fin (d + 1) → R) (m : R) :
    evalHomog c m 1 = evalPoly c m := by
  simp [evalHomog, evalPoly]

/-- Exact 3-tap Toeplitz matrix `A₁₂ : Matrix (Fin (n + 3)) (Fin (n + 1)) R`
    (with degree `d = n + 2`, so `n + 3 = d + 1` and `n + 1 = d - 1`) representing
    polynomial multiplication by `(b₁ X - a₁)(b₂ X - a₂) = a₁ a₂ - (a₁ b₂ + a₂ b₁) X + b₁ b₂ X²`. -/
def toeplitz3Mat (n : ℕ) {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ : R) :
    Matrix (Fin (n + 3)) (Fin (n + 1)) R :=
  fun k j =>
    (if (k : ℕ) = (j : ℕ) then a₁ * a₂ else 0) +
    (if (k : ℕ) = (j : ℕ) + 1 then -(a₁ * b₂ + a₂ * b₁) else 0) +
    (if (k : ℕ) = (j : ℕ) + 2 then b₁ * b₂ else 0)

/-- Exact homogeneous multiplication identity for the 3-tap Toeplitz operator:
    for `c = A₁₂ *ᵥ h`,
      `F_c(a, b) = (b₁ * a - a₁ * b) * (b₂ * a - a₂ * b) * F_h(a, b)`. -/
theorem toeplitz3_evalHomog {n : ℕ} {R : Type*} [CommRing R]
    (a₁ b₁ a₂ b₂ a b : R) (h : Fin (n + 1) → R) :
    evalHomog (toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) a b =
      (b₁ * a - a₁ * b) * (b₂ * a - a₂ * b) * evalHomog h a b := by
  unfold evalHomog toeplitz3Mat
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Split the inner sum over `k : Fin (n + 3)` into the three single-tap sums
  have hsplit : ∀ k : Fin (n + 3),
      (((if (k : ℕ) = (j : ℕ) then a₁ * a₂ else 0) +
        (if (k : ℕ) = (j : ℕ) + 1 then -(a₁ * b₂ + a₂ * b₁) else 0) +
        (if (k : ℕ) = (j : ℕ) + 2 then b₁ * b₂ else 0)) * h j) *
        a ^ (k : ℕ) * b ^ (n + 2 - (k : ℕ)) =
      (if k = ⟨(j : ℕ), by omega⟩ then a₁ * a₂ * h j * a ^ (k : ℕ) * b ^ (n + 2 - (k : ℕ)) else 0) +
      (if k = ⟨(j : ℕ) + 1, by omega⟩ then
        -(a₁ * b₂ + a₂ * b₁) * h j * a ^ (k : ℕ) * b ^ (n + 2 - (k : ℕ)) else 0) +
      (if k = ⟨(j : ℕ) + 2, by omega⟩ then
        b₁ * b₂ * h j * a ^ (k : ℕ) * b ^ (n + 2 - (k : ℕ)) else 0) := by
    intro k
    have h0 : ((k : ℕ) = (j : ℕ)) ↔ k = ⟨(j : ℕ), by omega⟩ := by
      simp [Fin.ext_iff]
    have h1 : ((k : ℕ) = (j : ℕ) + 1) ↔ k = ⟨(j : ℕ) + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have h2 : ((k : ℕ) = (j : ℕ) + 2) ↔ k = ⟨(j : ℕ) + 2, by omega⟩ := by
      simp [Fin.ext_iff]
    simp only [h0, h1, h2]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have he0 : n + 2 - (j : ℕ) = (n - (j : ℕ)) + 2 := by omega
  have he1 : n + 2 - ((j : ℕ) + 1) = (n - (j : ℕ)) + 1 := by omega
  have he2 : n + 2 - ((j : ℕ) + 2) = n - (j : ℕ) := by omega
  rw [he0, he1, he2]
  simp only [pow_succ]
  ring

/-- Vanishing at `(a₁, b₁)`: `F_{A₁₂ h}(a₁, b₁) = 0` identically. -/
theorem toeplitz3_vanish_left {n : ℕ} {R : Type*} [CommRing R]
    (a₁ b₁ a₂ b₂ : R) (h : Fin (n + 1) → R) :
    evalHomog (toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) a₁ b₁ = 0 := by
  rw [toeplitz3_evalHomog]
  ring

/-- Vanishing at `(a₂, b₂)`: `F_{A₁₂ h}(a₂, b₂) = 0` identically. -/
theorem toeplitz3_vanish_right {n : ℕ} {R : Type*} [CommRing R]
    (a₁ b₁ a₂ b₂ : R) (h : Fin (n + 1) → R) :
    evalHomog (toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) a₂ b₂ = 0 := by
  rw [toeplitz3_evalHomog]
  ring

/-- Exact evaluation at `(m, 1)`:
    `F_{A₁₂ h}(m, 1) = (b₁ * m - a₁) * (b₂ * m - a₂) * h(m)`. -/
theorem toeplitz3_eval_m {n : ℕ} {R : Type*} [CommRing R]
    (a₁ b₁ a₂ b₂ m : R) (h : Fin (n + 1) → R) :
    evalHomog (toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) m 1 =
      (b₁ * m - a₁) * (b₂ * m - a₂) * evalPoly h m := by
  rw [toeplitz3_evalHomog, evalHomog_one]
  ring

/-- Matrix orthogonality form: `(A₁₂ *ᵥ h) ⬝ᵥ v₁ = 0` and `(A₁₂ *ᵥ h) ⬝ᵥ v₂ = 0`. -/
theorem toeplitz3_dotProduct_homogVec {n : ℕ} {R : Type*} [CommRing R]
    (a₁ b₁ a₂ b₂ : R) (h : Fin (n + 1) → R) :
    (toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) ⬝ᵥ homogVec a₁ b₁ = 0 ∧
    (toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) ⬝ᵥ homogVec a₂ b₂ = 0 := by
  rw [← evalHomog_eq_dotProduct, ← evalHomog_eq_dotProduct]
  exact ⟨toeplitz3_vanish_left a₁ b₁ a₂ b₂ h, toeplitz3_vanish_right a₁ b₁ a₂ b₂ h⟩

/-! ### 2. Distance to `ℤ` and Euclidean / `ℓ_∞` Norms -/

/-- Distance from a real number `t` to the nearest integer: `distℤ(t) = |t - round t|`. -/
noncomputable def distToInt (t : ℝ) : ℝ := |t - (round t : ℝ)|

theorem distToInt_nonneg (t : ℝ) : 0 ≤ distToInt t := abs_nonneg _

theorem distToInt_le_abs_sub (t : ℝ) (k : ℤ) : distToInt t ≤ |t - (k : ℝ)| := by
  unfold distToInt
  by_cases hk : k = round t
  · subst hk; exact le_rfl
  · have hdiff : (1 : ℝ) ≤ |(round t : ℝ) - (k : ℝ)| := by
      have hne : round t - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      have hge1 : (1 : ℤ) ≤ |round t - k| := Int.one_le_abs hne
      exact_mod_cast hge1
    have htri : |(round t : ℝ) - (k : ℝ)| ≤ |t - (round t : ℝ)| + |t - (k : ℝ)| := by
      have hsub : (round t : ℝ) - (k : ℝ) = (t - (k : ℝ)) - (t - (round t : ℝ)) := by ring
      rw [hsub]
      calc |(t - (k : ℝ)) - (t - (round t : ℝ))|
          ≤ |t - (k : ℝ)| + |t - (round t : ℝ)| := abs_sub _ _
        _ = |t - (round t : ℝ)| + |t - (k : ℝ)| := add_comm _ _
    have hhalf : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    linarith

theorem distToInt_le_abs (t : ℝ) : distToInt t ≤ |t| := by
  simpa using distToInt_le_abs_sub t 0

theorem distToInt_add_int (t : ℝ) (m : ℤ) : distToInt (t + (m : ℝ)) = distToInt t := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub (t + (m : ℝ)) (round t + m)
    push_cast at h
    have heq : t + (m : ℝ) - ((round t : ℝ) + (m : ℝ)) = t - (round t : ℝ) := by ring
    rwa [heq] at h
  · have h := distToInt_le_abs_sub t (round (t + (m : ℝ)) - m)
    push_cast at h
    have heq : t - ((round (t + (m : ℝ)) : ℝ) - (m : ℝ)) =
        (t + (m : ℝ)) - (round (t + (m : ℝ)) : ℝ) := by ring
    rwa [heq] at h

/-- If `t = r / N` with `N > 0` and `¬ (N : ℤ) ∣ r`, then `distToInt t ≥ 1 / N`. -/
theorem distToInt_div_ge_inv {N : ℕ} (hN : 0 < N) {r : ℤ} (hndvd : ¬ (N : ℤ) ∣ r) :
    (1 : ℝ) / (N : ℝ) ≤ distToInt ((r : ℝ) / (N : ℝ)) := by
  unfold distToInt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set k : ℤ := round ((r : ℝ) / (N : ℝ))
  have hne : r - k * (N : ℤ) ≠ 0 := by
    intro h0
    apply hndvd
    refine ⟨k, ?_⟩
    linarith
  have hge1 : (1 : ℝ) ≤ |(r : ℝ) - (k : ℝ) * (N : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |r - k * (N : ℤ)| := Int.one_le_abs hne
    exact_mod_cast h1
  have hrew : (r : ℝ) / (N : ℝ) - (k : ℝ) = ((r : ℝ) - (k : ℝ) * (N : ℝ)) / (N : ℝ) := by
    field_simp
  rw [hrew, abs_div, abs_of_pos hN_pos]
  exact div_le_div_of_nonneg_right hge1 hN_pos.le

/-- Euclidean `ℓ₂` norm on `Fin m → ℝ`. -/
noncomputable def l2Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, (v i) ^ 2)

theorem l2Norm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ l2Norm v := Real.sqrt_nonneg _

/-- Exact Cauchy–Schwarz inequality for `dotProduct` and `l2Norm`. -/
theorem abs_dotProduct_le_l2Norm {m : ℕ} (u v : Fin m → ℝ) :
    |u ⬝ᵥ v| ≤ l2Norm u * l2Norm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) u v
  have h1 : 0 ≤ ∑ i : Fin m, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin m, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold l2Norm dotProduct
  rw [← Real.sqrt_mul h1]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- Sup (`ℓ_∞`) norm on `Fin (n + 1) → ℝ`. -/
noncomputable def linfNorm {n : ℕ} (v : Fin (n + 1) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (n + 1))).sup' ⟨0, Finset.mem_univ 0⟩ (fun i => |v i|)

theorem abs_le_linfNorm {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    |v i| ≤ linfNorm v :=
  Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)

theorem linfNorm_nonneg {n : ℕ} (v : Fin (n + 1) → ℝ) : 0 ≤ linfNorm v :=
  le_trans (abs_nonneg (v 0)) (abs_le_linfNorm v 0)

/-! ### 3. Universal 2-Point Dual-Lattice Decoupling Inequality -/

/-- **Universal 2-Point Dual-Lattice Decoupling Inequality (with arbitrary dual lattice shift `Q⁻¹ w`):**
    For `c = A₁₂ *ᵥ h ∈ ℤ^{n+3}`, every `Q > 0`, every dual vector `y : Fin (n + 3) → ℝ`,
    every integer shift `w : Fin (n + 3) → ℤ`, and EVERY `θ₁, θ₂ : ℝ`:
      `distℤ(Q * (c · y)) ≤ Q * ‖c‖₂ * ‖y - Q⁻¹ w - θ₁ v₁ - θ₂ v₂‖₂`. -/
theorem universal_two_point_decoupling_mul {n : ℕ}
    (a₁ b₁ a₂ b₂ : ℤ) (h : Fin (n + 1) → ℤ)
    {Q : ℝ} (hQ : 0 < Q)
    (y : Fin (n + 3) → ℝ) (w : Fin (n + 3) → ℤ) (θ₁ θ₂ : ℝ) :
    let c : Fin (n + 3) → ℤ := toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h
    let cR : Fin (n + 3) → ℝ := fun k => (c k : ℝ)
    let v₁ : Fin (n + 3) → ℝ := homogVec (a₁ : ℝ) (b₁ : ℝ)
    let v₂ : Fin (n + 3) → ℝ := homogVec (a₂ : ℝ) (b₂ : ℝ)
    distToInt (Q * (cR ⬝ᵥ y)) ≤
      Q * l2Norm cR * l2Norm (fun k => y k - Q⁻¹ * (w k : ℝ) - θ₁ * v₁ k - θ₂ * v₂ k) := by
  intro c cR v₁ v₂
  have hcast_c : cR = toeplitz3Mat n (a₁ : ℝ) (b₁ : ℝ) (a₂ : ℝ) (b₂ : ℝ) *ᵥ (fun j => (h j : ℝ)) := by
    ext k
    simp only [cR, c, toeplitz3Mat, Matrix.mulVec, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have horth := toeplitz3_dotProduct_homogVec (a₁ : ℝ) (b₁ : ℝ) (a₂ : ℝ) (b₂ : ℝ)
    (fun j => (h j : ℝ))
  rw [← hcast_c] at horth
  set diff : Fin (n + 3) → ℝ := fun k => y k - Q⁻¹ * (w k : ℝ) - θ₁ * v₁ k - θ₂ * v₂ k
  have hdot : Q * (cR ⬝ᵥ diff) = Q * (cR ⬝ᵥ y) + ((- (c ⬝ᵥ w) : ℤ) : ℝ) := by
    have hQ_ne : Q ≠ 0 := hQ.ne'
    have h1 : cR ⬝ᵥ diff = (cR ⬝ᵥ y) - Q⁻¹ * (cR ⬝ᵥ fun k => (w k : ℝ)) -
        θ₁ * (cR ⬝ᵥ v₁) - θ₂ * (cR ⬝ᵥ v₂) := by
      simp only [dotProduct, diff]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, horth.1, horth.2, mul_zero, mul_zero, sub_zero, sub_zero]
    have hcw : (cR ⬝ᵥ fun k => (w k : ℝ)) = ((c ⬝ᵥ w : ℤ) : ℝ) := by
      simp [cR, dotProduct]
    rw [hcw]
    push_cast
    field_simp
    ring
  have hdist : distToInt (Q * (cR ⬝ᵥ y)) ≤ |Q * (cR ⬝ᵥ diff)| := by
    rw [← distToInt_add_int (Q * (cR ⬝ᵥ y)) (-(c ⬝ᵥ w)), ← hdot]
    exact distToInt_le_abs _
  have hcs := abs_dotProduct_le_l2Norm cR diff
  rw [abs_mul, abs_of_pos hQ] at hdist
  calc
    distToInt (Q * (cR ⬝ᵥ y)) ≤ Q * |cR ⬝ᵥ diff| := hdist
    _ ≤ Q * (l2Norm cR * l2Norm diff) := mul_le_mul_of_nonneg_left hcs hQ.le
    _ = Q * l2Norm cR * l2Norm diff := by ring

/-- Division form of the **Universal 2-Point Dual-Lattice Decoupling Inequality**
    (including the exact `w = 0` case `‖y - θ₁ v₁ - θ₂ v₂‖₂ ≥ distℤ(Q (A₁₂ h · y)) / (Q ‖A₁₂ h‖₂)`). -/
theorem universal_two_point_decoupling {n : ℕ}
    (a₁ b₁ a₂ b₂ : ℤ) (h : Fin (n + 1) → ℤ)
    {Q : ℝ} (hQ : 0 < Q)
    (y : Fin (n + 3) → ℝ) (θ₁ θ₂ : ℝ)
    (hc_nz : l2Norm (fun k => ((toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k : ℝ)) ≠ 0) :
    let cR : Fin (n + 3) → ℝ := fun k => ((toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k : ℝ)
    let v₁ : Fin (n + 3) → ℝ := homogVec (a₁ : ℝ) (b₁ : ℝ)
    let v₂ : Fin (n + 3) → ℝ := homogVec (a₂ : ℝ) (b₂ : ℝ)
    distToInt (Q * (cR ⬝ᵥ y)) / (Q * l2Norm cR) ≤
      l2Norm (fun k => y k - θ₁ * v₁ k - θ₂ * v₂ k) := by
  intro cR v₁ v₂
  have hpos : 0 < Q * l2Norm cR :=
    mul_pos hQ (lt_of_le_of_ne (l2Norm_nonneg cR) (Ne.symm hc_nz))
  rw [div_le_iff₀ hpos, mul_comm (l2Norm _) (Q * l2Norm cR)]
  have hmul := universal_two_point_decoupling_mul a₁ b₁ a₂ b₂ h hQ y 0 θ₁ θ₂
  simpa [cR, v₁, v₂] using hmul

/-- Concrete dual-lattice specialization: when `y ∈ L_d(m, N)^*` has the form
    `y_k = (r / N) * m^k + u₀_k` (`u₀ ∈ ℤ^{d+1}`) and `N ∤ Q * r * (b₁ m - a₁) * (b₂ m - a₂) * h(m)`,
    then `distℤ(Q * (A₁₂ h · y)) ≥ 1 / N` and hence
      `1 / (N * Q * ‖A₁₂ h‖₂) ≤ ‖y - θ₁ v₁ - θ₂ v₂‖₂`. -/
theorem universal_two_point_decoupling_dual_lattice {n N Q_int : ℕ}
    (hN : 0 < N) (hQ : 0 < Q_int)
    (a₁ b₁ a₂ b₂ r m : ℤ) (h : Fin (n + 1) → ℤ) (u₀ : Fin (n + 3) → ℤ)
    (hndvd : ¬ (N : ℤ) ∣ (Q_int : ℤ) * r * (b₁ * m - a₁) * (b₂ * m - a₂) * evalPoly h m)
    (θ₁ θ₂ : ℝ)
    (hc_nz : l2Norm (fun k => ((toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k : ℝ)) ≠ 0) :
    let cR : Fin (n + 3) → ℝ := fun k => ((toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k : ℝ)
    let y : Fin (n + 3) → ℝ := fun k => ((r : ℝ) / (N : ℝ)) * (m : ℝ) ^ (k : ℕ) + (u₀ k : ℝ)
    let v₁ : Fin (n + 3) → ℝ := homogVec (a₁ : ℝ) (b₁ : ℝ)
    let v₂ : Fin (n + 3) → ℝ := homogVec (a₂ : ℝ) (b₂ : ℝ)
    (1 : ℝ) / ((N : ℝ) * (Q_int : ℝ) * l2Norm cR) ≤
      l2Norm (fun k => y k - θ₁ * v₁ k - θ₂ * v₂ k) := by
  intro cR y v₁ v₂
  set c : Fin (n + 3) → ℤ := toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h
  have hQ_pos : (0 : ℝ) < (Q_int : ℝ) := Nat.cast_pos.mpr hQ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc_pos : 0 < l2Norm cR := lt_of_le_of_ne (l2Norm_nonneg cR) (Ne.symm hc_nz)
  have hdot : (Q_int : ℝ) * (cR ⬝ᵥ y) =
      (((Q_int : ℤ) * r * (b₁ * m - a₁) * (b₂ * m - a₂) * evalPoly h m : ℤ) : ℝ) / (N : ℝ) +
      (((Q_int : ℤ) * (c ⬝ᵥ u₀) : ℤ) : ℝ) := by
    have hcm : evalPoly c m = (b₁ * m - a₁) * (b₂ * m - a₂) * evalPoly h m := by
      rw [← evalHomog_one]
      exact toeplitz3_eval_m a₁ b₁ a₂ b₂ m h
    have h1 : cR ⬝ᵥ y = ((r : ℝ) / (N : ℝ)) * ((evalPoly c m : ℤ) : ℝ) + ((c ⬝ᵥ u₀ : ℤ) : ℝ) := by
      simp only [dotProduct, y, cR, evalPoly]
      simp only [mul_add, Finset.sum_add_distrib]
      push_cast
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hcm]
    push_cast
    ring
  have hdist_ge : (1 : ℝ) / (N : ℝ) ≤ distToInt ((Q_int : ℝ) * (cR ⬝ᵥ y)) := by
    rw [hdot, distToInt_add_int]
    exact distToInt_div_ge_inv hN hndvd
  have hdec := universal_two_point_decoupling a₁ b₁ a₂ b₂ h hQ_pos y θ₁ θ₂ hc_nz
  have hstep : (1 : ℝ) / ((N : ℝ) * (Q_int : ℝ) * l2Norm cR) ≤
      distToInt ((Q_int : ℝ) * (cR ⬝ᵥ y)) / ((Q_int : ℝ) * l2Norm cR) := by
    rw [show (1 : ℝ) / ((N : ℝ) * (Q_int : ℝ) * l2Norm cR) =
        ((1 : ℝ) / (N : ℝ)) / ((Q_int : ℝ) * l2Norm cR) by ring]
    exact div_le_div_of_nonneg_right hdist_ge (mul_pos hQ_pos hc_pos).le
  exact le_trans hstep hdec

/-- **Scaled Dual-Lattice Decoupling (`M_fix`-Coset Pinning Corollary):**
    For the `M_fix`-pinned sublattice `M_fix · L_d(m, N)`, every dual vector
    `y_scaled ∈ (M_fix · L_d(m, N))^* = M_fix⁻¹ · L_d(m, N)^*` has the form
    `y_scaled k = M_fix⁻¹ * ((r / N) * m^k + u₀ k)`. Under the exact same
    non-divisibility condition `N ∤ Q * r * (b₁ m - a₁) * (b₂ m - a₂) * h(m)`,
    scaling the decoupling inequality by `M_fix⁻¹` yields:
      `1 / (N * Q * M_fix * ‖A₁₂ h‖₂) ≤ ‖y_scaled - θ₁ v₁ - θ₂ v₂‖₂`. -/
theorem scaled_dual_decoupling {n N Q_int M_fix : ℕ}
    (hN : 0 < N) (hQ : 0 < Q_int) (hM : 0 < M_fix)
    (a₁ b₁ a₂ b₂ r m : ℤ) (h : Fin (n + 1) → ℤ) (u₀ : Fin (n + 3) → ℤ)
    (hndvd : ¬ (N : ℤ) ∣ (Q_int : ℤ) * r * (b₁ * m - a₁) * (b₂ * m - a₂) * evalPoly h m)
    (θ₁ θ₂ : ℝ)
    (hc_nz : l2Norm (fun k => ((toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k : ℝ)) ≠ 0) :
    let cR : Fin (n + 3) → ℝ := fun k => ((toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k : ℝ)
    let y_scaled : Fin (n + 3) → ℝ := fun k =>
      ((M_fix : ℝ)⁻¹) * (((r : ℝ) / (N : ℝ)) * (m : ℝ) ^ (k : ℕ) + (u₀ k : ℝ))
    let v₁ : Fin (n + 3) → ℝ := homogVec (a₁ : ℝ) (b₁ : ℝ)
    let v₂ : Fin (n + 3) → ℝ := homogVec (a₂ : ℝ) (b₂ : ℝ)
    (1 : ℝ) / ((N : ℝ) * (Q_int : ℝ) * (M_fix : ℝ) * l2Norm cR) ≤
      l2Norm (fun k => y_scaled k - θ₁ * v₁ k - θ₂ * v₂ k) := by
  intro cR y_scaled v₁ v₂
  have hM_pos : (0 : ℝ) < (M_fix : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M_fix : ℝ) ≠ 0 := hM_pos.ne'
  set y : Fin (n + 3) → ℝ := fun k => ((r : ℝ) / (N : ℝ)) * (m : ℝ) ^ (k : ℕ) + (u₀ k : ℝ)
  have hbase := universal_two_point_decoupling_dual_lattice hN hQ a₁ b₁ a₂ b₂ r m h u₀ hndvd
    ((M_fix : ℝ) * θ₁) ((M_fix : ℝ) * θ₂) hc_nz
  have hnorm_scale :
      l2Norm (fun k => y_scaled k - θ₁ * v₁ k - θ₂ * v₂ k) =
        ((M_fix : ℝ)⁻¹) * l2Norm (fun k => y k - ((M_fix : ℝ) * θ₁) * v₁ k - ((M_fix : ℝ) * θ₂) * v₂ k) := by
    unfold l2Norm
    have hsum :
        ∑ k : Fin (n + 3), (y_scaled k - θ₁ * v₁ k - θ₂ * v₂ k) ^ 2 =
          ((M_fix : ℝ)⁻¹) ^ 2 *
            ∑ k : Fin (n + 3), (y k - ((M_fix : ℝ) * θ₁) * v₁ k - ((M_fix : ℝ) * θ₂) * v₂ k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : y_scaled k - θ₁ * v₁ k - θ₂ * v₂ k =
          (M_fix : ℝ)⁻¹ * (y k - ((M_fix : ℝ) * θ₁) * v₁ k - ((M_fix : ℝ) * θ₂) * v₂ k) := by
        simp only [y_scaled, y]
        field_simp [hM_ne]
      rw [hk, mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hM_pos.le)]
  rw [hnorm_scale]
  have hmul := mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hM_pos.le)
  have hlhs : (1 : ℝ) / ((N : ℝ) * (Q_int : ℝ) * (M_fix : ℝ) * l2Norm cR) =
      ((M_fix : ℝ)⁻¹) * ((1 : ℝ) / ((N : ℝ) * (Q_int : ℝ) * l2Norm cR)) := by
    simp only [one_div, mul_inv]
    ring
  rw [hlhs]
  exact hmul

/-! ### 4. Exact Algebraic Norm Bounds for the 3-Tap Toeplitz Operator -/

/-- Helper: a single shifted-tap sum over `Fin (n + 1)` has at most one nonzero term,
    so its absolute value is at most `|coeff| * ‖h‖_∞`. -/
private theorem single_tap_sum_abs_le {n : ℕ} (k : Fin (n + 3)) (shift : ℕ) (coeff : ℝ)
    (h : Fin (n + 1) → ℝ) :
    |∑ j : Fin (n + 1), if (k : ℕ) = (j : ℕ) + shift then coeff * h j else 0| ≤
      |coeff| * linfNorm h := by
  by_cases hex : ∃ j₀ : Fin (n + 1), (k : ℕ) = (j₀ : ℕ) + shift
  · rcases hex with ⟨j₀, hj₀⟩
    have hsum : (∑ j : Fin (n + 1), if (k : ℕ) = (j : ℕ) + shift then coeff * h j else 0) =
        coeff * h j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hne
        have hne' : (k : ℕ) ≠ (j : ℕ) + shift := by
          intro heq
          apply hne
          ext
          omega
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [hsum, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_linfNorm h j₀) (abs_nonneg coeff)
  · have hsum : (∑ j : Fin (n + 1), if (k : ℕ) = (j : ℕ) + shift then coeff * h j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hne : (k : ℕ) ≠ (j : ℕ) + shift := fun heq => hex ⟨j, heq⟩
      simp [hne]
    rw [hsum, abs_zero]
    exact mul_nonneg (abs_nonneg coeff) (linfNorm_nonneg h)

private theorem three_term_abs_bound {x0 x1 x2 c0 c1 c2 A L : ℝ}
    (h0 : |x0| ≤ c0 * L) (h1 : |x1| ≤ c1 * L) (h2 : |x2| ≤ c2 * L)
    (hc0 : c0 ≤ A ^ 2) (hc1 : c1 ≤ 2 * A ^ 2) (hc2 : c2 ≤ A ^ 2) (hL : 0 ≤ L) :
    |x0 + x1 + x2| ≤ 4 * A ^ 2 * L := by
  have ht : |x0 + x1 + x2| ≤ |x0| + |x1| + |x2| :=
    le_trans (abs_add_le (x0 + x1) x2) (add_le_add (abs_add_le x0 x1) le_rfl)
  have m0 : c0 * L ≤ A ^ 2 * L := mul_le_mul_of_nonneg_right hc0 hL
  have m1 : c1 * L ≤ 2 * A ^ 2 * L := mul_le_mul_of_nonneg_right hc1 hL
  have m2 : c2 * L ≤ A ^ 2 * L := mul_le_mul_of_nonneg_right hc2 hL
  linarith

/-- Coordinatewise bound: if `|a₁|, |b₁|, |a₂|, |b₂| ≤ A`, then for every `k : Fin (n + 3)`,
    `|(A₁₂ *ᵥ h) k| ≤ 4 * A² * ‖h‖_∞`. -/
theorem toeplitz3_coord_abs_le {n : ℕ} {a₁ b₁ a₂ b₂ A : ℝ}
    (ha₁ : |a₁| ≤ A) (hb₁ : |b₁| ≤ A) (ha₂ : |a₂| ≤ A) (hb₂ : |b₂| ≤ A)
    (h : Fin (n + 1) → ℝ) (k : Fin (n + 3)) :
    |(toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k| ≤ 4 * A ^ 2 * linfNorm h := by
  have hA_nn : 0 ≤ A := le_trans (abs_nonneg a₁) ha₁
  have hc0 : |a₁ * a₂| ≤ A ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul ha₁ ha₂ (abs_nonneg _) hA_nn
  have hc1 : |-(a₁ * b₂ + a₂ * b₁)| ≤ 2 * A ^ 2 := by
    rw [abs_neg]
    have ht := abs_add_le (a₁ * b₂) (a₂ * b₁)
    have h1a : |a₁ * b₂| ≤ A ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul ha₁ hb₂ (abs_nonneg _) hA_nn
    have h1b : |a₂ * b₁| ≤ A ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul ha₂ hb₁ (abs_nonneg _) hA_nn
    linarith
  have hc2 : |b₁ * b₂| ≤ A ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hb₁ hb₂ (abs_nonneg _) hA_nn
  have hsplit : (toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k =
      (∑ j : Fin (n + 1), if (k : ℕ) = (j : ℕ) + 0 then a₁ * a₂ * h j else 0) +
      (∑ j : Fin (n + 1), if (k : ℕ) = (j : ℕ) + 1 then -(a₁ * b₂ + a₂ * b₁) * h j else 0) +
      (∑ j : Fin (n + 1), if (k : ℕ) = (j : ℕ) + 2 then b₁ * b₂ * h j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [toeplitz3Mat, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.add_zero, add_mul, ite_mul, zero_mul]
  rw [hsplit]
  exact three_term_abs_bound
    (single_tap_sum_abs_le k 0 (a₁ * a₂) h)
    (single_tap_sum_abs_le k 1 (-(a₁ * b₂ + a₂ * b₁)) h)
    (single_tap_sum_abs_le k 2 (b₁ * b₂) h)
    hc0 hc1 hc2 (linfNorm_nonneg h)

/-- **Exact 3-Tap Toeplitz `ℓ₂`-vs-`ℓ_∞` Norm Bound:**
    If `|a₁|, |b₁|, |a₂|, |b₂| ≤ A`, then for every `h : Fin (n + 1) → ℝ` (degree `d = n + 2`,
    ambient dimension `d + 1 = n + 3`):
      `‖A₁₂ *ᵥ h‖₂ ≤ 4 * A² * √(d + 1) * ‖h‖_∞`. -/
theorem toeplitz3_l2Norm_le_linf {n : ℕ} {a₁ b₁ a₂ b₂ A : ℝ}
    (ha₁ : |a₁| ≤ A) (hb₁ : |b₁| ≤ A) (ha₂ : |a₂| ≤ A) (hb₂ : |b₂| ≤ A)
    (h : Fin (n + 1) → ℝ) :
    l2Norm (toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) ≤
      4 * A ^ 2 * Real.sqrt ((n + 3 : ℕ) : ℝ) * linfNorm h := by
  have hA_nn : 0 ≤ A := le_trans (abs_nonneg a₁) ha₁
  have hlinf_nn := linfNorm_nonneg h
  unfold l2Norm
  have hsum_le : ∑ k : Fin (n + 3), ((toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k) ^ 2 ≤
      ((n + 3 : ℕ) : ℝ) * (4 * A ^ 2 * linfNorm h) ^ 2 := by
    calc
      ∑ k : Fin (n + 3), ((toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k) ^ 2
          ≤ ∑ _k : Fin (n + 3), (4 * A ^ 2 * linfNorm h) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk := toeplitz3_coord_abs_le ha₁ hb₁ ha₂ hb₂ h k
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hk 2
            rwa [sq_abs] at hsq
      _ = ((n + 3 : ℕ) : ℝ) * (4 * A ^ 2 * linfNorm h) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc
    Real.sqrt (∑ k : Fin (n + 3), ((toeplitz3Mat n a₁ b₁ a₂ b₂ *ᵥ h) k) ^ 2)
        ≤ Real.sqrt (((n + 3 : ℕ) : ℝ) * (4 * A ^ 2 * linfNorm h) ^ 2) :=
          Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt ((n + 3 : ℕ) : ℝ) * Real.sqrt ((4 * A ^ 2 * linfNorm h) ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = Real.sqrt ((n + 3 : ℕ) : ℝ) * (4 * A ^ 2 * linfNorm h) := by
          rw [Real.sqrt_sq (by positivity)]
    _ = 4 * A ^ 2 * Real.sqrt ((n + 3 : ℕ) : ℝ) * linfNorm h := by ring

end WorstCaseL13

