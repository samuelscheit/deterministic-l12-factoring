/-
  Paper4Det/ZeroBiquadNorm2.lean
  ====================================================================
  Pillar 2 of Paper #4:
  Zero-Biquadratic Norm-2 Collapse Theorem, Principal-Ideal Triviality
  (Including Kuroda Index-2 Units), `V_4`-Invariance, and Unramified
  Degree-2 Automatic Triviality.

    1. Abstract Klein four-group `V_4 = {1, s1, s2, s3}` action by ring
       automorphisms on any commutative ring `R`, defining relative norms
       `N_{E/F_i}(b) = b * s_i(b)` and total norm `N_{E/ℚ}(b) = b * s1 b * s2 b * s3 b`.
    2. **Exact Zero-Biquadratic Norm-2 Collapse Identity** (`v4_norm2_collapse`):
         `N_{E/F_1}(b) * N_{E/F_2}(b) * N_{E/F_3}(b) = b² * N_{E/ℚ}(b)`.
    3. **Exact Sign Law & Principal-Ideal Triviality** (`lambdaE_principal_sign_law`,
       `lambdaE_principal_eq_one`): for any `{+1, -1}`-valued multiplicative
       character `χ` with `χ(-1) = 1`, the composite character
         `λ_E(b O_E) = χ(|N_{E/ℚ}(b)|) * χ(N_{E/F_1}(b)) * χ(N_{E/F_2}(b)) * χ(N_{E/F_3}(b))`
       satisfies `λ_E(b O_E) = χ(sgn(N_{E/ℚ}(b))) = 1` identically on ALL
       principal ideals (including Kuroda index-2 units `u` with `χ(u) = -1`!).
    4. **`V_4`-Invariance on Ideals** (`lambdaE_v4_invariant`): for any `V_4`-equivariant
       biquadratic ideal norm system, `λ_E(s_i Q) = λ_E(Q)` for `i = 1, 2, 3`.
    5. **Unramified Degree-2 Automatic Triviality** (`unramified_deg2_trivial`):
       whenever `N_{E/F_1}(Q) = p_1²`, `N_{E/F_2}(Q) = p O_{F_2}`, `N_{E/F_3}(Q) = p O_{F_3}`,
       and `N_{E/ℚ}(Q) = p²`, `λ_E(Q) = 1` identically.
-/
module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Tactic

@[expose] public section

namespace Paper4Det

/-! ### 1. Abstract Klein Four-Group `V_4` Action & Exact Norm-2 Collapse Identity -/

/-- A Klein four-group `V_4 = {1, s1, s2, s3}` action by ring automorphisms on a
    commutative ring `R`. -/
structure V4Action (R : Type*) [CommRing R] where
  s1 : R ≃+* R
  s2 : R ≃+* R
  s3 : R ≃+* R
  s1_invol : ∀ x : R, s1 (s1 x) = x
  s2_invol : ∀ x : R, s2 (s2 x) = x
  s3_eq : ∀ x : R, s3 x = s1 (s2 x)
  comm_12 : ∀ x : R, s1 (s2 x) = s2 (s1 x)

namespace V4Action

variable {R : Type*} [CommRing R] (V : V4Action R)

/-- Relative norm `N_{E/F_1}(b) = b * s1(b)`. -/
def norm1 (b : R) : R := b * V.s1 b

/-- Relative norm `N_{E/F_2}(b) = b * s2(b)`. -/
def norm2 (b : R) : R := b * V.s2 b

/-- Relative norm `N_{E/F_3}(b) = b * s3(b)`. -/
def norm3 (b : R) : R := b * V.s3 b

/-- Total norm `N_{E/ℚ}(b) = b * s1(b) * s2(b) * s3(b)`. -/
def normQ (b : R) : R := b * V.s1 b * V.s2 b * V.s3 b

theorem s3_invol (x : R) : V.s3 (V.s3 x) = x := by
  rw [V.s3_eq, V.s3_eq, ← V.comm_12 (V.s2 x), V.s1_invol, V.s2_invol]

theorem s1_s3 (x : R) : V.s1 (V.s3 x) = V.s2 x := by
  rw [V.s3_eq, V.s1_invol]

theorem s2_s3 (x : R) : V.s2 (V.s3 x) = V.s1 x := by
  rw [V.s3_eq, ← V.comm_12, V.s2_invol]

theorem s3_s1 (x : R) : V.s3 (V.s1 x) = V.s2 x := by
  rw [V.s3_eq, ← V.comm_12, V.s1_invol]

theorem s3_s2 (x : R) : V.s3 (V.s2 x) = V.s1 x := by
  rw [V.s3_eq, V.s2_invol]

theorem norm1_mul (a b : R) : V.norm1 (a * b) = V.norm1 a * V.norm1 b := by
  simp only [norm1, map_mul]; ring

theorem norm2_mul (a b : R) : V.norm2 (a * b) = V.norm2 a * V.norm2 b := by
  simp only [norm2, map_mul]; ring

theorem norm3_mul (a b : R) : V.norm3 (a * b) = V.norm3 a * V.norm3 b := by
  simp only [norm3, map_mul]; ring

theorem normQ_mul (a b : R) : V.normQ (a * b) = V.normQ a * V.normQ b := by
  simp only [normQ, map_mul]; ring

theorem s1_norm1 (b : R) : V.s1 (V.norm1 b) = V.norm1 b := by
  simp only [norm1, map_mul, V.s1_invol]; ring

theorem s2_norm2 (b : R) : V.s2 (V.norm2 b) = V.norm2 b := by
  simp only [norm2, map_mul, V.s2_invol]; ring

theorem s3_norm3 (b : R) : V.s3 (V.norm3 b) = V.norm3 b := by
  simp only [norm3, map_mul, V.s3_invol]; ring

theorem s1_normQ (b : R) : V.s1 (V.normQ b) = V.normQ b := by
  simp only [normQ, map_mul, V.s1_invol, V.s1_s3, ← V.s3_eq]; ring

theorem s2_normQ (b : R) : V.s2 (V.normQ b) = V.normQ b := by
  simp only [normQ, map_mul, V.s2_invol, V.s2_s3, ← V.comm_12, ← V.s3_eq]; ring

theorem s3_normQ (b : R) : V.s3 (V.normQ b) = V.normQ b := by
  simp only [normQ, map_mul, V.s3_invol, V.s3_s1, V.s3_s2]; ring

/-- **Exact Zero-Biquadratic Norm-2 Collapse Identity:**
    In EVERY commutative ring with a Klein four-group action `V_4 = {1, s1, s2, s3}`:
      `N_{E/F_1}(b) * N_{E/F_2}(b) * N_{E/F_3}(b) = b² * N_{E/ℚ}(b)`. -/
theorem v4_norm2_collapse (b : R) :
    V.norm1 b * V.norm2 b * V.norm3 b = b ^ 2 * V.normQ b := by
  simp only [norm1, norm2, norm3, normQ]
  ring

end V4Action

/-! ### 2. Principal-Ideal Triviality & Kuroda Index-2 Unit Immunity -/

/-- A `{+1, -1}`-valued quadratic character on a commutative ring `R` (or its coprime elements). -/
structure QuadCharOn (R : Type*) [CommRing R] where
  chi : R → ℤ
  map_mul : ∀ x y : R, chi (x * y) = chi x * chi y
  map_one : chi 1 = 1
  sq_eq_one_of_ne : ∀ x : R, chi x ≠ 0 → chi x * chi x = 1

/-- **Exact Principal-Ideal Sign Law (`λ_E(b O_E) = χ(sgn(N(b)))`):**
    If `V.normQ b = sgn * absN` (with `sgn ∈ {1, -1}` and `absN` representing `|N_{E/ℚ}(b)|`),
    and `χ(b) ≠ 0`, `χ(absN) ≠ 0`, then the composite character
      `λ_E(b) := χ(absN) * χ(N_1(b)) * χ(N_2(b)) * χ(N_3(b))`
    equals `χ(sgn)` identically — INDEPENDENTLY of whether `χ(b) = +1` or `χ(b) = -1`! -/
theorem lambdaE_principal_sign_law {R : Type*} [CommRing R] (V : V4Action R)
    (C : QuadCharOn R) (b sgn absN : R)
    (hnorm : V.normQ b = sgn * absN)
    (hb : C.chi b ≠ 0) (habs : C.chi absN ≠ 0) :
    C.chi absN * C.chi (V.norm1 b) * C.chi (V.norm2 b) * C.chi (V.norm3 b) = C.chi sgn := by
  have hprod : C.chi (V.norm1 b) * C.chi (V.norm2 b) * C.chi (V.norm3 b) =
      C.chi (V.norm1 b * V.norm2 b * V.norm3 b) := by
    rw [C.map_mul, C.map_mul]
  have hcol : C.chi (V.norm1 b * V.norm2 b * V.norm3 b) = C.chi sgn * C.chi absN := by
    rw [V.v4_norm2_collapse, sq, C.map_mul, C.map_mul, C.sq_eq_one_of_ne b hb, one_mul,
        hnorm, C.map_mul]
  calc
    C.chi absN * C.chi (V.norm1 b) * C.chi (V.norm2 b) * C.chi (V.norm3 b)
      = C.chi absN * (C.chi (V.norm1 b) * C.chi (V.norm2 b) * C.chi (V.norm3 b)) := by ring
    _ = C.chi absN * (C.chi sgn * C.chi absN) := by rw [hprod, hcol]
    _ = C.chi sgn * (C.chi absN * C.chi absN) := by ring
    _ = C.chi sgn := by rw [C.sq_eq_one_of_ne absN habs, mul_one]

/-- **Principal-Ideal Vanishing & Kuroda Index-2 Unit Immunity (`χ(-1) = 1`):**
    Whenever `χ(-1) = 1` (as enforced by `Aqnr` after testing `-1` and `Asplit` via
    Cogentic Lemma 3.1(2)), EVERY principal ideal `b O_E` (including negative-norm elements
    and Kuroda index-2 units `u` with `χ(u) = -1`!) satisfies `λ_E(b O_E) = 1`. -/
theorem lambdaE_principal_eq_one {R : Type*} [CommRing R] (V : V4Action R)
    (C : QuadCharOn R) (hchi_neg1 : C.chi (-1) = 1)
    (b sgn absN : R) (hsgn : sgn = 1 ∨ sgn = -1)
    (hnorm : V.normQ b = sgn * absN)
    (hb : C.chi b ≠ 0) (habs : C.chi absN ≠ 0) :
    C.chi absN * C.chi (V.norm1 b) * C.chi (V.norm2 b) * C.chi (V.norm3 b) = 1 := by
  rw [lambdaE_principal_sign_law V C b sgn absN hnorm hb habs]
  rcases hsgn with rfl | rfl
  · exact C.map_one
  · exact hchi_neg1

/-! ### 3. `V_4`-Invariance of `λ_E` on Ideals & Unramified Degree-2 Automatic Triviality -/

/-- Abstract `V_4`-equivariant biquadratic ideal norm system equipped with `{+1, -1}`-valued
    subfield characters `(χ_Q, χ_1, χ_2, χ_3)` obeying `χ_k(I * σ_k(I)) = χ_Q(N_{F_k/ℚ}(I))`. -/
structure BiquadIdealSystem where
  I_E : Type*
  I_Q : Type*
  I_1 : Type*
  I_2 : Type*
  I_3 : Type*
  s1 : I_E → I_E
  s2 : I_E → I_E
  s3 : I_E → I_E
  conj1 : I_1 → I_1
  conj2 : I_2 → I_2
  conj3 : I_3 → I_3
  NQ : I_E → I_Q
  N1 : I_E → I_1
  N2 : I_E → I_2
  N3 : I_E → I_3
  chiQ : I_Q → ℤ
  chi1 : I_1 → ℤ
  chi2 : I_2 → ℤ
  chi3 : I_3 → ℤ
  chiQ_sq : ∀ x, chiQ x * chiQ x = 1
  chi1_sq : ∀ x, chi1 x * chi1 x = 1
  chi2_sq : ∀ x, chi2 x * chi2 x = 1
  chi3_sq : ∀ x, chi3 x * chi3 x = 1
  NQ_s1 : ∀ Q, NQ (s1 Q) = NQ Q
  NQ_s2 : ∀ Q, NQ (s2 Q) = NQ Q
  NQ_s3 : ∀ Q, NQ (s3 Q) = NQ Q
  N1_s1 : ∀ Q, N1 (s1 Q) = N1 Q
  N1_s2 : ∀ Q, N1 (s2 Q) = conj1 (N1 Q)
  N1_s3 : ∀ Q, N1 (s3 Q) = conj1 (N1 Q)
  N2_s1 : ∀ Q, N2 (s1 Q) = conj2 (N2 Q)
  N2_s2 : ∀ Q, N2 (s2 Q) = N2 Q
  N2_s3 : ∀ Q, N2 (s3 Q) = conj2 (N2 Q)
  N3_s1 : ∀ Q, N3 (s1 Q) = conj3 (N3 Q)
  N3_s2 : ∀ Q, N3 (s2 Q) = conj3 (N3 Q)
  N3_s3 : ∀ Q, N3 (s3 Q) = N3 Q
  /-- Principal-ideal norm consistency `χ_k(I) * χ_k(σ_k I) = χ_Q(N_{E/ℚ}(Q))` for `I = N_k(Q)`. -/
  chi1_conj : ∀ Q, chi1 (conj1 (N1 Q)) * chi1 (N1 Q) = chiQ (NQ Q)
  chi2_conj : ∀ Q, chi2 (conj2 (N2 Q)) * chi2 (N2 Q) = chiQ (NQ Q)
  chi3_conj : ∀ Q, chi3 (conj3 (N3 Q)) * chi3 (N3 Q) = chiQ (NQ Q)

namespace BiquadIdealSystem

/-- The composite ideal character `λ_E(Q) = χ_Q(N_Q Q) * χ_1(N_1 Q) * χ_2(N_2 Q) * χ_3(N_3 Q)`. -/
def lambdaE (S : BiquadIdealSystem) (Q : S.I_E) : ℤ :=
  S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q) * S.chi2 (S.N2 Q) * S.chi3 (S.N3 Q)

private lemma eq_mul_of_mul_eq {a b c : ℤ} (hb : b * b = 1) (h : a * b = c) :
    a = c * b := by
  calc
    a = a * (b * b) := by rw [hb, mul_one]
    _ = (a * b) * b := by ring
    _ = c * b := by rw [h]

/-- **`V_4`-Invariance of `λ_E` on Ideals:**
    `λ_E(s_1 Q) = λ_E(Q)`, `λ_E(s_2 Q) = λ_E(Q)`, and `λ_E(s_3 Q) = λ_E(Q)` for every ideal `Q`! -/
theorem lambdaE_v4_invariant (S : BiquadIdealSystem) (Q : S.I_E) :
    S.lambdaE (S.s1 Q) = S.lambdaE Q ∧
    S.lambdaE (S.s2 Q) = S.lambdaE Q ∧
    S.lambdaE (S.s3 Q) = S.lambdaE Q := by
  have h1c : S.chi1 (S.conj1 (S.N1 Q)) = S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q) :=
    eq_mul_of_mul_eq (S.chi1_sq (S.N1 Q)) (S.chi1_conj Q)
  have h2c : S.chi2 (S.conj2 (S.N2 Q)) = S.chiQ (S.NQ Q) * S.chi2 (S.N2 Q) :=
    eq_mul_of_mul_eq (S.chi2_sq (S.N2 Q)) (S.chi2_conj Q)
  have h3c : S.chi3 (S.conj3 (S.N3 Q)) = S.chiQ (S.NQ Q) * S.chi3 (S.N3 Q) :=
    eq_mul_of_mul_eq (S.chi3_sq (S.N3 Q)) (S.chi3_conj Q)
  have hQsq : S.chiQ (S.NQ Q) * S.chiQ (S.NQ Q) = 1 := S.chiQ_sq (S.NQ Q)
  refine ⟨?_, ?_, ?_⟩
  · simp only [lambdaE, S.NQ_s1, S.N1_s1, S.N2_s1, S.N3_s1, h2c, h3c]
    calc
      S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q) * (S.chiQ (S.NQ Q) * S.chi2 (S.N2 Q)) *
          (S.chiQ (S.NQ Q) * S.chi3 (S.N3 Q))
        = (S.chiQ (S.NQ Q) * S.chiQ (S.NQ Q)) *
            (S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q) * S.chi2 (S.N2 Q) * S.chi3 (S.N3 Q)) := by ring
      _ = S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q) * S.chi2 (S.N2 Q) * S.chi3 (S.N3 Q) := by
          rw [hQsq, one_mul]
  · simp only [lambdaE, S.NQ_s2, S.N1_s2, S.N2_s2, S.N3_s2, h1c, h3c]
    calc
      S.chiQ (S.NQ Q) * (S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q)) * S.chi2 (S.N2 Q) *
          (S.chiQ (S.NQ Q) * S.chi3 (S.N3 Q))
        = (S.chiQ (S.NQ Q) * S.chiQ (S.NQ Q)) *
            (S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q) * S.chi2 (S.N2 Q) * S.chi3 (S.N3 Q)) := by ring
      _ = S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q) * S.chi2 (S.N2 Q) * S.chi3 (S.N3 Q) := by
          rw [hQsq, one_mul]
  · simp only [lambdaE, S.NQ_s3, S.N1_s3, S.N2_s3, S.N3_s3, h1c, h2c]
    calc
      S.chiQ (S.NQ Q) * (S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q)) *
          (S.chiQ (S.NQ Q) * S.chi2 (S.N2 Q)) * S.chi3 (S.N3 Q)
        = (S.chiQ (S.NQ Q) * S.chiQ (S.NQ Q)) *
            (S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q) * S.chi2 (S.N2 Q) * S.chi3 (S.N3 Q)) := by ring
      _ = S.chiQ (S.NQ Q) * S.chi1 (S.N1 Q) * S.chi2 (S.N2 Q) * S.chi3 (S.N3 Q) := by
          rw [hQsq, one_mul]

/-- **Unramified Degree-2 Automatic Triviality:**
    If an unramified prime ideal `Q` of `O_E` has inertia degree `f(Q/p) = 2` (splitting in
    one quadratic subfield `F_1` with `N_1(Q) = p_1²` and inert in `F_2, F_3` with
    `N_2(Q) = p O_{F_2}`, `N_3(Q) = p O_{F_3}`, `N_Q(Q) = p²`), then `λ_E(Q) = 1` automatically. -/
theorem unramified_deg2_trivial (S : BiquadIdealSystem) (Q : S.I_E)
    (c_p c_p1 : ℤ) (hcp : c_p * c_p = 1) (hcp1 : c_p1 * c_p1 = 1)
    (hNQ : S.chiQ (S.NQ Q) = c_p * c_p)
    (hN1 : S.chi1 (S.N1 Q) = c_p1 * c_p1)
    (hN2 : S.chi2 (S.N2 Q) = c_p)
    (hN3 : S.chi3 (S.N3 Q) = c_p) :
    S.lambdaE Q = 1 := by
  simp only [lambdaE, hNQ, hN1, hN2, hN3, hcp, hcp1, one_mul]

end BiquadIdealSystem

end Paper4Det
