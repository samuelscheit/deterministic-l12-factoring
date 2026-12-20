/-
  AlmostAllL12/Basic.lean
  ==============================
  Core analytic number theory and asymptotic definitions for the
  Unconditional, Effective, Almost-All Deterministic L_N[1/2] Factoring Theorem
  (Theorem 1.1 of the preprint).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace AlmostAllL12

/-- Standard subexponential complexity scale
    `L_X[α, c] := exp(c · (ln X)^α · (ln ln X)^(1 - α))`. -/
noncomputable def L_scale (X α c : ℝ) : ℝ :=
  Real.exp (c * (Real.log X) ^ α * (Real.log (Real.log X)) ^ (1 - α))

/-- The finite set `S_2(X)` of odd balanced semiprimes `N = p · q ∈ [X, 2X]`
    with `(1/2) √X < p < q < 2 √X` (eq. (1.1) of the paper). -/
noncomputable def S2 (X : ℝ) : Finset ℕ :=
  letI := Classical.decPred fun N : ℕ =>
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Odd p ∧ Odd q ∧
      (1 / 2 : ℝ) * Real.sqrt X < (p : ℝ) ∧ p < q ∧
      (q : ℝ) < 2 * Real.sqrt X ∧ N = p * q
  (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter fun N =>
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Odd p ∧ Odd q ∧
      (1 / 2 : ℝ) * Real.sqrt X < (p : ℝ) ∧ p < q ∧
      (q : ℝ) < 2 * Real.sqrt X ∧ N = p * q

/-- Smoothness parameter `B(X) := ⌊L_X[1/2, 1]⌋₊`. -/
noncomputable def smoothnessBound (X : ℝ) : ℕ :=
  ⌊L_scale X (1 / 2) 1⌋₊

/-- Standard additive character `e(t) := exp(2π i t)`. -/
noncomputable def eAdd (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- `y`-smooth integers in `[1, x]`, matching `S(y) ∩ [1, x]` via Mathlib's `Nat.smoothNumbersUpTo`.
    Note: Mathlib's `Nat.smoothNumbers n` requires prime factors `< n`, so `y`-smooth
    (`P^+(m) ≤ y`) corresponds to `Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)`. -/
noncomputable def smoothSetUpTo (x y : ℝ) : Finset ℕ :=
  Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)

/-- `Ψ(x, y) := #(S(y) ∩ [1, x])`. -/
noncomputable def smoothPsi (x y : ℝ) : ℕ :=
  (smoothSetUpTo x y).card

/-- `Ψ_q(x, y) := #{n ∈ S(y) ∩ [1, x] : gcd(n, q) = 1}`. -/
noncomputable def smoothPsiCoprime (x y : ℝ) (q : ℕ) : ℕ :=
  ((smoothSetUpTo x y).filter fun n => Nat.Coprime n q).card

/-- `Ψ(x, y; q, a) := #{n ∈ S(y) ∩ [1, x] : n ≡ a (mod q)}`. -/
noncomputable def smoothPsiAP (x y : ℝ) (q a : ℕ) : ℕ :=
  ((smoothSetUpTo x y).filter fun n => n % q = a % q).card

/-- Smooth density `ρ_y(x) := Ψ(x, y) / x`. -/
noncomputable def smoothDensity (x y : ℝ) : ℝ :=
  (smoothPsi x y : ℝ) / x

/-- Exponential sum over `y`-smooth integers in `[1, x]`:
    `∑_{n ≤ x, n ∈ S(y)} a_n e(n θ)`. -/
noncomputable def smoothExpSum (x y : ℝ) (a : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ smoothSetUpTo x y, a n * eAdd ((n : ℝ) * θ)

/-- Harper's major-arc main term `V(x, y; q, β)` (eq. (2.12) of the paper):
    `∑_{n ≤ x, n ∈ S(y)} (μ(q / gcd(q, n)) / φ(q / gcd(q, n))) · e(n β)`. -/
noncomputable def harperV (x y : ℝ) (q : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ smoothSetUpTo x y,
    (((ArithmeticFunction.moebius (q / Nat.gcd q n) : ℤ) : ℂ) /
      (Nat.totient (q / Nat.gcd q n) : ℂ)) * eAdd ((n : ℝ) * β)

/-- Prime discriminant `r^* := (-1)^((r - 1) / 2) · r ≡ 1 (mod 4)` for an odd prime `r`. -/
def primeDiscr (r : ℕ) : ℤ :=
  if r % 4 = 1 then (r : ℤ) else -(r : ℤ)

/-- Squared-valuation prime weight `w_p(α) := 2 (1 + p^(-α)) / ((1 - p^(-α))^2 · p^α)`
    (eq. (2.7) of the paper). -/
noncomputable def primeWeight (α : ℝ) (p : ℕ) : ℝ :=
  let pa := (p : ℝ) ^ (-α)
  2 * (1 + pa) / ((1 - pa) ^ 2) * pa

/-- Norm polynomial `y_x(k, N) = x^2 + x + (1 + kN) / 4`. -/
def normPolyKN (k N : ℕ) (x : ℤ) : ℤ :=
  x * x + x + ((1 + (k : ℤ) * (N : ℤ)) / 4)

end AlmostAllL12
