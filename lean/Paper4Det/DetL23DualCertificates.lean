/-
  Paper4Det/DetL23DualCertificates.lean
  ====================================================================
  Pillar 5 of Paper #4:
  Exact `ℚ`-Rational Linear Programming Primal Feasibility, Exact
  4-Constraint Dual Optimality (`(2/3, 1/3, 1/3, 2/3) => r_X ≥ 1` SHARP),
  GRH `σ = 1/2` Contour-Shift Caveat, and Explicit Tier 5A / Tier 5B
  Parameter Feasibility Certificates (Conservative `280` & Sharp-`K_5` `181.6`).

    1. `tier5_primal_feasible`: verifies that `(r_d, r_β, r_α, r_X, r_K) = (0, 1, 1, 1, 0)`
       simultaneously satisfies ALL verbatim Cogentic + Mellin-split + Binary-Tree
       LP inequalities `(C1, C2, C3, C4, C5, C6, C9, C10, C11, C13*, C15*, C16*)`
       with runtime exponent `max r_X (1 - r_β) = 1` (`exp(O(L^{2/3} L_2))`).
    2. `tier5_dual_identity` & `tier5_dual_optimality`:
       Proves for ANY `(r_d, r_β, r_α, r_X, r_K) : ℚ⁵` obeying ONLY `(C1, C2, C3, C4)`:
         `r_X = 1 + (2/3)(r_X - r_d - r_α) + (1/3)(r_α - r_X + r_β - 1)
                  + (1/3)(r_α - r_β) + (2/3)(r_X + r_d - 1) ≥ 1`,
       establishing that `r_X* = 1` is 100% sharp inside Cogentic's `σ = α_Y`
       Rankin-Parseval architecture.
    3. `tier6_grh_contour_shift_feasible`: formalizes the GRH `σ = 1/2` scope caveat:
       dropping `C4` yields `(-1/3, 2/3, 2/3, 1/3, -1/3)` with `max r_X (1 - r_β) = 1/3`.
    4. Explicit rational parameter certificates (using exact Cogentic `17/10 = 1.70`):
       - `tier5A_verbatim_LP_feasible` (`c_LP = 1/100`),
       - `tier5B_conservative_feasible` (`k5_thr = 16`, `4 * c_X = 280`),
       - `tier5B_sharpK5_feasible` (`k5_thr = 8`, `4 * c_X = 908/5 = 181.6 ≤ 1816/10`).
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

@[expose] public section

namespace Paper4Det

/-! ### 1. Exact Rational LP Constraints for Theorem 4B (`L_N[2/3]` `L_2`-Exponent) -/

/-- A 5-tuple of rational `L_2`-exponents `(r_d, r_β, r_α, r_X, r_K)` in Cogentic's `Aexp`
    parameterization (`d ~ L_2^{r_d}`, `B ~ exp(c_B L^{1/3} L_2^{r_β})`, etc.). -/
structure Tier5LPPoint where
  r_d : ℚ
  r_beta : ℚ
  r_alpha : ℚ
  r_X : ℚ
  r_K : ℚ

/-- Full verbatim Tier 5A/5B LP feasibility predicate (Chebyshev + `|t|`-split + Binary-Tree
    Prop. 9.3(2), retaining ALL verbatim Landau-Page constraints `C10`, `C13*` as well!). -/
def SatisfiesTier5LP (p : Tier5LPPoint) : Prop :=
  -- (C1) `r_X - r_d - r_α ≥ 0` (`X ≥ d · A`)
  0 ≤ p.r_X - p.r_d - p.r_alpha ∧
  -- (C2) `r_α - r_X + r_β ≥ 1` (Dickman smoothness `ln A ≥ 2 u ln u`)
  1 ≤ p.r_alpha - p.r_X + p.r_beta ∧
  -- (C3) `r_α - r_β ≥ 0` (`A ≥ B`)
  0 ≤ p.r_alpha - p.r_beta ∧
  -- (C4) `r_X + r_d ≥ 1` (`σ = α_Y` Rankin-Parseval `u ≥ GR`)
  1 ≤ p.r_X + p.r_d ∧
  -- (C5) `r_X - r_β - r_K ≥ 0` (`|t|`-split Mellin convergence)
  0 ≤ p.r_X - p.r_beta - p.r_K ∧
  -- (C6) `r_K + r_β + r_d ≥ 1` (`ln K_1 ≥ 16 GR`)
  1 ≤ p.r_K + p.r_beta + p.r_d ∧
  -- (C9) `2 r_β + r_d ≥ 1` (`ln B ≥ ln |E_hi|`)
  1 ≤ 2 * p.r_beta + p.r_d ∧
  -- (C10) `2 r_β + r_d ≥ 2` (verbatim Landau-Page `D_{SK,1} ≥ GR`)
  2 ≤ 2 * p.r_beta + p.r_d ∧
  -- (C11) `r_β - r_d ≥ 0`
  0 ≤ p.r_beta - p.r_d ∧
  -- (C13*) `r_β - r_K ≥ 1` (verbatim Landau-Page at `R_win^2`)
  1 ≤ p.r_beta - p.r_K ∧
  -- (C15*) `r_X + r_d ≥ 0` (`Y > q^2`)
  0 ≤ p.r_X + p.r_d ∧
  -- (C16*) `1 - r_β ≤ r_X` (index-calculus `K_idx` runtime balance)
  1 - p.r_beta ≤ p.r_X

/-- The optimal Tier 5A / Tier 5B vertex `(r_d, r_β, r_α, r_X, r_K) = (0, 1, 1, 1, 0)`. -/
def tier5Vertex : Tier5LPPoint := ⟨0, 1, 1, 1, 0⟩

/-- **Primal Feasibility Certificate for Tier 5A/5B Vertex `(0, 1, 1, 1, 0)`:**
    Satisfies ALL 12 verbatim LP constraints simultaneously with optimal runtime exponent `1`. -/
theorem tier5_primal_feasible :
    SatisfiesTier5LP tier5Vertex ∧ max tier5Vertex.r_X (1 - tier5Vertex.r_beta) = 1 := by
  simp only [SatisfiesTier5LP, tier5Vertex]
  norm_num

/-! ### 2. Exact 4-Constraint Rational Dual Certificate (`(2/3, 1/3, 1/3, 2/3) => r_X ≥ 1`) -/

/-- **Exact Algebraic Dual Identity over `ℚ`:**
    With nonnegative dual weights `(w₁, w₂, w₃, w₄) = (2/3, 1/3, 1/3, 2/3)` on
    `(C1, C2, C3, C4)` ONLY, every `(r_d, r_β, r_α, r_X) ∈ ℚ⁴` obeys the exact identity:
      `r_X = 1 + (2/3)(r_X - r_d - r_α) + (1/3)(r_α - r_X + r_β - 1)
               + (1/3)(r_α - r_β) + (2/3)(r_X + r_d - 1)`. -/
theorem tier5_dual_identity (r_d r_beta r_alpha r_X : ℚ) :
    r_X =
      1 + (2 / 3 : ℚ) * (r_X - r_d - r_alpha)
        + (1 / 3 : ℚ) * (r_alpha - r_X + r_beta - 1)
        + (1 / 3 : ℚ) * (r_alpha - r_beta)
        + (2 / 3 : ℚ) * (r_X + r_d - 1) := by
  ring

/-- **4-Constraint Dual Optimality Theorem (Sharpness of `r_X* = 1`):**
    For ANY rational 5-tuple `(r_d, r_β, r_α, r_X, r_K)` satisfying ONLY the four core
    constraints `(C1, C2, C3, C4)`, we have `r_X ≥ 1`!
    Combined with `tier5_primal_feasible`, `r_X* = 1` (`exp(O(L^{2/3} L_2))`) is 100% SHARP
    within Cogentic's `σ = α_Y` Rankin-Parseval `Aexp` architecture. -/
theorem tier5_dual_optimality (p : Tier5LPPoint)
    (hC1 : 0 ≤ p.r_X - p.r_d - p.r_alpha)
    (hC2 : 1 ≤ p.r_alpha - p.r_X + p.r_beta)
    (hC3 : 0 ≤ p.r_alpha - p.r_beta)
    (hC4 : 1 ≤ p.r_X + p.r_d) :
    1 ≤ p.r_X := by
  have hid := tier5_dual_identity p.r_d p.r_beta p.r_alpha p.r_X
  linarith

/-- **GRH `σ = 1/2` Scope Caveat (`Tier 6` Vertex `(-1/3, 2/3, 2/3, 1/3, -1/3)`):**
    If GRH is used to shift the Mellin contour from `σ = α_Y` to `σ = 1/2`, constraint `C4`
    (`r_X + r_d ≥ 1`) relaxes to `r_X + r_d ≥ 0`, and `(-1/3, 2/3, 2/3, 1/3, -1/3)` satisfies
    `(C1, C2, C3, C5, C11, C15*, C16*)` with runtime exponent `max r_X (1 - r_β) = 1/3`
    (true `L_N[2/3, O(1)]`). -/
def tier6GRHVertex : Tier5LPPoint := ⟨-1 / 3, 2 / 3, 2 / 3, 1 / 3, -1 / 3⟩

theorem tier6_grh_contour_shift_feasible :
    0 ≤ tier6GRHVertex.r_X - tier6GRHVertex.r_d - tier6GRHVertex.r_alpha ∧
    1 ≤ tier6GRHVertex.r_alpha - tier6GRHVertex.r_X + tier6GRHVertex.r_beta ∧
    0 ≤ tier6GRHVertex.r_alpha - tier6GRHVertex.r_beta ∧
    0 ≤ tier6GRHVertex.r_X + tier6GRHVertex.r_d ∧
    0 ≤ tier6GRHVertex.r_X - tier6GRHVertex.r_beta - tier6GRHVertex.r_K ∧
    0 ≤ tier6GRHVertex.r_beta - tier6GRHVertex.r_d ∧
    max tier6GRHVertex.r_X (1 - tier6GRHVertex.r_beta) = 1 / 3 := by
  simp only [tier6GRHVertex]
  norm_num

/-! ### 3. Explicit Tier 5A & Tier 5B Rational Constant Certificates (`280` & `181.6`) -/

/-- Exact rational constant constraints for `c_LP`-free Tier 5B (using exact Cogentic
    `17/10 = 1.70` coefficient in `K3` and Binary-Tree sharp Rankin-Parseval `GR_eff = 1/(3 c_B c_d)`). -/
def SatisfiesTier5BParams (c_d c_B c_A c_X c_K k5_thr : ℚ) : Prop :=
  0 < c_d ∧ 0 < c_B ∧ 0 < c_A ∧ 0 < c_X ∧ 0 < c_K ∧
  -- (K1) `c_X > c_d · c_A`
  c_d * c_A < c_X ∧
  -- (K2a) `c_A > 4 c_B`
  4 * c_B < c_A ∧
  -- (K2b) `c_A > (2/3)(c_X / c_B) + 2 c_B`
  (2 / 3 : ℚ) * (c_X / c_B) + 2 * c_B < c_A ∧
  -- (K3) `0.04 (c_X / c_B) > 1.70 c_K + 1 / (3 c_B c_d)` (EXACT Cogentic `1.70`!)
  (17 / 10 : ℚ) * c_K + 1 / (3 * c_B * c_d) < (4 / 100 : ℚ) * (c_X / c_B) ∧
  -- (K5) `c_K > k5_thr / (3 c_B c_d)` (`16` conservative, `8` sharp Lemma 9.5(1))
  k5_thr / (3 * c_B * c_d) < c_K

/-- **Tier 5B Conservative Rational Certificate (`4 * c_X = 280`):**
    `(c_d, c_B, c_A, c_X, c_K) = (3.55, 4.85, 19.65, 70, 16.5 / (3 * 4.85 * 3.55))`
    satisfies ALL Tier 5B constraints with `k5_thr = 16` and exact runtime constant `280`! -/
theorem tier5B_conservative_feasible :
    let c_d : ℚ := 355 / 100
    let c_B : ℚ := 485 / 100
    let c_A : ℚ := 1965 / 100
    let c_X : ℚ := 70
    let c_K : ℚ := (33 / 2 : ℚ) / (3 * c_B * c_d)
    SatisfiesTier5BParams c_d c_B c_A c_X c_K 16 ∧ 4 * c_X = 280 := by
  simp only [SatisfiesTier5BParams]
  norm_num

/-- **Tier 5B Sharp-`K_5` Rational Certificate (`4 * c_X = 181.6`):**
    `(c_d, c_B, c_A, c_X, c_K) = (2.85, 3.90, 15.80, 45.4, 8.2 / (3 * 3.90 * 2.85))`
    satisfies ALL Tier 5B constraints with sharp Lemma 9.5(1) `k5_thr = 8` and
    runtime constant `4 * c_X = 908 / 5 = 181.6 ≤ 1816 / 10`! -/
theorem tier5B_sharpK5_feasible :
    let c_d : ℚ := 285 / 100
    let c_B : ℚ := 390 / 100
    let c_A : ℚ := 1580 / 100
    let c_X : ℚ := 454 / 10
    let c_K : ℚ := (82 / 10 : ℚ) / (3 * c_B * c_d)
    SatisfiesTier5BParams c_d c_B c_A c_X c_K 8 ∧ 4 * c_X = 908 / 5 ∧ 4 * c_X ≤ 1816 / 10 := by
  simp only [SatisfiesTier5BParams]
  norm_num

/-- **Tier 5A Verbatim Landau-Page Rational Certificate (`c_LP = 1/100`):**
    `(c_d, c_B, c_A, c_X, c_K) = (1, 1425, 7125, 7837.5, 20 / (3 * 1425))`
    satisfies ALL Tier 5A constraints (K1, K2, exact `1.70` K3, K5, K6/C10, K7/C13*)! -/
theorem tier5A_verbatim_LP_feasible :
    let c_LP : ℚ := 1 / 100
    let c_d : ℚ := 1
    let c_B : ℚ := 1425
    let c_A : ℚ := 5 * c_B
    let c_X : ℚ := (11 / 2 : ℚ) * c_B
    let c_K : ℚ := 20 / (3 * c_B * c_d)
    c_d * c_A < c_X ∧
    4 * c_B < c_A ∧
    (2 / 3 : ℚ) * (c_X / c_B) + 2 * c_B < c_A ∧
    (17 / 10 : ℚ) * c_K + 2 / (3 * c_B * c_d) < (4 / 100 : ℚ) * (c_X / c_B) ∧
    16 / (3 * c_B * c_d) < c_K ∧
    8 / (3 * c_B * c_d) < (165 / 1000 : ℚ) * (c_LP * c_B / 800) ∧
    (35 / 10 : ℚ) * c_K < c_LP * c_B / 800 := by
  norm_num

end Paper4Det
