/-
  Paper4Det/DetL23DualCertificates.lean
  ====================================================================
  Pillar 5 of Paper #4 (v2):
  Exact `ℚ`-Rational Linear Programming Primal Feasibility, Exact
  4-Constraint Dual Optimality (`(2/3, 1/3, 1/3, 2/3) => r_X ≥ 1` SHARP),
  GRH `σ = 1/2` Contour-Shift Caveat, Explicit Tier 5A / Tier 5B
  Parameter Feasibility Certificates (Conservative `280` & Sharp-`K_5` `181.6`),
  and Audited Tier 7 Unconditional Effective `L_N[2/3]` & Macro/Contraction Duals.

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
    5. Audited Tier 7 Unconditional Effective `L_N[2/3, (4000/3)^{1/3}]` & `L_N[1/3]` Space:
       - `tier7_repaired_Q_certificate`: exact `ℚ`-certificate `(9/20, 61/50, 247/50, 223/50)`
         giving Time `838/75 < 56/5` (`< 11.20`) and Space `247/50 < 5` (`< 5.00`).
       - `tier7_optimal_4000_over_3` & `tier7_optimal_attained`: exact real global optimality
         `(4 * c_X - 3 / c_d)^3 ≥ 4000/3` and `c_A^6 ≥ 4^6 * (256/81)` with unique attainment
         at `c_A* = 4 * c_B*` (exact Brun / AM-GM coincidence).
    6. Exact Macro `θ* = 2/3` Conservation & Contracted-Search `K_idx` Rational Duals:
       - `macro_theta_two_thirds_dual_bv`: Farkas dual `(2/3, 2/3, 2/3, 1/3, 1/3, 1, 1)` on both
         disjunctive cover branches (`σ_q ≥ ξ` and `γ ≥ ξ`), sharp even under full EH.
       - `macro_theta_two_thirds_dual_grh`: Farkas dual `(2/3, 2/3, 1/3, 1/3, 1, 1)` locking
         `θ* = 2/3` for every fixed zero-free abscissa `σ_zero > 0`.
       - `contracted_search_dual_kidx` & `contracted_search_kidx_sharp`: Farkas dual
         `(1/3, 1/3, 1/3, 2/3, 1/3)` proving `r_run ≥ 1/3 - (2/3) * σ_CN` (free space + `K_idx`)
         and `r_run ≥ 1/3` (`L_N[1/3]` space + `K_idx`), sharp for all `σ_CN ∈ [0, 1/2]`.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

/-! ### 4. Audited Tier 7 Unconditional Effective `L_N[2/3]` & `L_N[1/3]` Space Certificates -/

/-- Exact rational admissibility predicate for the audited Repaired Tier 7 Theorem
    (Varying-`m` 3-Range Effective Smooth Bombieri-Vinogradov + Cogentic 2-parameter `TryPair`). -/
def SatisfiesTier7Params (c_d c_B c_A c_X : ℚ) : Prop :=
  0 < c_d ∧ 0 < c_B ∧ 0 < c_A ∧ 0 < c_X ∧
  -- (R1) Large Sieve: `c_X * c_d > 2` (`Y > Q^2`)
  2 < c_X * c_d ∧
  -- (R2) Height / Chebyshev root pinning: `1 / c_d + c_d * c_A < c_X`
  1 / c_d + c_d * c_A < c_X ∧
  -- (R3a) Brun sieve: `4 * c_B < c_A`
  4 * c_B < c_A ∧
  -- (R3b) Prop. 10.1 diagonal variance: `2 * c_B + (2 * c_X) / (3 * c_B) < c_A`
  2 * c_B + (2 * c_X) / (3 * c_B) < c_A ∧
  -- (R4) Index calculus `K_idx` (true constant `1 / c_B`): `1 / c_B < 4 * c_X - 3 / c_d`
  1 / c_B < 4 * c_X - 3 / c_d

/-- **Tier 7 Repaired `ℚ`-Rational Certificate (`Time = 838/75 < 11.20`, `Space = 247/50 < 5.00`):**
    The explicit rational tuple `(c_d, c_B, c_A, c_X) = (9/20, 61/50, 247/50, 223/50)`
    strictly satisfies ALL 5 Tier 7 inequalities `(R1, R2, R3a, R3b, R4)` with
    time constant `4 * c_X - 3 / c_d = 838 / 75 < 56 / 5` (`11.1733... < 11.20`) and
    workspace constant `c_A = 247 / 50 < 5` (`4.94 < 5.00`). -/
theorem tier7_repaired_Q_certificate :
    let c_d : ℚ := 9 / 20
    let c_B : ℚ := 61 / 50
    let c_A : ℚ := 247 / 50
    let c_X : ℚ := 223 / 50
    SatisfiesTier7Params c_d c_B c_A c_X ∧
    4 * c_X - 3 / c_d = 838 / 75 ∧
    4 * c_X - 3 / c_d < 56 / 5 ∧
    c_A = 247 / 50 ∧
    c_A < 5 := by
  simp only [SatisfiesTier7Params]
  norm_num

/-- **Exact Real Optimality Theorem for Repaired Tier 7 (`(4000/3)^{1/3}` & Brun Coincidence):**
    For ALL positive reals `(c_d, c_B, c_A, c_X)` satisfying the four Tier 7 inequalities
      `c_X * c_d ≥ 2`,  `c_X ≥ 1 / c_d + c_d * c_A`,  `c_A ≥ 4 * c_B`,
      and `c_A ≥ 2 * c_B + (2 * c_X) / (3 * c_B)`,
    we unconditionally have:
    1. `(4 * c_X - 3 / c_d) ^ 3 ≥ 4000 / 3` (time constant `≥ (4000/3)^{1/3} = 11.006424...`),
    2. `c_X ^ 3 ≥ 256 / 3`,
    3. `c_A ^ 6 ≥ 4 ^ 6 * (256 / 81)` (workspace constant `≥ 4 * (256/81)^{1/6} = 4.845654...`),
    4. Equality `(4 * c_X - 3 / c_d) ^ 3 = 4000 / 3` holds ONLY at the unique optimal point
       satisfying `c_A = 4 * c_B` (exact Brun / AM-GM coincidence!), `c_X * c_d = 2`,
       `c_X ^ 3 = 256 / 3`, `c_d ^ 3 = 3 / 32`, `c_B ^ 6 = 256 / 81`, and
       `c_A ^ 6 = 4 ^ 6 * (256 / 81)`. -/
theorem tier7_optimal_4000_over_3 (c_d c_B c_A c_X : ℝ)
    (hc_d : 0 < c_d) (hc_B : 0 < c_B) (hc_A : 0 < c_A) (hc_X : 0 < c_X)
    (hR1 : 2 ≤ c_X * c_d)
    (hR2 : 1 / c_d + c_d * c_A ≤ c_X)
    (hR3a : 4 * c_B ≤ c_A)
    (hR3b : 2 * c_B + (2 * c_X) / (3 * c_B) ≤ c_A) :
    4000 / 3 ≤ (4 * c_X - 3 / c_d) ^ 3 ∧
    256 / 3 ≤ c_X ^ 3 ∧
    (4 : ℝ) ^ 6 * (256 / 81) ≤ c_A ^ 6 ∧
    ((4 * c_X - 3 / c_d) ^ 3 = 4000 / 3 →
      c_A = 4 * c_B ∧ c_X * c_d = 2 ∧ c_X ^ 3 = 256 / 3 ∧
      c_d ^ 3 = 3 / 32 ∧ c_B ^ 6 = 256 / 81 ∧ c_A ^ 6 = (4 : ℝ) ^ 6 * (256 / 81)) := by
  have hc_B_ne : c_B ≠ 0 := ne_of_gt hc_B
  have hc_d_ne : c_d ≠ 0 := ne_of_gt hc_d
  -- Step 1: AM-GM on (R3b) gives `c_A ^ 2 ≥ (16 / 3) * c_X`
  have hAMGM_A : (16 / 3 : ℝ) * c_X ≤ c_A ^ 2 := by
    have hsq : 0 ≤ (2 * c_B - (2 * c_X) / (3 * c_B)) ^ 2 := sq_nonneg _
    have h1 : (16 / 3 : ℝ) * c_X ≤ (2 * c_B + (2 * c_X) / (3 * c_B)) ^ 2 := by
      have hid : (2 * c_B + (2 * c_X) / (3 * c_B)) ^ 2 - (16 / 3 : ℝ) * c_X =
          (2 * c_B - (2 * c_X) / (3 * c_B)) ^ 2 := by
        field_simp
        ring
      linarith
    have h2 : (2 * c_B + (2 * c_X) / (3 * c_B)) ^ 2 ≤ c_A ^ 2 := by
      nlinarith [div_pos (mul_pos zero_lt_two hc_X) (mul_pos (by norm_num : (0 : ℝ) < 3) hc_B)]
    linarith
  -- Step 2: AM-GM on (R2) gives `c_X ^ 2 ≥ 4 * c_A`
  have hAMGM_X : 4 * c_A ≤ c_X ^ 2 := by
    have hsq : 0 ≤ (1 / c_d - c_d * c_A) ^ 2 := sq_nonneg _
    have h1 : 4 * c_A ≤ (1 / c_d + c_d * c_A) ^ 2 := by
      have hid : (1 / c_d + c_d * c_A) ^ 2 - 4 * c_A = (1 / c_d - c_d * c_A) ^ 2 := by
        field_simp
        ring
      linarith
    have h2 : (1 / c_d + c_d * c_A) ^ 2 ≤ c_X ^ 2 := by
      nlinarith [div_pos zero_lt_one hc_d, mul_pos hc_d hc_A]
    linarith
  -- Step 3: Combining Steps 1 & 2 yields `c_X ^ 3 ≥ 256 / 3`
  have hc_X3 : 256 / 3 ≤ c_X ^ 3 := by
    have hX4 : (256 / 3 : ℝ) * c_X ≤ c_X ^ 4 := by
      have hsqX : (4 * c_A) ^ 2 ≤ (c_X ^ 2) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  -- Step 4: Cubing Step 1 and applying Step 3 yields `c_A ^ 6 ≥ 4^6 * (256 / 81)`
  have hc_A6 : (4 : ℝ) ^ 6 * (256 / 81) ≤ c_A ^ 6 := by
    have hpow3 : ((16 / 3 : ℝ) * c_X) ^ 3 ≤ (c_A ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hAMGM_A 3
    have hval : ((16 / 3 : ℝ) * c_X) ^ 3 = (4096 / 27 : ℝ) * c_X ^ 3 := by ring
    have hA6 : (c_A ^ 2) ^ 3 = c_A ^ 6 := by ring
    linarith
  -- Step 5: From (R1), `1 / c_d ≤ c_X / 2`, so `4 * c_X - 3 / c_d ≥ (5 / 2) * c_X`
  have hinv_d : 1 / c_d ≤ c_X / 2 := by
    rw [div_le_div_iff₀ hc_d (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hT_ge : (5 / 2 : ℝ) * c_X ≤ 4 * c_X - 3 / c_d := by
    have h3 : 3 / c_d = 3 * (1 / c_d) := by ring
    linarith
  have hT3 : 4000 / 3 ≤ (4 * c_X - 3 / c_d) ^ 3 := by
    have hpow : ((5 / 2 : ℝ) * c_X) ^ 3 ≤ (4 * c_X - 3 / c_d) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hT_ge 3
    have hval : ((5 / 2 : ℝ) * c_X) ^ 3 = (125 / 8 : ℝ) * c_X ^ 3 := by ring
    linarith
  -- Step 6: Uniqueness & exact Brun / AM-GM coincidence at equality
  refine ⟨hT3, hc_X3, hc_A6, ?_⟩
  intro heq
  have hT_eq : 4 * c_X - 3 / c_d = (5 / 2 : ℝ) * c_X := by
    by_contra hne
    have hlt : (5 / 2 : ℝ) * c_X < 4 * c_X - 3 / c_d := lt_of_le_of_ne hT_ge (Ne.symm hne)
    have hpow_lt : ((5 / 2 : ℝ) * c_X) ^ 3 < (4 * c_X - 3 / c_d) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
    have hval : ((5 / 2 : ℝ) * c_X) ^ 3 = (125 / 8 : ℝ) * c_X ^ 3 := by ring
    linarith
  have hc_X3_eq : c_X ^ 3 = 256 / 3 := by
    have : ((5 / 2 : ℝ) * c_X) ^ 3 = 4000 / 3 := by rw [← hT_eq, heq]
    nlinarith
  have hXd_eq : c_X * c_d = 2 := by
    have h1 : 3 / c_d = (3 / 2 : ℝ) * c_X := by linarith
    have h2 : (3 / c_d) * c_d = ((3 / 2 : ℝ) * c_X) * c_d := congrArg (· * c_d) h1
    rw [div_mul_cancel₀ _ hc_d_ne] at h2
    linarith
  have hc_d3_eq : c_d ^ 3 = 3 / 32 := by
    have h1 : (c_X * c_d) ^ 3 = 8 := by rw [hXd_eq]; norm_num
    have h2 : c_X ^ 3 * c_d ^ 3 = 8 := by nlinarith
    rw [hc_X3_eq] at h2
    linarith
  have hA2_eq : c_A ^ 2 = (16 / 3 : ℝ) * c_X := by
    by_contra hne
    have hlt : (16 / 3 : ℝ) * c_X < c_A ^ 2 := lt_of_le_of_ne hAMGM_A (Ne.symm hne)
    have hsqX : 16 * c_A ^ 2 ≤ c_X ^ 4 := by nlinarith
    have hX4_gt : (256 / 3 : ℝ) * c_X < c_X ^ 4 := by linarith
    have hX4_eq : c_X ^ 4 = (256 / 3 : ℝ) * c_X := by
      calc c_X ^ 4 = c_X ^ 3 * c_X := by ring
        _ = (256 / 3 : ℝ) * c_X := by rw [hc_X3_eq]
    linarith
  have hR3b_eq : 2 * c_B + (2 * c_X) / (3 * c_B) = c_A := by
    by_contra hne
    have hlt : 2 * c_B + (2 * c_X) / (3 * c_B) < c_A := lt_of_le_of_ne hR3b hne
    have hpos : 0 < 2 * c_B + (2 * c_X) / (3 * c_B) := by positivity
    have hsq_lt : (2 * c_B + (2 * c_X) / (3 * c_B)) ^ 2 < c_A ^ 2 := by nlinarith
    have h1 : (16 / 3 : ℝ) * c_X ≤ (2 * c_B + (2 * c_X) / (3 * c_B)) ^ 2 := by
      have hsq : 0 ≤ (2 * c_B - (2 * c_X) / (3 * c_B)) ^ 2 := sq_nonneg _
      have hid : (2 * c_B + (2 * c_X) / (3 * c_B)) ^ 2 - (16 / 3 : ℝ) * c_X =
          (2 * c_B - (2 * c_X) / (3 * c_B)) ^ 2 := by
        field_simp
        ring
      linarith
    linarith
  have hB_bal : 2 * c_B = (2 * c_X) / (3 * c_B) := by
    have hsq0 : (2 * c_B - (2 * c_X) / (3 * c_B)) ^ 2 = 0 := by
      have hid : (2 * c_B + (2 * c_X) / (3 * c_B)) ^ 2 - (16 / 3 : ℝ) * c_X =
          (2 * c_B - (2 * c_X) / (3 * c_B)) ^ 2 := by
        field_simp
        ring
      rw [hR3b_eq, hA2_eq] at hid
      linarith
    linarith [sq_eq_zero_iff.mp hsq0]
  have hA_eq_4B : c_A = 4 * c_B := le_antisymm (by linarith) hR3a
  have hA6_eq : c_A ^ 6 = (4 : ℝ) ^ 6 * (256 / 81) := by
    calc c_A ^ 6 = (c_A ^ 2) ^ 3 := by ring
      _ = ((16 / 3 : ℝ) * c_X) ^ 3 := by rw [hA2_eq]
      _ = (4096 / 27 : ℝ) * c_X ^ 3 := by ring
      _ = (4096 / 27 : ℝ) * (256 / 3) := by rw [hc_X3_eq]
      _ = (4 : ℝ) ^ 6 * (256 / 81) := by norm_num
  have hB6_eq : c_B ^ 6 = 256 / 81 := by
    have h1 : (4 * c_B) ^ 6 = (4 : ℝ) ^ 6 * (256 / 81) := by rw [← hA_eq_4B, hA6_eq]
    have h2 : (4 * c_B) ^ 6 = (4 : ℝ) ^ 6 * c_B ^ 6 := by ring
    linarith
  exact ⟨hA_eq_4B, hXd_eq, hc_X3_eq, hc_d3_eq, hB6_eq, hA6_eq⟩

/-- **Exact Attainment of the Tier 7 Optimum `(4000/3)^{1/3}` and `4 * (256/81)^{1/6}`:**
    The explicit real tuple `(c_d*, c_B*, c_A*, c_X*) = ((3/32)^{1/3}, (256/81)^{1/6},
    4*(256/81)^{1/6}, (256/3)^{1/3})` satisfies all Tier 7 constraints with exact equality
    `(4 * c_X* - 3 / c_d*) ^ 3 = 4000 / 3`, `c_A* ^ 6 = 4 ^ 6 * (256 / 81)`, and
    `1 / c_B* < 4 * c_X* - 3 / c_d*`. -/
theorem tier7_optimal_attained :
    let c_d : ℝ := (3 / 32 : ℝ) ^ (1 / 3 : ℝ)
    let c_B : ℝ := (256 / 81 : ℝ) ^ (1 / 6 : ℝ)
    let c_A : ℝ := 4 * c_B
    let c_X : ℝ := (256 / 3 : ℝ) ^ (1 / 3 : ℝ)
    0 < c_d ∧ 0 < c_B ∧ 0 < c_A ∧ 0 < c_X ∧
    c_X * c_d = 2 ∧
    1 / c_d + c_d * c_A = c_X ∧
    c_A = 4 * c_B ∧
    2 * c_B + (2 * c_X) / (3 * c_B) = c_A ∧
    (4 * c_X - 3 / c_d) ^ 3 = 4000 / 3 ∧
    c_A ^ 6 = (4 : ℝ) ^ 6 * (256 / 81) ∧
    1 / c_B < 4 * c_X - 3 / c_d := by
  intro c_d c_B c_A c_X
  have hc_d : 0 < c_d := Real.rpow_pos_of_pos (by norm_num) _
  have hc_B : 0 < c_B := Real.rpow_pos_of_pos (by norm_num) _
  have hc_A : 0 < c_A := by positivity
  have hc_X : 0 < c_X := Real.rpow_pos_of_pos (by norm_num) _
  have hc_d3 : c_d ^ 3 = 3 / 32 := by
    dsimp only [c_d]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 32)]
    norm_num
  have hc_X3 : c_X ^ 3 = 256 / 3 := by
    dsimp only [c_X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 256 / 3)]
    norm_num
  have hc_B6 : c_B ^ 6 = 256 / 81 := by
    dsimp only [c_B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 256 / 81)]
    norm_num
  have hXd : c_X * c_d = 2 := by
    have hpow : (c_X * c_d) ^ 3 = 2 ^ 3 := by
      calc (c_X * c_d) ^ 3 = c_X ^ 3 * c_d ^ 3 := by ring
        _ = (256 / 3 : ℝ) * (3 / 32) := by rw [hc_X3, hc_d3]
        _ = 2 ^ 3 := by norm_num
    nlinarith [sq_nonneg (c_X * c_d - 2), mul_pos hc_X hc_d]
  have hB2 : 3 * c_B ^ 2 = c_X := by
    have hpow : (3 * c_B ^ 2) ^ 3 = c_X ^ 3 := by
      calc (3 * c_B ^ 2) ^ 3 = 27 * c_B ^ 6 := by ring
        _ = 27 * (256 / 81 : ℝ) := by rw [hc_B6]
        _ = 256 / 3 := by norm_num
        _ = c_X ^ 3 := hc_X3.symm
    exact (pow_left_inj₀ (by positivity) (le_of_lt hc_X) (by norm_num : 3 ≠ 0)).mp hpow
  have hR2 : 1 / c_d + c_d * c_A = c_X := by
    have hinv : 1 / c_d = c_X / 2 := by
      rw [div_eq_div_iff (ne_of_gt hc_d) (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
    have hdA : c_d * c_A = c_X / 2 := by
      have hsq : (c_d * c_A) ^ 6 = (c_X / 2) ^ 6 := by
        calc (c_d * c_A) ^ 6 = (c_d ^ 3) ^ 2 * 4096 * c_B ^ 6 := by
              dsimp only [c_A]; ring
          _ = (3 / 32 : ℝ) ^ 2 * 4096 * (256 / 81) := by rw [hc_d3, hc_B6]
          _ = (256 / 3 : ℝ) ^ 2 / 64 := by norm_num
          _ = (c_X ^ 3) ^ 2 / 64 := by rw [hc_X3]
          _ = (c_X / 2) ^ 6 := by ring
      exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0)).mp hsq
    linarith
  have hR3b : 2 * c_B + (2 * c_X) / (3 * c_B) = c_A := by
    have hdiv : (2 * c_X) / (3 * c_B) = 2 * c_B := by
      rw [div_eq_iff (ne_of_gt (by positivity : 0 < 3 * c_B))]
      linarith
    dsimp only [c_A]
    linarith
  have hT_eq : 4 * c_X - 3 / c_d = (5 / 2 : ℝ) * c_X := by
    have hinv : 1 / c_d = c_X / 2 := by
      rw [div_eq_div_iff (ne_of_gt hc_d) (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
    have h3 : 3 / c_d = 3 * (1 / c_d) := by ring
    linarith
  have hT3 : (4 * c_X - 3 / c_d) ^ 3 = 4000 / 3 := by
    rw [hT_eq]
    calc ((5 / 2 : ℝ) * c_X) ^ 3 = (125 / 8 : ℝ) * c_X ^ 3 := by ring
      _ = (125 / 8 : ℝ) * (256 / 3) := by rw [hc_X3]
      _ = 4000 / 3 := by norm_num
  have hA6 : c_A ^ 6 = (4 : ℝ) ^ 6 * (256 / 81) := by
    dsimp only [c_A]
    calc (4 * c_B) ^ 6 = (4 : ℝ) ^ 6 * c_B ^ 6 := by ring
      _ = (4 : ℝ) ^ 6 * (256 / 81) := by rw [hc_B6]
  have hKidx : 1 / c_B < 4 * c_X - 3 / c_d := by
    have hB1 : 1 < c_B := by
      by_contra hle
      push Not at hle
      have : c_B ^ 6 ≤ 1 ^ 6 := pow_le_pow_left₀ (le_of_lt hc_B) hle 6
      linarith
    have hinvB : 1 / c_B < 1 := by
      rw [div_lt_one hc_B]
      exact hB1
    have hT1 : 1 < 4 * c_X - 3 / c_d := by
      by_contra hle
      push Not at hle
      have hTpos : 0 < 4 * c_X - 3 / c_d := by rw [hT_eq]; positivity
      have : (4 * c_X - 3 / c_d) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (le_of_lt hTpos) hle 3
      linarith
    linarith
  exact ⟨hc_d, hc_B, hc_A, hc_X, hXd, hR2, rfl, hR3b, hT3, hA6, hKidx⟩

/-! ### 5. Exact Macro `θ* = 2/3` Conservation Duals (Full EH & GRH) & Contracted-Search `K_idx` Dual -/

/-- **Exact `ℚ`-Rational Farkas Dual Identities for Macro `θ* = 2/3` (Full Elliott-Halberstam):**
    Explicit nonnegative dual weights `(2/3, 2/3, 2/3, 1/3, 1/3, 1, 1)` on BOTH disjunctive
    interval-cover branches (`σ_q ≥ ξ` and `γ ≥ ξ`) of the varying-`q` smooth-BV macro LP. -/
theorem macro_theta_bv_dual_identities (δ β α ξ γ σ_q θ : ℚ) :
    (θ = 2 / 3 + (2 / 3 : ℚ) * (σ_q + δ - 1) + (2 / 3 : ℚ) * (ξ - σ_q)
        + (2 / 3 : ℚ) * (ξ - δ - α) + (1 / 3 : ℚ) * (α - ξ + β)
        + (1 / 3 : ℚ) * (α - β) + (θ - σ_q) + (σ_q - ξ)) ∧
    (θ = 2 / 3 + (2 / 3 : ℚ) * (σ_q + δ - 1) + (2 / 3 : ℚ) * (ξ - σ_q)
        + (2 / 3 : ℚ) * (ξ - δ - α) + (1 / 3 : ℚ) * (α - ξ + β)
        + (1 / 3 : ℚ) * (α - β) + (θ - γ) + (γ - ξ)) := by
  constructor <;> ring

/-- **Macro `θ* = 2/3` Conservation Law Under Full Elliott-Halberstam (`θ_BV = 1 - ε`):**
    Even assuming full Elliott-Halberstam (`ξ ≥ σ_q`), ANY rational 7-tuple `(δ, β, α, ξ, γ, σ_q, θ)`
    satisfying the varying-`q` macro constraints (`σ_q + δ ≥ 1`, `ξ ≥ σ_q`, `ξ ≥ δ + α`,
    `α ≥ ξ - β`, `α ≥ β`, `θ ≥ σ_q`, `θ ≥ γ`) together with the disjunctive full-interval
    cover `U · Q ≥ Y / 2` (`σ_q ≥ ξ ∨ γ ≥ ξ`) obeys `θ ≥ 2 / 3` SHARP (attained at
    `(1/3, 1/3, 1/3, 2/3, 2/3, 2/3, 2/3)`). -/
theorem macro_theta_two_thirds_dual_bv (δ β α ξ γ σ_q θ : ℚ)
    (hC2a : 1 ≤ σ_q + δ)
    (hC2b : 0 ≤ ξ - σ_q)
    (hC3 : 0 ≤ ξ - δ - α)
    (hC4 : 0 ≤ α - ξ + β)
    (hC5 : 0 ≤ α - β)
    (hTQ : 0 ≤ θ - σ_q)
    (hTU : 0 ≤ θ - γ)
    (hCov : 0 ≤ σ_q - ξ ∨ 0 ≤ γ - ξ) :
    2 / 3 ≤ θ := by
  rcases macro_theta_bv_dual_identities δ β α ξ γ σ_q θ with ⟨hid1, hid2⟩
  have hbase : 0 ≤ (2 / 3 : ℚ) * (σ_q + δ - 1) + (2 / 3 : ℚ) * (ξ - σ_q)
      + (2 / 3 : ℚ) * (ξ - δ - α) + (1 / 3 : ℚ) * (α - ξ + β) + (1 / 3 : ℚ) * (α - β) := by
    have h1 : 0 ≤ (2 / 3 : ℚ) * (σ_q + δ - 1) := by linarith
    have h2 : 0 ≤ (2 / 3 : ℚ) * (ξ - σ_q) := by linarith
    have h3 : 0 ≤ (2 / 3 : ℚ) * (ξ - δ - α) := by linarith
    have h4 : 0 ≤ (1 / 3 : ℚ) * (α - ξ + β) := by linarith
    have h5 : 0 ≤ (1 / 3 : ℚ) * (α - β) := by linarith
    linarith
  rcases hCov with hB1 | hB2
  · linarith
  · linarith

/-- **Exact `ℚ`-Rational Farkas Dual for Macro `θ* = 2/3` Under GRH / Any Fixed `σ_zero > 0`:**
    For EVERY fixed constant zero-free abscissa `σ_zero > 0` (including GRH `σ_zero = 1/2`
    and any hypothetical super-GRH `σ_zero > 0`), the shifted-contour length `U ≥ Y^{σ_zero}`
    enforces the leading `L`-exponent constraint `γ ≥ ξ`. With exact Farkas dual weights
    `(2/3, 2/3, 1/3, 1/3, 1, 1)`, any `(δ, β, α, ξ, γ, θ) ∈ ℚ⁶` obeying `ξ + δ ≥ 1`,
    `ξ ≥ δ + α`, `α ≥ ξ - β`, `α ≥ β`, `θ ≥ γ`, and `γ ≥ ξ` satisfies `θ ≥ 2 / 3` SHARP. -/
theorem macro_theta_two_thirds_dual_grh (δ β α ξ γ θ : ℚ)
    (hC2 : 1 ≤ ξ + δ)
    (hC3 : 0 ≤ ξ - δ - α)
    (hC4 : 0 ≤ α - ξ + β)
    (hC5 : 0 ≤ α - β)
    (hTU : 0 ≤ θ - γ)
    (hZero : 0 ≤ γ - ξ) :
    2 / 3 ≤ θ := by
  have hid : θ = 2 / 3 + (2 / 3 : ℚ) * (ξ + δ - 1) + (2 / 3 : ℚ) * (ξ - δ - α)
      + (1 / 3 : ℚ) * (α - ξ + β) + (1 / 3 : ℚ) * (α - β) + (θ - γ) + (γ - ξ) := by
    ring
  linarith

/-- **Contracted-Search `K_idx` Rational Farkas Dual Theorem (Shunia / Korb Resolution):**
    Let `σ_CN ∈ [0, 1/2]` be any counting-network contraction saving (`r_run ≥ r_X - σ_CN`).
    1. With uncontracted `K_idx` (`r_run + r_β ≥ 1`) and **free workspace**, the exact
       `ℚ`-rational Farkas dual `(1/3, 1/3, 1/3, 2/3, 1/3)` on `(C1, C3, C15*, CN, C16*)`
       yields `r_run ≥ 1 / 3 - (2 / 3) * σ_CN` (e.g., at `σ_CN = 1/6`, locked at `r_run ≥ 2/9`).
    2. With uncontracted `K_idx` (`r_run + r_β ≥ 1`) and **`L_N[1/3]` workspace** (`r_β ≤ 2/3`),
       the exact `ℚ`-rational Farkas dual `(1, 1)` locks `r_run ≥ 1 / 3` identically for ALL `σ_CN`. -/
theorem contracted_search_dual_kidx (r_d r_beta r_alpha r_X r_run σ_CN : ℚ)
    (hC1 : 0 ≤ r_X - r_d - r_alpha)
    (hC3 : 0 ≤ r_alpha - r_beta)
    (hC15 : 0 ≤ r_X + r_d)
    (hCN : -σ_CN ≤ r_run - r_X)
    (hKidx : 1 ≤ r_run + r_beta) :
    1 / 3 - (2 / 3 : ℚ) * σ_CN ≤ r_run ∧
    (r_beta ≤ 2 / 3 → 1 / 3 ≤ r_run) := by
  have hid_free : r_run = (1 / 3 - (2 / 3 : ℚ) * σ_CN)
      + (1 / 3 : ℚ) * (r_X - r_d - r_alpha)
      + (1 / 3 : ℚ) * (r_alpha - r_beta)
      + (1 / 3 : ℚ) * (r_X + r_d)
      + (2 / 3 : ℚ) * (r_run - r_X + σ_CN)
      + (1 / 3 : ℚ) * (r_run + r_beta - 1) := by
    ring
  refine ⟨by linarith, fun hSp => ?_⟩
  have hid_sp : r_run = 1 / 3 + (2 / 3 - r_beta) + (r_run + r_beta - 1) := by ring
  linarith

/-- **Primal Sharpness of `contracted_search_dual_kidx` for ALL `σ_CN ∈ [0, 1/2]`:**
    Both lower bounds (`1/3 - (2/3) * σ_CN` in free space and `1/3` in `L_N[1/3]` space)
    are attained simultaneously with `(C1, C2, C3, C11, C15*, CN, C16*)` for every `σ_CN ∈ [0, 1/2]`. -/
theorem contracted_search_kidx_sharp (σ_CN : ℚ) (h0 : 0 ≤ σ_CN) (h1 : σ_CN ≤ 1 / 2) :
    (let r_d : ℚ := -1 / 3 - (1 / 3) * σ_CN
     let r_beta : ℚ := 2 / 3 + (2 / 3) * σ_CN
     let r_alpha : ℚ := 2 / 3 + (2 / 3) * σ_CN
     let r_X : ℚ := 1 / 3 + (1 / 3) * σ_CN
     let r_run : ℚ := 1 / 3 - (2 / 3) * σ_CN
     0 ≤ r_X - r_d - r_alpha ∧ 1 ≤ r_alpha - r_X + r_beta ∧ 0 ≤ r_alpha - r_beta ∧
     0 ≤ r_beta - r_d ∧ 0 ≤ r_X + r_d ∧ -σ_CN ≤ r_run - r_X ∧ 1 ≤ r_run + r_beta ∧
     0 ≤ r_run) ∧
    (let r_d : ℚ := -1 / 3
     let r_beta : ℚ := 2 / 3
     let r_alpha : ℚ := 2 / 3
     let r_X : ℚ := 1 / 3
     let r_run : ℚ := 1 / 3
     0 ≤ r_X - r_d - r_alpha ∧ 1 ≤ r_alpha - r_X + r_beta ∧ 0 ≤ r_alpha - r_beta ∧
     0 ≤ r_beta - r_d ∧ 0 ≤ r_X + r_d ∧ -σ_CN ≤ r_run - r_X ∧ 1 ≤ r_run + r_beta ∧
     r_beta ≤ 2 / 3 ∧ r_alpha ≤ 2 / 3) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith

end Paper4Det
