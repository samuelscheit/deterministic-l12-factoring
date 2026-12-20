/-
  Paper4Det/ElementarySmoothShells.lean
  ====================================================================
  Pillar 4 of Paper #4:
  Combinatorial Stars-and-Bars / Prime-Shell Inequality Core & Exact
  AM-GM / Hyperbolic Saddle-Point Optimal Constant Theorems over `ℝ`.

    1. **Exact Stars-and-Bars Cardinality & Binomial Lower Bound:**
       - `card_weakCompositions`: exact count `Nat.choose (N + k - 1) (k - 1)` of
         weak `k`-compositions of `N` (`∑ i : Fin k, a i = N`).
       - `choose_lower_bound_pow`: for `1 ≤ k ≤ R`,
           `((R - k + 1 : ℝ) ^ (k - 1)) / ((k - 1).factorial : ℝ) ≤ Nat.choose (R - 1) (k - 1)`.
       - `bonferroni_shell_tail_le_exp`: exact Bonferroni prime-shell tail bound
           `((Nat.choose (R - T - 1) (k - 1) : ℝ) / (Nat.choose (R - 1) (k - 1) : ℝ))
              ≤ Real.exp (-((k - 1 : ℕ) : ℝ) * (T : ℝ) / (R : ℝ))`
         for all `1 ≤ k`, `T + k ≤ R`!
    2. **Universal Hyperbolic Saddle-Point Optimization Lemma (`saddle_opt_general`):**
       For `A > 0`, `B > 0`, `x > 0`:
         `max (A / x) (B * x) ≥ Real.sqrt (A * B)`,
         with equality iff `x = Real.sqrt (A / B)`.
    3. **Headline Paper #4 Saddle-Point Theorems:**
       - `tier4A_I_saddle_opt`:
           `∀ c_u > 0, max (1 / (4 * c_u)) (2 * c_u) ≥ 1 / Real.sqrt 2`,
           with equality uniquely at `c_u = 1 / (2 * Real.sqrt 2)`.
       - `tier4A_BHM_saddle_opt`:
           `∀ c_u > 0, max (1 / (4 * c_u)) ((2 - 4 / 1889 : ℝ) * c_u) ≥ Real.sqrt (1887 / 3778)`,
           with equality uniquely at `c_u = Real.sqrt (1889 / 15096)` and
           `Real.sqrt (1887 / 3778) < 1 / Real.sqrt 2`.
       - `alpha_half_conservation_opt`:
           `∀ Y > 1, max (Real.log Y) (((β * c_X / 2) * L ^ β * L_2) / Real.log Y)
              ≥ Real.sqrt ((β * c_X / 2) * L ^ β * L_2)`,
           with equality uniquely at `Real.log Y = Real.sqrt ((β * c_X / 2) * L ^ β * L_2)`.
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace Paper4Det

/-! ### 1. Exact Stars-and-Bars Cardinality, Binomial Lower Bound & Bonferroni Shell Tail -/

/-- The finite set of weak `k`-compositions of `N`: vectors `a : Fin k → ℕ` with `∑ i, a i = N`. -/
def weakCompositions (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.range (N + 1)).filter fun a => ∑ i, a i = N

/-- Helper: every weak composition has all coordinates `≤ N`. -/
theorem mem_weakCompositions {k N : ℕ} {a : Fin k → ℕ} :
    a ∈ weakCompositions k N ↔ ∑ i, a i = N := by
  simp only [weakCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : a i ≤ ∑ j : Fin k, a j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem hockey_stick_choose (k' : ℕ) :
    ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), Nat.choose (m + k') k' =
      Nat.choose (N + k' + 1) (k' + 1) := by
  intro N
  induction N with
  | zero => simp
  | succ n ihn =>
    rw [Finset.sum_range_succ, ihn, show n + 1 + k' = n + k' + 1 by omega,
        add_comm, ← Nat.choose_succ_succ]

/-- **Exact Stars-and-Bars Composition Count:**
    For every `k ≥ 1` and `N : ℕ`, the number of tuples `a : Fin k → ℕ` with `∑ i, a i = N`
    equals `Nat.choose (N + k - 1) (k - 1)`. -/
theorem card_weakCompositions :
    ∀ (k N : ℕ), 1 ≤ k → (weakCompositions k N).card = Nat.choose (N + k - 1) (k - 1) := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro N _
    cases k with
    | zero =>
      have huniq : weakCompositions 1 N = {fun _ : Fin 1 => N} := by
        ext a
        simp only [mem_weakCompositions, Finset.mem_singleton, Fin.sum_univ_one]
        constructor
        · intro h; ext i; fin_cases i; exact h
        · intro h; subst h; rfl
      rw [huniq, Finset.card_singleton]
      simp
    | succ k' =>
      have hcard_eq :
          (weakCompositions (k' + 2) N).card =
            ∑ m ∈ Finset.range (N + 1), (weakCompositions (k' + 1) m).card := by
        have hbij :
            (weakCompositions (k' + 2) N).card =
              ((Finset.range (N + 1)).sigma fun m => weakCompositions (k' + 1) m).card := by
          refine Finset.card_bij
            (fun a _ => ⟨∑ i : Fin (k' + 1), a (Fin.castSucc i), fun i => a (Fin.castSucc i)⟩)
            ?_ ?_ ?_
          · intro a ha
            rw [mem_weakCompositions] at ha
            rw [Finset.mem_sigma, Finset.mem_range, mem_weakCompositions]
            dsimp only
            refine ⟨?_, rfl⟩
            rw [Fin.sum_univ_castSucc] at ha
            omega
          · intro a₁ ha₁ a₂ ha₂ heq
            rw [mem_weakCompositions] at ha₁ ha₂
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
            rcases heq with ⟨_, hpre⟩
            ext i
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.sum_univ_castSucc] at ha₁ ha₂
              have hsum_eq : ∑ j : Fin (k' + 1), a₁ j.castSucc =
                  ∑ j : Fin (k' + 1), a₂ j.castSucc :=
                Finset.sum_congr rfl fun j _ => congrFun hpre j
              omega
            · intro j; exact congrFun hpre j
          · intro ⟨m, b⟩ hmb
            rw [Finset.mem_sigma, Finset.mem_range, mem_weakCompositions] at hmb
            dsimp only at hmb
            refine ⟨Fin.snoc b (N - m), ?_, ?_⟩
            · rw [mem_weakCompositions, Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, hmb.2]
              omega
            · simp only [Fin.snoc_castSucc, hmb.2]
        rw [hbij, Finset.card_sigma]
      rw [hcard_eq]
      have hsum :
          ∑ m ∈ Finset.range (N + 1), (weakCompositions (k' + 1) m).card =
            ∑ m ∈ Finset.range (N + 1), Nat.choose (m + k') k' := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have := ih m (by omega)
        simpa [Nat.add_sub_cancel] using this
      rw [hsum, hockey_stick_choose k' N]
      have h1 : N + (k' + 2) - 1 = N + k' + 1 := by omega
      have h2 : k' + 2 - 1 = k' + 1 := by omega
      rw [h1, h2]

private theorem pow_le_descFactorial (N : ℕ) :
    ∀ m : ℕ, m ≤ N → (N - m + 1) ^ m ≤ N.descFactorial m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m' ih =>
    intro hm
    rw [Nat.descFactorial_succ, pow_succ]
    have hm' : m' ≤ N := by omega
    have hstep1 : (N - (m' + 1) + 1) ^ m' ≤ (N - m' + 1) ^ m' :=
      Nat.pow_le_pow_left (by omega) m'
    have hstep2 : (N - m' + 1) ^ m' ≤ N.descFactorial m' := ih hm'
    have hstep3 : N - (m' + 1) + 1 ≤ N - m' := by omega
    calc
      (N - (m' + 1) + 1) ^ m' * (N - (m' + 1) + 1)
        ≤ N.descFactorial m' * (N - m') := Nat.mul_le_mul (le_trans hstep1 hstep2) hstep3
      _ = (N - m') * N.descFactorial m' := Nat.mul_comm _ _

/-- **Exact Stars-and-Bars Binomial Lower Bound:**
    For `1 ≤ k ≤ R`, `((R - k + 1) ^ (k - 1) : ℕ) ≤ Nat.choose (R - 1) (k - 1) * (k - 1)!`,
    hence `((R - k + 1 : ℝ) ^ (k - 1)) / ((k - 1).factorial : ℝ) ≤ Nat.choose (R - 1) (k - 1)`. -/
theorem choose_mul_factorial_ge_pow {R k : ℕ} (hk : 1 ≤ k) (hkR : k ≤ R) :
    (R - k + 1) ^ (k - 1) ≤ Nat.choose (R - 1) (k - 1) * (k - 1).factorial := by
  rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hbase : R - k + 1 = (R - 1) - (k - 1) + 1 := by omega
  rw [hbase]
  exact pow_le_descFactorial (R - 1) (k - 1) (by omega)

theorem choose_real_lower_bound {R k : ℕ} (hk : 1 ≤ k) (hkR : k ≤ R) :
    ((R - k + 1 : ℝ) ^ (k - 1)) / ((k - 1).factorial : ℝ) ≤
      (Nat.choose (R - 1) (k - 1) : ℝ) := by
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hfac_pos]
  have hnat := choose_mul_factorial_ge_pow hk hkR
  have hcast : (((R - k + 1) ^ (k - 1) : ℕ) : ℝ) ≤
      ((Nat.choose (R - 1) (k - 1) * (k - 1).factorial : ℕ) : ℝ) := by exact_mod_cast hnat
  have hsub : ((R - k + 1 : ℕ) : ℝ) = (R : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkR, Nat.cast_one]
  simpa [Nat.cast_pow, Nat.cast_mul, hsub] using hcast

/-- Helper: descending factorial product bound `descFactorial (N - T) m * (N + 1)^m ≤ descFactorial N m * (N + 1 - T)^m`
    (equivalently, each factor `(N - T - j)/(N - j) ≤ (N + 1 - T)/(N + 1)`). -/
theorem descFactorial_bonferroni_nat (N T m : ℕ) (hTm : T + m ≤ N + 1) :
    (N - T).descFactorial m * (N + 1) ^ m ≤ N.descFactorial m * (N + 1 - T) ^ m := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hfactor : (N - T - m') * (N + 1) ≤ (N - m') * (N + 1 - T) := by
      -- Cross-expand in `ℤ` for clean `nlinarith`
      zify [show m' ≤ N - T by omega, show T ≤ N by omega,
            show m' ≤ N by omega, show T ≤ N + 1 by omega]
      nlinarith
    have hprev := ih (by omega)
    calc
      (N - T - m') * (N - T).descFactorial m' * ((N + 1) ^ m' * (N + 1))
        = ((N - T - m') * (N + 1)) * ((N - T).descFactorial m' * (N + 1) ^ m') := by ring
      _ ≤ ((N - m') * (N + 1 - T)) * (N.descFactorial m' * (N + 1 - T) ^ m') :=
          Nat.mul_le_mul hfactor hprev
      _ = (N - m') * N.descFactorial m' * ((N + 1 - T) ^ m' * (N + 1 - T)) := by ring

/-- **Exact Bonferroni Prime-Shell Tail Bound:**
    For every `1 ≤ k` and `T + k ≤ R`, the ratio of bad compositions (`max t_i > T`)
    to total compositions satisfies:
      `C(R - T - 1, k - 1) / C(R - 1, k - 1) ≤ ((R - T) / R)^(k - 1) ≤ exp(-(k - 1) * T / R)`. -/
theorem bonferroni_shell_tail_le_exp {R k T : ℕ} (hk : 1 ≤ k) (hTkR : T + k ≤ R) :
    (Nat.choose (R - T - 1) (k - 1) : ℝ) / (Nat.choose (R - 1) (k - 1) : ℝ) ≤
      Real.exp (-((k - 1 : ℕ) : ℝ) * (T : ℝ) / (R : ℝ)) := by
  have hR_nat : 0 < R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_nat
  have hchoose_pos : 0 < Nat.choose (R - 1) (k - 1) := Nat.choose_pos (by omega)
  have hchoose_R_pos : (0 : ℝ) < (Nat.choose (R - 1) (k - 1) : ℝ) := by exact_mod_cast hchoose_pos
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
  -- Step 1: Ratio `≤ ((R - T) / R)^(k - 1)` from `descFactorial_bonferroni_nat`
  have hnat := descFactorial_bonferroni_nat (R - 1) T (k - 1) (by omega)
  have hR1 : R - 1 + 1 = R := by omega
  have hRT1 : R - 1 - T = R - T - 1 := by omega
  rw [hR1, hRT1] at hnat
  have hnat_choose :
      (k - 1).factorial * Nat.choose (R - T - 1) (k - 1) * R ^ (k - 1) ≤
        (k - 1).factorial * Nat.choose (R - 1) (k - 1) * (R - T) ^ (k - 1) := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose] using hnat
  have hreal_choose :
      (Nat.choose (R - T - 1) (k - 1) : ℝ) * (R : ℝ) ^ (k - 1) ≤
        ((R - T : ℕ) : ℝ) ^ (k - 1) * (Nat.choose (R - 1) (k - 1) : ℝ) := by
    have hc : (((k - 1).factorial * Nat.choose (R - T - 1) (k - 1) * R ^ (k - 1) : ℕ) : ℝ) ≤
        (((k - 1).factorial * Nat.choose (R - 1) (k - 1) * (R - T) ^ (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat_choose
    push_cast at hc
    nlinarith
  have hstep1 :
      (Nat.choose (R - T - 1) (k - 1) : ℝ) / (Nat.choose (R - 1) (k - 1) : ℝ) ≤
        (((R - T : ℕ) : ℝ) / (R : ℝ)) ^ (k - 1) := by
    rw [div_pow, div_le_div_iff₀ hchoose_R_pos (by positivity)]
    exact hreal_choose
  -- Step 2: `((R - T) / R)^(k - 1) = (1 - T / R)^(k - 1) ≤ exp(-(k - 1) * T / R)`
  have hbase : ((R - T : ℕ) : ℝ) / (R : ℝ) = 1 - (T : ℝ) / (R : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    field_simp [hR_pos.ne']
  have hbase_nonneg : 0 ≤ 1 - (T : ℝ) / (R : ℝ) := by
    rw [← hbase]; positivity
  have hexp1 : 1 - (T : ℝ) / (R : ℝ) ≤ Real.exp (-(T : ℝ) / (R : ℝ)) := by
    have h1 := Real.add_one_le_exp (-(T : ℝ) / (R : ℝ))
    have h2 : -(T : ℝ) / (R : ℝ) + 1 = 1 - (T : ℝ) / (R : ℝ) := by ring
    linarith
  have hstep2 :
      (1 - (T : ℝ) / (R : ℝ)) ^ (k - 1) ≤
        Real.exp (-((k - 1 : ℕ) : ℝ) * (T : ℝ) / (R : ℝ)) := by
    calc
      (1 - (T : ℝ) / (R : ℝ)) ^ (k - 1)
        ≤ (Real.exp (-(T : ℝ) / (R : ℝ))) ^ (k - 1) :=
          pow_le_pow_left₀ hbase_nonneg hexp1 (k - 1)
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * (-(T : ℝ) / (R : ℝ))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (-((k - 1 : ℕ) : ℝ) * (T : ℝ) / (R : ℝ)) := by congr 1; ring
  rw [hbase] at hstep1
  exact le_trans hstep1 hstep2

/-! ### 2. Universal Hyperbolic Saddle-Point / AM-GM Optimization Engine -/

/-- **Universal Hyperbolic Saddle-Point Theorem:**
    For any `A > 0`, `B > 0`, and `x > 0`:
      1. `Real.sqrt (A * B) ≤ max (A / x) (B * x)`,
      2. `max (A / x) (B * x) = Real.sqrt (A * B) ↔ x = Real.sqrt (A / B)`. -/
theorem saddle_opt_general {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    Real.sqrt (A * B) ≤ max (A / x) (B * x) ∧
    (max (A / x) (B * x) = Real.sqrt (A * B) ↔ x = Real.sqrt (A / B)) := by
  have hm_nonneg : 0 ≤ max (A / x) (B * x) := le_trans (by positivity) (le_max_left _ _)
  have hAB_le : A * B ≤ (max (A / x) (B * x)) ^ 2 := by
    have h1 : A / x ≤ max (A / x) (B * x) := le_max_left _ _
    have h2 : B * x ≤ max (A / x) (B * x) := le_max_right _ _
    have hprod : (A / x) * (B * x) ≤ max (A / x) (B * x) * max (A / x) (B * x) :=
      mul_le_mul h1 h2 (by positivity) hm_nonneg
    have hsimp : (A / x) * (B * x) = A * B := by field_simp [hx.ne']
    rw [hsimp, ← sq] at hprod
    exact hprod
  have hlb : Real.sqrt (A * B) ≤ max (A / x) (B * x) := by
    calc
      Real.sqrt (A * B) ≤ Real.sqrt ((max (A / x) (B * x)) ^ 2) := Real.sqrt_le_sqrt hAB_le
      _ = max (A / x) (B * x) := Real.sqrt_sq hm_nonneg
  refine ⟨hlb, ?_⟩
  constructor
  · intro heq
    have h1 : A / x ≤ Real.sqrt (A * B) := heq ▸ le_max_left _ _
    have h2 : B * x ≤ Real.sqrt (A * B) := heq ▸ le_max_right _ _
    have hsqAB_pos : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA hB)
    have hsq_eq1 : A / Real.sqrt (A * B) = Real.sqrt (A / B) := by
      rw [Real.sqrt_mul hA.le, Real.sqrt_div hA.le]
      have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
      have hsqA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      have hsqB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
      field_simp [hsqA_ne, hsqB_ne]
      linarith
    have hsq_eq2 : Real.sqrt (A * B) / B = Real.sqrt (A / B) := by
      rw [Real.sqrt_mul hA.le, Real.sqrt_div hA.le]
      have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB.le
      have hsqB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
      field_simp [hsqB_ne]
      linarith
    have hx_ge : Real.sqrt (A / B) ≤ x := by
      rw [← hsq_eq1, div_le_iff₀ hsqAB_pos]
      have := (div_le_iff₀ hx).mp h1
      linarith
    have hx_le : x ≤ Real.sqrt (A / B) := by
      rw [← hsq_eq2, le_div_iff₀ hB]
      linarith
    exact le_antisymm hx_le hx_ge
  · intro hx_eq
    subst hx_eq
    have hsqB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    have hsqA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hL : A / Real.sqrt (A / B) = Real.sqrt (A * B) := by
      rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
      have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
      field_simp [hsqA_ne, hsqB_ne]
      linarith
    have hR : B * Real.sqrt (A / B) = Real.sqrt (A * B) := by
      rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
      have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB.le
      field_simp [hsqB_ne]
      linarith
    rw [hL, hR, max_self]

/-! ### 3. Audited Theorem 4A & Mission 2 Saddle-Point Optimality Theorems -/

/-- **Theorem 4A-I Optimal Constant (`C*_elem = 1 / √2 = 0.70710678...`):**
    For all `c_u > 0`, `max (1 / (4 * c_u)) (2 * c_u) ≥ 1 / √2`, with equality
    uniquely at `c_u = 1 / (2 * √2)`. -/
theorem tier4A_I_saddle_opt {c_u : ℝ} (hc : 0 < c_u) :
    1 / Real.sqrt 2 ≤ max (1 / (4 * c_u)) (2 * c_u) ∧
    (max (1 / (4 * c_u)) (2 * c_u) = 1 / Real.sqrt 2 ↔ c_u = 1 / (2 * Real.sqrt 2)) := by
  have hgen := saddle_opt_general (A := (1 / 4 : ℝ)) (B := (2 : ℝ)) (x := c_u)
    (by norm_num) (by norm_num) hc
  have h1 : (1 / 4 : ℝ) / c_u = 1 / (4 * c_u) := by ring
  have h2 : Real.sqrt ((1 / 4 : ℝ) * 2) = 1 / Real.sqrt 2 := by
    rw [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h3 : Real.sqrt ((1 / 4 : ℝ) / 2) = 1 / (2 * Real.sqrt 2) := by
    rw [show (1 / 4 : ℝ) / 2 = 1 / (4 * 2) by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_one, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by norm_num]
  simpa only [h1, h2, h3] using hgen

/-- **Theorem 4A-II Effective BHM (2007 Ann. Sci. ÉNS, level-aspect `η = 1/4 - 1/1889`)
    Optimal Constant (`C*_BHM = √(1887 / 3778) = 0.70673235... < 1 / √2`):**
    For all `c_u > 0`, `max (1 / (4 * c_u)) ((2 - 4 / 1889) * c_u) ≥ √(1887 / 3778)`,
    with equality uniquely at `c_u = √(1889 / 15096)`, strictly improving `1 / √2`! -/
theorem tier4A_BHM_saddle_opt {c_u : ℝ} (hc : 0 < c_u) :
    Real.sqrt (1887 / 3778 : ℝ) ≤ max (1 / (4 * c_u)) ((2 - 4 / 1889 : ℝ) * c_u) ∧
    (max (1 / (4 * c_u)) ((2 - 4 / 1889 : ℝ) * c_u) = Real.sqrt (1887 / 3778 : ℝ) ↔
      c_u = Real.sqrt (1889 / 15096 : ℝ)) ∧
    Real.sqrt (1887 / 3778 : ℝ) < 1 / Real.sqrt 2 := by
  have hgen := saddle_opt_general (A := (1 / 4 : ℝ)) (B := (2 - 4 / 1889 : ℝ)) (x := c_u)
    (by norm_num) (by norm_num) hc
  have h1 : (1 / 4 : ℝ) / c_u = 1 / (4 * c_u) := by ring
  have h2 : (1 / 4 : ℝ) * (2 - 4 / 1889 : ℝ) = (1887 / 3778 : ℝ) := by norm_num
  have h3 : (1 / 4 : ℝ) / (2 - 4 / 1889 : ℝ) = (1889 / 15096 : ℝ) := by norm_num
  have hlt : Real.sqrt (1887 / 3778 : ℝ) < 1 / Real.sqrt 2 := by
    rw [show (1 : ℝ) / Real.sqrt 2 = Real.sqrt (1 / 2 : ℝ) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [h1, h2, h3] at hgen
  exact ⟨hgen.1, hgen.2, hlt⟩

/-- **Mission 2 Universal `α = β / 2` Conservation Saddle-Point Theorem:**
    For any `β > 0`, `c_X > 0`, `L > 0`, `L_2 > 0`, and smoothness cutoff `Y > 1`:
      `max (ln Y) (((β * c_X / 2) * L^β * L_2) / ln Y) ≥ √((β * c_X / 2) * L^β * L_2)`,
    with equality uniquely at `ln Y = √((β * c_X / 2) * L^β * L_2)`! -/
theorem alpha_half_conservation_opt {β c_X L L_2 Y : ℝ}
    (hβ : 0 < β) (hcX : 0 < c_X) (hL : 0 < L) (hL2 : 0 < L_2) (hY : 1 < Y) :
    Real.sqrt ((β * c_X / 2) * L ^ β * L_2) ≤
      max (Real.log Y) (((β * c_X / 2) * L ^ β * L_2) / Real.log Y) ∧
    (max (Real.log Y) (((β * c_X / 2) * L ^ β * L_2) / Real.log Y) =
        Real.sqrt ((β * c_X / 2) * L ^ β * L_2) ↔
      Real.log Y = Real.sqrt ((β * c_X / 2) * L ^ β * L_2)) := by
  have hA : 0 < (β * c_X / 2) * L ^ β * L_2 := by
    have hpow : 0 < L ^ β := Real.rpow_pos_of_pos hL β
    positivity
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hgen := saddle_opt_general (A := (β * c_X / 2) * L ^ β * L_2) (B := (1 : ℝ))
    (x := Real.log Y) hA one_pos hlogY
  simpa only [mul_one, div_one, one_mul, max_comm] using hgen

end Paper4Det
