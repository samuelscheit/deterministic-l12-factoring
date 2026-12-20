/-
  AlmostAllL12/PublishedInputs.lean
  ========================================
  Exact formalization of the external published theorems cited in Section 2
  of the paper (zero custom `axiom` declarations — packaged strictly as fields
  of `PublishedInputs`):

    1. Hildebrand–Tenenbaum (1986, 1993) & de la Bretèche–Tenenbaum (2005): smooth-number
       saddle-point, density, and divisibility shift (`prop:ht`).
    2. Drappeau (2015, Prop 2.2) & Harper (2012, §3.3): effective major-arc decomposition
       and exceptional-character bound (`thm:harper2012`).
    3. Harper (2016) / Drappeau (2015): effective Major Arc Estimates 1 & 2 (`thm:harper-major`).
    4. Harper (2016, Thm 2): L^p restriction for smooth numbers (`thm:harper-L3`).
    5. Margulis (1973) / Gabber–Galil (1981) / Jimbo–Maruoka (1987): explicit 8-regular MGG expander spectral gap (`eq:mgg-gap`).
    6. Gauss Genus Theory & Rédei–Reichardt (1934): Cl(-kN) 4-rank criterion (`prop:redei`).
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.ZMod.Basic
import AlmostAllL12.Basic
import AlmostAllL12.ClassGroupBridge

open scoped BigOperators

namespace AlmostAllL12

/-- **1. Hildebrand–Tenenbaum (1986, 1993) & de la Bretèche–Tenenbaum (2005) (`prop:ht`):**
    Effective smooth-number saddle-point `α(x, y)` (eqs. (2.1)–(2.2)), divisibility shift
    and asymptotic local scaling (eqs. (2.4)–(2.5)), short-interval stability, and
    prime-weight total sum `W_tot` (at `x = k X / 2`, `1 ≤ k ≤ (ln X)²`). -/
structure HildebrandTenenbaumInput where
  /-- Saddle point `α(x, y) > 0` (lying strictly in `(0, 1)` whenever `x ≥ 8` and `2 ≤ y ≤ x`). -/
  saddleAlpha : ℝ → ℝ → ℝ
  hsaddle_bounds : ∀ x y : ℝ, 2 ≤ y → y ≤ x →
    0 < saddleAlpha x y ∧ (8 ≤ x → saddleAlpha x y < 1)
  /-- Exact saddle-point equation (eq. (2.1)): `∑_{p ≤ y} (ln p)/(p^α - 1) = ln x`. -/
  hsaddle_eq : ∀ x y : ℝ, 2 ≤ y → y ≤ x →
    ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) ^ (saddleAlpha x y) - 1) = Real.log x
  /-- Saddle-point approximation (eq. (2.2)):
      `α(x, y) = 1 - ln(u ln(u + 1)) / ln y + O(1 / ln y)`. -/
  C_alpha : ℝ
  hC_alpha_pos : 0 < C_alpha
  hsaddle_approx : ∀ x y : ℝ, 100 ≤ x → (Real.log x) ^ 2 ≤ y → y ≤ x →
    let u := Real.log x / Real.log y
    |saddleAlpha x y - (1 - Real.log (u * Real.log (u + 1)) / Real.log y)| ≤
      C_alpha / Real.log y
  /-- Divisibility shift `Ψ(x/d, y) ≤ C_shift · d^(-α(x, y)) · Ψ(x, y)` for `y`-smooth `d ≤ √x`. -/
  C_shift : ℝ
  hC_shift_pos : 0 < C_shift
  hshift : ∀ x y : ℝ, ∀ d : ℕ, 2 ≤ y → y ≤ x → 1 ≤ d → (d : ℝ) ≤ Real.sqrt x →
    d ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) →
    (smoothPsi (x / (d : ℝ)) y : ℝ) ≤
      C_shift * (d : ℝ) ^ (-saddleAlpha x y) * (smoothPsi x y : ℝ)
  /-- Asymptotic local scaling (`eq:ht-shift-asymp`) for `y = B(X)`, `x = k X / 2`, `d ≤ B^12`. -/
  C_shift_asymp : ℝ
  hC_shift_asymp_pos : 0 < C_shift_asymp
  hshift_asymp : ∀ X : ℝ, ∀ k d : ℕ,
    100 ≤ X → 1 ≤ k → (k : ℝ) ≤ (Real.log X) ^ 2 →
    let B := smoothnessBound X
    let x := (k : ℝ) * X / 2
    let u := Real.log x / Real.log (B : ℝ)
    1 ≤ d → (d : ℝ) ≤ (B : ℝ) ^ 12 → d ∈ Nat.smoothNumbers (B + 1) →
    |(smoothPsi (x / (d : ℝ)) (B : ℝ) : ℝ) -
        (d : ℝ) ^ (-saddleAlpha x (B : ℝ)) * (smoothPsi x (B : ℝ) : ℝ)| ≤
      C_shift_asymp * (d : ℝ) ^ (-saddleAlpha x (B : ℝ)) * (smoothPsi x (B : ℝ) : ℝ) *
        (Real.log (d : ℝ) / Real.log x + Real.log (u + 1) / Real.log (B : ℝ))
  /-- Short-interval stability (`eq:ht-short`) for `y = B(X)`, `x = k X / 2`,
      `x (ln x)^(-6) ≤ h ≤ x`. -/
  C_short : ℝ
  hC_short_pos : 0 < C_short
  hshort : ∀ X h : ℝ, ∀ k : ℕ,
    100 ≤ X → 1 ≤ k → (k : ℝ) ≤ (Real.log X) ^ 2 →
    let B := smoothnessBound X
    let x := (k : ℝ) * X / 2
    let u := Real.log x / Real.log (B : ℝ)
    x * (Real.log x) ^ (-6 : ℝ) ≤ h → h ≤ x →
    |((smoothPsi (x + h) (B : ℝ) : ℝ) - (smoothPsi x (B : ℝ) : ℝ)) -
        h * smoothDensity x (B : ℝ)| ≤
      C_short * h * smoothDensity x (B : ℝ) *
        (Real.log (u + 1) / Real.log (B : ℝ) + h / x)
  /-- Prime-weight total sum `∑_{p ≤ B} w_p(α(k X / 2, B)) ≤ C_W · √(ln X / ln ln X)`. -/
  C_W : ℝ
  hC_W_pos : 0 < C_W
  hW_sum : ∀ X : ℝ, ∀ k : ℕ, 100 ≤ X → 1 ≤ k → (k : ℝ) ≤ (Real.log X) ^ 2 →
    let B := smoothnessBound X
    let α := saddleAlpha ((k : ℝ) * X / 2) (B : ℝ)
    ∑ p ∈ (Finset.Icc 2 B).filter Nat.Prime, primeWeight α p ≤
      C_W * Real.sqrt (Real.log X / Real.log (Real.log X))

/-- **2. Drappeau (2015, Prop 2.2) & Harper (2012, §3.3) (`thm:harper2012`):**
    Effective major-arc decomposition (`eq:drappeau-prop22`) isolating at most one
    Landau–Page exceptional modulus `r_bad ≤ min(y^{c₀}, exp(c₀ √(ln x)))`, together with
    the effective exceptional-character bound (`eq:harper2012`) on
    `(ln x)^K ≤ y ≤ x^{1/(ln ln x)^2}`. -/
structure DrappeauHarperMajorDecompInput where
  x₀ : ℝ
  K : ℝ
  c₀ : ℝ
  η : ℝ
  C_dh : ℝ
  hx₀_ge : 100 ≤ x₀
  hK_pos : 0 < K
  hc₀_pos : 0 < c₀
  hη_pos : 0 < η
  hC_pos : 0 < C_dh
  /-- At most one Landau–Page exceptional modulus `r_bad ≤ Q` at scale `(x, y)`. -/
  r_bad : ℝ → ℝ → Option ℕ
  /-- Secondary exceptional-character major-arc term `ν_Q(q) χ_bad(a) W(x, y; q, β)`. -/
  W_exc : ℝ → ℝ → ℕ → ℕ → ℝ → ℂ
  hr_bad_bound : ∀ x y : ℝ, ∀ r : ℕ,
    x₀ ≤ x → (Real.log x) ^ K ≤ y → y ≤ x → r_bad x y = some r →
    2 ≤ r ∧ (r : ℝ) ≤ min (y ^ c₀) (Real.exp (c₀ * Real.sqrt (Real.log x)))
  hW_exc_support : ∀ x y : ℝ, ∀ q a : ℕ, ∀ β : ℝ,
    (r_bad x y = none ∨ ∃ r : ℕ, r_bad x y = some r ∧ ¬ (r ∣ q)) →
    W_exc x y q a β = 0
  /-- Theorem 2.2(i) (`eq:drappeau-prop22`): Drappeau (2015, Proposition 2.2) major-arc
      decomposition with effective implied constant `C_dh`. -/
  hmajor_decomp : ∀ x y : ℝ, ∀ q a : ℕ, ∀ β : ℝ,
    x₀ ≤ x → (Real.log x) ^ K ≤ y → y ≤ x →
    1 ≤ q → (q : ℝ) ≤ y ^ c₀ → Nat.Coprime a q →
    ‖smoothExpSum x y (fun _ => 1) ((a : ℝ) / (q : ℝ) + β) -
        (harperV x y q β + W_exc x y q a β)‖ ≤
      C_dh * (smoothPsi x y : ℝ) * (1 + |β * x|) *
        (y ^ (-c₀) + Real.exp (-c₀ * Real.sqrt (Real.log x)))
  /-- Theorem 2.2(ii) (`eq:harper2012`): Harper (2012, §3.3) effective exceptional-character
      bound for any real character `χ` mod `m ≤ x` induced by a non-principal real character
      `χ₀` of modulus `r ≤ y^η` (`r ∣ m`). -/
  hexceptional_char : ∀ x y : ℝ, ∀ r m : ℕ, ∀ χ₀ : ℕ → ℤ,
    x₀ ≤ x → (Real.log x) ^ K ≤ y → y ≤ x ^ (1 / (Real.log (Real.log x)) ^ 2) →
    2 ≤ r → (r : ℝ) ≤ y ^ η → r ∣ m → 1 ≤ m → (m : ℝ) ≤ x →
    χ₀ 1 = 1 →
    (∀ a b : ℕ, χ₀ (a * b) = χ₀ a * χ₀ b) →
    (∀ a b : ℕ, a % r = b % r → χ₀ a = χ₀ b) →
    (∀ a : ℕ, Nat.Coprime a r → χ₀ a = 1 ∨ χ₀ a = -1) →
    (∀ a : ℕ, ¬ Nat.Coprime a r → χ₀ a = 0) →
    (∃ a : ℕ, Nat.Coprime a r ∧ χ₀ a = -1) →
    let u := Real.log x / Real.log y
    ‖∑ n ∈ smoothSetUpTo x y, (if Nat.Coprime n m then (χ₀ n : ℂ) else 0)‖ ≤
      C_dh * (smoothPsi x y : ℝ) * (Real.log x) ^ 2 *
        (Real.exp (-c₀ * u / (Real.log (u + 1)) ^ 2) + y ^ (-c₀))

/-- **3. Harper (2016) / Drappeau (2015) (`thm:harper-major`):**
    Effective Major Arc Estimates 1 & 2 (`eq:harper-major1` and `eq:harper-major2`)
    for smooth exponential sums. -/
structure HarperMajorArcInput (saddleAlpha : ℝ → ℝ → ℝ) where
  c₁ : ℝ
  c₂ : ℝ
  C_maj : ℝ
  hc₁_pos : 0 < c₁
  hc₂_pos : 0 < c₂
  hC_pos : 0 < C_maj
  hmajor1 : ∀ x y : ℝ, ∀ q a : ℕ, ∀ β : ℝ,
    100 ≤ x → (Real.log x) ^ c₁ ≤ y → y ≤ x ^ (1 / (Real.log (Real.log x)) ^ 2) →
    1 ≤ q → (q : ℝ) ≤ y ^ c₂ → Nat.Coprime a q →
    let u := Real.log x / Real.log y
    ‖smoothExpSum x y (fun _ => 1) ((a : ℝ) / (q : ℝ) + β) - harperV x y q β‖ ≤
      C_maj * (smoothPsi x y : ℝ) * (1 + |β * x|) * (Real.log x) ^ 3 *
        (y ^ (-c₂) + Real.exp (-c₂ * u / (Real.log (u + 1)) ^ 2))
  hmajor2 : ∀ x y : ℝ, ∀ q : ℕ, ∀ β : ℝ,
    100 ≤ x → (Real.log x) ^ c₁ ≤ y → y ≤ x ^ (1 / (Real.log (Real.log x)) ^ 2) →
    1 ≤ q → (q : ℝ) ≤ y ^ (1 / 4 : ℝ) →
    |β| ≤ min (y ^ c₂ / x) (Real.exp (c₂ * (Real.log x) ^ (1 / 4 : ℝ)) / x) →
    let u := Real.log x / Real.log y
    let α := saddleAlpha x y
    ‖harperV x y q β - (((smoothPsi x y : ℝ) / x : ℝ) : ℂ) * harperV x x q β‖ ≤
      C_maj * (smoothPsi x y : ℝ) * (Real.log (u + 1) / Real.log y) *
        ((2 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 - α) * (Real.log ((q : ℝ) + 1)) ^ 2 /
          (Nat.totient q : ℝ)) *
        ((Real.log (2 + |β * x|)) ^ 3 / (1 + |β * x|) ^ α)

/-- **4. Harper (2016, Theorem 2) (`thm:harper-L3`):**
    Effective `L^p` restriction estimate for smooth numbers (instantiated at `p = 3`)
    on the effective range `(ln x)^{C_res} ≤ y ≤ x^{1/(ln ln x)^2}`. -/
structure HarperL3RestrictionInput where
  C_res : ℝ
  C_L3 : ℝ
  hC_res_pos : 0 < C_res
  hC_L3_pos : 0 < C_L3
  hL3 : ∀ x y : ℝ, ∀ a : ℕ → ℂ,
    100 ≤ x → (Real.log x) ^ C_res ≤ y → y ≤ x ^ (1 / (Real.log (Real.log x)) ^ 2) →
    (∀ n, ‖a n‖ ≤ 1) →
    ∫ θ in (0 : ℝ)..1, ‖smoothExpSum x y a θ‖ ^ (3 : ℕ) ≤
      C_L3 * (smoothPsi x y : ℝ) ^ (3 : ℕ) / x

/-- Explicit 8 neighbor maps of the 8-regular Margulis–Gabber–Galil multigraph
    `H_m^{MGG}` on `(ZMod m) × (ZMod m)` (Section 2.3 of the paper). -/
def mggNeighbors (m : ℕ) (u : ZMod m × ZMod m) : Fin 8 → ZMod m × ZMod m
  | ⟨0, _⟩ => (u.1 + 2 * u.2, u.2)
  | ⟨1, _⟩ => (u.1 - 2 * u.2, u.2)
  | ⟨2, _⟩ => (u.1 + (2 * u.2 + 1), u.2)
  | ⟨3, _⟩ => (u.1 - (2 * u.2 + 1), u.2)
  | ⟨4, _⟩ => (u.1, u.2 + 2 * u.1)
  | ⟨5, _⟩ => (u.1, u.2 - 2 * u.1)
  | ⟨6, _⟩ => (u.1, u.2 + (2 * u.1 + 1))
  | ⟨7, _⟩ => (u.1, u.2 - (2 * u.1 + 1))

/-- Exact normalized adjacency matrix `A_m` of the 8-regular Margulis–Gabber–Galil
    multigraph on `(ZMod m) × (ZMod m)`, counting edge multiplicities with weight `1/8`. -/
noncomputable def mggAdj (m : ℕ) (u v : ZMod m × ZMod m) : ℝ :=
  (1 / 8 : ℝ) * ∑ k : Fin 8, if mggNeighbors m u k = v then (1 : ℝ) else 0

theorem mggAdj_nonneg (m : ℕ) (u v : ZMod m × ZMod m) : 0 ≤ mggAdj m u v := by
  unfold mggAdj
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

theorem mggAdj_symm (m : ℕ) (u v : ZMod m × ZMod m) : mggAdj m u v = mggAdj m v u := by
  unfold mggAdj
  congr 1
  let swap8 : Fin 8 → Fin 8
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
    | ⟨4, _⟩ => ⟨5, by omega⟩
    | ⟨5, _⟩ => ⟨4, by omega⟩
    | ⟨6, _⟩ => ⟨7, by omega⟩
    | ⟨7, _⟩ => ⟨6, by omega⟩
  let σ : Fin 8 ≃ Fin 8 :=
    { toFun := swap8
      invFun := swap8
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  refine Finset.sum_equiv σ (fun _ => by simp) (fun k _ => ?_)
  have hiff : mggNeighbors m u k = v ↔ mggNeighbors m v (σ k) = u := by
    rcases u with ⟨x, y⟩
    rcases v with ⟨x', y'⟩
    fin_cases k <;> (
      dsimp only [σ, swap8, mggNeighbors, Equiv.coe_fn_mk]
      simp only [Prod.mk.injEq]
      constructor <;> rintro ⟨h1, h2⟩ <;>
      first
      | exact ⟨by linear_combination -h1 + 2 * h2, h2.symm⟩
      | exact ⟨by linear_combination -h1 - 2 * h2, h2.symm⟩
      | exact ⟨h1.symm, by linear_combination -h2 + 2 * h1⟩
      | exact ⟨h1.symm, by linear_combination -h2 - 2 * h1⟩)
  by_cases h : mggNeighbors m u k = v
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

theorem mggAdj_row_sum (m : ℕ) [NeZero m] (u : ZMod m × ZMod m) :
    ∑ v : ZMod m × ZMod m, mggAdj m u v = 1 := by
  unfold mggAdj
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∀ k : Fin 8,
      ∑ v : ZMod m × ZMod m, (if mggNeighbors m u k = v then (1 : ℝ) else 0) = 1 := by
    intro k
    simp
  simp_rw [h1]
  norm_num

/-- **5. Margulis (1973) / Gabber–Galil (1981) (`eq:mgg-gap`):**
    Uniform spectral expansion `μ₁(A_m) ≤ 5√2 / 8` for the explicit 8-regular MGG
    normalized adjacency matrix `mggAdj m` on `(ℤ / mℤ)²`. -/
structure MGGExpanderInput where
  hgap : ∀ (m : ℕ) [NeZero m] (v : ZMod m × ZMod m → ℝ),
    (∑ i, v i = 0) →
    |∑ i, ∑ j, v i * mggAdj m i j * v j| ≤ (5 * Real.sqrt 2 / 8) * ∑ i, v i ^ 2

/-- **6. Gauss Genus Theory & Rédei–Reichardt 4-Rank Criterion (`prop:redei`):**
    For `Δ = -kN = p^* q^* k^*` with `kN ≡ 3 (mod 4)`, whenever the Rédei determinant
    `a·v_k + b·u_k + u_k·v_k ≡ 1 (mod 2)`, `Cl(𝓞_{ℚ(√(-kN))})` splits canonically as
    `Cl[2] × Cl_odd` with odd-order odd part. -/
structure GaussRedeiInput where
  /-- Existence of the concrete `QuadraticClassGroupData k p q` for every odd balanced
      semiprime `N = p * q` and odd prime `k ∉ {p, q}` with `k * p * q ≡ 3 (mod 4)`. -/
  classGroup : ∀ (k p q : ℕ),
    Nat.Prime k → Nat.Prime p → Nat.Prime q →
    Odd k → Odd p → Odd q →
    k ≠ p → k ≠ q → p ≠ q →
    (k * (p * q)) % 4 = 3 →
    QuadraticClassGroupData k p q
  /-- When the Rédei 4-rank determinant is 1 mod 2, `Cl(𝓞 K)` splits as `Cl[2] × G_odd`
      with `|G_odd|` odd. -/
  hredei_split : ∀ (k p q : ℕ)
      (hk : Nat.Prime k) (hp : Nat.Prime p) (hq : Nat.Prime q)
      (hko : Odd k) (hpo : Odd p) (hqo : Odd q)
      (hkp : k ≠ p) (hkq : k ≠ q) (hpq : p ≠ q)
      (hmod : (k * (p * q)) % 4 = 3),
    let a := (1 - jacobiSym (primeDiscr p) q) / 2
    let b := (1 - jacobiSym (primeDiscr q) p) / 2
    let uk := (1 - jacobiSym (primeDiscr p) k) / 2
    let vk := (1 - jacobiSym (primeDiscr q) k) / 2
    (a * vk + b * uk + uk * vk) % 2 = 1 →
    let CG := classGroup k p q hk hp hq hko hpo hqo hkp hkq hpq hmod
    letI := CG.instField
    letI := CG.instNF
    ∃ (h_odd : ℕ), Odd h_odd ∧
      ∀ c : ClassGroup (NumberField.RingOfIntegers CG.K),
        ∃ c₂ c_odd : ClassGroup (NumberField.RingOfIntegers CG.K),
          c = c₂ * c_odd ∧
          (c₂ = 1 ∨ c₂ = CG.classP ∨ c₂ = CG.classQ ∨ c₂ = CG.classK) ∧
          c_odd ^ h_odd = 1

/-- Bundle of all external published literature inputs (Section 2 of the paper). -/
structure PublishedInputs where
  ht : HildebrandTenenbaumInput
  drappeauHarper : DrappeauHarperMajorDecompInput
  harperMajor : HarperMajorArcInput ht.saddleAlpha
  harperL3 : HarperL3RestrictionInput
  mgg : MGGExpanderInput
  gaussRedei : GaussRedeiInput

end AlmostAllL12
