/-
  AlmostAllL12/EndToEndSplitting.lean
  ==========================================
  End-to-end machine-checked composition of:
    - Monotone iterative row-peeling + PSD Loewner dominance + Frobenius bounds
      + Mathlib `LinearMap.injective_iff_surjective` + denominator clearing (`PeelingLoewner.lean`),
    - Exact odd-part ideal powering in Mathlib's `ClassGroup (NumberField.RingOfIntegers CG.K)`
      (`MainTheorem.lean`),
    - Reduced ambiguous binary quadratic form divisor extraction (`ClassGroupBridge.lean`).

  Given any balanced semiprime `N = p * q`, multiplier `k`, `CG : QuadraticClassGroupData k p q`
  with Rédei 4-rank = 0, and harvested principal-ideal relations satisfying Events E_1..E_5 and
  valid splitting-seed mass `(10/9) W(S₀) < W(L_valid)`, this theorem deterministically produces
  a **non-trivial divisor** `1 < d < p * q ∧ d ∣ p * q`.
-/
import AlmostAllL12.PeelingLoewner
import AlmostAllL12.ThreeZoneCircle

open scoped BigOperators

namespace AlmostAllL12

/-- Diagonal-loss peeling operator (eq. (6.3) of the paper):
    `B_loss(T) = {p ∉ S₀ : ∑_{q ∈ T \ {p}} L_{p,q} ≥ θ}`.
    Summing strictly over `T.erase p` excludes the diagonal `q = p` so that
    Event E_5 off-diagonal co-occurrence bounds apply without vacuity. -/
def diagLossPeelQ {M : ℕ} (S₀ : Finset (Fin M)) (L : Fin M → Fin M → ℚ) (θ : ℚ)
    (T : Finset (Fin M)) : Finset (Fin M) :=
  Finset.univ.filter fun p => p ∉ S₀ ∧ θ ≤ ∑ q ∈ T.erase p, L p q

lemma diagLossPeelQ_mono {M : ℕ} (S₀ : Finset (Fin M)) (L : Fin M → Fin M → ℚ) (θ : ℚ)
    (hL_nn : ∀ p q, 0 ≤ L p q) :
    Monotone (diagLossPeelQ S₀ L θ) := by
  intro T₁ T₂ hsub p hp
  simp only [diagLossPeelQ, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, le_trans hp.2
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase p hsub) fun q _ _ => hL_nn p q)⟩

/-- Pruned SPD from Loewner dominance + Frobenius bounds over `ℚ`. -/
theorem pruned_spd_from_loewner_and_frobQ {numRows M : ℕ}
    (A : Fin numRows → Fin M → ℚ)
    (touch : Fin numRows → Fin M → Bool)
    (S : Finset (Fin M))
    (c_diag θ_peel ε_H : ℚ) (ε_q : Fin M → ℚ)
    (hdiag : ∀ j ∉ S, c_diag ≤ H_fullQ A j j)
    (hpeel : ∀ j ∉ S, ∑ q ∈ S, P_qQ A touch q j j ≤ θ_peel)
    (hεH_nn : 0 ≤ ε_H)
    (hfrob_H : frobSqOnQ Sᶜ (offDiagQ (H_fullQ A)) ≤ ε_H ^ 2)
    (hεq_nn : ∀ q ∈ S, 0 ≤ ε_q q)
    (hfrob_q : ∀ q ∈ S, frobSqOnQ Sᶜ (offDiagQ (P_qQ A touch q)) ≤ (ε_q q) ^ 2)
    (hmargin : θ_peel + ε_H + ∑ q ∈ S, ε_q q < c_diag) :
    ∀ v : Fin M → ℚ,
      (∀ j ∈ S, v j = 0) →
      (∃ j ∉ S, v j ≠ 0) →
      0 < quadFormQ (H_prunedQ A touch S) v := by
  intro v hsupp ⟨j₀, hj₀S, hv₀⟩
  have hsupp_compl : ∀ j, j ∉ Sᶜ → v j = 0 := fun j hj => by
    apply hsupp j
    simpa using hj
  set n2 : ℚ := ∑ j : Fin M, (v j) ^ 2
  have hn2_pos : 0 < n2 := by
    have hle : (v j₀) ^ 2 ≤ n2 :=
      Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
    have hpos : 0 < (v j₀) ^ 2 := sq_pos_of_ne_zero hv₀
    linarith
  have hloew := pruned_gram_loewner_lower_boundQ A touch S v
  -- Split quadratic form into diagonal + off-diagonal
  have hsplit_B : ∀ B : Fin M → Fin M → ℚ,
      quadFormQ B v = (∑ j : Fin M, B j j * (v j) ^ 2) + quadFormQ (offDiagQ B) v := by
    intro B
    unfold quadFormQ offDiagQ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsingle : ∑ k : Fin M, (if j = k then v j * B j k * v k else 0) = B j j * (v j) ^ 2 := by
      simp [sq]; ring
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hH_off := (quadFormQ_le_frob_on_support Sᶜ (offDiagQ (H_fullQ A)) v hsupp_compl
    ε_H hεH_nn hfrob_H).1
  have hPq_off_le : ∑ q ∈ S, quadFormQ (offDiagQ (P_qQ A touch q)) v ≤
      (∑ q ∈ S, ε_q q) * n2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq => ?_
    exact (quadFormQ_le_frob_on_support Sᶜ (offDiagQ (P_qQ A touch q)) v hsupp_compl
      (ε_q q) (hεq_nn q hq) (hfrob_q q hq)).2
  have hdiag_diff : (c_diag - θ_peel) * n2 ≤
      (∑ j : Fin M, H_fullQ A j j * (v j) ^ 2) -
      ∑ q ∈ S, ∑ j : Fin M, P_qQ A touch q j j * (v j) ^ 2 := by
    rw [Finset.sum_comm (s := S), ← Finset.sum_sub_distrib]
    unfold n2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hjS : j ∈ S
    · simp [hsupp j hjS]
    · rw [← Finset.sum_mul]
      have hd := hdiag j hjS
      have hp := hpeel j hjS
      nlinarith [sq_nonneg (v j)]
  have hPq_split : ∑ q ∈ S, quadFormQ (P_qQ A touch q) v =
      (∑ q ∈ S, ∑ j : Fin M, P_qQ A touch q j j * (v j) ^ 2) +
      ∑ q ∈ S, quadFormQ (offDiagQ (P_qQ A touch q)) v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => hsplit_B (P_qQ A touch q)
  have hgap : (c_diag - (θ_peel + ε_H + ∑ q ∈ S, ε_q q)) * n2 ≤ quadFormQ (H_prunedQ A touch S) v := by
    have hH_eq := hsplit_B (H_fullQ A)
    linarith
  have hgap_pos : 0 < (c_diag - (θ_peel + ε_H + ∑ q ∈ S, ε_q q)) * n2 :=
    mul_pos (by linarith) hn2_pos
  linarith

/-- **End-to-End Semiprime Splitting Theorem on Mathlib's `ClassGroup (𝓞 K)`:**
    Given an odd semiprime `N = p * q`, multiplier `k`, `CG : QuadraticClassGroupData k p q`
    with Rédei 4-rank = 0 (odd-order odd part `h_odd`), and a harvested relation matrix `R_int`
    whose rows are principal-ideal relations in `ClassGroup (NumberField.RingOfIntegers CG.K)`
    satisfying the Event E_1..E_5 peeling/Frobenius thresholds and `(10/9) W(S₀) < W(L_valid)`:
    there deterministically exists a surviving splitting seed `ℓ₀ ∈ L_valid \ S_final`,
    an integer relation `R_int^T w_int = D e_{ℓ₀}` (`D > 0`), and a candidate `v` of the
    reduced ambiguous form `toReducedBQF (g ℓ₀ ^ D_odd)` whose `Nat.gcd v (p * q)` is a
    **non-trivial divisor `1 < d < p * q` with `d ∣ p * q`**. -/
theorem end_to_end_semiprime_splitting
    {k p q numRows M : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (CG : QuadraticClassGroupData k p q)
    (h_odd : ℕ) (hh_odd : Odd h_odd)
    -- Factor-base ideal classes g : Fin M → Cl(𝓞 K) with canonical Cl[2] × Cl_odd split
    (g : Fin M → ClassGroup (NumberField.RingOfIntegers CG.K))
    (g₂ g_odd : Fin M → ClassGroup (NumberField.RingOfIntegers CG.K))
    (hg_decomp : ∀ j, g j = g₂ j * g_odd j)
    (hg_odd_ann : ∀ j, (g_odd j) ^ h_odd = 1)
    -- Harvested integer relation matrix R_int whose rows are principal-ideal relations
    (R_int : Fin numRows → Fin M → ℤ)
    (touch : Fin numRows → Fin M → Bool)
    (htouch_covers : ∀ i j, touch i j = false → R_int i j = 0)
    (hrows_are_relations : ∀ i : Fin numRows,
      ∏ j : Fin M, (g j) ^ (R_int i j) = 1)
    -- Normalization d, prime weights w, initial bad set S₀, valid splitting seeds L_valid
    (d w : Fin M → ℚ) (hd_nz : ∀ j, d j ≠ 0) (hw_pos : ∀ j, 0 < w j)
    (S₀ L_valid : Finset (Fin M))
    (hvalid_splits : ∀ ℓ ∈ L_valid, g₂ ℓ = CG.classP ∨ g₂ ℓ = CG.classQ)
    (c_diag θ_peel ε_H : ℚ) (ε_q : Fin M → ℚ)
    (hθ_pos : 0 < θ_peel)
    (hdiag_good : ∀ j ∉ S₀, c_diag ≤ H_fullQ (fun i m => (R_int i m : ℚ) * d m) j j)
    (hεH_nn : 0 ≤ ε_H) (hεq_nn : ∀ j, 0 ≤ ε_q j)
    -- Event E_5 co-occurrence decomposition & Frobenius bound (deriving geometric peeling contraction!)
    (M_model Δ_Coff : Fin M → Fin M → ℝ) (C_M ε_C : ℝ)
    (hCM_nn : 0 ≤ C_M) (hεC_nn : 0 ≤ ε_C)
    (hE5_decomp :
      let A : Fin numRows → Fin M → ℚ := fun i j => (R_int i j : ℚ) * d j
      ∀ p q : Fin M, p ≠ q →
        (P_qQ A touch q p p : ℝ) ≤
          Real.sqrt ((w q : ℝ) / (w p : ℝ)) * (M_model p q + Δ_Coff p q))
    (hE5_model : ∀ p q : Fin M, p ≠ q →
      M_model p q ≤ C_M * Real.sqrt ((w p : ℝ) * (w q : ℝ)))
    (hE5_frob : ∑ p : Fin M, ∑ q : Fin M, (Δ_Coff p q) ^ 2 ≤ ε_C ^ 2)
    (hE5_model_margin : C_M * ((10 / 9 : ℝ) * (maskWeightQ w S₀ : ℝ)) ≤ (θ_peel : ℝ) / 2)
    (hE5_frob_margin : 40 * ε_C ^ 2 ≤ (θ_peel : ℝ) ^ 2)
    -- Seed survival mass
    (hvalid_mass : (10 / 9 : ℚ) * maskWeightQ w S₀ < maskWeightQ w L_valid)
    -- Events E_2, E_3 Frobenius bounds & spectral margin
    (hfrob_H :
      let A : Fin numRows → Fin M → ℚ := fun i j => (R_int i j : ℚ) * d j
      let L : Fin M → Fin M → ℚ := fun m₁ m₂ => P_qQ A touch m₂ m₁ m₁
      let S_final := peelIterQ S₀ (diagLossPeelQ S₀ L θ_peel) M
      frobSqOnQ S_finalᶜ (offDiagQ (H_fullQ A)) ≤ ε_H ^ 2)
    (hfrob_q :
      let A : Fin numRows → Fin M → ℚ := fun i j => (R_int i j : ℚ) * d j
      let L : Fin M → Fin M → ℚ := fun m₁ m₂ => P_qQ A touch m₂ m₁ m₁
      let S_final := peelIterQ S₀ (diagLossPeelQ S₀ L θ_peel) M
      ∀ m ∈ S_final, frobSqOnQ S_finalᶜ (offDiagQ (P_qQ A touch m)) ≤ (ε_q m) ^ 2)
    (hspectral_margin :
      let A : Fin numRows → Fin M → ℚ := fun i j => (R_int i j : ℚ) * d j
      let L : Fin M → Fin M → ℚ := fun m₁ m₂ => P_qQ A touch m₂ m₁ m₁
      let S_final := peelIterQ S₀ (diagLossPeelQ S₀ L θ_peel) M
      θ_peel + ε_H + ∑ m ∈ S_final, ε_q m < c_diag) :
    ∃ (ℓ₀ : Fin M) (D : ℕ) (w_int : Fin numRows → ℤ) (d_div : ℕ),
      ℓ₀ ∈ L_valid ∧ 0 < D ∧
      (∀ j : Fin M, ∑ i : Fin numRows, w_int i * R_int i j =
        if j = ℓ₀ then (D : ℤ) else 0) ∧
      (∃ v ∈ (CG.toReducedBQF ((g ℓ₀) ^ (stripTwo D).2)).splittingCandidates,
        d_div = Nat.gcd v (p * q)) ∧
      1 < d_div ∧ d_div < p * q ∧ d_div ∣ (p * q) := by
  set A : Fin numRows → Fin M → ℚ := fun i j => (R_int i j : ℚ) * d j
  set L : Fin M → Fin M → ℚ := fun m₁ m₂ => P_qQ A touch m₂ m₁ m₁
  set B_step := diagLossPeelQ S₀ L θ_peel
  set S_final := peelIterQ S₀ B_step M
  have hw_nn : ∀ j, 0 ≤ w j := fun j => (hw_pos j).le
  have hL_nn : ∀ m₁ m₂, 0 ≤ L m₁ m₂ := by
    intro m₁ m₂
    unfold L P_qQ maskedGramQ
    exact Finset.sum_nonneg fun i _ => by split_ifs; exact mul_self_nonneg _; exact le_rfl
  -- Derive Event E_5 geometric peeling contraction internally via Theorem 6.2(i)!
  have hpeel_contract : ∀ T : Finset (Fin M),
      maskWeightQ w T ≤ (10 / 9 : ℚ) * maskWeightQ w S₀ →
      maskWeightQ w (B_step T) ≤ (1 / 10 : ℚ) * maskWeightQ w T := by
    intro T hT_mass
    let wR : Fin M → ℝ := fun j => (w j : ℝ)
    let LR : Fin M → Fin M → ℝ := fun m₁ m₂ => (P_qQ A touch m₂ m₁ m₁ : ℝ)
    have hwR_pos : ∀ j, 0 < wR j := fun j => Rat.cast_pos.mpr (hw_pos j)
    have hθR_pos : (0 : ℝ) < (θ_peel : ℝ) := by exact_mod_cast hθ_pos
    have hweight_cast : ∀ S : Finset (Fin M), maskWeightR wR S = (maskWeightQ w S : ℝ) := by
      intro S; unfold maskWeightR maskWeightQ; push_cast; rfl
    have hpeel_thresh : ∀ p ∈ B_step T,
        (θ_peel : ℝ) ≤ ∑ q ∈ T.erase p, LR p q := by
      intro p hp
      have hp_mem : p ∉ S₀ ∧ θ_peel ≤ ∑ q ∈ T.erase p, L p q := by
        simpa [B_step, diagLossPeelQ] using hp
      have hcast : (θ_peel : ℝ) ≤ ((∑ q ∈ T.erase p, L p q : ℚ) : ℝ) := by exact_mod_cast hp_mem.2
      have hsum_eq : ((∑ q ∈ T.erase p, L p q : ℚ) : ℝ) = ∑ q ∈ T.erase p, LR p q := by
        push_cast; rfl
      linarith
    have hCM_small : C_M * maskWeightR wR T ≤ (θ_peel : ℝ) / 2 := by
      rw [hweight_cast T]
      have hT_massR : (maskWeightQ w T : ℝ) ≤ (10 / 9 : ℝ) * (maskWeightQ w S₀ : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hT_mass
        simpa using h
      exact le_trans (mul_le_mul_of_nonneg_left hT_massR hCM_nn) hE5_model_margin
    have hcontractR := (peel_step_contraction_from_E5 wR hwR_pos LR M_model Δ_Coff
      (θ_peel : ℝ) C_M ε_C hθR_pos hCM_nn hεC_nn (B_step T) T
      hpeel_thresh hE5_decomp hE5_model hE5_frob hCM_small hE5_frob_margin).2
    rw [hweight_cast (B_step T), hweight_cast T] at hcontractR
    rw [← Rat.cast_le (K := ℝ)]
    simpa using hcontractR
  have hmono : Monotone B_step := diagLossPeelQ_mono S₀ L θ_peel hL_nn
  have hfix : peelIterQ S₀ B_step (M + 1) = S_final := peelIterQ_stabilizes_le_M S₀ B_step hmono
  have hw_bound : maskWeightQ w S_final ≤ (10 / 9 : ℚ) * maskWeightQ w S₀ :=
    peelIterQ_weight_bound w hw_nn S₀ B_step hpeel_contract M
  have hlt : maskWeightQ w S_final < maskWeightQ w L_valid := lt_of_le_of_lt hw_bound hvalid_mass
  obtain ⟨ℓ₀, hℓ₀_valid, hℓ₀_notS⟩ := peeling_target_survivalQ w hw_nn S_final L_valid hlt
  -- S₀ ⊆ S_final
  have hS0_sub : S₀ ⊆ S_final := by
    have hiter : ∀ r : ℕ, S₀ ⊆ peelIterQ S₀ B_step r := by
      intro r; induction r with
      | zero => exact Finset.Subset.refl S₀
      | succ k _ => exact Finset.subset_union_left
    exact hiter M
  have hdiag_Sfinal : ∀ j ∉ S_final, c_diag ≤ H_fullQ A j j := fun j hj =>
    hdiag_good j (fun hj0 => hj (hS0_sub hj0))
  have hpeel_Sfinal : ∀ j ∉ S_final, ∑ m ∈ S_final, P_qQ A touch m j j ≤ θ_peel := by
    intro j hj
    have hnotB : j ∉ B_step S_final := by
      intro hjB
      have hj1 : j ∈ peelIterQ S₀ B_step (M + 1) := Finset.mem_union_right S₀ hjB
      rw [hfix] at hj1
      exact hj hj1
    have hj0 : j ∉ S₀ := fun h => hj (hS0_sub h)
    simp only [B_step, diagLossPeelQ, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_le] at hnotB
    have herase : S_final.erase j = S_final := Finset.erase_eq_of_notMem hj
    rw [herase] at hnotB
    exact (hnotB hj0).le
  have hspd := pruned_spd_from_loewner_and_frobQ A touch S_final
    c_diag θ_peel ε_H ε_q hdiag_Sfinal hpeel_Sfinal hεH_nn hfrob_H
    (fun m _ => hεq_nn m) hfrob_q hspectral_margin
  obtain ⟨D, w_int, hD_pos, _, hsolve_int⟩ :=
    pruned_spd_implies_int_relation_solutionQ R_int touch htouch_covers S_final d
      (fun j _ => hd_nz j) hspd ℓ₀ hℓ₀_notS
  -- Deduce (g ℓ₀) ^ D = 1 in ClassGroup (NumberField.RingOfIntegers CG.K)
  have hkill : (g ℓ₀) ^ D = 1 := by
    have hprod1 : ∏ i : Fin numRows, (∏ j : Fin M, (g j) ^ (R_int i j)) ^ (w_int i) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hrows_are_relations i, one_zpow]
    have hprod_zpow_sum : ∀ (a : ClassGroup (NumberField.RingOfIntegers CG.K))
        (f : Fin numRows → ℤ), ∏ i : Fin numRows, a ^ (f i) = a ^ (∑ i : Fin numRows, f i) := by
      intro a f
      have hgen : ∀ s : Finset (Fin numRows), ∏ i ∈ s, a ^ (f i) = a ^ (∑ i ∈ s, f i) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
      exact hgen Finset.univ
    have hswap : ∏ i : Fin numRows, (∏ j : Fin M, (g j) ^ (R_int i j)) ^ (w_int i) =
        (g ℓ₀) ^ (D : ℤ) := by
      calc ∏ i : Fin numRows, (∏ j : Fin M, (g j) ^ (R_int i j)) ^ (w_int i)
          = ∏ i : Fin numRows, ∏ j : Fin M, (g j) ^ (w_int i * R_int i j) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [← Finset.prod_zpow]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← zpow_mul, mul_comm]
        _ = ∏ j : Fin M, ∏ i : Fin numRows, (g j) ^ (w_int i * R_int i j) := Finset.prod_comm
        _ = ∏ j : Fin M, (g j) ^ (∑ i : Fin numRows, w_int i * R_int i j) := by
              refine Finset.prod_congr rfl fun j _ => hprod_zpow_sum (g j) (fun i => w_int i * R_int i j)
        _ = ∏ j : Fin M, (if j = ℓ₀ then (g ℓ₀) ^ (D : ℤ) else 1) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [hsolve_int j]
              split_ifs with hj
              · subst hj; rfl
              · simp
        _ = (g ℓ₀) ^ (D : ℤ) := by simp
    rw [hswap, zpow_natCast] at hprod1
    exact hprod1
  -- Apply Theorem 6.3 directly in ClassGroup (NumberField.RingOfIntegers CG.K)!
  obtain ⟨_, v, hv_mem, hd1, hd2, hdvd⟩ :=
    odd_part_powering_splits_in_classGroup hp hq CG h_odd hh_odd
      (g ℓ₀) (g₂ ℓ₀) (g_odd ℓ₀) (hg_decomp ℓ₀) (hvalid_splits ℓ₀ hℓ₀_valid)
      (hg_odd_ann ℓ₀) D hD_pos hkill
  exact ⟨ℓ₀, D, w_int, Nat.gcd v (p * q), hℓ₀_valid, hD_pos, hsolve_int, ⟨v, hv_mem, rfl⟩,
    hd1, hd2, hdvd⟩

end AlmostAllL12
