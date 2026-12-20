/-
  AlmostAllL12/AxiomsCheck.lean
  ====================================
  Audits every headline theorem in `AlmostAllL12` via `#print axioms`
  to verify zero `sorryAx` and zero custom axioms.
-/
import AlmostAllL12

#print axioms AlmostAllL12.binEncodeNat_injective
#print axioms AlmostAllL12.binEncodeOptionNat_injective
#print axioms AlmostAllL12.PosDefBQF.ambiguous_factorization_of_odd_discr
#print axioms AlmostAllL12.PosDefBQF.ambiguousFactorPair_spec
#print axioms AlmostAllL12.PosDefBQF.ambiguous_splits_semiprime
#print axioms AlmostAllL12.PosDefBQF.ambiguous_form_non_trivial_factor_splits
#print axioms AlmostAllL12.mggAdj_nonneg
#print axioms AlmostAllL12.mggAdj_symm
#print axioms AlmostAllL12.mggAdj_row_sum
#print axioms AlmostAllL12.odd_part_powering_splits_in_classGroup
#print axioms AlmostAllL12.odd_part_powering_adversarial_even_scaling
#print axioms AlmostAllL12.redeiTargetPair_spec
#print axioms AlmostAllL12.multiplier_three_char_sum_pigeonhole
#print axioms AlmostAllL12.splitting_seed_eight_char_lower_bound
#print axioms AlmostAllL12.derandomized_squaring_spectral_bound
#print axioms AlmostAllL12.gamma_boost_five_fourths
#print axioms AlmostAllL12.iterated_gap_amplification
#print axioms AlmostAllL12.gamma_boost_nine_eighths
#print axioms AlmostAllL12.derandomized_squaring_preserves_le_half
#print axioms AlmostAllL12.iterated_gap_amplification_half
#print axioms AlmostAllL12.iterated_gap_amplification_reaches_half
#print axioms AlmostAllL12.expander_walk_op_norm_contraction
#print axioms AlmostAllL12.expander_walk_stage2_below_one_third
#print axioms AlmostAllL12.dyadicFejerCoeff_bounds
#print axioms AlmostAllL12.zone2_linear_term_vanishing
#print axioms AlmostAllL12.crt_complete_sum_annihilation_complex
#print axioms AlmostAllL12.tau2_congruence_iff_parity
#print axioms AlmostAllL12.tau2_eq_neg_one_pow
#print axioms AlmostAllL12.tau2_int_period_two
#print axioms AlmostAllL12.psd_loewner_dominanceQ
#print axioms AlmostAllL12.pruned_gram_loewner_lower_boundQ
#print axioms AlmostAllL12.quadFormQ_le_frob_on_support
#print axioms AlmostAllL12.peelIterQ_weight_bound
#print axioms AlmostAllL12.peelIterQ_stabilizes_le_M
#print axioms AlmostAllL12.peeling_target_survivalQ
#print axioms AlmostAllL12.bilinear_weight_sum_le_frobR
#print axioms AlmostAllL12.peel_step_contraction_from_op_boundR
#print axioms AlmostAllL12.peel_step_contraction_from_E5
#print axioms AlmostAllL12.pruned_spd_implies_int_relation_solutionQ
#print axioms AlmostAllL12.finset_markov_le
#print axioms AlmostAllL12.density_transfer_S2
#print axioms AlmostAllL12.variance_collapse_pairs
#print axioms AlmostAllL12.variance_collapse_event_E3
#print axioms AlmostAllL12.zone2_holder_exact_cancellation
#print axioms AlmostAllL12.pruned_spd_from_loewner_and_frobQ
#print axioms AlmostAllL12.end_to_end_semiprime_splitting
#print axioms AlmostAllL12.norm_one_sub_eAdd
#print axioms AlmostAllL12.norm_dirichlet_eAdd
#print axioms AlmostAllL12.dyadicFejer_pointwise_lower_bound
#print axioms AlmostAllL12.bilinear_weyl_cauchy_schwarz
#print axioms AlmostAllL12.integral_eAdd_int_mul
#print axioms AlmostAllL12.parseval_trig_poly
#print axioms AlmostAllL12.parseval_smoothExpSum
#print axioms AlmostAllL12.three_zone_integral_split
#print axioms AlmostAllL12.zone2_integral_holder_from_harperL3
#print axioms AlmostAllL12.zone2_full_ratio_bound_from_harperL3
#print axioms AlmostAllL12.zone3_minor_arc_parseval_bound
#print axioms AlmostAllL12.events_E1_to_E5_exceptional_set_bound
#print axioms AlmostAllL12.almost_all_semiprime_splitting_from_published_inputs
#print axioms AlmostAllL12.dft_inversion
#print axioms AlmostAllL12.fourier_replacement_bound
#print axioms AlmostAllL12.dyadicFejer_eq_fourier_sum
#print axioms AlmostAllL12.expect_dyadicFejer_eq_fourier_sum
#print axioms AlmostAllL12.bilinear_weyl_fejer_step
