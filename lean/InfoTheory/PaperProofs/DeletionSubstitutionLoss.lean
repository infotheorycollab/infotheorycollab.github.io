import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SingleFramesProof
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FamilyChanges
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FamilyRank
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GapScales
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EncoderEnergy
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TapeCost
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TapeMoments
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TickEnergy
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileAssembly
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PairConcentration
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MixLabels
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileFrame
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameLoss
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ChunkEnergy
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameCapacity
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameWeight
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OutputEstimate
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GridAverage
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MeshAverage
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ComparisonLimit
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TaperGap
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RotateGap
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OutputComparison
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianCertificates
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Contraction
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OutputReduction
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CoefficientUpper
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Approximation
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FairOutputs
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SymmetricWord
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PsiBound
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LemmaTranslation
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Rectangles
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Signs
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.InformationIdentity
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ReplacementLimit
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WeakComparison
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LemmaBridge
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Fragmentation
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Gap
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.JointLimit
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Diagonal
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TwoSite
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Budget

/-!
Verification of the deletion–substitution loss paper. All rates below are nats
per expected survivor and the argument is the bias ρ = 1 - 2p. Both fixed-grid
estimates are proved: the converse by `Translation.converse_estimate` and the
achievability estimate by `Tiling.single_frames`. `verified_joint` is the
unconditional statement of Theorem 1 and Corollary 1.
-/
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Filter Topology Real

/-- Corollary 1 conditional on the joint limit and channel reductions.
The last conclusion strengthens nonconstancy and failure of strict decrease
in p: each ratio is exceeded throughout a smaller positive bias interval. -/
theorem endpoint_of_strict {F : ℝ → ℝ → ℝ} {κ : ℝ} {L : ℝ → ℝ}
    (hj : Joint F κ)
    (hL : ∀ ρ ∈ Set.Ioo (0:ℝ) 1, Tendsto (F ρ) (𝓝[>] 0) (𝓝 (L ρ)))
    (hmono : MonotoneOn L (Set.Ioo 0 1))
    (hstrict : ∀ ρ ∈ Set.Ioo (0:ℝ) 1, L ρ < revealed ρ) :
    Tendsto (fun ρ : ℝ => (revealed ρ - L ρ)/ρ^(12/5:ℝ)) (𝓝[>] 0) (𝓝 κ) ∧
    Tendsto (fun ρ : ℝ => (1 - L ρ / revealed ρ)/ρ^(2/5:ℝ)) (𝓝[>] 0) (𝓝 (2*κ)) ∧
    ∀ ρ ∈ Set.Ioo (0:ℝ) 1, 0 < L ρ ∧ L ρ < revealed ρ ∧
      ∀ᶠ σ in 𝓝[>] (0:ℝ), σ < ρ ∧ L ρ / revealed ρ < L σ / revealed σ := by
  have hd := diagonal hj hL
  have hr := ratio_limit hd
  refine ⟨hd, hr, ?_⟩
  have hid : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  have hlim : Tendsto (fun ρ => L ρ / revealed ρ) (𝓝[>] 0) (𝓝 1) := by
    have h := (hr.mul (hid.rpow_const_nhds_zero (show (0:ℝ) < 2/5 by norm_num))).const_sub 1
    rw [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards [hpos] with ρ hp
    rw [div_mul_cancel₀ _ (by positivity : ρ^(2/5:ℝ) ≠ 0), sub_sub_cancel]
  intro ρ hρ
  have hlt := hstrict ρ hρ
  have hsmall := hid.eventually (gt_mem_nhds hρ.1)
  refine ⟨?_, hlt, hsmall.and (hlim.eventually (lt_mem_nhds
    ((div_lt_one (revealed_pos hρ.1 hρ.2.le)).mpr hlt)))⟩
  obtain ⟨σ,hs,hsρ,hgt⟩ := (hpos.and (hsmall.and
    (hlim.eventually (lt_mem_nhds zero_lt_one)))).exists
  have hs' : σ < 1 := lt_trans hsρ hρ.2
  exact lt_of_lt_of_le ((lt_div_iff₀ (revealed_pos hs hs'.le)).mp hgt |>
    (fun h => by simpa using h)) (hmono ⟨hs,hs'⟩ hρ (le_of_lt hsρ))

/-- Corollary 1 for the finite-block infimum definition, conditional on
the raw fixed-grid estimates. -/
theorem endpoint {V : ℕ → ℝ} (h : Estimates V) :
    ∃ κ : ℝ, Tendsto V atTop (𝓝 κ) ∧
      (∀ p : Path, Tendsto (loss p) atTop (𝓝 κ)) ∧
      Tendsto (fun ρ : ℝ => (revealed ρ - limitRate ρ)/ρ^(12/5:ℝ)) (𝓝[>] 0) (𝓝 κ) ∧
      Tendsto (fun ρ : ℝ => (1 - limitRate ρ / revealed ρ)/ρ^(2/5:ℝ)) (𝓝[>] 0) (𝓝 (2*κ)) ∧
      ∀ ρ ∈ Interior, 0 < limitRate ρ ∧ limitRate ρ < revealed ρ ∧
        ∀ᶠ σ in 𝓝[>] (0:ℝ), σ < ρ ∧ limitRate ρ / revealed ρ < limitRate σ / revealed σ := by
  obtain ⟨κ,_,hv,hp,hj⟩ := joint_reduction h
  exact ⟨κ, hv, hp, endpoint_of_strict hj (fun _ hr => high_deletion_limit hr)
    limitRate_mono (fun _ hr => limitRate_strict hr)⟩

/-- Theorem 1 and Corollary 1 for the same profile minimum and the same
    coefficient. This step takes the two fixed-grid bounds as inputs. -/
theorem profile_reduction (h : Estimates Profile.value) :
    ∃ κ : ℝ, (∀ T : ℕ, 2 ≤ T → Profile.value T - leftErr T ≤ κ ∧
        κ ≤ Profile.value T + rightErr T) ∧
      Tendsto Profile.value atTop (𝓝 κ) ∧ (∀ p : Path, Tendsto (loss p) atTop (𝓝 κ)) ∧
      Joint capacity κ ∧
      0.24 < (2526575:ℝ)/10513552 ∧ 2526575/10513552 ≤ κ ∧
      κ ≤ 1/3+381/800 ∧ κ ≤ 1/3+3/(2*π) ∧ 1/3+3/(2*π) < (0.811:ℝ) ∧
      Tendsto (fun ρ : ℝ => (revealed ρ - limitRate ρ)/ρ^(12/5:ℝ)) (𝓝[>] 0) (𝓝 κ) ∧
      Tendsto (fun ρ : ℝ => (1 - limitRate ρ / revealed ρ)/ρ^(2/5:ℝ)) (𝓝[>] 0) (𝓝 (2*κ)) ∧
      ∀ ρ ∈ Interior, 0 < limitRate ρ ∧ limitRate ρ < revealed ρ ∧
        ∀ᶠ σ in 𝓝[>] (0:ℝ), σ < ρ ∧ limitRate ρ / revealed ρ < limitRate σ / revealed σ := by
  obtain ⟨κ,hb,hv,hp,hj⟩ := joint_reduction h
  obtain ⟨hu,hu'⟩ := Profile.coefficient_upper hv
  exact ⟨κ,hb,hv,hp,hj,decimal_bounds.1,Profile.coefficient_lower hv,hu,hu',decimal_bounds.2,
    endpoint_of_strict hj (fun _ hr => high_deletion_limit hr) limitRate_mono
      (fun _ hr => limitRate_strict hr)⟩

/-- The remaining upper half of the fixed-grid comparison. -/
def AchievabilityEstimate : Prop :=
  ∀ p : Path, ∀ T : ℕ, 2 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, loss p n ≤ Profile.value T +
      (log (2*exp 1*(4+2*√T/roundMesh T))/T +
        (roundMesh T + 2*√(cell T))*(1/lag T + 1/(2*(T:ℝ)^2)) + √T/(T:ℝ)^2) + ε

/-- The unconditional fixed-grid converse leaves only achievability. -/
theorem estimates_of_output (hu : AchievabilityEstimate) : Estimates Profile.value := by
  intro p T hT ε he
  exact (Translation.converse_estimate p hT he).and (hu p T hT ε he)

/-- Joint limit, coefficient bounds and endpoint corollary from achievability alone. -/
theorem profile_of_achievability (h : AchievabilityEstimate) :
    ∃ κ : ℝ, (∀ T : ℕ, 2 ≤ T → Profile.value T - leftErr T ≤ κ ∧
        κ ≤ Profile.value T + rightErr T) ∧
      Tendsto Profile.value atTop (𝓝 κ) ∧ (∀ p : Path, Tendsto (loss p) atTop (𝓝 κ)) ∧
      Joint capacity κ ∧
      0.24 < (2526575:ℝ)/10513552 ∧ 2526575/10513552 ≤ κ ∧
      κ ≤ 1/3+381/800 ∧ κ ≤ 1/3+3/(2*π) ∧ 1/3+3/(2*π) < (0.811:ℝ) ∧
      Tendsto (fun ρ : ℝ => (revealed ρ - limitRate ρ)/ρ^(12/5:ℝ)) (𝓝[>] 0) (𝓝 κ) ∧
      Tendsto (fun ρ : ℝ => (1 - limitRate ρ / revealed ρ)/ρ^(2/5:ℝ)) (𝓝[>] 0) (𝓝 (2*κ)) ∧
      ∀ ρ ∈ Interior, 0 < limitRate ρ ∧ limitRate ρ < revealed ρ ∧
        ∀ᶠ σ in 𝓝[>] (0:ℝ), σ < ρ ∧ limitRate ρ / revealed ρ < limitRate σ / revealed σ :=
  profile_reduction (estimates_of_output h)

/-- Pass from finite profile frames to the loss upper bound. -/
theorem achievability_of_frames (h : Translation.ProfileFrames) : AchievabilityEstimate :=
  Translation.profile_frames_upper h

/-- It suffices to construct one encoder family for each individual profile. -/
theorem achievability_of_single (h : Translation.SingleFrames) : AchievabilityEstimate :=
  achievability_of_frames (Translation.profile_frames_of_single h)

/-- Joint deletion–substitution loss and its high-deletion endpoint. -/
theorem verified_joint :
    ∃ κ : ℝ, (∀ T : ℕ, 2 ≤ T → Profile.value T - leftErr T ≤ κ ∧
        κ ≤ Profile.value T + rightErr T) ∧
      Tendsto Profile.value atTop (𝓝 κ) ∧ (∀ p : Path, Tendsto (loss p) atTop (𝓝 κ)) ∧
      Joint capacity κ ∧
      0.24 < (2526575:ℝ)/10513552 ∧ 2526575/10513552 ≤ κ ∧
      κ ≤ 1/3+381/800 ∧ κ ≤ 1/3+3/(2*π) ∧ 1/3+3/(2*π) < (0.811:ℝ) ∧
      Tendsto (fun ρ : ℝ => (revealed ρ - limitRate ρ)/ρ^(12/5:ℝ)) (𝓝[>] 0) (𝓝 κ) ∧
      Tendsto (fun ρ : ℝ => (1 - limitRate ρ / revealed ρ)/ρ^(2/5:ℝ)) (𝓝[>] 0) (𝓝 (2*κ)) ∧
      ∀ ρ ∈ Interior, 0 < limitRate ρ ∧ limitRate ρ < revealed ρ ∧
        ∀ᶠ σ in 𝓝[>] (0:ℝ), σ < ρ ∧ limitRate ρ / revealed ρ < limitRate σ / revealed σ :=
  profile_of_achievability (achievability_of_single Tiling.single_frames)

run_cmd do
  for result in #[``verified_joint, ``Tiling.single_frames, ``estimates_of_output, ``Translation.converse_of_output,
      ``Tiling.tape_changes, ``Tiling.array_deviation, ``Tiling.edge_mean,
      ``Tiling.scaled_excess, ``Tiling.total_changes, ``Tiling.family_changes,
      ``Tiling.input_moment, ``Tiling.input_product, ``Tiling.corr_limit,
      ``Tiling.located_pair, ``Tiling.separate, ``Tiling.observed_product, ``Tiling.family_rank,
      ``Tiling.stop_variance, ``Tiling.likely_mean, ``Tiling.likely_sq,
      ``Tiling.stop_limit, ``Tiling.count_limit, ``Tiling.present_limit,
      ``Tiling.final_limit, ``Tiling.gap_limit, ``Tiling.span_small, ``Tiling.gap_ratios,
      ``Tiling.cell_length, ``Tiling.piece_length, ``Tiling.avg_input, ``Tiling.avg_encode,
      ``Tiling.encoder_cost, ``Tiling.length_scales, ``Tiling.residue_limit,
      ``Tiling.charge_limit, ``Tiling.family_energy,
      ``Tiling.rank_site, ``Tiling.extract_site, ``Tiling.group_prod, ``Tiling.energy_groups,
      ``Tiling.retained_groups, ``Tiling.avg_groups, ``Tiling.mask_pairs, ``Tiling.tape_symmetric,
      ``Tiling.tape_energy, ``Tiling.tape_expected_pairs, ``Tiling.tape_cost,
      ``Tiling.phase_shift, ``Tiling.corr_one, ``Tiling.array_pair, ``Tiling.tape_pair,
      ``Tiling.turn_prob, ``Tiling.turn_read, ``Tiling.tick_energy, ``Tiling.area_signal,
      ``Quadratic.centered_moments, ``Quadratic.statistic_limit, ``Quadratic.curve_integral,
      ``Quadratic.profile_statistic, ``Translation.profile_rank_error, ``Translation.select_penalty,
      ``Translation.profile_frames_of_single, ``achievability_of_single,
      ``Quadratic.lag_mode, ``Quadratic.mode_covariance, ``Quadratic.mode_noise,
      ``Quadratic.sampled_integral, ``Quadratic.target_integral, ``Quadratic.pair_concentration,
      ``Translation.mix_energy, ``Shift.label_normalization, ``Shift.label_gain,
      ``Quadratic.label_limit, ``Quadratic.mix_labels,
      ``Translation.frame_ratio, ``Translation.crop_negligible, ``Translation.frame_upper,
      ``Profile.realize_atoms, ``Translation.profile_frames_upper, ``achievability_of_frames,
      ``Translation.segment_row, ``Translation.ratio_test, ``Translation.matched_identity,
      ``Translation.frame_bound, ``Translation.frame_loss, ``Translation.word_energy, ``Translation.count_cube,
      ``Translation.decoder_bound, ``Translation.report_join, ``Translation.block_test_capacity,
      ``Translation.prefixWeight_sum, ``Translation.prefix_log_bound,
      ``profile_of_achievability, ``Translation.output_estimate, ``Translation.converse_estimate,
      ``Translation.empirical_output, ``Translation.empirical_pair,
      ``Quadratic.mesh_average, ``Translation.ideal_error,
      ``Translation.grid_average, ``Translation.plain_charge,
      ``Quadratic.raw_integral, ``Quadratic.ideal_integral, ``Quadratic.scaled_ae,
      ``Quadratic.ideal_ae, ``Quadratic.comparison_norm, ``Quadratic.comparison_limit,
      ``Quadratic.box_noise, ``Quadratic.box_regular, ``Profile.taper_divergence,
      ``Profile.taper_error, ``Translation.rotate_sum, ``Translation.changes_total,
      ``Quadratic.output_comparison, ``Quadratic.row_certificate, ``Quadratic.score_identity,
      ``Bridge.typical_outlier, ``Profile.atom_divergence, ``Translation.output_test,
      ``Observation.contracted_divergence, ``Profile.gaussian_certificates, ``Profile.uniform_weak_test,
      ``Translation.alignment_converse, ``Translation.empirical_grid, ``profile_reduction, ``Profile.value_upper, ``Profile.coefficient_lower,
      ``Profile.coefficient_upper, ``Profile.objective_envelope, ``Profile.scaled_info,
      ``Profile.trial_energy, ``Bridge.lemma_bridge, ``Bridge.point_coupling, ``capacity_limit, ``high_deletion_limit,
      ``Profile.value_attained, ``Profile.finite_prior, ``Profile.objective_perturb,
      ``Profile.shifts_metric, ``Profile.signal_distance, ``Profile.alignment_rounding,
      ``Profile.grid_psd, ``Profile.bridge_abs, ``Profile.divergence_lipschitz,
      ``Walsh.symmetric_word, ``Walsh.fourth_null, ``ScalarIntegral.psi_lower,
      ``Translation.agreement, ``Translation.translation_modulus, ``Translation.loss_split,
      ``Translation.glue_loss, ``Translation.masks_first, ``Translation.mask_benchmark,
      ``Quadratic.lemma_tests, ``Quadratic.regular_pieces, ``Quadratic.pair_quad,
      ``Quadratic.centered_flips, ``Quadratic.centered_fair,
      ``Empirical.hilbert_compare, ``Empirical.population_identity, ``Shift.shifted_eq,
      ``Translation.rank_controls, ``Translation.rankLag_metric, ``Translation.rankLag_limit,
      ``Translation.radius_estimate, ``Translation.empirical_bound, ``Translation.budget_bound,
      ``Translation.cost_point, ``Translation.fee_bound, ``Translation.grid_position,
      ``Translation.compare_jump, ``Translation.lossRank_mean, ``Translation.amount_mean,
      ``Translation.jump_bound, ``Translation.prefix_second, ``Translation.residual_estimate,
      ``Translation.mask_coupling, ``Translation.lower_compare, ``Profile.cyclic_intensity,
      ``Profile.assess_lower, ``Profile.assess_upper, ``Translation.alignment_exact,
      ``Observation.effective_replacement, ``Observation.row_weight, ``Observation.vector_realizes,
      ``Observation.compare_finite, ``Observation.word_replacement, ``Observation.averaged_replacement,
      ``Observation.block_replacement, ``Observation.replacement_limit,
      ``endpoint_of_strict, ``endpoint, ``interior_gap, ``common_limit, ``mixture_bound, ``envelope_min,
      ``decimal_bounds, ``paired_lower, ``triangle_width] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
