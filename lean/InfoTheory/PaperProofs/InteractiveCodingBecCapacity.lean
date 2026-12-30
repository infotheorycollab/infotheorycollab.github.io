import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.CapacityBounds
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.CoordinateRate
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Derand
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.DeterministicLinear
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.GenieConverse
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Inversions
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Mod3Sync
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.NoiselessTradeoff
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.OneWayBound
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RevealedLower
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsAch
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsConverse
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsCoupling
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsLemma7Combine
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsMain
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Spectral
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.StoppedMartingale
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TapeReduction
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TranscriptEntropy
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TwoPhaseToggle
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.ZeroErrorFrame

/-! Complete Lean 4 formalization entry point for the non-adaptive interactive
coding capacity of the binary erasure channel: all 20 analytical results
(Theorems 1–7, Proposition 1, Corollary 1, Lemmas 1–11), guarded to depend only
on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

open Filter
open scoped Classical Topology

/-- Lemma 5 for an arbitrary discrete law. The entropy is the supremum of
finite-partition entropies. Exhibit a partition attaining both lower bounds:
retain finitely many singletons and group the complement as one atom. -/
theorem discrete_entropy_partition {α : Type*} (p : α → ℝ)
    (hnn : ∀ a, 0 ≤ p a) (hs : HasSum p 1)
    (m : α) (hm : ∀ a, p a ≤ p m) :
    ∃ (s : Finset α) (P : ProbDist (Option ↥s)), m ∈ s ∧
      (∀ a : ↥s, P.pmf (some a) = p a) ∧ P.pmf none = 1 - ∑ a ∈ s, p a ∧
      1 - p m ≤ shannonEntropy P ∧ phiEnt (1 - p m) ≤ shannonEntropy P := by
  have hpos : 0 < p m := by
    by_contra! hle
    have heq : p = fun _ => 0 := funext fun a => le_antisymm ((hm a).trans hle) (hnn a)
    rw [heq] at hs
    exact one_ne_zero (hs.unique hasSum_zero)
  have ht : Tendsto (fun s : Finset α => ∑ a ∈ s, p a) atTop (𝓝 1) := hs
  obtain ⟨s, hs₁, hs₂⟩ := ((ht.eventually (lt_mem_nhds (show 1 - p m < 1 by linarith))).and
    (eventually_ge_atTop ({m} : Finset α))).exists
  have hm' : m ∈ s := hs₂ (Finset.mem_singleton_self m)
  have hs₃ : ∑ a ∈ s, p a ≤ 1 := sum_le_hasSum s (fun a _ => hnn a) hs
  let f : Option ↥s → ℝ := fun x => Option.elim x (1 - ∑ a ∈ s, p a) (fun a => p a)
  have hf : ∑ x, f x = 1 := by
    rw [Fintype.sum_option]
    change 1 - (∑ a ∈ s, p a) + (∑ a : ↥s, p a) = 1
    rw [← Finset.sum_attach s p]
    change 1 - (∑ a : ↥s, p a) + (∑ a : ↥s, p a) = 1
    ring
  let P : ProbDist (Option ↥s) := ⟨f, by
    rintro (_ | a)
    · exact sub_nonneg.mpr hs₃
    · exact hnn a, hf⟩
  refine ⟨s, P, hm', fun _ => rfl, rfl, ?_⟩
  apply elem_entropy_phi_bound P (some ⟨m, hm'⟩)
  rintro (_ | a)
  · change 1 - (∑ a ∈ s, p a) ≤ p m
    change 1 - p m < ∑ a ∈ s, p a at hs₁
    linarith
  · exact hm a

/-- Lemma 7: a lower bound on a subfamily of relative size w extends
to the entire family at additive cost 1-w. The two z's are the mean
disagreement probabilities on the subfamily and its complement. -/
theorem restore_omitted_blocks {w z z' I I' err : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hz' : z' ∈ Set.Icc (0 : ℝ) 1)
    (hI : 1 - 2 * (binaryEntropy z + z) - err ≤ I) (hI' : 0 ≤ I') :
    let avg := w * z + (1 - w) * z'
    1 - 2 * (binaryEntropy avg + avg) - w * err - (1 - w) ≤
      w * I + (1 - w) * I' := by
  dsimp only
  have hw' := sub_nonneg.mpr hw.2
  have hc := binaryEntropy_concaveOn.2 hz hz' hw.1 hw' (by ring)
  simp only [smul_eq_mul] at hc
  have hp := add_nonneg (binaryEntropy_nonneg hz'.1 hz'.2) hz'.1
  linarith only [hc, mul_le_mul_of_nonneg_left hI hw.1,
    mul_nonneg hw' hp, mul_nonneg hw' hI']

/-- Corollary 1, in units of binary entropy. -/
theorem small_eps_binary_entropy_scaling :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (hε0 : 0 < ε) → (hε1 : ε ≤ 1) → ε < ε₀ →
      (5e-4 / 3 : ℝ) * binaryEntropy ε ≤ 1 - privateCapacity ε hε0.le hε1 ∧
      1 - privateCapacity ε hε0.le hε1 ≤ 24 * binaryEntropy ε := by
  obtain ⟨e, he, h⟩ := small_eps_exact_scaling
  refine ⟨min e (1/2), lt_min he (by norm_num), ?_⟩
  intro ε hε0 hε1 hε
  obtain ⟨hl, hu⟩ := h ε hε0 hε1 (lt_of_lt_of_le hε (min_le_left _ _))
  have hhalf := lt_of_lt_of_le hε (min_le_right _ _)
  have ht : 0 < 1 - ε := by linarith
  have hln : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln2 : 1 / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1
    norm_num
  have hle : Real.log ε ≤ -Real.log 2 := by
    have h' := Real.log_le_log hε0 hhalf.le
    rwa [one_div, Real.log_inv] at h'
  have htail : -(1 - ε) * Real.log (1 - ε) ≤ ε := by
    have h' := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht) ht.le
    rw [mul_sub, mul_inv_cancel₀ ht.ne'] at h'
    linarith
  have htail' := mul_nonpos_of_nonneg_of_nonpos ht.le (Real.log_nonpos ht.le (by linarith))
  have hx : ε * Real.logb 2 (1 / ε) ≤ binaryEntropy ε ∧
      binaryEntropy ε ≤ 3 * (ε * Real.logb 2 (1 / ε)) := by
    unfold binaryEntropy negPLogP log2 Real.logb
    simp only [ite_eq_right (not_le.mpr hε0), ite_eq_right (not_le.mpr ht), one_div, Real.log_inv]
    constructor <;> field_simp <;>
      linarith only [htail', htail, mul_le_mul_of_nonneg_left hle hε0.le,
        mul_le_mul_of_nonneg_left hln2 hε0.le]
  constructor <;> linarith only [hl, hu, hx.1, hx.2]

run_cmd do
  for result in #[
      -- Lemma 1 (Genie reduction)
      ``OrderedStrategy.run_castSucc, ``OrderedStrategy.run_castLE,
      ``OrderedStrategy.run_last, ``NoiselessStrategy.trace_unique,
      ``fixed_mask_simulation, ``genie_reduction, ``tree_transcript,
      -- Lemma 2 (Spectral bound on expected run count)
      ``meanLast_snoc, ``meanLast_zero, ``meanRuns_snoc, ``meanRuns_zero,
      ``spectral_run_bound, ``maskExpect_snoc, ``inversion_count,
      -- Theorem 1 (Noiseless run-length trade-off for π_tree)
      ``NoiselessStrategy.transcript_follows, ``NoiselessStrategy.prefix_rectangle,
      ``AlternatingProtocol.prefix_castLE, ``AlternatingProtocol.transcript_step,
      ``AlternatingProtocol.noiseless_transcript, ``AlternatingProtocol.prefix_rectangle,
      ``simultaneous_prefix_rectangle, ``noiseless_single_threshold_tradeoff,
      ``noiseless_run_length_tradeoff,
      -- Theorem 2 (Universal genie converse & revealed-pattern separation)
      ``PrivateSimulation.error_toRevealed, ``private_le_revealed,
      ``revealedRunCode_error, ``revealedAchievable_of_lt,
      ``revealed_capacity_lower, ``universal_genie_converse,
      -- Lemmas 3–8 (Small-ε non-feedback converse building blocks)
      ``fullOffPathWasteA_eq_condMutualInfo, ``fullOffPathWasteB_eq_condMutualInfo,
      ``noiseless_full_offPath_budgets, ``global_entropy_and_full_offpath_budgets,
      ``schedule_rigidity,
      ``elem_entropy_phi_bound, ``discrete_entropy_partition,
      ``disjoint_block_coupling, ``coupling_no_feedback_agreement,
      ``no_short_window_fec_exact,
      ``cutIdx_world01_eq, ``cutIdx_eq_of_prefix_transcript_eq, ``lemma7_avg_world1_mi,
      ``goodBlocksSafe_card_ge, ``restore_omitted_blocks,
      ``stopped_prefix_mutualInfo_le, ``stopped_prefix_minority_sum_ge,
      -- Theorem 3 (Small-ε non-feedback converse)
      ``small_eps_non_feedback_converse,
      -- Lemmas 9–11 & Theorem 4 (Self-contained small-ε achievability)
      ``hoeffding_mask_derandomization,
      ``zero_error_frame_invariant,
      ``mod3_init_invariant, ``mod3_sync_step,
      ``small_eps_achievability,
      -- Corollary 1 (Exact small-ε scaling)
      ``small_eps_exact_scaling, ``small_eps_binary_entropy_scaling,
      -- Theorem 5 (Private-coin two-phase toggle achievability)
      ``two_phase_toggle_achievability,
      -- Theorem 6 (Existence & bounds on high-erasure limit)
      ``finite_tape_reduction, ``OrderedStrategy.run_pullback,
      ``OrderedStrategy.outputs_pullback, ``PrivateSimulation.fixed_pullback,
      ``tree_simulation, ``privateAchievable_iff, ``allErased_law,
      ``discardRate_valid, ``virtual_erasures_iid, ``blockSlot_index,
      ``slotBlock_blockSlot, ``blockSlot_before, ``readCopies_none,
      ``readCopies_repeated, ``OrderedStrategy.observation,
      ``OrderedStrategy.repeat_outputs, ``equal_laws, ``map_equiv_pmf,
      ``physical_blocks, ``coordinate_product_law, ``independent_map_pmf,
      ``map_product, ``listener_coins_iid, ``effective_mask_law, ``repeat_error,
      ``achievable_repetition, ``privateCapacity_repetition,
      ``repeats_pos_erasure, ``repeats_bounds, ``repeats_tendsto,
      ``high_erasure_limit_analytic, ``exchange_even, ``exchange_odd,
      ``exchange_alice_count, ``exchange_bob_count,
      ``exchange_joint_count_alice, ``exchange_joint_count_bob,
      ``audible_total, ``card_indicator, ``exchangeFailure_expectation,
      ``exchangeFailure_nonneg, ``exchange_delivery_bound, ``mean_delivered,
      ``exchange_finite_bound, ``achievable_le_delivery, ``capacity_le_delivery,
      ``high_erasure_limit_of_oneWay_bound, ``high_erasure_limit,
      ``genieBeta_pos, ``genieBeta_decimal, ``high_erasure_interval,
      ``high_erasure_capacity_ratio,
      -- Proposition 1 (Rare-delivery non-speculative signaling barrier)
      ``CoordinateType.non_speculative_bound, ``CoordinateType.toggle_type,
      ``CoordinateType.fair_phase_law, ``CoordinateType.alternating_coordinate_rate,
      -- Theorem 7 (Deterministic speculative linear code analytic formula & Poisson limit)
      ``detCapacity_le_privateCapacity, ``det_spec_exp_achievability, ``detSpecRate_le_detCapacity,
      ``detCapacity_poisson_liminf,
      -- Supporting tree & revealed-run lemmas
      ``delivered_snoc, ``SlotPlan.outputs, ``runStartSlots_count, ``runStartSlots_sorted,
      ``runStartSlots_alternates, ``runStartSlots_delivered, ``plan_of_run_count,
      ``maskVariance_snoc, ``maskVariance_bounded, ``maskLowerTail_le_variance,
      ``runCount_boundedDifferences, ``runCount_variance, ``alternating_mean_lower,
      ``tree_path_label_conditions, ``pathNode_outside_sibling, ``siblingSubtrees_disjoint,
      ``tree_fixed_label_probability, ``tree_uniform_transcript, ``tree_transcript_given_bob,
      ``tree_transcript_given_alice, ``condEntropy_flat, ``tree_path_entropy_given_bob,
      ``tree_path_entropy_given_alice, ``tree_path_entropy_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
