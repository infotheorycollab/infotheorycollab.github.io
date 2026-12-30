import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorCapacity
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Sharp
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Activation
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Relaxed
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LlloyInner
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LlloyOuter
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorSingleProof
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorPublicMain
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Supplement
import Lean.Util.CollectAxioms

/-!
Partial-cribbing separation, the XOR–AND capacity, and the k-use causal-strategy
inner and outer bounds of Liu et al. and Kobayashi et al. (Theorems 1–3 and Lemma 1).
The Ma–Ishwar source coding and LLLOY superchannel coding inputs are explicit.
-/
noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Set

/-- Maximum for the zero-loss slice of the XOR outer bound. -/
theorem outer_maximum :
    (1/2,1/2) ∈ Xor.outer ∧ IsGreatest {r : ℝ | ∃ x ∈ Xor.outer, r = x.1+x.2} 1 := by
  have h := (Xor.outer_triangle (1/2) (1/2)).mpr (by norm_num)
  refine ⟨h,⟨_,h,by norm_num⟩,?_⟩
  rintro _ ⟨⟨a,b⟩,hab,rfl⟩
  exact ((Xor.outer_triangle a b).mp hab).2.2

open Lean in
run_cmd do
  for n in #[
    ``Channel.separation, ``Channel.region_bounded, ``Channel.converse,
    ``continuous_F, ``linear, ``smooth, ``dd, ``curvature_bound, ``tangent, ``sharp,
    ``Xor.exact_capacity, ``Xor.fixed_turns, ``Xor.vacuous, ``star_interval,
    ``Xor.symmetric, ``Xor.unbounded_turns, ``Xor.payoff_limit,
    ``Xor.active_bound, ``Xor.one_use_bound, ``Xor.one_use_max, ``outer_maximum,
    ``Xor.exact_genie, ``Xor.and_code, ``Xor.relaxed_inclusion, ``Xor.relaxed_gap,
    ``Strategy.Experiment.reduce_code, ``Strategy.exhaustion,
    -- Handover Item 1: k-use strategy superchannel
    ``GeneralChannel.experiment, ``GeneralChannel.nonempty_experiment,
    ``GeneralChannel.limited_experiment, ``GeneralChannel.reset_experiment,
    -- Handover Item 2: operational capacity-distortion equivalence
    ``GeneralChannel.realizes_iff_experiment, ``GeneralChannel.capacity_eq_operational,
    -- Handover Item 3 / Theorem 3(c): LLLOY inner bound and strategy exhaustion
    ``GeneralChannel.LlloyLaw.plain_tests, ``GeneralChannel.llloyTests_plain,
    ``GeneralChannel.Adaptive.unroll_pmf, ``GeneralChannel.Adaptive.error_eq,
    ``GeneralChannel.Adaptive.lossL_eq, ``GeneralChannel.Adaptive.lossR_eq,
    ``GeneralChannel.Adaptive.scaled_blocks, ``GeneralChannel.Adaptive.achievable_operational,
    ``GeneralChannel.exhaustion_llloy,
    -- Handover Item 4 / Theorem 3(b): k-use LLLOY public-test inclusion and quantitative gap
    ``Xor.publicTestsOfLlloy_eq, ``Xor.llloy_inclusion, ``Xor.llloy_gap,
    -- Handover Item 5 / Theorem 3(a) inner: single-use LLLOY Fano bound and maximum
    ``Xor.echo_origin_mem_llloy, ``Xor.llloy1_single,
    ``Xor.llloy_one_fano, ``Xor.llloy_one_max,
    -- Handover Item 6 / Theorem 3(a) outer: LLLOY Thm. 3 and KHKC Thm. 1 outer bounds
    ``Xor.llloyOuterZero_eq_outer, ``Xor.khkcOuterZero_eq_outer,
    ``Xor.llloyOuter_max, ``Xor.khkcOuter_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
