import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.UniformKernel
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Payoff
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FairRate
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Constants
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Finset Topology
namespace Xor

theorem payoff_limit : Tendsto payoff atTop (𝓝 starRate) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨δ,hδ,hl⟩ := local_error he
  have ht : Tendsto (fun n : ℕ => 1/(2*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with N h hN
  have hsum : ∑ i ∈ range N, (primitive (node N i)-primitive (node N (i+1))) = starRate := by
    rw [sum_range_sub' (fun i => primitive (node N i)),first_node,last_node hN,
      primitive_initial,primitive_final,sub_zero]
  rw [Real.dist_eq,payoff,← hsum,← sum_sub_distrib]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _i ∈ range N, (1/(2*(N:ℝ)))*ε := by
      apply sum_le_sum
      intro i hi
      rw [← node_step N i]
      apply hl _ _ (node_pos N i)
      · apply sub_pos.mp
        rw [node_step]
        positivity
      · exact (node_mono (N:=N) (show i+1 ≤ N from mem_range.mp hi)).trans (last_node hN).le
      · rw [node_step]; exact h
    _ = ε/2 := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
    _ < ε := by linarith

theorem symmetric : (starRate/2,starRate/2,0,0) ∈ closure (⋃ t, C.region t) := by
  have ht := payoff_limit.div_const 2
  refine mem_closure_of_tendsto (ht.prodMk_nhds (ht.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))) ?_
  have hr : starRate ∈ Set.Ioo (0:ℝ) 1 := by
    constructor <;> linarith [star_interval.1,star_interval.2]
  filter_upwards [payoff_limit.eventually (isOpen_Ioo.mem_nhds hr),eventually_gt_atTop 0]
    with N h hN
  exact Set.mem_iUnion.mpr ⟨2*N,attain (by linarith [h.1]) (by linarith [h.2]) (mesh_protocol hN)⟩

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.payoff_limit, ``Xor.symmetric] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
