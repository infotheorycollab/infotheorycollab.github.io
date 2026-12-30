import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Operation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Record Filter Topology
variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O] [Nonempty O]
    [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

namespace Channel
variable (C : Channel A B X Y G H O D E)

theorem slack_limit {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i : ℕ => fanoSlack (i+1) r s (e i)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).add
    (he.mul ((rate_limit hr).add (rate_limit hs)))
  simpa only [fanoSlack,actualRate,Nat.cast_add,Nat.cast_one,zero_mul,add_zero] using h

theorem trim_limit {r : ℝ} (hr : 0 ≤ r) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i : ℕ => max 0 (actualRate r (i+1) - e i)) atTop (𝓝 r) := by
  have h := (tendsto_const_nhds (x:=(0:ℝ))).max ((rate_limit hr).sub he)
  simpa only [actualRate,sub_zero,max_eq_right hr] using h

theorem converse : C.capacity ⊆ C.separated := by
  refine closure_minimal ?_ isClosed_closure
  intro x h
  obtain ⟨hr,hs,_,_,δ,ε,e,hd,hk,he,hc⟩ := h
  have hη := slack_limit hr hs he
  refine mem_closure_of_tendsto ((trim_limit hr hη).prodMk_nhds
    ((trim_limit hs hη).prodMk_nhds (hd.prodMk_nhds hk))) ?_
  exact Eventually.of_forall fun i => Set.mem_iUnion.mpr ⟨2*(i+1),C.block_converse (hc i)⟩
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.slack_limit, ``Channel.trim_limit, ``Channel.converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
