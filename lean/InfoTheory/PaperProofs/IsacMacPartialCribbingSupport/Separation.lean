import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.BlockLimit
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Dense
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Converse
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CloudBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Filter Topology
variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O] [Nonempty O]
  [Nonempty X] [Nonempty Y] [Nonempty D] [Nonempty E]
namespace Channel
variable (C : Channel A B X Y G H O D E)

open Packing Sensing
variable [Nonempty A] [Nonempty B] [Fintype D] [Fintype E] {W : ℝ}

theorem interior_codes
    (hsrc : sourceCoding C.a C.b C.d C.e) (hW : 0 ≤ W)
    (hd : ∀ i j w, C.d i j w ∈ Set.Icc 0 W) (he : ∀ i j w, C.e i j w ∈ Set.Icc 0 W) :
    C.interiorRates ⊆ C.capacity := by
  rintro x ⟨k,z,U,hp,hx⟩
  obtain ⟨r,hr,s,hs,t,ht,hm⟩ := arrange C U hx
  have hlim : Tendsto (raiseLoss x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have hc : Continuous (raiseLoss x) := by unfold raiseLoss; fun_prop
    have h0 : raiseLoss x 0 = x := by simp [raiseLoss]
    simpa only [ContinuousWithinAt,h0] using hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,hm.filter_mono nhdsWithin_le_nhds] with η hη hmargin
  obtain ⟨l,hl⟩ := pack C.a C.b C.d C.e hsrc hp (show 0 < η from hη)
  refine mem_closure_of_tendsto (operating_limit l W η x) (Eventually.of_forall fun b => ?_)
  exact C.fixed_blocks U hr hs (protocol_budget hp) hmargin ht hη hl hx.2.2.1 hx.2.2.2.1
    (fun i j w => (hd i j w).1) (fun i j w => (he i j w).1) hW
    (fun i j w => (abs_of_nonneg (hd i j w).1).trans_le (hd i j w).2)
    (fun i j w => (abs_of_nonneg (he i j w).1).trans_le (he i j w).2)
    (Nat.le_succ _) (by omega)

/-- Separation for deterministic partial cribbing, using only the cited
interactive source coding theorem as the external coding input. -/
theorem separation
    (hsrc : sourceCoding C.a C.b C.d C.e) (hW : 0 ≤ W)
    (hd : ∀ i j w, C.d i j w ∈ Set.Icc 0 W) (he : ∀ i j w, C.e i j w ∈ Set.Icc 0 W) :
    C.capacity = C.separated := by
  refine Set.Subset.antisymm C.converse (closure_minimal ?_ isClosed_closure)
  apply Set.iUnion_subset
  intro t
  exact C.strict_dense.trans (closure_minimal (C.interior_codes hsrc hW hd he) isClosed_closure)
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.interior_codes, ``Channel.separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
