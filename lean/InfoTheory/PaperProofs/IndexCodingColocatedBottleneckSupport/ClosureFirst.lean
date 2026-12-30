import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.GroupAchieve
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Point
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open IC Filter Topology
namespace Region
variable {n : ℕ} (G : IndexCodingInstance n) {h : Space (n+1)}

theorem fixed_nonempty : (fixed G).Nonempty := by
  obtain ⟨b,M,hb,hm,_,f,hf⟩ := find_separator G (lt_add_one _)
  obtain ⟨x,hx,_⟩ := code_point G hb hm hf
  exact ⟨x,hx⟩

theorem minimum_upper :
    ∃ x ∈ fixed G, costY x ≤ indexCodingBroadcastRate G := by
  have hc : Continuous (costY (n:=n)) := continuous_apply _
  obtain ⟨x,hx,hmin⟩ := (compact_fixed G).exists_isMinOn (fixed_nonempty G) hc.continuousOn
  refine ⟨x,hx,le_of_not_gt ?_⟩
  intro hh
  obtain ⟨b,M,hb,hm,hv,f,hf⟩ := find_separator G hh
  obtain ⟨y,hy,he⟩ := code_point G hb hm hf
  exact (not_lt_of_ge (hmin hy)) (he.trans_lt hv)

theorem minimum_lower (d : InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density (n+1)) (hf : h ∈ free G) :
    indexCodingBroadcastRate G ≤ costY h := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [beta_edgeless G (fun i => Fin.elim0 i),Nat.cast_zero]
    have hp := Known.almostEntropic_isPolymatroid hf.1
    exact hp.1.ge.trans (hp.2.1 _ _ (empty_subset _))
  exact Region.achieved G hn d hf

theorem closure_first (d : InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density (n+1)) :
    (fixed G).Nonempty ∧ IsCompact (fixed G) ∧ Convex ℝ (fixed G) ∧
    (capped G).Nonempty ∧ IsCompact (capped G) ∧ Convex ℝ (capped G) ∧
    IsLeast (costY '' fixed G) (indexCodingBroadcastRate G) ∧
    IsLeast (costY '' free G) (indexCodingBroadcastRate G) := by
  obtain ⟨x,hx,he⟩ := minimum_upper G
  have e := le_antisymm he (minimum_lower G d hx.1)
  refine ⟨⟨x,hx⟩,compact_fixed G,convex_fixed G,⟨x,fixed_sub G hx⟩,compact_capped G,
    convex_capped G,⟨⟨x,hx,e⟩,?_⟩,⟨⟨x,hx.1,e⟩,?_⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact minimum_lower G d hy.1
  rintro _ ⟨y,hy,rfl⟩
  exact minimum_lower G d hy

end Region

open Lean in
run_cmd do
  for n in #[``Region.fixed_nonempty, ``Region.minimum_upper, ``Region.minimum_lower, ``Region.closure_first] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
