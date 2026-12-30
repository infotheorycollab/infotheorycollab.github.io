import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColColor
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open Dag Expansion

lemma source_rows : ((system (dag w)).src.biUnion (color w)) =
    rows w (univ.image src) := by
  ext z
  rw [mem_rows,mem_biUnion]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨A,k⟩,rfl⟩ := (frag w).surjective i
    rw [color_src,mem_singleton] at hz
    subst z
    exact mem_image_of_mem _ (mem_univ A)
  · rcases z with ⟨l,k⟩
    intro hl
    change l ∈ univ.image src at hl
    obtain ⟨A,_,rfl⟩ := mem_image.mp hl
    exact ⟨_,source_label _ (frag w ⟨A,k⟩),by rw [color_src];exact mem_singleton_self _⟩

lemma singleton_source {i} (hi : i ∈ (system (dag w)).src) :
    ∃ z, color w i = {z} := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨A,k⟩,rfl⟩ := (frag w).surjective j
  exact ⟨_,color_src w A k⟩

lemma classify_edge {i} (hi : i ∈ (system (dag w)).edges) :
    ∃ u v, ∃ a : Link w u v, i = e (dag w) (arc w a) := by
  rcases label_cases (dag w) i with ⟨j,rfl⟩|⟨a,rfl⟩
  · exact (mem_compl.mp hi (source_label _ _)).elim
  obtain ⟨u,hu⟩ := (number w).surjective (tail (dag w) a)
  obtain ⟨v,hv⟩ := (number w).surjective (tip (dag w) a)
  have he : (dag w).adj (tail (dag w) a) (tip (dag w) a) = true :=
    (mem_filter.mp a.property).2.2
  rw [← hu,← hv,adj] at he
  refine ⟨u,v,he,congrArg (e (dag w)) (Subtype.ext ?_)⟩
  exact ofLex.injective (Prod.ext hu.symm hv.symm)

lemma singleton_edge {i} (hi : i ∈ (system (dag w)).edges) : ∃ z, color w i = {z} := by
  obtain ⟨u,v,a,rfl⟩ := classify_edge w hi
  cases a with
  | send a ha => exact ⟨_,color_send w a ha⟩
  | recv a ha => exact ⟨_,color_recv w a ha⟩

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.source_rows, ``Gadget.Col.singleton_source, ``Gadget.Col.classify_edge, ``Gadget.Col.singleton_edge] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
