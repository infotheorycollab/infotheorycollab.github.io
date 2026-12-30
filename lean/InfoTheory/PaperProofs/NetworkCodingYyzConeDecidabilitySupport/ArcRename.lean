import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertIso
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.DagSystem
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Dag InfoTheory.Problems.NetworkCodingCapacityDecidability
namespace CertIso.Iso
variable {V K W L : ℕ} {N : MultiSourceDAG V K} {M : MultiSourceDAG W L}
variable (h : Iso N M)

def translate (a : Arc N) : Arc M :=
  ⟨toLex (h.vertex (tail N a),h.vertex (tip N a)),mem_filter.mpr
    ⟨mem_univ _,(h.link _ _).mp (mem_filter.mp a.property).2⟩⟩

lemma roundtrip (a : Arc N) : h.symm.translate (h.translate a) = a := by
  apply Subtype.ext
  apply ofLex.injective
  exact Prod.ext (h.vertex.symm_apply_apply _) (h.vertex.symm_apply_apply _)

def arcs : Arc N ≃ Arc M where
  toFun := h.translate
  invFun := h.symm.translate
  left_inv := h.roundtrip
  right_inv := h.symm.roundtrip

def coord : idx N ≃ idx M :=
  (label N).symm.trans ((Equiv.sumCongr h.message h.arcs).trans (label M))

lemma coord_s (i : Fin K) : h.coord (s N i) = s M (h.message i) := by
  simp [coord,s]

lemma coord_e (a : Arc N) : h.coord (e N a) = e M (h.translate a) := by
  simp [coord,e,arcs]
  rfl

lemma src_image : (system N).src.image h.coord = (system M).src := by
  change (univ.image (s N)).image _ = univ.image (s M)
  rw [image_image,show h.coord ∘ s N = s M ∘ h.message from funext h.coord_s,
    ← image_image,image_univ_of_surjective h.message.surjective]

lemma view_image (v : Fin V) : (view N v).image h.coord = view M (h.vertex v) := by
  ext j
  obtain ⟨i,rfl⟩ := h.coord.surjective j
  simp only [mem_image,h.coord.injective.eq_iff,exists_eq_right]
  rcases label_cases N i with ⟨k,rfl⟩|⟨a,rfl⟩
  · rw [h.coord_s,sees_source,sees_source,h.origin,h.vertex.injective.eq_iff]
  rw [h.coord_e,sees_edge,sees_edge]
  exact h.vertex.injective.eq_iff.symm

end CertIso.Iso

open Lean in
run_cmd do
  for n in #[``CertIso.Iso.roundtrip, ``CertIso.Iso.coord_s, ``CertIso.Iso.coord_e, ``CertIso.Iso.src_image, ``CertIso.Iso.view_image] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
