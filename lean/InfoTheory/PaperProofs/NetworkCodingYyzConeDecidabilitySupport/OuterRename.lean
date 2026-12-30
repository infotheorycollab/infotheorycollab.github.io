import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ArcRename
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Regroup
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EelIdentity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Dag InfoTheory.Problems.NetworkCodingCapacityDecidability
namespace CertIso.Iso
variable {V K W L : ℕ} {N : MultiSourceDAG V K} {M : MultiSourceDAG W L}
variable (h : Iso N M)

variable {x : Finset (idx M) → ℝ} {r : ℝ}

def pull (x : Finset (idx M) → ℝ) (S : Finset (idx N)) := x (S.image h.coord)

lemma pull_outer (hx : x ∈ (system M).outer) : h.pull x ∈ (system N).outer := by
  refine ⟨?_,?_,?_⟩
  · change InAlmostEntropicCone _ (fun A => x (A.image h.coord))
    simpa only [biUnion_singleton] using almost_biUnion hx.1 (fun i => {h.coord i})
  · unfold System.independent pull
    have he := hx.2.1
    unfold System.independent at he
    rw [h.src_image,he,← h.src_image,sum_image h.coord.injective.injOn]
    simp only [image_singleton]
  · intro i hi
    rcases label_cases N i with ⟨k,rfl⟩|⟨a,rfl⟩
    · exact (mem_compl.mp hi (source_label N k)).elim
    have he := hx.2.2 (e M (h.translate a)) (mem_compl.mpr (edge_label _ _))
    change x (insert _ (inputs M _)) = x (inputs M _) at he
    rw [inputs_edge] at he
    change h.pull x (insert _ (inputs N _)) = h.pull x (inputs N _)
    rw [inputs_edge,pull,pull,image_insert,h.coord_e,h.view_image]
    exact he

lemma pull_positive (hx : (system M).positiveRank x r) :
    (system N).positiveRank (h.pull x) r := by
  refine ⟨?_,hx.2.1,?_,?_⟩
  · intro p hp
    obtain ⟨⟨v,i⟩,hvi,rfl⟩ := mem_image.mp hp
    have hv : M.dem (h.vertex v) (h.message i) = true :=
      (h.request v i).mp (mem_filter.mp hvi).2
    change h.pull x (insert (s N i) (view N v)) = h.pull x (view N v)
    rw [pull,pull,image_insert,h.coord_s,h.view_image]
    exact hx.1 _ (mem_image.mpr ⟨(h.vertex v,h.message i),mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩)
  · intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    rw [pull,image_singleton,h.coord_s]
    exact hx.2.2.1 _ (source_label _ _)
  intro i hi
  rcases label_cases N i with ⟨k,rfl⟩|⟨a,rfl⟩
  · exact (mem_compl.mp hi (source_label _ _)).elim
  rw [pull,image_singleton,h.coord_e]
  exact hx.2.2.2 _ (mem_compl.mpr (edge_label _ _))

include h in
theorem outer_rates : (system N).outerRates = (system M).outerRates := by
  ext r
  constructor
  · rintro ⟨x,hx,hp⟩
    exact ⟨_,h.symm.pull_outer hx,h.symm.pull_positive hp⟩
  rintro ⟨x,hx,hp⟩
  exact ⟨_,h.pull_outer hx,h.pull_positive hp⟩

end CertIso.Iso

open Lean in
run_cmd do
  for n in #[``CertIso.Iso.pull_outer, ``CertIso.Iso.pull_positive, ``CertIso.Iso.outer_rates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
