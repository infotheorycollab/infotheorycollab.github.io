import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenFlatten
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open Dag

variable (h : Space (width g)) (r δ : ℝ)
lemma requests_iff :
    (∀ v < vertices g, ∀ i < CertRec.sources g, demand g v i → holds g h δ v i) ↔
      ∀ p ∈ (system (net g)).demands, h (insert p.1 p.2) ≤ h p.2 + δ := by
  constructor
  · intro H p hp
    obtain ⟨⟨v,i⟩,hi,rfl⟩ := mem_image.mp hp
    exact (holds_iff g h δ v (s (net g) i)).mp
      (H v v.isLt i i.isLt (of_decide_eq_true (mem_filter.mp hi).2))
  intro H v hv i hi hvi
  let w : Fin (vertices g) := ⟨v,hv⟩
  let j : Fin (CertRec.sources g) := ⟨i,hi⟩
  apply (holds_iff g h δ w (s (net g) j)).mpr
  exact H _ (mem_image.mpr ⟨(w,j),mem_filter.mpr ⟨mem_univ _,decide_eq_true hvi⟩,rfl⟩)

def flat :=
  (∑ i ∈ range (CertRec.sources g), h (single g i)) ≤
    h (bitset (width g) (fun i => i < CertRec.sources g)) + δ ∧
  (∀ u < vertices g, ∀ v < vertices g, live g u v → holds g h δ u (slot g u v)) ∧
  (∀ v < vertices g, ∀ i < CertRec.sources g, demand g v i → holds g h δ v i) ∧
  (∀ i < CertRec.sources g, r ≤ h (single g i) + δ) ∧
  (∀ u < vertices g, ∀ v < vertices g, live g u v → h (single g (slot g u v)) ≤ 1 + δ)

theorem flat_iff : flat g h r δ ↔ (system (net g)).screen r h δ := by
  rw [flat,System.screen,src_sum,src_eq,requests_iff]
  refine and_congr Iff.rfl (and_congr (for_edges g _ _ ?_)
    (and_congr Iff.rfl (and_congr (for_sources g _ _ ?_) (for_edges g _ _ ?_))))
  · intro a
    rw [slot_eq,holds_iff]
    change _ ↔ h (insert _ (inputs (net g) _)) ≤ h (inputs (net g) _) + δ
    rw [inputs_edge]
  · intro i
    rw [show single g i.val = _ from single_eq g (s (net g) i)]
  · intro a
    rw [slot_eq,single_eq]

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.requests_iff, ``Screening.flat_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
