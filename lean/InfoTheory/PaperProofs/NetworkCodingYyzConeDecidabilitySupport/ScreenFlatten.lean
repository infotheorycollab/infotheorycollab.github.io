import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenView
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Screen
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open Dag

def single (i : ℕ) := bitset (width g) (fun j => j = i)
def observed (v : ℕ) := bitset (width g) (sees g v)
def added (v i : ℕ) := bitset (width g) (fun j => j = i ∨ sees g v j)

def holds (h : Space (width g)) (δ : ℝ) (v i : ℕ) :=
  h (added g v i) ≤ h (observed g v) + δ

lemma single_eq (i : idx (net g)) : single g i.val = {i} := by
  ext j
  rw [single,mem_bitset,mem_singleton,Fin.ext_iff]

lemma holds_iff (h : Space (width g)) (δ : ℝ) (v : Fin (vertices g)) (i : idx (net g)) :
    holds g h δ v.val i.val ↔
      h (insert i (view (net g) v)) ≤ h (view (net g) v) + δ := by
  have ha : added g v.val i.val = insert i (view (net g) v) := by
    ext j
    rw [added,mem_bitset,sees_iff g v j,mem_insert,Fin.ext_iff]
  rw [holds,observed,ha,local_eq]

lemma src_sum (h : Space (width g)) :
    (∑ i ∈ range (CertRec.sources g), h (single g i)) =
      ∑ i ∈ (system (net g)).src, h {i} := by
  rw [← Fin.sum_univ_eq_sum_range]
  change _ = ∑ i ∈ univ.image (s (net g)), h {i}
  rw [sum_image (show Function.Injective (s (net g)) from
    (label (net g)).injective.comp Sum.inl_injective).injOn]
  exact sum_congr rfl fun i _ => congrArg h (single_eq g (s (net g) i))

lemma for_sources (P : idx (net g) → Prop) (Q : ℕ → Prop)
    (hp : ∀ i : Fin (CertRec.sources g), Q i.val ↔ P (s (net g) i)) :
    (∀ i < CertRec.sources g, Q i) ↔ (∀ i ∈ (system (net g)).src, P i) := by
  constructor
  · intro h i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (hp j).mp (h j j.isLt)
  exact fun h i hi => (hp ⟨i,hi⟩).mpr (h _ (source_label _ _))

lemma for_edges (P : idx (net g) → Prop) (Q : ℕ → ℕ → Prop)
    (hp : ∀ a, Q (tail (net g) a).val (tip (net g) a).val ↔ P (e (net g) a)) :
    (∀ u < vertices g, ∀ v < vertices g, live g u v → Q u v) ↔
      (∀ i ∈ (system (net g)).edges, P i) := by
  constructor
  · intro h i hi
    rcases label_cases (net g) i with ⟨j,rfl⟩|⟨a,rfl⟩
    · exact (mem_compl.mp hi (source_label _ j)).elim
    exact (hp a).mp (h _ (tail _ a).isLt _ (tip _ a).isLt (arc_live g a))
  exact fun h u hu v hv hl => (hp (arc g (u:=⟨u,hu⟩) (v:=⟨v,hv⟩) hl)).mpr
    (h _ (mem_compl.mpr (edge_label _ _)))

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.single_eq, ``Screening.holds_iff, ``Screening.src_sum, ``Screening.for_sources, ``Screening.for_edges] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
