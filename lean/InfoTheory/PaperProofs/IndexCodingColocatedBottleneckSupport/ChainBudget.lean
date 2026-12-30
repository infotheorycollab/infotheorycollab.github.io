import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainCut
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}

/-- Supply all auxiliary sources except the current one, replaced by its
bottleneck. For the first receiver supply all auxiliary sources unchanged.
The same submodular inequality handles both choices. -/
theorem replace (hp : IsPolymatroid n h) (X U S R W : Finset (Fin n))
    (ho : Recovers h X (U ∪ S)) (ha : Recovers h (U ∪ W) (S ∪ R)) :
    h (U ∪ S) - h U ≤ h X + h W - h (X ∪ R) := by
  let L := X ∪ (U ∪ S)
  let K := (U ∪ W) ∪ (S ∪ R)
  have hs := hp.2.2 L K
  have hl : X ∪ R ⊆ L ∪ K := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ (mem_union_left _ h)
    exact mem_union_right _ (mem_union_right _ (mem_union_right _ h))
  have hk : U ∪ S ⊆ L ∩ K := by
    apply subset_inter subset_union_right
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ (mem_union_left _ h)
    exact mem_union_right _ (mem_union_left _ h)
  have he : h L = h X := ho
  have hf : h K = h (U ∪ W) := ha
  linarith only [hp.2.1 _ _ hl,hp.2.1 _ _ hk,hs,he,hf,subadd hp U W]

theorem budget {ι : Type} (hp : IsPolymatroid n h)
    (labels : ι → Finset (Fin n)) (w : ι → ℝ) (I : Finset ι)
    (hw : ∀ i ∈ I, h (labels i) ≤ w i) :
    h (I.biUnion labels) ≤ ∑ i ∈ I, w i := by
  induction I using Finset.induction_on with
  | empty => simp [hp.1]
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (subadd hp _ _).trans (add_le_add (hw i (mem_insert_self _ _))
      (ih (fun j hj => hw j (mem_insert_of_mem hj))))

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.replace, ``Chain.budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
