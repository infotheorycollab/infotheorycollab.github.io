import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedPath
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget
namespace Lifted
variable {n : ℕ} [NeZero n]

open Fragment Chain
variable (w : Label n → ℕ)


def originals := univ.biUnion (S w)
def auxiliary := univ.biUnion (fun A => univ.biUnion (R w A))
def sources := originals w ∪ auxiliary w

theorem join_all {ι : Type} (T : Finset ι) (f : ι → Block (nodes w))
    (U : Block (nodes w)) (h : ∀ i ∈ T, Derive (graph w) U (f i)) :
    Derive (graph w) U (T.biUnion f) := by
  induction T using Finset.induction_on with
  | empty => simpa using (Derive.subset (G:=graph w) (empty_subset U))
  | @insert i T hi ih =>
    rw [biUnion_insert]
    exact .pair (h _ (mem_insert_self _ _)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem know (A : Part n) : S w A ⊆ originals w :=
  fun _ h => mem_biUnion.mpr ⟨A,mem_univ _,h⟩

private theorem subset_double {ι β : Type} [Fintype ι] [DecidableEq β]
    (d : ι → ℕ) (f : ∀ a, Fin (d a) → Finset β) (T : Finset β) (a : ι) (i : Fin (d a)) :
    f a i ⊆ T ∪ univ.biUnion (fun b => univ.biUnion (f b)) :=
  fun _ h => mem_union_right _ (mem_biUnion.mpr
    ⟨a,mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,h⟩⟩)

theorem know_aux (A : Part n) (i : Fin (steps A)) : R w A i ⊆ sources w :=
  subset_double steps (R w) (originals w) A i

theorem send (x : Sig n)
    (h : ∀ l ∈ inputs x, Derive (graph w) (originals w) (block w (old l))) :
    Derive (graph w) (originals w) (block w (old (sig x))) := by
  refine Derive.trans ?_ (readout w (old (sig x)))
  apply join_all
  intro i hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp (show i ∈ (inputs x).image old from hi)
  exact h l hl

theorem know_v (i : Fin n) :
    Derive (graph w) (originals w) (block w (old (sig (.v i)))) := by
  apply send
  intro l h
  simp only [inputs,mem_singleton] at h
  subst l
  exact .subset (know w _)

theorem know_old (l : Label n) :
    Derive (graph w) (originals w) (block w (old l)) := by
  cases l with
  | inl A => exact .subset (know w A)
  | inr x =>
    apply send
    intro l h
    cases x <;> simp only [inputs,vs,mem_insert,mem_image,mem_singleton] at h
    all_goals first
      | (obtain rfl := h; exact .subset (know w _))
      | (obtain ⟨i,_,rfl⟩ := h; exact know_v w i)
      | (rcases h with rfl|⟨i,_,rfl⟩
         · exact .subset (know w _)
         · exact know_v w i)

theorem know_sink (p : Sink n) : Derive (graph w) (originals w) (heard w p) := by
  apply join_all
  intro x hx
  obtain ⟨l,_,rfl⟩ := mem_image.mp (show x ∈ (side p).image old from hx)
  exact know_old w l

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.join_all, ``Lifted.know, ``Lifted.know_aux, ``Lifted.send, ``Lifted.know_v, ``Lifted.know_old, ``Lifted.know_sink] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
