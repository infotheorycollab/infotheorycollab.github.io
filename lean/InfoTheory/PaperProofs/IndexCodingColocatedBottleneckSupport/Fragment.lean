import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Dependence
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
namespace Fragment
variable {ι : Type} [Fintype ι] (w : ι → ℕ)

abbrev Atom := Σ i, Fin (w i)
abbrev size := Fintype.card (Atom w)
abbrev idx := Fintype.equivFin (Atom w)
def owner (x : Fin (size w)) := ((idx w).symm x).1
def one (i : ι) := univ.filter (fun x => owner w x = i)
def many (A : Finset ι) := A.biUnion (one w)

@[simp] theorem mem_one {i : ι} {x : Fin (size w)} : x ∈ one w i ↔ owner w x = i := by
  simp [one]

theorem one_size (i : ι) : (one w i).card = w i := by
  let f : Fin (w i) → Fin (size w) := fun j => idx w ⟨i,j⟩
  have hi : Function.Injective f := by
    intro a b e
    simpa using (idx w).injective e
  have he : one w i = univ.image f := by
    ext x
    obtain ⟨⟨a,b⟩,rfl⟩ := (idx w).surjective x
    rw [mem_one]
    simp only [mem_univ,true_and,owner,Equiv.symm_apply_apply,mem_image]
    constructor
    · rintro rfl
      exact ⟨b,rfl⟩
    rintro ⟨j,hj⟩
    exact congrArg Sigma.fst ((idx w).injective hj).symm
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

@[simp] theorem mem_many {A : Finset ι} {x : Fin (size w)} :
    x ∈ many w A ↔ owner w x ∈ A := by simp [many]

theorem sep {i j : ι} (hne : i ≠ j) : Disjoint (one w i) (one w j) := by
  exact disjoint_left.mpr fun _ hi hj => hne ((mem_one w).mp hi |>.symm.trans ((mem_one w).mp hj))

theorem many_size (A : Finset ι) : (many w A).card = ∑ i ∈ A, w i := by
  unfold many
  rw [card_biUnion (fun _ _ _ _ h => sep w h)]
  simp only [one_size]

structure Rules (ι : Type) where
  see : ι → Finset ι
  loop : ∀ i, i ∉ see i

def graph (R : Rules ι) : IndexCodingInstance (size w) where
  sideInfo x y := owner w y ∈ R.see (owner w x)
  irrefl x := R.loop _

theorem dependency (R : Rules ι) (i : ι) :
    Chain.Derive (graph w R) (many w (R.see i)) (one w i) := by
  apply Chain.Derive.localEdge
  intro x hx y hy
  have h : owner w y ∈ R.see (owner w x) := hy
  rw [(mem_one w).mp hx] at h
  exact (mem_many w).mpr h

end Fragment

open Lean in
run_cmd do
  for n in #[``Fragment.one_size, ``Fragment.mem_many, ``Fragment.sep, ``Fragment.many_size, ``Fragment.graph, ``Fragment.dependency] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
