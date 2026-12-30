import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Confusion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}

def Separates (G : IndexCodingInstance n) (enc : (Fin n → A) → B) :=
  ∀ i x y, enc x = enc y → Side G i x y → x i = y i

theorem Separates.count [Fintype A] [Fintype B] {enc : (Fin n → A) → B}
    (h : Separates G enc) : Fintype.card (Fin n → A) ≤ independence G A * Fintype.card B := by
  rw [← card_univ,← card_univ]
  apply card_le_mul_card_image_of_maps_to (f := enc) (fun _ _ => mem_univ _)
  intro b _
  apply Stable.bound
  intro i x hx y hy
  exact h i x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

def viewSet (G : IndexCodingInstance n) (f : TupleOf n t → B)
    (i : Fin n) (b : B) (x : TupleOf n t) (z : TupleOf n t) :=
  f z = b ∧ Side G i x z

def readWord (i : Fin n) (P : TupleOf n t → Prop) : Word t :=
  if h : ∃ z, P z then h.choose i else fun _ => false

theorem Separates.rate [Fintype B] [Nonempty B] {f : TupleOf n t → B}
    (h : Separates G f) (ht : 0 < t) :
    indexCodingBroadcastRate G ≤ log2 (Fintype.card B : ℝ) / t := by
  apply beta_le_of_code G t ht B f (fun i b x => readWord i (viewSet G f i b x))
  · intro i b x y hxy
    apply congrArg (readWord i)
    funext z
    apply propext
    exact ⟨fun a => ⟨a.1,fun j hj => (hxy j hj).symm.trans (a.2 j hj)⟩,
      fun a => ⟨a.1,fun j hj => (hxy j hj).trans (a.2 j hj)⟩⟩
  intro x i
  have he : ∃ z, viewSet G f i (f x) x z := ⟨x,rfl,fun _ _ => rfl⟩
  rw [readWord,dite_eq_left he]
  exact (h i x he.choose he.choose_spec.1.symm he.choose_spec.2).symm

open Lean in
run_cmd do
  for n in #[``Separates, ``Separates.count, ``viewSet, ``readWord, ``Separates.rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
