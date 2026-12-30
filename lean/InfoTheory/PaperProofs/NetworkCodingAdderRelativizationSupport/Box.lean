import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Rectangle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {k M r : ℕ} [NeZero M]

theorem shift_box (S : Finset (Fin (k+1) → Fin M)) (hr : r ≤ M)
    (he : 2*(Sᶜ.card*r^k) ≤ M^k*M) :
    ∃ (A B : Finset (Fin M)) (g : Fin k → Fin M),
      (M+1)/2 ≤ A.card ∧ B.card = r ∧
      ∀ x ∈ A, ∀ b : Fin k → Fin M, (∀ i, b i ∈ B) → Fin.cons x (b+g) ∈ S := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin M)
  let E := Sᶜ.image e.symm
  obtain ⟨B,_,hb⟩ := exists_subset_card_eq (show r ≤ (univ : Finset (Fin M)).card by simpa)
  let C := Fintype.piFinset (fun _ : Fin k => B)
  have hc : C.card = r^k := by rw [← hb]; exact Fintype.card_piFinset_const B k
  have hE : E.card = Sᶜ.card := card_image_of_injective _ e.symm.injective
  obtain ⟨A,g,ha,h⟩ := rectangle E C (by simpa [hc,hE,Fintype.card_fun] using he)
  refine ⟨A,B,g,by simpa using ha,hb,?_⟩
  intro x hx b ht
  by_contra hn
  apply h x hx b (Fintype.mem_piFinset.mpr ht)
  exact mem_image.mpr ⟨e (x,b+g),mem_compl.mpr hn,e.symm_apply_apply _⟩

open Lean in
run_cmd do
  for n in #[``shift_box] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
