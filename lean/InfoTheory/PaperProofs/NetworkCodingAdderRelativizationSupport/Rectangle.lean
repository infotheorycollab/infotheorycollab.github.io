import Mathlib.Data.Fintype.Prod
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.ShiftAverage
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {α G : Type} [AddCommGroup G] [Fintype G] [Fintype α]

theorem rectangle (E : Finset (α × G)) (B : Finset G)
    (he : 2*(E.card*B.card) ≤ Fintype.card G * Fintype.card α) :
    ∃ (A : Finset α) (g : G), (Fintype.card α + 1)/2 ≤ A.card ∧
      ∀ x ∈ A, ∀ b ∈ B, (x,b+g) ∉ E := by
  obtain ⟨g,h⟩ := few_hits E B he
  refine ⟨((hits E B g).image Prod.fst)ᶜ,g,?_,?_⟩
  · rw [card_compl]
    have hc : ((hits E B g).image Prod.fst).card ≤ (hits E B g).card := card_image_le
    omega
  intro x hx b hb hp
  apply mem_compl.mp hx
  exact mem_image.mpr ⟨(x,b+g),mem_filter.mpr ⟨hp,by simpa⟩,rfl⟩

theorem unequal {P Q m : ℕ} [NeZero Q] (S : Finset (Fin P × Fin Q))
    (hm : m ≤ Q) (he : 2*(Sᶜ.card*m) ≤ Q * P) :
    ∃ A : Finset (Fin P), ∃ B : Finset (Fin Q), (P+1)/2 ≤ A.card ∧ B.card = m ∧
      A ×ˢ B ⊆ S := by
  obtain ⟨B,_,hb⟩ := exists_subset_card_eq (show m ≤ (univ : Finset (Fin Q)).card by simpa)
  obtain ⟨A,g,ha,h⟩ := rectangle Sᶜ B (by simpa [hb])
  refine ⟨A,B.image (· + g),by simpa using ha,?_,?_⟩
  · rw [card_image_of_injective _ (fun _ _ e => add_right_cancel e),hb]
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨b,hb',e⟩ := mem_image.mp hy
  change b + g = y at e
  subst y
  exact Classical.byContradiction fun hn => h x hx b hb' (mem_compl.mpr hn)

open Lean in
run_cmd do
  for n in #[``rectangle, ``unequal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
