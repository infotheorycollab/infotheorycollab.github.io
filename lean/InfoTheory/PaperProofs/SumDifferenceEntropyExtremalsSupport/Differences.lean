import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Witness
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical

theorem difference_count {A : Finset ℤ} {ε : ℝ} (h : Rare A ε (ambiguous A false)) :
    (1-ε)*(A.card:ℝ)^2 ≤ ((A ×ˢ A).image (label false)).card := by
  let S := A ×ˢ A
  let E := S.filter (ambiguous A false)
  have h₁ : Set.InjOn (label false) (↑(S \ E) : Set (ℤ × ℤ)) := by
    intro x hx y hy he
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
    by_contra hne
    exact hx' (Finset.mem_filter.mpr ⟨hx,y,(Finset.mem_sdiff.mp hy).1,he.symm,
      Ne.symm hne,Or.inl rfl⟩)
  have hc : (S \ E).card ≤ (S.image (label false)).card := by
    rw [← Finset.card_image_of_injOn h₁]
    exact Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset)
  have he : E ⊆ S := Finset.filter_subset _ _
  have hu := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Finset.card_sdiff_of_subset he,Nat.cast_sub (Finset.card_le_card he)] at hu
  have hb : (E.card:ℝ) ≤ ε*S.card := rare_count h
  have hs : (S.card:ℝ) = (A.card:ℝ)^2 := by simp [S,sq]
  change _ ≤ ((S.image (label false)).card:ℝ)
  rw [← hs]
  linarith only [hu,hb]

open Lean in
run_cmd do
  for n in #[``difference_count] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
