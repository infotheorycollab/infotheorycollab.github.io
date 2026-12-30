import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Trim
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {α G : Type} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
    {S : Finset α} {E : Finset (α × α)} {r ε : ℝ}

theorem image_rows (f : α → G) (bad : G × G → Prop)
    (h : ∀ x ∈ trim S E r, ∀ y ∈ trim S E r, bad (f x,f y) → (x,y) ∈ E)
    (he : r ≤ ε * ((trim S E r).image f).card) :
    Rare ((trim S E r).image f) ε bad := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  have hu : ((trim S E r).image f).filter (fun y => bad (f x,y)) ⊆
      (S.filter fun y => (x,y) ∈ E).image f := by
    intro w hw
    obtain ⟨hw,hb⟩ := Finset.mem_filter.mp hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr
      ⟨trim_sub S E r hy,h x hx y hy hb⟩,rfl⟩
  exact (Nat.cast_le.mpr ((Finset.card_le_card hu).trans Finset.card_image_le)).trans
    ((Finset.mem_filter.mp hx).2.trans he)

open Lean in
run_cmd do
  for n in #[``image_rows] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
