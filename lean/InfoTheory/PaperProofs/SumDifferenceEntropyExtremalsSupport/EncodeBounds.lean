import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Alphabet
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Rival
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

variable {e : α → ℤ} {s : Bool} {f : α × α → β}

theorem Represents.image (h : Represents e s f) (T : Finset (Twins α n)) :
    ((T.image (encodePair e)).image (label s)).card ≤ (T.image (liftLetter f)).card := by
  let g := Function.extend (liftLetter (n := n) f) (label s ∘ encodePair e) (fun _ _ => (0:ℤ))
  have he (x : Twins α n) : g (liftLetter f x) = label s (encodePair e x) := by
    unfold g Function.extend
    split
    · rename_i h'
      exact (h.words _ _).mpr (Classical.choose_spec h')
    · rename_i h'
      exact False.elim (h' ⟨x,rfl⟩)
  apply Finset.card_le_card_of_surjOn g
  intro y hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨_,Finset.mem_image_of_mem _ hx,he x⟩

theorem Represents.rivals_le (h : Represents e s f) (T : Finset (Fin n → α)) (x : Twins α n) :
    (rivals (T.image (encode e)) s (encodePair e x)).card ≤
      ((T ×ˢ T).filter fun y => liftLetter f y = liftLetter f x).card := by
  apply le_trans (SumDifferenceEntropyExtremals.rivals_le _ _ _)
  rw [encode_product]
  apply Finset.card_le_card_of_surjOn (encodePair e)
  intro z hz
  obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz'
  exact ⟨y,Finset.mem_filter.mpr ⟨hy,(h.words y x).mp he⟩,rfl⟩

theorem encode_bad (e : α → ℤ) (T : Finset (Fin n → α)) (G : Finset (Twins α n)) :
    ((T.image (encode e) ×ˢ T.image (encode e)) \ G.image (encodePair e)).card ≤
      ((T ×ˢ T) \ G).card := by
  rw [encode_product]
  apply Finset.card_le_card_of_surjOn (encodePair e)
  intro z hz
  obtain ⟨hz',he⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz'
  exact ⟨y,Finset.mem_sdiff.mpr ⟨hy,fun h => he (Finset.mem_image_of_mem _ h)⟩,rfl⟩

open Lean in
run_cmd do
  for n in #[``Represents.image, ``Represents.rivals_le, ``encode_bad] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
