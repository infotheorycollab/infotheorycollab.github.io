import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Match
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BadBlocks

/-! Match the event used in the alignment proof to the finite mask event. -/
noncomputable section
open scoped Classical
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
variable {L : ℕ}

private theorem witness_mem {m : ℕ} {s t : Finset (Fin L)} (hs : sᶜ.card = m)
    (ht : tᶜ.card = m) (i j : Fin m ↪o Fin L)
    (hi : ∀ r, i r ∈ sᶜ) (hj : ∀ r, j r ∈ tᶜ)
    (hne : ∀ r, i r ≠ j r) {x : Word L} (hx : ∀ r, x (i r) = x (j r)) :
    x ∈ witnesses s t := by
  subst m
  rw [orderEmbOfFin_unique' rfl hi] at hne hx
  rw [orderEmbOfFin_unique' ht hj] at hne hx
  unfold witnesses
  rw [dite_eq_left ht]
  dsimp only
  rw [ite_eq_left hne]
  exact mem_filter.mpr ⟨mem_univ _, hx⟩

theorem mem_badWords (x : Word L) : x ∈ badWords L ↔ IsBad x := by
  constructor
  · intro h
    obtain ⟨⟨s,t⟩, hp, hx⟩ := mem_biUnion.mp h
    have hs : s.card ≤ 5 * (L / 1000) := (mem_filter.mp (mem_product.mp hp).1).2
    change x ∈ witnesses s t at hx
    unfold witnesses at hx
    split at hx
    · rename_i ht
      dsimp only at hx
      split at hx
      · rename_i hn
        exact ⟨sᶜ.card, by rw [card_compl, Fintype.card_fin]; omega,
          sᶜ.orderEmbOfFin rfl, tᶜ.orderEmbOfFin ht, hn, (mem_filter.mp hx).2⟩
      · simp at hx
    · simp at hx
  · rintro ⟨m, hm, i, j, hn, hx⟩
    let S := fun (f : Fin m ↪o Fin L) => (univ.image f)ᶜ
    have hc (f : Fin m ↪o Fin L) : (S f)ᶜ.card = m := by
      simp [S, card_image_of_injective _ f.injective]
    have hs (f : Fin m ↪o Fin L) : S f ∈ smallMasks L (5 * (L / 1000)) := by
      simp [smallMasks, S, card_compl, card_image_of_injective _ f.injective]
      omega
    refine mem_biUnion.mpr ⟨(S i, S j), mem_product.mpr ⟨hs i, hs j⟩, ?_⟩
    exact witness_mem (hc i) (hc j) i j (by intro r; simp [S]) (by intro r; simp [S]) hn hx

open Lean in
run_cmd do
  for ax in ← collectAxioms ``mem_badWords do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
