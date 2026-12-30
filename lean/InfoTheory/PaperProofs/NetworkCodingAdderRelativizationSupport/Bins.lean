import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Hitting
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Equiv
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {q : ℝ}

theorem disjoint_bins (b : β → Finset α) (ι : Type) [Fintype ι] {L : ℕ}
    (hc : Fintype.card ι * L ≤ Fintype.card α) (h₀ : 0 ≤ q) (h₁ : q ≤ 1)
    (hb : ∀ j, ((b j).card : ℝ) ≤ q*Fintype.card α)
    (hu : (Fintype.card (ι × β) : ℝ)*q^L < 1) :
    ∃ (pack : ι × Fin L ↪ α) (pick : ι → β → Fin L),
      ∀ i j, pack (i,pick i j) ∉ b j := by
  have h : Fintype.card (ι × Fin L) ≤ Fintype.card α := by simpa using hc
  let a := (Function.Embedding.nonempty_of_card_le h).some
  let s := fun u : ι × β => univ.image (fun k => a (u.1,k))
  have hs (u : ι × β) : (s u).card = L := by
    have hi : Function.Injective (fun k => a (u.1,k)) :=
      fun _ _ e => congrArg Prod.snd (a.injective e)
    unfold s
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  obtain ⟨p,hp⟩ := hit_all s (fun u => b u.2) hs h₀ h₁ (fun u => hb u.2) hu
  have hh (i : ι) (j : β) : ∃ k, p (a (i,k)) ∉ b j := by
    obtain ⟨x,hx,he⟩ := hp (i,j)
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact ⟨k,he⟩
  choose pick hgood using hh
  exact ⟨a.trans p.toEmbedding,pick,hgood⟩

open Lean in
run_cmd do
  for n in #[``disjoint_bins] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
