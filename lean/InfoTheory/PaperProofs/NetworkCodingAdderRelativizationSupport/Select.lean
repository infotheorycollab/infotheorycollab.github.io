import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Bins
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Prune
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Equiv
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {q : ℝ}

variable {L : ℕ} {κ : Type} [Fintype κ]

theorem choose_rows (G : Finset β) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ G.card) :
    ∃ g : κ ↪ β, ∀ j, g j ∈ G := by
  have he : Fintype.card κ ≤ Fintype.card G := by simpa using h
  let g := (Function.Embedding.nonempty_of_card_le he).some
  exact ⟨⟨fun j => g j,fun _ _ heq => g.injective (Subtype.ext heq)⟩,fun j => (g j).property⟩

theorem select_rows (S : Finset (β × α)) (ι κ : Type) [Fintype ι] [Fintype κ]
    (hc : Fintype.card ι * L ≤ Fintype.card α) (h₀ : 0 ≤ q) (h₁ : q ≤ 1)
    (hd : Fintype.card κ ≤ (denseRows S q).card)
    (hu : (Fintype.card (ι × κ) : ℝ)*q^L < 1) :
    ∃ (g : κ ↪ β) (a : ι × Fin L ↪ α) (j : ι → κ → Fin L),
      ∀ i k, (g k,a (i,j i k)) ∈ S := by
  obtain ⟨g,hg⟩ := choose_rows _ κ hd
  obtain ⟨a,j,h⟩ := disjoint_bins (fun k => badRow S (g k)) ι hc h₀ h₁
    (fun k => (mem_filter.mp (hg k)).2) hu
  refine ⟨g,a,j,fun i k => ?_⟩
  by_contra he
  exact h i k (mem_filter.mpr ⟨mem_univ _,he⟩)

theorem half_rows [Nonempty α] (S : Finset (β × α))
    (he : (Sᶜ.card : ℝ) ≤ (Fintype.card (β × α) : ℝ)*(1/4)) :
    Fintype.card β ≤ 2*(denseRows S (1/2)).card := by
  have h := prune_rows S (q := 1/2) (r := 1/2) (by norm_num) (by
    rw [Fintype.card_prod,Nat.cast_mul] at he
    linarith)
  rw [card_compl,Nat.cast_sub (card_le_univ _)] at h
  have hh : (Fintype.card β:ℝ) ≤ 2*((denseRows S (1/2)).card : ℝ) := by linarith
  exact_mod_cast hh

open Lean in
run_cmd do
  for n in #[``choose_rows, ``select_rows, ``half_rows] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
