import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SmallSubset
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Thinning
variable {A D : Type} (S : Finset A) (T : Finset D)

theorem avg_swap (f : A → D → ℝ) :
    avg S (fun a => avg T (f a)) = avg T (fun d => avg S (fun a => f a d)) := by
  simp only [avg,← sum_div]
  rw [sum_comm,div_right_comm]

theorem reduce_one (f : Fin 3 → A → ℝ) {k : ℕ} {B δ : ℝ}
    (hk : 0 < k) (hs : k ≤ S.card) (hb : ∀ i x, x ∈ S → f i x ∈ Set.Icc 0 B)
    (hd : 0 ≤ δ) (hc : k = S.card ∨ 3*B^2 ≤ k*δ^2) :
    ∃ U ⊆ S, U.card = k ∧ ∀ i, avg U (f i) ≤ avg S (f i) + δ := by
  rcases hc with h|h
  · exact ⟨S,Subset.rfl,h.symm,fun _ => le_add_of_nonneg_right hd⟩
  exact small_subset f S hk hs hb hd h

theorem submatrix (f : Fin 3 → A → D → ℝ) {k l : ℕ} {B δ : ℝ}
    (hk : 0 < k) (hs : k ≤ S.card) (hl : 0 < l) (ht : l ≤ T.card)
    (hb : ∀ i x y, f i x y ∈ Set.Icc 0 B)
    (hd : 0 ≤ δ) (hc : k = S.card ∨ 3*B^2 ≤ k*δ^2)
    (he : l = T.card ∨ 3*B^2 ≤ l*δ^2) :
    ∃ U ⊆ S, ∃ V ⊆ T, U.card = k ∧ V.card = l ∧
      ∀ i, avg U (fun a => avg V (f i a)) ≤ avg S (fun a => avg T (f i a)) + 2*δ := by
  obtain ⟨U,hu,hm,h₁⟩ := reduce_one S (fun i x => avg T (f i x)) hk hs
    (fun i x _ => avg_bounds T (fun y _ => hb i x y) (card_pos.mp (hl.trans_le ht))) hd hc
  obtain ⟨V,hv,hn,h₂⟩ := reduce_one T (fun i y => avg U (fun x => f i x y)) hl ht
    (fun i y _ => avg_bounds U (fun x _ => hb i x y) (card_pos.mp (hm.symm ▸ hk))) hd he
  refine ⟨U,hu,V,hv,hm,hn,fun i => ?_⟩
  have h := h₂ i
  rw [← avg_swap U V (f i),← avg_swap U T (f i)] at h
  linarith only [h,h₁ i]
end Thinning
open Lean in
run_cmd do
  for n in #[``Thinning.avg_swap, ``Thinning.reduce_one, ``Thinning.submatrix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
