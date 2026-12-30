import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MessageLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Thinning
variable {A D M N : Type} [Fintype M] [Fintype N]

theorem reindex (S : Finset A) (h : S.card = Fintype.card M) :
    ∃ e : M ↪ A, ∀ f : A → ℝ, avg univ (fun i => f (e i)) = avg S f := by
  let t := Fintype.equivOfCardEq (α:=M) (β:=↥S) (by simpa using h.symm)
  refine ⟨⟨fun x => t x,fun x y hxy => t.injective (Subtype.ext hxy)⟩,fun f => ?_⟩
  have hs : ∑ i, f (t i) = ∑ a ∈ S, f a := by
    rw [Equiv.sum_comp t (fun z : ↥S => f z.val)]
    exact S.sum_attach f
  change (∑ i, f (t i)) / (univ : Finset M).card = _
  rw [hs,avg,card_univ,h]

def matrix (f : M → N → ℝ) := avg univ (fun i => avg univ (f i))

theorem extract [Fintype A] [Fintype D] [Nonempty M] [Nonempty N]
    (f : Fin 3 → A → D → ℝ) {B δ : ℝ}
    (hs : Fintype.card M ≤ Fintype.card A) (ht : Fintype.card N ≤ Fintype.card D)
    (hb : ∀ i x y, f i x y ∈ Set.Icc 0 B)
    (hd : 0 ≤ δ) (hc : Fintype.card M = Fintype.card A ∨ 3*B^2 ≤ Fintype.card M*δ^2)
    (he : Fintype.card N = Fintype.card D ∨ 3*B^2 ≤ Fintype.card N*δ^2) :
    ∃ (u : M ↪ A) (v : N ↪ D), ∀ i,
      matrix (fun x y => f i (u x) (v y)) ≤ matrix (f i) + 2*δ := by
  obtain ⟨U,_,V,_,hm,hn,hw⟩ := submatrix univ univ f Fintype.card_pos
    (by simpa using hs : Fintype.card M ≤ _) Fintype.card_pos
    (by simpa using ht : Fintype.card N ≤ _) hb hd (by simpa using hc) (by simpa using he)
  obtain ⟨u,hu⟩ := reindex U hm
  obtain ⟨v,hv⟩ := reindex V hn
  refine ⟨u,v,fun i => ?_⟩
  unfold matrix
  have h (x) := hv (f i x)
  simp_rw [h]
  rw [hu (fun x => avg V (f i x))]
  exact hw i
end Thinning
open Lean in
run_cmd do
  for n in #[``Thinning.reindex, ``Thinning.matrix, ``Thinning.extract] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
