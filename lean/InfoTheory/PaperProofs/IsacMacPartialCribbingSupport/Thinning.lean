import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MeanLaws
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Thinning
variable {A : Type} (f : Fin 3 → A → ℝ) (S : Finset A)

def energy := ∑ j, (∑ x ∈ S, f j x)^2
def score (x : A) := ∑ j, (∑ y ∈ S, f j y) * f j x

theorem sum_score : ∑ x ∈ S, score f S x = energy f S := by
  unfold score energy
  rw [sum_comm]
  simp only [← mul_sum,sq]

theorem pick (h : S.Nonempty) :
    ∃ x ∈ S, energy f S ≤ S.card * score f S x := by
  obtain ⟨x,hx,hm⟩ := exists_max_image S (score f S) h
  refine ⟨x,hx,?_⟩
  rw [← sum_score]
  simpa using (sum_le_sum (s:=S) fun y hy => hm y hy)

theorem remove {x : A} (hx : x ∈ S) :
    energy f (S.erase x) = energy f S - 2*score f S x + ∑ j, (f j x)^2 := by
  unfold energy score
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_erase_eq_sub hx]
  ring

theorem step {C : ℝ} (h : 2 ≤ S.card) (hb : ∀ x ∈ S, ∑ j, (f j x)^2 ≤ C)
    (he : energy f S ≤ S.card * C) :
    ∃ x ∈ S, energy f (S.erase x) ≤ ((S.erase x).card : ℝ) * C := by
  have hp : 0 < S.card := by omega
  obtain ⟨x,hx,hs⟩ := pick f S (card_pos.mp hp)
  refine ⟨x,hx,?_⟩
  rw [remove f S hx,card_erase_of_mem hx,Nat.cast_sub hp,Nat.cast_one]
  have hn : (2:ℝ) ≤ S.card := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by linarith)
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hn),hs,
    mul_le_mul_of_nonneg_left (hb x hx) (Nat.cast_nonneg S.card)]
end Thinning
open Lean in
run_cmd do
  for n in #[``Thinning.energy, ``Thinning.score, ``Thinning.sum_score, ``Thinning.pick, ``Thinning.remove, ``Thinning.step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
