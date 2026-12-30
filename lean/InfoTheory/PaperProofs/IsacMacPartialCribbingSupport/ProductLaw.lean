import InfoTheory.Bridge.ChannelCoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge
namespace Decode
variable {Y : Type} [Fintype Y] {n : ℕ} (P Q : Fin n → ProbDist Y)

theorem symbol_mean (i : Fin n) (f : Y → ℝ) :
    ∑ y, (piProdDist P).pmf y * f (y i) = ∑ a, (P i).pmf a * f a := by
  let F := fun (j : Fin n) (a : Y) => (P j).pmf a * (if j = i then f a else 1)
  have eq (y : Fin n → Y) : (piProdDist P).pmf y * f (y i) = ∏ j, F j (y j) := by
    unfold F
    rw [prod_mul_distrib]
    simp [piProdDist]
  simp_rw [eq]
  rw [← Fintype.prod_sum F,prod_eq_single i]
  · simp [F]
  · intro j _ h
    simp [F,h,ProbDist.sum_one]
  · simp

theorem supported_letter {y : Fin n → Y} (hy : 0 < (piProdDist P).pmf y) (i : Fin n) :
    0 < (P i).pmf (y i) := by
  refine lt_of_le_of_ne ((P i).nonneg _) ?_
  intro he
  exact hy.ne' (prod_eq_zero (mem_univ i) he.symm)

theorem supported_word (h : ∀ i, AbsCont (P i) (Q i))
    {y : Fin n → Y} (hy : 0 < (piProdDist P).pmf y) :
    0 < (piProdDist Q).pmf y :=
  by
  change 0 < ∏ i, (Q i).pmf (y i)
  exact prod_pos fun i _ => lt_of_le_of_ne ((Q i).nonneg _) fun he =>
    (supported_letter P hy i).ne' (h i _ he.symm)

end Decode
open Lean in
run_cmd do
  for n in #[``Decode.symbol_mean, ``Decode.supported_letter, ``Decode.supported_word] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
