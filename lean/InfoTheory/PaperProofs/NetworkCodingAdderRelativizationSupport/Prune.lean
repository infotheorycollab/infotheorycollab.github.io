import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Average
import Mathlib.Data.Fintype.Prod
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Equiv
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {q : ℝ}

def badRow (S : Finset (β × α)) (y : β) := univ.filter fun x => (y,x) ∉ S

def denseRows (S : Finset (β × α)) (q : ℝ) :=
  univ.filter fun y => ((badRow S y).card : ℝ) ≤ q*Fintype.card α

theorem count_rows (S : Finset (β × α)) :
    (∑ y, ((badRow S y).card : ℝ)) = (Sᶜ.card : ℝ) := by
  have he : (univ.filter fun p : β × α => p ∉ S) = Sᶜ := by ext; simp
  rw [← he,← sum_boole (R := ℝ),Fintype.sum_prod_type]
  simp only [badRow,sum_boole]

theorem prune_rows [Nonempty α] (S : Finset (β × α)) (hq : 0 < q) {r : ℝ}
    (he : (Sᶜ.card : ℝ) ≤ r*Fintype.card β*(q*Fintype.card α)) :
    ((denseRows S q)ᶜ.card : ℝ) ≤ r*Fintype.card β := by
  have hp : 0 < (Fintype.card α:ℝ) := by exact_mod_cast (Fintype.card_pos (α := α))
  apply le_of_mul_le_mul_right _ (mul_pos hq hp)
  apply le_trans _ he
  rw [← count_rows]
  calc
    _ = ∑ _ ∈ (denseRows S q)ᶜ, q*Fintype.card α := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ (denseRows S q)ᶜ, ((badRow S y).card : ℝ) := by
      apply sum_le_sum
      intro y hy
      exact le_of_not_ge fun h => mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,h⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

open Lean in
run_cmd do
  for n in #[``badRow, ``denseRows, ``count_rows, ``prune_rows] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
