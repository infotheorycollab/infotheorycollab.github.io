import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Family
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

/-- An independent private table for a finite stochastic description.
Rows can be indexed by a strategy, state word and physical transcript. -/
def table (P : I → ProbDist A) : ProbDist (I → A) where
  pmf x := ∏ i, (P i).pmf (x i)
  nonneg x := prod_nonneg fun i _ => (P i).nonneg _
  sum_one := by rw [← Fintype.prod_sum]; simp [ProbDist.sum_one]

theorem table_mean (P : I → ProbDist A) (i : I) (f : A → ℝ) :
    mean (table P) (fun x => f (x i)) = mean (P i) f := by
  let F := fun (j : I) (a : A) => (P j).pmf a * (if j = i then f a else 1)
  have eq (y : I → A) : (table P).pmf y * f (y i) = ∏ j, F j (y j) := by
    unfold F
    rw [prod_mul_distrib]
    simp [table]
  unfold mean
  simp_rw [eq]
  rw [← Fintype.prod_sum F,prod_eq_single i]
  · simp [F]
  · intro j _ h
    simp [F,h,ProbDist.sum_one]
  · simp

theorem pair_tables (P : I → ProbDist A) (Q : J → ProbDist B)
    (i : I) (j : J) (f : A × B → ℝ) :
    mean ((table P).prod (table Q)) (fun z => f (z.1 i,z.2 j)) =
    mean ((P i).prod (Q j)) f := by
  rw [prod_mean,prod_mean]
  have h (a : A) := table_mean Q j (fun b => f (a,b))
  simp_rw [h]
  exact table_mean P i (fun a => mean (Q j) (fun b => f (a,b)))
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.table, ``Packing.table_mean, ``Packing.pair_tables] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
