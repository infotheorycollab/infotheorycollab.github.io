import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Moments
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

def join (P : ProbDist A) (Q : A → ProbDist B) : ProbDist (A × B) where
  pmf x := P.pmf x.1 * (Q x.1).pmf x.2
  nonneg x := mul_nonneg (P.nonneg _) ((Q x.1).nonneg _)
  sum_one := by simp [Fintype.sum_prod_type,← mul_sum,ProbDist.sum_one]

theorem join_mean (P : ProbDist A) (Q : A → ProbDist B) (f : A × B → ℝ) :
    mean (join P Q) f = mean P (fun x => mean (Q x) (fun y => f (x,y))) := by
  simp only [mean,join,Fintype.sum_prod_type,mul_assoc,mul_sum]

theorem prod_mean (P : ProbDist A) (Q : ProbDist B) (f : A × B → ℝ) :
    mean (P.prod Q) f = mean P (fun x => mean Q (fun y => f (x,y))) :=
  join_mean P (fun _ => Q) f

def family (I : Type) [Fintype I] [DecidableEq I] (P : ProbDist A) : ProbDist (I → A) where
  pmf x := ∏ i, P.pmf (x i)
  nonneg x := prod_nonneg fun i _ => P.nonneg _
  sum_one := by rw [← Fintype.prod_sum]; simp [P.sum_one]

theorem one_mean (P : ProbDist A) (i : I) (f : A → ℝ) :
    mean (family I P) (fun x => f (x i)) = mean P f := by
  let F := fun j a => if i = j then P.pmf a * f a else P.pmf a
  have he (x : I → A) : (family I P).pmf x * f (x i) = ∏ j, F j (x j) := by
    have h (j : I) : F j (x j) = P.pmf (x j) * (if i = j then f (x j) else 1) := by
      simp [F,mul_ite]
    simp only [h,prod_mul_distrib,prod_ite_eq,mem_univ,ite_true,family]
  rw [mean]
  simp_rw [he]
  rw [← Fintype.prod_sum F,prod_eq_single i]
  · simp [F,mean]
  · intro j _ hji
    simp [F,hji.symm,P.sum_one]
  · simp
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.join, ``Packing.join_mean, ``Packing.prod_mean, ``Packing.family, ``Packing.one_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
