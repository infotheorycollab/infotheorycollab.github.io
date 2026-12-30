import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Family
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]

theorem pair_mul (P : ProbDist A) {i j : I} (h : i ≠ j) (f g : A → ℝ) :
    mean (family I P) (fun x => f (x i) * g (x j)) = mean P f * mean P g := by
  let F := fun k a => P.pmf a * (if i = k then f a else 1) * (if j = k then g a else 1)
  have he (x : I → A) : (family I P).pmf x * (f (x i) * g (x j)) = ∏ k, F k (x k) := by
    simp only [F,prod_mul_distrib,prod_ite_eq,mem_univ,ite_true,family,mul_assoc]
  rw [mean]
  simp_rw [he]
  rw [← Fintype.prod_sum F,← mul_prod_erase _ _ (mem_univ i),
    prod_eq_single j]
  · simp [F,mean,h,h.symm]
  · intro k hk hkj
    have hki := (mem_erase.mp hk).1
    simp [F,hki.symm,hkj.symm,P.sum_one]
  · simp [h.symm]

theorem pair_mean (P : ProbDist A) {i j : I} (h : i ≠ j) (f : A → A → ℝ) :
    mean (family I P) (fun x => f (x i) (x j)) =
      mean P (fun a => mean P (f a)) := by
  let u := fun a b : A => if b = a then (1:ℝ) else 0
  have he (a : A) : mean P (u a) = P.pmf a := by simp [mean,u,mul_ite]
  rw [show mean P (fun a => mean P (f a)) =
      ∑ a, mean (family I P) (fun x => u a (x i) * f a (x j)) by
        simp_rw [pair_mul P h,he];rfl]
  simp only [mean]
  symm
  rw [sum_comm]
  simp [u,ite_mul,mul_ite]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.pair_mul, ``Packing.pair_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
