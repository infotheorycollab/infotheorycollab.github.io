import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Risk
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge Decode
open scoped Classical
namespace Packing
variable {A : Type} [Fintype A] (P : ProbDist A) (f : A → ℝ)

def mean := ∑ a, P.pmf a * f a
def variance := mean P (fun a => (f a - mean P f)^2)

theorem centered (m : ℕ) :
    mean (iidDist P m) (fun x => ((∑ i, f (x i)) - m * mean P f)^2) =
      (m:ℝ) * variance P f := by
  let Z := fun a => f a - mean P f
  have hz : ∑ a, P.pmf a * Z a = 0 := by
    simp only [Z,mul_sub,sum_sub_distrib,← sum_mul,P.sum_one,one_mul,mean,sub_self]
  have hu (x : Fin m → A) : (∑ i, f (x i)) - m * mean P f = ∑ i, Z (x i) := by
    simp [Z,sum_sub_distrib]
  rw [mean]
  simp_rw [hu,sq,sum_mul_sum]
  conv_lhs => arg 2; ext; rw [mul_sum]; arg 2; ext; rw [mul_sum]
  rw [sum_comm]
  trans ∑ _i : Fin m, variance P f
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,sum_eq_single i]
    · simpa only [variance,mean,Z,sq] using iidDist_sum_coord P (fun a => Z a * Z a) i
    · intro j _ hji
      rw [iidDist_sum_two_coords P Z Z hji.symm,hz,mul_zero]
    · simp
  · simp
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.mean, ``Packing.variance, ``Packing.centered] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
