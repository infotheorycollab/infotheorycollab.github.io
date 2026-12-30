import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TestLog
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Decode
variable {X S M Y : Type} [Fintype X] [Fintype S] [Fintype M] [Fintype Y] [Nonempty M]

variable (p : ProbDist X) (W : X → ProbDist Y) (f : X → S) (m : X → M)
  (Q : S → ProbDist Y) (d : S → Y → M)

theorem entropy_log : ∑ x, p.pmf x * log2 (p.pmf x) = -shannonEntropy p := by
  rw [shannonEntropy,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold negPLogP
  split
  · rename_i h
    rw [le_antisymm h (p.nonneg x),zero_mul,neg_zero]
  · ring

def expectation (F : X → Y → ℝ) :=
  ∑ x, p.pmf x * ∑ y, (W x).pmf y * F x y

theorem decompose (F : X → Y → ℝ) :
    ∑ v : X × Y, p.pmf v.1 * (W v.1).pmf v.2 *
      (log2 (p.pmf v.1) - log2 ((p.map f).pmf (f v.1)) + F v.1 v.2) =
      -shannonEntropy p + shannonEntropy (p.map f) + expectation p W F := by
  rw [Fintype.sum_prod_type]
  have h (x : X) (t : ℝ) :
      ∑ y, p.pmf x * (W x).pmf y * (t + F x y) =
      p.pmf x * t + p.pmf x * ∑ y, (W x).pmf y * F x y := by
    simp only [mul_add,sum_add_distrib,← sum_mul]
    rw [← mul_sum,ProbDist.sum_one,mul_one]
    simp only [mul_sum,mul_assoc]
  simp_rw [h,sum_add_distrib]
  rw [← entropy_log,← neg_neg (shannonEntropy (p.map f)),← entropy_log,
    project_mean p f (fun s => log2 ((p.map f).pmf s))]
  simp only [expectation,mul_add,mul_neg,sum_add_distrib,sum_neg_distrib,sub_eq_add_neg]

end Decode
open Lean in
run_cmd do
  for n in #[``Decode.entropy_log, ``Decode.expectation, ``Decode.decompose] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
