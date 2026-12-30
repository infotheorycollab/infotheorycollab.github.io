import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LogMean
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

/-- The reference law Q may be any output predictor given the side information.
The charge for decoder errors is one bit plus the message log-size times the
block error probability. -/
theorem bound (hi : Function.Injective fun x => (f x,m x)) (ha : supports p W f Q) :
    shannonEntropy p - shannonEntropy (p.map f) ≤ expectation p W (cost W f m Q d) := by
  have h := sum_le_sum (s:=univ) (fun v : X × Y => fun _ =>
    test_bound p W f m Q d ha v.1 v.2)
  rw [sum_sub_distrib,← sum_mul,decompose p W f] at h
  have hp : ∑ v : X × Y, p.pmf v.1 * (W v.1).pmf v.2 = 1 := by
    simp only [Fintype.sum_prod_type,← mul_sum,ProbDist.sum_one,mul_one]
  have hn := sub_nonneg.mpr ((code_sum p f m Q d hi).trans_eq hp.symm)
  have hr := nonneg_of_mul_nonneg_left (hn.trans h) (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [hr]

theorem expand_cost :
    expectation p W (cost W f m Q d) =
      expectation p W (fun x y => log2 ((W x).pmf y / (Q (f x)).pmf y)) +
        1 + expectation p W (fun x y => miss (d (f x) y) (m x)) * log2 (Fintype.card M) := by
  simp only [expectation,cost,mul_add,mul_one,sum_add_distrib,ProbDist.sum_one,sum_mul,mul_assoc]

end Decode
open Lean in
run_cmd do
  for n in #[``Decode.bound, ``Decode.expand_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
