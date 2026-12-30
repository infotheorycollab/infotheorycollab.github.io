import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Projection
import InfoTheory.Known.Entropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Decode
variable {X S M Y : Type} [Fintype X] [Fintype S] [Fintype M] [Fintype Y] [Nonempty M]

def weight (d m : M) : ℝ := if m = d then 1/2 else 1/(2 * Fintype.card M : ℝ)

theorem weight_pos (d m : M) : 0 < weight d m := by
  unfold weight
  split <;> positivity

theorem weight_sum (d : M) : ∑ m, weight d m ≤ 1 := by
  calc
    _ ≤ ∑ m : M, ((if m = d then (1:ℝ)/2 else 0) + 1/(2 * Fintype.card M : ℝ)) := by
      refine sum_le_sum fun m _ => ?_
      unfold weight
      split <;> simp <;> positivity
    _ = 1 := by
      simp [sum_add_distrib]
      have hp : 0 < (Fintype.card M : ℝ) := by positivity
      field_simp
      <;> ring

def miss (d m : M) : ℝ := if m = d then 0 else 1

theorem surprise (d m : M) :
    -log2 (weight d m) = 1 + miss d m * log2 (Fintype.card M) := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hp : 0 < (Fintype.card M : ℝ) := by positivity
  unfold weight miss log2
  split
  · rw [Real.log_div one_ne_zero (by norm_num),Real.log_one]
    field_simp
    <;> ring
  · rw [Real.log_div one_ne_zero (by positivity),Real.log_one,
      Real.log_mul (by norm_num) hp.ne']
    field_simp
    <;> ring

def test (p : ProbDist S) (Q : S → ProbDist Y) (d : S → Y → M) (v : S × Y × M) :=
  p.pmf v.1 * ((Q v.1).pmf v.2.1 * weight (d v.1 v.2.1) v.2.2)

theorem test_nonneg (p : ProbDist S) (Q : S → ProbDist Y) (d : S → Y → M) (v : S × Y × M) :
    0 ≤ test p Q d v :=
  mul_nonneg (p.nonneg _) (mul_nonneg ((Q _).nonneg _) (weight_pos _ _).le)

theorem test_sum (p : ProbDist S) (Q : S → ProbDist Y) (d : S → Y → M) :
    ∑ v, test p Q d v ≤ 1 := by
  simp only [test,Fintype.sum_prod_type,← mul_sum]
  refine le_trans ?_ p.sum_one.le
  apply sum_le_sum
  intro s _
  refine mul_le_of_le_one_right (p.nonneg _) ?_
  refine le_trans ?_ (Q s).sum_one.le
  exact sum_le_sum fun y _ => mul_le_of_le_one_right ((Q s).nonneg _) (weight_sum _)

end Decode
open Lean in
run_cmd do
  for n in #[``Decode.weight, ``Decode.weight_pos, ``Decode.weight_sum, ``Decode.miss, ``Decode.surprise, ``Decode.test, ``Decode.test_nonneg, ``Decode.test_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
