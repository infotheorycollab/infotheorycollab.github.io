import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.WeightedDiff
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RewardMean

/-! On genuine stationary inputs the mixed endpoint difference equals the second difference in the expected log count. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Mask Align

def cylinders (X : StationaryLaw) (x : List Bool) := (X.prob x : ℂ)

theorem real_average (d : ℝ) (x : Word n) : average d x = (ambiguity d (List.ofFn x) : ℂ) := by
  rw [ambiguity,← expectation x d (fun z => log (subseqCount (List.ofFn x) z : ℝ))]
  simp [average,score,weight,weightC,Complex.ofReal_sum,Complex.ofReal_prod,apply_ite]

theorem window_average (X : StationaryLaw) (d : ℝ) (a m n : ℕ) (h : a+m ≤ n) :
    (∑ x : Word n, cylinders X (List.ofFn x) * average d (slice (padded x) a m)) =
      (X.logEmb d m : ℂ) := by
  simp_rw [real_average,cylinders,← Complex.ofReal_mul,← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (X.input_window (fun x => ambiguity d (List.ofFn x)) a n h)

theorem real_term (X : StationaryLaw) (d : ℝ) (n : ℕ) :
    term (cylinders X) d (n+2) = ((X.logEmb d (n+2) - X.logEmb d (n+1) -
      (X.logEmb d (n+1) - X.logEmb d n) : ℝ):ℂ) := by
  have hh : (∑ x : Word (n+2), cylinders X (List.ofFn x) * average d x) =
      (X.logEmb d (n+2):ℂ) := by
    simpa only [slice_all] using window_average X d 0 (n+2) (n+2) (by omega)
  simp only [term,averageDiff,
    mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [hh,window_average X d 1 (n+2-2) (n+2) (by omega),window_average X d 0 (n+2-1) (n+2)
    (by omega),window_average X d 1 (n+2-1) (n+2) (by omega)]
  rw [show n+2-2=n by omega,show n+2-1=n+1 by omega]
  push_cast
  ring

theorem first_increment (X : StationaryLaw) (d : ℝ) : X.logEmb d 1 - X.logEmb d 0 = 0 := by
  have hh (x : Word 1) : ambiguity d (List.ofFn x) = 0 := by
    simp [List.ofFn_succ,ambiguity,traces,subseqCount]
  simp only [StationaryLaw.logEmb,hh,mul_zero,sum_const_zero]
  simp [ambiguity,traces,subseqCount]

open Lean in
run_cmd do
  for nm in #[``real_average,``window_average,``real_term,``first_increment] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
