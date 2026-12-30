import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Observable
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem rare_test (M : Measure (ℝ × ℝ)) [IsProbabilityMeasure M] (a b : ℝ)
    {R : ℝ} (hr : 1 ≤ R) :
    ENNReal.ofReal (M.real (Ici a ×ˢ Ici b) * log R -
      M.fst.real (Ici a) * M.snd.real (Ici b) * R) ≤ pairInfo M := by
  let A := Ici a ×ˢ Ici b
  have hm : MeasurableSet A := measurableSet_Ici.prod measurableSet_Ici
  let F := A.indicator (fun _ => log R)
  have he : (fun x => exp (F x) - 1) = A.indicator (fun _ => R-1) := by
    ext x
    by_cases hx : x ∈ A <;> simp [F,hx,exp_log (zero_lt_one.trans_le hr)]
  have hi : Integrable F M := (integrable_const _).indicator hm
  have hj : Integrable (fun x => exp (F x)-1) (M.fst.prod M.snd) := by
    rw [he]; exact (integrable_const _).indicator hm
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (test_bound hi hj)
  unfold F at *
  rw [he,integral_indicator_const _ hm,
    integral_indicator_const _ hm,smul_eq_mul,smul_eq_mul]
  unfold A
  rw [rectangle]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_self _ zero_le_one) (mul_nonneg measureReal_nonneg measureReal_nonneg)) _

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.rare_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
