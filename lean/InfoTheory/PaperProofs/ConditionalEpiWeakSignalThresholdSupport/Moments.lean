import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Truncated
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherTest
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P] {R : ℝ}

/-- Testing the centered second moment against every matrix. -/
def Moments (C : E →L[ℝ] E) : Prop :=
  ∀ A : E →L[ℝ] E, (∫ w, ⟪A w,w⟫ ∂P) =
    LinearMap.trace ℝ E (C.toLinearMap.comp A.toLinearMap)

variable {P} {C : E →L[ℝ] E}

theorem Moments.project (hc : Moments P C) (v : E) :
    (∫ w, ⟪v,w⟫^2 ∂P) = ⟪v,C v⟫ := by
  let L := innerSL ℝ v
  have ht : C.toLinearMap.comp (L.smulRight v).toLinearMap =
      L.toLinearMap.smulRight (C v) := by
    ext w
    simp
  have hi := hc (L.smulRight v)
  rw [ht,LinearMap.trace_smulRight] at hi
  refine Eq.trans (integral_congr_ae ?_) hi
  filter_upwards with w
  change ⟪v,w⟫^2 = ⟪⟪v,w⟫ • v,w⟫
  rw [real_inner_smul_left,sq]

theorem Moments.total (hc : Moments P C) :
    (∫ w, ‖w‖^2 ∂P) = LinearMap.trace ℝ E C.toLinearMap := by
  simpa [real_inner_self_eq_norm_sq] using hc (ContinuousLinearMap.id ℝ E)

theorem first_moment (h : Integrable (fun w => ‖w‖^2) P) :
    Integrable (fun w => w) P := by
  refine (h.add (integrable_const 1)).mono' continuous_id.aestronglyMeasurable ?_
  filter_upwards with w
  change ‖w‖ ≤ ‖w‖^2 + 1
  nlinarith [sq_nonneg (‖w‖-1)]

theorem first_bound (h : Integrable (fun w => ‖w‖^2) P) (hc : Moments P C) :
    (∫ w, ‖w‖ ∂P) ≤ √(LinearMap.trace ℝ E C.toLinearMap) := by
  let a := ∫ w, ‖w‖ ∂P
  have hi := (first_moment h).norm
  have hm := integral_mono ((hi.const_mul (2*a)).sub (integrable_const (a^2))) h
    (show (fun w => 2*a*‖w‖ - a^2) ≤ (fun w => ‖w‖^2) from
      fun w => by dsimp; nlinarith [sq_nonneg (‖w‖-a)])
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hi.const_mul (2*a)) (integrable_const _),integral_const_mul,hc.total] at hm
  have ha : (∫ _ : E, a^2 ∂P) = a^2 := by simp
  rw [ha] at hm
  exact (le_abs_self a).trans (by rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; unfold a at *; linarith)

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.Moments.project, ``Weak.Moments.total, ``Weak.first_moment, ``Weak.first_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
