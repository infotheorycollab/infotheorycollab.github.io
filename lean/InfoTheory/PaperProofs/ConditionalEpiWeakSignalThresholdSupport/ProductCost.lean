import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ProductTest
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Observable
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

theorem quadratic_bound (C : E →L[ℝ] E) {v : E} {B : ℝ} (hv : ‖v‖ ≤ B) :
    ‖⟪v,C v⟫‖ ≤ B^2 * ‖C‖ := by
  have hb := (norm_nonneg v).trans hv
  refine (norm_inner_le_norm _ _).trans ?_
  calc
    _ ≤ B * (‖C‖ * B) := mul_le_mul hv
      ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
      (norm_nonneg _) hb
    _ = _ := by ring

theorem quadratic_average (C : E →L[ℝ] E) {B : ℝ} {φ : E → E} (hb : ∀ z, ‖φ z‖ ≤ B) :
    (∫ z, ⟪φ z,C (φ z)⟫ ∂P) ≤ B^2 * ‖C‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le (μ := P) (f := fun z => ⟪φ z,C (φ z)⟫)
    (integrable_const (B^2 * ‖C‖)) (Eventually.of_forall fun z => quadratic_bound C (hb z))

/-- Information bound prior to Taylor expansion of the joint term.
The first marginal need not have a density. -/
theorem information_cost (M : Measure (E × E)) [IsProbabilityMeasure M] (hf : M.fst = P)
    {ε B : ℝ} {φ : E → E} (hr : 0 ≤ R) (he : 0 ≤ ε)
    (hp : Measurable φ) (hb : ∀ z, ‖φ z‖ ≤ B)
    (h : Integrable (fun w => ‖w‖^2) P)
    (C : E →L[ℝ] E) (hc : ∀ v, (∫ w, ⟪v,w⟫^2 ∂P) = ⟪v,C v⟫) :
    ENNReal.ofReal ((∫ x, probe P R ε φ x ∂M) -
      ε^2/2 * (∫ z, ⟪φ z,C (φ z)⟫ ∂M.snd) -
      exp (2*ε*R*B)/3 * ε^3 * R * B^3 * ‖C‖) ≤ pairInfo M := by
  rw [pairInfo,hf]
  have hq := probe_cost P M.snd hr he hp hb h C hc
  have hq' := hq.trans (mul_le_mul_of_nonneg_left (quadratic_average M.snd C hb) (sq_nonneg ε))
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (centered_test (P := M) (probe_meas P hp) (probe_bound P hr he hb)
      (probe_centered P M.snd hr he hp hb))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have ht := mul_le_mul_of_nonneg_left hq'
    (by positivity : 0 ≤ exp (2*ε*R*B) * (2*ε*R*B) / 6)
  linarith only [hq,ht]

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.quadratic_bound, ``Weak.quadratic_average, ``Weak.information_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
