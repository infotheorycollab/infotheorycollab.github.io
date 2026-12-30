import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerMoment
import Mathlib.Analysis.MeanInequalities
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

variable {P} {p : ℝ}

def mixedCost (P : Measure E) (p : ℝ) (w : E) :=
  (2 - p⁻¹) * ‖w‖^p + p⁻¹ * radiusMean P ^ p

theorem mixed_bound {x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)*x^(p-1) ≤ (2-p⁻¹)*x^p + p⁻¹*y^p := by
  have h0 : 0 < p := by linarith
  have hw : 0 ≤ 1-p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
  have hi := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr h0.le) hw
    (Real.rpow_nonneg hy p) (Real.rpow_nonneg hx p) (by ring)
  rw [← Real.rpow_mul hy,← Real.rpow_mul hx,mul_inv_cancel₀ h0.ne',Real.rpow_one,
    show p * (1-p⁻¹) = p-1 by rw [mul_sub,mul_one,mul_inv_cancel₀ h0.ne']] at hi
  have he : x*x^(p-1) = x^p := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add' hx (by linarith),show 1+(p-1) = p by ring]
  linarith only [hi,he]

theorem mixed_psi (hp : 1 ≤ p) (h : Integrable (fun w => ‖w‖^2) P) (w : E) :
    ‖psi P R w‖ * ‖w‖^(p-1) ≤ mixedCost P p w :=
  (mul_le_mul_of_nonneg_right (radius_psi h w) (by positivity)).trans
    (mixed_bound hp (norm_nonneg w) (radius_nonneg P))

theorem mixed_int (hm : Integrable (fun w => ‖w‖^p) P) :
    Integrable (mixedCost P p) P :=
  (hm.const_mul _).add (integrable_const _)

theorem mixed_average (hp : 1 ≤ p) (h : Integrable (fun w => ‖w‖^2) P)
    (hm : Integrable (fun w => ‖w‖^p) P) :
    (∫ w, mixedCost P p w ∂P) ≤ 2 * moment P p := by
  unfold mixedCost
  rw [integral_add (hm.const_mul _) (integrable_const _),integral_const_mul]
  have he : (∫ _ : E, p⁻¹ * radiusMean P ^ p ∂P) = p⁻¹ * radiusMean P ^ p := by simp
  rw [he]
  have ht := mul_le_mul_of_nonneg_left (radius_power hp h hm)
    (inv_nonneg.mpr (by linarith : 0 ≤ p))
  unfold moment at *
  linarith only [ht]

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.mixed_bound, ``Weak.mixed_psi, ``Weak.mixed_int, ``Weak.mixed_average] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
