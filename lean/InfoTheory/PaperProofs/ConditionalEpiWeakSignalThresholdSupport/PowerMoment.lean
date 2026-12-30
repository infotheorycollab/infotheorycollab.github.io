import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Moments
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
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

variable {p : ℝ}

def moment (p : ℝ) := ∫ w, ‖w‖ ^ p ∂P
def radiusMean := ∫ w, ‖w‖ ∂P

theorem radius_nonneg : 0 ≤ radiusMean P := integral_nonneg (fun _ => norm_nonneg _)

variable {P}

theorem radius_power (hp : 1 ≤ p) (h : Integrable (fun w => ‖w‖^2) P)
    (hm : Integrable (fun w => ‖w‖^p) P) : radiusMean P ^ p ≤ moment P p := by
  have hc : Continuous (fun x : ℝ => x^p) := Real.continuous_rpow_const (by linarith)
  exact (convexOn_rpow hp).map_integral_le hc.continuousOn isClosed_Ici
    (Eventually.of_forall fun w => norm_nonneg w) (first_moment h).norm hm

theorem radius_psi (h : Integrable (fun w => ‖w‖^2) P) (w : E) :
    ‖psi P R w‖ ≤ ‖w‖ + radiusMean P := by
  have hclip (v : E) : ‖clip R v‖ ≤ ‖v‖ := by
    unfold clip
    split <;> simp
  exact (norm_sub_le _ _).trans (add_le_add (hclip w)
    (norm_integral_le_of_norm_le (first_moment h).norm (Eventually.of_forall hclip)))

theorem sum_power (hp : 1 ≤ p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^p ≤ (2:ℝ)^p / 2 * (x^p + y^p) := by
  have hi := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨x,hx⟩ ⟨y,hy⟩ hp
  have hj : (x+y)^p ≤ (2:ℝ)^(p-1) * (x^p + y^p) := by
    exact_mod_cast hi
  rwa [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one] at hj

def powerCost (P : Measure E) (p : ℝ) (w : E) :=
  (2:ℝ)^p / 2 * (‖w‖^p + radiusMean P ^ p)

theorem psi_power (hp : 1 ≤ p) (h : Integrable (fun w => ‖w‖^2) P) (w : E) :
    ‖psi P R w‖^p ≤ powerCost P p w :=
  (Real.rpow_le_rpow (norm_nonneg _) (radius_psi h w) (by linarith)).trans
    (sum_power hp (norm_nonneg w) (radius_nonneg P))

theorem power_integrable (hm : Integrable (fun w => ‖w‖^p) P) :
    Integrable (powerCost P p) P :=
  (hm.add (integrable_const _)).const_mul _

theorem power_average (hp : 1 ≤ p) (h : Integrable (fun w => ‖w‖^2) P)
    (hm : Integrable (fun w => ‖w‖^p) P) :
    (∫ w, powerCost P p w ∂P) ≤ (2:ℝ)^p * moment P p := by
  unfold powerCost
  rw [integral_const_mul,integral_add hm (integrable_const _)]
  have he : (∫ _ : E, radiusMean P ^ p ∂P) = radiusMean P ^ p := by simp
  rw [he]
  exact (mul_le_mul_of_nonneg_left (add_le_add_right (radius_power hp h hm) (moment P p))
    (by positivity : 0 ≤ (2:ℝ)^p/2)).trans_eq (by ring)

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.radius_nonneg, ``Weak.radius_power, ``Weak.radius_psi, ``Weak.sum_power, ``Weak.psi_power, ``Weak.power_integrable, ``Weak.power_average] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
