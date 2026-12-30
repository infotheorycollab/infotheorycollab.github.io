import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MixedPower
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TaylorField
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
variable {P} {C : E →L[ℝ] E} {φ : E → E} {B D H ε : ℝ}

variable {p : ℝ}

def coeff (p D H : ℝ) := (2*D)^(3-p) * (H/2)^(p-2)

theorem interpolate {r x : ℝ} (hp : 2 < p) (hp' : p ≤ 3)
    (hd : 0 ≤ D) (hh : 0 ≤ H) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hu : r ≤ 2*D*x) (hv : r ≤ H/2*x^2) : r ≤ coeff p D H * x^(p-1) := by
  have ha : 0 ≤ 3-p := by linarith
  have hb : 0 ≤ p-2 := by linarith
  have hl := mul_le_mul (Real.rpow_le_rpow hr hu ha) (Real.rpow_le_rpow hr hv hb)
    (Real.rpow_nonneg hr _) (Real.rpow_nonneg (hr.trans hu) _)
  rw [← Real.rpow_add_of_nonneg hr ha hb,show 3-p+(p-2) = 1 by ring,Real.rpow_one,
    Real.mul_rpow (by positivity) hx,Real.mul_rpow (by positivity) (sq_nonneg x),
    ← Real.rpow_natCast_mul hx] at hl
  refine hl.trans_eq ?_
  unfold coeff
  rw [show p - 1 = 3-p+(↑(2:ℕ):ℝ)*(p-2) by push_cast;ring,
    Real.rpow_add_of_nonneg hx ha (by positivity)]
  ring

theorem fractional_rem (hp : 2 < p) (hp' : p ≤ 3) (he : 0 ≤ ε)
    (hf : Differentiable ℝ φ) (hg : Differentiable ℝ (fderiv ℝ φ))
    (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D) (hh : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H)
    (u w : E) :
    ‖rem φ u (ε • w)‖ ≤ coeff p D H * ε^(p-1) * ‖w‖^(p-1) := by
  have ht := interpolate hp hp' ((norm_nonneg _).trans (hd u))
    ((norm_nonneg (fderiv ℝ (fderiv ℝ φ) u)).trans (hh u)) (norm_nonneg _) (norm_nonneg _)
    (linear_rem hf hd u (ε • w)) (quadratic_rem hf hg hh u (ε • w))
  rwa [norm_smul,Real.norm_of_nonneg he,Real.mul_rpow he (norm_nonneg _),← mul_assoc] at ht

theorem fractional_error (hp : 2 < p) (hp' : p ≤ 3) (he : 0 ≤ ε)
    (hf : Differentiable ℝ φ) (hg : Differentiable ℝ (fderiv ℝ φ))
    (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D) (hh : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H)
    (h : Integrable (fun w => ‖w‖^2) P) (u w : E) :
    ‖⟪rem φ u (ε • w),psi P R w⟫‖ ≤ coeff p D H * ε^(p-1) * mixedCost P p w := by
  have hD := (norm_nonneg _).trans (hd u)
  have hH := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) u)).trans (hh u)
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    (fractional_rem hp hp' he hf hg hd hh u w) (norm_nonneg _)).trans ?_)
  rw [mul_assoc (coeff p D H * ε^(p-1)),mul_comm (‖w‖^(p-1))]
  exact mul_le_mul_of_nonneg_left (mixed_psi (by linarith : 1 ≤ p) h w)
    (by unfold coeff; positivity)

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.interpolate, ``Weak.fractional_rem, ``Weak.fractional_error] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
