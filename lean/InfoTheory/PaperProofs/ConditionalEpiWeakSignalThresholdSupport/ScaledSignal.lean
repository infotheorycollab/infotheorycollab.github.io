import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FiniteSignal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CenterSignal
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

variable (Q : Measure E) [IsProbabilityMeasure Q]

def scaled (ε : ℝ) := ENNReal.ofReal (2 / ε^2) * pairInfo (signal P Q ε)

variable {P} {C : E →L[ℝ] E} {φ : E → E} {B D H ε : ℝ}

theorem scale_up {x : ℝ} (he : 0 < ε)
    (h : ENNReal.ofReal (ε^2 / 2 * x) ≤ pairInfo (signal P Q ε)) :
    ENNReal.ofReal x ≤ scaled P Q ε := by
  unfold scaled
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem scaled_lower (h : Integrable (fun w => ‖w‖^2) P) (hc : Moments (center P) C)
    (hr : 0 ≤ R) (he : 0 < ε) (hf : Differentiable ℝ φ)
    (hg : Differentiable ℝ (fderiv ℝ φ)) (hb : ∀ z, ‖φ z‖ ≤ B)
    (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D) (hh : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) :
    ENNReal.ofReal (CR.objective Q C φ - penalty (center P) C B D H R ε) ≤ scaled P Q ε :=
  scale_up Q he ((finite_signal Q (center_second P h) hc (mean_zero P h)
    hr he.le hf hg hb hd hh).trans (center_signal P Q ε))

theorem tail_limit (h : Integrable (fun w => ‖w‖^2) P) :
    Tendsto (fun n : ℕ => tail P n) atTop (𝓝 0) := by
  have hi (n : ℕ) := lost_int h n
  have hm (n : ℕ) : ∀ᵐ w ∂P, ‖lost (n:ℝ) w‖ ≤ ‖w‖^2 := by
    filter_upwards with w
    unfold lost
    split <;> simp [Real.norm_of_nonneg (sq_nonneg _),sq_nonneg]
  have hl : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => lost (n:ℝ) w) atTop (𝓝 (0:ℝ)) := by
    filter_upwards with w
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖w‖)] with n hn
    exact (if_pos hn).symm
  simpa [tail] using tendsto_integral_of_dominated_convergence (fun w => ‖w‖^2)
    (fun n => (hi n).aestronglyMeasurable) h hm hl

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.scale_up, ``Weak.scaled_lower, ``Weak.tail_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
