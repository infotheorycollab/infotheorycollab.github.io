import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialScore
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Moments
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped ContDiff RealInnerProductSpace
namespace Potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {V : E → ℝ} {v : E}

def lin (V : E → ℝ) (z : E × E) := slope V z.2 z.1
def quad (A : E →L[ℝ] E) (w : E) := ⟪A w,w⟫

variable {P : Measure E} [IsProbabilityMeasure P] {A : E →L[ℝ] E}

theorem quad_int (A : E →L[ℝ] E) (hi : Integrable (fun w => ‖w‖^2) P) :
    Integrable (quad A) P := by
  refine (hi.const_mul ‖A‖).mono' (A.continuous.inner continuous_id).aestronglyMeasurable ?_
  filter_upwards with w
  change ‖⟪A w,w⟫‖ ≤ ‖A‖ * ‖w‖ ^ 2
  rw [sq,← mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))

theorem Law.lin_cont (h : Law V Q) : Continuous (lin V) :=
  ((h.smooth.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd

theorem Law.lin_int (h : Law V Q) (ha : Upper V A)
    (hi : Integrable (fun w => ‖w‖^2) P) :
    Integrable (lin V) (Q.prod P) ∧ (∫ z, lin V z ∂Q.prod P) = 0 ∧
    Integrable (fun z => lin V z ^ 2) (Q.prod P) := by
  have hs := (h.score ha).finite
  have hc := h.lin_cont
  have he (z : E × E) : ‖lin V z‖ ≤ ‖gradV V z.1‖ * ‖z.2‖ := by
    rw [lin,← project,mul_comm]
    exact norm_inner_le_norm _ _
  have hl : Integrable (lin V) (Q.prod P) := by
    refine ((hs.comp_fst P).add (hi.comp_snd Q)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with z
    exact (he z).trans (by
      change _ ≤ ‖gradV V z.1‖^2 + ‖z.2‖^2
      nlinarith [sq_nonneg (‖gradV V z.1‖-‖z.2‖),sq_nonneg ‖z.2‖])
  refine ⟨hl,?_,?_⟩
  · rw [integral_prod_symm _ hl]
    have hz (w : E) : (∫ x, lin V (x,w) ∂Q) = 0 :=
      (h.directional (ha w).1 (ha w).2).2.2.2.1
    simp_rw [hz,integral_zero]
  refine (hs.mul_prod hi).mono' (hc.pow 2).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (he z) 2).trans (mul_pow _ _ _).le

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.quad_int, ``Potential.Law.lin_cont, ``Potential.Law.lin_int] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
