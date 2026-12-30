import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Directional
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped Topology

open scoped ContDiff RealInnerProductSpace
namespace CR
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P]

/-- Distributional score with the sign convention minus grad log density,
tested against compactly supported scalar functions in each direction. -/
structure Score (b : E → E) : Prop where
  measurable : Measurable b
  finite : Integrable (fun x => ‖b x‖^2) P
  parts : ∀ (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
    ∀ v : E, (∫ x, fderiv ℝ g x v ∂P) = ∫ x, g x * ⟪v, b x⟫ ∂P

def info (b : E → E) (v : E) := ∫ x, ⟪v,b x⟫^2 ∂P

variable {P} {b : E → E}

theorem projected_int (hb : Score P b) (v : E) :
    Integrable (fun x => ⟪v,b x⟫^2) P := by
  refine (hb.finite.const_mul (‖v‖^2)).mono' ?_ ?_
  · exact (((innerSL ℝ v).continuous.measurable.comp hb.measurable).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v (b x)) 2).trans
    (mul_pow _ _ _).le

theorem young (x y : ℝ) : ‖x*y‖ ≤ x^2 + y^2 := by
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

theorem score_estimate (hb : Score P b) (v : E) (g : E → ℝ)
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (hi : Integrable (fun x => g x ^ 2) P) :
    2 * (∫ x, fderiv ℝ g x v ∂P) ≤ (∫ x, g x ^ 2 ∂P) + info P b v := by
  have hp := projected_int hb v
  have h : Integrable (fun x => g x * ⟪v, b x⟫) P := by
    refine (hi.add hp).mono' ?_ (Eventually.of_forall fun x => young _ _)
    exact (hg.continuous.measurable.mul
      ((innerSL ℝ v).continuous.measurable.comp hb.measurable)).aestronglyMeasurable
  unfold info
  rw [hb.parts g hg hs v,← integral_const_mul,← integral_add hi hp]
  refine integral_mono (h.const_mul 2) (hi.add hp) ?_
  intro x
  change 2 * (g x * ⟪v,b x⟫) ≤ g x ^ 2 + ⟪v,b x⟫ ^ 2
  nlinarith [sq_nonneg (g x - ⟪v,b x⟫)]

theorem score_bound (hb : Score P b) (h : Integrable (fun x : E => ‖x‖^2) P)
    (a v w : E) : 2 * ⟪w,v⟫ ≤ second P w a + info P b v := by
  let L := innerSL ℝ w
  have hi : Integrable (fun x => L (x-a)^2) P := second_int P w a h
  exact le_of_tendsto_of_tendsto ((deriv_limit P L a v).const_mul 2)
    ((square_limit P L a hi).add_const (info P b v))
    (Eventually.of_forall (fun n => score_estimate hb v (test L a n)
      (test_smooth L a n) (test_compact L a n) (square_int P L a hi n)))

end CR

open Lean in
run_cmd do
  for n in #[``CR.projected_int, ``CR.young, ``CR.score_estimate, ``CR.score_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
