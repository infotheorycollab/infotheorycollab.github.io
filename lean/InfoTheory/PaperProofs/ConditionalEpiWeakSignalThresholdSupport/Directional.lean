import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherTest
import Mathlib.Analysis.InnerProductSpace.LinearMap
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

variable (v a : E)

def second (v a : E) := ∫ x, ⟪v, x - a⟫ ^ 2 ∂P

theorem second_int (h : Integrable (fun x : E => ‖x‖^2) P) :
    Integrable (fun x : E => ⟪v, x - a⟫ ^ 2) P := by
  have hi := ((h.add (integrable_const (‖a‖^2))).const_mul 2).const_mul (‖v‖^2)
  refine hi.mono' ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_pow]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v (x-a)) 2) ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x a) 2).trans (by
    dsimp
    nlinarith [sq_nonneg (‖x‖-‖a‖)])

/-- The directional bound works for arbitrary nonzero directions,
and even with the second moment taken about an arbitrary point. -/
theorem cramer_rao (S : E →L[ℝ] E) (h : Integrable (fun x : E => ‖x‖^2) P)
    (hp : 0 < second P v a) :
    ENNReal.ofReal (⟪v, S v⟫ / second P v a) ≤ fisher P S := by
  let t := (second P v a)⁻¹
  have hl : Integrable (fun x => innerSL ℝ v (x-a) ^ 2) P := second_int P v a h
  have hb := affine_bound P S (innerSL ℝ v) a (t • v) hl
  rw [rank_energy S v t,map_smul,map_smul,smul_eq_mul,innerSL_apply_apply] at hb
  change ENNReal.ofReal (2 * (t * ⟪v,S v⟫) - second P v a * (t^2 * ⟪v,S v⟫)) ≤ _ at hb
  convert hb using 2
  unfold t
  field_simp
  <;> ring

theorem variance_bound (S : E →L[ℝ] E) (h : Integrable (fun x : E => ‖x‖^2) P)
    (hp : 0 < second P v (∫ x, x ∂P)) :
    ENNReal.ofReal (⟪v, S v⟫ / second P v (∫ x, x ∂P)) ≤ fisher P S :=
  cramer_rao P v _ S h hp

end CR

open Lean in
run_cmd do
  for n in #[``CR.second_int, ``CR.cramer_rao, ``CR.variance_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
