import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WindowFatou
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialTest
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

def energy (V : E → ℝ) (v : E) (L : ℝ) (x : E) :=
  slope V v x ^ 2 / 2 + (L - slope (slope V v) v x)

theorem Law.energy_bound (h : Law V Q) {L : ℝ} (hl : 0 ≤ L)
    (hu : ∀ x, slope (slope V v) v x ≤ L) :
    Integrable (energy V v L) Q := by
  have hs := h.slope_smooth v
  have hd : Continuous (slope (slope V v) v) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : Continuous (energy V v L) :=
    ((hs.continuous.pow 2).div_const 2).add (continuous_const.sub hd)
  obtain ⟨M,hM⟩ := window_bound v
  apply window_fatou hc (fun x => add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sub_nonneg.mpr (hu x)))
    (B := L + 2*M)
  intro n
  obtain ⟨ha,hb,he⟩ := h.compact_parts (h.test_smooth v n) (test_compact V v n) v
  refine ⟨_,(integrable_const (L+2*M)).add (hb.sub ha),?_,?_⟩
  · rw [integral_add' (integrable_const _) (hb.sub ha),integral_sub' hb ha,he]
    simp
  intro x
  simp only [Pi.add_apply, Pi.sub_apply, h.test_deriv, energy, test]
  have h₁ := mul_le_mul_of_nonneg_right (window_sq n x) hl
  have h₂ := hM n x
  nlinarith [sq_nonneg (window n x * slope V v x - 2 * slope (window n) v x)]

theorem Law.square_bound (h : Law V Q) {L : ℝ} (hl : 0 ≤ L)
    (hu : ∀ x, slope (slope V v) v x ≤ L) :
    Integrable (fun x => slope V v x ^ 2) Q ∧ Integrable (slope (slope V v) v) Q := by
  have he := h.energy_bound hl hu
  have hs : Integrable (fun x => slope V v x ^ 2) Q := by
    refine (he.const_mul 2).mono' ((h.slope_smooth v).continuous.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold energy
    linarith [hu x]
  refine ⟨hs, ((integrable_const L).sub (he.sub (hs.div_const 2))).congr ?_⟩
  filter_upwards with x
  simp only [Pi.sub_apply,energy]
  ring

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.energy_bound, ``Potential.Law.square_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
