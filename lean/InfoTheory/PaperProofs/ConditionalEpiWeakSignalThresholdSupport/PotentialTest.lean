import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialCutoff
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

theorem Law.slope_smooth (h : Law V Q) (v : E) : ContDiff ℝ 1 (slope V v) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ V) := h.smooth.fderiv_right (by norm_num)
  exact hd.clm_apply contDiff_const

theorem Law.compact_parts (h : Law V Q) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v : E) :
    Integrable (slope g v) Q ∧ Integrable (fun x => g x * slope V v x) Q ∧
      (∫ x, slope g v x ∂Q) = ∫ x, g x * slope V v x ∂Q := by
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ := Q) hc
  have hm : Integrable (fun x => g x * slope V v x) Q :=
    (hg.continuous.mul (h.slope_smooth v).continuous).integrable_of_hasCompactSupport
      (hc.mul_right (f' := slope V v))
  have hd : Integrable (slope g v) Q := by
    obtain ⟨B,hB⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ)
    have hd : Continuous (slope g v) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (integrable_const (B*‖v‖)).mono' hd.aestronglyMeasurable (Eventually.of_forall fun x =>
      ((fderiv ℝ g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)))
  exact ⟨hd,hm,h.parts (hg.differentiable (by simp)) hi hd hm⟩

def test (V : E → ℝ) (v : E) (n : ℕ) (x : E) := window n x ^ 2 * slope V v x

theorem Law.test_smooth (h : Law V Q) (v : E) (n : ℕ) : ContDiff ℝ 1 (test V v n) := by
  have hs : ContDiff ℝ 1 (window n : E → ℝ) := (window_smooth n).of_le (by simp)
  exact (hs.pow 2).mul (h.slope_smooth v)

theorem test_compact (V : E → ℝ) (v : E) (n : ℕ) : HasCompactSupport (test V v n) := by
  change HasCompactSupport (fun x : E => window n x ^ 2 * slope V v x)
  simp only [sq]
  exact ((window_compact n).mul_right (f' := window n)).mul_right (f' := slope V v)

theorem Law.test_deriv (h : Law V Q) (v x : E) (n : ℕ) :
    slope (test V v n) v x = 2 * window n x * slope (window n) v x * slope V v x +
      window n x ^ 2 * slope (slope V v) v x := by
  have ha := ((window_smooth (E := E) n).differentiable (by simp) x).hasFDerivAt
  have hb := ((h.slope_smooth v).differentiable (by simp) x).hasFDerivAt
  have he : test V v n = window n * window n * slope V v := by ext x; simp [test,sq]
  rw [he, slope, ((ha.mul ha).mul hb).fderiv]
  simp [slope]
  ring

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.slope_smooth, ``Potential.Law.compact_parts, ``Potential.Law.test_smooth, ``Potential.test_compact, ``Potential.Law.test_deriv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
