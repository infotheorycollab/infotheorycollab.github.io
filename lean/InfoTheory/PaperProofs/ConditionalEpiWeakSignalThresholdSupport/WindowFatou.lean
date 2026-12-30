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

/-- Localized integral bounds suffice without monotonicity of the cutoff. -/
theorem window_fatou {F : E → ℝ} (hf : Continuous F) (hp : ∀ x, 0 ≤ F x)
    {B : ℝ} (h : ∀ n : ℕ, ∃ G : E → ℝ, Integrable G Q ∧
      (∫ x, G x ∂Q) ≤ B ∧ ∀ x, window n x ^ 2 * F x ≤ G x) :
    Integrable F Q := by
  let f := fun n : ℕ => fun x : E => ENNReal.ofReal (window n x ^ 2 * F x)
  have hm (n : ℕ) : Measurable (f n) :=
    (((window_smooth n).continuous.pow 2).mul hf).measurable.ennreal_ofReal
  have ht (x : E) : liminf (fun n => f n x) atTop = ENNReal.ofReal (F x) := by
    apply Tendsto.liminf_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [window_limit x] with n hn
    simp [f,hn]
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr ?_⟩
  have ha := lintegral_liminf_le (μ := Q) (u := atTop) hm
  simp_rw [ht] at ha
  refine ha.trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B)))
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  refine Eventually.of_forall fun n => ?_
  obtain ⟨G,hi,hb,he⟩ := h n
  have hg : 0 ≤ᵐ[Q] G := Eventually.of_forall fun x =>
    (mul_nonneg (sq_nonneg _) (hp x)).trans (he x)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb)
  rw [ofReal_integral_eq_lintegral_ofReal hi hg]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (he x)

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.window_fatou] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
