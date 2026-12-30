import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialLaw
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Cutoff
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

open CR

def window (n : ℕ) (x : E) : ℝ := (bump (E := E)) (((n:ℝ)+1)⁻¹ • x)

theorem window_smooth (n : ℕ) : ContDiff ℝ ∞ (window n : E → ℝ) :=
  (bump (E := E)).contDiff.comp ((contDiff_const (c := ((n:ℝ)+1)⁻¹)).smul contDiff_id)

theorem window_compact (n : ℕ) : HasCompactSupport (window n : E → ℝ) :=
  (bump (E := E)).hasCompactSupport.comp_smul (by positivity : ((n:ℝ)+1)⁻¹ ≠ 0)

theorem window_sq (n : ℕ) (x : E) : window n x ^ 2 ≤ 1 := by
  have h : 0 ≤ window n x := (bump (E := E)).nonneg
  have hu : window n x ≤ 1 := (bump (E := E)).le_one
  nlinarith

theorem window_limit (x : E) : ∀ᶠ n in atTop, window n x = 1 := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ • x) atTop (𝓝 0) := by
    simpa using (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop.smul
      (tendsto_const_nhds (x := x))
  filter_upwards [h.eventually (Metric.ball_mem_nhds (0:E) (bump (E := E)).rIn_pos)] with n hn
  exact ((bump (E := E)).eventuallyEq_one_of_mem_ball hn).eq_of_nhds

theorem window_bound (v : E) : ∃ M : ℝ, ∀ n x, slope (window n) v x ^ 2 ≤ M := by
  have hs : ContDiff ℝ ∞ (bump (E := E) : E → ℝ) := (bump (E := E)).contDiff
  obtain ⟨B,hB⟩ := (hs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((bump (E := E)).hasCompactSupport.fderiv ℝ)
  refine ⟨(B * ‖v‖)^2,fun n x => ?_⟩
  let c := ((n:ℝ)+1)⁻¹
  have hc : ‖c‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity)]
    exact inv_le_one_of_one_le₀ (by simp)
  have hd := (hs.differentiable (by simp) (c • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c)
  have he : slope (window n) v x = fderiv ℝ (bump (E := E)) (c • x) (c • v) := by
    exact congrArg (fun L : E →L[ℝ] ℝ => L v) hd.fderiv
  rw [he,← sq_abs,← Real.norm_eq_abs]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul]
  exact mul_le_mul (hB _) (mul_le_of_le_one_left (norm_nonneg _) hc)
    (by positivity) ((norm_nonneg _).trans (hB 0))

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.window_smooth, ``Potential.window_compact, ``Potential.window_sq, ``Potential.window_limit, ``Potential.window_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
