import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialCutoff
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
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

theorem window_norm (n : ℕ) (x : E) : ‖window n x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ window n x from (CR.bump (E := E)).nonneg)]
  exact (CR.bump (E := E)).le_one

theorem approx (b : E → E) (hb : Continuous b) :
    ∃ F : ℕ → E → E, (∀ n, ContDiff ℝ ∞ (F n)) ∧ (∀ n, HasCompactSupport (F n)) ∧
      (∀ n x, ‖F n x‖ ≤ ‖b x‖ + 1) ∧ ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (b x)) := by
  let f := fun n (x : E) => window n x • b x
  have hu (n : ℕ) : UniformContinuous (f n) :=
    (window_compact n).smul_right.uniformContinuous_of_continuous
      ((window_smooth n).continuous.smul hb)
  choose g hg hd using fun n => (hu n).exists_contDiff_dist_le
    (by positivity : 0 < ((n:ℝ)+1)⁻¹)
  refine ⟨fun n x => window n x • g n x, fun n => (window_smooth n).smul (hg n),
    fun n => (window_compact n).smul_right,?_,?_⟩
  · intro n x
    have h (y : E) : ‖window n x • y‖ ≤ ‖y‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (window_norm n x)
    refine (h _).trans ((norm_le_norm_add_const_of_dist_le (le_refl (dist (g n x) (f n x)))).trans
      (add_le_add (h _) ((hd n x).le.trans ?_)))
    exact inv_le_one_of_one_le₀ (by simp)
  intro x
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht := (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [window_limit x, ht.eventually (gt_mem_nhds he)] with n hn hε
  simpa [f,hn] using (hd n x).trans hε

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.window_norm, ``Potential.approx] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
