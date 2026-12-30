import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialParts
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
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

def gradV (V : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x)

theorem project (V : E → ℝ) (v x : E) : ⟪v,gradV V x⟫ = slope V v x := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

def Upper (V : E → ℝ) (A : E →L[ℝ] E) : Prop :=
  ∀ v, 0 ≤ ⟪A v,v⟫ ∧ ∀ x, slope (slope V v) v x ≤ ⟪A v,v⟫

variable {A : E →L[ℝ] E}

theorem Law.cont_grad (h : Law V Q) : Continuous (gradV V) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (h.smooth.continuous_fderiv (by norm_num))

theorem Law.score (h : Law V Q) (ha : Upper V A) : CR.Score Q (gradV V) := by
  refine ⟨h.cont_grad.measurable,?_,?_⟩
  · let b := stdOrthonormalBasis ℝ E
    simp_rw [← b.sum_sq_norm_inner_right,project,Real.norm_eq_abs,sq_abs]
    exact integrable_finsetSum _ (fun i _ =>
      (h.directional (ha (b i)).1 (ha (b i)).2).2.1)
  intro g hg hc v
  simp_rw [project]
  exact (h.compact_parts (hg.of_le (by simp)) hc v).2.2

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.project, ``Potential.Law.cont_grad, ``Potential.Law.score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
