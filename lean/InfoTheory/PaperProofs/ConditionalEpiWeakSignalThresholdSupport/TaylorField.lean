import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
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

variable {φ : E → E} {D H : ℝ}

theorem variation (hf : Differentiable ℝ φ) (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ D) (u v : E) :
    ‖φ (u+v) - φ u‖ ≤ D * ‖v‖ := by
  simpa using (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf x) (fun x _ => hd x) (Set.mem_univ u) (Set.mem_univ (u+v))

def rem (φ : E → E) (u v : E) := φ (u+v) - φ u - fderiv ℝ φ u v

theorem linear_rem (hf : Differentiable ℝ φ) (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ D) (u v : E) :
    ‖rem φ u v‖ ≤ 2 * D * ‖v‖ := by
  have h := ((fderiv ℝ φ u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hd u) (norm_nonneg v))
  exact (norm_sub_le _ _).trans (by linarith [variation hf hd u v])

/-- Integrate the linear bound on the derivative error by comparison
with the quadratic boundary along the segment. -/
theorem quadratic_rem (hf : Differentiable ℝ φ) (hg : Differentiable ℝ (fderiv ℝ φ))
    (hh : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) (u v : E) :
    ‖rem φ u v‖ ≤ H / 2 * ‖v‖^2 := by
  let g (t : ℝ) := φ (u+t • v) - φ u - t • fderiv ℝ φ u v
  let g' (t : ℝ) := (fderiv ℝ φ (u+t • v) - fderiv ℝ φ u) v
  have hg' (t : ℝ) : HasDerivAt g (g' t) t := by
    have hp : HasDerivAt (fun s : ℝ => u+s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add u
    have hq : HasDerivAt (fun s : ℝ => s • fderiv ℝ φ u v) (fderiv ℝ φ u v) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ φ u v)
    exact (((hf _).hasFDerivAt.comp_hasDerivAt t hp).sub_const (φ u)).sub hq
  let b (t : ℝ) := H / 2 * ‖v‖^2 * t^2
  have hb (t : ℝ) : HasDerivAt b (H * t * ‖v‖^2) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (H / 2 * ‖v‖^2) using 1
    <;> norm_num [b] <;> ring
  have he (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖g' t‖ ≤ H * t * ‖v‖^2 := by
    have ht' := (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hg x) (fun x _ => hh x) (Set.mem_univ u) (Set.mem_univ (u+t • v))
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1] at ht'
    exact ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right ht' (norm_nonneg v))).trans_eq (by ring)
  have hi := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (hg' t).continuousAt.continuousWithinAt)
    (fun t _ => (hg' t).hasDerivWithinAt) (by simp [g,b]) hb he
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g,b,rem] using hi

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.variation, ``Weak.linear_rem, ``Weak.quadratic_rem] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
