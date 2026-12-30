import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Truncated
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

theorem projection_square (h : Integrable (fun w => ‖w‖^2) P) (v : E) :
    Integrable (fun w => ⟪v,w⟫^2) P := by
  refine (h.const_mul (‖v‖^2)).mono' ((innerSL ℝ v).continuous.pow 2).aestronglyMeasurable ?_
  filter_upwards with w
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v w) 2).trans (mul_pow _ _ _).le

theorem clip_square (v w : E) : ⟪v,clip R w⟫^2 ≤ ⟪v,w⟫^2 := by
  unfold clip
  split
  · exact le_rfl
  simpa using sq_nonneg ⟪v,w⟫

theorem clip_variance (h : Integrable (fun w => ‖w‖^2) P) (hr : 0 ≤ R) (v : E) :
    (∫ w, ⟪v,psi P R w⟫^2 ∂P) ≤ ∫ w, ⟪v,w⟫^2 ∂P := by
  let c := ⟪v, ∫ y, clip R y ∂P⟫
  have h1 : Integrable (fun w => ⟪v,clip R w⟫) P := (clip_integrable P hr).const_inner v
  have h2 := projection_square P h v
  have ht : Integrable (fun w => ⟪v,clip R w⟫^2) P := by
    refine h2.mono' (((innerSL ℝ v).continuous.measurable.comp
      measurable_clip).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact clip_square v w
  have he : (fun w => ⟪v,psi P R w⟫^2) =
      (fun w => ⟪v,clip R w⟫^2 - 2*c*⟪v,clip R w⟫ + c^2) := by
    funext w
    rw [psi,inner_sub_right]
    unfold c
    ring
  have hd : Integrable (fun w => ⟪v,clip R w⟫^2 - 2*c*⟪v,clip R w⟫) P := ht.sub (h1.const_mul (2*c))
  rw [he,integral_add hd (integrable_const (c^2)),
    integral_sub ht (h1.const_mul (2*c)),integral_const_mul,integral_inner (clip_integrable P hr)]
  have hi := integral_mono ht h2 (fun w => clip_square v w)
  have hc : (∫ _ : E, c^2 ∂P) = c^2 := by simp
  rw [hc]
  unfold c
  nlinarith [sq_nonneg ⟪v, ∫ y, clip R y ∂P⟫]

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.projection_square, ``Weak.clip_square, ``Weak.clip_variance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
