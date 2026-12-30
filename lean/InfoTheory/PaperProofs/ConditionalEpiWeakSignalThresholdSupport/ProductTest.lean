import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ClipVariance
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ExpError
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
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

def probe (R ε : ℝ) (φ : E → E) (x : E × E) :=
  ε * ⟪φ x.2,psi P R x.1⟫

variable {ε B : ℝ} {φ : E → E}

theorem probe_meas (hp : Measurable φ) : Measurable (probe P R ε φ) :=
  measurable_const.mul ((hp.comp measurable_snd).inner ((measurable_psi P).comp measurable_fst))

theorem probe_bound (hr : 0 ≤ R) (he : 0 ≤ ε) (hb : ∀ z, ‖φ z‖ ≤ B) (x : E × E) :
    |probe P R ε φ x| ≤ 2*ε*R*B := by
  unfold probe
  rw [abs_mul,abs_of_nonneg he,← Real.norm_eq_abs]
  have h := (proj_bound P hr (φ x.2) x.1).trans
    (mul_le_mul_of_nonneg_right (hb x.2) (by positivity))
  exact (mul_le_mul_of_nonneg_left h he).trans_eq (by ring)

theorem probe_int (μ : Measure (E × E)) [IsProbabilityMeasure μ]
    (hr : 0 ≤ R) (he : 0 ≤ ε) (hp : Measurable φ) (hb : ∀ z, ‖φ z‖ ≤ B) :
    Integrable (probe P R ε φ) μ :=
  (integrable_const (2*ε*R*B)).mono' (probe_meas P hp).aestronglyMeasurable
    (Eventually.of_forall (probe_bound P hr he hb))

theorem probe_centered (Q : Measure E) [IsProbabilityMeasure Q]
    (hr : 0 ≤ R) (he : 0 ≤ ε) (hp : Measurable φ) (hb : ∀ z, ‖φ z‖ ≤ B) :
    (∫ x, probe P R ε φ x ∂P.prod Q) = 0 := by
  rw [integral_prod_symm _ (probe_int P _ hr he hp hb)]
  simp_rw [probe,integral_const_mul,projected P hr]
  simp

theorem probe_cost (Q : Measure E) [IsProbabilityMeasure Q]
    (hr : 0 ≤ R) (he : 0 ≤ ε) (hp : Measurable φ) (hb : ∀ z, ‖φ z‖ ≤ B)
    (h : Integrable (fun w => ‖w‖^2) P)
    (C : E →L[ℝ] E) (hc : ∀ v, (∫ w, ⟪v,w⟫^2 ∂P) = ⟪v,C v⟫) :
    (∫ x, probe P R ε φ x ^ 2 ∂P.prod Q) ≤ ε^2 * ∫ z, ⟪φ z,C (φ z)⟫ ∂Q := by
  have hs : Integrable (fun x => probe P R ε φ x ^ 2) (P.prod Q) := by
    refine (integrable_const ((2*ε*R*B)^2)).mono'
      ((probe_meas P hp).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (probe_bound P hr he hb x) _
  have hi : Integrable (fun z => ⟪φ z,C (φ z)⟫) Q := by
    refine (integrable_const (B*(‖C‖*B))).mono'
      (hp.inner (C.continuous.measurable.comp hp)).aestronglyMeasurable ?_
    filter_upwards with z
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hb z)
      ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)))
      (norm_nonneg _) ((norm_nonneg _).trans (hb z)))
  rw [integral_prod_symm _ hs,← integral_const_mul]
  refine integral_mono hs.integral_prod_right (hi.const_mul _) ?_
  intro z
  simp only [probe,mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((clip_variance P h hr (φ z)).trans_eq (hc _)) (sq_nonneg _)

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.probe_meas, ``Weak.probe_bound, ``Weak.probe_int, ``Weak.probe_centered, ``Weak.probe_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
