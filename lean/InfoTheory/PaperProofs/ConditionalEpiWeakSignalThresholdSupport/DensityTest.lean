import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.JointScore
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

def testCurvature (A : E →L[ℝ] E) (f : E → ℝ) (x v : E) (b : ℝ) :=
  slope (slope f v) v x + 2*b*slope f v x + (b^2 + quad A v)*f x

def Admissible (A : E →L[ℝ] E) (f : E → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∀ x, 0 < f x) ∧ ∀ x v b, 0 ≤ testCurvature A f x v b

variable {A : E →L[ℝ] E}

theorem test_formula (h : ContDiff ℝ 2 V) (A : E →L[ℝ] E) (x v : E) (b : ℝ) :
    testCurvature A (dens V) x v b =
      dens V x * ((b - slope V v x)^2 + quad A v - slope (slope V v) v x) := by
  have hd := h.differentiable (by norm_num)
  have hf : Differentiable ℝ (dens V) := hd.neg.exp
  have hs : Differentiable ℝ (slope V v) :=
    ((show ContDiff ℝ 1 (fderiv ℝ V) from h.fderiv_right (by norm_num)).clm_apply
      (contDiff_const (c := v))).differentiable (by simp)
  have he : slope (dens V) v = fun y => -(dens V y * slope V v y) := by
    ext y
    rw [slope,show dens V = fun z => exp ((-V) z) from rfl,
      (hd y).hasFDerivAt.neg.exp.fderiv]
    simp [dens,slope]
  have hh := ((hf x).hasFDerivAt.mul (hs x).hasFDerivAt).neg
  rw [testCurvature,he]
  have h₁ : fderiv ℝ (dens V) x v = _ := congrFun he x
  change fderiv ℝ (dens V) x v = -(dens V x * slope V v x) at h₁
  unfold slope at *
  erw [hh.fderiv]
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,h₁]
  ring

theorem curvature_iff (h : ContDiff ℝ 2 V) (hp : ∀ v, 0 ≤ quad A v) :
    Upper V A ↔ Admissible A (dens V) := by
  constructor
  · intro hu
    refine ⟨h.neg.exp,fun _ => exp_pos _,fun x v b => ?_⟩
    rw [test_formula h]
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr
      ((hu v).2 x |>.trans (le_add_of_nonneg_left (sq_nonneg _))))
  intro hf v
  refine ⟨hp v,fun x => ?_⟩
  have ht := hf.2.2 x v (slope V v x)
  rw [test_formula h,sub_self,sq,zero_mul,zero_add] at ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (exp_pos _))

theorem from_density {f : E → ℝ} (hf : Admissible A f) (hp : ∀ v, 0 ≤ quad A v) :
    ContDiff ℝ 2 (fun x => -log (f x)) ∧ Upper (fun x => -log (f x)) A := by
  have hd := (hf.1.log (fun x => (hf.2.1 x).ne')).neg
  refine ⟨hd,(curvature_iff hd hp).mpr ?_⟩
  change Admissible A (dens (fun x => -log (f x)))
  rw [show dens (fun x => -log (f x)) = f by ext x; simp [dens,exp_log (hf.2.1 x)]]
  exact hf

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.test_formula, ``Potential.curvature_iff, ``Potential.from_density] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
