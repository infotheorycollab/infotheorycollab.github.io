import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeakScore
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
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

def slope (V : E → ℝ) (v x : E) := fderiv ℝ V x v

def dens (V : E → ℝ) (x : E) := exp (-V x)

structure Law (V : E → ℝ) (Q : Measure E) : Prop where
  smooth : ContDiff ℝ 2 V
  density : Q = volume.withDensity (fun x => ENNReal.ofReal (dens V x))

theorem Law.meas (h : Law V Q) : Measurable (fun x => ENNReal.ofReal (dens V x)) :=
  h.smooth.continuous.neg.rexp.measurable.ennreal_ofReal

theorem Law.lift (h : Law V Q) {f : E → ℝ} (hf : Integrable f Q) :
    Integrable (fun x => dens V x * f x) := by
  rw [h.density,integrable_withDensity_iff_integrable_smul' h.meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  simpa only [dens, ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul] using hf

theorem Law.average (h : Law V Q) (f : E → ℝ) :
    (∫ x, f x ∂Q) = ∫ x, dens V x * f x := by
  rw [h.density,integral_withDensity_eq_integral_toReal_smul h.meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [dens, ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

theorem Law.deriv (h : Law V Q) (v x : E) :
    fderiv ℝ (dens V) x v = -(dens V x * slope V v x) := by
  have hv := (h.smooth.differentiable (by norm_num) x).hasFDerivAt
  rw [show dens V = fun y => exp ((-V) y) from rfl,hv.neg.exp.fderiv]
  simp [dens,slope]

theorem Law.parts (h : Law V Q) {g : E → ℝ} (hg : Differentiable ℝ g)
    (hi : Integrable g Q) (hd : Integrable (slope g v) Q)
    (hm : Integrable (fun x => g x * slope V v x) Q) :
    (∫ x, slope g v x ∂Q) = ∫ x, g x * slope V v x ∂Q := by
  have h₁ : Integrable (fun x => fderiv ℝ (dens V) x v * g x) := by
    refine (h.lift hm).neg.congr (Eventually.of_forall fun x => ?_)
    simp only [h.deriv,Pi.neg_apply]
    ring
  have hp : Differentiable ℝ (dens V) := (h.smooth.differentiable (by norm_num)).neg.exp
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ (h.lift hd)
    (h.lift hi) (fun x _ => hp x) (fun x _ => hg x)
  rw [h.average,h.average]
  rw [← integral_neg] at he
  exact he.trans (integral_congr_ae (Eventually.of_forall fun x => by simp only [h.deriv]; ring))

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.meas, ``Potential.Law.lift, ``Potential.Law.average, ``Potential.Law.deriv, ``Potential.Law.parts] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
