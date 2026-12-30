import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundNormalizer
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CovarianceMaximum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent


open Potential ProbabilityTheory

theorem round_charFun {m c : ℝ} (hm : 0 < m) (h : Law (gaussV (roundOp m) c) Q) (w : E) :
    charFun Q w = Complex.exp (-(‖w‖ : ℂ)^2/(2*(m : ℂ))) := by
  let b : ℂ := (m:ℂ)/2
  have hb : 0 < b.re := by norm_num [b,Complex.div_re] <;> positivity
  let K := (exp (-c) : ℂ) * (π / b) ^ ((finrank ℝ E : ℂ)/2)
  have he (v : E) : charFun Q v = K * Complex.exp (-(‖v‖ : ℂ)^2/(2*(m:ℂ))) := by
    rw [charFun_apply,h.density,integral_withDensity_eq_integral_toReal_smul h.meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have ht (x : E) : (ENNReal.ofReal (dens (gaussV (roundOp m) c) x)).toReal •
        Complex.exp ((⟪x,v⟫ : ℂ)*Complex.I) =
        (exp (-c) : ℂ) * Complex.exp (-b * (‖x‖ : ℂ)^2 + Complex.I*(⟪v,x⟫ : ℂ)) := by
      rw [ENNReal.toReal_ofReal (show 0 ≤ dens (gaussV (roundOp m) c) x from (exp_pos _).le)]
      change (dens (gaussV (roundOp m) c) x : ℂ) * _ = _
      rw [dens,gaussV,
        round_form,real_inner_self_eq_norm_sq,Complex.ofReal_exp,Complex.ofReal_neg,
        Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow]
      rw [← Complex.exp_add,Complex.ofReal_exp,← Complex.exp_add,real_inner_comm x v]
      congr 1
      simp only [b,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_neg]
      ring
    simp_rw [ht,integral_const_mul,GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb]
    rw [← mul_assoc]
    congr 2
    rw [Complex.I_sq]
    unfold b
    ring
  have hK : (1:ℂ) = K := by simpa using he (0:E)
  rw [he,← hK,one_mul]

theorem round_standard {c : ℝ} (h : Law (gaussV (roundOp 1) c) Q) :
    Q = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext w
  rw [round_charFun zero_lt_one h,charFun_stdGaussian]
  simp

theorem std_standard_law :
    ∃ c : ℝ, Law (gaussV (roundOp 1) c) (stdGaussian E) := by
  obtain ⟨R,c,hR,h⟩ := round_exists E (show 0 < (1:ℝ) by norm_num)
  exact ⟨c,round_standard h ▸ h⟩

theorem gaussian_shape_isGaussian (h : GaussianShape Q) : IsGaussian Q := by
  obtain ⟨B,c,hB⟩ := h
  let a := ∫ x, x ∂Q
  let A := B.toContinuousLinearEquiv
  have hm : Measurable A := A.continuous.measurable
  haveI : IsProbabilityMeasure ((center Q).map B) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hG := round_standard hB
  haveI : IsGaussian ((center Q).map B) := hG ▸ inferInstance
  have hR : (((center Q).map B).map A.symm) = center Q := by
    have hc : (A.symm ∘ (B : E → E)) = id := funext fun x => A.symm_apply_apply x
    rw [Measure.map_map (g := A.symm) (f := (B : E → E)) A.symm.continuous.measurable hm,hc,
      Measure.map_id]
  have hGauss : IsGaussian (((center Q).map B).map A.symm) :=
    isGaussian_map_of_measurable (L := A.symm.toContinuousLinearMap) A.symm.continuous.measurable
  haveI : IsGaussian (center Q) := hR ▸ hGauss
  have hQ : (center Q).map (fun x => x+a) = Q := by
    rw [center,Measure.map_map (show Measurable (fun x : E => x + a) from
      measurable_id.add measurable_const)
      (show Measurable (fun w : E => w - ∫ v, v ∂Q) from measurable_id.sub measurable_const)]
    have hc : ((fun x : E => x + a) ∘ fun w : E => w - ∫ v, v ∂Q) = id :=
      funext fun x => by simp [a]
    rw [hc,Measure.map_id]
  exact hQ ▸ inferInstance

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.round_charFun, ``Reverse.round_standard, ``Reverse.std_standard_law, ``Reverse.gaussian_shape_isGaussian] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
