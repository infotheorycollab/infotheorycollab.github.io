import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianCharacteristic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology ProbabilityTheory

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent


open Potential ProbabilityTheory

theorem unit_gaussian_from_moments [IsGaussian Q]
    (hQ : Integrable (fun x : E => ‖x‖^2) Q)
    (hmean : ∫ x, x ∂Q = 0) (hc : Moments Q (ContinuousLinearMap.id ℝ E)) :
    Q = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext v
  let L := innerSL ℝ v
  have he : ∫ x, ⟪v,x⟫ ∂Q = 0 := by
    change ∫ x, L x ∂Q = 0
    rw [L.integral_comp_comm (first_moment hQ),hmean,map_zero]
  have hv : Var[fun x => ⟪v,x⟫; Q] = ‖v‖^2 := by
    rw [variance_eq_integral (X := fun x : E => ⟪v,x⟫) L.continuous.measurable.aemeasurable,he]
    simpa [real_inner_self_eq_norm_sq] using hc.project v
  rw [IsGaussian.charFun_eq,charFun_stdGaussian]
  simp only [integral_complex_ofReal]
  rw [he,hv]
  simp [Complex.ofReal_pow,neg_div]

theorem unit_gaussian_power (hQ : finiteLaw Q) {c : ℝ}
    (h : Law (gaussV (roundOp 1) c) Q)
    (hh : (∫ x, ‖x‖^2 ∂Q) = (finrank ℝ E : ℝ)) : power Q = 1 := by
  obtain ⟨ha,hb,he⟩ := h.reference
  have hz : llr Q volume =ᵐ[Q] fun x => -gaussV (roundOp 1) c x := by
    filter_upwards [ha.ae_le (neg_llr hb),ha.ae_le he] with x hx hy
    exact hx.symm.trans (congrArg Neg.neg hy)
  have hi : diffEntropy volume Q = (finrank ℝ E : ℝ)/2*(log (2*π)+1) := by
    rw [diffEntropy,integral_congr_ae hz,integral_neg,neg_neg]
    simp_rw [gaussV,round_form,one_mul,real_inner_self_eq_norm_sq]
    rw [integral_add (integrable_const _) (hQ.2.const_mul (1/2:ℝ)),integral_const,
      integral_const_mul,hh,round_normalizer (by norm_num) h]
    simp
    rw [mul_comm π 2]
    ring
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'
  unfold power
  rw [hi,show 2/(finrank ℝ E : ℝ)*((finrank ℝ E : ℝ)/2*(log (2*π)+1)) =
    log (2*π)+1 by field_simp,exp_add,exp_log (by positivity)]
  field_simp

theorem whitened_gaussian_law [IsGaussian Q] (hQ : finiteLaw Q)
    {S A : E ≃ₗ[ℝ] E} (ha : A.toLinearMap.IsPositive)
    (hA : A.toLinearMap * A.toLinearMap = S.toLinearMap)
    (hc : Moments (center Q) S.toLinearMap.toContinuousLinearMap) :
    ∃ c : ℝ, Law (gaussV (roundOp 1) c) ((center Q).map A.symm) := by
  let B := A.symm.toLinearMap.toContinuousLinearMap
  let Z := (center Q).map B
  haveI : IsGaussian (center Q) := by unfold center;infer_instance
  haveI : IsGaussian Z := isGaussian_map_of_measurable B.continuous.measurable
  have hm := mapped_covariance (center Q) hc B
  rw [whiten_cov ha hA] at hm
  have hf := (center_entropy hQ).1
  have hfZ : finiteLaw Z := hf.linear A.symm
  have hmean : ∫ x, x ∂Z = 0 := by
    have h₁ := integral_map (μ := center Q) B.continuous.measurable.aemeasurable
      (aestronglyMeasurable_id (μ := (center Q).map B))
    simp only [id] at h₁
    rw [show Z = (center Q).map B from rfl,h₁,
      B.integral_comp_comm (first_moment hf.2),mean_zero Q hQ.2,map_zero]
  have he := unit_gaussian_from_moments hfZ.2 hmean hm
  obtain ⟨c,hc'⟩ := std_standard_law (E := E)
  have hZ : Law (gaussV (roundOp 1) c) Z := he.symm ▸ hc'
  exact ⟨c,hZ⟩

theorem gaussian_shape_power [IsGaussian Q] (hQ : finiteLaw Q)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center Q) S.toLinearMap.toContinuousLinearMap) :
    GaussianShape Q ∧ power Q = rootDet S.toLinearMap := by
  obtain ⟨A,ha,hA⟩ := factor hs
  obtain ⟨hf,hp⟩ := center_entropy hQ
  obtain ⟨c,hZ⟩ := whitened_gaussian_law hQ ha hA hc
  have hm := mapped_covariance (center Q) hc A.symm.toLinearMap.toContinuousLinearMap
  rw [whiten_cov ha hA] at hm
  have h₂ : (∫ x, ‖x‖^2 ∂(center Q).map A.symm) = (finrank ℝ E : ℝ) := by
    rw [show (center Q).map A.symm =
      (center Q).map (A.symm.toLinearMap.toContinuousLinearMap) from rfl,hm.total]
    simp
  refine ⟨⟨A.symm,c,hZ⟩,?_⟩
  have hscale := scale_power hf ha hA
  rw [hp,unit_gaussian_power (hf.linear A.symm) hZ h₂,one_mul] at hscale
  exact hscale.symm

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.unit_gaussian_from_moments, ``Reverse.unit_gaussian_power, ``Reverse.whitened_gaussian_law, ``Reverse.gaussian_shape_power] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
