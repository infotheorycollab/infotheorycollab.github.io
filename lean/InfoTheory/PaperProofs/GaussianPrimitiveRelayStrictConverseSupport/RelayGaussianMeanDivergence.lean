import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalProjectionData
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Moments.Basic

/-! The Gaussian relative-entropy lower bound for a shift of the conditional mean. -/

open MeasureTheory ProbabilityTheory InformationTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Relative entropy dominates the linear functional of the input law minus the
logarithmic moment generating function of the reference. -/
theorem integral_sub_log_exp_le_klDiv {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : E → ℝ} (hFin : klDiv μ ν ≠ ⊤) (hInt : Integrable f μ)
    (hExp : Integrable (fun z => Real.exp (f z)) ν) :
    (∫ z, f z ∂μ) - Real.log (∫ z, Real.exp (f z) ∂ν) ≤ (klDiv μ ν).toReal := by
  obtain ⟨hAc, hLlr⟩ := klDiv_ne_top_iff.mp hFin
  haveI : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hExp
  have hAc' : μ ≪ ν.tilted f := hAc.trans (absolutelyContinuous_tilted hExp)
  have hkl : (klDiv μ ν).toReal = ∫ z, llr μ ν z ∂μ :=
    toReal_klDiv_of_measure_eq hAc (by simp)
  have hkl' : (klDiv μ (ν.tilted f)).toReal = ∫ z, llr μ (ν.tilted f) z ∂μ :=
    toReal_klDiv_of_measure_eq hAc' (by simp)
  have hLlr' := integral_llr_tilted_right hAc hInt hExp hLlr
  have hNonneg : 0 ≤ (klDiv μ (ν.tilted f)).toReal := ENNReal.toReal_nonneg
  rw [hkl', hLlr', ← hkl] at hNonneg
  linarith

/-- The block Gaussian moment generating function in any linear direction,
with integrability of its exponential. -/
theorem gaussian_dot_log_mgf {n : ℕ} {v : ℝ} (hv : 0 ≤ v) (b : V n) :
    Integrable (fun z => Real.exp (dot b z)) (gam n v) ∧
      Real.log (∫ z, Real.exp (dot b z) ∂(gam n v)) = (v / 2) * nsq b := by
  let γ := gam n v
  let Y (i : Fin n) (z : V n) := b i * z i
  have hY (i : Fin n) : Measurable (Y i) := measurable_const.mul (measurable_pi_apply i)
  have hIndep : iIndepFun Y γ :=
    iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 v.toNNReal)
      (X := fun i x => b i * x)
      (fun _ => (measurable_const.mul measurable_id).aemeasurable)
  have hEval (i : Fin n) : MeasurePreserving (fun z : V n => z i) γ (gaussianReal 0 v.toNNReal) :=
    measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v.toNNReal) i
  have iY (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (fun z => Real.exp (1 * Y i z)) γ := by
    simp only [Y, one_mul]
    exact (hEval i).integrable_comp_of_integrable (integrable_exp_mul_gaussianReal (b i))
  have hDot : dot b = ∑ i : Fin n, Y i := by
    funext z
    simp only [dot, Finset.sum_apply, Y]
  have hCov (i : Fin n) : cgf (Y i) γ 1 = (v / 2) * (b i) ^ 2 := by
    unfold cgf
    rw [show Y i = (fun z : V n => b i * z i) from rfl, mgf_const_mul, mul_one,
      ← mgf_id_map (hEval i).measurable.aemeasurable, (hEval i).map_eq,
      mgf_id_gaussianReal, Real.log_exp, Real.toNNReal_of_nonneg hv]
    change 0 * b i + v * (b i) ^ 2 / 2 = (v / 2) * (b i) ^ 2
    ring
  have hInt := hIndep.integrable_exp_mul_sum hY (s := Finset.univ) (t := 1) iY
  have hCgf := hIndep.cgf_sum hY (s := Finset.univ) (t := 1) iY
  change Integrable (fun z => Real.exp (dot b z)) γ ∧
    Real.log (∫ z, Real.exp (dot b z) ∂γ) = _
  rw [hDot]
  refine ⟨by simpa only [one_mul] using hInt, ?_⟩
  rw [← show cgf (∑ i : Fin n, Y i) γ 1 =
    Real.log (∫ z, Real.exp ((∑ i : Fin n, Y i) z) ∂γ) by simp [cgf, mgf], hCgf]
  simp_rw [hCov]
  rw [nsq, Finset.mul_sum]

set_option maxHeartbeats 450000 in
/-- Finite KL divergence to an isotropic Gaussian controls the squared distance
between the actual mean and the Gaussian center. -/
theorem gaussian_klDiv_ge_sq_mean {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (a : V n) {v : ℝ} (hv : 0 < v) (hSq : Integrable (nsq : V n → ℝ) μ)
    (hFin : klDiv μ ((gam n v).map (fun z => a + z)) ≠ ⊤) :
    let m := WithLp.ofLp (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂μ)
    nsq (m - a) / (2 * v) ≤ (klDiv μ ((gam n v).map (fun z => a + z))).toReal := by
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let m := WithLp.ofLp (∫ z, enc z ∂μ)
  let b := (1 / v) • (m - a)
  let γ := gam n v
  let T (z : V n) := a + z
  let ν := γ.map T
  let f (z : V n) := dot b (z - a)
  have hT : Measurable T := measurable_const.add measurable_id
  have hf : Measurable f := measurable_dot.comp
    (measurable_const.prodMk (measurable_id.sub measurable_const))
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hLp : MemLp enc 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hEnc.aestronglyMeasurable).2
    simp_rw [hNorm]
    exact hSq
  have iEnc : Integrable enc μ := hLp.integrable (by norm_num)
  have iCoord (i : Fin n) : Integrable (fun z : V n => z i) μ := by
    let C := (PiLp.proj 2 (fun _ : Fin n => ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    exact C.integrable_comp iEnc
  have hCoord (i : Fin n) : (∫ z : V n, z i ∂μ) = m i := by
    let C := (PiLp.proj 2 (fun _ : Fin n => ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    exact C.integral_comp_comm iEnc
  have hRes : Integrable (fun z => nsq (z - a)) μ :=
    integrable_square_sub measurable_id measurable_const hSq (integrable_const _)
  have iF : Integrable f μ :=
    integrable_dot_of_square measurable_const (measurable_id.sub measurable_const)
      (integrable_const _) hRes
  have hMean : (∫ z, f z ∂μ) = dot b (m - a) := by
    simp only [f, dot, Pi.sub_apply]
    have hTerm (i : Fin n) : Integrable (fun z : V n => b i * (z i - a i)) μ :=
      ((iCoord i).sub (integrable_const (a i))).const_mul (b i)
    rw [integral_finset_sum' Finset.univ (fun i _ => hTerm i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hSub : (∫ z : V n, z i - a i ∂μ) =
        (∫ z : V n, z i ∂μ) - ∫ _ : V n, a i ∂μ :=
      integral_sub (iCoord i) (integrable_const (a i))
    rw [integral_const_mul, hSub, hCoord i]
    simp
  have hF (z : V n) : f (T z) = dot b z := by
    change dot b (a + z - a) = dot b z
    rw [add_sub_cancel_left]
  obtain ⟨iExp, hExp⟩ := gaussian_dot_log_mgf hv.le b
  have hExpEq (z : V n) : Real.exp (f (T z)) = Real.exp (dot b z) :=
    congrArg Real.exp (hF z)
  have iExp' : Integrable (fun z => Real.exp (f z)) ν :=
    (integrable_map_measure hf.exp.aestronglyMeasurable hT.aemeasurable).2
      (iExp.congr (ae_of_all _ fun z => (hExpEq z).symm))
  have hIntegral : (∫ z, Real.exp (f z) ∂ν) = ∫ z, Real.exp (f (T z)) ∂γ :=
    integral_map hT.aemeasurable hf.exp.aestronglyMeasurable
  have hLog : Real.log (∫ z, Real.exp (f z) ∂ν) = (v / 2) * nsq b := by
    rw [hIntegral, integral_congr_ae (ae_of_all _ hExpEq)]
    exact hExp
  have h := integral_sub_log_exp_le_klDiv μ ν hFin iF iExp'
  rw [hMean, hLog] at h
  refine le_trans (le_of_eq ?_) h
  change nsq (m - a) / (2 * v) = dot ((1 / v) • (m - a)) (m - a) -
    (v / 2) * nsq ((1 / v) • (m - a))
  rw [dot_smul_left, nsq_smul, show dot (m - a) (m - a) = nsq (m - a) by
    simp only [dot, nsq, pow_two]]
  field_simp [hv.ne']
  <;> ring

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
