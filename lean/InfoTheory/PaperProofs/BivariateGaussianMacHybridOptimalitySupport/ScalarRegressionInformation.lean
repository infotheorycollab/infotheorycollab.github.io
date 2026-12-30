import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.AdditivePredictionEnergy
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.GenieKL
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ConditionalInformationChain
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Conditional information of a scalar Gaussian regression. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open CascadeRateDistortion (cascade_gaussian_scalar_kl)
open GaussianDhtAffineBridge (klDiv_common_marginal_eq_lintegral)
open MimoIcConstantDof (conditionalReferenceKL jointMutualInformation jointMutualInformation_add_klDiv_output)
open GaussianRelayFinitePowerCapacity
  (mutualInformation conditionalMutualInformation conditionalMutualInformation_add_referenceKL)

theorem scalar_regression_referenceKL {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Uof : Ω → U} {E : Ω → ℝ}
    {f : U → ℝ} {s : ℝ} (hs : 0 < s)
    (hU : Measurable Uof) (hE : Measurable E) (hf : Measurable f)
    (hInd : IndepFun Uof E μ) (hLaw : μ.map E = gaussianReal 0 s.toNNReal)
    (hMean : Integrable (fun z => f (Uof z) ^ 2) μ) :
    conditionalReferenceKL (μ.map (fun z => (Uof z, f (Uof z) + E z))) (gaussianReal 0 1) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log (1 / s) + s - 1) +
        (∫ z, f (Uof z) ^ 2 ∂μ) / 2) := by
  let ν := μ.map Uof
  let Z := gaussianReal 0 s.toNNReal
  let Q := gaussianReal 0 1
  let g : U × ℝ → ℝ := fun z => f z.1 + z.2
  let K := (Kernel.id ×ₖ Kernel.const U Z).map g
  have hg : Measurable g := (hf.comp measurable_fst).add measurable_snd
  letI : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hg
  have hPush : μ.map (fun z => (Uof z, f (Uof z) + E z)) =
      (ν.prod Z).map (fun z => (z.1, g z)) := by
    unfold ν Z
    rw [← hLaw, ← hInd.map_prod_eq_prod_map_map hU.aemeasurable hE.aemeasurable,
      Measure.map_map (measurable_fst.prodMk hg) (hU.prodMk hE)]
    rfl
  have hKernel : (ν.prod Z).map (fun z => (z.1, g z)) = ν ⊗ₘ K := by
    ext A hA
    have hMap := measurable_fst.prodMk hg
    rw [Measure.map_apply hMap hA, Measure.prod_apply (hMap hA), Measure.compProd_apply hA]
    apply lintegral_congr
    intro x
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hg (by fun_prop),
      Measure.map_apply (hg.comp (by fun_prop)) (measurable_prodMk_left hA)]
    rfl
  have hShift (x : U) : K x = gaussianReal (f x) s.toNNReal := by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hg (by fun_prop)]
    simpa only [Z, g, Function.comp_def, zero_add] using gaussianReal_map_const_add (μ := 0) (v := s.toNNReal) (f x)
  have hSq (x : U) :
      klDiv (K x) Q = ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log (1 / s) + s - 1) + f x ^ 2 / 2) := by
    change klDiv (K x) (gaussianReal 0 1) = _
    rw [hShift, cascade_gaussian_scalar_kl _ _ (Real.toNNReal_pos.mpr hs) zero_lt_one,
      Real.coe_toNNReal _ hs.le]
    simp only [NNReal.coe_one, sub_zero, div_one]
    congr 1
    ring
  have hNonneg : 0 ≤ (1 / 2 : ℝ) * (Real.log (1 / s) + s - 1) := by
    simpa only [div_one] using (CarbonCopyingDirtyPaper.gaussKLconst_nonneg hs zero_lt_one)
  have hνMean : Integrable (fun u => f u ^ 2) ν :=
    (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable hU.aemeasurable).mpr hMean
  have hInt := (integrable_const (μ := ν) ((1 / 2 : ℝ) * (Real.log (1 / s) + s - 1))).add
    (hνMean.div_const 2)
  rw [hPush, hKernel, conditionalReferenceKL, Measure.fst_compProd, ← Measure.compProd_const,
    klDiv_common_marginal_eq_lintegral]
  simp only [Kernel.const_apply]
  change (∫⁻ x, klDiv (K x) Q ∂ν) = _
  simp_rw [hSq]
  have hLIntegral := ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun x => add_nonneg hNonneg (div_nonneg (sq_nonneg (f x)) (by norm_num)))
  change ENNReal.ofReal (∫ x, (1 / 2 : ℝ) * (Real.log (1 / s) + s - 1) + f x ^ 2 / 2 ∂ν) =
    (∫⁻ x, ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log (1 / s) + s - 1) + f x ^ 2 / 2) ∂ν) at hLIntegral
  rw [← hLIntegral]
  congr 1
  rw [integral_add (integrable_const _) (hνMean.div_const 2), integral_const, probReal_univ,
    one_smul, integral_div, integral_map hU.aemeasurable (hf.pow_const 2).aestronglyMeasurable]

private theorem integral_centeredGaussian_sq {v : ℝ} (hv : 0 ≤ v) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v.toNNReal) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v.toNNReal)
  change ProbabilityTheory.variance (id : ℝ → ℝ) (gaussianReal 0 v.toNNReal) = _ at h
  rw [variance_eq_sub (IsGaussian.memLp_two_id (μ := gaussianReal 0 v.toNNReal))] at h
  change (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v.toNNReal) -
    (∫ x : ℝ, x ∂gaussianReal 0 v.toNNReal) ^ 2 = (v.toNNReal : ℝ) at h
  rwa [integral_id_gaussianReal, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
    Real.coe_toNNReal _ hv] at h

structure GaussianScalarRegression {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (μ : Measure Ω) (X : Ω → U) (Y : Ω → ℝ) where
  mean : U → ℝ
  noise : Ω → ℝ
  variance : ℝ
  variance_pos : 0 < variance
  measurable_mean : Measurable mean
  measurable_noise : Measurable noise
  independent_noise : IndepFun X noise μ
  noise_law : μ.map noise = gaussianReal 0 variance.toNNReal
  mean_memLp : MemLp (mean ∘ X) 2 μ
  observation : Y = mean ∘ X + noise

namespace GaussianScalarRegression

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → U} {Y : Ω → ℝ}

def reindex {V : Type*} [MeasurableSpace V] (r : GaussianScalarRegression μ X Y)
    (e : U ≃ᵐ V) : GaussianScalarRegression μ (e ∘ X) Y where
  mean := r.mean ∘ e.symm
  noise := r.noise
  variance := r.variance
  variance_pos := r.variance_pos
  measurable_mean := r.measurable_mean.comp e.symm.measurable
  measurable_noise := r.measurable_noise
  independent_noise := r.independent_noise.comp e.measurable measurable_id
  noise_law := r.noise_law
  mean_memLp := by
    simpa only [Function.comp_def, e.symm_apply_apply] using r.mean_memLp
  observation := by
    simpa only [Function.comp_def, e.symm_apply_apply] using r.observation

theorem reference (r : GaussianScalarRegression μ X Y) (hX : Measurable X) :
    conditionalReferenceKL (μ.map (fun z => (X z, Y z))) (gaussianReal 0 1) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log (1 / r.variance) + r.variance - 1) +
        (∫ z, r.mean (X z) ^ 2 ∂μ) / 2) := by
  have hEq (z : Ω) : Y z = r.mean (X z) + r.noise z := congrFun r.observation z
  simp only [hEq]
  exact scalar_regression_referenceKL μ r.variance_pos hX r.measurable_noise r.measurable_mean
    r.independent_noise r.noise_law r.mean_memLp.integrable_sq

theorem secondMoment (r : GaussianScalarRegression μ X Y) :
    (∫ z, Y z ^ 2 ∂μ) = (∫ z, r.mean (X z) ^ 2 ∂μ) + r.variance := by
  have hLaw : MeasurePreserving r.noise μ (gaussianReal 0 r.variance.toNNReal) :=
    ⟨r.measurable_noise, r.noise_law⟩
  have hMem := (IsGaussian.memLp_two_id (μ := gaussianReal 0 r.variance.toNNReal))
    |>.comp_measurePreserving hLaw
  have hZero : (∫ z, r.noise z ∂μ) = 0 := by
    calc
      (∫ z, r.noise z ∂μ) = ∫ x : ℝ, id x ∂(gaussianReal 0 r.variance.toNNReal) := by
        rw [← hLaw.map_eq]
        exact (integral_map hLaw.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := integral_id_gaussianReal
  have hVar : (∫ z, r.noise z ^ 2 ∂μ) = r.variance := by
    have hm : Measurable (fun x : ℝ => x ^ 2) := measurable_id.pow_const 2
    rw [← integral_map hLaw.aemeasurable hm.aestronglyMeasurable, hLaw.map_eq]
    exact integral_centeredGaussian_sq r.variance_pos.le
  have hInd : IndepFun (fun z => ((PUnit.unit : PUnit.{1}), r.mean (X z))) r.noise μ :=
    r.independent_noise.comp (measurable_const.prodMk r.measurable_mean) measurable_id
  have h := (integral_additive_predictionEnergy (measurable_const :
      Measurable (fun _ : Ω => (PUnit.unit : PUnit.{1}))) r.measurable_noise r.mean_memLp hMem hInd hZero).1
  change (∫ z, (r.mean (X z) + r.noise z) ^ 2 ∂μ) =
    (∫ z, r.mean (X z) ^ 2 ∂μ) + ∫ z, r.noise z ^ 2 ∂μ at h
  have hEq (z : Ω) : Y z = r.mean (X z) + r.noise z := congrFun r.observation z
  simpa only [hEq, hVar] using h

end GaussianScalarRegression

/-- The conditional mutual information is half the log ratio of residual
variances when the two independent Gaussian regressions use nested predictors. -/
theorem scalar_regression_conditionalInformation {Ω U V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U] [MeasurableSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → U} {W : Ω → V} {Y : Ω → ℝ}
    (hX : Measurable X) (hW : Measurable W) (hY : Measurable Y)
    (first : GaussianScalarRegression μ W Y)
    (second : GaussianScalarRegression μ (fun z => (W z, X z)) Y) :
    conditionalMutualInformation μ X Y W ≠ ⊤ ∧
      (conditionalMutualInformation μ X Y W).toReal =
        (1 / 2 : ℝ) * Real.log (first.variance / second.variance) := by
  let c₁ := (1 / 2 : ℝ) * (Real.log (1 / first.variance) + first.variance - 1) +
    (∫ z, first.mean (W z) ^ 2 ∂μ) / 2
  let c₂ := (1 / 2 : ℝ) * (Real.log (1 / second.variance) + second.variance - 1) +
    (∫ z, second.mean (W z, X z) ^ 2 ∂μ) / 2
  have hSum := conditionalMutualInformation_add_referenceKL μ X Y W hX hY hW (gaussianReal 0 1)
  change conditionalMutualInformation μ X Y W +
    conditionalReferenceKL (μ.map (fun z => (W z, Y z))) (gaussianReal 0 1) =
    conditionalReferenceKL (μ.map (fun z => ((W z, X z), Y z))) (gaussianReal 0 1) at hSum
  rw [first.reference hW, second.reference (hW.prodMk hX)] at hSum
  change conditionalMutualInformation μ X Y W + ENNReal.ofReal c₁ = ENNReal.ofReal c₂ at hSum
  have hFinite := (ENNReal.add_ne_top.mp (hSum.symm ▸ ENNReal.ofReal_ne_top)).1
  refine ⟨hFinite, ?_⟩
  have hPos (s : ℝ) (hs : 0 < s) :
      0 ≤ (1 / 2 : ℝ) * (Real.log (1 / s) + s - 1) := by
    simpa only [div_one] using (CarbonCopyingDirtyPaper.gaussKLconst_nonneg hs zero_lt_one)
  have hc₁ : 0 ≤ c₁ := add_nonneg (hPos _ first.variance_pos)
    (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num))
  have hc₂ : 0 ≤ c₂ := add_nonneg (hPos _ second.variance_pos)
    (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num))
  have hReal := congrArg ENNReal.toReal hSum
  rw [ENNReal.toReal_add hFinite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc₁,
    ENNReal.toReal_ofReal hc₂] at hReal
  have hFirst := first.secondMoment
  have hSecond := second.secondMoment
  have hLog (s : ℝ) : Real.log (1 / s) = -Real.log s := by
    rw [one_div, Real.log_inv]
  rw [Real.log_div first.variance_pos.ne' second.variance_pos.ne']
  dsimp only [c₁, c₂] at hReal
  rw [hLog first.variance, hLog second.variance] at hReal
  linarith

theorem scalar_regression_mutualInformation {Ω U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [StandardBorelSpace U] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → U} {Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {v : ℝ} (hv : 0 < v) (hYLaw : μ.map Y = gaussianReal 0 v.toNNReal)
    (r : GaussianScalarRegression μ X Y) :
    mutualInformation μ X Y ≠ ⊤ ∧
      (mutualInformation μ X Y).toReal = (1 / 2 : ℝ) * Real.log (v / r.variance) := by
  let P := μ.map (fun z => (X z, Y z))
  have hPF : P.fst = μ.map X := Measure.fst_map_prodMk₀ hX.aemeasurable hY.aemeasurable
  have hPS : P.snd = μ.map Y := Measure.snd_map_prodMk₀ hX.aemeasurable hY.aemeasurable
  have hSplit := jointMutualInformation_add_klDiv_output P (gaussianReal 0 1)
  change klDiv P (P.fst.prod P.snd) + klDiv P.snd (gaussianReal 0 1) =
    conditionalReferenceKL P (gaussianReal 0 1) at hSplit
  rw [hPF, hPS] at hSplit
  change mutualInformation μ X Y + klDiv (μ.map Y) (gaussianReal 0 1) =
    conditionalReferenceKL P (gaussianReal 0 1) at hSplit
  rw [show conditionalReferenceKL P (gaussianReal 0 1) = _ from r.reference hX, hYLaw] at hSplit
  have hKL : klDiv (gaussianReal 0 v.toNNReal) (gaussianReal 0 1) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log (1 / v) + v - 1)) := by
    rw [cascade_gaussian_scalar_kl _ _ (Real.toNNReal_pos.mpr hv) zero_lt_one,
      Real.coe_toNNReal _ hv.le]
    simp
  rw [hKL] at hSplit
  have hFin := (ENNReal.add_ne_top.mp (hSplit.symm ▸ ENNReal.ofReal_ne_top)).1
  refine ⟨hFin, ?_⟩
  have hPositive (s : ℝ) (hs : 0 < s) :
      0 ≤ (1 / 2 : ℝ) * (Real.log (1 / s) + s - 1) := by
    simpa only [div_one] using CarbonCopyingDirtyPaper.gaussKLconst_nonneg hs zero_lt_one
  have hCost := add_nonneg (hPositive _ r.variance_pos)
    (div_nonneg (integral_nonneg (μ := μ) fun z => sq_nonneg (r.mean (X z))) (by norm_num : 0 ≤ (2 : ℝ)))
  have hReal := congrArg ENNReal.toReal hSplit
  rw [ENNReal.toReal_add hFin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hPositive v hv),
    ENNReal.toReal_ofReal hCost] at hReal
  have hMoment : (∫ z, Y z ^ 2 ∂μ) = v := by
    have hSq : Measurable (fun x : ℝ => x ^ 2) := measurable_id.pow_const 2
    rw [← integral_map hY.aemeasurable hSq.aestronglyMeasurable, hYLaw]
    exact integral_centeredGaussian_sq hv.le
  rw [Real.log_div hv.ne' r.variance_pos.ne']
  have hLog (x : ℝ) : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  rw [hLog v, hLog r.variance] at hReal
  linarith [r.secondMoment]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
