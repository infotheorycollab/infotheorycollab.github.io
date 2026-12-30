import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-! One-dimensional Gaussian integration by parts for the covariance path. -/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

private theorem hasDerivAt_standardGaussianPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  unfold gaussianPDFReal
  have hSquare : HasDerivAt (fun t : ℝ => (t - 0) ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hInner : HasDerivAt (fun t : ℝ => -(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    convert hSquare.neg.div_const (2 * ((1 : NNReal) : ℝ)) using 1
    simp only [NNReal.coe_one, mul_one]
    ring
  convert hInner.exp.const_mul ((Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹) using 1
  ring

/-- Stein's integration-by-parts identity for a differentiable test function
with integrable terms and vanishing Gaussian boundary values. -/
theorem standardGaussian_integral_deriv_eq_mul (f f' : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (hDerivative : Integrable f' (gaussianReal 0 1))
    (hMoment : Integrable (fun x => x * f x) (gaussianReal 0 1))
    (hBot : Tendsto (fun x => f x * gaussianPDFReal 0 1 x) atBot (𝓝 0))
    (hTop : Tendsto (fun x => f x * gaussianPDFReal 0 1 x) atTop (𝓝 0)) :
    (∫ x, f' x ∂gaussianReal 0 1) = ∫ x, x * f x ∂gaussianReal 0 1 := by
  have hDensityFinite : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hWeighted (g : ℝ → ℝ) (hg : Integrable g (gaussianReal 0 1)) :
      Integrable (fun x => gaussianPDFReal 0 1 x * g x) volume := by
    have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 1) hDensityFinite).mp
      (by rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]; exact hg)
    simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), smul_eq_mul, mul_comm] using h
  let F (x : ℝ) := f x * gaussianPDFReal 0 1 x
  let F' (x : ℝ) := gaussianPDFReal 0 1 x * f' x - gaussianPDFReal 0 1 x * (x * f x)
  have hF (x : ℝ) : HasDerivAt F (F' x) x := by
    convert (hd x).mul (hasDerivAt_standardGaussianPDF x) using 1
    dsimp [F']
    ring
  have hInt : Integrable F' volume := (hWeighted f' hDerivative).sub (hWeighted _ hMoment)
  have hZero : (∫ x, F' x) = 0 := by
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hF hInt hBot hTop
  rw [show (∫ x, F' x) =
      (∫ x, f' x ∂gaussianReal 0 1) - (∫ x, x * f x ∂gaussianReal 0 1) by
    unfold F'
    rw [integral_sub (hWeighted f' hDerivative) (hWeighted _ hMoment)]
    simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]] at hZero
  exact sub_eq_zero.mp hZero


private theorem integrable_exp_abs_standardGaussian (K : ℝ) :
    Integrable (fun x : ℝ => Real.exp (K * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal K).add (integrable_exp_mul_gaussianReal (-K))).mono
    (by fun_prop) (Filter.Eventually.of_forall ?_)
  intro x
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, show K * -x = (-K) * x by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Exponential growth bounds for a function and its derivative suffice for
integration by parts against the standard Gaussian. -/
theorem standardGaussian_integrationByParts_of_exp_bound (f f' : ℝ → ℝ) {C K : ℝ}
    (hC : 0 ≤ C) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hValue : ∀ x, |f x| ≤ C * Real.exp (K * |x|))
    (hDerivative : ∀ x, |f' x| ≤ C * Real.exp (K * |x|)) :
    (∫ x, f' x ∂gaussianReal 0 1) = ∫ x, x * f x ∂gaussianReal 0 1 := by
  have hf : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).measurable
  have hf' : Measurable f' := by
    rw [show f' = deriv f from funext fun x => (hd x).deriv.symm]
    exact measurable_deriv f
  have hIntegrable (g : ℝ → ℝ) (B : ℝ) (hg : Measurable g)
      (hBound : ∀ x, |g x| ≤ C * Real.exp (B * |x|)) : Integrable g (gaussianReal 0 1) := by
    refine ((integrable_exp_abs_standardGaussian B).const_mul C).mono
      hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)] using hBound x
  have hMoment (x : ℝ) : |x * f x| ≤ C * Real.exp ((K + 1) * |x|) := by
    have hOne : |x| ≤ Real.exp |x| :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |x|)
    rw [abs_mul]
    calc
      |x| * |f x| ≤ Real.exp |x| * (C * Real.exp (K * |x|)) :=
        mul_le_mul hOne (hValue x) (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring
  have hBoundary {l : Filter ℝ} (hAbs : Tendsto (fun x : ℝ => |x|) l atTop) :
      Tendsto (fun x => f x * gaussianPDFReal 0 1 x) l (𝓝 0) := by
    let scale := (Real.sqrt (2 * Real.pi))⁻¹
    have hSquare : Tendsto (fun x : ℝ => (1 / 4) * |x| ^ 2) l atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hAbs)
    have hEnvelope : Tendsto (fun x => C * scale * Real.exp (-((1 / 4) * |x| ^ 2))) l (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hSquare).const_mul (C * scale)
    refine squeeze_zero_norm' ?_ hEnvelope
    filter_upwards [hAbs.eventually (eventually_ge_atTop (4 * K))] with x hx
    have hExponent : K * |x| + -(x ^ 2) / 2 ≤ -((1 / 4) * |x| ^ 2) := by
      nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx), sq_abs x]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
    calc
      |f x| * gaussianPDFReal 0 1 x ≤ (C * Real.exp (K * |x|)) * gaussianPDFReal 0 1 x :=
        mul_le_mul_of_nonneg_right (hValue x) (gaussianPDFReal_nonneg 0 1 _)
      _ = C * scale * (Real.exp (K * |x|) * Real.exp (-(x ^ 2) / 2)) := by
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, scale]
        ring
      _ ≤ _ := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by positivity)
  exact standardGaussian_integral_deriv_eq_mul f f' hd
    (hIntegrable f' K hf' hDerivative) (hIntegrable _ (K + 1) (measurable_id.mul hf) hMoment)
    (hBoundary tendsto_abs_atBot_atTop) (hBoundary tendsto_abs_atTop_atTop)


/-- Exponential bounds in the sum of absolute coordinates are integrable under
the reference AWGN law. -/
theorem integrable_awgnRefLaw_exp_sum_abs (n : ℕ) (K : ℝ) :
    Integrable (fun z : Fin n → ℝ => Real.exp (K * ∑ j, |z j|)) (awgnRefLaw n 1) := by
  have hProduct : Integrable (fun z : Fin n → ℝ => ∏ i, Real.exp (K * |z i|))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
    Integrable.fintype_prod (ι := Fin n) (E := ℝ)
      (f := fun _ x => Real.exp (K * |x|)) (μ := fun _ => gaussianReal 0 1)
      (fun _ => integrable_exp_abs_standardGaussian K)
  have hEq (z : Fin n → ℝ) : Real.exp (K * ∑ j, |z j|) =
      ∏ i, Real.exp (K * |z i|) := by rw [Finset.mul_sum, Real.exp_sum]
  simpa only [awgnRefLaw, Real.toNNReal_one, hEq] using hProduct

theorem integrable_awgnRefLaw_of_exp_bound {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) {C K : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z, |f z| ≤ C * Real.exp (K * ∑ j, |z j|)) :
    Integrable f (awgnRefLaw n 1) := by
  refine ((integrable_awgnRefLaw_exp_sum_abs n K).const_mul C).mono
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)] using hBound z

/-- Integration by parts in a single coordinate of the Gaussian product law. -/
theorem awgnRefLaw_coordinate_integrationByParts {n : ℕ} (i : Fin (n + 1))
    (f f' : (Fin (n + 1) → ℝ) → ℝ)
    (hd : ∀ z : Fin n → ℝ, ∀ s : ℝ,
      HasDerivAt (fun t => f (i.insertNth t z)) (f' (i.insertNth s z)) s)
    (hDerivative : Integrable f' (awgnRefLaw (n + 1) 1))
    (hMoment : Integrable (fun z => z i * f z) (awgnRefLaw (n + 1) 1))
    (hGrowth : ∀ z : Fin n → ℝ, ∃ C K : ℝ, 0 ≤ C ∧
      (∀ s, |f (i.insertNth s z)| ≤ C * Real.exp (K * |s|)) ∧
      (∀ s, |f' (i.insertNth s z)| ≤ C * Real.exp (K * |s|))) :
    (∫ z, f' z ∂awgnRefLaw (n + 1) 1) = ∫ z, z i * f z ∂awgnRefLaw (n + 1) 1 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e (awgnRefLaw (n + 1) 1)
      ((gaussianReal 0 1).prod (awgnRefLaw n 1)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) i
  have hInsert (p : ℝ × (Fin n → ℝ)) : e.symm p = i.insertNth p.1 p.2 := rfl
  have hLeft := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hDerivative
  have hRight := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hMoment
  simp only [Function.comp_def] at hLeft hRight
  rw [← he.symm.integral_comp' (g := f'), ← he.symm.integral_comp' (g := fun z => z i * f z),
    integral_prod_symm _ hLeft, integral_prod_symm _ hRight]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨C, K, hC, hValue, hDeriv⟩ := hGrowth z
  simpa only [Function.comp_apply, hInsert, Fin.insertNth_apply_same] using
    standardGaussian_integrationByParts_of_exp_bound (fun s => f (i.insertNth s z))
      (fun s => f' (i.insertNth s z)) hC (hd z) hValue hDeriv

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
