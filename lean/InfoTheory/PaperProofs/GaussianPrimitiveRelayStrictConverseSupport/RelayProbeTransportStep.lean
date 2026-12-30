import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeProjection
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.TransportIMMSE
import Mathlib.MeasureTheory.Function.L2Space

/-! Correlation control for one transport step after subtracting the posterior mean. -/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The integral Cauchy–Schwarz bound for the manuscript's Euclidean dot product. -/
theorem abs_integral_dot_le_sqrt_sqErrors {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {X Y : Ω → V n} (hX : Measurable X) (hY : Measurable Y)
    (iX : Integrable (fun p => nsq (X p)) μ) (iY : Integrable (fun p => nsq (Y p)) μ) :
    |∫ p, dot (X p) (Y p) ∂μ| ≤
      Real.sqrt (∫ p, nsq (X p) ∂μ) * Real.sqrt (∫ p, nsq (Y p) ∂μ) := by
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hNorm (x : V n) : ‖enc x‖ ^ 2 = nsq x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hInner (x y : V n) : ⟪enc x, enc y⟫_ℝ = dot x y := by
    simp [enc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dot, mul_comm]
  have hXLp : MemLp (enc ∘ X) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp hX).aestronglyMeasurable).2
    simpa only [Function.comp_apply, hNorm] using iX
  have hYLp : MemLp (enc ∘ Y) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp hY).aestronglyMeasurable).2
    simpa only [Function.comp_apply, hNorm] using iY
  let X₂ := hXLp.toLp (enc ∘ X)
  let Y₂ := hYLp.toLp (enc ∘ Y)
  have hDot : (∫ p, dot (X p) (Y p) ∂μ) = ⟪X₂, Y₂⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hXLp.coeFn_toLp, hYLp.coeFn_toLp] with p hpX hpY
    rw [hpX, hpY]
    exact (hInner (X p) (Y p)).symm
  have hXsq : (∫ p, nsq (X p) ∂μ) = ‖X₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hXLp.coeFn_toLp] with p hp
    rw [hp, real_inner_self_eq_norm_sq]
    exact (hNorm (X p)).symm
  have hYsq : (∫ p, nsq (Y p) ∂μ) = ‖Y₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hYLp.coeFn_toLp] with p hp
    rw [hp, real_inner_self_eq_norm_sq]
    exact (hNorm (Y p)).symm
  rw [hDot, hXsq, hYsq, Real.sqrt_sq (norm_nonneg X₂), Real.sqrt_sq (norm_nonneg Y₂)]
  exact abs_real_inner_le_norm X₂ Y₂

/-- Conditional expectation preserves correlations with square-integrable observables
of the conditioning state. -/
theorem integral_dot_conditionalMean_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
    {n : ℕ} {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {Z C A : Ω → V n} (hZ : @Measurable Ω (V n) mΩ _ Z) (hA : @Measurable Ω (V n) m _ A)
    (iZ : Integrable (fun p => nsq (Z p)) μ) (iA : Integrable (fun p => nsq (A p)) μ)
    (hC : (WithLp.toLp 2 ∘ C : Ω → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
      μ[WithLp.toLp 2 ∘ Z | m]) :
    (∫ p, dot (C p) (A p) ∂μ) = ∫ p, dot (Z p) (A p) ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  let _ : Fact (m ≤ mΩ) := ⟨hm⟩
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hNorm (x : V n) : ‖enc x‖ ^ 2 = nsq x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hInner (x y : V n) : ⟪enc x, enc y⟫_ℝ = dot x y := by
    simp [enc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dot, mul_comm]
  have hZLp : MemLp (enc ∘ Z) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp hZ).aestronglyMeasurable).2
    simpa only [Function.comp_apply, hNorm] using iZ
  have hAS : StronglyMeasurable[m] (enc ∘ A) := (hEnc.comp hA).stronglyMeasurable
  have hALp : MemLp (enc ∘ A) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hAS.mono hm).aestronglyMeasurable).2
    simpa only [Function.comp_apply, hNorm] using iA
  let Z₂ := hZLp.toLp (enc ∘ Z)
  let A₂ := hALp.toLp (enc ∘ A)
  let C₂ := (condExpL2 (EuclideanSpace ℝ (Fin n)) ℝ (μ := μ) hm Z₂ :
    Lp (EuclideanSpace ℝ (Fin n)) 2 μ)
  have hC₂ : C₂ =ᵐ[μ] enc ∘ C := (hZLp.condExpL2_ae_eq_condExp hm).trans hC.symm
  have hA₂ : AEStronglyMeasurable[m] (A₂ : Ω → EuclideanSpace ℝ (Fin n)) μ :=
    hAS.aestronglyMeasurable.congr hALp.coeFn_toLp.symm
  calc
    _ = ⟪C₂, A₂⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hC₂, hALp.coeFn_toLp] with p hpC hpA
      rw [hpC, hpA]
      exact (hInner (C p) (A p)).symm
    _ = ⟪Z₂, A₂⟫_ℝ := inner_condExpL2_eq_inner_fun hm Z₂ A₂ hA₂
    _ = _ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hZLp.coeFn_toLp, hALp.coeFn_toLp] with p hpZ hpA
      rw [hpZ, hpA]
      exact hInner (Z p) (A p)

/-- The reduction in squared-error risk equals the squared change of the mean
when the later conditioning state determines the earlier estimator. -/
theorem relayProbeTransport_risk_difference {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {m : MeasurableSpace Ω} {n : ℕ} {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {Z prev curr : Ω → V n}
    (hZ : @Measurable Ω (V n) mΩ _ Z) (hCurr : @Measurable Ω (V n) m _ curr)
    (hPrev : @Measurable Ω (V n) m _ prev)
    (hMean : (WithLp.toLp 2 ∘ curr : Ω → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
      μ[WithLp.toLp 2 ∘ Z | m])
    (iZ : Integrable (fun p => nsq (Z p)) μ)
    (iCurr : Integrable (fun p => nsq (curr p)) μ)
    (iResidual : Integrable (fun p => nsq (Z p - curr p)) μ)
    (iStep : Integrable (fun p => nsq (curr p - prev p)) μ) :
    (∫ p, nsq (Z p - prev p) ∂μ) =
      (∫ p, nsq (Z p - curr p) ∂μ) + ∫ p, nsq (curr p - prev p) ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  let D (p : Ω) := curr p - prev p
  have hD : @Measurable Ω (V n) m _ D := hCurr.sub hPrev
  have hDM : @Measurable Ω (V n) mΩ _ D := hD.mono hm le_rfl
  have hCurrM : @Measurable Ω (V n) mΩ _ curr := hCurr.mono hm le_rfl
  have hCross := integral_dot_conditionalMean_eq (mΩ := mΩ) hm hZ hD iZ iStep hMean
  have iZD : Integrable (fun p => dot (Z p) (D p)) μ :=
    ((iZ.add iStep).div_const 2).mono'
      (measurable_dot.comp (hZ.prodMk hDM)).aestronglyMeasurable
      (ae_of_all _ fun p => abs_dot_le (Z p) (D p))
  have iCurD : Integrable (fun p => dot (curr p) (D p)) μ :=
    ((iCurr.add iStep).div_const 2).mono'
      (measurable_dot.comp (hCurrM.prodMk hDM)).aestronglyMeasurable
      (ae_of_all _ fun p => abs_dot_le (curr p) (D p))
  have hDiff (p : Ω) : dot (Z p - curr p) (D p) = dot (Z p) (D p) - dot (curr p) (D p) := by
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have iCross : Integrable (fun p => dot (Z p - curr p) (D p)) μ := by
    simp_rw [hDiff]
    exact iZD.sub iCurD
  have hZero : (∫ p, dot (Z p - curr p) (D p) ∂μ) = 0 := by
    simp_rw [hDiff]
    rw [integral_sub iZD iCurD, hCross, sub_self]
  have hExpand (p : Ω) : nsq (Z p - prev p) =
      nsq (Z p - curr p) + 2 * dot (Z p - curr p) (D p) + nsq (D p) := by
    rw [← nsq_add, show Z p - curr p + D p = Z p - prev p by dsimp [D]; abel]
  let A (p : Ω) := nsq (Z p - curr p)
  let B (p : Ω) := 2 * dot (Z p - curr p) (D p)
  let C (p : Ω) := nsq (D p)
  have iA : Integrable A μ := iResidual
  have iB : Integrable B μ := iCross.const_mul 2
  have iC : Integrable C μ := iStep
  calc
    _ = ∫ p, ((A + B) + C) p ∂μ := integral_congr_ae (ae_of_all _ hExpand)
    _ = _ := by
      rw [integral_add' (iA.add iB) iC, integral_add' iA iB]
      change (∫ p, nsq (Z p - curr p) ∂μ) + (∫ p, 2 * dot (Z p - curr p) (D p) ∂μ) +
        (∫ p, nsq (curr p - prev p) ∂μ) = _
      rw [integral_const_mul, hZero, mul_zero, add_zero]

/-- A Gaussian draw sampled from the state alone has the same correlation with a
conditionally independent input as with that input's conditional mean. -/
theorem integral_dot_state_mean_of_product {F : Type*} [MeasurableSpace F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ χ : Kernel F (V n))
    [IsMarkovKernel κ] [IsMarkovKernel χ] (m : F → V n)
    (hCoord : ∀ᵐ f ∂ρ, ∀ i : Fin n, Integrable (fun z : V n => z i) (κ f))
    (hMean : ∀ᵐ f ∂ρ, ∀ i : Fin n, (∫ z : V n, z i ∂(κ f)) = m f i)
    (hInt : Integrable (fun p : F × V n × V n => dot p.2.1 p.2.2) (ρ ⊗ₘ (κ ×ₖ χ)))
    (hMeanInt : Integrable (fun p : F × V n => dot (m p.1) p.2) (ρ ⊗ₘ χ)) :
    (∫ p : F × V n × V n, dot p.2.1 p.2.2 ∂(ρ ⊗ₘ (κ ×ₖ χ))) =
      ∫ p : F × V n, dot (m p.1) p.2 ∂(ρ ⊗ₘ χ) := by
  have hg : Measurable (fun p : F × V n × V n => dot p.2.1 p.2.2) :=
    measurable_dot.comp measurable_snd
  have hDot := (Measure.integrable_compProd_iff hg.aestronglyMeasurable).1 hInt |>.1
  rw [Measure.integral_compProd hInt, Measure.integral_compProd hMeanInt]
  refine integral_congr_ae ?_
  filter_upwards [hDot, hCoord, hMean] with f hf hI hM
  rw [Kernel.prod_apply] at hf ⊢
  rw [integral_prod_symm _ hf]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  change (∫ z, dot z g ∂(κ f)) = dot (m f) g
  unfold dot
  rw [integral_finset_sum' Finset.univ (fun i _ => (hI i).mul_const (g i))]
  simp_rw [integral_mul_const, hM]

/-- A step's correlation with its coupled Gaussian follows from the posterior
projection identities and the normalized transport cost. -/
theorem relayProbeTransport_step_correlation {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {Δ mPrev mCurr : ℝ} (hΔ : 0 < Δ) (hm : mCurr ≤ mPrev)
    {Z D A G : Ω → V n} (hD : Measurable D) (hA : Measurable A) (hG : Measurable G)
    (iD : Integrable (fun p => nsq (D p)) μ)
    (iE : Integrable (fun p => nsq (A p - G p)) μ)
    (iDA : Integrable (fun p => dot (D p) (A p)) μ)
    (hOrtho : (∫ p, dot (Z p) (G p) ∂μ) = ∫ p, dot (D p) (G p) ∂μ)
    (hTarget : (1 / (n : ℝ)) * (∫ p, dot (D p) (A p) ∂μ) = Real.sqrt Δ * mPrev)
    (hDiff : (1 / (n : ℝ)) * (∫ p, nsq (D p) ∂μ) = mPrev - mCurr)
    (hCost : (1 / (n : ℝ)) * (∫ p, nsq (A p - G p) ∂μ) ≤ Δ * (mPrev - mCurr)) :
    Real.sqrt Δ * mCurr ≤ (1 / (n : ℝ)) * (∫ p, dot (Z p) (G p) ∂μ) := by
  let r : ℝ := n
  have hr : 0 < r := Nat.cast_pos.mpr hn
  have hScale (x : ℝ) : r * ((1 / r) * x) = x := by field_simp [hr.ne']
  have hR : ∫ p, nsq (D p) ∂μ = r * (mPrev - mCurr) := by
    have h := congrArg (r * ·) hDiff
    exact (hScale _).symm.trans h
  have hC : ∫ p, nsq (A p - G p) ∂μ ≤ r * (Δ * (mPrev - mCurr)) := by
    have h := mul_le_mul_of_nonneg_left hCost hr.le
    exact (hScale _).ge.trans h
  have hCS0 := abs_integral_dot_le_sqrt_sqErrors hD (hA.sub hG) iD iE
  have hIntE : Integrable (fun p => dot (D p) (A p - G p)) μ :=
    ((iD.add iE).div_const 2).mono'
      (measurable_dot.comp (hD.prodMk (hA.sub hG))).aestronglyMeasurable
      (ae_of_all _ fun p => abs_dot_le (D p) (A p - G p))
  have hSplit : (∫ p, dot (D p) (G p) ∂μ) =
      (∫ p, dot (D p) (A p) ∂μ) - ∫ p, dot (D p) (A p - G p) ∂μ := by
    rw [← integral_sub iDA hIntE]
    exact integral_congr_ae (ae_of_all _ fun p => by
      change dot (D p) (G p) = dot (D p) (A p) - dot (D p) (A p - G p)
      rw [sub_eq_add_neg (A p) (G p), dot_add_right, dot_neg_right]
      ring)
  have hCS : (1 / r) * (∫ p, dot (D p) (A p - G p) ∂μ) ≤
      Real.sqrt (mPrev - mCurr) * Real.sqrt (Δ * (mPrev - mCurr)) := by
    have hBound := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hCS0)
      (one_div_nonneg.mpr hr.le)
    refine hBound.trans ?_
    rw [hR]
    have hSqrt := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC) (Real.sqrt_nonneg (r * (mPrev - mCurr))))
      (one_div_nonneg.mpr hr.le)
    refine hSqrt.trans_eq ?_
    rw [Real.sqrt_mul hr.le, Real.sqrt_mul hr.le]
    have hRsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
    calc
      _ = (1 / r) * (Real.sqrt r * Real.sqrt r) *
          (Real.sqrt (mPrev - mCurr) * Real.sqrt (Δ * (mPrev - mCurr))) := by ring
      _ = _ := by rw [hRsq, one_div_mul_cancel hr.ne', one_mul]
  rw [hOrtho, hSplit, mul_sub, hTarget]
  rw [← lemma_4_step_algebra hΔ hm]
  exact sub_le_sub_left hCS _

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
