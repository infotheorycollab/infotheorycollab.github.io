import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaMixture

/-! Uniform amplification along the all-minus path below overlap one half. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem minusBscOverlap_symm (x y : ℝ) : minusBscOverlap x y = minusBscOverlap y x := by
  unfold minusBscOverlap
  congr 1
  ring

private theorem minusBscOverlap_sq {x y : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : minusBscOverlap x y ^ 2 = x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2 := by
  unfold minusBscOverlap
  apply Real.sq_sqrt
  have hc : 0 ≤ 1 - y ^ 2 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  nlinarith only [mul_nonneg (sq_nonneg x) hc, sq_nonneg y]

private theorem minusBscOverlap_inner_le {x u y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    x * u * (1 - y ^ 2) + y ^ 2 ≤ minusBscOverlap x y * minusBscOverlap u y := by
  have hc : 0 ≤ 1 - y ^ 2 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  have hl : 0 ≤ x * u * (1 - y ^ 2) + y ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg hx.1 hu.1) hc) (sq_nonneg y)
  have hr : 0 ≤ minusBscOverlap x y * minusBscOverlap u y := by unfold minusBscOverlap; positivity
  apply (sq_le_sq₀ hl hr).mp
  rw [mul_pow, minusBscOverlap_sq hx hy, minusBscOverlap_sq hu hy]
  have hDiff : (x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2) * (u ^ 2 + y ^ 2 - u ^ 2 * y ^ 2) -
      (x * u * (1 - y ^ 2) + y ^ 2) ^ 2 = y ^ 2 * (1 - y ^ 2) * (x - u) ^ 2 := by ring
  nlinarith only [hDiff, mul_nonneg (mul_nonneg (sq_nonneg y) hc) (sq_nonneg (x - u))]

private theorem minusBscOverlap_integrable_fixed (μ : ProbabilityMeasure OverlapLabel) (y : OverlapLabel) :
    Integrable (fun x : OverlapLabel => minusBscOverlap x y) μ.toMeasure := by
  have hm : Measurable (fun x : OverlapLabel => minusOverlapLabel (x,y)) :=
    minusOverlapLabel_measurable.comp (measurable_id.prodMk measurable_const)
  exact integrable_overlap _ hm

private theorem minusBscOverlap_average_lower (μ : ProbabilityMeasure OverlapLabel) (y : OverlapLabel) :
    minusBscOverlap (mixtureOverlap μ) y ≤ ∫ x : OverlapLabel, minusBscOverlap x y ∂μ.toMeasure := by
  let u := mixtureOverlap μ
  let Q := minusBscOverlap u y
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨mixtureOverlap_nonneg μ, mixtureOverlap_le_one μ⟩
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  change Q ≤ _
  have hIntegrable := minusBscOverlap_integrable_fixed μ y
  rcases hQ.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact integral_nonneg fun _ => Real.sqrt_nonneg _
  · have hCoeff : Integrable (fun x : OverlapLabel => x.val * (u * (1 - y.val ^ 2))) μ.toMeasure :=
      (integrable_overlap id (μ := μ.toMeasure) measurable_id).mul_const _
    have hRight : Integrable (fun x : OverlapLabel => minusBscOverlap x y * Q) μ.toMeasure :=
      hIntegrable.mul_const _
    have hi := integral_mono (hCoeff.add (integrable_const (y.val ^ 2))) hRight
      (fun x => by simpa only [Pi.add_apply, mul_assoc] using minusBscOverlap_inner_le x.property hu y.property)
    simp only [Pi.add_apply] at hi
    rw [integral_add hCoeff (integrable_const _), integral_mul_const, integral_mul_const,
      integral_const, probReal_univ, one_smul] at hi
    apply le_of_mul_le_mul_right _ hpos
    calc
      Q * Q = u * (u * (1 - y.val ^ 2)) + y.val ^ 2 := by
        change minusBscOverlap u y * minusBscOverlap u y = _
        rw [← pow_two, minusBscOverlap_sq hu y.property]
        ring
      _ ≤ _ := hi

/-- The lower endpoint of the BMS minus transform is the BSC transform at
    the same two average overlaps. -/
theorem mixtureOverlap_minus_bsc_lower (μ : ProbabilityMeasure OverlapLabel) :
    minusBscOverlap (mixtureOverlap μ) (mixtureOverlap μ) ≤ mixtureOverlap (minusOverlapMixture μ) := by
  let u : OverlapLabel := ⟨mixtureOverlap μ, mixtureOverlap_nonneg μ, mixtureOverlap_le_one μ⟩
  have hFixed : Integrable (fun y : OverlapLabel => minusBscOverlap u y) μ.toMeasure := by
    exact (minusBscOverlap_integrable_fixed μ u).congr
      (Filter.Eventually.of_forall fun y => minusBscOverlap_symm y u)
  have hPair : Integrable (fun x : OverlapLabel × OverlapLabel => minusBscOverlap x.1 x.2)
      (μ.toMeasure.prod μ.toMeasure) :=
    integrable_overlap minusOverlapLabel minusOverlapLabel_measurable
  rw [mixtureOverlap_minus_integral, integral_prod_symm _ hPair]
  calc
    _ ≤ ∫ y : OverlapLabel, minusBscOverlap y u ∂μ.toMeasure := minusBscOverlap_average_lower μ u
    _ = ∫ y : OverlapLabel, minusBscOverlap u y ∂μ.toMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => minusBscOverlap_symm y u)
    _ ≤ _ := integral_mono hFixed hPair.integral_prod_right (fun y => minusBscOverlap_average_lower μ y)

/-- Below one half, the minus branch grows the overlap by a fixed factor. -/
theorem mixtureOverlap_minus_amplifies (μ : ProbabilityMeasure OverlapLabel)
    (h : mixtureOverlap μ ≤ 1 / 2) :
    (5 / 4 : ℝ) * mixtureOverlap μ ≤ mixtureOverlap (minusOverlapMixture μ) := by
  let z := mixtureOverlap μ
  have hz₀ : 0 ≤ z := mixtureOverlap_nonneg μ
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz₀, mixtureOverlap_le_one μ⟩
  refine le_trans ?_ (mixtureOverlap_minus_bsc_lower μ)
  change (5 / 4 : ℝ) * z ≤ minusBscOverlap z z
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  change ((5 / 4 : ℝ) * z) ^ 2 ≤ minusBscOverlap z z ^ 2
  rw [minusBscOverlap_sq hz hz]
  have hsmall : z ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg hz₀ (sub_nonneg.mpr h)]
  nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hsmall)]

/-- If an all-minus leaf still lies below one half, every ancestor was in
    the uniform amplification region. -/
theorem mixtureOverlap_allMinus_growth (μ : ProbabilityMeasure OverlapLabel) (t : ℕ)
    (ht : mixtureOverlap (minusOverlapMixture^[t] μ) ≤ 1 / 2) :
    (5 / 4 : ℝ) ^ t * mixtureOverlap μ ≤ mixtureOverlap (minusOverlapMixture^[t] μ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at ht ⊢
    have hPast := (mixtureOverlap_le_minus (minusOverlapMixture^[t] μ)).trans ht
    calc
      _ = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ t * mixtureOverlap μ) := by rw [pow_succ]; ring
      _ ≤ (5 / 4 : ℝ) * mixtureOverlap (minusOverlapMixture^[t] μ) :=
        mul_le_mul_of_nonneg_left (ih hPast) (by norm_num)
      _ ≤ _ := mixtureOverlap_minus_amplifies _ hPast

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
