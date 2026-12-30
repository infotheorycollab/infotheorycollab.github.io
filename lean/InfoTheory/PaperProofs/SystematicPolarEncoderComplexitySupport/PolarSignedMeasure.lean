import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarLikelihoodLaws

/-! The aligned normalized observation law on a BMS mixture and its product law. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private noncomputable def bscPositiveWeight (x : OverlapLabel) : I :=
  ⟨1 - crossover x, by
    have hx := crossover_mem_half x
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩

private theorem measurable_overlapBias : Measurable overlapBias := by unfold overlapBias; fun_prop

private theorem measurable_bscPositiveWeight : Measurable bscPositiveWeight :=
  (measurable_const.sub crossover_continuous.measurable).subtype_mk

private noncomputable def bscSignKernel : Kernel OverlapLabel ℝ where
  toFun x := bernoulliMeasure (overlapBias x) (-overlapBias x) (bscPositiveWeight x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    classical
    simp only [bernoulliMeasure_apply _ hs]
    have hpos := measurable_overlapBias hs
    have hneg := measurable_overlapBias.neg hs
    have hw : Measurable (fun x => (unitInterval.toNNReal (bscPositiveWeight x) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp
        (unitInterval.toNNReal_continuous.measurable.comp measurable_bscPositiveWeight)
    have hw' : Measurable (fun x => (unitInterval.toNNReal (σ (bscPositiveWeight x)) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp
        (unitInterval.toNNReal_continuous.measurable.comp
          (unitInterval.continuous_symm.measurable.comp measurable_bscPositiveWeight))
    exact Measurable.ite hpos (Measurable.ite hneg measurable_const hw)
      (Measurable.ite hneg hw' measurable_const)

private instance : IsMarkovKernel bscSignKernel := by
  refine ⟨fun x => ?_⟩
  change IsProbabilityMeasure (bernoulliMeasure (overlapBias x) (-overlapBias x) (bscPositiveWeight x))
  infer_instance

/-- Conditional aligned normalized observation law of a BMS channel. The law is
the same for either transmitted bit by BSC symmetry. -/
noncomputable def signedBscMeasure (μ : ProbabilityMeasure OverlapLabel) : ProbabilityMeasure ℝ :=
  ⟨(bscSignKernel ∘ₖ Kernel.const Unit μ.toMeasure) (), inferInstance⟩

theorem integral_signedBscMeasure (μ : ProbabilityMeasure OverlapLabel) (f : ℝ → ℝ)
    (hf : Integrable f (signedBscMeasure μ).toMeasure) :
    (∫ d, f d ∂(signedBscMeasure μ).toMeasure) = ∫ x, bscSignMean x f ∂μ.toMeasure := by
  change (∫ d, f d ∂(bscSignKernel ∘ₖ Kernel.const Unit μ.toMeasure) ()) = _
  rw [Kernel.integral_comp hf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (∫ d, f d ∂bernoulliMeasure (overlapBias x) (-overlapBias x) (bscPositiveWeight x)) = _
  rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
  simp [bscSignMean, bscPositiveWeight]

private theorem labelPairMean_measurable {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun x : OverlapLabel × OverlapLabel =>
      bscSignMean x.1 (fun a => bscSignMean x.2 (fun b => g (a, b)))) := by
  let a := fun x : OverlapLabel × OverlapLabel => overlapBias x.1
  let b := fun x : OverlapLabel × OverlapLabel => overlapBias x.2
  let p := fun x : OverlapLabel × OverlapLabel => crossover x.1
  let q := fun x : OverlapLabel × OverlapLabel => crossover x.2
  have ha : Measurable a := measurable_overlapBias.comp measurable_fst
  have hb : Measurable b := measurable_overlapBias.comp measurable_snd
  have hp : Measurable p := crossover_continuous.measurable.comp measurable_fst
  have hq : Measurable q := crossover_continuous.measurable.comp measurable_snd
  have hp' : Measurable (fun x => 1 - p x) := measurable_const.sub hp
  have hq' : Measurable (fun x => 1 - q x) := measurable_const.sub hq
  exact (hp'.mul ((hq'.mul (hg.comp (ha.prodMk hb))).add (hq.mul (hg.comp (ha.prodMk hb.neg))))).add
    (hp.mul ((hq'.mul (hg.comp (ha.neg.prodMk hb))).add (hq.mul (hg.comp (ha.neg.prodMk hb.neg)))))

/-- Independent BMS observations may be averaged over their signs and then over
their two independent BSC labels. -/
theorem integral_signedBscMeasure_prod (μ : ProbabilityMeasure OverlapLabel) {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ pair, |g pair| ≤ C) :
    (∫ pair, g pair ∂((signedBscMeasure μ).toMeasure.prod (signedBscMeasure μ).toMeasure)) =
      ∫ x : OverlapLabel × OverlapLabel,
        bscSignMean x.1 (fun a => bscSignMean x.2 (fun b => g (a, b))) ∂(μ.toMeasure.prod μ.toMeasure) := by
  let ν := (signedBscMeasure μ).toMeasure
  have hn (a : ℝ) : Measurable (fun b => g (a, b)) := hg.comp (measurable_const.prodMk measurable_id)
  have hprod : Integrable g (ν.prod ν) :=
    Integrable.of_bound hg.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun pair => by simpa [Real.norm_eq_abs] using hC pair)
  have hinner (a : ℝ) : Integrable (fun b => g (a, b)) ν :=
    Integrable.of_bound (hn a).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun b => by simpa [Real.norm_eq_abs] using hC (a, b))
  have hlabel : Integrable (fun x : OverlapLabel × OverlapLabel =>
      bscSignMean x.1 (fun a => bscSignMean x.2 (fun b => g (a, b)))) (μ.toMeasure.prod μ.toMeasure) :=
    Integrable.of_bound (labelPairMean_measurable hg).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using
          (bscSignMean_abs_le (fun a => bscSignMean_abs_le (fun b => hC (a, b)) x.2) x.1))
  have hlabelInner (a : ℝ) : Integrable (fun z => bscSignMean z (fun b => g (a, b))) μ.toMeasure :=
    Integrable.of_bound (bscSignMean_measurable (hn a)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using (bscSignMean_abs_le (fun b => hC (a, b)) z))
  change (∫ pair, g pair ∂(ν.prod ν)) = _
  rw [integral_prod _ hprod, integral_signedBscMeasure μ _ hprod.integral_prod_left,
    integral_prod _ hlabel]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change bscSignMean x (fun a => ∫ b, g (a, b) ∂ν) = _
  have hinner_eq : (fun a : ℝ => ∫ b, g (a, b) ∂ν) =
      fun a => ∫ y, bscSignMean y (fun b => g (a, b)) ∂μ.toMeasure :=
    funext fun a => integral_signedBscMeasure μ (fun b => g (a, b)) (hinner a)
  rw [hinner_eq]
  let gPos := fun y => bscSignMean y (fun b => g (overlapBias x, b))
  let gNeg := fun y => bscSignMean y (fun b => g (-overlapBias x, b))
  change (1 - crossover x) * (∫ y, gPos y ∂μ.toMeasure) + crossover x * (∫ y, gNeg y ∂μ.toMeasure) =
    ∫ y, (1 - crossover x) * gPos y + crossover x * gNeg y ∂μ.toMeasure
  rw [integral_add ((hlabelInner _).const_mul _) ((hlabelInner _).const_mul _), integral_const_mul, integral_const_mul]

private theorem signedBscMeasure_map_step (μ ν : ProbabilityMeasure OverlapLabel) (op : ℝ × ℝ → ℝ)
    (hop : Measurable op)
    (hstep : ∀ f : ℝ → ℝ, Measurable f → (∀ d, |f d| ≤ 1) →
      (∫ x : OverlapLabel × OverlapLabel, bscSignMean x.1 (fun a => bscSignMean x.2 (fun b => f (op (a, b))))
        ∂(μ.toMeasure.prod μ.toMeasure)) = ∫ y, bscSignMean y f ∂ν.toMeasure) :
    Measure.map op ((signedBscMeasure μ).toMeasure.prod (signedBscMeasure μ).toMeasure) =
      (signedBscMeasure ν).toMeasure := by
  let law := (signedBscMeasure μ).toMeasure.prod (signedBscMeasure μ).toMeasure
  refine Measure.ext fun s hs => ?_
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let f : ℝ → ℝ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have hbound (x : ℝ) : |f x| ≤ 1 := by classical simp only [f, Set.indicator]; split <;> norm_num
  have hint : Integrable f (signedBscMeasure ν).toMeasure :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun d => by simpa [Real.norm_eq_abs] using hbound d)
  change (Measure.map op law).real s = (signedBscMeasure ν).toMeasure.real s
  calc
    _ = ∫ d, f d ∂(Measure.map op law) := (integral_indicator_one hs).symm
    _ = ∫ pair, f (op pair) ∂law := integral_map hop.aemeasurable hf.aestronglyMeasurable
    _ = ∫ x : OverlapLabel × OverlapLabel, bscSignMean x.1 (fun a => bscSignMean x.2 (fun b => f (op (a, b))))
        ∂(μ.toMeasure.prod μ.toMeasure) := integral_signedBscMeasure_prod μ (hf.comp hop) (fun x => hbound (op x))
    _ = ∫ z, bscSignMean z f ∂ν.toMeasure := hstep f hf hbound
    _ = ∫ d, f d ∂(signedBscMeasure ν).toMeasure := (integral_signedBscMeasure ν f hint).symm
    _ = _ := integral_indicator_one hs

theorem signedBscMeasure_minus_map (μ : ProbabilityMeasure OverlapLabel) :
    Measure.map (fun pair : ℝ × ℝ => pair.1 * pair.2)
      ((signedBscMeasure μ).toMeasure.prod (signedBscMeasure μ).toMeasure) =
      (signedBscMeasure (minusOverlapMixture μ)).toMeasure :=
  signedBscMeasure_map_step μ (minusOverlapMixture μ) _ (measurable_fst.mul measurable_snd)
    (fun _ hf _ => integral_bscSignMean_minus μ hf)

theorem signedBscMeasure_plus_map (μ : ProbabilityMeasure OverlapLabel) :
    Measure.map (fun pair : ℝ × ℝ => normalizePlus pair.1 pair.2)
      ((signedBscMeasure μ).toMeasure.prod (signedBscMeasure μ).toMeasure) =
      (signedBscMeasure (plusOverlapMixture μ)).toMeasure := by
  have hm : Measurable (fun pair : ℝ × ℝ => normalizePlus pair.1 pair.2) := by unfold normalizePlus; fun_prop
  exact signedBscMeasure_map_step μ (plusOverlapMixture μ) _ hm (fun _ hf hC => integral_bscSignMean_plus μ hf hC)

theorem signedBscMeasure_nonpositive_le_overlap (μ : ProbabilityMeasure OverlapLabel) :
    (signedBscMeasure μ).toMeasure.real (Set.Iic 0) ≤ mixtureOverlap μ := by
  let f : ℝ → ℝ := (Set.Iic (0 : ℝ)).indicator 1
  have hf : Measurable f := measurable_const.indicator measurableSet_Iic
  have hint : Integrable f (signedBscMeasure μ).toMeasure :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      classical simp only [f, Set.indicator]; split <;> norm_num)
  rw [← integral_indicator_one measurableSet_Iic, integral_signedBscMeasure μ f hint]
  have hf_eq : f = (fun d => if d ≤ 0 then (1 : ℝ) else 0) := by
    funext x
    simp [f, Set.indicator]
  rw [hf_eq]
  exact integral_bscSignMean_nonpositive_le_overlap μ

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
