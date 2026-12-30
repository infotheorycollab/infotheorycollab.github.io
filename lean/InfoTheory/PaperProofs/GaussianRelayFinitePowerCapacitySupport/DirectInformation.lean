import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayTimeBounds
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.SampledObservationEntropy

/-! Conversion of the entropy decomposition to the finite-block information bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
open InfoTheory MimoIcConstantDof

private theorem direct_information_algebra {n : ℕ} {w h d r u t s : ℝ}
    {m mac rel dy rt nz : ℝ≥0∞} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ≠ ⊤) (hmac : mac ≠ ⊤ ∧ mac.toReal = d - h)
    (hrel : rel ≠ ⊤ ∧ rel.toReal = r - h) (hdy : dy ≠ ⊤ ∧ dy.toReal = u - h)
    (hrt : rt ≠ ⊤ ∧ rt.toReal = t - s) (hnz : nz ≠ ⊤ ∧ nz.toReal = h - s)
    (hbound : m.toReal / n ≤ (1 - w) * (d - h) + w * (r - h) +
      w * ((u - h) - (t - s)) - (1 - w) * (h - s)) (hn : 0 < n) :
    (n : ℝ≥0∞)⁻¹ * m + ENNReal.ofReal w * rt + ENNReal.ofReal (1 - w) * nz ≤
      ENNReal.ofReal (1 - w) * mac + ENNReal.ofReal w * rel + ENNReal.ofReal w * dy := by
  have hi : (n : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne')
  have hw' := sub_nonneg.mpr hw.2
  have f0 := ENNReal.mul_ne_top hi hm
  have f1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := w)) hrt.1
  have f2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1-w)) hnz.1
  have f3 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1-w)) hmac.1
  have f4 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := w)) hrel.1
  have f5 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := w)) hdy.1
  have l := ENNReal.add_ne_top.mpr ⟨f0, f1⟩
  have r' := ENNReal.add_ne_top.mpr ⟨f3, f4⟩
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨l, f2⟩) (ENNReal.add_ne_top.mpr ⟨r', f5⟩)).mp
  rw [ENNReal.toReal_add l f2, ENNReal.toReal_add f0 f1,
    ENNReal.toReal_add r' f5, ENNReal.toReal_add f3 f4]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hw.1, ENNReal.toReal_ofReal hw', hmac.2, hrel.2, hdy.2, hrt.2, hnz.2]
  rw [div_eq_inv_mul] at hbound
  linarith only [hbound]

theorem observation_information {Ω U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [StandardBorelSpace U] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x : Ω → U) (y : Ω → ℝ) (hx : Measurable x) (hy : Measurable y)
    (hKL : conditionalReferenceKL (ν.map (fun p ↦ (x p, y p))) (gaussianReal 0 1) ≠ ⊤) :
    mutualInformation ν x y ≠ ⊤ ∧ (mutualInformation ν x y).toReal =
      observationEntropy ν (fun _ ↦ ()) y - observationEntropy ν x y := by
  let P := ν.map (fun p ↦ (x p, y p))
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hx.prodMk hy).aemeasurable).mpr inferInstance
  have h : ν.map (fun p ↦ ((), y p)) = unitReferenceJoint P.snd := by
    unfold P unitReferenceJoint
    rw [Measure.snd_map_prodMk₀ hx.aemeasurable hy.aemeasurable, Measure.dirac_prod,
      Measure.map_map measurable_prodMk_left hy]
    rfl
  rw [mutualInformation_joint ν x y hx hy, observationEntropy, h, unitReferenceJoint_entropy]
  exact ⟨RelayCode.joint_information_finite P (gaussianReal 0 1) hKL,
    mutualInformation_eq_reference_entropy_difference P _ unitGaussianCost hKL⟩

private theorem forwarded_penalty {Ω V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (a : ℝ) (x z : Ω → ℝ) (v : Ω → V)
    (hx : Measurable x) (hz : Measurable z) (hv : Measurable v)
    (hind : IndepFun x z ν) (hlaw : ν.map z = gaussianReal 0 1)
    (hm : Integrable (fun p ↦ (a * x p + z p) ^ 2) ν)
    (hKL : conditionalReferenceKL (ν.map (fun p ↦ ((x p, v p), a * x p + z p)))
      (gaussianReal 0 1) ≠ ⊤) :
    conditionalMutualInformation ν v z x ≠ ⊤ ∧ (conditionalMutualInformation ν v z x).toReal =
      (Real.log (2 * Real.pi) + 1) / 2 -
      observationEntropy ν (fun p ↦ (x p, v p)) (fun p ↦ a * x p + z p) := by
  let y (p : Ω) := a * x p + z p
  let P := ν.map (fun p ↦ ((x p, v p), y p))
  have hy : Measurable y := (measurable_const.mul hx).add hz
  have hP := (hx.prodMk hv).prodMk hy
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  let b (p : ℝ × V) := -(a * p.1)
  have hb : Measurable b := (measurable_const.mul measurable_fst).neg
  have hShift : Measurable (fun p : (ℝ × V) × ℝ ↦ p.2 + b p.1) := measurable_snd.add (hb.comp measurable_fst)
  have he (p) : y p + b (x p, v p) = z p := by unfold y b; ring
  have hI : Integrable (fun p : (ℝ × V) × ℝ ↦ p.2 ^ 2) P :=
    (integrable_map_measure (measurable_snd.pow_const 2).aestronglyMeasurable hP.aemeasurable).mpr hm
  have hS : Integrable (fun p : (ℝ × V) × ℝ ↦ (p.2 + b p.1) ^ 2) P := by
    apply (integrable_map_measure (hShift.pow_const 2).aestronglyMeasurable hP.aemeasurable).mpr
    change Integrable (fun p ↦ (y p + b (x p, v p)) ^ 2) ν
    simp_rw [he]
    apply (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hz.aemeasurable).mp
    rw [hlaw]
    exact (memLp_id_gaussianReal 2).integrable_sq
  have h := conditional_unitGaussian_entropy_translate P b hb hKL hI hS
  have hMap : P.map (fun p ↦ (p.1, p.2 + b p.1)) = ν.map (fun p ↦ ((x p, v p), z p)) := by
    unfold P
    rw [Measure.map_map (measurable_fst.prodMk hShift) hP]
    exact congrArg (Measure.map · ν) (funext fun p ↦ Prod.ext rfl (he p))
  dsimp only at h
  rw [hMap] at h
  obtain ⟨hf, hi⟩ := conditionalMutualInformation_eq_reference_entropy_difference ν v z x hv hz hx
    (gaussianReal 0 1) unitGaussianCost h.1
  rw [h.2, (conditional_unitGaussian_entropy_of_indep ν x z hx hz hind hlaw).2] at hi
  exact ⟨hf, hi⟩

set_option maxHeartbeats 2000000 in
/-- Proposition 1, with finite terms available for cancellation in the converse. -/
theorem direct_information_and_finite {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (code : RelayCode n M)
    {a b P₁ P₂ w : ℝ} (hp : code.RespectsPowers a P₁ P₂) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
      let ν := samplingLaw hn hM
      let msg : SamplingSpace n M → Fin M := fun p ↦ p.2.1
      let x : SamplingSpace n M → ℝ := fun p ↦ code.source (msg p) p.1
      let xr : SamplingSpace n M → ℝ := fun p ↦ code.relayInput a (msg p) p.2.2.1 p.1
      let zr : SamplingSpace n M → ℝ := fun p ↦ p.2.2.1 p.1
      let yr : SamplingSpace n M → ℝ := fun p ↦ code.relayOutput a (msg p) p.2.2.1 p.1
      let yn : SamplingSpace n M → (Fin n → ℝ) :=
        fun p ↦ code.destinationOutput a b (msg p) p.2.2.1 p.2.2.2
      let y : SamplingSpace n M → ℝ := fun p ↦ yn p p.1
      let v := code.sampleAuxiliary a b
      letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      conditionalMutualInformation ν x yr v ≠ ⊤ ∧ conditionalMutualInformation ν v zr x ≠ ⊤ ∧
      (n : ℝ≥0∞)⁻¹ * mutualInformation ν msg yn +
        ENNReal.ofReal w * conditionalMutualInformation ν x yr v +
        ENNReal.ofReal (1 - w) * conditionalMutualInformation ν v zr x ≤
      ENNReal.ofReal (1 - w) * mutualInformation ν (fun p ↦ (x p, xr p)) y +
        ENNReal.ofReal w * conditionalMutualInformation ν x yr xr +
        ENNReal.ofReal w * conditionalMutualInformation ν x y v := by
  intro ν msg x xr zr yr yn y v
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Q := gaussianReal 0 1
  let H := (Real.log (2 * Real.pi) + 1) / 2
  have hx : Measurable x := measurable_from_prod_countable_right (fun i ↦
    measurable_from_prod_countable_right (fun m ↦
      show Measurable (fun _ : RelayCode.OutputPair n ↦ code.source m i) from measurable_const))
  have hxr : Measurable xr := measurable_from_prod_countable_right (fun i ↦
    measurable_from_prod_countable_right (fun m ↦ (code.measurable_relayInput a m i).comp measurable_fst))
  have hv : Measurable v := code.measurable_sampleAuxiliary a b
  have hzr : Measurable zr := measurable_from_prod_countable_right fun i ↦ (measurable_pi_apply i).comp
    (measurable_fst.comp measurable_snd)
  have hr : Measurable yr := (measurable_const.mul hx).add hzr
  have hy : Measurable y := measurable_from_prod_countable_right fun i ↦
    (measurable_pi_apply i).comp (measurable_snd.comp (code.measurable_outputs_on_message a b))
  obtain ⟨hf, hKL, hbound⟩ := code.relay_time_bounds (a := a) (b := b) hn hM hp hw
  obtain ⟨hxy, hry, hvy, hmoment⟩ := code.sampled_observation_noise_entropy (b := b) hn hM hp
  obtain ⟨hind, hlaw⟩ := code.sampled_relay_noise hn hM a
  have hNz := forwarded_penalty ν a x zr v hx hzr hv (hind.comp measurable_fst measurable_id) hlaw hmoment hKL
  have hMac := observation_information ν (fun p ↦ (x p, xr p)) y (hx.prodMk hxr) hy hxy.1
  have hRel := conditionalMutualInformation_eq_reference_entropy_difference ν x yr xr hx hr hxr Q
    unitGaussianCost hry.1
  have hDy := conditionalMutualInformation_eq_reference_entropy_difference ν x y v hx hy hv Q
    unitGaussianCost hvy.1
  let P := ν.map (fun p ↦ ((x p, v p), yr p))
  have hm := (hx.prodMk hv).prodMk hr
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hRt := conditionalMutualInformation_eq_reference_entropy_difference ν x yr v hx hr hv Q
    unitGaussianCost (coarsen_conditioning ν (fun p ↦ (x p, v p)) yr (hx.prodMk hv) hr Q Prod.swap
    measurable_swap hKL)
  have hs := conditionalReferenceEntropy_conditioning_equiv P Q unitGaussianCost MeasurableEquiv.prodComm
  unfold P at hs
  rw [Measure.map_map (MeasurableEquiv.prodComm.measurable.prodMap measurable_id) hm] at hs
  refine ⟨hRt.1, hNz.1, direct_information_algebra (h := H)
    (d := observationEntropy ν (fun _ ↦ ()) y) (r := observationEntropy ν xr yr)
    (u := observationEntropy ν v y) (t := observationEntropy ν v yr)
    (s := observationEntropy ν (fun p ↦ (x p, v p)) yr)
    hw hf ⟨hMac.1, hMac.2.trans (congrArg (_ - ·) hxy.2)⟩
      ⟨hRel.1, hRel.2.trans (congrArg (_ - ·) hry.2)⟩
      ⟨hDy.1, hDy.2.trans (congrArg (_ - ·) hvy.2)⟩
      ⟨hRt.1, hRt.2.trans (congrArg (_ - ·) hs)⟩ hNz hbound hn⟩

theorem direct_nletter_information_bound : DirectNLetterInformationBound := by
  intro n M hn hM code a b P₁ P₂ w hp hw
  exact (direct_information_and_finite (b := b) hn hM code hp hw).2.2

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
