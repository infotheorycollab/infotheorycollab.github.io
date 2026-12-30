import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CapacityDecay
import InfoTheory.Bridge.MrsGerber
import Mathlib.Analysis.Convex.Integral

/-! Mrs. Gerber's inequality for the two independent components of an arbitrary BSC mixture. -/

open InfoTheory InfoTheory.Bridge MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem entropyAfter_integrable {σ : Type*} [TopologicalSpace σ] [MeasurableSpace σ]
    [OpensMeasurableSpace σ] {μ : Measure σ} [IsFiniteMeasure μ] {f : σ → ℝ}
    (hf : Continuous f) (hprob : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => binaryEntropy (f x)) μ := by
  have hc : Continuous (fun x => binaryEntropy (f x)) :=
    continuousOn_univ.mp
      (binaryEntropy_continuousOn.comp hf.continuousOn (fun x _ => hprob x))
  apply Integrable.of_bound hc.measurable.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun x => by
    have hx := hprob x
    rw [Real.norm_eq_abs, abs_of_nonneg (Known.binaryEntropy_nonneg hx.1 hx.2)]
    exact Known.binaryEntropy_le_one hx.1 hx.2

private theorem probabilityUnit_of_half {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) (1/2)) :
    x ∈ Set.Icc (0 : ℝ) 1 := ⟨h.1, h.2.trans (by norm_num)⟩

/-- Uniform-input conditional entropy of the BSC mixture. -/
noncomputable def mixtureEntropy (μ : ProbabilityMeasure OverlapLabel) : ℝ :=
  ∫ x, binaryEntropy (crossover x) ∂μ.toMeasure

theorem mixtureEntropy_complement_capacity (μ : ProbabilityMeasure OverlapLabel) :
    mixtureEntropy μ = 1 - mixtureCapacity μ := by
  unfold mixtureEntropy mixtureCapacity componentCapacity
  have h := entropyAfter_integrable (μ := μ.toMeasure) crossover_continuous
    (fun x => probabilityUnit_of_half (crossover_mem_half x))
  rw [integral_sub (integrable_const (1 : ℝ)) h]
  simp

theorem mixtureEntropy_mem (μ : ProbabilityMeasure OverlapLabel) :
    mixtureEntropy μ ∈ Set.Icc (0 : ℝ) 1 := by
  have h (x : OverlapLabel) := probabilityUnit_of_half (crossover_mem_half x)
  constructor
  · apply integral_nonneg
    exact fun x => Known.binaryEntropy_nonneg (h x).1 (h x).2
  · calc
      _ ≤ ∫ _ : OverlapLabel, (1 : ℝ) ∂μ.toMeasure :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x => Known.binaryEntropy_nonneg (h x).1 (h x).2)
          (integrable_const _) (Filter.Eventually.of_forall fun x => Known.binaryEntropy_le_one (h x).1 (h x).2)
      _ = 1 := by simp

private theorem crossover_overlap_sq (x : OverlapLabel) :
    4 * crossover x * (1 - crossover x) = x.val ^ 2 := by
  unfold crossover
  nlinarith [overlapBias_sq x]

/-- The overlap brackets the entropy of a BMS channel, including both endpoints. -/
theorem mixtureEntropy_overlapBounds (μ : ProbabilityMeasure OverlapLabel) :
    mixtureOverlap μ ^ 2 ≤ mixtureEntropy μ ∧ mixtureEntropy μ ≤ mixtureOverlap μ := by
  have hprob (x : OverlapLabel) := probabilityUnit_of_half (crossover_mem_half x)
  have hH := entropyAfter_integrable (μ := μ.toMeasure) crossover_continuous hprob
  have hZ := integrable_overlap (μ := μ.toMeasure) id measurable_id
  have hZsq : Integrable (fun x : OverlapLabel => x.val ^ 2) μ.toMeasure :=
    integrable_overlap (μ := μ.toMeasure) (fun x : OverlapLabel => ⟨x.val ^ 2,
      ⟨sq_nonneg _, by nlinarith [mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)]⟩⟩)
      ((measurable_subtype_coe.pow_const 2).subtype_mk)
  constructor
  · have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
      (continuous_id.pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun x : OverlapLabel => x.property.1) hZ hZsq
    apply hj.trans
    exact integral_mono hZsq hH fun x => by
      rw [← crossover_overlap_sq]
      exact Solutions.RelayChannelSupport.ChongMotani.four_mul_le_binaryEntropy (hprob x).1 (hprob x).2
  · apply integral_mono hH hZ
    intro x
    apply (Solutions.RelayChannelSupport.ChongMotani.binaryEntropy_le_two_sqrt (hprob x).1 (hprob x).2).trans
    apply (sq_le_sq₀ (by positivity) x.property.1).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hprob x).1 (sub_nonneg.mpr (hprob x).2))]
    nlinarith only [crossover_overlap_sq x]

private theorem mglFun_continuous {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) :
    ContinuousOn (mglFun p) (Set.Icc 0 1) := by
  have hc : Continuous (fun u => binaryConv u p) := by unfold binaryConv; fun_prop
  have hmaps : Set.MapsTo (fun u => binaryConv (invBinaryEntropy u) p) (Set.Icc 0 1)
      (Set.Icc 0 1) := by
    intro x hx
    obtain ⟨h₀,h₁⟩ := invBinaryEntropy_mem_Icc hx.1 hx.2
    exact probabilityUnit_of_half (binaryConv_mem_Icc_half h₀ h₁ hp.1 hp.2)
  exact binaryEntropy_continuousOn.comp
    (hc.continuousOn.comp invBinaryEntropy_continuousOn (fun _ _ => Set.mem_univ _)) hmaps

private theorem mgl_average (μ : ProbabilityMeasure OverlapLabel) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) :
    mglFun p (mixtureEntropy μ) ≤
      ∫ x, binaryEntropy (binaryConv (crossover x) p) ∂μ.toMeasure := by
  have hconv : Continuous (fun x : OverlapLabel => binaryConv (crossover x) p) := by
    unfold binaryConv crossover overlapBias
    fun_prop
  have h := entropyAfter_integrable (μ := μ.toMeasure) crossover_continuous
    (fun x => probabilityUnit_of_half (crossover_mem_half x))
  have hc := entropyAfter_integrable (μ := μ.toMeasure) hconv
    (fun x => probabilityUnit_of_half
      (binaryConv_mem_Icc_half (crossover_mem_half x).1 (crossover_mem_half x).2 hp.1 hp.2))
  have he (x : OverlapLabel) :
      mglFun p (binaryEntropy (crossover x)) = binaryEntropy (binaryConv (crossover x) p) := by
    rw [mglFun, invBinaryEntropy_binaryEntropy (crossover_mem_half x).1 (crossover_mem_half x).2]
  have hg : Integrable (mglFun p ∘ (fun x => binaryEntropy (crossover x))) μ.toMeasure := by
    change Integrable (fun x => mglFun p (binaryEntropy (crossover x))) μ.toMeasure
    rw [funext he]
    exact hc
  have hj := (convexOn_mglFun hp.1 hp.2).map_integral_le
    (mglFun_continuous hp) isClosed_Icc
    (Filter.Eventually.of_forall fun x =>
      ⟨Known.binaryEntropy_nonneg (crossover_mem_half x).1 (probabilityUnit_of_half (crossover_mem_half x)).2,
        Known.binaryEntropy_le_one (crossover_mem_half x).1 (probabilityUnit_of_half (crossover_mem_half x)).2⟩)
    h hg
  simpa only [mixtureEntropy, he] using hj

/-- The Mrs. Gerber lower bound on the entropy of the minus transform,
including continuous and mixed-atomic reliability laws. -/
theorem mixtureMrsGerber (μ : ProbabilityMeasure OverlapLabel) :
    binaryEntropy (binaryConv (invBinaryEntropy (mixtureEntropy μ))
      (invBinaryEntropy (mixtureEntropy μ))) ≤ mixtureEntropy (minusOverlapMixture μ) := by
  let h := mixtureEntropy μ
  let p := invBinaryEntropy h
  have hh := mixtureEntropy_mem μ
  have hp : p ∈ Set.Icc (0 : ℝ) (1/2) := invBinaryEntropy_mem_Icc hh.1 hh.2
  have hpoint (x y : OverlapLabel) :
      binaryEntropy (crossover (minusOverlapLabel (x,y))) =
        binaryEntropy (binaryConv (crossover y) (crossover x)) := by
    congr 1
    rw [crossover_minus, binaryConv]
    ring
  have hdouble : Integrable (fun z : OverlapLabel × OverlapLabel =>
      binaryEntropy (crossover (minusOverlapLabel z))) (μ.toMeasure.prod μ.toMeasure) := by
    have hc : Continuous (fun z : OverlapLabel × OverlapLabel =>
        binaryConv (crossover z.2) (crossover z.1)) := by
      unfold binaryConv crossover overlapBias
      fun_prop
    have hi := entropyAfter_integrable (μ := μ.toMeasure.prod μ.toMeasure) hc
      (fun x => probabilityUnit_of_half (binaryConv_mem_Icc_half
        (crossover_mem_half x.2).1 (crossover_mem_half x.2).2
        (crossover_mem_half x.1).1 (crossover_mem_half x.1).2))
    simpa only [← hpoint] using hi
  have hentropy : Measurable (fun x : OverlapLabel => binaryEntropy (crossover x)) :=
    (continuousOn_univ.mp (binaryEntropy_continuousOn.comp
      crossover_continuous.continuousOn (fun x _ => probabilityUnit_of_half (crossover_mem_half x)))).measurable
  have hminus : mixtureEntropy (minusOverlapMixture μ) =
      ∫ z : OverlapLabel × OverlapLabel, binaryEntropy (crossover (minusOverlapLabel z))
        ∂(μ.toMeasure.prod μ.toMeasure) := by
    unfold mixtureEntropy minusOverlapMixture
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      integral_map minusOverlapLabel_measurable.aemeasurable hentropy.aestronglyMeasurable]
  rw [hminus, integral_prod _ hdouble]
  change mglFun p h ≤ _
  apply (mgl_average μ hp).trans
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun x =>
      let hc := probabilityUnit_of_half (binaryConv_mem_Icc_half
        (crossover_mem_half x).1 (crossover_mem_half x).2 hp.1 hp.2)
      Known.binaryEntropy_nonneg hc.1 hc.2
  · exact hdouble.integral_prod_left
  · exact Filter.Eventually.of_forall fun x => by
      have hJ := mgl_average μ (crossover_mem_half x)
      unfold mglFun at hJ
      simp_rw [hpoint]
      rwa [Bridge.binaryConv_comm p (crossover x)] at hJ

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
