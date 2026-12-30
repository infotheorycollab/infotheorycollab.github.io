import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.NormalScore
import InfoTheory.Bridge.EntropyPower
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # The entropy power inequality in relative-entropy form

For `Y = a X + √(1-a²) N` with `X ~ μ`, the scalar entropy power inequality reads
`a² exp(m-1-2D) + 1 - a² ≤ exp(m'-1-2D')`, where `m, m'` are second moments and `D, D'` are
divergences from `N(0,1)`. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The scalar Gaussian channel `x ↦ N(b x, v)`. -/
def affineKernel (b v : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ stdNormal).map (fun p => b * p.1 + √v * p.2)

/-- The memoryless Gaussian channel with correlation coefficient `a`. -/
abbrev corrKernel (a : ℝ) : Kernel ℝ ℝ := affineKernel a (1 - a ^ 2)

theorem affineKernel_apply (b v x : ℝ) :
    affineKernel b v x = gaussianReal (b * x) v.toNNReal := by
  rw [affineKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  have h : ((fun p : ℝ × ℝ => b * p.1 + √v * p.2) ∘ Prod.mk x) =
      (fun y => b * x + y) ∘ (fun y => √v * y) := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
    rcases le_total 0 v with h0 | h0
    · rw [Real.sq_sqrt h0, Real.coe_toNNReal _ h0]
    · rw [Real.sqrt_eq_zero_of_nonpos h0, Real.toNNReal_of_nonpos h0]; simp

instance (b v : ℝ) : IsMarkovKernel (affineKernel b v) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Channel outputs as images of an independent pair. -/
theorem affineKernel_comp (b v : ℝ) (μ : Measure ℝ) [SFinite μ] :
    affineKernel b v ∘ₘ μ = (μ.prod stdNormal).map (fun p => b * p.1 + √v * p.2) := by
  have hm : Measurable (fun p : ℝ × ℝ => b * p.1 + √v * p.2) := by fun_prop
  ext s hs
  rw [Measure.bind_apply hs (affineKernel b v).aemeasurable, Measure.map_apply hm hs,
    Measure.prod_apply (hm hs)]
  refine lintegral_congr fun x => ?_
  rw [affineKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm (by fun_prop),
    Measure.map_apply (hm.comp (by fun_prop)) hs]
  rfl

/-- Gaussian inputs give Gaussian outputs. -/
theorem affineKernel_comp_gaussian (b m : ℝ) (w : ℝ≥0) {v : ℝ} (hv : 0 ≤ v) :
    affineKernel b v ∘ₘ gaussianReal m w =
      gaussianReal (b * m) (b ^ 2 * w + v).toNNReal := by
  have h1 : affineKernel b v ∘ₘ gaussianReal m w =
      ((gaussianReal m w).map (b * ·)) ∗ (stdNormal.map (√v * ·)) := by
    rw [affineKernel_comp, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h1, gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
    rw [Real.sq_sqrt hv, Real.coe_toNNReal _ (by positivity)]

/-- The channel preserves the standard normal law. -/
theorem corrKernel_comp_stdNormal {a : ℝ} (ha : a ^ 2 ≤ 1) :
    corrKernel a ∘ₘ stdNormal = stdNormal := by
  rw [affineKernel_comp_gaussian a 0 1 (by linarith)]
  congr 1
  · simp
  · ext; simp

/-- Differential entropy from relative entropy and the second moment. -/
theorem diffEntropy_eq_of_withDensity (f : Density 1) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = volume.withDensity fun y => ENNReal.ofReal (f.pdf fun _ => y))
    (h2 : Integrable (fun y : ℝ => y ^ 2) ν) (hkl : klDiv ν stdNormal ≠ ∞) :
    HasFiniteDiffEntropy f ∧ HasFiniteSecondMoment f ∧
      diffEntropy f = (∫ y, y ^ 2 ∂ν) / 2 + log (2 * π) / 2 - (klDiv ν stdNormal).toReal := by
  let p : ℝ → ℝ := fun y => f.pdf fun _ => y
  have hp0 : ∀ y, 0 ≤ p y := fun y => f.nonneg _
  have heta (x : Fin 1 → ℝ) : (fun _ => x 0) = x := funext fun i => by rw [Fin.eq_zero i]
  have hpi : Integrable p := by
    have := Bridge.integrable_fin1_iff p
    rw [← this]
    refine f.integrable.congr (ae_of_all _ fun x => ?_)
    simp only [p]; rw [heta]
  have hpm : AEMeasurable (fun y => ENNReal.ofReal (p y)) volume :=
    hpi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpfin : ∀ᵐ y ∂(volume : Measure ℝ), ENNReal.ofReal (p y) < ∞ := by simp
  have hconv (g : ℝ → ℝ) : Integrable g ν ↔ Integrable (fun y => p y * g y) := by
    rw [hν, integrable_withDensity_iff_integrable_smul₀' hpm hpfin]
    refine integrable_congr (ae_of_all _ fun y => ?_)
    simp [ENNReal.toReal_ofReal (hp0 y), p]
  have hval (g : ℝ → ℝ) : ∫ y, g y ∂ν = ∫ y, p y * g y := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hpm hpfin]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [ENNReal.toReal_ofReal (hp0 y), p]
  have hppos : ∀ᵐ y ∂ν, 0 < p y := by
    rw [hν, ae_withDensity_iff' hpm]
    exact ae_of_all _ fun y hy => by
      simpa [ENNReal.ofReal_eq_zero] using hy
  -- the log-likelihood ratio against the standard normal law
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have hφm : Measurable fun y => ENNReal.ofReal (stdPdf y) :=
    continuous_stdPdf.measurable.ennreal_ofReal
  have hν' : ν = stdNormal.withDensity fun y => ENNReal.ofReal (p y / stdPdf y) := by
    have hr : AEMeasurable (fun y => ENNReal.ofReal (p y / stdPdf y)) volume :=
      (hpi.aestronglyMeasurable.aemeasurable.div
        continuous_stdPdf.measurable.aemeasurable).ennreal_ofReal
    have h := withDensity_mul₀ (μ := volume) hφm.aemeasurable hr
    rw [stdNormal_eq, ← h, hν]
    congr 1; ext y
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (stdPdf_pos y).le, mul_div_cancel₀ _ (stdPdf_pos y).ne']
  have hrn : ν.rnDeriv stdNormal =ᵐ[ν] fun y => ENNReal.ofReal (p y / stdPdf y) := by
    refine hac.ae_le ?_
    have h1 : AEMeasurable p stdNormal :=
      hpi.aestronglyMeasurable.aemeasurable.mono_ac (gaussianReal_absolutelyContinuous 0 one_ne_zero)
    have h2 : AEMeasurable (fun y => ENNReal.ofReal (p y / stdPdf y)) stdNormal :=
      (h1.div continuous_stdPdf.measurable.aemeasurable).ennreal_ofReal
    have h3 := Measure.rnDeriv_withDensity₀ stdNormal h2
    rwa [← hν'] at h3
  have hl : llr ν stdNormal =ᵐ[ν] fun y => log (p y) + (y ^ 2 / 2 + log (2 * π) / 2) := by
    filter_upwards [hrn, hppos] with y h1 h3
    have hc : (0 : ℝ) < (√(2 * π))⁻¹ := by positivity
    rw [llr, h1, ENNReal.toReal_ofReal (div_nonneg h3.le (stdPdf_pos y).le),
      log_div h3.ne' (stdPdf_pos y).ne', stdPdf_eq, log_mul hc.ne' (exp_pos _).ne', log_exp,
      log_inv, log_sqrt (by positivity)]
    ring
  have hq : Integrable (fun y : ℝ => y ^ 2 / 2 + log (2 * π) / 2) ν :=
    (h2.div_const 2).add (integrable_const _)
  have hlp : Integrable (fun y => log (p y)) ν := by
    refine (hllr.sub hq).congr ?_
    filter_upwards [hl] with y hy
    simp only [Pi.sub_apply]; rw [hy]; ring
  have hent (y : ℝ) : (if p y ≤ 0 then (0 : ℝ) else -p y * log (p y)) = -(p y * log (p y)) := by
    split_ifs with h
    · rw [le_antisymm h (hp0 y)]; simp
    · ring
  have hent' : (fun x : Fin 1 → ℝ => if f.pdf x ≤ 0 then (0 : ℝ) else -f.pdf x * log (f.pdf x)) =
      fun x => -(p (x 0) * log (p (x 0))) := by
    ext x
    refine Eq.trans ?_ (hent (x 0))
    simp only [p, heta]
  refine ⟨?_, ?_, ?_⟩
  · unfold HasFiniteDiffEntropy
    rw [hent']
    exact (Bridge.integrable_fin1_iff fun y => -(p y * log (p y))).mpr ((hconv _).mp hlp).neg
  · unfold HasFiniteSecondMoment
    have : (fun x : Fin 1 → ℝ => (∑ i, x i ^ 2) * f.pdf x) =
        fun x => p (x 0) * x 0 ^ 2 := by
      ext x; simp only [Fin.sum_univ_one, p, heta]; ring
    rw [this]
    exact (Bridge.integrable_fin1_iff fun y => p y * y ^ 2).mpr ((hconv _).mp h2)
  · unfold diffEntropy
    rw [hent', Bridge.integral_fin1_eq fun y => -(p y * log (p y)), integral_neg, ← hval,
      toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hl, integral_add hlp hq,
      integral_add (h2.div_const 2) (integrable_const _), integral_div]
    simp

/-- The normalized entropy power, written with relative entropy. -/
theorem entropyPower_eq_of_withDensity (f : Density 1) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = volume.withDensity fun y => ENNReal.ofReal (f.pdf fun _ => y))
    (h2 : Integrable (fun y : ℝ => y ^ 2) ν) (hkl : klDiv ν stdNormal ≠ ∞) :
    entropyPower f = exp ((∫ y, y ^ 2 ∂ν) - 1 - 2 * (klDiv ν stdNormal).toReal) := by
  unfold entropyPower
  rw [(diffEntropy_eq_of_withDensity f ν hν h2 hkl).2.2]
  have h : (1 : ℝ) / (2 * π * exp 1) = exp (-(log (2 * π) + 1)) := by
    rw [exp_neg, exp_add, exp_log (by positivity)]; simp
  rw [h, ← exp_add]
  congr 1; push_cast; ring

/-- The density of an absolutely continuous probability law on the line. -/
def lawDensity (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac : μ ≪ volume) : Density 1 where
  pdf x := (μ.rnDeriv volume (x 0)).toReal
  nonneg _ := ENNReal.toReal_nonneg
  integrable := (Bridge.integrable_fin1_iff _).mpr Measure.integrable_toReal_rnDeriv
  integral_one := by
    rw [Bridge.integral_fin1_eq fun y => (μ.rnDeriv volume y).toReal,
      Measure.integral_toReal_rnDeriv hac]; simp

theorem withDensity_lawDensity (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac : μ ≪ volume) :
    μ = volume.withDensity fun y => ENNReal.ofReal ((lawDensity μ hac).pdf fun _ => y) := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ volume] with y hy
  exact (ENNReal.ofReal_toReal hy.ne).symm

private theorem scale_int {h : (Fin 1 → ℝ) → ℝ} (hh : Integrable h volume) {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun x : Fin 1 → ℝ => h fun i => a⁻¹ * x i) volume := by
  have heta (x : Fin 1 → ℝ) : (fun _ => x 0) = x := funext fun i => by rw [Fin.eq_zero i]
  have h1 : Integrable (fun t : ℝ => h fun _ => t) := by
    rw [← Bridge.integrable_fin1_iff fun t : ℝ => h fun _ => t]
    exact hh.congr (ae_of_all _ fun x => by simp only [heta])
  have h2 := h1.comp_mul_left' (inv_ne_zero ha)
  rw [← Bridge.integrable_fin1_iff] at h2
  refine h2.congr (ae_of_all _ fun x => ?_)
  simp only
  congr 1
  ext i; rw [Fin.eq_zero i]

private theorem scale_finite (f : Density 1) {a : ℝ} (ha : a ≠ 0) (hf : HasFiniteDiffEntropy f) :
    HasFiniteDiffEntropy (Bridge.scaleDensity1D f ha) := by
  unfold HasFiniteDiffEntropy at hf ⊢
  have hc : 0 < |a|⁻¹ := inv_pos.mpr (abs_pos.mpr ha)
  have h1 := ((scale_int hf ha).const_mul |a|⁻¹).sub
    ((scale_int f.integrable ha).const_mul (|a|⁻¹ * log |a|⁻¹))
  refine h1.congr (ae_of_all _ fun x => ?_)
  let q := f.pdf fun i => a⁻¹ * x i
  have hq : 0 ≤ q := f.nonneg _
  change |a|⁻¹ * (if q ≤ 0 then 0 else -q * log q) - |a|⁻¹ * log |a|⁻¹ * q =
    if |a|⁻¹ * q ≤ 0 then 0 else -(|a|⁻¹ * q) * log (|a|⁻¹ * q)
  rcases eq_or_lt_of_le hq with h0 | h0
  · rw [← h0]; simp
  · rw [if_neg (not_le.mpr h0), if_neg (not_le.mpr (mul_pos hc h0)), log_mul hc.ne' h0.ne']
    ring

private theorem scale_moment (f : Density 1) {a : ℝ} (ha : a ≠ 0) (hf : HasFiniteSecondMoment f) :
    HasFiniteSecondMoment (Bridge.scaleDensity1D f ha) := by
  unfold HasFiniteSecondMoment at hf ⊢
  refine ((scale_int hf ha).const_mul (|a|⁻¹ * a ^ 2)).congr (ae_of_all _ fun x => ?_)
  simp only [Fin.sum_univ_one]
  change |a|⁻¹ * a ^ 2 * ((a⁻¹ * x 0) ^ 2 * f.pdf fun i => a⁻¹ * x i) =
    x 0 ^ 2 * (|a|⁻¹ * f.pdf fun i => a⁻¹ * x i)
  field_simp

/-- The channel output density is the smoothed scaled input density. -/
theorem corrKernel_comp_withDensity (f : Density 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity fun y => ENNReal.ofReal (f.pdf fun _ => y))
    {a : ℝ} (ha : a ≠ 0) (hv : 0 < 1 - a ^ 2) :
    corrKernel a ∘ₘ μ = volume.withDensity fun y => ENNReal.ofReal
      ((Bridge.awgnOutputDensity (Bridge.scaleDensity1D f ha) (1 - a ^ 2) hv).pdf fun _ => y) := by
  let p : ℝ → ℝ := fun y => f.pdf fun _ => y
  have hp0 : ∀ y, 0 ≤ p y := fun y => f.nonneg _
  have heta (x : Fin 1 → ℝ) : (fun _ => x 0) = x := funext fun i => by rw [Fin.eq_zero i]
  have hpi : Integrable p := by
    rw [← Bridge.integrable_fin1_iff p]
    refine f.integrable.congr (ae_of_all _ fun x => ?_)
    simp only [p]; rw [heta]
  have hpm : AEMeasurable (fun y => ENNReal.ofReal (p y)) volume :=
    hpi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let v : ℝ≥0 := (1 - a ^ 2).toNNReal
  have hvc : (v : ℝ) = 1 - a ^ 2 := Real.coe_toNNReal _ hv.le
  have hv0 : v ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  let g : ℝ → ℝ := gaussianPDFReal 0 v
  have hgm : Measurable g := measurable_gaussianPDFReal 0 v
  have hg0 : ∀ u, 0 ≤ g u := gaussianPDFReal_nonneg 0 v
  have hgb : ∀ u, ‖g u‖ ≤ (√(2 * π * v))⁻¹ := fun u => by
    rw [Real.norm_of_nonneg (hg0 u)]
    change (√(2 * π * v))⁻¹ * exp (-(u - 0) ^ 2 / (2 * v)) ≤ _
    refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hsec (y : ℝ) : Integrable fun x => p x * g (y - a * x) :=
    hpi.mul_bdd (hgm.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x => hgb _)
  have hout (y : ℝ) : (Bridge.awgnOutputDensity (Bridge.scaleDensity1D f ha) (1 - a ^ 2) hv).pdf
      (fun _ => y) = ∫ x, p x * g (y - a * x) := by
    change ∫ z : Fin 1 → ℝ, |a|⁻¹ * f.pdf (fun i => a⁻¹ * z i) *
      gaussianPdf1D (1 - a ^ 2) (((fun _ => y) - z : Fin 1 → ℝ) 0) = _
    have h0 : (fun z : Fin 1 → ℝ => |a|⁻¹ * f.pdf (fun i => a⁻¹ * z i) *
        gaussianPdf1D (1 - a ^ 2) (((fun _ => y) - z : Fin 1 → ℝ) 0)) =
        fun z => |a|⁻¹ * p (a⁻¹ * z 0) * gaussianPdf1D (1 - a ^ 2) (y - z 0) := by
      ext z
      have : (fun i => a⁻¹ * z i) = fun _ : Fin 1 => a⁻¹ * z 0 :=
        funext fun i => by rw [Fin.eq_zero i]
      rw [this]; rfl
    rw [h0, Bridge.integral_fin1_eq fun t => |a|⁻¹ * p (a⁻¹ * t) * gaussianPdf1D (1 - a ^ 2) (y - t)]
    have h1 := Measure.integral_comp_mul_left (fun t => p (a⁻¹ * t) * g (y - t)) a
    simp only [smul_eq_mul] at h1
    have h2 : (fun x => p (a⁻¹ * (a * x)) * g (y - a * x)) = fun x => p x * g (y - a * x) := by
      ext x; rw [inv_mul_cancel_left₀ ha]
    rw [h2] at h1
    rw [h1, abs_inv, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h3 : gaussianPdf1D (1 - a ^ 2) (y - t) = g (y - t) := by
      rw [Bridge.gaussianPdf1D_eq_gaussianPDFReal hv.le]
      change gaussianPDFReal 0 _ _ = gaussianPDFReal 0 v _
      congr 1; ext; exact hvc.symm
    simp only [h3]; ring
  ext s hs
  rw [Measure.bind_apply hs (corrKernel a).aemeasurable, withDensity_apply _ hs]
  have hker (x : ℝ) : corrKernel a x s = ∫⁻ y in s, ENNReal.ofReal (g (y - a * x)) := by
    rw [affineKernel_apply, gaussianReal_apply _ hv0]
    refine lintegral_congr fun y => ?_
    simp only [gaussianPDF, g, gaussianPDFReal, sub_zero]
  have hjm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (g (q.2 - a * q.1)) :=
    (hgm.comp (by fun_prop)).ennreal_ofReal
  simp_rw [hker]
  rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ hpm
    (Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => ENNReal.ofReal (g (q.2 - a * q.1)))
      hjm).aemeasurable]
  have h1 (x : ℝ) : ((fun y => ENNReal.ofReal (f.pdf fun _ => y)) *
      fun x => ∫⁻ y in s, ENNReal.ofReal (g (y - a * x))) x =
      ∫⁻ y in s, ENNReal.ofReal (p x * g (y - a * x)) := by
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ (show Measurable fun y => ENNReal.ofReal (g (y - a * x)) from
      (hgm.comp (by fun_prop)).ennreal_ofReal)]
    exact lintegral_congr fun y => (ENNReal.ofReal_mul (hp0 x)).symm
  rw [lintegral_congr h1, lintegral_lintegral_swap]
  · refine lintegral_congr fun y => ?_
    rw [hout, ofReal_integral_eq_lintegral_ofReal (hsec y)
      (ae_of_all _ fun x => mul_nonneg (hp0 x) (hg0 _))]
  · have h2 : AEMeasurable (fun q : ℝ × ℝ => p q.1) (volume.prod (volume.restrict s)) :=
      hpi.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    exact (h2.mul (hgm.comp (by fun_prop)).aemeasurable).ennreal_ofReal

/-- Second moment of the channel output. -/
theorem corrKernel_comp_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) {a : ℝ} (ha : a ^ 2 ≤ 1) :
    Integrable (fun y : ℝ => y ^ 2) (corrKernel a ∘ₘ μ) ∧
      ∫ y, y ^ 2 ∂(corrKernel a ∘ₘ μ) = a ^ 2 * ∫ x, x ^ 2 ∂μ + (1 - a ^ 2) := by
  have hm : Measurable (fun p : ℝ × ℝ => a * p.1 + √(1 - a ^ 2) * p.2) := by fun_prop
  have h1 : Integrable (fun x : ℝ => x) μ := by
    refine (h2.add (integrable_const 1)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  have i1 : Integrable (fun p : ℝ × ℝ => a ^ 2 * p.1 ^ 2) (μ.prod stdNormal) :=
    (h2.comp_fst stdNormal).const_mul _
  have i2 : Integrable (fun p : ℝ × ℝ => 2 * a * √(1 - a ^ 2) * (p.1 * p.2)) (μ.prod stdNormal) :=
    (h1.mul_prod integrable_id_stdNormal).const_mul _
  have i3 : Integrable (fun p : ℝ × ℝ => (1 - a ^ 2) * p.2 ^ 2) (μ.prod stdNormal) :=
    (integrable_sq_stdNormal.comp_snd μ).const_mul _
  have he (p : ℝ × ℝ) : (a * p.1 + √(1 - a ^ 2) * p.2) ^ 2 =
      a ^ 2 * p.1 ^ 2 + 2 * a * √(1 - a ^ 2) * (p.1 * p.2) + (1 - a ^ 2) * p.2 ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 by linarith)
    linear_combination p.2 ^ 2 * this
  rw [affineKernel_comp]
  constructor
  · rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    exact ((i1.add i2).add i3).congr (ae_of_all _ fun p => (he p).symm)
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [he]
    have e1 := integral_add (i1.add i2) i3
    simp only [Pi.add_apply] at e1
    rw [e1, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x), integral_id_stdNormal,
      integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun x : ℝ => x ^ 2),
      integral_sq_stdNormal]
    simp

/-- **The scalar entropy power inequality in relative-entropy form.** -/
theorem gaussian_epi_klDiv (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (hkl : klDiv μ stdNormal ≠ ∞)
    {a : ℝ} (ha : a ≠ 0) (hv : 0 < 1 - a ^ 2) :
    klDiv (corrKernel a ∘ₘ μ) stdNormal ≠ ∞ ∧
    a ^ 2 * exp ((∫ x, x ^ 2 ∂μ) - 1 - 2 * (klDiv μ stdNormal).toReal) + (1 - a ^ 2) ≤
      exp ((∫ y, y ^ 2 ∂(corrKernel a ∘ₘ μ)) - 1 -
        2 * (klDiv (corrKernel a ∘ₘ μ) stdNormal).toReal) := by
  have hac : μ ≪ volume :=
    (klDiv_ne_top_iff.mp hkl).1.trans (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have hf := withDensity_lawDensity μ hac
  let f := lawDensity μ hac
  have hk : klDiv (corrKernel a ∘ₘ μ) stdNormal ≠ ∞ := by
    have h := klDiv_comp_right_le μ stdNormal (corrKernel a)
    rw [corrKernel_comp_stdNormal (by linarith)] at h
    exact (h.trans_lt hkl.lt_top).ne
  refine ⟨hk, ?_⟩
  obtain ⟨he, hm, -⟩ := diffEntropy_eq_of_withDensity f μ hf h2 hkl
  have hout := corrKernel_comp_withDensity f μ hf ha hv
  obtain ⟨h2', -⟩ := corrKernel_comp_sq μ h2 (a := a) (by linarith)
  rw [← entropyPower_eq_of_withDensity _ _ hout h2' hk,
    ← entropyPower_eq_of_withDensity f μ hf h2 hkl,
    ← Bridge.entropyPower_scaleDensity1D f ha he]
  exact Bridge.entropyPower_awgnOutput_ge _ (scale_finite f ha he) (scale_moment f ha hm) hv

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
