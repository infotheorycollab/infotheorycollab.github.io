import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.NormalMoments
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # The optical intensity channel `Y = X + Z`: information, capacity and duality

Unit noise, nats. Mutual information is the divergence between the joint law and the product of
its marginals, for every input law on the line. -/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

/-- The standard normal law of the noise. -/
abbrev noise : Measure ℝ := gaussianReal 0 1

lemma noise_map_add (x : ℝ) : noise.map (fun z => x + z) = gaussianReal x 1 := by
  have h := gaussianReal_map_const_add (μ := 0) (v := 1) x
  simpa using h

/-- The channel: on input `x` the output is normal with mean `x` and variance one. -/
def channel : Kernel ℝ ℝ where
  toFun x := gaussianReal x 1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : (fun x : ℝ => gaussianReal x 1 s) =
        fun x => noise (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ s}) := by
      funext x
      rw [← noise_map_add x, Measure.map_apply (by fun_prop) hs]
      rfl
    rw [h]
    exact measurable_measure_prodMk_left ((measurable_fst.add measurable_snd) hs)

@[simp] lemma channel_apply (x : ℝ) : channel x = gaussianReal x 1 := rfl

instance : IsMarkovKernel channel := ⟨fun x => by rw [channel_apply]; infer_instance⟩

/-- The output law of input law `P`. -/
def output (P : Measure ℝ) : Measure ℝ := channel ∘ₘ P

instance (P : Measure ℝ) [IsProbabilityMeasure P] : IsProbabilityMeasure (output P) := by
  unfold output; infer_instance

/-- Mutual information `I(X; X + Z)` in nats for the input law `P`. -/
def info (P : Measure ℝ) : ℝ≥0∞ := klDiv (P ⊗ₘ channel) (P.prod (output P))

/-- Input laws with values in `S` and mean at most `m`. -/
structure Feasible (S : Set ℝ) (m : ℝ) (P : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure P
  mem : ∀ᵐ x ∂P, x ∈ S
  integrable : Integrable (fun x => x) P
  mean : ∫ x, x ∂P ≤ m

/-- Capacity over input laws with values in `S` and mean at most `m`. -/
def capacityOn (S : Set ℝ) (m : ℝ) : ℝ≥0∞ := ⨆ (P : Measure ℝ) (_ : Feasible S m P), info P

/-- Peak limit `R` and mean limit `m`. -/
def capPeak (R m : ℝ) : ℝ≥0∞ := capacityOn (Icc 0 R) m

/-- Mean limit `m` only. -/
def capMean (m : ℝ) : ℝ≥0∞ := capacityOn (Ici 0) m

lemma info_le_capacityOn {S : Set ℝ} {m : ℝ} {P : Measure ℝ} (h : Feasible S m P) :
    info P ≤ capacityOn S m := le_iSup₂_of_le P h le_rfl

lemma capacityOn_mono {S T : Set ℝ} (h : S ⊆ T) (m : ℝ) : capacityOn S m ≤ capacityOn T m :=
  iSup₂_le fun _ hP => info_le_capacityOn ⟨hP.prob, hP.mem.mono fun _ hx => h hx, hP.integrable,
    hP.mean⟩

lemma capPeak_le_capMean (R m : ℝ) : capPeak R m ≤ capMean m :=
  capacityOn_mono Icc_subset_Ici_self m

lemma capPeak_mono {R T : ℝ} (h : R ≤ T) (m : ℝ) : capPeak R m ≤ capPeak T m :=
  capacityOn_mono (Icc_subset_Icc_right h) m

private theorem klDiv_swap (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    klDiv (μ.map Prod.swap) (ρ.prod μ.fst) = klDiv μ (μ.fst.prod ρ) := by
  apply le_antisymm
  · simpa only [Measure.prod_swap] using klDiv_map_le μ (μ.fst.prod ρ) measurable_swap
  · have h := klDiv_map_le (μ.map Prod.swap) (ρ.prod μ.fst) measurable_swap
    rw [Measure.prod_swap, Measure.map_map measurable_swap measurable_swap,
      show (Prod.swap ∘ Prod.swap : ℝ × ℝ → ℝ × ℝ) = id from rfl, Measure.map_id] at h
    exact h

/-- The compensation identity: for every reference output law `ρ`,
`I(P) + D(output P ‖ ρ) = ∫ D(N(x,1) ‖ ρ) dP(x)`, including infinite values. -/
theorem info_add_klDiv_output (P ρ : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] :
    info P + klDiv (output P) ρ = ∫⁻ x, klDiv (gaussianReal x 1) ρ ∂P := by
  let μ := P ⊗ₘ channel
  have h := klDiv_compProd_eq_add (μ.map Prod.swap).fst ρ
    (μ.map Prod.swap).condKernel (Kernel.const ℝ μ.fst)
  have hs : (μ.map Prod.swap).fst = output P := by
    rw [Measure.fst_map_swap, Measure.snd_compProd]; rfl
  rw [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const, hs,
    klDiv_swap, klDiv_swap] at h
  have hf : μ.fst = P := Measure.fst_compProd P channel
  rw [hf] at h
  have h2 : klDiv μ (P.prod ρ) = ∫⁻ x, klDiv (gaussianReal x 1) ρ ∂P := by
    rw [← Measure.compProd_const, GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
    rfl
  rw [← h2, h, add_comm]
  rfl

/-- Information is the average divergence from the output law. -/
theorem info_eq_lintegral (P : Measure ℝ) [IsProbabilityMeasure P] :
    info P = ∫⁻ x, klDiv (gaussianReal x 1) (output P) ∂P := by
  have h := info_add_klDiv_output P (output P)
  rwa [klDiv_self, add_zero] at h

/-- An affine bound on the divergence to one output law bounds capacity. -/
theorem capacityOn_le_of_affine {S : Set ℝ} (hS : S ⊆ Ici 0) {m a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h : ∀ x ∈ S, klDiv (gaussianReal x 1) ρ ≤ ENNReal.ofReal (a + l * x)) :
    capacityOn S m ≤ ENNReal.ofReal (a + l * m) := by
  refine iSup₂_le fun P hP => ?_
  have := hP.prob
  calc info P ≤ info P + klDiv (output P) ρ := le_self_add
    _ = ∫⁻ x, klDiv (gaussianReal x 1) ρ ∂P := info_add_klDiv_output P ρ
    _ ≤ ∫⁻ x, ENNReal.ofReal (a + l * x) ∂P := lintegral_mono_ae (hP.mem.mono fun x hx => h x hx)
    _ = ENNReal.ofReal (∫ x, (a + l * x) ∂P) := by
        have hi : Integrable (fun x => a + l * x) P :=
          (integrable_const a).add (hP.integrable.const_mul l)
        rw [ofReal_integral_eq_lintegral_ofReal hi]
        filter_upwards [hP.mem] with x hx
        have : 0 ≤ x := hS hx
        positivity
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (integrable_const a) (hP.integrable.const_mul l), integral_const_mul]
        simp only [integral_const, probReal_univ, one_smul]
        have := mul_le_mul_of_nonneg_left hP.mean hl
        linarith

/-- The law with density `r`. -/
def law (r : ℝ → ℝ) : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (r y)

/-- `D(N(x,1) ‖ r)` written over the noise. -/
def divergence (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, (Real.log (normalPdf z) - Real.log (r (x + z))) ∂noise

lemma integrable_log_normalPdf : Integrable (fun z => Real.log (normalPdf z)) noise := by
  have h : (fun z => Real.log (normalPdf z)) =
      fun z : ℝ => -(Real.log (2 * Real.pi) / 2) - z ^ 2 / 2 := by
    funext z
    rw [normalPdf_formula, Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
      (Real.exp_ne_zero _), Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  rw [h]
  have h2 : Integrable (fun z : ℝ => z ^ 2) noise :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact (integrable_const _).sub (h2.div_const 2)

lemma law_ac {r : ℝ → ℝ} (hr : Measurable r) (hpos : ∀ y, 0 < r y) (x : ℝ) :
    gaussianReal x 1 ≪ law r := by
  have hm : Measurable fun y => ENNReal.ofReal (r y) := hr.ennreal_ofReal
  exact (gaussianReal_absolutelyContinuous x one_ne_zero).trans
    (withDensity_absolutelyContinuous' hm.aemeasurable
      (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (hpos y)).ne'))

lemma law_rnDeriv {r : ℝ → ℝ} (hr : Measurable r) (hpos : ∀ y, 0 < r y) (x : ℝ) :
    (gaussianReal x 1).rnDeriv (law r) =ᵐ[volume]
      fun y => (ENNReal.ofReal (r y))⁻¹ * gaussianPDF x 1 y := by
  have hm : Measurable fun y => ENNReal.ofReal (r y) := hr.ennreal_ofReal
  have h1 := Measure.rnDeriv_withDensity_right (gaussianReal x 1) volume hm.aemeasurable
    (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (hpos y)).ne')
    (ae_of_all _ fun y => ENNReal.ofReal_ne_top)
  filter_upwards [h1, rnDeriv_gaussianReal x 1] with y h h'
  rw [← h']
  exact h

lemma law_llr {r : ℝ → ℝ} (hr : Measurable r) (hpos : ∀ y, 0 < r y) (x : ℝ) :
    llr (gaussianReal x 1) (law r) =ᵐ[gaussianReal x 1]
      fun y => Real.log (normalPdf (y - x)) - Real.log (r y) := by
  filter_upwards [(gaussianReal_absolutelyContinuous x one_ne_zero).ae_le
    (law_rnDeriv hr hpos x)] with y hy
  have hg : (gaussianPDF x 1 y).toReal = normalPdf (y - x) := by
    rw [toReal_gaussianPDF]
    simp only [normalPdf, gaussianPDFReal, sub_zero]
  change Real.log ((gaussianReal x 1).rnDeriv (law r) y).toReal = _
  rw [hy, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hpos y).le, hg,
    Real.log_mul (inv_ne_zero (hpos y).ne') (normalPdf_pos _).ne', Real.log_inv]
  ring

lemma llr_shift_integrable {r : ℝ → ℝ} (hr : Measurable r) (x : ℝ)
    (hi : Integrable (fun z => Real.log (r (x + z))) noise) :
    Integrable (fun y => Real.log (normalPdf (y - x)) - Real.log (r y)) (gaussianReal x 1) ∧
      ∫ y, (Real.log (normalPdf (y - x)) - Real.log (r y)) ∂(gaussianReal x 1) =
        divergence r x := by
  have hma : AEMeasurable (fun z : ℝ => x + z) noise := (measurable_const_add x).aemeasurable
  have hmp : Measurable normalPdf := continuous_normalPdf.measurable
  have hmf : Measurable fun y => Real.log (normalPdf (y - x)) - Real.log (r y) :=
    ((hmp.comp (measurable_id.sub_const x)).log).sub hr.log
  rw [← noise_map_add x]
  constructor
  · rw [integrable_map_measure hmf.aestronglyMeasurable hma]
    refine (integrable_log_normalPdf.sub hi).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply, Function.comp_apply, add_sub_cancel_left]
  · rw [integral_map hma hmf.aestronglyMeasurable]
    simp only [divergence, add_sub_cancel_left]

/-- The divergence from a positive density is its log-likelihood integral. -/
theorem klDiv_gaussian_law {r : ℝ → ℝ} (hr : Measurable r) (hpos : ∀ y, 0 < r y)
    [IsProbabilityMeasure (law r)] (x : ℝ)
    (hi : Integrable (fun z => Real.log (r (x + z))) noise) :
    klDiv (gaussianReal x 1) (law r) = ENNReal.ofReal (divergence r x) := by
  obtain ⟨h1, h2⟩ := llr_shift_integrable hr x hi
  have h3 := law_llr hr hpos x
  rw [klDiv_of_ac_of_integrable (law_ac hr hpos x) (h1.congr h3.symm), integral_congr_ae h3, h2]
  simp only [probReal_univ, add_sub_cancel_right]

/-- Distinct finite-mass input laws have distinct output laws. -/
theorem output_injective {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : output P = output Q) : P = Q := by
  have key : ∀ (M : Measure ℝ) [IsProbabilityMeasure M], output M = M ∗ noise := by
    intro M _
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [output, Measure.lintegral_bind channel.measurable.aemeasurable hf.aemeasurable,
      Measure.lintegral_conv hf]
    refine lintegral_congr fun x => ?_
    rw [channel_apply, ← noise_map_add x, lintegral_map hf (by fun_prop)]
  apply Measure.ext_of_charFun
  ext t
  have h1 := congrArg (fun M => charFun M t) (by rw [← key P, ← key Q, h] : P ∗ noise = Q ∗ noise)
  simp only [charFun_conv] at h1
  refine mul_right_cancel₀ ?_ h1
  rw [charFun_gaussianReal]
  exact Complex.exp_ne_zero _

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
