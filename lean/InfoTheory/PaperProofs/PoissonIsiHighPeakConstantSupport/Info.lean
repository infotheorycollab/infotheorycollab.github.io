import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Defs
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport

/-! General information inequalities used by both bounds. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']

/-- Encoding the inputs of a channel `W'` into those of `W` and processing the outputs of `W`
cannot decrease the attainable information. -/
theorem info_transfer (P : Measure X') [IsProbabilityMeasure P] (W : Kernel X Y)
    [IsMarkovKernel W] (W' : Kernel X' Y') [IsMarkovKernel W'] {e : X' → X} (he : Measurable e)
    {d : X → X'} (hd : Measurable d) (hde : ∀ x, d (e x) = x) {τ : Y → Y'} (hτ : Measurable τ)
    (h : ∀ x, (W (e x)).map τ = W' x) : info P W' ≤ info (P.map e) W := by
  have hjoint : ((P.map e) ⊗ₘ W).map (Prod.map d τ) = P ⊗ₘ W' := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (hd.prodMap hτ)]
    change ∫⁻ p, (f ∘ Prod.map d τ) p ∂_ = _
    rw [Measure.lintegral_compProd (hf.comp (hd.prodMap hτ)),
      lintegral_map _ he, Measure.lintegral_compProd hf]
    · refine lintegral_congr fun x => ?_
      have h3 : Measurable fun b => f (x, b) := hf.comp measurable_prodMk_left
      rw [← h x, lintegral_map h3 hτ]
      simp [hde]
    · exact Measurable.lintegral_kernel_prod_right (hf.comp (hd.prodMap hτ))
  have hout : (W ∘ₘ (P.map e)).map τ = W' ∘ₘ P := by
    rw [← Measure.snd_compProd (P.map e) W, ← Measure.snd_compProd P W', ← hjoint,
      Measure.snd, Measure.snd, Measure.map_map hτ measurable_snd,
      Measure.map_map measurable_snd (hd.prodMap hτ)]
    rfl
  have hin : (P.map e).map d = P := by
    rw [Measure.map_map hd he, show d ∘ e = id from funext hde, Measure.map_id]
  have hprod : ((P.map e).prod (W ∘ₘ (P.map e))).map (Prod.map d τ) = P.prod (W' ∘ₘ P) := by
    rw [← Measure.map_prod_map _ _ hd hτ, hin, hout]
  unfold info
  rw [← hjoint, ← hprod]
  exact klDiv_map_le _ _ (hd.prodMap hτ)

/-- Duality bound: information is at most the largest divergence to a fixed output law. -/
theorem info_le_of_forall_klDiv [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]
    [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (W : Kernel X Y) [IsMarkovKernel W] (Q : Measure Y) [IsProbabilityMeasure Q] {b : ℝ≥0∞}
    (h : ∀ᵐ x ∂P, klDiv (W x) Q ≤ b) : info P W ≤ b := by
  have h1 := MimoIcConstantDof.jointMutualInformation_le_klDiv_prod (P ⊗ₘ W) Q
  have h2 : info P W = MimoIcConstantDof.jointMutualInformation (P ⊗ₘ W) := by
    unfold info
    change _ = klDiv (P ⊗ₘ W) ((P ⊗ₘ W).fst.prod (P ⊗ₘ W).snd)
    rw [Measure.fst_compProd, Measure.snd_compProd]
  rw [h2]
  refine h1.trans ?_
  change klDiv (P ⊗ₘ W) ((P ⊗ₘ W).fst.prod Q) ≤ b
  rw [Measure.fst_compProd, ← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
  calc _ ≤ ∫⁻ _, b ∂P := lintegral_mono_ae (by simpa using h)
    _ = b := by simp

/-- Donsker--Varadhan lower bound for a test function of the form `c - E` with `E ≥ 0`. -/
theorem le_klDiv_add_lintegral (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {E : X → ℝ} (hE : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (c : ℝ)
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (c - E x)) ∂ν ≤ 1) :
    ENNReal.ofReal c ≤ klDiv μ ν + ∫⁻ x, ENNReal.ofReal (E x) ∂μ := by
  by_cases hk : klDiv μ ν = ∞
  · simp [hk]
  by_cases hi : ∫⁻ x, ENNReal.ofReal (E x) ∂μ = ∞
  · simp [hi]
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hk
  have hEi : Integrable E μ := by
    refine ⟨hE.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hE0)]
    exact lt_top_iff_ne_top.mpr hi
  have hexp : ∫⁻ x, ENNReal.ofReal (Real.exp (c - E x - llr μ ν x)) ∂μ ≤ 1 := by
    refine le_trans ?_ h
    calc _ = ∫⁻ x, ν.rnDeriv μ x * ENNReal.ofReal (Real.exp (c - E x)) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [exp_neg_llr hac, ν.rnDeriv_ne_top μ] with x hx hx'
          rw [sub_eq_add_neg, Real.exp_add, hx, mul_comm,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx']
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (c - E x)) ∂(μ.withDensity (ν.rnDeriv μ)) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _)
            (by fun_prop)]
          rfl
      _ ≤ _ := lintegral_mono' (Measure.withDensity_rnDeriv_le ν μ) le_rfl
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (c - E x - llr μ ν x)) μ :=
    ((((measurable_const.sub hE).sub (measurable_llr μ ν))).exp).aestronglyMeasurable
  have hexpi : Integrable (fun x => Real.exp (c - E x - llr μ ν x)) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact hexp.trans_lt ENNReal.one_lt_top
  have hexp' : ∫ x, Real.exp (c - E x - llr μ ν x) ∂μ ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
      (Real.exp_pos _).le) hmeas]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hexp)
  have hlin : ∫ x, (c - E x - llr μ ν x) ∂μ ≤ ∫ x, (Real.exp (c - E x - llr μ ν x) - 1) ∂μ :=
    integral_mono (((integrable_const c).sub hEi).sub hllr) (hexpi.sub (integrable_const 1))
      fun x => by linarith [Real.add_one_le_exp (c - E x - llr μ ν x)]
  have e1 : ∫ x, (c - E x - llr μ ν x) ∂μ = ∫ x, (c - E x) ∂μ - ∫ x, llr μ ν x ∂μ :=
    integral_sub ((integrable_const c).sub hEi) hllr
  have e2 : ∫ x, (c - E x) ∂μ = ∫ _, c ∂μ - ∫ x, E x ∂μ := integral_sub (integrable_const c) hEi
  rw [e1, e2, integral_sub hexpi (integrable_const 1)] at hlin
  simp only [integral_const, probReal_univ, one_smul] at hlin
  have hkl : klDiv μ ν = ENNReal.ofReal (∫ x, llr μ ν x ∂μ) := by
    rw [klDiv_of_ac_of_integrable hac hllr]; simp
  rw [hkl, ← ofReal_integral_eq_lintegral_ofReal hEi (Filter.Eventually.of_forall hE0)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  linarith

/-- Divergence on a countable space, bounded by cross-entropy minus entropy. -/
theorem klDiv_le_crossEntropy [Countable Y] [MeasurableSingletonClass Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {q a : Y → ℝ} (hq : ∀ y, 0 < q y)
    (hν : ∀ y, ENNReal.ofReal (q y) ≤ ν {y}) (ha : ∀ y, -Real.log (q y) ≤ a y)
    (hai : Integrable a μ) (hh : Integrable (fun y => -Real.log (μ.real {y})) μ) :
    klDiv μ ν ≤ ENNReal.ofReal (∫ y, a y ∂μ - ∫ y, -Real.log (μ.real {y}) ∂μ) := by
  have hpos : ∀ y, ν {y} ≠ 0 := fun y h0 => by
    have := hν y
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    exact absurd (hq y) (not_lt.mpr this)
  have hac : μ ≪ ν := by
    intro s hs
    have : s = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => hpos y ?_
      exact measure_mono_null (Set.singleton_subset_iff.mpr hy) hs
    simp [this]
  have hrn : ∀ y, μ.rnDeriv ν y * ν {y} = μ {y} := by
    intro y
    have := Measure.setLIntegral_rnDeriv hac {y}
    rwa [lintegral_singleton] at this
  have hqν : ∀ y, q y ≤ ν.real {y} := fun y => by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (hq y).le]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hν y)
  have hpt : ∀ᵐ y ∂μ, llr μ ν y = Real.log (μ.real {y}) - Real.log (ν.real {y}) := by
    rw [ae_iff_of_countable]
    intro y hy
    have h1 : (μ.rnDeriv ν y).toReal * ν.real {y} = μ.real {y} := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, hrn]
    have h2 : 0 < ν.real {y} := (hq y).trans_le (hqν y)
    have h3 : 0 < μ.real {y} := ENNReal.toReal_pos hy (measure_ne_top _ _)
    rw [llr_def, ← h1, Real.log_mul _ h2.ne', add_sub_cancel_right]
    intro h0; rw [h0, zero_mul] at h1; exact h3.ne h1
  have hub : ∀ y, -Real.log (ν.real {y}) ≤ a y := fun y =>
    (neg_le_neg (Real.log_le_log (hq y) (hqν y))).trans (ha y)
  have hlb : ∀ y, 0 ≤ -Real.log (ν.real {y}) := fun y =>
    neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  have hνi : Integrable (fun y => -Real.log (ν.real {y})) μ := by
    refine hai.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hlb y)]; exact hub y
  have heq : llr μ ν =ᵐ[μ] fun y => -Real.log (ν.real {y}) - -Real.log (μ.real {y}) := by
    filter_upwards [hpt] with y hy; rw [hy]; ring
  have hint : Integrable (llr μ ν) μ := (hνi.sub hh).congr heq.symm
  rw [klDiv_of_ac_of_integrable hac hint]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae heq, integral_sub hνi hh]
  exact sub_le_sub_right (integral_mono hνi hai hub) _

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
