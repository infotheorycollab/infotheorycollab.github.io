import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationPointwise

/-! The affine bound averages to the stated truncation penalty at the
global power budget, without any per-fiber upper bound on power. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type*} [MeasurableSpace U]

private theorem truncation_average_cost (ν : Measure U) [IsProbabilityMeasure ν]
    (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (hv : Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν))
    {A L P q : ℝ} (ha : 0 ≤ A) (hL : 0 < L) (hP : 0 < P)
    (hp : (∫ x, ‖x‖^2 ∂(κ ∘ₘ ν)) ≤ P)
    (hq : q = P/L^2) (hq' : q ≤ 1/2) :
    let E := fun u => ∫ x, ‖x‖^2 ∂κ u
    (∫⁻ u, ENNReal.ofReal (truncBudget q A L (E u/L^2) (E u)) ∂ν) ≤
      ENNReal.ofReal (Real.binEntropy q + q*Real.log (1+A*(P/q))) := by
  let E := fun u => ∫ x, ‖x‖^2 ∂κ u
  have hm : Measurable E :=
    (show StronglyMeasurable (fun x : ℂ => ‖x‖^2) by fun_prop).integral_kernel.measurable
  have hE (u) : 0 ≤ E u := integral_nonneg fun _ => sq_nonneg _
  have hpow : (∫⁻ u, ENNReal.ofReal (E u) ∂ν) ≤ ENNReal.ofReal P := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal hp)
    rw [ofReal_integral_eq_lintegral_ofReal hv (ae_of_all _ fun _ => sq_nonneg _)]
    change _ ≤ ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂ν.bind κ
    rw [Measure.lintegral_bind κ.aemeasurable (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [((Measure.integrable_comp_iff hv.1).mp hv).1] with u hu
    exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ fun _ => sq_nonneg _))
  have hq₀ : 0 < q := by rw [hq]; positivity
  have hb : 0 ≤ -Real.log (1-q) :=
    neg_nonneg.mpr (Real.log_nonpos (by linarith) (sub_le_self _ hq₀.le))
  let c := truncFlagSlope q A L / L^2 + A/(1+A*L^2)
  have hc : 0 ≤ c := by
    have := truncFlagSlope_nonneg (L := L) hq₀ hq' ha
    unfold c
    positivity
  have he (e : ℝ) (h : 0 ≤ e) :
      ENNReal.ofReal (truncBudget q A L (e/L^2) e) =
        ENNReal.ofReal (-Real.log (1-q)) + ENNReal.ofReal c * ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_add hb (mul_nonneg hc h)]
    unfold truncBudget c
    congr 1
    ring
  change (∫⁻ u, ENNReal.ofReal (truncBudget q A L (E u/L^2) (E u)) ∂ν) ≤ _
  rw [← truncBudget_exact hP hL hq,show truncBudget q A L q P =
    truncBudget q A L (P/L^2) P by rw [hq],he P hP.le]
  simp_rw [fun u => he (E u) (hE u)]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul _ hm.ennreal_ofReal]
  exact add_le_add_right (mul_le_mul_right hpow _) _

/-- Conditional truncation inequalities, before conversion to nats. -/
theorem fading_truncation_average (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (ν : Measure U) [IsProbabilityMeasure ν]
    (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (hv : Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν))
    {A L P q : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (ha₀ : 0 ≤ A) (hL : 0 < L) (hP : 0 < P)
    (hp : (∫ x, ‖x‖^2 ∂(κ ∘ₘ ν)) ≤ P)
    (hq : q = P/L^2) (hq' : q ≤ 1/2) :
    let B := ENNReal.ofReal (Real.binEntropy q + q*Real.log (1+A*(P/q)))
    let I := fadingConditionalInformation μ ν κ
    let J := fadingConditionalInformation μ ν (κ.map (fadingTruncate L))
    I ≤ J+B ∧ J ≤ I+B := by
  let E := fun u => ∫ x, ‖x‖^2 ∂κ u
  have hm : Measurable E :=
    (show StronglyMeasurable (fun x : ℂ => ‖x‖^2) by fun_prop).integral_kernel.measurable
  let B := fun u => ENNReal.ofReal (truncBudget q A L (E u/L^2) (E u))
  have hB : Measurable B := by unfold B truncBudget; fun_prop
  let I := fun u => fadingAuxiliaryInformation μ ((κ u).map (fun x => (x,x)))
  let J := fun u => fadingAuxiliaryInformation μ (((κ.map (fadingTruncate L)) u).map (fun x => (x,x)))
  have hs : ∀ᵐ u ∂ν, I u ≤ J u + B u ∧ J u ≤ I u + B u := by
    filter_upwards [((Measure.integrable_comp_iff hv.1).mp hv).1] with u hu
    unfold J
    rw [Kernel.map_apply _ (fadingTruncate_measurable L)]
    exact fading_truncation_pointwise hImmse μ (κ u) hi hu ha ha₀ hL
      (by rw [hq]; positivity) hq'
  have h₁ := lintegral_mono_ae (f := I) (g := fun u => J u + B u) (hs.mono fun _ h => h.1)
  have h₂ := lintegral_mono_ae (f := J) (g := fun u => I u + B u) (hs.mono fun _ h => h.2)
  rw [lintegral_add_right _ hB] at h₁ h₂
  have hc := truncation_average_cost ν κ hv ha₀ hL hP hp hq hq'
  exact ⟨h₁.trans (add_le_add_right hc _),h₂.trans (add_le_add_right hc _)⟩

open Lean in
run_cmd do
  let decl := ``fading_truncation_average
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
