import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationCrossEntropy
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationBudget
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationRows

/-! An affine perturbation estimate in the second moment of the input.
The tangent uses a common q even when the input is a conditional law. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem binary_information_bounds (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    {A L p q E : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (ha₀ : 0 ≤ A) (hq : 0 < q) (hq' : q < 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (κ : Kernel Bool ℂ) [IsMarkovKernel κ]
    (ht : Integrable (fun x => ‖x‖^2) (κ true))
    (he : p * (∫ x, ‖x‖^2 ∂κ true) ≤ E) :
    let B := ENNReal.ofReal (1-p) * fadingAuxiliaryInformation μ ((κ false).map (fun x => (x,x)))
    let I := fadingAuxiliaryInformation μ ((κ ∘ₘ flashBinaryLaw p).map (fun x => (x,x)))
    B ≤ I ∧ I ≤ B + ENNReal.ofReal (truncBudget q A L p E) := by
  letI := flashBinaryLaw_probability p hp hp'
  have hf := fading_binary_cross_entropy hp hp' hq hq' (fadingReceiverKernel μ ∘ₖ κ)
  have hh := fading_information_log_mean hImmse μ (κ true) hi ht ha
  have ht₀ : 0 ≤ ∫ x, ‖x‖^2 ∂κ true := integral_nonneg fun x => sq_nonneg _
  have hc : 0 ≤ -(1-p)*Real.log (1-q)-p*Real.log q := by
    have hl := Real.log_nonpos (sub_nonneg.mpr hq'.le) (sub_le_self 1 hq.le)
    have hr := Real.log_nonpos hq.le hq'.le
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hp hr).trans
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr hp')) hl))
  have hn := mul_nonneg hp (Real.log_nonneg
    (le_add_of_nonneg_right (mul_nonneg ha₀ ht₀)))
  dsimp only
  rw [fading_information_chain, fadingConditionalInformation,flashBinaryLaw_lintegral,add_left_comm]
  refine ⟨le_self_add,add_le_add_right ?_ _⟩
  have hflag : fadingAuxiliaryInformation μ (flashBinaryLaw p ⊗ₘ κ) ≤
      ENNReal.ofReal (-(1-p)*Real.log (1-q)-p*Real.log q) := by
    rw [fadingAuxiliaryInformation,Measure.parallelComp_comp_compProd]
    exact hf
  refine (add_le_add hflag (mul_le_mul_right hh _)).trans ?_
  rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_add hc hn]
  exact ENNReal.ofReal_le_ofReal (truncBudget_upper ha₀ hp ht₀ he)

/-- The same cost controls both directions, including degenerate rows. -/
theorem fading_truncation_pointwise (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (hv : Integrable (fun x => ‖x‖^2) ν)
    {A L q : ℝ} (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A)
    (ha₀ : 0 ≤ A) (hL : 0 < L) (hq : 0 < q) (hq' : q ≤ 1/2) :
    let E := ∫ x, ‖x‖^2 ∂ν
    let B := ENNReal.ofReal (truncBudget q A L (E/L^2) E)
    let I := fadingAuxiliaryInformation μ (ν.map (fun x => (x,x)))
    let J := fadingAuxiliaryInformation μ ((ν.map (fadingTruncate L)).map (fun x => (x,x)))
    I ≤ J+B ∧ J ≤ I+B := by
  let E := ∫ x, ‖x‖^2 ∂ν
  have hE : 0 ≤ E := integral_nonneg fun x => sq_nonneg _
  let p := ν.real {x | L < ‖x‖}
  have hp : 0 ≤ p := measureReal_nonneg
  have hp' : p ≤ 1 := measureReal_le_one
  have htail : p ≤ E/L^2 := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (fadingTruncate_tail_le ν hL hv (le_refl E))
    rwa [ENNReal.toReal_ofReal (by positivity)] at hb
  have hcost : ENNReal.ofReal (truncBudget q A L p E) ≤
      ENNReal.ofReal (truncBudget q A L (E/L^2) E) := by
    unfold truncBudget
    exact ENNReal.ofReal_le_ofReal (add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_left htail (truncFlagSlope_nonneg hq hq' ha₀)) _) _)
  obtain ⟨κ,ρ,hκ,hρ,hx,hy,he,ht,htκ,hpow⟩ := fadingTruncate_rows ν hv L
  have h := binary_information_bounds hImmse μ hi (L := L) (E := E) ha ha₀ hq (by linarith) hp hp'
  have h₁ := h κ htκ hpow
  have h₂ := h ρ (by rw [ht]; exact integrable_dirac (by simp)) (by simpa [ht] using hE)
  dsimp only at h₁ h₂
  rw [hx,he] at h₁
  rw [hy] at h₂
  exact ⟨h₁.2.trans (add_le_add h₂.1 hcost),h₂.2.trans (add_le_add h₁.1 hcost)⟩

open Lean in
run_cmd do
  let decl := ``fading_truncation_pointwise
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
