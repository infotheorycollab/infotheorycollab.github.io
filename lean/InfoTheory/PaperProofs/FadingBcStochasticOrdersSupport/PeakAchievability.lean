import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PeakSelection
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FinitePacking
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SilentTimeSharing

/-! Inner bound and the two operational capacity identities in Theorem 3. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

private theorem scaled_rate_mem {r : ℝ × ℝ} {a b c : ℝ}
    (h₁ : 0 ≤ r.1) (h₂ : 0 ≤ r.2) (hw : r.2 ≤ b)
    (ha : r.1+r.2 ≤ a) (hc : r.1+r.2 ≤ b+c)
    {T : Set (ℝ × ℝ)} (hz : (0,0) ∈ T)
    (h : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → (q.2 = 0 ∨ q.2 < b) →
      q.1+q.2 < a → q.1+q.2 < b+c → q ∈ T) : r ∈ closure T := by
  by_cases h0 : r.1+r.2 = 0
  · have hr : r = (0,0) := Prod.ext (by dsimp; linarith) (by dsimp; linarith)
    exact hr.symm ▸ subset_closure hz
  have hp : 0 < r.1+r.2 := lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm h0)
  have ht (x : ℝ) : Tendsto (fun n => fadingActiveFraction n * x) atTop (𝓝 x) := by
    simpa only [one_mul] using fadingActiveFraction_tendsto.mul_const x
  apply mem_closure_of_tendsto ((ht r.1).prodMk_nhds (ht r.2))
  refine Eventually.of_forall fun n => ?_
  have hn := fadingActiveFraction_mem n
  have hs : fadingActiveFraction n*r.1 + fadingActiveFraction n*r.2 < r.1+r.2 := by
    rw [← mul_add]
    exact mul_lt_of_lt_one_left hp hn.2
  refine h _ (mul_nonneg hn.1 h₁) (mul_nonneg hn.1 h₂) ?_ (hs.trans_le ha) (hs.trans_le hc)
  rcases h₂.eq_or_lt with he | he
  · exact Or.inl (by dsimp; rw [← he,mul_zero])
  · exact Or.inr ((mul_lt_of_lt_one_left he hn.2).trans_le hw)

/-- Step 3. No stochastic order is needed for the superposition inner bound. -/
theorem fadingFiniteClosure_subset_peakCapacity
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2))) {p : ℝ} (hp : 0 < p) :
    closure (fadingFiniteUnion μ₁ μ₂ p) ⊆ fadingPeakCapacity μ₁ μ₂ p := by
  apply fadingFiniteClosure_subset_of_strict_power hp isClosed_closure
  rintro q _ hq r ⟨V,m,s,v,ρ,P,h₁,h₂,hρ,hP,hi,hle,hw,ha,hs⟩
  have hf (μ : Measure ℂ) [IsProbabilityMeasure μ]
      (hμ : Integrable id (μ.map (fun h => ‖h‖^2))) :
      fadingAuxiliaryInformation μ ((P ∘ₘ ρ).map (fun x => (x,x))) ≠ ∞ := by
    rw [fadingInputInformation_eq_integral_of_IMMSE hImmse μ _ hμ hi]
    exact ENNReal.ofReal_ne_top
  have hf₁ := hf μ₁ hμ₁
  have hf₂ := hf μ₂ hμ₂
  have har := ENNReal.toReal_mono hf₁ ha
  rw [fading_information_chain] at hf₁ hf₂
  have hb := (ENNReal.add_ne_top.mp hf₂).1
  have hc := (ENNReal.add_ne_top.mp hf₁).2
  have hwr := ENNReal.toReal_mono hb hw
  have hsr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc,hb⟩) hs
  rw [ENNReal.toReal_ofReal h₂] at hwr
  rw [ENNReal.toReal_ofReal (add_nonneg h₁ h₂)] at har hsr
  rw [ENNReal.toReal_add hc hb] at hsr
  refine scaled_rate_mem h₁ h₂ hwr har (hsr.trans_eq (add_comm _ _))
    (fadingPeak_origin μ₁ μ₂ hp.le) ?_
  · intro t ht₁ ht₂ hwt hat hct
    apply fadingPeak_of_eventually μ₁ μ₂ hp.le t ht₁ ht₂
    intro ε hε
    exact fading_eventually_packed μ₁ μ₂ ρ P hp.le hi (hle.trans_lt hq)
      t ht₁ ht₂ hwt hat hct hε

/-- Theorem 3. Both operational regions and both single-letter closures
coincide, conditional on the stated vector I-MMSE theorem. -/
theorem fading_capacity_region (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    {p : ℝ} (hp : 0 < p) :
    fadingAverageCapacity μ₁ μ₂ p = closure (fadingFiniteUnion μ₁ μ₂ p) ∧
    fadingPeakCapacity μ₁ μ₂ p = closure (fadingFiniteUnion μ₁ μ₂ p) ∧
    closure (fadingBorelUnion μ₁ μ₂ p) = closure (fadingFiniteUnion μ₁ μ₂ p) := by
  have hnn (μ : Measure ℂ) : ∀ᵐ s ∂μ.map (fun h => ‖h‖^2), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (Eventually.of_forall fun _ => sq_nonneg _)
  have hμ₂ := (integrable_and_mean_of_truncation_order _ _ (hnn μ₁) (hnn μ₂) hμ₁ horder).1
  have hpA := fadingPeakCapacity_subset_averageCapacity μ₁ μ₂ p
  have haF := fadingAverageCapacity_subset_finiteClosure hImmse μ₁ μ₂ hμ₁ horder hp
  have hfP := fadingFiniteClosure_subset_peakCapacity μ₁ μ₂ hImmse hμ₁ hμ₂ hp
  exact ⟨Set.Subset.antisymm haF (hfP.trans hpA), Set.Subset.antisymm (hpA.trans haF) hfP,
    fadingBorelClosure_eq_finiteClosure hImmse μ₁ μ₂ hμ₁ hμ₂ p⟩

open Lean in
run_cmd do
  for result in #[``fadingFiniteClosure_subset_peakCapacity, ``fading_capacity_region] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
