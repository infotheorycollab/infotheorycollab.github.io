import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.QuantizedAuxiliary
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BorelConverse

/-! Finite auxiliaries suffice after closing the rate region. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Finite auxiliary alphabet, with arbitrary complex input laws. -/
def fadingFiniteUnion (μ₁ μ₂ : Measure ℂ) (p : ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ (U : Type) (_ : MeasurableSpace U) (_ : StandardBorelSpace U) (_ : Fintype U)
    (ρ : Measure U) (P : Kernel U ℂ), fadingRatePolygon μ₁ μ₂ p ρ P r}

theorem fadingFiniteUnion_subset_borelUnion (μ₁ μ₂ : Measure ℂ) (p : ℝ) :
    fadingFiniteUnion μ₁ μ₂ p ⊆ fadingBorelUnion μ₁ μ₂ p := by
  rintro r ⟨U,m,s,_,ρ,P,h⟩
  exact ⟨U,m,s,ρ,P,h⟩

private theorem subtract_loss {x δ : ℝ} (hd : 0 ≤ δ) {b : ℝ≥0∞}
    (h : ENNReal.ofReal x ≤ b + ENNReal.ofReal δ) :
    ENNReal.ofReal (max 0 (x-δ)) ≤ b := by
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le,
    ENNReal.ofReal_sub _ hd]
  exact tsub_le_iff_right.mpr h

private theorem quantized_bounds {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ δ)
    {a b b' c c' : ℝ≥0∞} (hw : ENNReal.ofReal y ≤ b)
    (ha : ENNReal.ofReal (x+y) ≤ a) (hs : ENNReal.ofReal (x+y) ≤ c + b)
    (hb : b ≤ b' + ENNReal.ofReal δ) (hc : c ≤ c') :
    ENNReal.ofReal (max 0 (y-δ)) ≤ b' ∧
    ENNReal.ofReal (max 0 (x-δ) + max 0 (y-δ)) ≤ a ∧
    ENNReal.ofReal (max 0 (x-δ) + max 0 (y-δ)) ≤ c' + b' := by
  have h : max 0 (x-δ) + max 0 (y-δ) ≤ max 0 (x+y-δ) := by
    simp only [max_def]
    split_ifs <;> linarith
  refine ⟨subtract_loss hd (hw.trans hb),
    (ENNReal.ofReal_le_ofReal h).trans (subtract_loss hd (ha.trans le_self_add)),
    (ENNReal.ofReal_le_ofReal h).trans (subtract_loss hd ?_)⟩
  rw [add_assoc]
  exact hs.trans (add_le_add hc hb)

private theorem prefix_loss {b : ℝ≥0∞} (hfin : b ≠ ∞)
    {B : ℕ → ℝ≥0∞} (h : Tendsto B atTop (𝓝 b)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n, 0 ≤ δ n ∧ b ≤ B n + ENNReal.ofReal (δ n) := by
  let δ := fun n => max 0 (b.toReal - (B n).toReal)
  refine ⟨δ, ?_, fun n => ⟨le_max_left _ _, ?_⟩⟩
  · simpa only [δ, Function.comp_apply, sub_self, max_self] using (tendsto_const_nhds (x := (0:ℝ))).max
      ((tendsto_const_nhds (x := b.toReal)).sub ((ENNReal.tendsto_toReal hfin).comp h))
  · calc
      b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal ((B n).toReal + δ n) := by
        apply ENNReal.ofReal_le_ofReal
        have : b.toReal - (B n).toReal ≤ δ n := le_max_right _ _
        linarith
      _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_toReal_le le_rfl)

/-- Quantization of U alone preserves input power exactly. The information
lost by the weak receiver vanishes and clipping covers zero rates. -/
theorem fadingBorelUnion_subset_finiteClosure (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2))) (p : ℝ) :
    fadingBorelUnion μ₁ μ₂ p ⊆ closure (fadingFiniteUnion μ₁ μ₂ p) := by
  rintro r ⟨U,m,s,ρ,P,h₁,h₂,hρ,hP,hi,hp,hw,ha,hs⟩
  have hf (μ : Measure ℂ) [IsProbabilityMeasure μ]
      (hμ : Integrable id (μ.map (fun h => ‖h‖^2))) :
      fadingAuxiliaryInformation μ ((P ∘ₘ ρ).map (fun x => (x,x))) ≠ ∞ := by
    rw [fadingInputInformation_eq_integral_of_IMMSE hImmse μ _ hμ hi]
    exact ENNReal.ofReal_ne_top
  have hf₂ := hf μ₂ hμ₂
  rw [fading_information_chain] at hf₂
  have hb := (ENNReal.add_ne_top.mp hf₂).1
  obtain ⟨δ,hd,hb'⟩ := prefix_loss hb (fadingBits_information_tendsto μ₂ (ρ ⊗ₘ P) hb)
  have ht (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun n : ℕ => max 0 (x - δ n)) atTop (𝓝 x) := by
    simpa only [sub_zero, max_eq_right hx] using
      (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := x)).sub hd)
  apply mem_closure_of_tendsto ((ht _ h₁).prodMk_nhds (ht _ h₂))
  refine Eventually.of_forall fun n => ?_
  let J := (ρ ⊗ₘ P).map (Prod.map (fadingBits n) id)
  have hm := measurable_fadingBits (U := U) n
  have hJ : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMap measurable_id).aemeasurable).mpr inferInstance
  have he : J.condKernel ∘ₘ J.fst = P ∘ₘ ρ := fading_coarsen_input ρ P _ hm
  have hc := fading_coarsen_conditional μ₁ ρ P _ hm (hf μ₁ hμ₁)
  have hq := quantized_bounds h₁ h₂ (hb' n).1 hw ha hs (hb' n).2 hc
  refine ⟨Fin n → Bool, inferInstance, inferInstance, inferInstance, J.fst, J.condKernel, ?_⟩
  unfold fadingRatePolygon
  rw [he, J.disintegrate J.condKernel]
  exact ⟨le_max_left _ _, le_max_left _ _, inferInstance, inferInstance, hi, hp, hq⟩

/-- The two single-letter closures agree without a stochastic order. -/
theorem fadingBorelClosure_eq_finiteClosure (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2))) (p : ℝ) :
    closure (fadingBorelUnion μ₁ μ₂ p) = closure (fadingFiniteUnion μ₁ μ₂ p) :=
  Set.Subset.antisymm (closure_minimal
    (fadingBorelUnion_subset_finiteClosure hImmse μ₁ μ₂ hμ₁ hμ₂ p) isClosed_closure)
    (closure_mono (fadingFiniteUnion_subset_borelUnion μ₁ μ₂ p))

/-- Theorem 3, average-power converse with finite auxiliary alphabets. -/
theorem fadingAverageCapacity_subset_finiteClosure (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    {p : ℝ} (hp : 0 < p) :
    fadingAverageCapacity μ₁ μ₂ p ⊆ closure (fadingFiniteUnion μ₁ μ₂ p) := by
  have hnn (μ : Measure ℂ) : ∀ᵐ s ∂μ.map (fun h => ‖h‖^2), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (Eventually.of_forall fun _ => sq_nonneg _)
  have hμ₂ := (integrable_and_mean_of_truncation_order _ _ (hnn μ₁) (hnn μ₂) hμ₁ horder).1
  rw [← fadingBorelClosure_eq_finiteClosure hImmse μ₁ μ₂ hμ₁ hμ₂ p]
  exact fadingAverageCapacity_subset_borelClosure hImmse μ₁ μ₂ hμ₁ horder hp

open Lean in
run_cmd do
  for result in #[``fadingFiniteUnion, ``fadingFiniteUnion_subset_borelUnion,
      ``fadingBorelUnion_subset_finiteClosure, ``fadingBorelClosure_eq_finiteClosure,
      ``fadingAverageCapacity_subset_finiteClosure] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
