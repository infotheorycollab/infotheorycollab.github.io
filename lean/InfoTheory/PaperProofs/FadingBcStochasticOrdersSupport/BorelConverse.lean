import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BorelPolygon

/-! The operational average-power converse, including closure. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- A stochastic, no-feedback word encoder, two deterministic measurable
decoders, the total expected energy constraint and the exact union error.
Each message is independent and uniform on the ceiling-sized alphabet. -/
def fadingHasAverageCode (μ₁ μ₂ : Measure ℂ) (p : ℝ) (r : ℝ × ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∃ (C : Kernel (Fin (fadingMessageCount N r.1) × Fin (fadingMessageCount N r.2)) (Fin N → ℂ))
    (d₁ : (Fin N → CoherentOutput) → Fin (fadingMessageCount N r.1))
    (d₂ : (Fin N → CoherentOutput) → Fin (fadingMessageCount N r.2)),
    IsMarkovKernel C ∧ Measurable d₁ ∧ Measurable d₂ ∧
    (∑ i : Fin N, ∫⁻ x, ENNReal.ofReal (‖x i‖^2)
      ∂(fadingEncoderRow C.swapLeft ∘ₘ fadingUniform (fadingMessageCount N r.2))) ≤
        ENNReal.ofReal ((N : ℝ)*p) ∧
    e = (fadingRandomizedError C (fadingBroadcastWordKernel μ₁ μ₂) d₁ d₂).toReal

/-- Achievability along all positive blocklengths before closure. -/
def fadingAverageAchievable (μ₁ μ₂ : Measure ℂ) (p : ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n : ℕ, fadingHasAverageCode μ₁ μ₂ p r (n+1) (e n)}

/-- The operational region under expected power. -/
def fadingAverageCapacity (μ₁ μ₂ : Measure ℂ) (p : ℝ) : Set (ℝ × ℝ) :=
  closure (fadingAverageAchievable μ₁ μ₂ p)

theorem fadingClippedRates_tendsto {r : ℝ × ℝ} (h₁ : 0 ≤ r.1) (h₂ : 0 ≤ r.2)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => fadingClippedRates ((n+1 : ℕ) : ℝ) (e n) r) atTop (𝓝 r) := by
  have hc : Tendsto (fun n : ℕ => 2 * Real.log 2 / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log 2)).comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun n : ℕ => fadingRateLoss ((n+1 : ℕ) : ℝ) (r.1+r.2) (e n))
      atTop (𝓝 0) := by
    simpa only [fadingRateLoss, zero_mul, zero_add] using
      hc.add (he.mul ((tendsto_const_nhds (x := r.1+r.2)).add hc))
  have h (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun n : ℕ => max 0 (x - fadingRateLoss ((n+1 : ℕ) : ℝ) (r.1+r.2) (e n)))
        atTop (𝓝 x) := by
    simpa only [sub_zero, max_eq_right hx] using
      (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := x)).sub hd)
  exact (h r.1 h₁).prodMk_nhds (h r.2 h₂)

/-- Theorem 3, converse under the weaker average-power constraint.
The right-hand set uses standard Borel auxiliaries before closure. -/
theorem fadingAverageCapacity_subset_borelClosure (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    {p : ℝ} (hp : 0 < p) :
    fadingAverageCapacity μ₁ μ₂ p ⊆ closure (fadingBorelUnion μ₁ μ₂ p) := by
  apply closure_minimal _ isClosed_closure
  intro r hr
  obtain ⟨h₁,h₂,e,he,hcodes⟩ := hr
  apply mem_closure_of_tendsto (fadingClippedRates_tendsto h₁ h₂ he)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨C,d₁,d₂,hC,hd₁,hd₂,hpower,herr⟩ := hcodes n
  let hK : IsMarkovKernel C := hC
  rw [herr]
  exact fadingRandomized_clipped_mem hImmse μ₁ μ₂ hμ₁ horder h₁ h₂ hp C d₁ d₂ hd₁ hd₂ hpower

open Lean in
run_cmd do
  for result in #[``fadingClippedRates_tendsto, ``fadingAverageCapacity_subset_borelClosure] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
