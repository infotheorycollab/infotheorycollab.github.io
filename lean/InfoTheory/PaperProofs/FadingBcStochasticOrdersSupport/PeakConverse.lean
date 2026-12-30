import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteBorelClosure
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalPower

/-! The operational converse for the almost-sure word energy constraint. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The constraint is almost sure under the joint law of both independent
uniform messages and the encoder randomization. -/
def fadingHasPeakCode (μ₁ μ₂ : Measure ℂ) (p : ℝ) (r : ℝ × ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∃ (C : Kernel (Fin (fadingMessageCount N r.1) × Fin (fadingMessageCount N r.2)) (Fin N → ℂ))
    (d₁ : (Fin N → CoherentOutput) → Fin (fadingMessageCount N r.1))
    (d₂ : (Fin N → CoherentOutput) → Fin (fadingMessageCount N r.2)),
    IsMarkovKernel C ∧ Measurable d₁ ∧ Measurable d₂ ∧
    (∀ᵐ x ∂(fadingEncoderRow C.swapLeft ∘ₘ fadingUniform (fadingMessageCount N r.2)),
      fadingWordEnergy x ≤ (N : ℝ)*p) ∧
    e = (fadingRandomizedError C (fadingBroadcastWordKernel μ₁ μ₂) d₁ d₂).toReal

/-- Achievability along all positive blocklengths before closure. -/
def fadingPeakAchievable (μ₁ μ₂ : Measure ℂ) (p : ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n : ℕ, fadingHasPeakCode μ₁ μ₂ p r (n+1) (e n)}

/-- The operational region under an almost-sure per-codeword power bound. -/
def fadingPeakCapacity (μ₁ μ₂ : Measure ℂ) (p : ℝ) : Set (ℝ × ℝ) :=
  closure (fadingPeakAchievable μ₁ μ₂ p)

theorem fadingHasPeakCode.toAverage {μ₁ μ₂ : Measure ℂ} {p : ℝ} {r : ℝ × ℝ}
    {N : ℕ} {e : ℝ} (h : fadingHasPeakCode μ₁ μ₂ p r N e) :
    fadingHasAverageCode μ₁ μ₂ p r N e := by
  obtain ⟨C,d₁,d₂,hC,h₁,h₂,hp,he⟩ := h
  refine ⟨C,d₁,d₂,hC,h₁,h₂,?_,he⟩
  let ν := fadingEncoderRow C.swapLeft ∘ₘ fadingUniform (fadingMessageCount N r.2)
  have hm (i : Fin N) : Measurable (fun x : Fin N → ℂ => ENNReal.ofReal (‖x i‖^2)) := by
    fun_prop
  calc
    _ = ∫⁻ x, ∑ i : Fin N, ENNReal.ofReal (‖x i‖^2) ∂ν :=
      (lintegral_finsetSum _ fun i _ => hm i).symm
    _ ≤ ∫⁻ _x, ENNReal.ofReal ((N : ℝ)*p) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hp] with x hx
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      exact ENNReal.ofReal_le_ofReal hx
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem fadingPeakCapacity_subset_averageCapacity (μ₁ μ₂ : Measure ℂ) (p : ℝ) :
    fadingPeakCapacity μ₁ μ₂ p ⊆ fadingAverageCapacity μ₁ μ₂ p := by
  apply closure_mono
  rintro r ⟨h₁,h₂,e,he,h⟩
  exact ⟨h₁,h₂,e,he,fun n => (h n).toAverage⟩

/-- Theorem 3, per-codeword converse with finite auxiliary alphabets. -/
theorem fadingPeakCapacity_subset_finiteClosure (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    {p : ℝ} (hp : 0 < p) :
    fadingPeakCapacity μ₁ μ₂ p ⊆ closure (fadingFiniteUnion μ₁ μ₂ p) :=
  (fadingPeakCapacity_subset_averageCapacity μ₁ μ₂ p).trans
    (fadingAverageCapacity_subset_finiteClosure hImmse μ₁ μ₂ hμ₁ horder hp)

open Lean in
run_cmd do
  for result in #[``fadingHasPeakCode, ``fadingPeakAchievable, ``fadingPeakCapacity,
      ``fadingHasPeakCode.toAverage, ``fadingPeakCapacity_subset_averageCapacity,
      ``fadingPeakCapacity_subset_finiteClosure] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
