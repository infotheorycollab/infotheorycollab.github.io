import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RivalCounts
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BookCode

/-! Exact finite-block packing from the three likelihood tests and the
power-outage probability. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type} [MeasurableSpace U] [Fintype U] [StandardBorelSpace U]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (P : Kernel U ℂ) [IsMarkovKernel P]

theorem fading_finite_packing {p ε : ℝ} (hp : 0 ≤ p) (n : ℕ) (r : ℝ × ℝ)
    {D S : ℕ} [NeZero D] [NeZero S] (hD : fadingMessageCount n r.1 ≤ D*S)
    (hout : (Measure.pi fun _ : Fin n => P ∘ₘ ρ).real
      {x | (n : ℝ)*p < fadingWordEnergy x} < ε)
    (hw : let V := fadingReceiverKernel μ₂ ∘ₖ P
          fadingAccepts (ρ ⊗ₘ V) (ρ.prod (V ∘ₘ ρ)) n (D*fadingMessageCount n r.2-1) ε)
    (hs : let W := fadingReceiverKernel μ₁
          fadingAccepts (ρ ⊗ₘ (P ⊗ₖ Kernel.prodMkLeft U W))
            (ρ ⊗ₘ (P ×ₖ (W ∘ₖ P))) n (S-1) ε)
    (ha : let W := fadingReceiverKernel μ₁
          let ν := P ∘ₘ ρ
          fadingAccepts (ν ⊗ₘ W) (ν.prod (W ∘ₘ ν)) n ((D*fadingMessageCount n r.2-1)*S) ε) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 4*ε ∧ fadingHasPeakCode μ₁ μ₂ p r n a := by
  obtain ⟨f,g,k,hg,hk⟩ := fading_split_labels (B := fadingMessageCount n r.2) hD
  obtain ⟨b,d,e,hd,he,h⟩ := fadingBook_select μ₁ μ₂ ρ P f hout hw hs ha
  let K := (fadingBookCode f g k b d e hd he).enforcePower p
  have hb := fadingBookCode_error μ₁ μ₂ f g k hg hk b d e hd he p
  refine ⟨K.averageError μ₁ μ₂, ?_, hb.trans_lt h,
    fadingDeterministic_peak μ₁ μ₂ K (FadingBroadcastCode.enforcePower_word_bound _ hp)⟩
  unfold FadingBroadcastCode.averageError FadingBroadcastCode.errorAt
  positivity

/-- The finite-book test construction applies to every strict rate pair,
including a zero weak rate. -/
theorem fading_eventually_packed {p : ℝ} (hp : 0 ≤ p)
    (hi : Integrable (fun z => ‖z‖^2) (P ∘ₘ ρ))
    (hpow : (∫ z, ‖z‖^2 ∂(P ∘ₘ ρ)) < p) (r : ℝ × ℝ)
    (hr : 0 ≤ r.1) (ht : 0 ≤ r.2)
    (hw : r.2 = 0 ∨ r.2 < (fadingAuxiliaryInformation μ₂ (ρ ⊗ₘ P)).toReal)
    (ha : r.1+r.2 < (fadingAuxiliaryInformation μ₁ ((P ∘ₘ ρ).map (fun x => (x,x)))).toReal)
    (hc : r.1+r.2 < (fadingAuxiliaryInformation μ₂ (ρ ⊗ₘ P)).toReal +
      (fadingConditionalInformation μ₁ ρ P).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ a : ℝ, 0 ≤ a ∧ a < 4*ε ∧ fadingHasPeakCode μ₁ μ₂ p r n a := by
  obtain ⟨s,_,_,h₁,h₂,h₃⟩ := fading_split_rival_counts hr ht hw ha hc
  let D := fun n => fadingMessageCount n (r.1-s)
  let C := fun n => D n * fadingMessageCount n r.2
  let S := fun n => fadingMessageCount n s
  have htests := fading_superposition_tests μ₁ μ₂ ρ P
    (fun n => C n-1) (fun n => S n-1) (fun n => (C n-1)*S n) h₁ h₂ h₃ hε
  have ho := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (fadingWordEnergy_iid_outage_of_integrable _ hi hpow)
  rw [ENNReal.toReal_zero] at ho
  filter_upwards [ho.eventually_lt_const hε,htests] with n hn ht
  exact fading_finite_packing μ₁ μ₂ ρ P hp n r (fadingMessageCount_split_le n r.1 s)
    hn ht.1 ht.2.1 ht.2.2

open Lean in
run_cmd do
  for result in #[``fading_finite_packing, ``fading_eventually_packed] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
