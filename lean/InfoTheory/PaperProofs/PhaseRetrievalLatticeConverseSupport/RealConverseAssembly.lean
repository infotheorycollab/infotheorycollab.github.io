import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealConverse
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The counting-measure likelihood-ratio argument for the real strong converse.
    The reference marginal can consist of both the design and the folded amplitudes. -/
theorem real_square_converse_likelihood_ratio {Ω : Type*} [MeasurableSpace Ω] {d M r : ℕ}
    (μ : Measure (Ω × (Fin d → Fin 2))) (q : Measure Ω) [IsProbabilityMeasure q]
    (decoderSigns : Ω → Fin M → Fin d → Fin 2) (hdec : Measurable decoderSigns)
    {good success : Set (Ω × (Fin d → Fin 2))} (hgood : MeasurableSet good)
    {ρ C : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1 / 2) (hr : (r : ℝ) ≤ ρ * d)
    (hdom : μ.restrict good ≤ ENNReal.ofReal C • (q.prod Measure.count))
    (hcover : ∀ p ∈ good ∩ success, p.2 ∈ realDecoderList (decoderSigns p.1) r) :
    μ success ≤ μ goodᶜ + ENNReal.ofReal (C * (2 * M * Real.exp (d * binaryEntropyNats ρ))) := by
  classical
  let T : Set (Ω × (Fin d → Fin 2)) :=
    {p | p.2 ∈ realDecoderList (decoderSigns p.1) r}
  have hT : MeasurableSet T := by
    let U : Set ((Fin M → Fin d → Fin 2) × (Fin d → Fin 2)) :=
      {p | p.2 ∈ realDecoderList p.1 r}
    exact (hdec.comp measurable_fst |>.prodMk measurable_snd) (Set.toFinite U).measurableSet
  have hp : q.prod Measure.count T ≤ ENNReal.ofReal (2 * M * Real.exp (d * binaryEntropyNats ρ)) := by
    rw [Measure.prod_apply hT]
    let c := ENNReal.ofReal (2 * (M : ℝ) * Real.exp (d * binaryEntropyNats ρ))
    calc
      _ ≤ ∫⁻ _x, c ∂q := by
        apply lintegral_mono
        intro x
        have hT' : Prod.mk x ⁻¹' T = (realDecoderList (decoderSigns x) r : Set (Fin d → Fin 2)) := rfl
        change Measure.count (Prod.mk x ⁻¹' T) ≤ c
        rw [hT', Measure.count_apply_finset, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (realDecoderList_card_le (decoderSigns x) hρ₀ hρ₁ hr)
      _ = _ := by simp [c]

  have hsuccess : success ⊆ goodᶜ ∪ (T ∩ good) := by
    intro p hsuccess
    by_cases h : p ∈ good
    · exact Or.inr ⟨hcover p ⟨h, hsuccess⟩, h⟩
    · exact Or.inl h
  have hnonneg : 0 ≤ 2 * (M : ℝ) * Real.exp (d * binaryEntropyNats ρ) := by positivity
  calc
    _ ≤ μ goodᶜ + μ (T ∩ good) := (measure_mono hsuccess).trans (measure_union_le _ _)
    _ = μ goodᶜ + μ.restrict good T := by rw [Measure.restrict_apply hT]
    _ ≤ μ goodᶜ + (ENNReal.ofReal C • q.prod Measure.count) T :=
      add_le_add_right (hdom T) _
    _ ≤ _ := by
      rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul' hnonneg]
      gcongr

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
