import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PeakConverse

/-! Deterministic codes in the operational region with a stochastic encoder. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {A B n : ℕ} [NeZero A] [NeZero B]

private theorem uniform_real (f : Fin A → ℝ≥0∞) (h : ∀ a, f a ≤ 1) :
    (∫⁻ a, f a ∂fadingUniform A).toReal = (∑ a, (f a).toReal) / (A : ℝ) := by
  rw [fadingUniform_mean, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun a _ => (h a).trans_lt ENNReal.one_lt_top |>.ne)]

private theorem uniform_pair_real (f : Fin A → Fin B → ℝ≥0∞) (h : ∀ a b, f a b ≤ 1) :
    (∫⁻ a, ∫⁻ b, f a b ∂fadingUniform B ∂fadingUniform A).toReal =
      (∑ m : Fin A × Fin B, (f m.1 m.2).toReal) / ((A*B : ℕ) : ℝ) := by
  have hb (a : Fin A) : (∫⁻ b, f a b ∂fadingUniform B) ≤ 1 := by
    simpa using lintegral_mono (μ := fadingUniform B) (h a)
  rw [uniform_real _ hb, Fintype.sum_prod_type, Nat.cast_mul]
  simp_rw [uniform_real (f _) (h _)]
  rw [← Finset.sum_div]
  ring

/-- Average union error under a deterministic code is precisely the
error of its Dirac encoder kernel in the operational model. -/
theorem fadingDeterministic_error (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (D : FadingBroadcastCode n A B) :
    (fadingRandomizedError (Kernel.deterministic D.encode (measurable_of_countable _))
      (fadingBroadcastWordKernel μ₁ μ₂) D.decode₁ D.decode₂).toReal =
      D.averageError μ₁ μ₂ := by
  unfold fadingRandomizedError
  rw [Kernel.comp_deterministic_eq_comap]
  rw [uniform_pair_real _ (fun _ _ => prob_le_one)]
  simp only [Kernel.comap_apply, fadingBroadcastWordKernel_apply,
    FadingBroadcastCode.averageError, FadingBroadcastCode.errorAt]

/-- A code with the exact ceiling counts and pointwise word cap is a
valid witness to the almost-sure peak-power definition. -/
theorem fadingDeterministic_peak (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {p : ℝ} {r : ℝ × ℝ}
    (D : FadingBroadcastCode n (fadingMessageCount n r.1) (fadingMessageCount n r.2))
    (h : ∀ m, fadingWordEnergy (D.encode m) ≤ (n : ℝ)*p) :
    fadingHasPeakCode μ₁ μ₂ p r n (D.averageError μ₁ μ₂) := by
  refine ⟨Kernel.deterministic D.encode (measurable_of_countable _), D.decode₁, D.decode₂,
    inferInstance, D.measurable_decode₁, D.measurable_decode₂, ?_,
    (fadingDeterministic_error μ₁ μ₂ D).symm⟩
  have hm : MeasurableSet {x : Fin n → ℂ | fadingWordEnergy x ≤ (n : ℝ)*p} :=
    measurableSet_le (fadingWordEnergy_measurable n) measurable_const
  apply Measure.ae_comp_of_ae_ae hm
  refine Filter.Eventually.of_forall fun b => ?_
  apply Measure.ae_comp_of_ae_ae hm
  refine Filter.Eventually.of_forall fun a => ?_
  change ∀ᵐ z ∂Measure.dirac (D.encode (a,b)), fadingWordEnergy z ≤ (n : ℝ)*p
  exact (ae_dirac_iff hm).mpr (h (a,b))

open Lean in
run_cmd do
  for result in #[``fadingDeterministic_error, ``fadingDeterministic_peak] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
