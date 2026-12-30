import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalConverse

/-! Fano for independent messages and a randomized no-feedback encoder.
The genie reveals the first message to the second receiver. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def fadingUniform (M : ℕ) [NeZero M] : Measure (Fin M) :=
  InfoTheory.Bridge.toMeasure (InfoTheory.ProbDist.uniform : InfoTheory.ProbDist (Fin M))

instance (M : ℕ) [NeZero M] : IsProbabilityMeasure (fadingUniform M) := by
  unfold fadingUniform
  infer_instance

private theorem fadingUniform_singleton (M : ℕ) [NeZero M] (m : Fin M) :
    fadingUniform M {m} = (M : ℝ≥0∞)⁻¹ := by
  unfold fadingUniform
  rw [InfoTheory.Bridge.toMeasure_singleton]
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  simp [InfoTheory.ProbDist.uniform, one_div, ENNReal.ofReal_inv_of_pos hM]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {A B : ℕ}

/-- Input distribution given the first message. -/
noncomputable def fadingEncoderRow [NeZero B] (C : Kernel (Fin A × Fin B) X) :
    Kernel (Fin A) X :=
  ⟨fun a => C.sectR a ∘ₘ fadingUniform B, measurable_of_countable _⟩

instance [NeZero B] (C : Kernel (Fin A × Fin B) X) [IsMarkovKernel C] :
    IsMarkovKernel (fadingEncoderRow C) :=
  ⟨fun a => (inferInstance : IsProbabilityMeasure (C.sectR a ∘ₘ fadingUniform B))⟩

/-- Probability of at least one incorrect decision, averaged over independent
uniform messages, encoder randomization and the physical output pair. -/
noncomputable def fadingRandomizedError [NeZero A] [NeZero B]
    (C : Kernel (Fin A × Fin B) X) (W : Kernel X (Y × Y))
    (d : Y → Fin A) (e : Y → Fin B) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ b, (W ∘ₖ C) (a,b) {z | d z.1 ≠ a ∨ e z.2 ≠ b}
    ∂fadingUniform B ∂fadingUniform A

private theorem fadingFano_bound [NeZero A] (W : Kernel (Fin A) Y) [IsMarkovKernel W]
    (d : Y → Fin A) (hd : Measurable d) :
    ENNReal.ofReal (Real.log A) ≤ jointInformation (fadingUniform A ⊗ₘ W) +
      ENNReal.ofReal (Real.log 2) +
      (∫⁻ a, W a {y | d y ≠ a} ∂fadingUniform A) * ENNReal.ofReal (Real.log A) := by
  have hs : MeasurableSet {z : Fin A × Y | d z.2 ≠ z.1} :=
    (measurableSet_eq_fun (hd.comp measurable_snd) measurable_fst).compl
  have h := continuous_uniformMessage_fano_full (fadingUniform A ⊗ₘ W)
    (by simpa using Nat.pos_of_neZero A)
    (fun a => by rw [Measure.fst_compProd, fadingUniform_singleton, Fintype.card_fin]) d hd
  dsimp only at h
  rw [Fintype.card_fin, Measure.compProd_apply hs] at h
  refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans (add_le_add
    (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_toReal_le le_rfl)) ?_))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact mul_le_mul_left ENNReal.ofReal_toReal_le _

/-- Both Fano bounds, with the second one conditioned on the first message.
Neither message alphabet needs to have more than one element. -/
theorem fadingRandomized_genie_fano [NeZero A] [NeZero B]
    (C : Kernel (Fin A × Fin B) X) [IsMarkovKernel C]
    (W : Kernel X (Y × Y)) [IsMarkovKernel W]
    (d : Y → Fin A) (e : Y → Fin B) (hd : Measurable d) (he : Measurable e) :
    let err := fadingRandomizedError C W d e
    ENNReal.ofReal (Real.log A) ≤
        jointInformation (fadingUniform A ⊗ₘ (W.fst ∘ₖ fadingEncoderRow C)) +
        ENNReal.ofReal (Real.log 2) + err * ENNReal.ofReal (Real.log A) ∧
    ENNReal.ofReal (Real.log B) ≤
        (∫⁻ a, jointInformation (fadingUniform B ⊗ₘ (W.snd ∘ₖ C.sectR a)) ∂fadingUniform A) +
        ENNReal.ofReal (Real.log 2) + err * ENNReal.ofReal (Real.log B) := by
  intro err
  constructor
  · refine (fadingFano_bound (W.fst ∘ₖ fadingEncoderRow C) d hd).trans
      (add_le_add le_rfl (mul_le_mul_left ?_ _))
    apply lintegral_mono
    intro a
    have hs : MeasurableSet {y | d y ≠ a} := (measurableSet_eq_fun hd measurable_const).compl
    change (W.fst ∘ₘ (C.sectR a ∘ₘ fadingUniform B)) _ ≤ _
    rw [Measure.comp_assoc, Measure.bind_apply hs (Kernel.aemeasurable _)]
    apply lintegral_mono
    intro b
    change ((W.fst ∘ₖ C.sectR a) b) {y | d y ≠ a} ≤ _
    rw [← Kernel.fst_comp, Kernel.fst_apply' _ _ hs]
    change ((W ∘ₖ C) (a,b)) {z | d z.1 ≠ a} ≤ _
    exact measure_mono (fun _ h => Or.inl h)
  · let p := fun a : Fin A => ∫⁻ b, (W ∘ₖ C) (a,b) {z | d z.1 ≠ a ∨ e z.2 ≠ b}
        ∂fadingUniform B
    let I := fun a : Fin A => jointInformation (fadingUniform B ⊗ₘ (W.snd ∘ₖ C.sectR a))
    have h (a : Fin A) : ENNReal.ofReal (Real.log B) ≤
        I a + ENNReal.ofReal (Real.log 2) + p a * ENNReal.ofReal (Real.log B) := by
      refine (fadingFano_bound (W.snd ∘ₖ C.sectR a) e he).trans
        (add_le_add le_rfl (mul_le_mul_left ?_ _))
      apply lintegral_mono
      intro b
      have hs : MeasurableSet {y | e y ≠ b} := (measurableSet_eq_fun he measurable_const).compl
      change ((W.snd ∘ₖ C.sectR a) b) {y | e y ≠ b} ≤ _
      rw [← Kernel.snd_comp, Kernel.snd_apply' _ _ hs]
      change ((W ∘ₖ C) (a,b)) {z | e z.2 ≠ b} ≤ _
      exact measure_mono (fun _ h => Or.inr h)
    have hh := lintegral_mono (μ := fadingUniform A) h
    rw [lintegral_add_left (measurable_of_countable _),
      lintegral_add_left (measurable_of_countable _),
      lintegral_mul_const _ (measurable_of_countable _)] at hh
    simp only [lintegral_const, measure_univ, mul_one] at hh
    exact hh

open Lean in
run_cmd do
  for result in #[``fadingRandomized_genie_fano] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
