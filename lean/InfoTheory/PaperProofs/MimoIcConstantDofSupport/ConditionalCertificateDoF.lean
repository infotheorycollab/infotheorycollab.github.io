import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalOperationalDoF

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped Classical Topology

/-- An operational symmetric outer bound: every rate achievable eventually
at high power has prelog at most `q`. This is an explicit premise, not a
formalization of a published bound. -/
def EventualSymmetricOuterBound (K M N : ℕ) (q : ℝ) : Prop :=
  ∀ᵐ H : ConstantMimoChannel K M N, ∀ r : ℝ,
    (∀ᶠ P : ℝ in atTop, symmetricRate H P r) → r ≤ q

/-- Assembly interface for an exact arithmetic lower certificate and an
operational symmetric outer bound. The certificate and the outer bound must
be supplied separately for each antenna configuration. -/
theorem conditional_certificate_dof {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (q : ℝ) (hcert : q ≤ envelopeDoF K M N)
    (houter : EventualSymmetricOuterBound K M N q)
    (hAJN : Ajn2022FiniteRealLayer) (hcompare : FlagReceiverEntropyComparison K M N)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    envelopeDoF K M N = q ∧
    ∀ᵐ H : ConstantMimoChannel K M N,
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop (𝓝 ((K : ℝ)*q)) := by
  have hm := conditional_main_dof hK hM hN hAJN hcompare hoch fengS fengV
  have hd : envelopeDoF K M N ≤ q := by
    obtain ⟨H,hH,ho⟩ := (hm.and houter).exists
    by_contra hn
    have he : 0 < (envelopeDoF K M N - q)/2 := by linarith
    have hv := ho _ (hH.1 _ he)
    linarith
  have heq : envelopeDoF K M N = q := le_antisymm hd hcert
  refine ⟨heq, ?_⟩
  filter_upwards [hm] with H hH
  simpa only [heq] using hH.2.2

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditional_certificate_dof).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditional_certificate_dof depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
