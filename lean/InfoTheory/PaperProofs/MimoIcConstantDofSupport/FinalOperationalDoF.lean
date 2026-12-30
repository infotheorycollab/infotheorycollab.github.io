import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FlagReceiverComparisonProof
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Configuration
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators Topology
/-- The generic converse holds for every direct-link array. -/
theorem mimo_generic_upper_dof {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hAJN : Ajn2022FiniteRealLayer) (Hc : CrossArray K M N)
    (hg : crossMaps Hc ∉ exceptionalCrossLinks K M N) (Hd : DirectArray K M N) :
    limsup (fun P : ℝ => mimoSumCapacity ((splitChannel K M N).symm (Hc,Hd)) P / Real.log P) atTop ≤
      K * envelopeDoF K M N :=
  conditional_generic_upper_dof hK hM hN hAJN flag_receiver_entropy_comparison Hc hg Hd

/-- Almost-everywhere achievability and exact operational DoF. -/
theorem mimo_main_dof {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hAJN : Ajn2022FiniteRealLayer)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    ∀ᵐ H : ConstantMimoChannel K M N,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, symmetricRate H P (envelopeDoF K M N - ε)) ∧
      (K : ℝ)*envelopeDoF K M N ≤ liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop ∧
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop (𝓝 ((K : ℝ)*envelopeDoF K M N)) :=
  conditional_main_dof hK hM hN hAJN flag_receiver_entropy_comparison hoch fengS fengV

/-- Two-user specialization of the operational DoF. -/
theorem mimo_two_user_dof {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hAJN : Ajn2022FiniteRealLayer)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    ∀ᵐ H : ConstantMimoChannel 2 M N,
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop
        (𝓝 (min (2*(M : ℝ)) (min (2*(N : ℝ)) (max (M : ℝ) N)))) :=
  conditional_two_user_dof hM hN hAJN flag_receiver_entropy_comparison hoch fengS fengV

/-- Algebraic exceptional set, its uniform converse, and almost-everywhere operational achievability. -/
theorem mimo_main_dof_with_exceptional_locus {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hAJN : Ajn2022FiniteRealLayer)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    AlgebraicSet (crossMaps ⁻¹' exceptionalCrossLinks K M N) ∧
    crossMaps ⁻¹' exceptionalCrossLinks K M N ≠ univ ∧
    (∀ Hc : CrossArray K M N, crossMaps Hc ∉ exceptionalCrossLinks K M N → ∀ Hd : DirectArray K M N,
      limsup (fun P : ℝ => mimoSumCapacity ((splitChannel K M N).symm (Hc,Hd)) P / Real.log P) atTop ≤ K * envelopeDoF K M N) ∧
    (∀ᵐ H : ConstantMimoChannel K M N,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, symmetricRate H P (envelopeDoF K M N - ε)) ∧
      (K : ℝ)*envelopeDoF K M N ≤ liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop ∧
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop (𝓝 ((K : ℝ)*envelopeDoF K M N))) := by
  refine ⟨(generic_exceptional_locus K M N).1, (generic_exceptional_locus K M N).2.1, ?_, ?_⟩
  · exact fun Hc hg Hd => mimo_generic_upper_dof hK hM hN hAJN Hc hg Hd
  · exact mimo_main_dof hK hM hN hAJN hoch fengS fengV
open Lean in
run_cmd do
  for decl in #[``mimo_generic_upper_dof, ``mimo_main_dof, ``mimo_two_user_dof, ``mimo_main_dof_with_exceptional_locus] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
