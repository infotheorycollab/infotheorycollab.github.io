import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FinalOperationalDoF
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.NormalizedOuterTransfer

/-! This is an assembly interface; it proves neither numerical certificates nor
source-to-operational outer-bound bridges. Wang--Gou--Jafar, IEEE Trans. Inform.
Theory 60 (2014), Lemma 1, gives a three-user per-user outer bound. Liu--Yang,
arXiv:1309.6727v2 PDF, Definition 1 and Theorem 1 (24b), uses finite spatial
normalization and calls the quantity bound's domain Region II. Their rate/limit
conventions still require an explicit bridge to `EventualSymmetricOuterBound`.
The arXiv HTML endpoint presented a differently numbered text, so the exact v2
PDF is the version checked for these citations. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped Classical Topology

/-- A supplied lower certificate and operational outer bound determine the
exact sum DoF and yield symmetric rates without channel extensions. -/
theorem operational_certificate_dof {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (q : ℝ) (hcert : q ≤ envelopeDoF K M N)
    (houter : EventualSymmetricOuterBound K M N q)
    (hAJN : Ajn2022FiniteRealLayer)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    envelopeDoF K M N = q ∧
    ∀ᵐ H : ConstantMimoChannel K M N,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, symmetricRate H P (q - ε)) ∧
      (K : ℝ)*q ≤ liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop ∧
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop (𝓝 ((K : ℝ)*q)) := by
  have heq := (conditional_certificate_dof hK hM hN q hcert houter hAJN
    flag_receiver_entropy_comparison hoch fengS fengV).1
  refine ⟨heq, ?_⟩
  filter_upwards [mimo_main_dof hK hM hN hAJN hoch fengS fengV] with H hH
  simpa only [heq] using hH

/-- A normalized bound transfers to the operational certificate result when
the source inequality and the unextended-rate bridge are supplied. -/
theorem operational_certificate_dof_of_normalized_outer {K M N : ℕ}
    (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (q normalized : ℝ) (unextended : ℕ → ℝ)
    (hcert : q ≤ envelopeDoF K M N)
    (hsource : ∀ m : ℕ, 0 < m → unextended m / (m : ℝ) ≤ normalized)
    (hbound : normalized ≤ q)
    (hbridge : ∀ᵐ H : ConstantMimoChannel K M N, ∀ r : ℝ,
      (∀ᶠ P : ℝ in atTop, symmetricRate H P r) → r ≤ unextended 1)
    (hAJN : Ajn2022FiniteRealLayer)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    envelopeDoF K M N = q ∧
    ∀ᵐ H : ConstantMimoChannel K M N,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, symmetricRate H P (q - ε)) ∧
      (K : ℝ)*q ≤ liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop ∧
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop (𝓝 ((K : ℝ)*q)) :=
  operational_certificate_dof hK hM hN q hcert
    (normalized_symmetric_outer_transfer q normalized unextended hsource hbound hbridge)
    hAJN hoch fengS fengV

open Lean in
run_cmd do
  for decl in #[``operational_certificate_dof, ``operational_certificate_dof_of_normalized_outer] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
