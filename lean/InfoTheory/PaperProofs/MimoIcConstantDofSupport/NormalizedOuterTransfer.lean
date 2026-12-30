import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalCertificateDoF

/-! Transfer of a spatially normalized symmetric outer bound. Liu--Yang,
 arXiv:1309.6727v2, Definition 1 and Theorem 1 (24b), use a maximum over
 positive spatial multipliers. The connection from their achievable-rate
 convention to `symmetricRate` is an explicit premise below; it is not
 asserted to have been verified in Lean. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped Classical Topology

/-- Taking spatial multiplier one transfers a normalized upper bound to the
unextended operational rate, provided the source/model bridge is supplied. -/
theorem normalized_symmetric_outer_transfer {K M N : ℕ} (q normalized : ℝ)
    (unextended : ℕ → ℝ)
    (hsource : ∀ m : ℕ, 0 < m → unextended m / (m : ℝ) ≤ normalized)
    (hbound : normalized ≤ q)
    (hbridge : ∀ᵐ H : ConstantMimoChannel K M N, ∀ r : ℝ,
      (∀ᶠ P : ℝ in atTop, symmetricRate H P r) → r ≤ unextended 1) :
    EventualSymmetricOuterBound K M N q := by
  have hone : unextended 1 ≤ q := by
    have h := hsource 1 (by omega)
    simpa using h.trans hbound
  filter_upwards [hbridge] with H hH r hr
  exact (hH r hr).trans hone

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``normalized_symmetric_outer_transfer).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "normalized_symmetric_outer_transfer depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
