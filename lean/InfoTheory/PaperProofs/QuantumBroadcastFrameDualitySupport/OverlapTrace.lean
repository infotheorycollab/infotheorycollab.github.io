import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Model
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Overlap

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Ensemble
open Matrix Measured Increment Set Unitary
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {U D T : Type} [Fintype U] [Fintype D] [DecidableEq D] [Fintype T] [Nonempty T] {n : ℕ}

/-- The moment used by the classical Jensen bound is a quantum trace overlap. -/
lemma moment (E : Ensemble U D) (p : U → ℝ) (u : U) :
    (∑ i, E.profile (E.chosen p) u i * mix (E.profile (E.chosen p)) p i) =
      ∑ v, p v * (E.A u * E.A v).trace.re := by
  rw [E.diagonal]
  let V := E.chosen p
  let R : Op D := Matrix.diagonal (RCLike.ofReal ∘ (E.hermitian p).eigenvalues)
  have he : E.state p = V.val * R * star V.val := by
    rw [show E.state p = _ from (E.hermitian p).spectral_theorem,conjStarAlgAut_apply]
    rfl
  calc
    _ = (E.A u * E.state p).trace.re := by
      conv_rhs => rw [he,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
      simp [profile,readout,Matrix.trace,Matrix.diag,V,R,Matrix.mul_diagonal]
    _ = _ := by
      simp [state,Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Complex.re_sum]

theorem overlap_trace (E : Ensemble (Fin n → T) D) {p : (Fin n → T) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin n → T)) {μ : ℝ} (hμ : 0 ≤ μ)
    (hk : ∀ u v, (E.A u * E.A v).trace.re ≤ kernel μ u v) :
    E.objective p ≤ n * Real.log (1 + ((Fintype.card T : ℝ)-1)*μ) := by
  apply Measured.overlap E.model hp hμ
  intro u
  exact (E.moment p u).trans_le
    (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hk u v) (hp.1 v))

open Lean in
run_cmd do
  for n in #[``moment, ``overlap_trace] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Ensemble
end
