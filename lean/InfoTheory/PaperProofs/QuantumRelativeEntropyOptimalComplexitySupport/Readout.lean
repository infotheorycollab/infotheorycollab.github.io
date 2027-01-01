import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Transform
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Truncation

/-! The same physical circuit works for all inputs, all normalized
windows with the cutoff guarantee, and all final readout contractions. -/
noncomputable section
open Matrix Real Finset InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Recovery (Op)
open Batch
variable {d : ℕ} {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {j : Fin d × E} {L Φ δ : ℝ}

set_option maxHeartbeats 900000 in
theorem readout [Nonempty I] (hL : 0 < L) (X : I → Mat d)
    (hx : ∀ i, (X i).IsHermitian) (ht : ParityTransform (point (I:=I) j))
    {m n : ℕ} (C : Approx (fun x => cos (Φ*x)) m (δ/96))
    (S : Approx (fun x => sin (Φ*x)) n (δ/96))
    (hp : 0 < δ) (hd : δ ≤ 1) :
    ∃ F : (Unit → Op (Fin d × E)) → Op (Bool × Bool × flag d E I),
      Circuit Unit (Fin d × E) (6*(n+m)) F ∧
      ∀ (u : Oracle d E j) (w : I → ℂ), (∑ i, ‖w i‖^2) = 1 →
        (∑ i, if L ≤ ‖X i‖ then ‖w i‖^2 else 0) ≤ (δ/12)^2/2 →
        ∀ {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J (Bool × Bool × flag d E I) ℂ), ‖M‖ ≤ 1 →
        let V := inject (extra (extra (point (I:=I) j)))
        let z := fun i => Window.z (Φ*((X i*u.state.mat).trace.re/L))
        ‖M*(F (fun _ => u.gate)*V*ket w)‖^2 ≤
          2*‖M*(V*diagonal z*ket w)‖^2 + δ/8 := by
  obtain ⟨F,hF,he⟩ := phase_circuit hL X hx ht C S (by linarith)
  refine ⟨F,hF,?_⟩
  intro u w hw hb J _ _ M hm V z
  let f := fun i => Window.z (Φ*(if ‖X i‖ ≤ L then (X i*u.state.mat).trace.re/L else 0))
  apply event_loss M hm _ hd
  apply superposition (inject_ok _) _ w f z hw (fun i => Window.norm_z _)
    (fun i => Window.norm_z _) (fun i => L ≤ ‖X i‖) _ (by positivity) hb
  · exact (he u).trans (by linarith)
  intro i hi
  simp [f,z,(not_le.mp hi).le]
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
