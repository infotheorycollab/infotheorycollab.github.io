import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockMaximum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

theorem project_trace {V : Matrix J I ℂ} (hv : Vᴴ * V = 1)
    {W : Op J} (hw : W.PosSemidef) :
    (Vᴴ * W * V).trace.re ≤ W.trace.re := by
  let P := V*Vᴴ
  have hp : Pᴴ = P := by simp [P]
  have hid : P*P=P := by
    unfold P
    rw [← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ V,hv,Matrix.mul_one]
  have ht := (Complex.nonneg_iff.mp (hw.mul_mul_conjTranspose_same (1-P)).trace_nonneg).1
  rw [conjTranspose_sub,conjTranspose_one,hp,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,trace_sub,trace_sub,trace_sub,
    trace_mul_cycle P W P,hid,trace_mul_comm W P,Complex.sub_re,Complex.sub_re,
    Complex.sub_re] at ht
  rw [trace_mul_cycle]
  change (P*W).trace.re ≤ _
  linarith

theorem compress_score {V : Matrix J I ℂ} (hv : Vᴴ*V = 1) {W : Op I}
    (hw : W.PosSemidef) (D : Op I) {G : Op J} (hg : G.IsHermitian) :
    score (V*W*Vᴴ) (V*D*Vᴴ) G ≤ score W D (Vᴴ*G*V) := by
  have hp := (hw.mul_mul_conjTranspose_same V).mul_mul_conjTranspose_same G
  rw [hg.eq] at hp
  have hl := project_trace hv hp
  have he : (V*D*Vᴴ*G).trace = (D*(Vᴴ*G*V)).trace := by
    rw [Matrix.mul_assoc V D,Matrix.mul_assoc V,trace_mul_comm V]
    simp only [Matrix.mul_assoc]
  have hk : Vᴴ * (G * (V*W*Vᴴ) * G) * V = (Vᴴ*G*V)*W*(Vᴴ*G*V) := by
    simp only [Matrix.mul_assoc]
  rw [hk] at hl
  rw [score,score,he]
  exact sub_le_sub_left hl _

end Block
open Lean in
run_cmd do
  for n in #[``Block.project_trace, ``Block.compress_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
