import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Embed
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Entropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma swap_mul {Z : Type} (M : Matrix (A × B) (C × D) ℂ) (N : Matrix (C × D) Z ℂ)
    (f : X → Z) : (M*N).submatrix Prod.swap f =
      M.submatrix Prod.swap Prod.swap * N.submatrix Prod.swap f := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Prod.swap_prod_mk]
  exact Finset.sum_comm

lemma trL_iso (P : Matrix C A ℂ) (Q : Matrix D B ℂ) (h : Pᴴ * P = 1)
    (ρ : Op (A × B)) : trL ((P ⊗ₖ Q) * ρ * (P ⊗ₖ Q)ᴴ) = Q * trL ρ * Qᴴ := by
  change trR (((P ⊗ₖ Q) * ρ * (P ⊗ₖ Q)ᴴ).submatrix Prod.swap Prod.swap) =
    Q * trR (ρ.submatrix Prod.swap Prod.swap) * Qᴴ
  rw [swap_mul,swap_mul, show (P ⊗ₖ Q).submatrix Prod.swap Prod.swap = Q ⊗ₖ P by
    ext ⟨i,j⟩ ⟨k,l⟩; simp [mul_comm],
    show (P ⊗ₖ Q)ᴴ.submatrix Prod.swap Prod.swap = (Q ⊗ₖ P)ᴴ by
      ext ⟨i,j⟩ ⟨k,l⟩; simp [mul_comm]]
  exact trR_iso _ _ h _

structure Simulation (N : Chan X A B) (L : Chan Y C D)
    (J : Matrix Y X ℂ) (P : Matrix C A ℂ) (Q : Matrix D B ℂ) : Prop where
  input : Jᴴ * J = 1
  receiver : Pᴴ * P = 1
  environment : Qᴴ * Q = 1
  amplitudes : L.V * J = (P ⊗ₖ Q) * N.V

variable {N : Chan X A B} {L : Chan Y C D} {J : Matrix Y X ℂ}
    {P : Matrix C A ℂ} {Q : Matrix D B ℂ}

lemma Simulation.joint (h : Simulation N L J P Q) (ρ : Op X) :
    L.V * (J * ρ * Jᴴ) * L.Vᴴ =
      (P ⊗ₖ Q) * (N.V * ρ * N.Vᴴ) * (P ⊗ₖ Q)ᴴ := by
  have he := congrArg (fun M => M * ρ * Mᴴ) h.amplitudes
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using he

lemma Simulation.out (h : Simulation N L J P Q) (ρ : Op X) :
    L.out (J * ρ * Jᴴ) = P * N.out ρ * Pᴴ := by
  rw [Chan.out,h.joint,trR_iso _ _ h.environment]
  rfl

lemma Simulation.env (h : Simulation N L J P Q) (ρ : Op X) :
    L.env (J * ρ * Jᴴ) = Q * N.env ρ * Qᴴ := by
  rw [Chan.env,h.joint,trL_iso _ _ h.receiver]
  rfl

lemma Simulation.ic (h : Simulation N L J P Q) (ρ : Op X) :
    L.ic (J * ρ * Jᴴ) = N.ic ρ := by
  rw [Chan.ic,h.out,h.env,S_iso _ h.receiver,S_iso _ h.environment]
  rfl


open Lean in
run_cmd do
  for n in #[``swap_mul, ``trL_iso, ``Simulation, ``Simulation.joint, ``Simulation.out, ``Simulation.env, ``Simulation.ic] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
