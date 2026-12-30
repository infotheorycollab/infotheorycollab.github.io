import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockFaithful
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalPost
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieEnvironment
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
variable [Nonempty I] [Nonempty J] [Nonempty L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

open InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter

theorem complement (N : Chan X B E) :
    N.compl.out = N.env := by
  funext ρ
  ext i j
  simp [Chan.compl,Chan.out,Chan.env,trL,trR,Matrix.mul_apply]

theorem unital {p : Fin 4 → ℝ} (hp : Weights p) :
    (Pauli p hp).out 1 = 1 := by
  rw [Noise.pauli_action,Noise.action]
  simp only [sandwich,Matrix.mul_one,sigma_star,sigma_sq,← Finset.sum_smul,
    ← Complex.ofReal_sum,hp.2,Complex.ofReal_one,one_smul]

theorem sigma_trace (i j : Fin 4) :
    (σ j * σ i).trace = if i=j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [σ,pauliI,pauliX,pauliY,pauliZ,Matrix.one_apply,Matrix.mul_apply,
      Matrix.trace,Fin.sum_univ_two,Complex.I_sq]

theorem env_one {p : Fin 4 → ℝ} (hp : Weights p) :
    (Pauli p hp).env 1 = diagonal (fun i => ((2*p i:ℝ):ℂ)) := by
  ext i j
  rw [Tie.env_entry hp,Matrix.mul_one,sigma_trace,diagonal_apply]
  split
  · subst j
    rw [Tie.amp,← Complex.ofReal_mul,Real.mul_self_sqrt (hp.1 i)]
    push_cast
    ring
  · rw [mul_zero]

theorem env_full {p : Fin 4 → ℝ} (hp : Weights p) (h : ∀ i, 0 < p i) :
    ((Pauli p hp).compl.out 1).PosDef := by
  rw [complement,env_one hp]
  exact PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (mul_pos zero_lt_two (h i)))

end Block
open Lean in
run_cmd do
  for n in #[``Block.complement, ``Block.unital, ``Block.sigma_trace, ``Block.env_one, ``Block.env_full] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
