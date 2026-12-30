import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockNoisyEnv
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockPauli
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

open InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter

def white : Fin 4 → ℝ := fun _ => 1/4
theorem white_weights : Weights white := by
  constructor
  · intro i; norm_num [white]
  · norm_num [white,Fin.sum_univ_four]

theorem erase (A : Op Bit) : (Pauli white white_weights).out A =
    (A.trace/2) • (1 : Op Bit) := by
  rw [Noise.pauli_action]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Noise.action,white,sandwich,Fin.sum_univ_four,sigma_star,σ,pauliI,pauliX,pauliY,pauliZ,
      Matrix.mul_apply,Matrix.one_apply,Matrix.trace,Fin.sum_univ_two,Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem erase_zero {D : Op (R × Bit)} (hd : trR D = 0) :
    (Pauli white white_weights).refOut D = 0 := by
  ext ⟨r,b⟩ ⟨s,c⟩
  have hh : (piece D r s).trace = 0 := congrFun (congrFun hd r) s
  change (Pauli white white_weights).out (piece D r s) b c = 0
  rw [erase,hh,zero_div,zero_smul,Matrix.zero_apply]

theorem dilute {p q : Fin 4 → ℝ} (hp : Weights p) (hq : Weights q)
    {t : ℝ} (he : q = fun i => (1-t)*p i + t/4) (A : Op (R × Bit)) :
    (Pauli q hq).refOut A =
      ((1-t:ℝ):ℂ) • (Pauli p hp).refOut A +
      (t:ℂ) • (Pauli white white_weights).refOut A := by
  have hh (M : Op Bit) : (Pauli q hq).out M =
      ((1-t:ℝ):ℂ) • (Pauli p hp).out M +
      (t:ℂ) • (Pauli white white_weights).out M := by
    simp only [Noise.pauli_action,Noise.action,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul,smul_smul,← add_smul]
    congr 1
    simp [he,white]
    ring
  ext ⟨r,b⟩ ⟨s,c⟩
  exact congrFun (congrFun (hh (piece A r s)) b) c
end Block
open Lean in
run_cmd do
  for n in #[``Block.white, ``Block.white_weights, ``Block.erase, ``Block.erase_zero, ``Block.dilute] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
