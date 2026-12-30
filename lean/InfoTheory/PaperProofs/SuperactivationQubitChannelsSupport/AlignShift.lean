import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.AlignRoot
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalPost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open Filter
variable {p : Noise.Tuple}

def pointWeight (j : Fin 4) : Noise.Tuple := fun i => if j=i then 1 else 0

def shifted (j : Fin 4) (p : Noise.Tuple) := Noise.conv p (pointWeight j)

lemma shift_zero (j : Fin 4) (p : Noise.Tuple) : shifted j p 0 = p j := by
  fin_cases j <;> simp [shifted,Noise.conv,pointWeight]

lemma shift_valid (j : Fin 4) (hp : Weights p) : Weights (shifted j p) := by
  constructor
  · intro i
    fin_cases j <;> fin_cases i <;> simp [shifted,Noise.conv,pointWeight,hp.1]
  have hs := hp.2
  rw [Fin.sum_univ_four] at hs
  fin_cases j <;> simp [shifted,Noise.conv,pointWeight,Fin.sum_univ_four] <;> linarith

lemma shift_functional (j : Fin 4) (hp : Weights p) :
    f (Tie.rho (shifted j p)) = f (Tie.rho p) := by
  rw [chen_bell hp,chen_bell (shift_valid j hp)]
  fin_cases j <;> simp [shifted,Noise.conv,pointWeight,Fin.sum_univ_four,Fin.prod_univ_four,
    mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm]

lemma shift_commute (j : Fin 4) (p : Noise.Tuple) (t : ℝ) :
    (fun i => (1-t)*shifted j p i+t/4) = shifted j (fun i => (1-t)*p i+t/4) := by
  funext i
  fin_cases j <;> fin_cases i <;> simp [shifted,Noise.conv,pointWeight]

set_option maxHeartbeats 800000 in
lemma shift_margin (c : Chen) (j : Fin 4) (hp : Weights p) :
    margin (Tie.rho (shifted j p)) = margin (Tie.rho p) := by
  have hs {q : Noise.Tuple} (hq : Weights q) : IsState (Tie.rho q) := by
    rw [← Noise.choi_rho hq]; exact Chan.choi_state _
  unfold margin
  apply congrArg sInf
  apply Set.ext
  intro t
  simp only [Set.mem_setOf_eq]
  apply and_congr_right
  intro ht
  rw [c.criterion _ (mix_state (hs (shift_valid j hp)) ht),c.criterion _ (mix_state (hs hp) ht),
      mix_bell,mix_bell,shift_commute,shift_functional _ (mix_weights hp ht)]

lemma shift_action (j : Fin 4) (hp : Weights p) (ρ : Single) :
    (Pauli _ (shift_valid j hp)).out ρ = σ j * (Pauli _ hp).out ρ * (σ j)ᴴ := by
  rw [Noise.pauli_action,shifted,Noise.action_comp,Noise.pauli_action]
  simp [Noise.action,pointWeight,ite_smul,sandwich]


open Lean in
run_cmd do
  for n in #[``pointWeight, ``shifted, ``shift_zero, ``shift_valid, ``shift_functional, ``shift_commute, ``shift_margin, ``shift_action] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
