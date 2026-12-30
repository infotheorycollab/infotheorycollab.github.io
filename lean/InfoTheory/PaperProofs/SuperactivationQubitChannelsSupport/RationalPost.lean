import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalBloch
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchReplace

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter


namespace Noise

def action (p : Tuple) (ρ : Single) := ∑ j, (p j:ℂ) • sandwich (σ j) ρ

lemma pauli_action {p : Tuple} (hp : Weights p) (ρ : Single) :
    (Pauli p hp).out ρ = action p ρ := by
  ext i j
  simp only [Chan.out,trR,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Pauli,action,sandwich,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hh : (Real.sqrt (p k):ℂ)^2 = (p k:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hp.1 k)]
  simp only [map_mul,Complex.conj_ofReal,Fin.sum_univ_two]
  rw [← hh]
  ring

lemma action_scale (p : Tuple) (z : ℂ) (ρ : Single) :
    action p (z • ρ) = z • action p ρ := by
  rw [action,action,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sandwich,sandwich,Matrix.mul_smul,Matrix.smul_mul,smul_comm]

set_option maxHeartbeats 1800000 in
lemma action_comp (p q : Tuple) (ρ : Single) :
    action (conv p q) ρ = action q (action p ρ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [action,conv,sandwich,Fin.sum_univ_four,sigma_star,σ,pauliI,pauliX,pauliY,pauliZ,
      Matrix.mul_apply,Matrix.one_apply,Matrix.vecMul,dotProduct,Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq,show Complex.I^4 = 1 by norm_num] <;> ring

def rootBranch (q : Tuple) (j : Fin 4) := (Real.sqrt (q j):ℂ) • (1:Single)

lemma root_scale {q : Tuple} (hq : Weights q) (j : Fin 4) (ρ : Single) :
    rootBranch q j * ρ * (rootBranch q j)ᴴ = (q j:ℂ) • ρ := by
  rw [rootBranch,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,
    ← Complex.ofReal_mul,Real.mul_self_sqrt (hq.1 j)]

lemma rule_post {p q r : Tuple} (hp : Weights p) (hq : Weights q) (hr : Weights r)
    (he : conv p q = r) : BranchRule (Pauli r hr) (Pauli p hp) (rootBranch q) σ := by
  intro ρ
  rw [pauli_action,← he,action_comp,action]
  apply Finset.sum_congr rfl
  intro j _
  rw [root_scale hq,pauli_action,action_scale,Matrix.mul_smul,Matrix.smul_mul,sandwich]

lemma dom_post {p q r : Tuple} (hp : Weights p) (hq : Weights q) (hr : Weights r)
    (he : conv p q = r) : Dom (Pauli r hr) (Pauli p hp) := by
  apply rank_Dom _ _
  refine complete_rank _ _ (rootBranch q) σ (rule_post hp hq hr he) (fun i => by rw [sigma_star,sigma_sq])

end Noise

open Lean in
run_cmd do
  for n in #[``Noise.pauli_action, ``Noise.action_scale, ``Noise.action_comp, ``Noise.root_scale, ``Noise.dom_post, ``Noise.rule_post] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
