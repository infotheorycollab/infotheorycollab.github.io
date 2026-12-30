import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalPost
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Damping

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter


def depolWeights (p : ℝ) : Noise.Tuple := ![1-p,p/3,p/3,p/3]

lemma depolWeights_spec (p : ℝ) (hp : p ∈ Set.Icc 0 (1/4 : ℝ)) :
    Weights (depolWeights p) := by
  constructor
  · intro i
    fin_cases i <;> simp [depolWeights] <;> linarith [hp.1,hp.2]
  · simp [depolWeights,Fin.sum_univ_four]
    ring

def depol (p : ℝ) (hp : p ∈ Set.Icc 0 (1/4 : ℝ)) : Chan Bit Bit (Fin 4) :=
  Pauli (depolWeights p) (depolWeights_spec p hp)

lemma depol_out (p : ℝ) (hp : p ∈ Set.Icc 0 (1/4 : ℝ)) (ρ : Single) :
    (depol p hp).out ρ = depolarizingApply p ρ := by
  rw [depol,Noise.pauli_action,Noise.action,Fin.sum_univ_four]
  simp only [sandwich,sigma_star]
  simp [depolWeights,σ,pauliI,depolarizingApply,smul_add,add_assoc]

theorem depol_dom {p r : ℝ} (hp : p ∈ Set.Icc 0 (1/4 : ℝ))
    (hr : r ∈ Set.Icc 0 (1/4 : ℝ)) (hpr : p ≤ r) :
    Dom (depol r hr) (depol p hp) := by
  have hd : 0 < 3-4*p := by linarith [hp.2]
  let t := 3*(r-p)/(3-4*p)
  have ht : t ∈ Set.Icc 0 (1/4 : ℝ) := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hpr)) hd.le,?_⟩
    rw [show t = 3*(r-p)/(3-4*p) by rfl,div_le_iff₀ hd]
    linarith [hp.1,hr.2]
  apply Noise.dom_post (depolWeights_spec p hp) (depolWeights_spec t ht)
    (depolWeights_spec r hr)
  have e : (3-4*p)*t = 3*(r-p) := mul_div_cancel₀ _ hd.ne'
  funext i
  fin_cases i <;> simp [Noise.conv,depolWeights]
  · linear_combination - e/3
  all_goals linear_combination e/9

open Lean in
run_cmd do
  for n in #[``depolWeights_spec, ``depol, ``depol_out, ``depol_dom] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
