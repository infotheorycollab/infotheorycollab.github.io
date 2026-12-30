import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieBell

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



def amp (p : Four → ℝ) (i : Four) := Real.sqrt (p i)

def prob (h z : Four → ℝ) : Four → ℝ :=
  ![h 0^2*z 0+h 1^2*z 1+h 2^2*z 2+h 3^2*z 3,
    h 1^2*z 0+h 0^2*z 1+h 3^2*z 2+h 2^2*z 3,
    h 2^2*z 0+h 3^2*z 1+h 0^2*z 2+h 1^2*z 3,
    h 3^2*z 0+h 2^2*z 1+h 1^2*z 2+h 0^2*z 3]

lemma prob_pos {h z : Four → ℝ} (hh : ∀ i, 0 < h i) (hz : ∀ i, 0 < z i) :
    ∀ i, 0 < prob h z i := by
  intro i
  have h₀ := hh 0
  have h₁ := hh 1
  have h₂ := hh 2
  have h₃ := hh 3
  have z₀ := hz 0
  have z₁ := hz 1
  have z₂ := hz 2
  have z₃ := hz 3
  fin_cases i <;> simp [prob] <;> positivity

set_option maxHeartbeats 3100000 in
lemma receiver {p : Four → ℝ} (hp : Weights p) (z : Four → ℝ) :
    (Pauli p hp).refOut (rho z) = rho (prob (amp p) z) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Chan.refOut,extend,Chan.out,trR,Pauli,rho,prob,amp,Fin.sum_univ_four,
      Matrix.mul_apply,bell_apply,σ,pauliI,pauliX,pauliY,pauliZ,Matrix.one_apply,
      Complex.star_def] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

open Lean in
run_cmd do
  for n in #[``amp, ``prob_pos, ``receiver] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
