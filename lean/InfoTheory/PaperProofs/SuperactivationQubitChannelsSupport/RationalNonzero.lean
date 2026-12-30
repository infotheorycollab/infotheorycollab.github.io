import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalBloch
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieBell
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterReduction

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter


namespace Noise

lemma choi_rho {p : Tuple} (hp : Weights p) : (Pauli p hp).choi = Tie.rho p :=
  pauli_choi p hp

lemma nonAD_iff (c : Chen) (d : ChoiAD) {p : Tuple} (hp : Weights p) :
    ¬ (Pauli p hp).AD ↔ f (Tie.rho p) < 0 := by
  rw [d (Pauli p hp),c.criterion _ (Pauli p hp).choi_state,choi_rho,not_le]

lemma bloch_zero {p : Tuple} (hp : Weights p) {j : Fin 3} (hj : bloch p j = 0) :
    ∀ i, p i ≤ 1/2 := by
  have h := hp.2
  rw [Fin.sum_univ_four] at h
  intro i
  fin_cases i <;> fin_cases j <;> simp [bloch] at hj ⊢ <;>
    linarith [hp.1 0,hp.1 1,hp.1 2,hp.1 3]

lemma small_weights {p : Tuple} (hp : Weights p) (h : ∀ i, p i ≤ 1/2) :
    0 ≤ f (Tie.rho p) := by
  have hs : ∑ i, p i * p i ≤ 1/2 := by
    calc
      _ ≤ ∑ i, p i * (1/2) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (h i) (hp.1 i)
      _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]
  have hl := (Tie.rho_marginals p).2
  rw [hp.2,Complex.ofReal_one,one_div] at hl
  have ht : (trL (Tie.rho p)*trL (Tie.rho p)).trace = ((1/2:ℝ):ℂ) := by
    rw [hl,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,trace_smul,trace_smul,trace_one]
    norm_num [Qb]
  rw [f,ht,Tie.rho_mul,Tie.rho_trace,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  exact add_nonneg (sub_nonneg.mpr hs) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

lemma bloch_ne {p : Tuple} (hp : Weights p) (hn : f (Tie.rho p) < 0) :
    ∀ i, bloch p i ≠ 0 := fun i hi => hn.not_ge (small_weights hp (bloch_zero hp hi))

end Noise

open Lean in
run_cmd do
  for n in #[``Noise.choi_rho, ``Noise.nonAD_iff, ``Noise.bloch_zero, ``Noise.small_weights, ``Noise.bloch_ne] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
