import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieControl
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieReceiver
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterAxes

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



def chi (k i : Four) : ℝ := if k=0 ∨ i=0 ∨ k=i then 1 else -1

def entry (h z : Four → ℝ) (i j : Four) : ℝ :=
  h i * h j * (∑ k, z k * (chi k i * chi k j)) / 2

def envMat (h z : Four → ℝ) : Small := Matrix.of fun i j => (entry h z i j : ℂ)

lemma sigma_conj (i : Four) (r s : Qb) : conj (σ i r s) = σ i s r := by
  simpa using congrArg (fun A : Single => A s r) (sigma_star i)

lemma env_entry {p : Four → ℝ} (hp : Weights p) (Z : Single) (i j : Four) :
    (Pauli p hp).env Z i j =
      (amp p i:ℂ) * (amp p j:ℂ) * (σ j * σ i * Z).trace := by
  simp [Chan.env,trL,Pauli,amp,Matrix.mul_apply,Matrix.trace,Complex.star_def,sigma_conj]
  ring

lemma slice_bell (M : Single) (k : Four) (r s : Qb) :
    (M * sl (bell k) r s).trace = (σ k * M * σ k) s r / 2 := by
  simp [Matrix.trace,Matrix.mul_apply,sl,bell_apply,sigma_conj]
  ring

lemma cross_sigma (k i j : Four) :
    σ k * (σ j * σ i) * σ k = ((chi k i:ℂ)*(chi k j:ℂ)) • (σ j * σ i) := by
  have comm (l : Four) : σ l * σ k = (chi k l:ℂ) • (σ k * σ l) := by
    simpa [chi,apply_ite Complex.ofReal] using sigma_sign k l
  rw [Matrix.mul_assoc,Matrix.mul_assoc (σ j),comm i,Matrix.mul_smul,← Matrix.mul_assoc (σ j),
    comm j,Matrix.smul_mul,smul_smul,Matrix.mul_smul,← Matrix.mul_assoc (σ k),
    ← Matrix.mul_assoc (σ k),sigma_sq,Matrix.one_mul]

lemma slice_rho (z : Four → ℝ) (i j : Four) (r s : Qb) :
    ((σ j * σ i) * sl (rho z) r s).trace =
      (∑ k, (z k:ℂ) * ((chi k i:ℂ) * (chi k j:ℂ))) * (σ j * σ i) s r / 2 := by
  have hs : sl (rho z) r s = ∑ k, (z k:ℂ) • sl (bell k) r s := by
    ext
    simp [rho,Matrix.sum_apply,sl]
  rw [hs,Matrix.mul_sum,trace_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,slice_bell,cross_sigma,
    Matrix.smul_apply,smul_eq_mul]
  ring

lemma environment {p : Four → ℝ} (hp : Weights p) (z : Four → ℝ) :
    (Pauli p hp).refEnv (rho z) = rep (envMat (amp p) z) := by
  ext ⟨r,i⟩ ⟨s,j⟩
  change (Pauli p hp).env (sl (rho z) r s) i j =
    (control * ((1:Single) ⊗ₖ envMat (amp p) z) * control) (r,i) (s,j)
  rw [env_entry,slice_rho,control_pair]
  simp only [envMat,Matrix.of_apply,entry,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_ofNat]
  ring

open Lean in
run_cmd do
  for n in #[``sigma_conj, ``env_entry, ``slice_bell, ``cross_sigma, ``slice_rho, ``environment] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
