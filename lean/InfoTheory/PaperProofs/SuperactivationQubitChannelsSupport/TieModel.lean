import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterBell

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter
abbrev Four := Fin 4


def Separable (ω : Joint) :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (A B : Fin n → Single),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, IsState (A i)) ∧
      (∀ i, IsState (B i)) ∧ ω = ∑ i, (w i : ℂ) • (A i ⊗ₖ B i)

def BellDiag (ω : Joint) := ∃ z : Four → ℝ, ω = ∑ i, (z i : ℂ) • bell i

def rho (z : Four → ℝ) : Joint := ∑ i, (z i:ℂ) • bell i

lemma rho_bell (z : Four → ℝ) : BellDiag (rho z) := ⟨z, rfl⟩

lemma rho_trace (z : Four → ℝ) : (rho z).trace = ((∑ i, z i : ℝ):ℂ) := by
  simp only [rho,trace_sum,trace_smul,smul_eq_mul,bell_trace,mul_one,Complex.ofReal_sum]

open Lean in
run_cmd do
  for n in #[``Separable, ``BellDiag, ``rho_bell, ``rho_trace] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
