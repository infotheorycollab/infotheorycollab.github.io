import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TailLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable [Fintype G]

def uniform (G : Type) [AddCommGroup G] [Fintype G] : GroupPMF G where
  pmf _ := (Fintype.card G : ℝ)⁻¹
  nonneg _ := by positivity
  summable := summable_of_ne_finset_zero (s := Finset.univ) (by simp)
  tsum_one := by
    have h : (Fintype.card G : ℝ) ≠ 0 := by positivity
    simp [tsum_fintype,h]

theorem finite_law (P : GroupPMF G) : P.HasFiniteEntropy := summable_of_ne_finset_zero (s := Finset.univ) (by simp)

theorem uniform_entropy : (uniform G).entropy = log (Fintype.card G) := by
  have h : 0 < (Fintype.card G : ℝ) := by positivity
  simp only [entropy,uniform,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    entTerm,ite_eq_right (inv_pos.mpr h).not_ge,log_inv]
  field_simp

theorem absorb (P : GroupPMF G) : P.conv (uniform G) = uniform G := by
  apply GroupPMF.ext
  intro x
  rw [conv_pmf_eq]
  simp only [uniform,tsum_mul_right,P.tsum_one,one_mul]

theorem finite_entropy_le (P : GroupPMF G) : P.entropy ≤ log (Fintype.card G) := by
  have h := entropy_conv_ge_left P (uniform G) (finite_law _) (finite_law _)
  rwa [absorb,uniform_entropy] at h

theorem reflect_uniform : reflect (uniform G) = uniform G := by
  apply GroupPMF.ext
  intro x
  rfl

omit [Fintype G] in
theorem reflect_origin : reflect (dirac (0:G)) = dirac 0 := by
  apply GroupPMF.ext
  intro x
  simp [reflect,dirac]

open Lean in
run_cmd do
  for n in #[``uniform, ``finite_law, ``uniform_entropy, ``absorb, ``finite_entropy_le, ``reflect_uniform, ``reflect_origin] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
