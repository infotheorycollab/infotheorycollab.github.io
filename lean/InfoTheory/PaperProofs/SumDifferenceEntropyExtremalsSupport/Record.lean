import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.CoupledMean
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Optima
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Differences
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

/-- The four strict input inequalities are the exact interval checks in code/certify.py. -/
theorem sumset_record
    (h₁ : 1053568631/1000000000 < cmax ℤ) (h₂ : cmin ℤ < 711652111/1000000000)
    {P : GroupPMF ℤ} {A : Finset ℤ} (ha : P.support ⊆ (A : Set ℤ))
    (hn : ∀ x ∈ A, 0 ≤ x) {μ : ℝ} (hμ : 0 < μ)
    (he : 2 * ∑ i ∈ A, P.pmf i * (i:ℝ) = μ) (hd : 0 < minus P)
    (h₃ : rho P < 712086632/1000000000)
    (h₄ : (geomEntropy μ - P.entropy)/minus P < 712195507/1000000000) :
    Achieves false (712087/1000000) (712196/1000000) ∧
    (∃ w, Achieves false (711653/1000000) w) ∧
    (∃ w, Achieves true (949156/1000000) w) := by
  refine ⟨integer_rates (A.finite_toSet.subset ha) false hd (by norm_num) (by norm_num) ?_ ?_,
    typical_achievable false ?_,typical_achievable true ?_⟩
  · change plus P < minus P * _
    rw [mul_comm]
    apply (div_lt_iff₀ hd).mp
    exact h₃.trans (by norm_num)
  · change fullCost P false < minus P * _
    apply (full_geometric ha hn hμ he).trans_lt
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp (h₄.trans (by norm_num))
  · exact h₂.trans (by norm_num)
  change 1/cmax ℤ < _
  rw [div_lt_iff₀ (show 0 < cmax ℤ by linarith)]
  linarith

open Lean in
run_cmd do
  for n in #[``sumset_record] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
