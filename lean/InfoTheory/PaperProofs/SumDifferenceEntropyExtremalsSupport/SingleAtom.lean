import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Denominator
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.LimitLaws
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem point_finite (g : G) : (dirac g).HasFiniteEntropy := by
  refine summable_of_ne_finset_zero (s := {g}) ?_
  intro x hx
  simp only [Finset.mem_singleton] at hx
  simp [dirac,hx,entTerm_zero]

theorem point_entropy (g : G) : (dirac g).entropy = 0 := by
  rw [entropy_eq_finset_sum _ (s := {g})]
  · simp [dirac,entTerm_one]
  intro x hx
  simp only [Finset.mem_singleton] at hx
  simp [dirac,hx]

theorem J_point {g : G} (hg : g ≠ -g) : J (dirac g) = log 2 := by
  have hd (x : G) : (dirac g).pmf x = 0 ∨ (reflect (dirac g)).pmf x = 0 := by
    by_cases h : x = g
    · right
      simp [reflect,dirac,h,Ne.symm hg]
    left
    simp [dirac,h]
  rw [J,entropy_disjoint half (point_finite g) (reflect_finite (point_finite g)) hd,
    reflect_entropy,point_entropy]
  simpa [half] using binEnt_half

theorem quarter_max (q : Weight) (k : q.val ≤ 1/4) {R : GroupPMF G}
    (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0) : AtMass q (spike q R) := by
  apply spike_max q hr hz
  intro x
  exact (mul_le_of_le_one_right q.property.1 (R.le_one x)).trans (by linarith)

open Lean in
run_cmd do
  for n in #[``point_finite, ``point_entropy, ``J_point, ``quarter_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
