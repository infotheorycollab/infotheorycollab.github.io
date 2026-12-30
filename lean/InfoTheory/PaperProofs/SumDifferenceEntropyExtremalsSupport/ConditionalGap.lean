import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.LocalGap
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Decomposition
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

/-- Dual form of the Jensen–Shannon bound with the common zero atom removed. -/
theorem conditional_gap {P : GroupPMF G} (hp : P.HasFiniteEntropy) (u : ℝ) :
    u*P.tvDist (reflect P) - (u^2/2)*(1-P.pmf 0) ≤ J P := by
  let Q := reflect P
  let M := mix half P Q
  have hq : Q.HasFiniteEntropy := reflect_finite hp
  have hm : M.HasFiniteEntropy := mix_finite half hp hq
  have ho : HasSum (dirac (0:G)).pmf 1 := (dirac (0:G)).tsum_one ▸
    (dirac (0:G)).summable.hasSum
  have hmass : HasSum (fun x => P.pmf x + Q.pmf x - 2*P.pmf 0*(dirac 0).pmf x)
      (1 + 1 - 2*P.pmf 0*1) :=
    ((P.tsum_one ▸ P.summable.hasSum : HasSum P.pmf 1).add
      (Q.tsum_one ▸ Q.summable.hasSum : HasSum Q.pmf 1)).sub (ho.mul_left _)
  have hl := ((summable_abs_sub P Q).hasSum.mul_left u).sub (hmass.mul_left (u^2/2))
  have hr := ((hm.hasSum.mul_left 2).sub hp.hasSum).sub hq.hasSum
  have h := hasSum_le (f := fun x => u*|P.pmf x - Q.pmf x| -
      u^2/2*(P.pmf x + Q.pmf x - 2*P.pmf 0*(dirac 0).pmf x))
      (g := fun x => 2*entTerm (M.pmf x) - entTerm (P.pmf x) - entTerm (Q.pmf x))
      (by
        intro x
        have he : M.pmf x = (P.pmf x + Q.pmf x)/2 := by simp only [M,mix,half]; ring
        rw [he]
        by_cases hx : x = 0
        · subst x
          have e : Q.pmf 0 = P.pmf 0 := by simp [Q,reflect]
          simp only [e,show (dirac (0:G)).pmf 0 = 1 by simp [dirac],sub_self,abs_zero,show (P.pmf 0+P.pmf 0)/2 = P.pmf 0 by ring]
          exact le_of_eq (by ring)
        · simp only [dirac,ite_eq_right hx,mul_zero,sub_zero]
          exact abs_gap (P.nonneg x) (Q.nonneg x) u) hl hr
  change u * (∑' x, |P.pmf x - Q.pmf x|) - _ ≤ 2*M.entropy - P.entropy - Q.entropy at h
  rw [show Q.entropy = P.entropy from reflect_entropy _] at h
  change u*((1/2)*(∑' x, |P.pmf x - Q.pmf x|)) - _ ≤ M.entropy - P.entropy
  linarith

open Lean in
run_cmd do
  for n in #[``conditional_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
