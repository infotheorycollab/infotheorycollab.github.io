import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.PlusOverlap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem main_bound (q : Weight) {R : GroupPMF G} {r : G} (hr : r ≠ 0)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u+v = 1) :
    mainOverlap q R r ≤
      2*q.val*(1-q.val)*(1-R.pmf r)*(-log u) + q.val^2*(-log v) := by
  have hq := q.property.1
  have hq' := sub_nonneg.mpr q.property.2
  have hn : r+r ≠ r := by simpa using hr
  have h₁ : R.pmf (r+r) ≤ 1-R.pmf r := by linarith [atom_pair R hn]
  have h₂ := neg_nonneg.mpr (log_nonpos hu.le (show u ≤ 1 by linarith))
  have h₃ := neg_nonneg.mpr (log_nonpos hv.le (show v ≤ 1 by linarith))
  unfold mainOverlap
  apply (overlap_upper (mul_nonneg (by positivity) (R.nonneg _))
    (mul_nonneg (sq_nonneg _) ((R.conv R).nonneg _)) hu hv he).trans
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) ((R.conv R).le_one _)) h₃)

open Lean in
run_cmd do
  for n in #[``main_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
