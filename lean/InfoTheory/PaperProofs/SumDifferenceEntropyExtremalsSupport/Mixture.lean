import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.ConvEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

abbrev Weight := Set.Icc (0:ℝ) 1

def mix (t : Weight) (P Q : GroupPMF α) : GroupPMF α where
  pmf x := (1-t.val)*P.pmf x + t.val*Q.pmf x
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (P.nonneg _))
    (mul_nonneg t.property.1 (Q.nonneg _))
  summable := (P.summable.mul_left _).add (Q.summable.mul_left _)
  tsum_one := by
    rw [(P.summable.mul_left _).tsum_add (Q.summable.mul_left _),tsum_mul_left,
      tsum_mul_left,P.tsum_one,Q.tsum_one]
    ring

theorem ent_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    entTerm (x+y) ≤ entTerm x + entTerm y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,entTerm_zero]
  rcases hy.eq_or_lt with k|k
  · simp [← k,entTerm_zero]
  have hp := add_pos h k
  simp only [entTerm,ite_eq_right h.not_ge,ite_eq_right k.not_ge,ite_eq_right hp.not_ge]
  nlinarith only [mul_le_mul_of_nonneg_left (log_le_log h (le_add_of_nonneg_right hy)) hx,
    mul_le_mul_of_nonneg_left (log_le_log k (le_add_of_nonneg_left hx)) hy]

theorem ent_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    entTerm (x*y) = y*entTerm x + x*entTerm y := by
  rw [entTerm_eq_negMulLog (mul_nonneg hx hy),entTerm_eq_negMulLog hx,
    entTerm_eq_negMulLog hy,negMulLog_mul]

theorem ent_mix (t : Weight) (P Q : GroupPMF α) (x : α) :
    (1-t.val)*entTerm (P.pmf x) + t.val*entTerm (Q.pmf x) ≤ entTerm ((mix t P Q).pmf x) := by
  rw [entTerm_eq_negMulLog (P.nonneg x),entTerm_eq_negMulLog (Q.nonneg x),
    entTerm_eq_negMulLog ((mix t P Q).nonneg x)]
  exact concaveOn_negMulLog.2 (P.nonneg x) (Q.nonneg x)
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
open Lean in
run_cmd do
  for n in #[``mix, ``ent_add_le, ``ent_mul, ``ent_mix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
