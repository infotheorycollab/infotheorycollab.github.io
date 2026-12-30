import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.LogSmall
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem dominant_atom {P : GroupPMF α} (hp : P.HasFiniteEntropy) {t : ℝ}
    (ht : P.entropy < t) : ∃ x, 1-t < P.pmf x := by
  by_contra! h
  have hx (x : α) : P.pmf x * t ≤ entTerm (P.pmf x) := by
    rcases (P.nonneg x).eq_or_lt with he|he
    · simp [← he,entTerm_zero]
    have hl := log_le_sub_one_of_pos he
    rw [entTerm,ite_eq_right he.not_ge]
    linarith only [mul_le_mul_of_nonneg_left (show t ≤ -log (P.pmf x) by
      linarith [h x]) he.le]
  have h' := hasSum_le hx (P.summable.hasSum.mul_right t) hp.hasSum
  rw [P.tsum_one,one_mul] at h'
  exact ht.not_ge h'

theorem atom_pair (P : GroupPMF α) {x y : α} (h : x ≠ y) : P.pmf x + P.pmf y ≤ 1 := by
  have hu := P.summable.sum_le_tsum ({x,y} : Finset α) (fun i _ => P.nonneg i)
  simpa [h,P.tsum_one] using hu

theorem tail_cost {P : GroupPMF α} (hp : P.HasFiniteEntropy) (r : α)
    {b : ℝ} (hb : 0 < b) (he : 1-P.pmf r ≤ b) :
    (1-P.pmf r)*(-log b) ≤ P.entropy := by
  have hu := (P.summable.hasSum.sub (hasSum_ite_eq r (P.pmf r))).mul_right (-log b)
  rw [P.tsum_one] at hu
  apply hasSum_le _ hu hp.hasSum
  intro i
  by_cases h : i = r
  · simpa [h] using entTerm_nonneg (P.nonneg r) (P.le_one r)
  simp only [ite_eq_right h,sub_zero]
  rcases (P.nonneg i).eq_or_lt with hi|hi
  · simp [← hi,entTerm_zero]
  rw [entTerm,ite_eq_right hi.not_ge]
  linarith only [mul_le_mul_of_nonneg_left (log_le_log hi
    (show P.pmf i ≤ b by linarith [atom_pair P h])) hi.le]

open Lean in
run_cmd do
  for n in #[``dominant_atom, ``atom_pair, ``tail_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
