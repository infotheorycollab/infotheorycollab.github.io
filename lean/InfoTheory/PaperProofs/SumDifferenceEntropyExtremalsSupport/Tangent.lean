import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Mixture
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    entTerm x ≤ a - x - x*log a := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,entTerm_zero]; linarith
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha h)) hx
  rw [log_div ha.ne' h.ne',mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at hu
  rw [entTerm, ite_eq_right h.not_ge]
  linarith

theorem bin_bound (q : Weight) : binEnt q.val ≤ log 2 := by
  have h := tangent q.property.1 (by norm_num : (0:ℝ) < 2⁻¹)
  have k := tangent (sub_nonneg.mpr q.property.2) (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h k
  unfold binEnt
  linarith

theorem bin_gain (q : Weight) (a : ℝ) :
    binEnt q.val + q.val*(log 2 - a) ≤ 2 * exp (-a) := by
  have h := tangent q.property.1 (show 0 < 2 * exp (-a) by positivity)
  have k := tangent (sub_nonneg.mpr q.property.2) (show (0:ℝ) < 1 by norm_num)
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h
  rw [log_one] at k
  unfold binEnt
  linarith

open Lean in
run_cmd do
  for n in #[``tangent, ``bin_bound, ``bin_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
