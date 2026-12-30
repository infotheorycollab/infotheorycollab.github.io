import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Overlap
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Quarter
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.GroupPMF

theorem log_loss {x : ℝ} (h : 0 ≤ x) (k : x ≤ 1/2) :
    -log (1-x) ≤ 2*x := by
  have hp : 0 < 1-x := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  apply hl.trans
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
  nlinarith

theorem log_ratio_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1-y/x ≤ log (x/y) := by
  have hu := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne']
  rw [log_div hy.ne' hx.ne'] at hu
  linarith

theorem small_h {x : ℝ} (h : 0 < x) (k : x ≤ 1/2) :
    x*(-log x + 1) - x^2 ≤ binEnt x ∧ binEnt x ≤ x*(-log x + 1) := by
  have hp : 0 < 1-x := by linarith
  have h₁ := log_le_sub_one_of_pos hp
  have h₂ := tangent hp.le zero_lt_one
  rw [entTerm,ite_eq_right hp.not_ge,log_one] at h₂
  simp only [binEnt,entTerm,ite_eq_right h.not_ge,ite_eq_right hp.not_ge]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,h₂]

theorem balanced_overlap {x y a : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    2*a*log 2 ≤ overlap x y := by
  have hx' := ha.trans_le hx
  have hy' := ha.trans_le hy
  have h := overlap_upper ha.le ha.le (div_pos hx' (add_pos hx' hy'))
    (div_pos hy' (add_pos hx' hy')) (by rw [← add_div,div_self (by positivity)])
  rw [overlap_formula ha ha,show (a+a)/a = 2 by field_simp; ring,
    log_div hx'.ne' (by positivity),log_div hy'.ne' (by positivity)] at h
  rw [overlap_formula hx' hy',log_div (by positivity) hx'.ne',log_div (by positivity) hy'.ne']
  linarith only [h,mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr
    (log_le_log hx' (le_add_of_nonneg_right hy'.le))),
    mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (log_le_log hy' (le_add_of_nonneg_left hx'.le)))]

open Lean in
run_cmd do
  for n in #[``log_loss, ``log_ratio_lower, ``small_h, ``balanced_overlap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
