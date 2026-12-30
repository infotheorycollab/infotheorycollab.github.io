import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Tilt
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT

theorem ramp_distance {p q t f : ℝ} {n k m : ℕ}
    (hp : 0 < p) (hu : p < 1/2) (hq : 0 < q) (ht : 0 < t)
    (hf : 0 < f) (hf' : f ≤ 1) (hn : 0 < n) (hk : 0 < k) (hm : t*n*k ≤ m)
    (hl : f^k * (p*(1-p)) ≤ ramp p q^m) :
    max (p-q) 0/p ≤ min 1 ((3/2-p)/p*((-log f-log (p*(1-p))/k)/(t*n))) := by
  have hg : 0 < p*(1-p) := mul_pos hp (by linarith)
  have h₀ : 0 ≤ -log f-log (p*(1-p))/k :=
    sub_nonneg.mpr (le_trans (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos hg.le (by nlinarith)) (Nat.cast_nonneg _))
      (neg_nonneg.mpr (Real.log_nonpos hf.le hf')))
  have h : 0 < 3/2-p := by linarith
  apply le_min
  · rw [div_le_one hp]
    exact max_le (by linarith) hp.le
  by_cases he : p ≤ q
  · rw [max_eq_right (sub_nonpos.mpr he),zero_div]
    exact mul_nonneg (by positivity) (div_nonneg h₀ (by positivity))
  have hq' := lt_of_not_ge he
  rw [max_eq_left (sub_nonneg.mpr hq'.le)]
  have hw := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) hg.ne',Real.log_pow,Real.log_pow] at hw
  have hs := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (ramp_pos hu hq.le))
    (Nat.cast_nonneg (α := ℝ) m)
  unfold ramp at hs hw
  have hy : t*n*k*((p-q)/(3/2-p)) ≤ -(k*log f + log (p*(1-p))) := by
    have ha := mul_le_mul_of_nonneg_right hm (div_nonneg (sub_nonneg.mpr hq'.le) h.le)
    rw [show (p-q)/(3/2-p) = -((q-p)/(3/2-p)) by ring] at ha ⊢
    linarith only [ha,hs,hw]
  field_simp [show 0 < 3 - p*2 by linarith] at hy ⊢
  linarith only [hy]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.ramp_distance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
