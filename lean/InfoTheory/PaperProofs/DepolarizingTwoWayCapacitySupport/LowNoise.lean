import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Dominance
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary

def residual (p : ℝ) :=
  globalBound p - (rains p - (log (4/3)/log 2)/2*p + p^2/6*(log p⁻¹/log 2))

variable {p : ℝ}

/- Exact remainder with no cancellation of singular logarithms by limits. -/
set_option maxHeartbeats 900000 in
theorem remainder (hp : 0 < p) (hu : p < 1/2) :
    6*(2-p)*(-residual p*log 2) =
      p^2 * (-log 2 + p*log p + log (3/2)) +
      6*p * ((1-p)*log (1-p)) -
      6*p * ((1-2*p/3)*log (1-2*p/3)) := by
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 2-p := by linarith
  have h3 : 0 < 1-2*p/3 := by linarith
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : log (4/3) = log 2 - log (3/2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hs := deficit hp hu
  rw [Real.log_mul (by norm_num) hp.ne',Real.log_mul (by norm_num) h1.ne',
    show (3-2*p)/2 = (3/2)*(1-2*p/3) by ring,Real.log_mul (by norm_num) h3.ne'] at hs
  unfold θ at hs
  unfold residual
  rw [he,Real.log_inv]
  field_simp at hs ⊢
  linarith only [hs]

theorem entropy_piece {x : ℝ} (h : 0 < x) (hu : x ≤ 1) :
    x-1 ≤ x*log x ∧ x*log x ≤ 0 := by
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) h.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ h.ne'] at hl
  exact ⟨hl,mul_nonpos_of_nonneg_of_nonpos h.le (Real.log_nonpos h.le hu)⟩

theorem low_noise (hp : 0 < p) (hu : p < 1/2) :
    |residual p| ≤ 8/log 2 * p^2 := by
  obtain ⟨h1,h2⟩ := entropy_piece hp (by linarith)
  obtain ⟨h3,h4⟩ := entropy_piece (show 0 < 1-p by linarith) (by linarith)
  obtain ⟨h5,h6⟩ := entropy_piece (show 0 < 1-2*p/3 by linarith) (by linarith)
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hr := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
  have hc : |-log 2 + p*log p + log (3/2)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hw := remainder hp hu
  have hm : 6*(2-p)*|residual p| *log 2 ≤ 8*p^2 := by
    rw [show 6*(2-p)*|residual p| *log 2 = |6*(2-p)*(-residual p*log 2)| by
      rw [abs_mul,abs_of_pos (by linarith : 0 < 6*(2-p)),abs_mul,abs_neg,abs_of_pos ht]; ring]
    rw [abs_le] at hc ⊢
    constructor <;> linarith only [hw,sq_nonneg p,
      mul_le_mul_of_nonneg_left hc.1 (sq_nonneg p),mul_le_mul_of_nonneg_left hc.2 (sq_nonneg p),
      mul_le_mul_of_nonneg_left h3 hp.le,mul_le_mul_of_nonneg_left h4 hp.le,
      mul_le_mul_of_nonneg_left h5 hp.le,mul_le_mul_of_nonneg_left h6 hp.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  nlinarith only [hm,mul_nonneg (show 0 ≤ 6*(2-p)-1 by linarith)
    (mul_nonneg (abs_nonneg (residual p)) ht.le)]

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.remainder, ``Boundary.entropy_piece, ``Boundary.low_noise] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
