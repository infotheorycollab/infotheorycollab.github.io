import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Difference
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Entropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

theorem alpha_bounds : 0 < α ∧ α ≤ 4 := by
  have hp := Pstar_pos
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl : 1 < 2 / Pstar := (lt_div_iff₀ hp).mpr (by linarith [Pstar_lt])
  have hh : 2 / Pstar ≤ (2:ℝ)^2 := (div_le_iff₀ hp).mpr (by linarith [Pstar_interval.1])
  have hc := Real.log_le_log (by linarith) hh
  rw [Real.log_pow] at hc
  push_cast at hc
  unfold α
  refine ⟨mul_pos (by norm_num) (div_pos (Real.log_pos hl) h2),?_⟩
  rw [← mul_div_assoc,div_le_iff₀ h2]
  linarith

theorem balanced :
    log (Pstar/2) + α * log (√2) = 0 := by
  rw [Real.log_sqrt (by norm_num),α,Real.log_div (by norm_num) Pstar_pos.ne',
    Real.log_div Pstar_pos.ne' (by norm_num)]
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  ring

variable {x : Bell}

theorem success_control (h : x.Near) (hs : |x.slope| ≤ 1) :
    |x.success - Pstar| ≤ x.U+x.Y ∧ |x.b-fixed.b| ≤ x.Y := by
  have hb : |x.b-fixed.b| ≤ x.Y := by
    have he : |x.y| ≤ x.Y := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    rw [y,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 5/3)] at he
    linarith [abs_nonneg (x.b-fixed.b)]
  refine ⟨?_,hb⟩
  rw [← fixed_success,diff_success h.1,abs_mul]
  apply (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
  rw [one_mul]
  exact (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_pos h.2.1)) hb)

theorem factor_control (h : x.Near) (hs : |x.slope| ≤ 1) :
    |x.factor - √2| ≤ 8*(x.U+x.Y) := by
  obtain ⟨hp,hb⟩ := success_control h hs
  have he : (x.factor - √2)*x.success =
      -2*(x.b-fixed.b) - √2*(x.success-Pstar) := by
    have hx : 0 < x.success := by linarith [lower h.1]
    have hi := expansion
    rw [fixed_success,div_eq_iff Pstar_pos.ne'] at hi
    rw [sub_mul,factor,div_mul_cancel₀ _ hx.ne']
    linarith
  have ha : |(x.factor - √2)*x.success| ≤ 4*(x.U+x.Y) := by
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hq : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    linarith [h.2.1,mul_le_mul_of_nonneg_right hq (abs_nonneg (x.success-Pstar))]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ x.success by linarith [lower h.1])] at ha
  linarith [mul_le_mul_of_nonneg_left (lower h.1) (abs_nonneg (x.factor-√2))]

theorem log_control (h : x.Near) (hs : |x.slope| ≤ 1) (hf : 1.2 ≤ x.factor) :
    |log (x.success/2) + α * log x.factor| ≤ 100*(x.U+x.Y) := by
  have hp := log_close (lower h.1) (show 1/2 ≤ Pstar by linarith [Pstar_interval.1])
    (success_control h hs).1
  have ht : 1/2 ≤ √2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hl := log_close (show 1/2 ≤ x.factor by linarith) ht (factor_control h hs)
  have hb := balanced
  rw [Real.log_div Pstar_pos.ne' (by norm_num)] at hb
  have hg : log (x.success/2) + α * log x.factor =
      (log x.success-log Pstar) + α*(log x.factor-log (√2)) := by
    rw [Real.log_div (by linarith [lower h.1]) (by norm_num)]
    linarith
  rw [hg]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos alpha_bounds.1]
  linarith [mul_le_mul_of_nonneg_right alpha_bounds.2
    (abs_nonneg (log x.factor-log (√2))),h.2.1,Y_nonneg x]

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.alpha_bounds, ``Bell.balanced, ``Bell.success_control, ``Bell.factor_control, ``Bell.log_control] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
