import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.BaseMoment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
variable {a b : ℝ}

theorem terminal_b (h : Params a b) :
    moment a b 4-base a b 1 = log (12*b^2/(a^2-1)) := by
  have ha := h.al
  have hb := h.bl
  have he : 0 < a^2-1 := by nlinarith
  have hx : ((4:ℝ)-1)*b^2 = 4-a^2 := by linarith [h.eq]
  rw [moment,(exterior_potential ha hb hb hx).2,base,linear_b h,
    show (4-(1:ℝ))/3 = 1 by norm_num,one_mul,abs_of_pos (by norm_num : (0:ℝ)<4-1),
    ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  <;> ring

theorem terminal_value (h : Params a b) (hE : rootEq a = log 3) :
    U a b 4 = objective a b*log 2 := by
  have ha := h.al
  have hb := h.bl
  have hg := h.bu
  have he : 0 < a^2-1 := by nlinarith
  have hx : ((4:ℝ)-1)*b^2 = 4-a^2 := by linarith [h.eq]
  have h₀ : log (12*b^2/(a^2-b^2)) =
      log (12*b^2/(a^2-1)) + log 3 - log 4 := by
    rw [← Real.log_mul (by positivity) (by norm_num),← Real.log_div (by positivity) (by norm_num)]
    congr 1
    have : 0 < a^2-b^2 := by nlinarith
    field_simp
    <;> (have hh := h.eq;clear * - hh;grind)
  unfold U objective
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    right_moment ha hb (hg.trans ha) hx (by rw [linear_a];positivity),
    base_a h (by norm_num),crossLog,h₀]
  linarith only [terminal_b h,base_endpoint h,hE]

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.terminal_b, ``Carleman.terminal_value] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
