import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Yield
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

def purity (x : Bell) := x.a^2+x.b^2+x.c^2+x.d^2

private theorem collision_aux {t : ℝ} (h : 0 ≤ t) :
    t*log t + t*log 2 ≤ 2*t^2-t := by
  rcases h.eq_or_lt with h|h
  · simp [← h]
  have he := Real.log_le_sub_one_of_pos (show 0 < t * 2 by positivity)
  rw [Real.log_mul h.ne' (by norm_num)] at he
  nlinarith [mul_le_mul_of_nonneg_left he h.le]

theorem collision {x : Bell} (h : x.simplex) (hc : x.purity ≤ 1/2) : 1 ≤ x.H := by
  unfold H
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  unfold purity at hc
  obtain ⟨ha,hb,hd,he,hs⟩ := h
  nlinarith only [collision_aux ha,collision_aux hb,collision_aux hd,collision_aux he,
    hc,hs,congrArg (fun a => a*log 2) hs]

theorem log_close {x y z : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y)
    (h : |x-y| ≤ z) : |log x - log y| ≤ 2*z := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have hz := (abs_nonneg _).trans h
  have hu {a b : ℝ} (ha : 0 < a) (hb : 1/2 ≤ b) (he : a-b ≤ z) :
      log a - log b ≤ 2*z := by
    have hb' : 0 < b := by linarith
    rw [← Real.log_div ha.ne' hb'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos ha hb')).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hb']
    nlinarith [mul_le_mul_of_nonneg_left hb hz]
  rw [abs_le] at h ⊢
  exact ⟨by linarith [hu hq hx (by linarith)],hu hp hy h.2⟩

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.collision, ``Bell.log_close] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
