import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Expansion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary

variable {u : ℝ}

theorem threshold_bound (hu : 0 < u) (hh : u ≤ 1/4) :
    |globalBound (1/2-u) - 5/(3*log 2)*u^2| ≤ 18/log 2 * u^3 := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := curve_error hu hh
  have hp := poly_error hu hh
  rw [abs_le] at he hp
  rw [globalBound,show 5/(3*log 2)*u^2 = (5/3*u^2)/log 2 by ring,← sub_div,
    abs_div,abs_of_pos ht,show 18/log 2*u^3 = 18*u^3/log 2 by ring,div_le_div_iff_of_pos_right ht,abs_le]
  constructor <;> linarith only [he,hp]

theorem rains_threshold (hu : 0 < u) (hh : u ≤ 1/4) :
    |rains (1/2-u) - 2/log 2*u^2| ≤ 16/log 2 * u^3 := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ha := cubic hu hh (show |2*u| ≤ 2*u by rw [abs_of_pos (by positivity)])
  have hb := cubic hu hh (show |-2*u| ≤ 2*u by rw [neg_mul,abs_neg,abs_of_pos (by positivity)])
  have he := average (show 0 ≤ 1/2-u by linarith) (show 0 ≤ 1-(1/2-u) by linarith)
    (show (0:ℝ) ≤ 0 by simp) (by ring) ha hb ha
  have hx : (1/2-u)*quad (2*u)+(1-(1/2-u))*quad (-2*u) = 2*u^2 := by unfold quad; ring
  unfold rains
  rw [show 2*(1/2-u) = 1-2*u by ring,show 2*(1-(1/2-u)) = 1-(-2*u) by ring]
  rw [div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos ht,div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right ht,abs_le]
  rw [abs_le] at he
  constructor <;> linarith only [he,hx]

theorem five_sixths (hu : 0 < u) (hh : u ≤ 1/4) :
    |globalBound (1/2-u) - 5/6*rains (1/2-u)| ≤ 32/log 2 * u^3 := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := threshold_bound hu hh
  have hp := rains_threshold hu hh
  rw [abs_le] at he hp ⊢
  have hx : 5/(3*log 2)*u^2 = (5/6)*(2/log 2*u^2) := by ring
  have h1 : 0 ≤ 1/log 2*u^3 := by positivity
  simp only [div_eq_mul_inv] at he hp hx h1 ⊢
  constructor <;> linarith only [he,hp,hx,h1]

/-- A quantitative sandwich applies as soon as the global lower bound and
the Rains upper bound are available. -/
theorem quadratic_law (hu : 0 < u) (hh : u ≤ 1/54) {D : ℝ}
    (hl : globalBound (1/2-u) ≤ D) (hr : D ≤ rains (1/2-u)) :
    1/log 2*u^2 ≤ D ∧ D ≤ 3/log 2*u^2 := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := threshold_bound hu (by linarith)
  have hp := rains_threshold hu (by linarith)
  rw [abs_le] at he hp
  have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/log 2*u^2 by positivity)
  have hx : 5/(3*log 2)*u^2 = (5/6)*(2/log 2*u^2) := by ring
  have h1 : 0 ≤ 1/log 2*u^2 := by positivity
  simp only [div_eq_mul_inv] at he hp hx hb h1 ⊢
  constructor <;> linarith only [he,hp,hl,hr,hb,hx,h1]

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.threshold_bound, ``Boundary.rains_threshold, ``Boundary.five_sixths, ``Boundary.quadratic_law] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
