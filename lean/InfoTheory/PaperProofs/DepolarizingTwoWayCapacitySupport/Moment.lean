import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Exterior
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Residual
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory

def moment (a v x : ℝ) := avg (pole v) (pot a x)
def linear (a v x : ℝ) := (x-1)*v^2+(a^2-x)
def base (a v x : ℝ) := log (linear a v x/(1+v)^2)

variable {a b v x u : ℝ}

theorem linear_a (a x : ℝ) : linear a a x = x*(a^2-1) := by unfold linear;ring
theorem linear_b (h : Params a b) (x : ℝ) : linear a b x = ((4-x)/3)*(a^2-1) := by
  unfold linear
  linear_combination ((x-1)/3)*h.eq
theorem linear_one (a x : ℝ) : linear a 1 x = a^2-1 := by unfold linear;ring

theorem outer_moment (ha : 1 < a) (hu : 0 < u) (hv : 0 < v)
    (hx : (x-1)*u^2 = x-a^2) (ht : 0 < linear a v x) :
    moment a v x = base a v x + log ((u+v)/|u-v|) := by
  have hx' : x ≠ 1 := by rintro rfl;nlinarith
  have ht' : linear a v x = |x-1| * |u-v| * (u+v) := by
    rw [← abs_of_pos ht,← abs_mul,← abs_of_pos (show 0 < u+v by positivity),
      ← abs_mul]
    unfold linear
    rw [show (x-1)*v^2+(a^2-x) = -((x-1)*(u-v)*(u+v)) by linarith only [hx],abs_neg]
  have hne : u-v ≠ 0 := by
    intro h
    rw [ht',h,abs_zero,mul_zero,zero_mul] at ht
    exact lt_irrefl _ ht
  unfold moment base
  rw [(exterior_potential ha hu hv hx).2,
    ← Real.log_mul (by positivity) (by positivity),ht']
  congr 1
  field_simp
  <;> ring

theorem right_moment (ha : 1 < a) (hu : 0 < u) (hv : u < v)
    (hx : (x-1)*u^2 = x-a^2) (ht : 0 < linear a v x) :
    moment a v x = base a v x + crossLog v u := by
  rw [outer_moment ha hu (hu.trans hv) hx ht,abs_of_neg (sub_neg.mpr hv),neg_sub,
    add_comm u v,crossLog]

theorem left_moment (ha : 1 < a) (hv : 0 < v) (hu : v < u)
    (hx : (x-1)*u^2 = x-a^2) (ht : 0 < linear a v x) :
    moment a v x = base a v x + crossLog u v := by
  rw [outer_moment ha (hv.trans hu) hv hx ht,abs_of_pos (sub_pos.mpr hu),crossLog]

theorem pot_integrable (ha : 1 < a) (x : ℝ) : Integrable (pot a x) circleLaw := by
  by_cases h : x ∈ Set.Icc (1:ℝ) (a^2)
  · exact (interior_potential ha zero_lt_one h).1
  have hh : 0 < (x-a^2)/(x-1) := by
    simp only [Set.mem_Icc,not_and_or,not_le] at h
    rcases h with h|h
    · exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)
    exact div_pos (by linarith) (by nlinarith)
  have hx : x-1 ≠ 0 := by
    intro ht
    rw [ht,div_zero] at hh
    exact lt_irrefl _ hh
  exact (exterior_potential ha (Real.sqrt_pos.mpr hh) zero_lt_one
    (by rw [Real.sq_sqrt hh.le,mul_div_cancel₀ _ hx] : (x-1)*_ = x-a^2)).1

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.linear_a, ``Carleman.linear_b, ``Carleman.linear_one, ``Carleman.outer_moment, ``Carleman.right_moment, ``Carleman.left_moment, ``Carleman.pot_integrable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
