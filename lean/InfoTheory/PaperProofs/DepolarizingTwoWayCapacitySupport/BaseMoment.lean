import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Moment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman

variable {a b x : ℝ}

theorem base_a (h : Params a b) (hx : 0 < x) :
    base a a x = log x + base a a 1 := by
  have ha := h.al
  have hs : 0 < a^2-1 := by nlinarith
  rw [base,base,linear_a,linear_a,one_mul,mul_div_assoc,Real.log_mul hx.ne' (by positivity)]

theorem base_b (h : Params a b) (hx : x < 4) :
    base a b x = log ((4-x)/3) + base a b 1 := by
  have ha := h.al
  have hb := h.bl
  have hs : 0 < a^2-1 := by nlinarith
  have hu : 0 < 4-x := by linarith
  rw [base,base,linear_b h,linear_b h,show (4-(1:ℝ))/3 = 1 by norm_num,one_mul,mul_div_assoc,
    Real.log_mul (by positivity) (by positivity)]

theorem base_endpoint (h : Params a b) :
    base a b 1 - a/b*base a a 1 = rootEq a := by
  have ha := h.al
  have hb := h.bl
  have hs : 0 < a^2-1 := by nlinarith
  have he : base a a 1 = -log ((a+1)/(a-1)) := by
    rw [base,linear_a,one_mul,← Real.log_inv]
    congr 1
    rw [inv_div]
    field_simp
    <;> ring
  have hg : base a b 1 - base a a 1 = 2*log ((1+a)/(1+b)) := by
    unfold base linear
    simp only [sub_self,zero_mul,zero_add]
    rw [← Real.log_div (by positivity) (by positivity),
      show 2*log ((1+a)/(1+b)) = log (((1+a)/(1+b))^2) by rw [Real.log_pow];norm_num]
    congr 1
    field_simp
  rw [rootEq,h.side_eq]
  linarith only [hg,he,congrArg (fun x => a/b*x) he]

def U (a b x : ℝ) :=
  (a/b-1)*log x - a/b*moment a a x + moment a b x

def V (a b x : ℝ) :=
  moment a b 0 - moment a b x - beta a b*(moment a 1 0 - moment a 1 x)

theorem U_base (h : Params a b) (he : rootEq a = log 3)
    (hl : 0 < x) (hu : x < 4) :
    (a/b-1)*log x - a/b*base a a x + base a b x = log ((4-x)/x) := by
  have hx : 0 < 4-x := by linarith
  rw [base_a h hl,base_b h hu,Real.log_div hx.ne' (by norm_num),Real.log_div hx.ne' hl.ne']
  linarith only [base_endpoint h,he]

theorem V_base (h : Params a b) (hu : x < 4) :
    moment a b 0 - base a b x - beta a b*(moment a 1 0 - base a 1 x) =
      log (4/(4-x)) := by
  have ha := h.al
  have hb := h.bl
  have he : ((0:ℝ)-1)*a^2 = 0-a^2 := by ring
  have hx : 0 < 4-x := by linarith
  have hm : base a 1 0 = base a 1 x := by rw [base,base,linear_one,linear_one]
  have hβ : beta a b*crossLog a 1 = crossLog a b := by
    have hl : 0 < crossLog a 1 := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
    exact div_mul_cancel₀ _ hl.ne'
  rw [left_moment ha hb (h.bu.trans ha) he (by rw [linear_b h];nlinarith),
    left_moment ha zero_lt_one ha he (by rw [linear_one];nlinarith),hm,base_b h (by norm_num),
    base_b h hu,sub_zero,
    Real.log_div (by norm_num) (by norm_num),Real.log_div hx.ne' (by norm_num),
    Real.log_div (by norm_num) hx.ne']
  linarith only [hβ]

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.base_a, ``Carleman.base_b, ``Carleman.base_endpoint, ``Carleman.U_base, ``Carleman.V_base] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
