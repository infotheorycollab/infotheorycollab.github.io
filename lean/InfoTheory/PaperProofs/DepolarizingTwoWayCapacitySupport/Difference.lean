import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Tracking
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Gram
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

def y (x : Bell) := 5/3 * (x.b-fixed.b)
def z (x : Bell) := x.c-fixed.c - 5/12*(x.b-fixed.b)
def slope (x : Bell) := 2*(fixed.b + x.U + x.b)
def l11 (x : Bell) := (-2*x.c - fixed.b*x.slope)/x.success
def l12 (x : Bell) := 2*(fixed.d - x.c)/x.success
def l21 (x : Bell) := (-x.d - fixed.d - fixed.c*x.slope)/x.success
def l22 (x : Bell) := (x.c + fixed.c - x.d - fixed.d)/x.success

variable {x : Bell}

theorem diff_success (h : x.simplex) :
    x.success - fixed.success = x.slope * (x.U + (x.b-fixed.b)) := by
  rw [square_form h,square_form fixed_face.simplex]
  unfold slope U
  rw [fixed_face.1]
  ring

theorem diff_b (h : x.simplex) :
    x.step.b - fixed.b = x.l11 * (x.U+(x.b-fixed.b)) + x.l12 * (x.c-fixed.c) := by
  have hp : 0 < x.success := by linarith [lower h]
  have hq : 0 < fixed.success := by rw [fixed_success]; exact Pstar_pos
  have hb : 2 * fixed.c * fixed.d / fixed.success = fixed.b := congrArg Bell.b fixed_step
  rw [div_eq_iff hq.ne'] at hb
  have hd : x.d-fixed.d = -(x.U+(x.b-fixed.b)) - (x.c-fixed.c) := by
    unfold U
    linarith [h.2.2.2.2,fixed_face.2.2.2.2,fixed_face.1]
  simp only [step,l11,l12]
  field_simp
  linear_combination hb + 2*x.c*hd - fixed.b * (diff_success h)

theorem diff_c (h : x.simplex) :
    x.step.c - fixed.c = x.l21 * (x.U+(x.b-fixed.b)) + x.l22 * (x.c-fixed.c) := by
  have hp : 0 < x.success := by linarith [lower h]
  have hq : 0 < fixed.success := by rw [fixed_success]; exact Pstar_pos
  have hc : (fixed.c^2+fixed.d^2)/fixed.success = fixed.c := congrArg Bell.c fixed_step
  rw [div_eq_iff hq.ne'] at hc
  have hd : x.d-fixed.d = -(x.U+(x.b-fixed.b)) - (x.c-fixed.c) := by
    unfold U
    linarith [h.2.2.2.2,fixed_face.2.2.2.2,fixed_face.1]
  simp only [step,l21,l22]
  field_simp
  linear_combination hc + (x.d+fixed.d)*hd - fixed.c * (diff_success h)

def f11 (x : Bell) := 5/3*x.l11
def f12 (x : Bell) := 5/3*x.l12
def f21 (x : Bell) := x.l21 - 5/12*x.l11
def f22 (x : Bell) := x.l22 - 5/12*x.l12
def gram (x : Bell) :=
  Gram (3/5*x.f11+x.f12/4) x.f12 (3/5*x.f21+x.f22/4) x.f22

theorem contract (h : x.simplex) (hu : 0 ≤ x.U) (hg : x.gram)
    (hf : x.f11^2+x.f21^2 ≤ 100) : x.step.Y ≤ 0.95*x.Y + 10*x.U := by
  have h1 : x.step.y = (3/5*x.f11+x.f12/4)*x.y + x.f12*x.z + x.f11*x.U := by
    unfold y z f11 f12
    rw [diff_b h]
    ring
  have h2 : x.step.z = (3/5*x.f21+x.f22/4)*x.y + x.f22*x.z + x.f21*x.U := by
    unfold y z f21 f22
    rw [diff_b h,diff_c h]
    ring
  change len x.step.y x.step.z ≤ 0.95*len x.y x.z + 10*x.U
  rw [h1,h2]
  exact forced_bound hg hf hu x.y x.z

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.diff_success, ``Bell.diff_b, ``Bell.diff_c, ``Bell.contract] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
