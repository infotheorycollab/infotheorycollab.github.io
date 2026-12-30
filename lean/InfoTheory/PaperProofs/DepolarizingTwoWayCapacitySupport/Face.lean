import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.FixedRoot
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


/-- Bell probabilities in the order of the DEJMPS map. -/
structure Bell where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  deriving Inhabited

namespace Bell

def success (x : Bell) := (x.a + x.b)^2 + (x.c + x.d)^2
def step (x : Bell) : Bell :=
  ⟨(x.a^2+x.b^2) / x.success, 2*x.c*x.d / x.success,
    (x.c^2+x.d^2) / x.success, 2*x.a*x.b / x.success⟩

def simplex (x : Bell) : Prop :=
  0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d ∧ x.a+x.b+x.c+x.d = 1

def face (x : Bell) : Prop :=
  x.a = 1/2 ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d ∧ x.a+x.b+x.c+x.d = 1

theorem face.simplex {x : Bell} (h : x.face) : x.simplex :=
  ⟨by rw [h.1]; norm_num,h.2.1.le,h.2.2.1.le,h.2.2.2.1.le,h.2.2.2.2⟩

theorem square_form {x : Bell} (h : x.simplex) :
    x.success = 1/2 + 2 * (x.a+x.b-1/2)^2 := by
  unfold success
  rw [show x.c + x.d = 1 - (x.a+x.b) by linarith [h.2.2.2.2]]
  ring

theorem lower {x : Bell} (h : x.simplex) : 1/2 ≤ x.success := by
  rw [square_form h]
  exact le_add_of_nonneg_right (by positivity)

theorem transverse {x : Bell} (h : x.simplex) :
    x.step.a - 1/2 = ((1 - 2*x.b) / x.success) * (x.a - 1/2) := by
  have hs : 0 < x.success := by linarith [lower h]
  simp only [step]
  field_simp
  rw [square_form h]
  ring

theorem step_simplex {x : Bell} (h : x.simplex) : x.step.simplex := by
  have hs : 0 < x.success := by linarith [lower h]
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  simp only [simplex,step]
  refine ⟨by positivity,by positivity,by positivity,by positivity,?_⟩
  field_simp
  unfold success
  ring

theorem step_face {x : Bell} (h : x.face) : x.step.face := by
  have hs : 0 < x.success := by linarith [lower h.simplex]
  have hm := (step_simplex h.simplex).2.2.2.2
  have he := transverse h.simplex
  rw [h.1,sub_self,mul_zero] at he
  refine ⟨sub_eq_zero.mp he,?_,?_,?_,hm⟩
  all_goals
    obtain ⟨ha,hb,hc,hd,_⟩ := h
    simp only [step,ha]
    positivity

def fixed : Bell :=
  ⟨1/2, Pstar*(1-Pstar)/2, Pstar^2/2, (1-Pstar)/2⟩

theorem fixed_face : fixed.face := by
  have hp := Pstar_pos
  have ht := sub_pos.mpr Pstar_lt
  exact ⟨rfl,by simp only [fixed]; positivity,by simp only [fixed]; positivity,
    by simp only [fixed]; positivity,by simp only [fixed]; ring⟩

theorem fixed_success : fixed.success = Pstar := by
  rw [square_form fixed_face.simplex]
  simp only [fixed]
  linear_combination quartic / 2

theorem fixed_step : fixed.step = fixed := by
  have hp := Pstar_pos
  rw [step,fixed_success]
  simp only [fixed,Bell.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp
  all_goals first | ring1 | nlinarith only [quartic] | linear_combination quartic

theorem expansion : (1 - 2*fixed.b)/fixed.success = √2 := by
  rw [fixed_success,div_eq_iff Pstar_pos.ne']
  simp only [fixed]
  linear_combination quadratic

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.square_form, ``Bell.lower, ``Bell.transverse, ``Bell.step_simplex, ``Bell.step_face, ``Bell.fixed_face, ``Bell.fixed_success, ``Bell.fixed_step, ``Bell.expansion] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
