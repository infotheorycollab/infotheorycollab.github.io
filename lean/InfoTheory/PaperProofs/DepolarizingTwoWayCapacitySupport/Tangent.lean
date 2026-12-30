import Mathlib.Analysis.Calculus.Deriv.Add
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Face
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

def line (u v w t : ℝ) : Bell :=
  ⟨fixed.a + u*t, fixed.b + v*t, fixed.c + w*t, fixed.d - (u+v+w)*t⟩

@[simp] theorem line_zero (u v w : ℝ) : line u v w 0 = fixed := by
  simp [line]

private theorem linear (x v : ℝ) : HasDerivAt (fun t => x + v*t) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul v).const_add x

private theorem negLinear (x v : ℝ) : HasDerivAt (fun t => x - v*t) (-v) 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul v).const_sub x

theorem success_dir (u v w : ℝ) :
    HasDerivAt (fun t => (line u v w t).success) (4 * fixed.b * (u+v)) 0 := by
  have h := (((linear fixed.a u).add (linear fixed.b v)).pow 2).add
    (((linear fixed.c w).add (negLinear fixed.d (u+v+w))).pow 2)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply,fixed]
  push_cast
  norm_num
  ring

private theorem quotient_dir (u v w : ℝ) {g : ℝ → ℝ} {z y : ℝ}
    (hg : HasDerivAt g z 0) (hy : g 0 / fixed.success = y) :
    HasDerivAt (fun t => g t / (line u v w t).success)
      ((z - y * (4 * fixed.b * (u+v))) / Pstar) 0 := by
  have h := hg.fun_div (success_dir u v w) (by simpa [fixed_success] using Pstar_pos.ne')
  rw [fixed_success] at hy
  rw [line_zero,fixed_success] at h
  refine h.congr_deriv ?_
  rw [← hy]
  have hp := Pstar_pos
  field_simp

def aa : ℝ := (-2*fixed.c - 4*fixed.b^2)/Pstar
def ab : ℝ := 2*(fixed.d-fixed.c)/Pstar
def ba : ℝ := (-2*fixed.d - 4*fixed.b*fixed.c)/Pstar
def bb : ℝ := 2*(fixed.c-fixed.d)/Pstar

/-- Jacobian applied to every direction in the normalized simplex chart. -/
theorem tangent (u v w : ℝ) :
    HasDerivAt (fun t => (line u v w t).step.a) (√2 * u) 0 ∧
    HasDerivAt (fun t => (line u v w t).step.b) (aa * (u+v) + ab*w) 0 ∧
    HasDerivAt (fun t => (line u v w t).step.c) (ba * (u+v) + bb*w) 0 := by
  have ha := linear fixed.a u
  have hb := linear fixed.b v
  have hc := linear fixed.c w
  have hd := negLinear fixed.d (u+v+w)
  refine ⟨?_,?_,?_⟩
  · have h := quotient_dir u v w ((ha.pow 2).add (hb.pow 2)) (y := fixed.a)
      (by simpa [step] using congrArg Bell.a fixed_step)
    refine h.congr_deriv ?_
    rw [← expansion,fixed_success]
    norm_num [fixed]
    ring
  · have h := quotient_dir u v w ((hc.const_mul 2).mul hd) (y := fixed.b)
      (by simpa [step] using congrArg Bell.b fixed_step)
    refine h.congr_deriv ?_
    norm_num [aa,ab]
    ring
  · have h := quotient_dir u v w ((hc.pow 2).add (hd.pow 2)) (y := fixed.c)
      (by simpa [step] using congrArg Bell.c fixed_step)
    refine h.congr_deriv ?_
    norm_num [ba,bb]
    ring

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.success_dir, ``Bell.tangent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
