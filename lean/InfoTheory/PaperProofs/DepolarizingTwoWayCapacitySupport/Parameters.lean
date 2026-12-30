import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Maximum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman

def side (a : ℝ) := √((4-a^2)/3)
def rootEq (a : ℝ) :=
  2*log ((1+a)/(1+side a)) + (a/side a-1)*log ((a+1)/(a-1))
def beta (a b : ℝ) := log ((a+b)/(a-b))/log ((a+1)/(a-1))
def objective (a b : ℝ) :=
  (log (12*b^2/(a^2-b^2))-a/b*log ((a+b)/(a-b)))/log 2

variable {a b : ℝ}
structure Params (a b : ℝ) : Prop where
  al : 1 < a
  au : a < √2
  bl : 0 < b
  bu : b < 1
  eq : a^2 + 3*b^2 = 4

theorem side_params (h : a ∈ Set.Ioo (1:ℝ) (√2)) : Params a (side a) := by
  have h₁ := h.1
  have h₂ := h.2
  have hu : 0 < (4-a^2)/3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he := Real.sq_sqrt hu.le
  exact ⟨h₁,h₂,Real.sqrt_pos.mpr hu,by unfold side;nlinarith,by unfold side;linarith⟩

theorem Params.side_eq (h : Params a b) : side a = b := by
  unfold side
  rw [show (4-a^2)/3 = b^2 by linarith [h.eq], Real.sqrt_sq h.bl.le]

theorem side_deriv (h : Params a b) : HasDerivAt side (-a/(3*b)) a := by
  have ha := h.al
  have hb := h.bl
  have hh : 0 < (4-a^2)/3 := by nlinarith [h.eq]
  have hd := (HasDerivAt.const_sub 4 ((hasDerivAt_id' a).pow 2)).div_const 3
  have hs := hd.sqrt hh.ne'
  change HasDerivAt side (_ / (2*side a)) a at hs
  rw [h.side_eq] at hs
  convert hs using 1
  norm_num
  <;> ring

theorem root_deriv (h : Params a b) :
    HasDerivAt rootEq (((b+a*(a/(3*b)))/b^2)*log ((a+1)/(a-1))) a := by
  have ha := h.al
  have hb := h.bl
  have hd := hasDerivAt_id' a
  have hw := side_deriv h
  have hp := ((HasDerivAt.const_add 1 hd).div (HasDerivAt.const_add 1 hw) (by rw [h.side_eq]; positivity)).log
    (by simp only [Pi.div_apply,h.side_eq];positivity)
  have hq := (hd.div hw (by rw [h.side_eq];positivity)).sub_const 1
  have hr := ((HasDerivAt.add_const 1 hd).div (HasDerivAt.sub_const 1 hd) (by linarith)).log
    (by simp only [Pi.div_apply]; exact (div_pos (by positivity) (by linarith)).ne')
  have he := (hp.const_mul 2).add (hq.mul hr)
  simp only [Pi.div_apply,h.side_eq] at he
  convert he using 1 <;> try rfl
  have : 0 < a-1 := by linarith
  field_simp
  <;> (have h₀ := h.eq; clear * - h₀; grind)

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.side_params, ``Carleman.Params.side_eq, ``Carleman.side_deriv, ``Carleman.root_deriv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
