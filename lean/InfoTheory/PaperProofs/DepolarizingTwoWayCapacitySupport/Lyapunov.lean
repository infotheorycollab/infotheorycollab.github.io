import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Yield
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

def score (x : Bell) := (2*x.a-1)*(1-2*x.b)

def distillable (x : Bell) := x.simplex ∧ 1/2 < x.a

variable {x : Bell}

theorem score_bounds (h : x.distillable) :
    0 < x.score ∧ x.score ≤ 2*x.a-1 ∧ 2*x.a-1 ≤ 1 := by
  obtain ⟨⟨ha,hb,hc,hd,hs⟩,ht⟩ := h
  have h1 : 0 < 2*x.a-1 := by linarith
  have h2 : 0 < 1-2*x.b := by linarith
  unfold score
  exact ⟨mul_pos h1 h2,(mul_le_mul_of_nonneg_left (by linarith : 1-2*x.b ≤ 1)
    h1.le).trans (by simp),by linarith⟩

theorem distillable.step (h : x.distillable) : x.step.distillable := by
  refine ⟨step_simplex h.1,?_⟩
  have he := transverse h.1
  obtain ⟨hs,ht⟩ := h
  have hp := lower hs
  obtain ⟨_,_,hc,hd,hz⟩ := hs
  exact sub_pos.mp (he.symm ▸ mul_pos (div_pos (by linarith) (by linarith)) (sub_pos.mpr ht))

theorem score_formula (h : x.simplex) :
    x.step.score = x.score * (x.success-4*x.c*x.d)/x.success^2 := by
  have hp : 0 < x.success := by linarith [lower h]
  have he : 2*x.step.a-1 = x.score / x.success := by
    rw [show 2*x.step.a-1 = 2*(x.step.a-1/2) by ring,transverse h]
    unfold score
    ring
  rw [score,he,show x.step.b = 2*x.c*x.d/x.success by rfl]
  field_simp
  ring

theorem gain_numerator (h : x.distillable) :
    x.score * (x.c+x.d) ≤ x.success - 4*x.c*x.d - x.success^2 := by
  have hp := lower h.1
  have hq := score_bounds h
  obtain ⟨⟨_,hb,hc,hd,hs⟩,ht⟩ := h
  have h1 : x.score * (x.c+x.d) ≤ (x.a+x.b) - x.success := by
    have hz : 0 ≤ x.c+x.d := add_nonneg hc hd
    refine (mul_le_mul_of_nonneg_right hq.2.1 hz).trans ?_
    have he : x.c+x.d = 1-(x.a+x.b) := by linarith
    have hp' := mul_nonneg hb hz
    unfold success
    rw [he] at hp' ⊢
    nlinarith
  have h2 : (x.a+x.b) - x.success ≤ (x.a+x.b)^2 - x.success^2 := by
    have hp' := (mul_nonneg hq.1.le (add_nonneg hc hd)).trans h1
    nlinarith [mul_nonneg hp' (by linarith : 0 ≤ x.a+x.b+x.success-1)]
  apply (h1.trans h2).trans
  unfold success
  nlinarith only [sq_nonneg (x.c-x.d)]

theorem score_gain (h : x.distillable) :
    x.score^2*(x.c+x.d) ≤ x.step.score - x.score := by
  have hp : 0 < x.success := by linarith [lower h.1]
  have h1 := upper h.1
  have h2 := (score_bounds h).1
  have hz : 0 ≤ x.score^2*(x.c+x.d) :=
    mul_nonneg (sq_nonneg _) (add_nonneg h.1.2.2.1 h.1.2.2.2.1)
  rw [score_formula h.1,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  have ht : x.success^2 ≤ 1 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left ht hz,
    mul_le_mul_of_nonneg_left (gain_numerator h) h2.le]

theorem score_mono (h : x.distillable) : x.score ≤ x.step.score := by
  exact sub_nonneg.mp ((mul_nonneg (sq_nonneg _) (add_nonneg h.1.2.2.1 h.1.2.2.2.1)).trans
    (score_gain h))

/-- The one-step gain can vanish on c=d=0. The next round captures b. -/
theorem two_gain (h : x.distillable) :
    x.score^2*(1-x.a) ≤ x.step.step.score - x.score := by
  have hp := upper h.1
  have hq : 0 < x.success := by linarith [lower h.1]
  have hb := h.1.2.1
  have hd : x.b ≤ x.step.d := by
    simp only [step]
    rw [le_div_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left hp hb,h.2]
  have he : x.b ≤ x.step.c+x.step.d := by linarith [h.step.1.2.2.1]
  have hs : x.score^2 ≤ x.step.score^2 := by nlinarith [score_mono h,(score_bounds h).1]
  have ht := (mul_le_mul hs he hb (sq_nonneg _)).trans (score_gain h.step)
  rw [show 1-x.a = x.b + (x.c+x.d) by linarith [h.1.2.2.2.2],mul_add]
  linarith [score_gain h]

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.score_bounds, ``Bell.distillable.step, ``Bell.score_formula, ``Bell.gain_numerator, ``Bell.score_gain, ``Bell.score_mono, ``Bell.two_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
