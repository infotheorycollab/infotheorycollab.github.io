import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.BaseMoment
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.LeftGap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman

variable {a b x u : ℝ}

theorem inner_moment {v : ℝ} (ha : 1 < a) (hv : 0 < v)
    (hx : x ∈ Set.Icc (1:ℝ) (a^2)) :
    moment a v x = base a v x := (interior_potential ha hv hx).2

theorem on_support (h : Params a b) (he : rootEq a = log 3)
    (hx : x ∈ Set.Icc (1:ℝ) (a^2)) :
    U a b x = log ((4-x)/x) ∧ V a b x = log (4/(4-x)) := by
  have ha := h.al
  have hu : x < 4 := by nlinarith [h.eq,h.bl,hx.2]
  unfold U V
  rw [inner_moment ha (zero_lt_one.trans ha) hx,inner_moment ha h.bl hx,
    inner_moment ha zero_lt_one hx]
  exact ⟨U_base h he (zero_lt_one.trans_le hx.1) hu,V_base h hu⟩

theorem right_param (h : Params a b) (hx : a^2 < x) (hu : x < 4) :
    ∃ u, 0 < u ∧ u < b ∧ (x-1)*u^2 = x-a^2 := by
  have ha := h.al
  have hb := h.bl
  have hg := h.bu
  have h₁ : 0 < x-1 := by nlinarith
  have h₂ := div_pos (sub_pos.mpr hx) h₁
  refine ⟨_,Real.sqrt_pos.mpr h₂,?_,by rw [Real.sq_sqrt h₂.le,mul_div_cancel₀ _ h₁.ne']⟩
  rw [Real.sqrt_lt h₂.le hb.le]
  simp only [div_lt_iff₀ h₁]
  nlinarith [h.eq,mul_pos (sub_pos.mpr hu) (show 0 < 1-b^2 by nlinarith)]

theorem above_support (h : Params a b) (he : rootEq a = log 3)
    (hβ : beta a b < b) (hx : a^2 < x) (hu : x < 4) :
    log ((4-x)/x) < U a b x ∧ V a b x < log (4/(4-x)) := by
  obtain ⟨u,hl,hv,hw⟩ := right_param h hx hu
  have ha := h.al
  have hb := h.bl
  have ht := h.bu
  have hs : 0 < a^2-1 := by nlinarith
  have hx' : 0 < x := by nlinarith
  have hg : 0 < 4-x := by linarith
  unfold U V
  rw [right_moment ha hl (hv.trans (ht.trans ha)) hw (by rw [linear_a];positivity),
    right_moment ha hl hv hw (by rw [linear_b h];positivity),
    right_moment ha hl (hv.trans ht) hw (by rw [linear_one];exact hs)]
  have h₁ := gap_right hl hv (ht.trans ha) (le_refl (a/b))
  have h₂ := gap_right hl hv ht
    (hβ.trans (ht.trans ((one_lt_div hb).mpr (by linarith) : 1 < 1/b))).le
  unfold gap at h₁ h₂
  constructor
  · linarith only [U_base h he hx' hu,h₁]
  linarith only [V_base h hu,h₂]

theorem below_support (h : Params a b) (hβ : beta a b < b) (hx : 0 ≤ x) (hu : x < 1) :
    V a b x ≤ log (4/(4-x)) := by
  have ha := h.al
  have hb := h.bl
  have ht := h.bu
  have hs : 0 < a^2-1 := by nlinarith
  have h₁ : 0 < 1-x := by linarith
  have h₂ : 0 < (a^2-x)/(1-x) := div_pos (by nlinarith) h₁
  let u := √((a^2-x)/(1-x))
  have hl : a ≤ u := by
    unfold u
    rw [Real.le_sqrt (by linarith) h₂.le,le_div_iff₀ h₁]
    nlinarith [mul_nonneg hs.le hx]
  have hw : (x-1)*u^2 = x-a^2 := by
    unfold u
    rw [Real.sq_sqrt h₂.le,show x-1 = -(1-x) by ring,neg_mul,mul_div_cancel₀ _ h₁.ne']
    ring
  unfold V
  rw [left_moment ha hb (ht.trans (ha.trans_le hl)) hw
      (by rw [linear_b h];exact mul_pos (by linarith) hs),
    left_moment ha zero_lt_one (ha.trans_le hl) hw (by rw [linear_one];exact hs)]
  linarith only [V_base h (by linarith : x < 4),dual_left h hβ hl]

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.inner_moment, ``Carleman.on_support, ``Carleman.right_param, ``Carleman.above_support, ``Carleman.below_support] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
