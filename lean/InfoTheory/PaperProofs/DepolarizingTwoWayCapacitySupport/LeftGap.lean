import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Residual
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman

theorem nonnegative_left {d c T y : ℝ} (hd : 1 < d) (hc : c < d)
    (hT : T < 1) (he : gap d 1 c T = 0) (hy : 0 < y) (hu : y ≤ T) :
    0 ≤ gap d 1 c y := by
  rcases hu.eq_or_lt with h|h
  · exact (h ▸ he.ge : 0 ≤ gap d 1 c y)
  have hd' := zero_lt_one.trans hd
  have h0 : gap d 1 c 0 = 0 := by simp [gap,crossLog,hd'.ne']
  by_contra! hn
  obtain ⟨x,hx,h₁⟩ := gap_mvt le_rfl hy (h.trans (hT.trans hd)) (h.trans hT) c
  obtain ⟨z,hz,h₂⟩ := gap_mvt hy.le h (hT.trans hd) hT c
  have hx' : ¬0 < slopeGap d 1 c x := by
    rw [h₁,h0,sub_zero,sub_zero]
    exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hn.le hy.le)
  have hz' : 0 < slopeGap d 1 c z := by
    rw [h₂,he,zero_sub]
    exact div_pos (neg_pos.mpr hn) (sub_pos.mpr h)
  rw [gap_sign hx.1.le (hx.2.trans (h.trans (hT.trans hd))) (hx.2.trans (h.trans hT))] at hx'
  rw [gap_sign (hy.trans hz.1).le (hz.2.trans (hT.trans hd)) (hz.2.trans hT)] at hz'
  have hs : x^2 < z^2 := by nlinarith [hx.1,hx.2,hz.1]
  linarith only [not_lt.mp hx',hz',mul_pos (sub_pos.mpr hc) (sub_pos.mpr hs)]

theorem reciprocal_cross {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    crossLog (1/v) (1/u) = crossLog u v := by
  unfold crossLog
  rw [show 1/v + 1/u = (u+v)/(u*v) by field_simp,
      show 1/v - 1/u = (u-v)/(u*v) by field_simp,
      div_div_div_cancel_right₀ (by positivity : u*v ≠ 0)]

theorem dual_left {a b u : ℝ} (h : Params a b) (hβ : beta a b < b) (hu : a ≤ u) :
    0 ≤ crossLog u b - beta a b * crossLog u 1 := by
  have ha := h.al
  have hb := h.bl
  have ht := h.bu
  have hd : 1 < 1/b := (one_lt_div hb).mpr (by linarith)
  have hT : 1/a < 1 := (div_lt_one (by linarith)).mpr ha
  have hu' : 0 < u := by linarith
  have h₁ (x : ℝ) (hx : 0 < x) :
      gap (1/b) 1 (beta a b) (1/x) = crossLog x b - beta a b*crossLog x 1 := by
    unfold gap
    rw [reciprocal_cross hx hb,← reciprocal_cross hx zero_lt_one,div_one]
  have h₀ : gap (1/b) 1 (beta a b) (1/a) = 0 := by
    rw [h₁ a (by linarith)]
    have he : 0 < crossLog a 1 := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
    change crossLog a b - crossLog a b/crossLog a 1 * crossLog a 1 = 0
    rw [div_mul_cancel₀ _ he.ne',sub_self]
  have hh := nonnegative_left hd (hβ.trans (ht.trans hd)) hT h₀
    (show 0 < 1/u by positivity) (one_div_le_one_div_of_le (by linarith) hu)
  rw [h₁ u hu'] at hh
  exact hh

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.nonnegative_left, ``Carleman.reciprocal_cross, ``Carleman.dual_left] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
