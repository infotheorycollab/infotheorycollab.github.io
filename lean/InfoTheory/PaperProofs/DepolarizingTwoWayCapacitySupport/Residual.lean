import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Parameters
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open Set
def crossLog (a y : ℝ) := log ((a+y)/(a-y))
def gap (d v c y : ℝ) := crossLog d y - c*crossLog v y
def slopeGap (d v c y : ℝ) := 2*d/(d^2-y^2)-c*(2*v/(v^2-y^2))

variable {d v c y : ℝ}
theorem cross_deriv (hy : 0 ≤ y) (h : y < d) :
    HasDerivAt (crossLog d) (2*d/(d^2-y^2)) y := by
  have hd : 0 < d := hy.trans_lt h
  have hm := sub_pos.mpr h
  have h₁ := HasDerivAt.const_add d (hasDerivAt_id' y)
  have h₂ := HasDerivAt.const_sub d (hasDerivAt_id' y)
  have he := (h₁.div h₂ hm.ne').log (by
    simp only [Pi.div_apply]
    positivity)
  simp only [Pi.div_apply] at he
  convert he using 1 <;> try rfl
  rw [sq_sub_sq]
  field_simp
  <;> ring

theorem gap_deriv (hy : 0 ≤ y) (hd : y < d) (hv : y < v) (c : ℝ) :
    HasDerivAt (gap d v c) (slopeGap d v c y) y :=
  (cross_deriv hy hd).sub ((cross_deriv hy hv).const_mul c)

theorem gap_mvt {l u : ℝ} (hl : 0 ≤ l) (h : l < u) (hd : u < d) (hv : u < v) (c : ℝ) :
    ∃ z ∈ Ioo l u, slopeGap d v c z = (gap d v c u-gap d v c l)/(u-l) := by
  apply exists_hasDerivAt_eq_slope _ _ h
  · intro x hx
    exact (gap_deriv (hl.trans hx.1) (hx.2.trans_lt hd) (hx.2.trans_lt hv) c).continuousAt.continuousWithinAt
  exact fun x hx => gap_deriv (hl.trans hx.1.le) (hx.2.trans hd) (hx.2.trans hv) c

theorem gap_sign (hy : 0 ≤ y) (hd : y < d) (hv : y < v) :
    0 < slopeGap d v c y ↔ c*v*(d^2-y^2) < d*(v^2-y^2) := by
  unfold slopeGap
  rw [sub_pos,← mul_div_assoc,div_lt_div_iff₀ (by nlinarith : 0 < v^2-y^2)
    (by nlinarith : 0 < d^2-y^2)]
  constructor <;> intro h <;> linarith only [h]

theorem gap_right (hy : 0 < y) (hd : y < d) (hv : d < v) (hc : c ≤ v/d) :
    0 < gap d v c y := by
  have hd' := hy.trans hd
  have hv' := hd'.trans hv
  obtain ⟨z,hz,he⟩ := gap_mvt le_rfl hy hd (hd.trans hv) c
  have hs : 0 < slopeGap d v c z := by
    have hz' := hz.2.trans hd
    rw [gap_sign hz.1.le hz' (hz'.trans hv)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hv'.le) (by nlinarith [hz.1]))
    field_simp
    nlinarith only [mul_lt_mul_of_pos_right (by nlinarith : d^2 < v^2) (sq_pos_of_pos hz.1)]
  have h0 : gap d v c 0 = 0 := by
    simp [gap,crossLog,hd'.ne',hv'.ne']
  rwa [he,h0,sub_zero,sub_zero,div_pos_iff_of_pos_right hy] at hs

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.cross_deriv, ``Carleman.gap_deriv, ``Carleman.gap_mvt, ``Carleman.gap_sign, ``Carleman.gap_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
