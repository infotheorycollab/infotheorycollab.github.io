import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real

noncomputable def radial (r c : ℝ) := 2/(r*c*(r+c))
noncomputable def slopeR (r c : ℝ) := (1/r + 1/(r+c))/(2*r)

theorem radial_tangent {r s c : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hne : r ≠ s) :
    radial s c * (1-(r^2-s^2)*slopeR s c) < radial r c := by
  have he : radial r c - radial s c * (1-(r^2-s^2)*slopeR s c) =
      2*(r-s)^2*(2*r*s+r*c+s^2+2*s*c+c^2)/(c*r*(r+c)*(s*(s+c))^2)
      + radial s c * (r-s)^2*slopeR s c := by
    unfold radial slopeR
    field_simp
    ring
  rw [← sub_pos, he]
  unfold radial slopeR
  have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  positivity

theorem radial_differential {r c : ℝ → ℝ} {u a b : ℝ}
    (hr : 0 < r u) (hc : 0 < c u)
    (dr : HasDerivAt r (a/(2*r u)) u) (dc : HasDerivAt c (b/(2*c u)) u) :
    HasDerivAt (fun x => radial (r x) (c x))
      (-(radial (r u) (c u) * (a*slopeR (r u) (c u) + b*slopeR (c u) (r u)))) u := by
  have h := (hasDerivAt_const u (2:ℝ)).div ((dr.mul dc).mul (dr.add dc))
    (by change r u * c u * (r u+c u) ≠ 0; positivity)
  convert h using 1
  · rfl
  · simp only [Pi.mul_apply, Pi.add_apply, radial, slopeR]
    field_simp
    ring

noncomputable def unsignedU (r c t : ℝ) :=
  radial r c * ((1-t)*slopeR r c + 3/4*slopeR c r)

theorem unsignedU_anti {r s c t : ℝ} (hr : 0 < r) (hc : 0 < c) (ht : t ≤ 1) (h : r ≤ s) :
    unsignedU s c t ≤ unsignedU r c t := by
  have hs := hr.trans_le h
  have hn := sub_nonneg.mpr ht
  unfold unsignedU radial slopeR
  gcongr

theorem tangent_euler {r c W U t : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hw : r^2 = U + (W-U)*t) (hu : c^2 = 3*U/4) :
    W*t*radial r c*slopeR r c + U*unsignedU r c t = 3/2*radial r c := by
  unfold unsignedU
  have he : r^2*slopeR r c + c^2*slopeR c r = 3/2 := by
    unfold slopeR
    field_simp
    ring
  linear_combination radial r c * he - radial r c * slopeR r c * hw -
    radial r c * slopeR c r * hu

/-- Global strict tangent inequality, combining the change in w with the
u derivative at the new point, without a radial cutoff. -/
theorem radial_support {r s c W w U t : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hW : 0 < W) (hU : 0 < U) (ht : 0 < t) (ht' : t ≤ 1)
    (hw : r^2 = U+(w-U)*t) (hS : s^2 = U+(W-U)*t)
    (hu : c^2 = 3*U/4) (hne : w ≠ W) :
    (1-(w-W)*3/(2*W))*radial s c <
      radial r c - ((w-W)*U/W)*unsignedU r c t := by
  have diff : r^2-s^2 = (w-W)*t := by rw [hw,hS]; ring
  have e : r ≠ s := by
    intro eq
    rw [eq,sub_self] at diff
    exact mul_ne_zero (sub_ne_zero.mpr hne) ht.ne' diff.symm
  have le : (w-W)*U/W * unsignedU r c t ≤ (w-W)*U/W * unsignedU s c t := by
    rcases lt_or_gt_of_ne hne with h|h
    · have hlt := mul_neg_of_neg_of_pos (sub_neg.mpr h) ht
      exact mul_le_mul_of_nonpos_left (unsignedU_anti hr hc ht' (by nlinarith))
        (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hU.le) hW.le)
    · have hlt := mul_pos (sub_pos.mpr h) ht
      exact mul_le_mul_of_nonneg_left (unsignedU_anti hs hc ht' (by nlinarith))
        (div_nonneg (mul_nonneg (sub_nonneg.mpr h.le) hU.le) hW.le)
  have hh := radial_tangent hr hs hc e
  rw [diff] at hh
  have id : (1-(w-W)*3/(2*W))*radial s c + (w-W)*U/W*unsignedU s c t =
      radial s c * (1-(w-W)*t*slopeR s c) := by
    field_simp
    linear_combination 2*(w-W) * tangent_euler hs hc hS hu
  linarith

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
