import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Trig
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Weights
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Reduction

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real

set_option maxHeartbeats 600000 in
theorem signed_radial {r c h : ℝ} (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) :
    h*(radial r h - radial r c + (h^2-c^2)*radial r c*slopeR c r) =
      2/r^2*signedG (c/r) (h/r) := by
  unfold signedG signedB signedD radial slopeR
  field_simp
  ring

theorem signed_flux {w u h : ℝ} (hw : 0 < w) (hu : 0 < u) (hh : 0 < h) :
    h*(flux w (h^2) - scalarF w u - (4*h^2/3-u)*deriv (scalarF w) u) =
      2*simplexTau/w*signedG (√(3*u/4)/√w) (h/√w) := by
  have hc : 0 < 3*u/4 := by positivity
  have k := signed_radial (sqrt_pos.mpr hw) (sqrt_pos.mpr hc) hh
  rw [sq_sqrt hw.le, sq_sqrt hc.le] at k
  rw [F_deriv hw hu,(smallU hw hu).deriv]
  unfold scalarF flux unsignedU flagj radial
  rw [sqrt_sq hh.le]
  unfold radial at k
  simp only [div_eq_mul_inv] at k ⊢
  linear_combination simplexTau*k

noncomputable def sideValue (w s A : ℝ) :=
  sin A*cos A*flux w ((s*sin A)^2)

theorem side_remainder {w u s A : ℝ} (hw : 0 < w) (hu : 0 < u) (hs : 0 < s) (hA : 0 < sin A) :
    s*(sideValue w s A - sin A*cos A*(scalarF w u +
      (4*s^2*sin A^2/3-u)*deriv (scalarF w) u)) =
      2*simplexTau/w * (cos A*signedG (√(3*u/4)/√w) (s/√w*sin A)) := by
  have k := signed_flux hw hu (mul_pos hs hA)
  rw [show s/√w*sin A = s*sin A/√w by ring]
  unfold sideValue
  linear_combination cos A*k

noncomputable def weightedFlux (A B C w s : ℝ) :=
  (sideValue w s A + sideValue w s B + sideValue w s C) /
    (sin A*cos A + sin B*cos B + sin C*cos C)

set_option maxHeartbeats 500000 in
theorem edge_tangent {A B C w s : ℝ} (hA : 0 < A) (hab : A ≤ B) (hbc : B ≤ C)
    (ha : A+B+C = π) (hs : 0 < s) (hw : s^2 ≤ w) (hv : w ≤ 49/36) :
    edgeTangent w (s^2) (triangleT A B C (s^2)) ≤ weightedFlux A B C w s := by
  have hB := hA.trans_le hab
  have hC := hB.trans_le hbc
  have p := sin_pos_of_pos_of_lt_pi hA (by linarith)
  have q := sin_pos_of_pos_of_lt_pi hB (by linarith)
  have r := sin_pos_of_pos_of_lt_pi hC (by linarith)
  have pos : 0 < w := (sq_pos_of_pos hs).trans_le hw
  have up : (0:ℝ)<48/43 := by norm_num
  have cp : 0 < √(3*(48/43)/4 : ℝ) := by positivity
  have wp := sqrt_pos.mpr pos
  have hx : 0.78 < √(3*(48/43)/4)/√w := by
    rw [lt_div_iff₀ wp]
    nlinarith [sq_sqrt pos.le,sq_sqrt (by norm_num : (0:ℝ) ≤ 3*(48/43)/4)]
  have hd : s/√w ≤ 1 := by rw [div_le_iff₀ wp,one_mul,le_sqrt hs.le pos.le]; exact hw
  have sign := signed_triangle hA hab hbc ha hx (div_pos hs wp) hd
  have den : 0 < sin A*cos A + sin B*cos B + sin C*cos C := by rw [triangle_sum ha]; positivity
  have ht : 0 < simplexTau := by unfold simplexTau; linarith [tau_tight.1]
  have k := mul_nonneg (show 0 ≤ 2*simplexTau/w by positivity) sign
  unfold weightedFlux edgeTangent
  rw [le_div_iff₀ den]
  apply le_of_mul_le_mul_left _ hs
  linear_combination k - side_remainder pos up hs p - side_remainder pos up hs q -
    side_remainder pos up hs r - (s*deriv (scalarF w) (48/43))*trig_weight ha (s^2)

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
