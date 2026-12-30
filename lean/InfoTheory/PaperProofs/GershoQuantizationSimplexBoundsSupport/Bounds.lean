import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Real

noncomputable def upperPoly (x : ℝ) := x - x^3/3 + x^5/5 - x^7/7 + x^9/9

theorem upperPoly_deriv (x : ℝ) :
    HasDerivAt upperPoly (1 - x^2 + x^4 - x^6 + x^8) x := by
  have h := hasDerivAt_id' x
  convert (((h.sub ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5)).sub
    ((h.pow 7).div_const 7)).add ((h.pow 9).div_const 9) using 1
  · rfl
  norm_num
  <;> ring

theorem arctan_squeeze (x : ℝ) (hx : 0 ≤ x) :
    upperPoly x - x^11/11 ≤ arctan x ∧ arctan x ≤ upperPoly x := by
  have lo (t : ℝ) : HasDerivAt (fun y => arctan y - (upperPoly y - y^11/11))
      (t^12/(1+t^2)) t := by
    convert (hasDerivAt_arctan t).sub ((upperPoly_deriv t).sub
      (((hasDerivAt_id' t).pow 11).div_const 11)) using 1
    norm_num
    <;> field_simp
    <;> ring
  have hi (t : ℝ) : HasDerivAt (fun y => upperPoly y - arctan y)
      (t^10/(1+t^2)) t := by
    convert (upperPoly_deriv t).sub (hasDerivAt_arctan t) using 1
    field_simp
    <;> ring
  have a := monotone_of_deriv_nonneg (fun t => (lo t).differentiableAt)
    (fun t => by rw [(lo t).deriv]; positivity) hx
  have b := monotone_of_deriv_nonneg (fun t => (hi t).differentiableAt)
    (fun t => by rw [(hi t).deriv]; positivity) hx
  have h0 : upperPoly 0 = 0 := by norm_num [upperPoly]
  norm_num [h0] at a b
  exact ⟨by linarith, by linarith⟩

theorem roots :
    (1.4142135623730950488 < √2 ∧ √2 < 1.4142135623730950489) ∧
    (1.7320508075688772935 < √3 ∧ √3 < 1.7320508075688772936) ∧
    (0.9149914219956279980 < √(36/43) ∧ √(36/43) < 0.9149914219956279981) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals first
    | rw [lt_sqrt (by norm_num)]; norm_num
    | rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num

theorem angle_enclosure :
    0.04594046653604423 < arctan ((2-√3)/(3+2*√2)) ∧
    arctan ((2-√3)/(3+2*√2)) < 0.04594046653604442 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,_⟩ := roots
  have lo : 0.0459728133673441205 ≤ (2-√3)/(3+2*√2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hi : (2-√3)/(3+2*√2) ≤ 0.0459728133673441207 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  constructor
  · apply lt_of_lt_of_le _ (arctan_le_arctan_iff.mpr lo)
    apply lt_of_lt_of_le _ (arctan_squeeze _ (by norm_num)).1
    norm_num [upperPoly]
  · apply lt_of_le_of_lt (arctan_le_arctan_iff.mpr hi)
    apply lt_of_le_of_lt (arctan_squeeze _ (by norm_num)).2
    norm_num [upperPoly]

theorem tau_tight :
    0.9825607751572 < 1 / flagJ (54/43) (48/43) ∧
    1 / flagJ (54/43) (48/43) < 0.9825607751573 := by
  obtain ⟨⟨a,b⟩,_,⟨e,f⟩⟩ := roots
  obtain ⟨g,h⟩ := angle_enclosure
  have pos : 0 < arctan ((2-√3)/(3+2*√2)) := by linarith
  rw [flag_integral, ← flag_angle, div_div_eq_mul_div, one_mul]
  constructor
  · calc
      _ < (0.9149914219956279980:ℝ)^3 / (1.4142135623730950489 *
        (12 * 0.04594046653604442)) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (0.9149914219956279981:ℝ)^3 / (1.4142135623730950488 *
        (12 * 0.04594046653604423)) := by gcongr
      _ < _ := by norm_num

theorem simplex_enclosures :
    (0.982560775157 < 1 / flagJ (54/43) (48/43) ∧
     1 / flagJ (54/43) (48/43) < 0.982560775158) ∧
    (0.0778749847024 < ((4*π/3) * (1 / flagJ (54/43) (48/43))) ^ ((-2:ℝ)/3) / 5 ∧
     ((4*π/3) * (1 / flagJ (54/43) (48/43))) ^ ((-2:ℝ)/3) / 5 < 0.0778749847025) := by
  obtain ⟨hl,hu⟩ := tau_tight
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  let v := 4*π/3 * (1 / flagJ (54/43) (48/43))
  have l : 4 * (3.14159265358979323846:ℝ) / 3 * 0.9825607751572 ≤ v := by
    unfold v
    gcongr <;> first | exact pi_gt_d20.le | exact hl.le
  have u : v ≤ 4 * (3.14159265358979323847:ℝ) / 3 * 0.9825607751573 := by
    have hpos : 0 ≤ 1 / flagJ (54/43) (48/43) := by linarith
    unfold v
    gcongr <;> first | exact pi_lt_d20.le | exact hu.le
  have hv : 0 < v := by linarith
  have cube : (v ^ ((-2:ℝ)/3) / 5)^3 = 1/(125*v^2) := by
    rw [div_pow, ← rpow_mul_natCast hv.le]
    norm_num [show (-2:ℝ)/3*3 = -2 by norm_num, rpow_neg hv.le, rpow_two]
    field_simp
  have mono := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow (R := ℝ)
  constructor
  · apply mono.lt_iff_lt.mp
    rw [cube]
    calc
      _ < 1/(125*(4 * (3.14159265358979323847:ℝ) / 3 * 0.9825607751573)^2) := by norm_num
      _ ≤ _ := by gcongr
  · apply mono.lt_iff_lt.mp
    rw [cube]
    calc
      _ ≤ 1/(125*(4 * (3.14159265358979323846:ℝ) / 3 * 0.9825607751572)^2) := by gcongr
      _ < _ := by norm_num

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
