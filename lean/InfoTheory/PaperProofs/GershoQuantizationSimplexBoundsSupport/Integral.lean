import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Dihedral
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Real

noncomputable def flagPrimitive (x : ℝ) :=
  arctan ((2-√3)*x / (√(8+x^2) + 2*√2))

theorem flag_algebra (r x : ℝ) (hr : 0 < r) (hs : r^2 = 8+x^2) :
    1 / (1 + ((2-√3)*x / (r + 2*√2))^2) *
      ((2-√3)*(r+2*√2) - (2-√3)*x*(x/r)) / (r+2*√2)^2 =
    1 / (√2*r*(r+√6)) := by
  have h2 := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h6 : √6 = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  let k := 2-√3
  let a := 2*√2
  have ha : 0 < a := by unfold a; positivity
  have h : (r+a)^2 + (k*x)^2 = (r+a) * (4*k) * (r+√6) := by
    have hk : k^2 = 4*k-1 := by unfold k; nlinarith
    have hx : x^2 = (r+a)*(r-a) := by unfold a; nlinarith
    rw [mul_pow, hx, hk, h6]
    unfold k a
    linear_combination 4*√2*(r+2*√2) * h3
  have e : k*(r+a) - k*x*(x/r) = k*a*(r+a)/r := by
    field_simp
    unfold a
    linear_combination k * hs - 4*k*h2
  change 1 / (1 + (k*x / (r+a))^2) * (k*(r+a)-k*x*(x/r)) / (r+a)^2 = _
  have z : 1 + (k*x / (r+a))^2 = ((r+a) * (4*k) * (r+√6))/(r+a)^2 := by
    rw [← h, add_div, div_self (by positivity), div_pow]
  have hk : 0 < k := by
    unfold k
    nlinarith [sqrt_nonneg 3]
  rw [e, z]
  field_simp
  unfold a
  nlinarith

theorem flag_deriv (x : ℝ) :
    HasDerivAt flagPrimitive (1 / (√2*√(8+x^2)*(√(8+x^2)+√6))) x := by
  have hx : 0 < 8 + x^2 := by positivity
  have dr : HasDerivAt (fun t : ℝ => √(8+t^2)) (x/√(8+x^2)) x := by
    convert (((hasDerivAt_id' x).pow 2).const_add 8).sqrt hx.ne' using 1
    norm_num
    <;> ring
  have h := ((((hasDerivAt_id' x).const_mul (2-√3)).div
    (dr.add_const (2*√2)) (by positivity)).arctan)
  rw [Pi.div_apply, mul_one, ← mul_div_assoc, flag_algebra _ _ (by positivity) (sq_sqrt hx.le)] at h
  exact h

noncomputable def flagj (w u : ℝ) :=
  2 / (√w * √(3*u/4) * (√w + √(3*u/4)))

noncomputable def flagJ (w u : ℝ) :=
  ∫ v in (0:ℝ)..1, flagj (u + (w-u)*v^2) u

theorem flag_scale (v : ℝ) :
    flagj (48/43 + (54/43-48/43)*v^2) (48/43) =
    (12*√2 / (√(36/43))^3) * (1 / (√2*√(8+v^2)*(√(8+v^2)+√6))) := by
  have e : (48:ℝ)/43 + (54/43-48/43)*v^2 = (6/43)*(8+v^2) := by ring
  have b : √((36:ℝ)/43) = √(6/43) * √6 := by
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 6/43)]
    norm_num
  unfold flagj
  rw [e, show (3:ℝ)*(48/43)/4 = 36/43 by norm_num, b, sqrt_mul (by norm_num)]
  rw [← mul_add]
  field_simp
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

/-- Exact flag integral by a one-dimensional primitive. -/
theorem flag_integral :
    flagJ (54/43) (48/43) = √2 * (3*arccos (1/3) - π) / (√(36/43))^3 := by
  let f := fun v : ℝ => 1 / (√2*√(8+v^2)*(√(8+v^2)+√6))
  have hf : Continuous f := by
    unfold f
    apply Continuous.div (g := fun v : ℝ => √2*√(8+v^2)*(√(8+v^2)+√6)) continuous_const
    · fun_prop
    · intro v
      positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := flagPrimitive) (f' := f) (a := (0:ℝ)) (b := 1)
    (fun v _ => flag_deriv v) (hf.intervalIntegrable 0 1)
  have h₀ : flagPrimitive 0 = 0 := by simp [flagPrimitive]
  have h₁ : 12*flagPrimitive 1 = 3*arccos (1/3) - π := by
    unfold flagPrimitive
    rw [mul_one, one_pow, show (8:ℝ) + 1 = 3^2 by norm_num, sqrt_sq (by norm_num)]
    exact flag_angle
  unfold flagJ
  simp_rw [flag_scale]
  rw [intervalIntegral.integral_const_mul]
  unfold f at h
  rw [h, h₀, ← h₁]
  ring

/-- Exact identification in the simplex constant proposition. -/
theorem simplex_constant :
    ((4*π/3) * (1 / flagJ (54/43) (48/43))) ^ ((-2:ℝ)/3) / 5 =
      43/360 * (144:ℝ) ^ ((1:ℝ)/3) * ((3*arccos (1/3)-π)/(4*π)) ^ ((2:ℝ)/3) := by
  let a := 3*arccos (1/3)-π
  have ha : 0 < a := by unfold a; linarith [dihedral_interval.1]
  rw [flag_integral]
  generalize haeq : 3*arccos (1/3)-π = z at *
  have hz : 0 < z := by rw [← haeq]; exact ha
  apply (show Odd 3 from ⟨1,rfl⟩).pow_injective
  dsimp only
  rw [div_pow, mul_pow, mul_pow, ← rpow_mul_natCast (by positivity),
    ← rpow_mul_natCast (by positivity), ← rpow_mul_natCast (by positivity)]
  norm_num [show (-2:ℝ)/3*3 = -2 by norm_num, show (2:ℝ)/3*3 = 2 by norm_num,
    show (1:ℝ)/3*3 = 1 by norm_num, rpow_neg (by positivity), rpow_two]
  field_simp
  rw [show (6:ℕ) = 2*3 by decide, pow_mul, sq_sqrt (by norm_num), pow_mul,
    sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
  norm_num

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
