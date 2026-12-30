import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodizedReward
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Moving the lattice-period coefficient integral down to the bottom
edge of a rectangle gains its exact exponential frequency factor. -/

noncomputable section

open Complex MeasureTheory Set
open scoped Interval

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A holomorphic remainder with matching vertical sides has its periodic
coefficient bounded by the lower-edge supremum and the contour factor. -/
theorem norm_fourierCoeffOn_le_of_strip_shift {d η B : ℝ} (hd : 0 < d) (hη : 0 ≤ η)
    {E : ℂ → ℂ} (hHol : DifferentiableOn ℂ E (Icc 0 d ×ℂ Icc (-η) 0))
    (hPer : ∀ y ∈ Icc (-η) 0, E ((d : ℂ) + (y : ℂ) * I) = E ((y : ℂ) * I))
    (hB : ∀ x ∈ Icc 0 d, ‖E ((x : ℂ) + ((-η : ℝ) : ℂ) * I)‖ ≤ B)
    (k : ℤ) :
    let u : ℝ := 2 * Real.pi * (k : ℝ) / d
    ‖fourierCoeffOn hd (fun x : ℝ => E (x : ℂ)) k‖ ≤ B * Real.exp (-(u * η)) := by
  intro u
  let chi := fun w : ℂ => Complex.exp (-I * (u : ℂ) * w)
  let R := fun w => chi w * E w
  let z : ℂ := ⟨0, -η⟩
  let w : ℂ := ⟨d, 0⟩
  have hchi : Differentiable ℂ chi := by dsimp only [chi]; fun_prop
  have hDiff : DifferentiableOn ℂ R ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    change DifferentiableOn ℂ R ([[0, d]] ×ℂ [[-η, 0]])
    rw [uIcc_of_le hd.le, uIcc_of_le (neg_nonpos.mpr hη)]
    exact hchi.differentiableOn.mul hHol
  have hChiD : chi (d : ℂ) = 1 := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hfreq : -I * (u : ℂ) * (d : ℂ) = ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      dsimp only [u]
      push_cast
      field_simp [hd']
    dsimp only [chi]
    rw [hfreq, Complex.exp_int_mul_two_pi_mul_I]
  have hChiAdd (a b : ℂ) : chi (a + b) = chi a * chi b := by
    simp only [chi, mul_add, Complex.exp_add]
  have hSides : (∫ y : ℝ in -η..0, R ((d : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in -η..0, R ((y : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (neg_nonpos.mpr hη)] at hy
    simp only [R, hChiAdd, hChiD, one_mul, hPer y hy]
  have hBoundary := integral_boundary_rect_eq_zero_of_differentiableOn R z w hDiff
  change (∫ x : ℝ in 0..d, R ((x : ℂ) + ((-η : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in 0..d, R ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) +
      I • (∫ y : ℝ in -η..0, R ((d : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ in -η..0, R (((0 : ℝ) : ℂ) + (y : ℂ) * I)) = 0 at hBoundary
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, hSides, add_sub_cancel_right] at hBoundary
  have hShift := sub_eq_zero.mp hBoundary
  have hChar (x : ℝ) : fourier (-k) (x : AddCircle d) = chi (x : ℂ) := by
    rw [fourier_coe_apply]
    dsimp only [chi]
    congr 1
    dsimp only [u]
    push_cast
    ring
  have hNorm (x : ℝ) : ‖chi ((x : ℂ) + ((-η : ℝ) : ℂ) * I)‖ = Real.exp (-(u * η)) := by
    dsimp only [chi]
    rw [Complex.norm_exp]
    congr 1
    simp [mul_add, Complex.mul_re, Complex.mul_im] <;> ring
  have hIntegral : ‖∫ x : ℝ in 0..d, R ((x : ℂ) + ((-η : ℝ) : ℂ) * I)‖ ≤
      (Real.exp (-(u * η)) * B) * d := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := d)
      (C := Real.exp (-(u * η)) * B) (f := fun x : ℝ => R ((x : ℂ) + ((-η : ℝ) : ℂ) * I)) (by
        intro x hx
        rw [uIoc_of_le hd.le] at hx
        dsimp only [R]
        rw [norm_mul, hNorm]
        exact mul_le_mul_of_nonneg_left (hB x (Ioc_subset_Icc_self hx)) (Real.exp_nonneg _))
    simpa only [sub_zero, abs_of_nonneg hd.le] using h
  simp_rw [fourierCoeffOn_zero_eq_integral hd, hChar]
  change ‖(1 / d : ℝ) • ∫ x : ℝ in 0..d, R (x : ℂ)‖ ≤ _
  rw [← hShift, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hd.le)]
  calc
    _ ≤ (1 / d) * ((Real.exp (-(u * η)) * B) * d) :=
      mul_le_mul_of_nonneg_left hIntegral (one_div_nonneg.mpr hd.le)
    _ = _ := by field_simp [hd.ne']

end InfoTheory.PaperProofs.MarkovLz78Oscillations
