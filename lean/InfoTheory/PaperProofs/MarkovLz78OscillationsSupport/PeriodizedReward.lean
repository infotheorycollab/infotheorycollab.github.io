import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier unfolding for lattice renewal rewards

A Fourier coefficient of the periodization is the corresponding whole-line
integral of the original reward against the Fourier character.
-/

noncomputable section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem integral_unit_periodization {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ x in (0 : ℝ)..1, ∑' l : ℤ, f (x + l)) = ∫ x, f x := by
  have hsum : HasSum (fun l : ℤ => ∫ x in Ioc (0 : ℝ) 1, f (x + l)) (∫ x, f x) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      hf.hasSum_intervalIntegral_comp_add_int
  have hnorm : Summable (fun l : ℤ => ∫ x in Ioc (0 : ℝ) 1, ‖f (x + l)‖) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      hf.norm.hasSum_intervalIntegral_comp_add_int.summable
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← integral_tsum_of_summable_integral_norm
      (fun l : ℤ => (hf.comp_add_right (l : ℝ)).integrableOn) hnorm]
  exact hsum.tsum_eq

theorem fourierCoeffOn_zero_eq_integral {d : ℝ} (hd : 0 < d) (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn hd f k =
      (1 / d : ℝ) • ∫ x in (0 : ℝ)..d, fourier (-k) (x : AddCircle d) * f x := by
  simpa only [fourier_coe_apply, sub_zero, smul_eq_mul] using
    fourierCoeffOn_eq_integral f k hd

private theorem fourier_unit_add_int (k l : ℤ) (x : ℝ) :
    fourier k ((x + l : ℝ) : AddCircle (1 : ℝ)) = fourier k (x : AddCircle (1 : ℝ)) := by
  have hl : ((l : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← mul_one (l : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  rw [AddCircle.coe_add, hl, add_zero]

set_option maxHeartbeats 500000 in
/-- Unfold the coefficient by translating the unit interval across the integer lattice. -/
theorem fourierCoeffOn_unit_periodization {f : ℝ → ℂ} (hf : Integrable f) (k : ℤ) :
    fourierCoeffOn zero_lt_one (fun x => ∑' l : ℤ, f (x + l)) k =
      ∫ x : ℝ, fourier (-k) (x : AddCircle (1 : ℝ)) * f x := by
  have hchar : Continuous (fun x : ℝ => fourier (-k) (x : AddCircle (1 : ℝ))) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hnorm (x : ℝ) : ‖fourier (-k) (x : AddCircle (1 : ℝ))‖ = 1 := by
    rw [fourier_apply, Circle.norm_coe]
  let g (x : ℝ) : ℂ := fourier (-k) (x : AddCircle (1 : ℝ)) * f x
  have hint : Integrable g := by
    refine hf.norm.mono' (hchar.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    simp only [g, norm_mul, hnorm, one_mul, le_refl]
  have hfun (x : ℝ) : fourier (-k) (x : AddCircle (1 : ℝ)) * (∑' l : ℤ, f (x + l)) =
      ∑' l : ℤ, g (x + l) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l => by simp only [g, fourier_unit_add_int]
  calc
    _ = ∫ x in (0 : ℝ)..1, fourier (-k) (x : AddCircle (1 : ℝ)) * (∑' l : ℤ, f (x + l)) := by
      simpa only [div_one, one_smul] using
        fourierCoeffOn_zero_eq_integral zero_lt_one (fun x : ℝ => ∑' l : ℤ, f (x + l)) k
    _ = ∫ x : ℝ, g x := by
      rw [funext hfun]
      exact integral_unit_periodization (f := g) hint

set_option maxHeartbeats 500000 in
/-- Unfold the coefficient over any positive period by scaling the unit-period identity. -/
theorem fourierCoeffOn_periodization {f : ℝ → ℂ} (hf : Integrable f)
    {d : ℝ} (hd : 0 < d) (k : ℤ) :
    fourierCoeffOn hd (fun x => ∑' l : ℤ, f (x + (l : ℝ) * d)) k =
      (1 / d : ℝ) • ∫ x : ℝ, fourier (-k) (x : AddCircle d) * f x := by
  have hscale (x : ℝ) :
      fourier (-k) ((d * x : ℝ) : AddCircle d) = fourier (-k) (x : AddCircle (1 : ℝ)) := by
    rw [fourier_coe_apply, fourier_coe_apply]
    push_cast
    congr 1
    field_simp [hd.ne']
  let g (x : ℝ) : ℂ := fourier (-k) (x : AddCircle d) * f x
  let G (x : ℝ) : ℂ := fourier (-k) (x : AddCircle d) * ∑' l : ℤ, f (x + (l : ℝ) * d)
  have hG (x : ℝ) :
      G (d * x) = fourier (-k) (x : AddCircle (1 : ℝ)) * ∑' l : ℤ, f (d * (x + l)) := by
    unfold G
    rw [hscale]
    congr 1
    exact tsum_congr fun l => congrArg f (by ring)
  have hg (x : ℝ) : g (d * x) = fourier (-k) (x : AddCircle (1 : ℝ)) * f (d * x) := by
    unfold g
    rw [hscale]
  calc
    _ = (1 / d : ℝ) • ∫ x in (0 : ℝ)..d, G x :=
      fourierCoeffOn_zero_eq_integral hd (fun x => ∑' l : ℤ, f (x + (l : ℝ) * d)) k
    _ = ∫ x in (0 : ℝ)..1, G (d * x) := by
      rw [intervalIntegral.integral_comp_mul_left G hd.ne']
      simp [one_div]
    _ = fourierCoeffOn zero_lt_one (fun x => ∑' l : ℤ, f (d * (x + l))) k := by
      simp only [hG]
      symm
      simpa only [div_one, one_smul] using
        fourierCoeffOn_zero_eq_integral zero_lt_one (fun x : ℝ => ∑' l : ℤ, f (d * (x + l))) k
    _ = ∫ x : ℝ, g (d * x) := by
      rw [fourierCoeffOn_unit_periodization (hf.comp_mul_left' hd.ne'), funext hg]
    _ = (1 / d : ℝ) • ∫ x : ℝ, g x := by
      simpa only [one_div, abs_of_pos (inv_pos.mpr hd)] using Measure.integral_comp_mul_left g d

/-- A shift of the periodized reward introduces the Fourier phase at that shift. -/
theorem fourierCoeffOn_periodization_add {f : ℝ → ℂ} (hf : Integrable f)
    {d : ℝ} (hd : 0 < d) (a : ℝ) (k : ℤ) :
    fourierCoeffOn hd (fun x => ∑' l : ℤ, f (x + a + (l : ℝ) * d)) k =
      (1 / d : ℝ) • (fourier k (a : AddCircle d) *
        ∫ x : ℝ, fourier (-k) (x : AddCircle d) * f x) := by
  let g (x : ℝ) : ℂ := fourier (-k) (x : AddCircle d) * f x
  have hphase (x : ℝ) :
      fourier (-k) (x : AddCircle d) =
        fourier k (a : AddCircle d) * fourier (-k) ((x + a : ℝ) : AddCircle d) := by
    simp only [fourier_apply, AddCircle.coe_add, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [mul_left_comm, ← Circle.coe_mul, ← AddCircle.toCircle_add, ← add_zsmul,
      add_neg_cancel, zero_zsmul, AddCircle.toCircle_zero]
    simp
  have hshift (x : ℝ) :
      fourier (-k) (x : AddCircle d) * f (x + a) = fourier k (a : AddCircle d) * g (x + a) := by
    rw [hphase]
    exact mul_assoc _ _ _
  have hform (x : ℝ) : (∑' l : ℤ, f (x + a + (l : ℝ) * d)) =
      ∑' l : ℤ, f ((x + (l : ℝ) * d) + a) :=
    tsum_congr fun l => congrArg f (by ring)
  simp_rw [hform]
  rw [fourierCoeffOn_periodization (hf.comp_add_right a) hd]
  simp_rw [hshift, integral_const_mul, integral_add_right_eq_self g a, g]

/-- Continuous rewards with two-sided exponential decay are integrable. -/
theorem integrable_exp_decay {f : ℝ → ℝ}
    (hf : Continuous f) {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ x, |f x| ≤ C * Real.exp (-c * |x|)) : Integrable f := by
  have hleft : IntegrableOn (fun x : ℝ => C * Real.exp (-c * |x|)) (Iic 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hc 0).const_mul C)
      (fun x hx => by rw [abs_of_nonpos hx, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  have hright : IntegrableOn (fun x : ℝ => C * Real.exp (-c * |x|)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul C)
      (fun x hx => by rw [abs_of_nonneg hx.le]) measurableSet_Ioi
  have hdom : Integrable (fun x : ℝ => C * Real.exp (-c * |x|)) := by
    simpa [Iic_union_Ioi, integrableOn_univ] using hleft.union hright
  exact hdom.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hbound x)

/-- A periodized, exponentially decaying reward is continuous on the period interval. -/
theorem continuousOn_periodization_exp_decay {f : ℝ → ℝ}
    (hf : Continuous f) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ x, |f x| ≤ C * Real.exp (-c * |x|)) {d : ℝ} (hd : 0 < d) (a : ℝ) :
    ContinuousOn (fun x => ∑' l : ℤ, f (x + a + (l : ℝ) * d)) (Icc 0 d) := by
  let A := C * Real.exp (c * (d + |a|))
  have hcd : -c * d < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hd
  have hs : Summable (fun l : ℤ => Real.exp (|-((l : ℝ))| * (-c * d))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine (Real.summable_exp_nat_mul_iff.mpr hcd).congr fun n => ?_
      rw [Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine (Real.summable_exp_nat_mul_iff.mpr hcd).congr fun n => ?_
      rw [Int.cast_neg, Int.cast_natCast, neg_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  refine continuousOn_tsum (u := fun l : ℤ => A * Real.exp (|-((l : ℝ))| * (-c * d)))
    (fun l => (hf.comp (by fun_prop)).continuousOn) (hs.mul_left A) ?_
  intro l x hx
  have hxabs : |x| ≤ d := by simpa only [abs_of_nonneg hx.1] using hx.2
  have habs : |x + a| ≤ d + |a| :=
    (abs_add_le x a).trans (add_le_add hxabs le_rfl)
  have htri := abs_add_le (x + a + (l : ℝ) * d) (-(x + a))
  have hdiff : x + a + (l : ℝ) * d + -(x + a) = (l : ℝ) * d := by ring
  rw [hdiff, abs_neg, abs_mul, abs_of_pos hd] at htri
  rw [Real.norm_eq_abs]
  refine (hbound _).trans ?_
  unfold A
  rw [abs_neg, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  have h := mul_le_mul_of_nonneg_left
    (show |(l : ℝ)| * d ≤ |x + a + (l : ℝ) * d| + (d + |a|) by linarith) hc.le
  linarith

end InfoTheory.PaperProofs.MarkovLz78Oscillations
