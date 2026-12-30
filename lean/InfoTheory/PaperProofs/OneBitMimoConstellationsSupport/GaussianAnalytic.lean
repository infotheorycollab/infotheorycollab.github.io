import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! An entire scalar series for the centered Gaussian sign mean. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter FormalMultilinearSeries MeasureTheory Real Set
open scoped Nat Topology

private noncomputable def gaussianPrimitiveCoeff (n : ℕ) : ℝ :=
  (n ! : ℝ)⁻¹ / (2 * (n : ℝ) + 1)

private noncomputable def gaussianPrimitiveSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  ofScalars ℝ gaussianPrimitiveCoeff

private theorem gaussianPrimitiveSeries_radius : gaussianPrimitiveSeries.radius = ⊤ := by
  apply top_unique
  rw [← NormedSpace.expSeries_radius_eq_top ℝ ℝ, NormedSpace.expSeries_eq_ofScalars]
  apply FormalMultilinearSeries.radius_le_of_le
  intro n
  change ‖ofScalars ℝ gaussianPrimitiveCoeff n‖ ≤ ‖ofScalars ℝ (fun j => (j ! : ℝ)⁻¹) n‖
  rw [ofScalars_norm, ofScalars_norm]
  have hp : 0 ≤ (n ! : ℝ)⁻¹ := by positivity
  have hd : 1 ≤ 2 * (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  unfold gaussianPrimitiveCoeff
  rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (div_nonneg hp (zero_le_one.trans hd))]
  exact div_le_self hp hd

private theorem analyticAt_gaussianPrimitiveSeries (t : ℝ) :
    AnalyticAt ℝ gaussianPrimitiveSeries.sum t := by
  apply gaussianPrimitiveSeries.analyticOnNhd
  rw [gaussianPrimitiveSeries_radius]
  exact edist_lt_top _ _

/-- The entire real power series obtained by formally integrating a
standard Gaussian exponential from zero. -/
noncomputable def gaussianPrimitive (t : ℝ) : ℝ :=
  t * gaussianPrimitiveSeries.sum (-(t ^ 2) / 2)

theorem analyticAt_gaussianPrimitive (t : ℝ) : AnalyticAt ℝ gaussianPrimitive t := by
  let f : ℝ → ℝ := fun x => -(x ^ 2) / 2
  have hid : AnalyticAt ℝ (fun x : ℝ => x) t := analyticAt_id
  have htwo : AnalyticAt ℝ (fun _ : ℝ => (2 : ℝ)) t := analyticAt_const
  have hneg : AnalyticAt ℝ (fun x : ℝ => -(x ^ 2)) t := (hid.fun_pow 2).neg
  have hf : AnalyticAt ℝ f t := hneg.fun_div htwo (by norm_num)
  have hseries : AnalyticAt ℝ (gaussianPrimitiveSeries.sum ∘ f) t :=
    (analyticAt_gaussianPrimitiveSeries (f t)).comp (f := f) hf
  change AnalyticAt ℝ ((fun x : ℝ => x) * (gaussianPrimitiveSeries.sum ∘ f)) t
  exact hid.mul hseries

private noncomputable def gaussianPrimitiveTerm (n : ℕ) (t : ℝ) : ℝ :=
  (gaussianPrimitiveCoeff n * (-1 / 2) ^ n) * t ^ (2 * n + 1)

private theorem gaussianPrimitive_eq_tsum :
    gaussianPrimitive = fun t => ∑' n, gaussianPrimitiveTerm n t := by
  funext t
  change t * ofScalarsSum gaussianPrimitiveCoeff (-(t ^ 2) / 2) = _
  rw [ofScalars_sum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [gaussianPrimitiveTerm, smul_eq_mul]
  rw [show -(t ^ 2) / 2 = (-1 / 2 : ℝ) * t ^ 2 by ring, mul_pow, pow_add, pow_mul, pow_one]
  ring

private theorem gaussianPrimitiveTerm_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (gaussianPrimitiveTerm n) ((-(t ^ 2) / 2) ^ n / (n ! : ℝ)) t := by
  have hd := (hasDerivAt_pow (2 * n + 1) t).const_mul
    (gaussianPrimitiveCoeff n * (-1 / 2) ^ n)
  have he : (gaussianPrimitiveCoeff n * (-1 / 2) ^ n) *
      ((↑(2 * n + 1) : ℝ) * t ^ (2 * n + 1 - 1)) = (-(t ^ 2) / 2) ^ n / (n ! : ℝ) := by
    simp only [gaussianPrimitiveCoeff, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat]
    rw [show -(t ^ 2) / 2 = (-1 / 2 : ℝ) * t ^ 2 by ring, mul_pow, pow_mul]
    field_simp [(show (2 : ℝ) * n + 1 ≠ 0 by positivity),
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  rw [he] at hd
  exact hd

theorem gaussianPrimitive_hasDerivAt (t : ℝ) :
    HasDerivAt gaussianPrimitive (exp (-(t ^ 2) / 2)) t := by
  let R := |t| + 1
  let U := Ioo (-R) R
  have hR : 0 < R := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have htd : t ∈ U := by
    refine ⟨?_, ?_⟩ <;> dsimp [R] <;> linarith only [neg_abs_le t, le_abs_self t]
  have h0 : (0 : ℝ) ∈ U := ⟨neg_lt_zero.mpr hR, hR⟩
  have ht0 : Summable (fun n => gaussianPrimitiveTerm n 0) := by simp [gaussianPrimitiveTerm]
  have hbound (n : ℕ) (x : ℝ) (hx : x ∈ U) :
      ‖(-(x ^ 2) / 2) ^ n / (n ! : ℝ)‖ ≤ (R ^ 2 / 2) ^ n / (n ! : ℝ) := by
    have hx' : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    have hs : x ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (hx'.trans (le_abs_self R))
    simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg x),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n ! : ℝ))]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs (by norm_num)) n) (by positivity)
  have h := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial (R ^ 2 / 2))
    (isOpen_Ioo : IsOpen U) (convex_Ioo (-R) R).isPreconnected
    (fun n x _ => gaussianPrimitiveTerm_hasDerivAt n x) hbound h0 ht0 htd
  rw [gaussianPrimitive_eq_tsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact h

theorem gaussianSignMean_eq_primitive :
    gaussianSignMean = fun t : ℝ => (2 * (sqrt (2 * π))⁻¹) * gaussianPrimitive t := by
  funext t
  let c : ℝ := 2 * (sqrt (2 * π))⁻¹
  let F := fun x : ℝ => gaussianSignMean x - c * gaussianPrimitive x
  have hD (x : ℝ) : HasDerivAt F 0 x := by
    have hm : HasDerivAt gaussianSignMean (c * exp (-(x ^ 2) / 2)) x := by
      convert gaussianSignMean_hasDerivAt x using 1
      rw [InfoTheory.PaperProofs.OpticalIntensityPeakPlateau.normalPdf_formula,
        show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
      dsimp [c]
      ring
    simpa only [F, sub_self] using hm.fun_sub ((gaussianPrimitive_hasDerivAt x).const_mul c)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (f' := fun _ => (0 : ℝ)) (fun x _ => hD x)
    (continuous_const.intervalIntegrable 0 t)
  have hF : F 0 = 0 := by simp [F, gaussianPrimitive]
  simp only [intervalIntegral.integral_zero, hF, sub_zero] at h
  exact sub_eq_zero.mp h.symm

theorem analyticAt_gaussianSignMean (t : ℝ) : AnalyticAt ℝ gaussianSignMean t := by
  rw [gaussianSignMean_eq_primitive]
  exact analyticAt_const.mul (analyticAt_gaussianPrimitive t)

theorem analyticAt_gaussianPlus (t : ℝ) : AnalyticAt ℝ gaussianPlus t := by
  have he : gaussianPlus = fun x => (gaussianSignMean x + 1) / 2 := by
    funext x
    unfold gaussianSignMean
    ring
  rw [he]
  exact ((analyticAt_gaussianSignMean t).add analyticAt_const).div analyticAt_const (by norm_num)

theorem analyticAt_gaussianDivergence (t : ℝ) : AnalyticAt ℝ gaussianDivergence t := by
  let p := fun u : ℝ => gaussianPlus (-u)
  let q := fun u : ℝ => 1 - p u
  have hp : AnalyticAt ℝ p t := (analyticAt_gaussianPlus (-t)).comp analyticAt_id.neg
  have hq : AnalyticAt ℝ q t := analyticAt_const.sub hp
  have hp₀ : 0 < p t := by
    have h := (gaussianSignMean_mem (-t)).1
    change -1 < 2 * p t - 1 at h
    linarith only [h]
  have hq₀ : 0 < q t := by
    have h := (gaussianSignMean_mem (-t)).2
    change 2 * p t - 1 < 1 at h
    dsimp [q]
    linarith only [h]
  change AnalyticAt ℝ (fun u => log 2 - binEntropy (p u)) t
  simp_rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]
  exact analyticAt_const.sub ((hp.neg.mul (hp.log hp₀)).add (hq.neg.mul (hq.log hq₀)))

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``analyticAt_gaussianPrimitive, ``gaussianPrimitive_hasDerivAt,
      ``gaussianSignMean_eq_primitive, ``analyticAt_gaussianSignMean,
      ``analyticAt_gaussianPlus, ``analyticAt_gaussianDivergence] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
