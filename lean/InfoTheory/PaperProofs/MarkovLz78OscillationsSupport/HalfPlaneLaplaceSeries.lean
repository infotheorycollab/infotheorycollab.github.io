import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodizedLaplaceRates
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The geometric Laplace series is holomorphic for positive real part,
and the first-moment series is bounded by the inverse real part. -/

noncomputable section

open Complex MeasureTheory Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private def geometricLaplaceTerm (Q b : ℝ) (m : ℕ) (n : ℤ) (z : ℂ) : ℂ :=
  ((b * Q ^ n : ℝ) : ℂ) ^ m * Complex.exp (-((b * Q ^ n : ℝ) : ℂ) * z)

/-- The Laplace series of the geometric family of rates. -/
def geometricLaplaceSeries (Q b : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, geometricLaplaceTerm Q b m n z

private theorem norm_geometricLaplaceTerm_eq {Q b : ℝ} (hQ : 0 < Q) (hb : 0 < b)
    (m : ℕ) (n : ℤ) (z : ℂ) :
    ‖geometricLaplaceTerm Q b m n z‖ = (b * Q ^ n) ^ m * Real.exp (-((b * Q ^ n) * z.re)) := by
  have hrate : 0 < b * Q ^ n := mul_pos hb (zpow_pos hQ _)
  simp only [geometricLaplaceTerm, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hrate.le, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, neg_mul]

/-- At real arguments the complex rate series is the complex cast of
the usual positive real rate sum. -/
theorem geometricLaplaceSeries_ofReal (Q b : ℝ) (m : ℕ) (x : ℝ) :
    geometricLaplaceSeries Q b m (x : ℂ) =
      ((∑' n : ℤ, (b * Q ^ n) ^ m * Real.exp (-(b * Q ^ n) * x) : ℝ) : ℂ) := by
  simp only [geometricLaplaceSeries, geometricLaplaceTerm, Complex.ofReal_tsum, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Local normal convergence permits differentiation in the open
right half-plane. -/
theorem hasDerivAt_geometricLaplaceSeries {Q b : ℝ} (hQ : 1 < Q) (hb : 0 < b)
    {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (geometricLaplaceSeries Q b m) (-geometricLaplaceSeries Q b (m + 1) z) z := by
  have hQ' : 0 < Q := zero_lt_one.trans hQ
  let a := z.re / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  let U : Set ℂ := {w | a < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hZU : z ∈ U := by change z.re / 2 < z.re; linarith
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hU z hZU
  have hCe : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  let UBound (j : ℕ) (n : ℤ) := (b * Q ^ n) ^ j * Real.exp (-(a * (b * Q ^ n)))
  have hSumBound (j : ℕ) (hj : 0 < j) : Summable (UBound j) :=
    summable_geometricRate_pow_mul_exp hQ ha hb hj
  have hBound (j : ℕ) (n : ℤ) (w : ℂ) (hw : w ∈ Metric.ball z r) :
      ‖geometricLaplaceTerm Q b j n w‖ ≤ UBound j n := by
    rw [norm_geometricLaplaceTerm_eq hQ' hb]
    have hRate : 0 ≤ b * Q ^ n := (mul_pos hb (zpow_pos hQ' _)).le
    have hw' : a ≤ w.re := (show a < w.re from hBall hw).le
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg
        (by simpa only [mul_comm a (b * Q ^ n)] using mul_le_mul_of_nonneg_left hw' hRate))) (pow_nonneg hRate _)
  have hD (n : ℤ) (w : ℂ) :
      HasDerivAt (geometricLaplaceTerm Q b m n) (-geometricLaplaceTerm Q b (m + 1) n w) w := by
    let rate : ℂ := ((b * Q ^ n : ℝ) : ℂ)
    convert ((Complex.hasDerivAt_exp (-rate * w)).comp w (hasDerivAt_const_mul (-rate))).const_mul (rate ^ m) using 1
    · funext y
      rfl
    · simp only [geometricLaplaceTerm, pow_succ, rate]
      ring
  have hSum : Summable (fun n => geometricLaplaceTerm Q b m n z) :=
    Summable.of_norm_bounded (hSumBound m hm) (fun n => hBound m n z hCe)
  unfold geometricLaplaceSeries
  rw [← tsum_neg]
  exact hasDerivAt_tsum_of_isPreconnected (g := geometricLaplaceTerm Q b m)
    (g' := fun n w => -geometricLaplaceTerm Q b (m + 1) n w)
    (hSumBound (m + 1) (Nat.succ_pos m)) Metric.isOpen_ball (convex_ball z r).isPreconnected
    (fun n w _ => hD n w) (fun n w hw => by rw [norm_neg]; exact hBound (m + 1) n w hw)
    hCe hSum hCe

/-- The positive real periodization bounds the norm of the complex
first-moment rate series. -/
theorem norm_geometricLaplaceSeries_le_periodized {d : ℝ} (hd : 0 < d) (a : ℝ) {z : ℂ}
    (hz : 0 < z.re) :
    ‖geometricLaplaceSeries (Real.exp d) (Real.exp a) 1 z‖ ≤
      periodizedLaplaceRates d a (Real.log z.re) / (d * z.re) := by
  have hSum : Summable (fun n => ‖geometricLaplaceTerm (Real.exp d) (Real.exp a) 1 n z‖) := by
    refine (summable_geometricRate_pow_mul_exp (Real.one_lt_exp_iff.mpr hd) hz (Real.exp_pos a)
      (m := 1) Nat.one_pos).congr fun n => ?_
    rw [norm_geometricLaplaceTerm_eq (Real.exp_pos d) (Real.exp_pos a)]
    rw [mul_comm z.re]
  let S := fun n : ℤ => (Real.exp a * Real.exp d ^ n) *
    Real.exp (-((Real.exp a * Real.exp d ^ n) * z.re))
  have hBound : ‖geometricLaplaceSeries (Real.exp d) (Real.exp a) 1 z‖ ≤ ∑' n, S n := by
    have h := norm_tsum_le_tsum_norm hSum
    simpa only [geometricLaplaceSeries, S, norm_geometricLaplaceTerm_eq (Real.exp_pos d) (Real.exp_pos a), pow_one] using h
  refine hBound.trans_eq ?_
  have hPeriod : periodizedLaplaceRates d a (Real.log z.re) = d * (z.re * ∑' n, S n) := by
    rw [periodizedLaplaceRates_eq_geometric, Real.exp_log hz]
    apply congrArg (d * ·)
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [S]
    rw [mul_assoc, mul_comm z.re (Real.exp a * Real.exp d ^ n)]
  rw [hPeriod]
  field_simp [hd.ne', hz.ne']
  <;> ring

/-- For a fixed positive period the first-moment rate series grows at
most like the inverse inward distance. -/
theorem exists_norm_geometricLaplaceSeries_le_inv_re {d : ℝ} (hd : 0 < d) (a : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 0 < z.re →
      ‖geometricLaplaceSeries (Real.exp d) (Real.exp a) 1 z‖ ≤ B / z.re := by
  have hBound := (periodizedLaplaceRates_periodic d a).isBounded_of_continuous hd.ne'
    (continuous_periodizedLaplaceRates hd a)
  obtain ⟨B, hB⟩ := hBound.bddAbove
  refine ⟨max B 0 / d, div_nonneg (le_max_right _ _) hd.le, fun z hz => ?_⟩
  refine (norm_geometricLaplaceSeries_le_periodized hd a hz).trans ?_
  rw [div_div]
  exact div_le_div_of_nonneg_right ((hB (mem_range_self (Real.log z.re))).trans (le_max_left _ _)) (mul_nonneg hd.le hz.le)

/-- Integrating the inverse inward-distance bound along a horizontal
segment gives logarithmic growth toward the imaginary boundary. -/
theorem norm_le_log_of_horizontal_deriv_bound {F F' : ℂ → ℂ} {B : ℝ}
    (hDeriv : ∀ w, 0 < w.re → HasDerivAt F (F' w) w)
    (hCont : ContinuousOn F' {w : ℂ | 0 < w.re})
    (hB : ∀ w, 0 < w.re → ‖F' w‖ ≤ B / w.re)
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (y : ℝ) :
    ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ ‖F (1 + (y : ℂ) * I)‖ + B * (-Real.log x) := by
  let path := fun t : ℝ => (t : ℂ) + (y : ℂ) * I
  let G := fun t => F (path t)
  let G' := fun t => F' (path t)
  have hRe (t : ℝ) : (path t).re = t := by simp [path, Complex.add_re, Complex.mul_re]
  have hPath : Continuous path := by dsimp only [path]; fun_prop
  have hPos (t : ℝ) (ht : t ∈ Icc x 1) : 0 < (path t).re := by
    rw [hRe]
    exact hx.trans_le ht.1
  have hG' : ContinuousOn G' (Icc x 1) :=
    hCont.comp hPath.continuousOn hPos
  have hInt : IntervalIntegrable G' volume x 1 := hG'.intervalIntegrable_of_Icc hx₁
  have hG (t : ℝ) (ht : t ∈ uIcc x 1) : HasDerivAt G (G' t) t := by
    have ht' : t ∈ Icc x 1 := by simpa only [uIcc_of_le hx₁] using ht
    have hComplex : HasDerivAt (fun w : ℂ => F (w + (y : ℂ) * I)) (G' t) (t : ℂ) :=
      HasDerivAt.comp_add_const (t : ℂ) ((y : ℂ) * I) (hDeriv (path t) (hPos t ht'))
    exact hComplex.comp_ofReal
  have hFTC : (∫ t in x..1, G' t) = G 1 - G x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG hInt
  have hInv : IntervalIntegrable (fun t : ℝ => B * t⁻¹) volume x 1 := by
    have hId : ContinuousOn (fun t : ℝ => t) (Icc x 1) := continuousOn_id
    have h : ContinuousOn (fun t : ℝ => B * t⁻¹) (Icc x 1) :=
      (hId.inv₀ (fun t ht => (hx.trans_le ht.1).ne')).const_mul B
    exact h.intervalIntegrable_of_Icc hx₁
  have hIntNorm : ‖∫ t in x..1, G' t‖ ≤ B * (-Real.log x) := calc
    _ ≤ ∫ t in x..1, ‖G' t‖ := intervalIntegral.norm_integral_le_integral_norm hx₁
    _ ≤ ∫ t in x..1, B * t⁻¹ :=
      intervalIntegral.integral_mono_on hx₁ hInt.norm hInv (fun t ht => by
        simpa only [G', hRe, div_eq_mul_inv] using hB (path t) (hPos t ht))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx zero_lt_one, one_div, Real.log_inv]
  have hDifference : ‖G x - G 1‖ ≤ B * (-Real.log x) := by
    rw [norm_sub_rev, ← hFTC]
    exact hIntNorm
  have hGrowth : ‖G x‖ ≤ ‖G 1‖ + B * (-Real.log x) := calc
    _ = ‖G 1 + (G x - G 1)‖ := congrArg norm (by ring)
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hDifference)
  simpa only [G, path, Complex.ofReal_one] using hGrowth

end InfoTheory.PaperProofs.MarkovLz78Oscillations
