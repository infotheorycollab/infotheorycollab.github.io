import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalHalfPlaneProfiles
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.HalfPlaneLaplaceSeries
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.LaplaceFourierCorrespondence
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-! The geometric rates in the second-derivative formula for the
canonical depth and mark functions. -/

noncomputable section

open Complex Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The weighted rate sum at the rates
`exp(c_i - c_j) * exp(d)^n`. -/
def canonicalHalfPlaneRateSum {s : ℕ} (M : PosMarkov s) (d : ℝ)
    (w : Fin s → ℂ) (i : Fin s) (z : ℂ) : ℂ :=
  (d : ℂ) * ∑ j, w j *
    geometricLaplaceSeries (Real.exp d) (Real.exp (M.potential i - M.potential j)) 1 z

private theorem periodizedLaplaceRates_eq_series_exp (d a x : ℝ) :
    (periodizedLaplaceRates d a x : ℂ) =
      (d : ℂ) * (Real.exp x : ℂ) * geometricLaplaceSeries (Real.exp d) (Real.exp a) 1 (Real.exp x : ℂ) := by
  rw [geometricLaplaceSeries_ofReal]
  simp only [pow_one, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [periodizedLaplaceRates_eq_geometric, mul_assoc d]
  apply congrArg (d * ·)
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [show -(Real.exp x * (Real.exp a * Real.exp d ^ n)) =
    -(Real.exp a * Real.exp d ^ n) * Real.exp x by ring, mul_assoc]

private theorem weighted_periodizedLaplaceRates_eq_rateSum {s : ℕ} (M : PosMarkov s)
    (d : ℝ) (w : Fin s → ℂ) (i : Fin s) (x : ℝ) :
    (∑ j, w j * (periodizedLaplaceRates d (M.potential i - M.potential j) x : ℂ)) =
      (Real.exp x : ℂ) * canonicalHalfPlaneRateSum M d w i (Real.exp x : ℂ) := by
  simp only [periodizedLaplaceRates_eq_series_exp, canonicalHalfPlaneRateSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem rateFourierAmplitude_eq_dstPhase {s : ℕ} (M : PosMarkov s)
    (d : ℝ) (w : Fin s → ℂ) (i : Fin s) (k : ℤ) :
    rateFourierAmplitude d (fun j => M.potential i - M.potential j) w k =
      ∑ j, Complex.exp (I * (((k : ℝ) * (2 * Real.pi / d) : ℝ) : ℂ) *
        ((M.potential i - M.potential j : ℝ) : ℂ)) * w j := by
  unfold rateFourierAmplitude
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (w j)]
  congr 2
  push_cast
  ring

/-- On the positive real axis the canonical depth function has the
printed second derivative with weights `α`. -/
theorem deriv2_canonicalHalfPlaneDepth_exp_real {s : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d)
    (i : Fin s) (x : ℝ) :
    deriv (deriv (canonicalHalfPlaneDepth M d i)) (Real.exp x : ℂ) =
      canonicalHalfPlaneRateSum M d (fun j => (M.alphaWeight j : ℂ)) i (Real.exp x : ℂ) := by
  let w := fun j => (M.alphaWeight j : ℂ)
  have hx : 0 < (Real.exp x : ℂ).re := Real.exp_pos x
  have hExp : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  have hWeight : (∑ j, w j) = 1 := by
    change (∑ j, (M.alphaWeight j : ℂ)) = 1
    rw [← Complex.ofReal_sum, M.sum_alphaWeight, Complex.ofReal_one]
  have hAmp : rateFourierAmplitude d (fun j => M.potential i - M.potential j) w =
      canonicalDepthAmplitude M d i :=
    funext (rateFourierAmplitude_eq_dstPhase M d w i)
  have hFourier := weighted_periodizedLaplaceRates_eq_kernelDerivatives hd
    (fun j => M.potential i - M.potential j) w x
  dsimp only at hFourier
  rw [hWeight, hAmp] at hFourier
  rw [(hasDerivAt_deriv_canonicalHalfPlaneDepth M hd i hx).deriv, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  apply (div_eq_iff hExp).mpr
  rw [← hFourier, weighted_periodizedLaplaceRates_eq_rateSum M d w i x, mul_comm]

/-- On the positive real axis each canonical mark coordinate has the
printed second derivative with its column of weights `β`. -/
theorem deriv2_canonicalHalfPlaneMark_exp_real {s : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d)
    (i j : Fin s) (x : ℝ) :
    deriv (deriv (canonicalHalfPlaneMark M d i j)) (Real.exp x : ℂ) =
      canonicalHalfPlaneRateSum M d (fun l => (M.betaWeight l j : ℂ)) i (Real.exp x : ℂ) := by
  let w := fun l => (M.betaWeight l j : ℂ)
  have hx : 0 < (Real.exp x : ℂ).re := Real.exp_pos x
  have hExp : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  have hWeight : (∑ l, w l) = 0 := by
    change (∑ l, (M.betaWeight l j : ℂ)) = 0
    rw [← Complex.ofReal_sum, M.sum_betaWeight, Complex.ofReal_zero]
  have hAmp : rateFourierAmplitude d (fun l => M.potential i - M.potential l) w =
      canonicalMarkAmplitude M d i j :=
    funext (rateFourierAmplitude_eq_dstPhase M d w i)
  have hFourier := weighted_periodizedLaplaceRates_eq_kernelDerivatives hd
    (fun l => M.potential i - M.potential l) w x
  dsimp only at hFourier
  rw [hWeight, hAmp, zero_add] at hFourier
  rw [(hasDerivAt_deriv_canonicalHalfPlaneMark M hd i j hx).deriv, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  apply (div_eq_iff hExp).mpr
  rw [← hFourier, weighted_periodizedLaplaceRates_eq_rateSum M d w i x, mul_comm]

private theorem eqOn_rightHalfPlane_of_eq_on_positive_reals {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F RightHalfPlane) (hG : DifferentiableOn ℂ G RightHalfPlane)
    (hReal : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ)) : EqOn F G RightHalfPlane := by
  have hOpen : IsOpen RightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hPre : IsPreconnected RightHalfPlane := (convex_halfSpace_re_gt 0).isPreconnected
  have hOne : (1 : ℂ) ∈ RightHalfPlane := by change 0 < (1 : ℂ).re; norm_num
  apply (hF.analyticOnNhd hOpen).eqOn_of_preconnected_of_mem_closure (hG.analyticOnNhd hOpen) hPre hOne
  let x : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have hx : Tendsto x atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    simpa only [x, add_zero] using h
  have hComplex : Tendsto (fun n => (x n : ℂ)) atTop (𝓝 1) := by
    have hCast : Tendsto Complex.ofReal (𝓝 (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one
    exact (hCast.comp hx).congr' (Eventually.of_forall fun n => by rfl)
  refine mem_closure_of_tendsto hComplex (Eventually.of_forall fun n => ?_)
  have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hn1 : 1 < x n := by dsimp only [x]; linarith
  refine ⟨hReal _ (zero_lt_one.trans hn1), ?_⟩
  intro h
  have h' := congrArg Complex.re (Set.mem_singleton_iff.mp h)
  simp only [Complex.ofReal_re, Complex.one_re] at h'
  exact hn1.ne' h'

private def secondDerivativeExpression (ω : ℝ) (a : ℤ → ℂ) (b : ℂ) (z : ℂ) : ℂ :=
  (b + kernelDerivativeSeries ω a 1 (Complex.log z) +
    kernelDerivativeSeries ω a 2 (Complex.log z)) / z

private theorem differentiableOn_secondDerivativeExpression {ω : ℝ} (hω : 0 < ω)
    (a : ℤ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A) (b : ℂ) :
    DifferentiableOn ℂ (secondDerivativeExpression ω a b) RightHalfPlane := by
  have hSlit (z : ℂ) (hz : z ∈ RightHalfPlane) : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have hLog (m : ℕ) : DifferentiableOn ℂ (fun z => kernelDerivativeSeries ω a m (Complex.log z)) RightHalfPlane := by
    intro z hz
    exact ((hasDerivAt_kernelDerivativeSeries hω a hA ha m (log_mem_fullFourierOpenStrip hz)).differentiableAt.comp z
      (Complex.differentiableAt_log (hSlit z hz))).differentiableWithinAt
  exact (((hLog 1).const_add b).add (hLog 2)).div differentiableOn_id
    (fun z hz => Complex.slitPlane_ne_zero (hSlit z hz))

theorem differentiableOn_canonicalHalfPlaneRateSum {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (w : Fin s → ℂ) (i : Fin s) :
    DifferentiableOn ℂ (canonicalHalfPlaneRateSum M d w i) RightHalfPlane := by
  have hQ : 1 < Real.exp d := Real.one_lt_exp_iff.mpr hd
  unfold canonicalHalfPlaneRateSum
  refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun j _ => ?_) _
  apply DifferentiableOn.const_mul _ (w j)
  intro z hz
  exact (hasDerivAt_geometricLaplaceSeries hQ (Real.exp_pos _) Nat.one_pos hz).differentiableAt.differentiableWithinAt

/-- The canonical depth function satisfies the printed geometric rate
identity throughout the open right half-plane. -/
theorem deriv2_canonicalHalfPlaneDepth {s : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d)
    (i : Fin s) {z : ℂ} (hz : z ∈ RightHalfPlane) :
    deriv (deriv (canonicalHalfPlaneDepth M d i)) z =
      canonicalHalfPlaneRateSum M d (fun j => (M.alphaWeight j : ℂ)) i z := by
  let ω := 2 * Real.pi / d
  let a := canonicalDepthAmplitude M d i
  let A := (s : ℝ) * (Real.exp (1 / M.eps ^ 2) * Real.exp (1 / M.eps))
  have hω : 0 < ω := by dsimp only [ω]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAmp : ∀ k, ‖a k‖ ≤ A := (canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).1 d i
  have hDeriv (w : ℂ) (hw : w ∈ RightHalfPlane) :
      deriv (deriv (canonicalHalfPlaneDepth M d i)) w = secondDerivativeExpression ω a 1 w :=
    (hasDerivAt_deriv_canonicalHalfPlaneDepth M hd i hw).deriv
  rw [hDeriv z hz]
  refine eqOn_rightHalfPlane_of_eq_on_positive_reals
    (differentiableOn_secondDerivativeExpression hω a hA hAmp 1)
    (differentiableOn_canonicalHalfPlaneRateSum M hd (fun j => (M.alphaWeight j : ℂ)) i) ?_ hz
  intro x hx
  rw [← hDeriv (x : ℂ) (by simpa only [RightHalfPlane, mem_ofPred_eq, Complex.ofReal_re] using hx)]
  simpa only [Real.exp_log hx] using deriv2_canonicalHalfPlaneDepth_exp_real M hd i (Real.log x)

/-- Each canonical mark coordinate satisfies the geometric rate
identity throughout the open right half-plane. -/
theorem deriv2_canonicalHalfPlaneMark {s : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d)
    (i j : Fin s) {z : ℂ} (hz : z ∈ RightHalfPlane) :
    deriv (deriv (canonicalHalfPlaneMark M d i j)) z =
      canonicalHalfPlaneRateSum M d (fun l => (M.betaWeight l j : ℂ)) i z := by
  let ω := 2 * Real.pi / d
  let a := canonicalMarkAmplitude M d i j
  let A := (s : ℝ) * (Real.exp (1 / M.eps ^ 2) * (2 * Real.exp (1 / M.eps)) / M.eps)
  have hω : 0 < ω := by dsimp only [ω]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; have := M.eps_pos; positivity
  have hAmp : ∀ k, ‖a k‖ ≤ A := (canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).2 d i j
  have hDeriv (w : ℂ) (hw : w ∈ RightHalfPlane) :
      deriv (deriv (canonicalHalfPlaneMark M d i j)) w = secondDerivativeExpression ω a 0 w := by
    simpa only [secondDerivativeExpression, zero_add] using (hasDerivAt_deriv_canonicalHalfPlaneMark M hd i j hw).deriv
  rw [hDeriv z hz]
  refine eqOn_rightHalfPlane_of_eq_on_positive_reals
    (differentiableOn_secondDerivativeExpression hω a hA hAmp 0)
    (differentiableOn_canonicalHalfPlaneRateSum M hd (fun l => (M.betaWeight l j : ℂ)) i) ?_ hz
  intro x hx
  rw [← hDeriv (x : ℂ) (by simpa only [RightHalfPlane, mem_ofPred_eq, Complex.ofReal_re] using hx)]
  simpa only [Real.exp_log hx] using deriv2_canonicalHalfPlaneMark_exp_real M hd i j (Real.log x)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
