import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ClosedBoundaryFourier
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Boundary continuity and the logarithmic change of variables for
the half-plane depth and mark functions. -/

noncomputable section

open Complex Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The right half-plane with its finite imaginary boundary. -/
def closedRightHalfPlane : Set ℂ := {z | 0 ≤ z.re}

theorem log_mem_fullFourierClosedStrip {z : ℂ} (hz : z ∈ closedRightHalfPlane) :
    Complex.log z ∈ fullFourierClosedStrip := by
  change |(Complex.log z).im| ≤ Real.pi / 2
  rw [Complex.log_im, Complex.abs_arg_le_pi_div_two_iff]
  exact hz

theorem log_mem_fullFourierOpenStrip {z : ℂ} (hz : 0 < z.re) :
    |(Complex.log z).im| < Real.pi / 2 := by
  rw [Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]
  exact Or.inl hz

private theorem mem_slitPlane_of_ne_zero_of_mem_closedRightHalfPlane {z : ℂ}
    (hz : z ∈ closedRightHalfPlane) (h : z ≠ 0) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hr : 0 < z.re
  · exact Or.inl hr
  · right
    intro hi
    apply h
    exact Complex.ext (show z.re = (0 : ℂ).re by simpa using le_antisymm (le_of_not_gt hr) hz)
      (by simpa using hi)

private theorem norm_clog_le (z : ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  have hArg : |z.arg| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  unfold Complex.log
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  exact add_le_add le_rfl hArg

/-- Multiplication by the argument removes the logarithmic singularity
at zero, including approaches from the imaginary axis. -/
theorem continuousAt_mul_clog_zero : ContinuousAt (fun z : ℂ => z * Complex.log z) 0 := by
  have hReal : Tendsto (fun z : ℂ => ‖z‖ * |Real.log ‖z‖|) (𝓝 0) (𝓝 0) := by
    have h := ((Real.continuous_mul_log.comp (continuous_norm : Continuous fun z : ℂ => ‖z‖)).norm.continuousAt
      (x := (0 : ℂ))).tendsto
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      norm_zero, zero_mul, abs_zero] using h
  have hPi : Tendsto (fun z : ℂ => Real.pi * ‖z‖) (𝓝 0) (𝓝 0) := by
    have h := ((continuous_norm : Continuous fun z : ℂ => ‖z‖).const_mul Real.pi).continuousAt
      (x := (0 : ℂ))
    simpa only [ContinuousAt, norm_zero, mul_zero] using h
  change Tendsto (fun z : ℂ => z * Complex.log z) (𝓝 0) (𝓝 ((0 : ℂ) * Complex.log 0))
  rw [zero_mul]
  refine squeeze_zero_norm (a := fun z : ℂ => ‖z‖ * |Real.log ‖z‖| + Real.pi * ‖z‖) (fun z => ?_)
    (by simpa only [add_zero] using hReal.add hPi)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_clog_le z) (norm_nonneg _)).trans_eq (by ring)

theorem continuousOn_mul_clog_closedRightHalfPlane :
    ContinuousOn (fun z : ℂ => z * Complex.log z) closedRightHalfPlane := by
  intro z hz
  by_cases h : z = 0
  · subst z
    exact continuousAt_mul_clog_zero.continuousWithinAt
  · exact continuousWithinAt_id.mul
      (continuousAt_clog (mem_slitPlane_of_ne_zero_of_mem_closedRightHalfPlane hz h)).continuousWithinAt

/-- A bounded strip profile, pulled back by the logarithm and multiplied
by the half-plane coordinate. -/
def scaledLogProfile (b : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ := z * (b + F (Complex.log z))

theorem continuousOn_scaledLogProfile (b : ℂ) {F : ℂ → ℂ}
    (hF : ContinuousOn F fullFourierClosedStrip) {B : ℝ}
    (hBound : ∀ w ∈ fullFourierClosedStrip, ‖F w‖ ≤ B) :
    ContinuousOn (scaledLogProfile b F) closedRightHalfPlane := by
  intro z hz
  by_cases h : z = 0
  · subst z
    change Tendsto (scaledLogProfile b F) (𝓝[closedRightHalfPlane] (0 : ℂ)) (𝓝 (scaledLogProfile b F 0))
    rw [show scaledLogProfile b F 0 = 0 by simp [scaledLogProfile]]
    refine squeeze_zero_norm' (a := fun w : ℂ => ‖w‖ * (‖b‖ + B)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [scaledLogProfile, norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add le_rfl (hBound _ (log_mem_fullFourierClosedStrip hw)))) (norm_nonneg _)
    · have hZero : Tendsto (fun w : ℂ => ‖w‖ * (‖b‖ + B)) (𝓝 0) (𝓝 0) := by
        have hCont := ((continuous_norm : Continuous fun w : ℂ => ‖w‖).mul_const (‖b‖ + B)).continuousAt
          (x := (0 : ℂ))
        simpa only [ContinuousAt, norm_zero, zero_mul] using hCont
      exact hZero.mono_left nhdsWithin_le_nhds
  · have hLog : ContinuousWithinAt Complex.log closedRightHalfPlane z :=
      (continuousAt_clog (mem_slitPlane_of_ne_zero_of_mem_closedRightHalfPlane hz h)).continuousWithinAt
    have hComp : ContinuousWithinAt (fun w => F (Complex.log w)) closedRightHalfPlane z :=
      (hF _ (log_mem_fullFourierClosedStrip hz)).comp hLog
        (fun w hw => log_mem_fullFourierClosedStrip hw)
    exact continuousWithinAt_id.mul (continuousWithinAt_const.add hComp)

/-- Periodicity in the logarithm is homogeneity under positive scaling
by the exponential of one period. -/
theorem scaledLogProfile_scale (b : ℂ) {F : ℂ → ℂ} {d : ℝ}
    (hPer : Function.Periodic F (d : ℂ)) (z : ℂ) :
    scaledLogProfile b F ((Real.exp d : ℂ) * z) = (Real.exp d : ℂ) * scaledLogProfile b F z := by
  by_cases hz : z = 0
  · simp [hz, scaledLogProfile]
  · simp only [scaledLogProfile, Complex.log_ofReal_mul (Real.exp_pos d) hz, Real.log_exp]
    rw [add_comm (d : ℂ), hPer, mul_assoc]

/-- The product rule cancels the reciprocal introduced by the
logarithmic coordinate when differentiating the scaled profile. -/
theorem hasDerivAt_scaledLogProfile (b : ℂ) {F : ℂ → ℂ} {F' z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hF : HasDerivAt F F' (Complex.log z)) :
    HasDerivAt (scaledLogProfile b F) (b + F (Complex.log z) + F') z := by
  have hLog := Complex.hasDerivAt_log hz
  convert (hasDerivAt_id z).mul ((hF.comp z hLog).const_add b) using 1
  · rfl
  · simp only [id, Function.comp_apply, one_mul]
    rw [mul_left_comm z, mul_inv_cancel₀ (Complex.slitPlane_ne_zero hz), mul_one]

/-- On the right half-plane the second derivative in the original
coordinate is the sum of the first two strip derivatives, divided by
the original coordinate. -/
theorem hasDerivAt_deriv_scaledLogProfile (b : ℂ) {F F₁ F₂ : ℂ → ℂ}
    (h₁ : ∀ w, |w.im| < Real.pi / 2 → HasDerivAt F (F₁ w) w)
    (h₂ : ∀ w, |w.im| < Real.pi / 2 → HasDerivAt F₁ (F₂ w) w)
    {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (deriv (scaledLogProfile b F)) ((F₁ (Complex.log z) + F₂ (Complex.log z)) / z) z := by
  have hzSlit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have hLog := Complex.hasDerivAt_log hzSlit
  have hIn := log_mem_fullFourierOpenStrip hz
  have h := (((h₁ _ hIn).comp z hLog).const_add b).add ((h₂ _ hIn).comp z hLog)
  have hEv : deriv (scaledLogProfile b F) =ᶠ[𝓝 z] fun w => b + F (Complex.log w) + F₁ (Complex.log w) := by
    have hOpen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hOpen.mem_nhds hz] with w hw
    exact (hasDerivAt_scaledLogProfile b (Complex.mem_slitPlane_iff.mpr (Or.inl hw))
      (h₁ _ (log_mem_fullFourierOpenStrip hw))).deriv
  have hDeriv := h.congr_of_eventuallyEq hEv
  simpa only [div_eq_mul_inv, add_mul] using hDeriv

end InfoTheory.PaperProofs.MarkovLz78Oscillations
