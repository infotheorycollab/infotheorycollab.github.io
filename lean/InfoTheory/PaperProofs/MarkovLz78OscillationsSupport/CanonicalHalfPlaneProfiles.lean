import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalDSTStrip
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.HalfPlaneProfileBoundary
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.InteriorFourierDerivatives

/-! The actual half-plane profiles in the arbitrary-span argument.
Their values on the positive axis recover the normalized Poisson
profiles, and they extend to the full imaginary boundary. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The half-plane depth function in the printed classification proof. -/
def canonicalHalfPlaneDepth {s : ℕ} (M : PosMarkov s) (d : ℝ) (i : Fin s) (z : ℂ) : ℂ :=
  z * Complex.log z + scaledLogProfile ((M.entropyRate * (M.fundCol i + canonicalDepthMean M) : ℝ) : ℂ)
    (canonicalDepthStrip M d i) z

/-- Each coordinate of the half-plane mark function. -/
def canonicalHalfPlaneMark {s : ℕ} (M : PosMarkov s) (d : ℝ) (i j : Fin s) : ℂ → ℂ :=
  scaledLogProfile (canonicalMarkMean M j : ℂ) (canonicalMarkStrip M d i j)

/-- The half-plane defect row used in the balance fibers. -/
def canonicalHalfPlaneDefect {s : ℕ} (M : PosMarkov s) (d : ℝ) (i : Fin s) (z : ℂ) (j : Fin s) : ℂ :=
  (if j = i then z else 0) - canonicalHalfPlaneMark M d i j z

theorem canonicalHalfPlaneDepth_exp_real {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (i : Fin s) (x : ℝ) :
    canonicalHalfPlaneDepth M d i (Real.exp x : ℂ) =
      ((Real.exp x * (x + M.entropyRate * renewalProfileA M (canonicalPoissonDSTData M) i x) : ℝ) : ℂ) := by
  rw [canonicalHalfPlaneDepth, scaledLogProfile, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp,
    canonicalDepthStrip_eq_real_of_lattice M hJ hd i]
  push_cast
  ring

theorem canonicalHalfPlaneMark_exp_real {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (i j : Fin s) (x : ℝ) :
    canonicalHalfPlaneMark M d i j (Real.exp x : ℂ) =
      ((Real.exp x * renewalProfileT M (canonicalPoissonDSTData M) i x j : ℝ) : ℂ) := by
  rw [canonicalHalfPlaneMark, scaledLogProfile, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp,
    canonicalMarkStrip_eq_real_of_lattice M hJ hd i j]
  push_cast
  ring

theorem continuousOn_canonicalHalfPlaneDepth {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i : Fin s) :
    ContinuousOn (canonicalHalfPlaneDepth M d i) closedRightHalfPlane := by
  have hω : 0 < 2 * Real.pi / d := by positivity
  let A := (s : ℝ) * (Real.exp (1 / M.eps ^ 2) * Real.exp (1 / M.eps))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨B, _, hBound, hCont⟩ := kernelStripSeries_full_boundary_bounds hω
    (canonicalDepthAmplitude M d i) hA ((canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).1 d i)
  exact continuousOn_mul_clog_closedRightHalfPlane.add
    (continuousOn_scaledLogProfile _ hCont hBound)

theorem continuousOn_canonicalHalfPlaneMark {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i j : Fin s) :
    ContinuousOn (canonicalHalfPlaneMark M d i j) closedRightHalfPlane := by
  have hω : 0 < 2 * Real.pi / d := by positivity
  let A := (s : ℝ) * (Real.exp (1 / M.eps ^ 2) * (2 * Real.exp (1 / M.eps)) / M.eps)
  have hA : 0 ≤ A := by dsimp only [A]; have := M.eps_pos; positivity
  obtain ⟨B, _, hBound, hCont⟩ := kernelStripSeries_full_boundary_bounds hω
    (canonicalMarkAmplitude M d i j) hA ((canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).2 d i j)
  exact continuousOn_scaledLogProfile _ hCont hBound

theorem continuousOn_canonicalHalfPlaneDefect {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i : Fin s) :
    ContinuousOn (canonicalHalfPlaneDefect M d i) closedRightHalfPlane := by
  apply continuousOn_pi.mpr
  intro j
  apply ContinuousOn.sub _ (continuousOn_canonicalHalfPlaneMark M hd i j)
  by_cases h : j = i
  · simpa only [ite_eq_left h] using (continuousOn_id' closedRightHalfPlane)
  · simpa only [ite_eq_right h] using (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℂ)) _)

theorem canonicalHalfPlaneMark_scale {s : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d)
    (i j : Fin s) (z : ℂ) :
    canonicalHalfPlaneMark M d i j ((Real.exp d : ℂ) * z) =
      (Real.exp d : ℂ) * canonicalHalfPlaneMark M d i j z :=
  scaledLogProfile_scale _ (kernelStripSeries_periodic hd (canonicalMarkAmplitude M d i j)) z

theorem canonicalHalfPlaneDefect_scale {s : ℕ} (M : PosMarkov s) {d : ℝ} (hd : 0 < d)
    (i : Fin s) (z : ℂ) :
    canonicalHalfPlaneDefect M d i ((Real.exp d : ℂ) * z) =
      (Real.exp d : ℂ) • canonicalHalfPlaneDefect M d i z := by
  funext j
  simp only [canonicalHalfPlaneDefect, Pi.smul_apply, smul_eq_mul, canonicalHalfPlaneMark_scale M hd]
  split <;> ring

theorem hasDerivAt_deriv_canonicalHalfPlaneMark {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i j : Fin s) {z : ℂ} (hz : 0 < z.re) :
    let ω := 2 * Real.pi / d
    let a := canonicalMarkAmplitude M d i j
    HasDerivAt (deriv (canonicalHalfPlaneMark M d i j))
      ((kernelDerivativeSeries ω a 1 (Complex.log z) +
        kernelDerivativeSeries ω a 2 (Complex.log z)) / z) z := by
  intro ω a
  have hω : 0 < ω := by dsimp only [ω]; positivity
  let A := (s : ℝ) * (Real.exp (1 / M.eps ^ 2) * (2 * Real.exp (1 / M.eps)) / M.eps)
  have hA : 0 ≤ A := by dsimp only [A]; have := M.eps_pos; positivity
  have hAmp : ∀ k, ‖a k‖ ≤ A := (canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).2 d i j
  have hFirst (w : ℂ) (hw : |w.im| < Real.pi / 2) :
      HasDerivAt (kernelStripSeries ω a) (kernelDerivativeSeries ω a 1 w) w := by
    rw [← kernelDerivativeSeries_zero]
    exact hasDerivAt_kernelDerivativeSeries hω a hA hAmp 0 hw
  exact hasDerivAt_deriv_scaledLogProfile _ hFirst
    (fun w hw => hasDerivAt_kernelDerivativeSeries hω a hA hAmp 1 hw) hz

set_option maxHeartbeats 600000 in
theorem hasDerivAt_deriv_canonicalHalfPlaneDepth {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i : Fin s) {z : ℂ} (hz : 0 < z.re) :
    let ω := 2 * Real.pi / d
    let a := canonicalDepthAmplitude M d i
    HasDerivAt (deriv (canonicalHalfPlaneDepth M d i))
      ((1 + kernelDerivativeSeries ω a 1 (Complex.log z) +
        kernelDerivativeSeries ω a 2 (Complex.log z)) / z) z := by
  intro ω a
  have hω : 0 < ω := by dsimp only [ω]; positivity
  let A := (s : ℝ) * (Real.exp (1 / M.eps ^ 2) * Real.exp (1 / M.eps))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAmp : ∀ k, ‖a k‖ ≤ A := (canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).1 d i
  let c := ((M.entropyRate * (M.fundCol i + canonicalDepthMean M) : ℝ) : ℂ)
  have hEq : canonicalHalfPlaneDepth M d i =
      scaledLogProfile c (fun w => w + kernelStripSeries ω a w) := by
    funext w
    change w * Complex.log w + w * (c + kernelStripSeries ω a (Complex.log w)) =
      w * (c + (Complex.log w + kernelStripSeries ω a (Complex.log w)))
    ring
  have hFirst (w : ℂ) (hw : |w.im| < Real.pi / 2) :
      HasDerivAt (fun x => x + kernelStripSeries ω a x) (1 + kernelDerivativeSeries ω a 1 w) w := by
    simp only [← kernelDerivativeSeries_zero]
    exact (hasDerivAt_id' w).add (hasDerivAt_kernelDerivativeSeries hω a hA hAmp 0 hw)
  have hSecond (w : ℂ) (hw : |w.im| < Real.pi / 2) :
      HasDerivAt (fun x => 1 + kernelDerivativeSeries ω a 1 x) (kernelDerivativeSeries ω a 2 w) w :=
    (hasDerivAt_kernelDerivativeSeries hω a hA hAmp 1 hw).const_add 1
  rw [hEq]
  exact hasDerivAt_deriv_scaledLogProfile c hFirst hSecond hz

end InfoTheory.PaperProofs.MarkovLz78Oscillations
