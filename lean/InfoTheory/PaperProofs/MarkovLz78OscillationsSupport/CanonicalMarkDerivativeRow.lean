import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalHalfPlaneProfiles
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv

/-! On the positive axis, the derivative of each limiting mark row
is itself a probability row with the common positive floor. -/

noncomputable section

open Complex Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem canonicalHalfPlaneMark_ofReal_pos {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (i j : Fin s) {x : ℝ} (hx : 0 < x) :
    canonicalHalfPlaneMark M d i j (x : ℂ) =
      ((x * renewalProfileT M (canonicalPoissonDSTData M) i (Real.log x) j : ℝ) : ℂ) := by
  simpa only [Real.exp_log hx] using canonicalHalfPlaneMark_exp_real M hJ hd i j (Real.log x)

theorem differentiableAt_canonicalHalfPlaneMark_pos {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i j : Fin s) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℂ (canonicalHalfPlaneMark M d i j) (x : ℂ) := by
  let ω := 2 * Real.pi / d
  let a := canonicalMarkAmplitude M d i j
  let A := (s : ℝ) * (Real.exp (1 / M.eps ^ 2) * (2 * Real.exp (1 / M.eps)) / M.eps)
  have hω : 0 < ω := by dsimp only [ω]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; have := M.eps_pos; positivity
  have hAmp : ∀ k, ‖a k‖ ≤ A := (canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).2 d i j
  have hLog : Complex.log (x : ℂ) ∈ fullFourierOpenStrip := by
    exact log_mem_fullFourierOpenStrip (by simpa only [Complex.ofReal_re] using hx)
  have hD := hasDerivAt_kernelDerivativeSeries hω a hA hAmp 0 hLog
  rw [kernelDerivativeSeries_zero] at hD
  exact (hasDerivAt_scaledLogProfile _ (Complex.ofReal_mem_slitPlane.mpr hx) hD).differentiableAt

/-- The real matrix of mark-coordinate derivatives at a positive
half-plane point. -/
def canonicalMarkDerivativeRow {s : ℕ} (M : PosMarkov s) (d : ℝ) (x : ℝ) (i j : Fin s) : ℝ :=
  (deriv (canonicalHalfPlaneMark M d i j) (x : ℂ)).re

/-- Mark-coordinate derivatives at positive real arguments equal the
corresponding entries of a positive stochastic row. -/
theorem canonicalMarkDerivativeRow_spec {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) {x : ℝ} (hx : 0 < x) (i : Fin s) :
    (∀ j, deriv (canonicalHalfPlaneMark M d i j) (x : ℂ) =
      (canonicalMarkDerivativeRow M d x i j : ℂ)) ∧
    (∀ j, M.eps ≤ canonicalMarkDerivativeRow M d x i j) ∧
    (∑ j, canonicalMarkDerivativeRow M d x i j) = 1 := by
  let D := canonicalPoissonDSTData M
  let T := renewalProfileT M D
  let F := canonicalHalfPlaneMark M d i
  let A := canonicalMarkDerivativeRow M d x i
  have hJ' : JansonRenewalInput := markovRenewalInput_of_scalar hJ
  have hT : M.MarkProfileHyp T := (renewal_profiles_from_janson M D hJ').2.1
  have hDiff (j : Fin s) : HasDerivAt (F j) (deriv (F j) (x : ℂ)) (x : ℂ) :=
    (differentiableAt_canonicalHalfPlaneMark_pos M hd.1 i j hx).hasDerivAt
  have hRe (j : Fin s) : HasDerivAt (fun y : ℝ => (F j (y : ℂ)).re) (A j) x :=
    (hDiff j).real_of_complex
  have hOpen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hNear : ∀ᶠ y in 𝓝 x, 0 < y := hOpen.mem_nhds hx
  have hReal (y : ℝ) (hy : 0 < y) (j : Fin s) :
      F j (y : ℂ) = ((y * T i (Real.log y) j : ℝ) : ℂ) :=
    canonicalHalfPlaneMark_ofReal_pos M hJ hd i j hy
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · have hDIm : HasDerivAt (fun y : ℝ => (F j (y : ℂ)).im) (deriv (F j) (x : ℂ)).im x := by
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hDiff j).comp_ofReal
    have hEq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] fun y : ℝ => (F j (y : ℂ)).im := by
      filter_upwards [hNear] with y hy
      rw [hReal y hy j, Complex.ofReal_im]
    have hIm : (deriv (F j) (x : ℂ)).im = 0 :=
      (hDIm.congr_of_eventuallyEq hEq).unique (hasDerivAt_const x 0)
    exact Complex.ext (by simp [canonicalMarkDerivativeRow]) (by simpa only [Complex.ofReal_im] using hIm)
  · have hSlope : Tendsto (slope (fun y : ℝ => (F j (y : ℂ)).re) x) (𝓝[>] x) (𝓝 (A j)) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp (hRe j)).2
    apply ge_of_tendsto hSlope
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hxu : x < u := hu
    have hu₀ := hx.trans hxu
    have hInc := hT.inc_ge i 0 x u hx.le hxu.le j
    simp only [PosMarkov.scaledMark, ite_eq_left hx, ite_eq_left hu₀, zero_add] at hInc
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxu), hReal x hx j, hReal u hu₀ j,
      Complex.ofReal_re, Complex.ofReal_re]
    exact hInc
  · have hSumD : HasDerivAt (fun y : ℝ => ∑ j, (F j (y : ℂ)).re) (∑ j, A j) x :=
      HasDerivAt.fun_sum fun j _ => hRe j
    have hSumEq : (fun y : ℝ => y) =ᶠ[𝓝 x] fun y : ℝ => ∑ j, (F j (y : ℂ)).re := by
      filter_upwards [hNear] with y hy
      simp only [hReal y hy, Complex.ofReal_re, ← Finset.mul_sum, (hT.prob i (Real.log y)).2, mul_one]
    exact (hSumD.congr_of_eventuallyEq hSumEq).unique (hasDerivAt_id' x)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
