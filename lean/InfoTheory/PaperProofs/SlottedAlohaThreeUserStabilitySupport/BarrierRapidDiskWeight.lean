import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierFourierDecay
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierFourierSine
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierSmoothPhaseSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Lean.Util.CollectAxioms

/-! The exact real sine series of a smooth odd boundary phase yields
a zero-free weight that is smooth all the way to the closed disk. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Metric Set
open scoped ContDiff

/-- The sine coefficients of an infinitely differentiable odd phase
decay rapidly, and their Taylor series has the prescribed sine trace. -/
theorem barrier_rapid_sine_trace (β : ℂ → ℝ)
    (hodd : ∀ z : ℂ, ‖z‖ = 1 → β (starRingEnd ℂ z) = -β z)
    (hsmooth : ContDiff ℝ ∞ (fun t : ℝ => (β (fourier 1 (t : AddCircle (1 : ℝ))) : ℂ))) :
    ∃ a : ℕ → ℝ, (∀ k : ℕ, Summable fun n : ℕ => (n : ℝ)^k * ‖a n‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 → (barrierPhaseSeries a z).im = β z := by
  let F : ℝ → ℂ := fun t => (β (fourier 1 (t : AddCircle (1 : ℝ))) : ℂ)
  have hF : Function.Periodic F 1 := by
    intro t
    simp only [F, AddCircle.coe_add_period]
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hF.lift, isQuotientMap_quotient_mk'.continuous_iff.mpr hsmooth.continuous⟩
  have hval (x : AddCircle (1 : ℝ)) : f x = (β (fourier 1 x) : ℂ) := by
    induction x using QuotientAddGroup.induction_on
    rfl
  have hf : ContDiff ℝ ∞ (fun t : ℝ => f (t : AddCircle (1 : ℝ))) := hsmooth
  have hweighted (k : ℕ) :
      Summable (fun n : ℕ => (n : ℝ)^k * ‖fourierCoeff f n‖) := by
    apply ((barrier_fourier_rapid_summable f hf k).comp_injective Int.ofNat_injective).congr
    intro n
    simp [Function.comp_def]
  have hsum : Summable (fun n : ℤ => ‖fourierCoeff f n‖) := by
    simpa using barrier_fourier_rapid_summable f hf 0
  have hoddF (x : AddCircle (1 : ℝ)) : f (-x) = -f x := by
    have hexp : fourier 1 (-x) = starRingEnd ℂ (fourier 1 x) := by
      simpa only [fourier_apply, zsmul_neg] using (fourier_neg' (n := 1) (x := x))
    have hunit : ‖fourier 1 x‖ = 1 := by rw [fourier_one]; exact Circle.norm_coe _
    rw [hval,hval,hexp,hodd _ hunit,ofReal_neg]
  have hreal (x : AddCircle (1 : ℝ)) : (f x).im = 0 := by rw [hval,ofReal_im]
  refine ⟨barrierSineCoefficient f, ?_, ?_⟩
  · intro k
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((hweighted k).mul_left 2)
    have h := mul_le_mul_of_nonneg_left (barrier_sine_coefficient_norm_le f n)
      (show 0 ≤ (n : ℝ)^k by positivity)
    simpa only [mul_left_comm] using h
  · intro z hz
    let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
    obtain ⟨x,hx⟩ := e.surjective
      (⟨z, by simpa [Submonoid.unitSphere,mem_sphere,dist_zero_right] using hz⟩ : Circle)
    have he : fourier 1 x = z := by
      rw [fourier_one, ← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact congrArg Subtype.val hx
    rw [← he, barrier_real_sine_coefficients_explicit f hoddF hreal hsum, hval, ofReal_re]

/-- The imaginary Taylor trace is the real sine series in the unit
period coordinate, with angular frequency `2πn`. -/
theorem barrier_phase_series_periodic_sine (a : ℕ → ℝ)
    (ha : Summable fun n => ‖a n‖) (t : ℝ) :
    (barrierPhaseSeries a (fourier 1 (t : AddCircle (1 : ℝ)))).im =
      ∑' n : ℕ, a n * Real.sin (2*Real.pi*(n : ℝ)*t) := by
  let z := fourier 1 (t : AddCircle (1 : ℝ))
  have hz : ‖z‖ = 1 := by dsimp only [z]; rw [fourier_apply]; exact Circle.norm_coe _
  have hsum : Summable (fun n : ℕ => (a n : ℂ)*z^n) := by
    apply Summable.of_norm
    simpa [norm_pow, hz] using ha
  have hzexp : z = Complex.exp ((2*Real.pi*t : ℝ)*I) := by
    unfold z
    rw [fourier_coe_apply]
    congr 1
    simp only [Int.cast_one, ofReal_one, mul_one, div_one, ofReal_mul, ofReal_ofNat]
    ring
  change (∑' n : ℕ, (a n : ℂ)*z^n).im = _
  rw [Complex.im_tsum hsum]
  apply tsum_congr
  intro n
  rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hzexp, ← Complex.exp_nat_mul]
  have he : (n : ℂ) * ((2*Real.pi*t : ℝ)*I) = ((2*Real.pi*(n : ℝ)*t : ℝ) : ℂ)*I := by
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_im]

/-- A smooth real odd phase admits a normalized zero-free holomorphic
weight. Its restriction to the closed disk is infinitely differentiable.
The principal argument agrees with the phase wherever it lies in the
principal argument interval. -/
theorem disk_barrier_weight_of_cinfty_phase (β : ℂ → ℝ)
    (hodd : ∀ z : ℂ, ‖z‖ = 1 → β (starRingEnd ℂ z) = -β z)
    (hsmooth : ContDiff ℝ ∞ (fun t : ℝ => (β (fourier 1 (t : AddCircle (1 : ℝ))) : ℂ)))
    (r : ℝ) :
    ∃ W : ℂ → ℂ,
      ContDiffOn ℝ ∞ W (closedBall 0 1) ∧ DifferentiableOn ℂ W (ball 0 1) ∧
      (∀ z, W z ≠ 0) ∧ W (r : ℂ) = 1 ∧
      (∀ t : ℝ, ∃ s : ℝ, 0 < s ∧ W (t : ℂ) = s) ∧
      (∀ z, ‖z‖ = 1 → ∃ scale : ℝ, 0 < scale ∧
        W z = (scale : ℂ)*Complex.exp ((β z : ℂ)*Complex.I)) ∧
      (∀ z, ‖z‖ = 1 → β z ∈ Ioc (-Real.pi) Real.pi → Complex.arg (W z) = β z) := by
  obtain ⟨a,ha,htrace⟩ := barrier_rapid_sine_trace β hodd hsmooth
  let F := barrierPhaseSeries a
  let W := fun z : ℂ => Complex.exp (F z-F r)
  have hsum : Summable (fun n => ‖a n‖) := by simpa using ha 0
  obtain ⟨_,hWd,hWn,hW1,hWreal,hWphase⟩ :=
    disk_barrier_weight_from_phase_explicit a hsum β htrace r
  have hWa : ContDiffOn ℝ ∞ W (closedBall 0 1) :=
    (show ContDiff ℝ ∞ Complex.exp from Complex.contDiff_exp).comp_contDiffOn
      ((barrier_phase_series_smooth_closed ha).sub contDiffOn_const)
  refine ⟨W,hWa,hWd,hWn,hW1,hWreal,hWphase,?_⟩
  intro z hz hRange
  obtain ⟨scale,hscale,hzW⟩ := hWphase z hz
  rw [show W z = _ from hzW, Complex.arg_real_mul _ hscale, Complex.arg_exp_mul_I]
  apply (toIocMod_eq_self Real.two_pi_pos).mpr
  rwa [show -Real.pi+2*Real.pi = Real.pi by ring]

open Lean Elab Command in
run_cmd do
  for n in [``barrier_rapid_sine_trace, ``barrier_phase_series_periodic_sine,
      ``disk_barrier_weight_of_cinfty_phase] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
