import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryPoleFreeDomain
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryPgfSymmetry
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierResidual

/-! Analytic, real-axis and endpoint facts for the stationary
boundary PGF and the rational comparison function. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex MeasureTheory Metric Set

theorem symmetric_stationary_boundary_functions (π : PMF (ℕ × ℕ)) :
    let H := stationaryNormalizedBoundary π
    DifferentiableOn ℂ H (ball 0 1) ∧ ContinuousOn H (closedBall 0 1) ∧
    H 0 = 0 ∧ (∀ t : ℝ, (H t).im = 0) ∧
    H 1 = ((π.toMeasure.real alohaQuadrant10 / (π (0, 0)).toReal : ℝ) : ℂ) := by
  let m : ℂ := (π (0, 0)).toReal
  obtain ⟨hc, hd⟩ := complex_queue_pgfs (π := π) (y := 0) (by simp)
  change ContinuousOn (fun x => complexQueuePgf π x 0) _ at hc
  change DifferentiableOn ℂ (fun x => complexQueuePgf π x 0) _ at hd
  obtain ⟨h0, h1⟩ := stationary_normalized_boundary_endpoints π
  refine ⟨(hd.sub (differentiableOn_const m)).div_const m,
    (hc.sub continuousOn_const).div_const m, h0, ?_, h1⟩
  intro t
  have h := complex_queue_pgf_conjugate π (t : ℂ) (0 : ℂ)
  simp only [conj_ofReal, map_zero] at h
  have him := congrArg Complex.im h
  rw [Complex.conj_im] at him
  have hz : (complexQueuePgf π (t : ℂ) 0).im = 0 := by linarith
  simp [stationaryNormalizedBoundary, Complex.div_im, Complex.sub_im, hz]

theorem symmetric_rational_barrier_functions (R gamma : ℝ) (hγ0 : 0 ≤ gamma) (hγ1 : gamma < 1) :
    let Ψ := symmetricBarrierPsi R gamma
    DifferentiableOn ℂ Ψ (ball 0 1) ∧ ContinuousOn Ψ (closedBall 0 1) ∧
    Ψ 0 = 0 ∧ (∀ t : ℝ, (Ψ t).im = 0) ∧ Ψ 1 = (R : ℂ) := by
  let Ψ := symmetricBarrierPsi R gamma
  have hn (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : 1 - (gamma : ℂ)*z ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ0] at he
    have hlt := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hγ0
    rw [he.symm, mul_one] at hlt
    linarith
  let N : ℂ → ℂ := fun z => ((R*(1-gamma) : ℝ) : ℂ)*z
  let D : ℂ → ℂ := fun z => 1-(gamma : ℂ)*z
  have hNc : Continuous N := by unfold N; fun_prop
  have hDc : Continuous D := by unfold D; fun_prop
  have hNd : Differentiable ℂ N := by unfold N; fun_prop
  have hDd : Differentiable ℂ D := by unfold D; fun_prop
  have hcd : ContinuousOn Ψ (closedBall 0 1) :=
    hNc.continuousOn.div hDc.continuousOn hn
  have hdd : DifferentiableOn ℂ Ψ (ball 0 1) :=
    hNd.differentiableOn.div hDd.differentiableOn (fun z hz => hn z (ball_subset_closedBall hz))
  refine ⟨hdd, hcd, by simp [Ψ, symmetricBarrierPsi], ?_, ?_⟩
  · intro t
    change (Ψ t).im = 0
    rw [show Ψ t = ((R*(1-gamma)*t/(1-gamma*t) : ℝ) : ℂ) by
      simp [Ψ, symmetricBarrierPsi, Complex.ofReal_div]]
    exact ofReal_im _
  · change Ψ 1 = (R : ℂ)
    rw [show Ψ 1 = ((R*(1-gamma)/(1-gamma) : ℝ) : ℂ) by
      simp [Ψ, symmetricBarrierPsi, Complex.ofReal_div]]
    rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hγ1.ne')]

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_stationary_boundary_functions, ``symmetric_rational_barrier_functions] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
