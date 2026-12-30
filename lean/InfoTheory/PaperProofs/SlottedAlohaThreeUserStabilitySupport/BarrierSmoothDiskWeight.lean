import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierCanonicalDiskPhase
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Smooth odd boundary phase data supply the two periodic derivatives
needed to construct the continuous canonical disk weight. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Metric Set

private theorem periodic_deriv_one {f : ℝ → ℂ} (hp : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrArg (fun q => deriv q t) (funext hp)

private def continuousPeriodicLift {f : ℝ → ℂ} (hp : Function.Periodic f 1) (hc : Continuous f) :
    C(AddCircle (1 : ℝ), ℂ) :=
  ⟨hp.lift, isQuotientMap_quotient_mk'.continuous_iff.mpr hc⟩

theorem disk_barrier_weight_of_smooth_phase (β : ℂ → ℝ)
    (hodd : ∀ z : ℂ, ‖z‖ = 1 → β (starRingEnd ℂ z) = -β z)
    (hsmooth : ContDiff ℝ 2 (fun t : ℝ => (β (fourier 1 (t : AddCircle (1 : ℝ))) : ℂ)))
    (r : ℝ) :
    ∃ W : ℂ → ℂ,
      ContinuousOn W (closedBall 0 1) ∧ DifferentiableOn ℂ W (ball 0 1) ∧
      (∀ z, W z ≠ 0) ∧ W (r : ℂ) = 1 ∧
      (∀ t : ℝ, ∃ s : ℝ, 0 < s ∧ W (t : ℂ) = s) ∧
      (∀ z, ‖z‖ = 1 → ∃ scale : ℝ, 0 < scale ∧
        W z = (scale : ℂ) * Complex.exp ((β z : ℂ) * Complex.I)) := by
  let B : ℝ → ℂ := fun t => (β (fourier 1 (t : AddCircle (1 : ℝ))) : ℂ)
  have hB : Function.Periodic B 1 := by
    intro t
    simp only [B, AddCircle.coe_add_period]
  have hD := periodic_deriv_one hB
  have hDD := periodic_deriv_one hD
  have hD₁ : ContDiff ℝ 1 (deriv B) := ContDiff.deriv' hsmooth
  have hD₂ : ContDiff ℝ 0 (deriv (deriv B)) := ContDiff.deriv' hD₁
  let f := continuousPeriodicLift hB hsmooth.continuous
  let g := continuousPeriodicLift hD hD₁.continuous
  let h := continuousPeriodicLift hDD hD₂.continuous
  have hval (x : AddCircle (1 : ℝ)) : f x = (β (fourier 1 x) : ℂ) := by
    induction x using QuotientAddGroup.induction_on
    rfl
  refine disk_barrier_weight_of_odd_smooth_phase f g h ?_ ?_ ?_ ?_ β ?_ r
  · intro x
    have hexp : fourier 1 (-x) = starRingEnd ℂ (fourier 1 x) := by
      simpa only [fourier_apply, zsmul_neg] using (fourier_neg' (n := 1) (x := x))
    have hunit : ‖fourier 1 x‖ = 1 := by rw [fourier_one]; exact Circle.norm_coe _
    rw [hval, hval, hexp, hodd _ hunit, ofReal_neg]
  · intro x
    rw [hval, ofReal_im]
  · intro t
    exact (hsmooth.differentiable (by norm_num) t).hasDerivAt
  · intro t
    exact (hD₁.differentiable (by norm_num) t).hasDerivAt
  · intro x
    rw [hval, ofReal_re]

open Lean Elab Command in
run_cmd do
  let n := ``disk_barrier_weight_of_smooth_phase
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
