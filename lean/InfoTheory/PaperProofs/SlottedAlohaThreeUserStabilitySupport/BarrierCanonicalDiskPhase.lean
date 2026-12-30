import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierFourierDecay
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierFourierSine
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Lean.Util.CollectAxioms

/-! The canonical disk weight for a positive-real boundary
coefficient, given its real odd phase in disk coordinates. -/

open Complex Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem disk_barrier_weight_of_odd_smooth_phase (f g h : C(AddCircle (1 : ℝ), ℂ))
    (hodd : ∀ x, f (-x) = -f x) (hreal : ∀ x, (f x).im = 0)
    (hd₁ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f (t : AddCircle (1 : ℝ)))
      (g (x : AddCircle (1 : ℝ))) x)
    (hd₂ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => g (t : AddCircle (1 : ℝ)))
      (h (x : AddCircle (1 : ℝ))) x)
    (β : ℂ → ℝ) (hβ : ∀ x, (f x).re = β (fourier 1 x)) (r : ℝ) :
    ∃ W : ℂ → ℂ,
      ContinuousOn W (closedBall 0 1) ∧ DifferentiableOn ℂ W (ball 0 1) ∧
      (∀ z, W z ≠ 0) ∧ W (r : ℂ) = 1 ∧
      (∀ t : ℝ, ∃ s : ℝ, 0 < s ∧ W (t : ℂ) = s) ∧
      (∀ z, ‖z‖ = 1 → ∃ scale : ℝ, 0 < scale ∧
        W z = (scale : ℂ)*Complex.exp ((β z : ℂ)*Complex.I)) := by
  obtain ⟨a,ha,htrace⟩ := barrier_real_sine_coefficients f hodd hreal
    (barrier_fourier_summable f g h hd₁ hd₂)
  refine disk_barrier_weight_from_phase a ha β ?_ r
  intro z hz
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨x,hx⟩ := e.surjective (⟨z, by simpa [Submonoid.unitSphere,mem_sphere,dist_zero_right] using hz⟩ : Circle)
  have he : fourier 1 x = z := by
    rw [fourier_one, ← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact congrArg Subtype.val hx
  rw [← he,htrace,hβ]

theorem barrier_arg_of_positive_real_part {c : ℂ} (hc : 0 < c.re) :
    Complex.arg c = Real.arctan (c.im/c.re) := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc))
  simpa only [Complex.tan_arg] using (Real.arctan_tan h.1 h.2).symm

theorem disk_barrier_weight_preserves_boundary_sign {W c z : ℂ} {s : ℝ}
    (hs : 0 < s) (hc : c ≠ 0)
    (hW : W = (s : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) :
    (W*z).im = (‖W‖/‖c‖)*(c*z).im := by
  have hnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have he : Complex.exp ((Complex.arg c : ℂ)*Complex.I) = c/(‖c‖ : ℂ) :=
    (eq_div_iff (Complex.ofReal_ne_zero.mpr hnorm)).2
      (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I c)
  rw [hW, he]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    abs_of_nonneg (norm_nonneg c), div_self hnorm, mul_one]
  have h : (s : ℂ)*(c/(‖c‖ : ℂ))*z = ((s/‖c‖ : ℝ) : ℂ)*(c*z) := by
    rw [Complex.ofReal_div]
    ring
  rw [h]
  simp

open Lean Elab Command in
run_cmd do
  for n in [``disk_barrier_weight_of_odd_smooth_phase, ``barrier_arg_of_positive_real_part,
      ``disk_barrier_weight_preserves_boundary_sign] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
