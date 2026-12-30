import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Lean.Util.CollectAxioms

/-! The holomorphic weight constructed from an odd boundary phase
with absolutely summable sine coefficients. -/

open Complex Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- The analytic series with real coefficients whose imaginary part
has the prescribed sine expansion on the circle. -/
noncomputable def barrierPhaseSeries (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n, (a n : ℂ) * z^n

private theorem phase_series_bound (a : ℕ → ℝ) (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(a n : ℂ)*z^n‖ ≤ ‖a n‖ := by
  rw [norm_mul, Complex.norm_real, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private theorem phase_series_real (a : ℕ → ℝ) (r : ℝ) :
    barrierPhaseSeries a (r : ℂ) = ((∑' n, a n * r^n : ℝ) : ℂ) := by
  simp only [barrierPhaseSeries, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Exponentiating the real-coefficient phase series gives a zero-free
holomorphic weight. On the whole closed real diameter it is positive.
On the circle it multiplies the phase factor by a positive real scale. -/
theorem disk_barrier_weight_from_phase_explicit (a : ℕ → ℝ) (ha : Summable fun n => ‖a n‖)
    (β : ℂ → ℝ) (hβ : ∀ z, ‖z‖ = 1 → (barrierPhaseSeries a z).im = β z)
    (r : ℝ) :
    let W := fun z : ℂ => Complex.exp (barrierPhaseSeries a z-barrierPhaseSeries a r)
    ContinuousOn W (closedBall 0 1) ∧ DifferentiableOn ℂ W (ball 0 1) ∧
      (∀ z, W z ≠ 0) ∧ W (r : ℂ) = 1 ∧
      (∀ t : ℝ, ∃ s : ℝ, 0 < s ∧ W (t : ℂ) = s) ∧
      (∀ z, ‖z‖ = 1 → ∃ scale : ℝ, 0 < scale ∧
        W z = (scale : ℂ)*Complex.exp ((β z : ℂ)*Complex.I)) := by
  let F := barrierPhaseSeries a
  let W := fun z : ℂ => Complex.exp (F z-F r)
  have hFc : ContinuousOn F (closedBall 0 1) := by
    unfold F barrierPhaseSeries
    refine continuousOn_tsum (u := fun n => ‖a n‖) ?_ ha ?_
    · intro n
      exact (continuous_const.mul ((continuous_id : Continuous (id : ℂ → ℂ)).pow n)).continuousOn
    · intro n z hz
      exact phase_series_bound a n z (by simpa only [mem_closedBall,dist_zero_right] using hz)
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    unfold F barrierPhaseSeries
    refine differentiableOn_tsum_of_summable_norm (u := fun n => ‖a n‖) ha ?_ isOpen_ball ?_
    · intro n
      exact DifferentiableOn.mul (differentiableOn_const (a n : ℂ))
        ((differentiableOn_id : DifferentiableOn ℂ (id : ℂ → ℂ) (ball 0 1)).pow n)
    · intro n z hz
      exact phase_series_bound a n z (by simpa only [dist_zero_right] using
        (show dist z 0 < 1 from hz).le)
  refine ⟨Complex.continuous_exp.comp_continuousOn (hFc.sub continuousOn_const),
    Complex.differentiable_exp.comp_differentiableOn (hFd.sub (differentiableOn_const (F r))),
    fun z => Complex.exp_ne_zero _, by simp [W],?_,?_⟩
  · intro t
    refine ⟨Real.exp ((∑' n, a n*t^n)-(∑' n, a n*r^n)), Real.exp_pos _,?_⟩
    dsimp only [W,F]
    rw [phase_series_real, phase_series_real, ← Complex.ofReal_sub, Complex.ofReal_exp]
  · intro z hz
    let d := F z-F r
    refine ⟨Real.exp d.re,Real.exp_pos _,?_⟩
    have him : d.im = β z := by
      dsimp only [d,F]
      rw [Complex.sub_im, hβ z hz, phase_series_real, Complex.ofReal_im, sub_zero]
    have he : d = (d.re : ℂ) + (β z : ℂ)*Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, him]
    change Complex.exp d = (Real.exp d.re : ℂ)*Complex.exp ((β z : ℂ)*Complex.I)
    calc
      _ = Complex.exp ((d.re : ℂ) + (β z : ℂ)*Complex.I) := congrArg Complex.exp he
      _ = _ := by rw [Complex.exp_add, Complex.ofReal_exp]

/-- There is a normalized, zero-free holomorphic weight for any
absolutely summable real Taylor series with the prescribed phase. -/
theorem disk_barrier_weight_from_phase (a : ℕ → ℝ) (ha : Summable fun n => ‖a n‖)
    (β : ℂ → ℝ) (hβ : ∀ z, ‖z‖ = 1 → (barrierPhaseSeries a z).im = β z)
    (r : ℝ) :
    ∃ W : ℂ → ℂ,
      ContinuousOn W (closedBall 0 1) ∧ DifferentiableOn ℂ W (ball 0 1) ∧
      (∀ z, W z ≠ 0) ∧ W (r : ℂ) = 1 ∧
      (∀ t : ℝ, ∃ s : ℝ, 0 < s ∧ W (t : ℂ) = s) ∧
      (∀ z, ‖z‖ = 1 → ∃ scale : ℝ, 0 < scale ∧
        W z = (scale : ℂ)*Complex.exp ((β z : ℂ)*Complex.I)) :=
  ⟨_, disk_barrier_weight_from_phase_explicit a ha β hβ r⟩

open Lean Elab Command in
run_cmd do
  for n in [``disk_barrier_weight_from_phase_explicit, ``disk_barrier_weight_from_phase] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
