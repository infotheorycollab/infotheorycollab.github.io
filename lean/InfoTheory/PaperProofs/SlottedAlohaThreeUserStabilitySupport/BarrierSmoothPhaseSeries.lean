import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierDiskWeight
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries

/-! A power series with rapidly decreasing real coefficients is smooth
on the closed disk. Each derivative has its own uniformly convergent
series, including at the boundary. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Metric Set
open scoped ContDiff Topology

private def nextPhaseCoefficients (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n + 1 : ℕ) * a (n + 1)

private theorem next_phase_summable {a : ℕ → ℝ}
    (ha : ∀ k : ℕ, Summable fun n : ℕ => (n : ℝ)^k * ‖a n‖) (k : ℕ) :
    Summable fun n : ℕ => (n : ℝ)^k * ‖nextPhaseCoefficients a n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_nat_add_iff 1).mpr (ha (k + 1)))
  have hn : (n : ℝ)^k ≤ ((n + 1 : ℕ) : ℝ)^k :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ n) k
  rw [nextPhaseCoefficients, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (mul_nonneg (by positivity) (norm_nonneg _))

private theorem phase_series_continuous_closed {a : ℕ → ℝ} (ha : Summable fun n => ‖a n‖) :
    ContinuousOn (barrierPhaseSeries a) (closedBall (0 : ℂ) 1) := by
  unfold barrierPhaseSeries
  refine continuousOn_tsum (u := fun n => ‖a n‖) (fun n => ?_) ha ?_
  · exact (continuous_const.mul ((continuous_id : Continuous (id : ℂ → ℂ)).pow n)).continuousOn
  · intro n z hz
    rw [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hz))

private theorem phase_series_hasDerivAt {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ => ‖nextPhaseCoefficients a n‖)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (barrierPhaseSeries a) (barrierPhaseSeries (nextPhaseCoefficients a) z) z := by
  let d := fun (n : ℕ) (w : ℂ) => (a n : ℂ) * ((n : ℂ) * w^(n - 1))
  let u := fun n : ℕ => (n : ℝ) * ‖a n‖
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).mp
    apply ha.congr
    intro n
    simp [u, nextPhaseCoefficients, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have hd (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ‖d n w‖ ≤ u n := by
    dsimp only [d, u]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast, norm_pow, ← mul_assoc,
      mul_comm ‖a n‖]
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (norm_nonneg _))
      (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le)
  have h0 : Summable (fun n : ℕ => (a n : ℂ) * (0 : ℂ)^n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  have h := hasDerivAt_tsum_of_isPreconnected (u := u) (g' := d)
    hu isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (fun n w _ => (hasDerivAt_pow n w).const_mul (a n : ℂ)) hd
    (mem_ball_self zero_lt_one) h0 hz
  have hsum : Summable (fun n : ℕ => d n z) :=
    Summable.of_norm_bounded hu (fun n => hd n z hz)
  have he : (∑' n, d n z) = barrierPhaseSeries (nextPhaseCoefficients a) z := by
    have hh := hsum.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, show d 0 z = 0 by simp [d], zero_add] at hh
    rw [← hh]
    unfold barrierPhaseSeries
    congr 1
    funext n
    simp only [d, nextPhaseCoefficients, Complex.ofReal_mul, Complex.ofReal_natCast,
      Nat.add_sub_cancel]
    ring
  exact he ▸ h

theorem barrier_phase_series_smooth_closed {a : ℕ → ℝ}
    (ha : ∀ k : ℕ, Summable fun n : ℕ => (n : ℝ)^k * ‖a n‖) :
    ContDiffOn ℝ ∞ (barrierPhaseSeries a) (closedBall (0 : ℂ) 1) := by
  let B := ball (0 : ℂ) 1
  let D := closedBall (0 : ℂ) 1
  have hBD : closure B = D := closure_ball _ one_ne_zero
  have hDD : UniqueDiffOn ℝ D := uniqueDiffOn_convex (convex_closedBall _ _) (by
    change (interior (closedBall (0 : ℂ) 1)).Nonempty
    rw [interior_closedBall (0 : ℂ) one_ne_zero]
    exact ⟨0, mem_ball_self zero_lt_one⟩)
  rw [contDiffOn_infty]
  intro k
  induction k generalizing a with
  | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact phase_series_continuous_closed (by simpa using ha 0)
  | succ k ih =>
      let b := nextPhaseCoefficients a
      let F := barrierPhaseSeries a
      let G := ContinuousLinearMap.mul ℝ ℂ ∘ barrierPhaseSeries b
      have hb := next_phase_summable ha
      have hFc : ContinuousOn F D := phase_series_continuous_closed (by simpa using ha 0)
      have hsub : B ⊆ D := hBD ▸ subset_closure
      have hGc : ContinuousOn G D := (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn
        (phase_series_continuous_closed (by simpa using hb 0))
      have hB (z : ℂ) (hz : z ∈ B) : HasFDerivAt F (G z) z := by
        have h := (phase_series_hasDerivAt (by simpa using hb 0) hz).hasFDerivAt.restrictScalars ℝ
        convert h using 1
        ext w
        simp [G, b, smul_eq_mul, mul_comm]
      have hD (z : ℂ) (hz : z ∈ D) : HasFDerivWithinAt F (G z) D z := by
        rw [← hBD]
        apply hasFDerivWithinAt_closure_of_tendsto_fderiv
          (fun w hw => (hB w hw).differentiableAt.differentiableWithinAt)
          (convex_ball _ _) isOpen_ball
        · intro w hw
          exact (hFc w (hBD ▸ hw)).mono hsub
        · have hG := (hGc z hz).mono hsub
          apply hG.congr'
          filter_upwards [self_mem_nhdsWithin] with w hw
          exact (hB w hw).fderiv.symm
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hDD]
      refine ⟨fun z hz => (hD z hz).differentiableWithinAt, by simp, ?_⟩
      refine ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn (ih hb)).congr fun z hz => ?_
      exact (hD z hz).fderivWithin (hDD z hz)

open Lean Elab Command in
run_cmd do
  let n := ``barrier_phase_series_smooth_closed
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
