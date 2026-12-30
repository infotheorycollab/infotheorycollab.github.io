import Mathlib.Analysis.Analytic.Constructions
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapTruncation

/-! The finite-window complex potential is analytic away from the pole of the inverse-thinning parameter. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

theorem analytic_local (L : ℕ) (x : Word (6*L)) (z : ℂ) :
    AnalyticAt ℂ (localReward L x) z := by
  unfold localReward rawReward
  exact (Finset.analyticAt_fun_sum _ (fun D _ =>
    (((analyticAt_id.pow D.card).mul ((analyticAt_const.sub analyticAt_id).pow (6*L-D.card))).mul
      analyticAt_const))).div_const

theorem analytic_truncation (F : ℂ → (Fin n → ℕ) → ℂ) (t : ℂ → ℂ) (L : ℕ) (z : ℂ)
    (ht : AnalyticAt ℂ t z) (hf : ∀ k, AnalyticAt ℂ (fun d => F d k) z) :
    AnalyticAt ℂ (fun d => truncateGaps (t d) (F d) L) z := by
  simp_rw [truncate_sum]
  apply Finset.analyticAt_fun_sum
  intro k _
  by_cases hk : (∑ i, k i) ≤ L
  · simp only [hk,ite_true,gapTerm]
    exact (((analyticAt_const (v := (1:ℂ))).sub ht).pow n |>.mul
      (ht.pow (∑ i, k i))).mul (hf k)
  simp only [hk,ite_false]
  exact analyticAt_const

theorem analytic_tilt {z : ℂ} (hz : z ≠ 1) : AnalyticAt ℂ tilt z := by
  unfold tilt
  have hx : AnalyticAt ℂ (fun w : ℂ => -w) z := analyticAt_id.neg
  have hy : AnalyticAt ℂ (fun w : ℂ => 1-w) z := analyticAt_const.sub analyticAt_id
  exact hx.div hy (show 1-z ≠ 0 from sub_ne_zero.mpr hz.symm)

theorem analytic_potential (L : ℕ) (y : ℕ → Bool) {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ (potential L y) z := by
  have hh := analytic_truncation (sampledReward L y) tilt L z (analytic_tilt hz)
    (fun k => analytic_local L (sampled L y k) z)
  unfold potential
  have hy : AnalyticAt ℂ (fun w : ℂ => 1-w) z := analyticAt_const.sub analyticAt_id
  exact hh.div hy (show 1-z ≠ 0 from sub_ne_zero.mpr hz.symm)

open Lean in
run_cmd do
  for nm in #[``analytic_local,``analytic_truncation,``analytic_tilt,``analytic_potential] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
