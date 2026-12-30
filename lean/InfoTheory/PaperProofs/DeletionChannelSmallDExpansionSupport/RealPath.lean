import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunAbel

import Mathlib.Analysis.Analytic.OfScalars

/-! Extend any real analytic germ of one scalar variable to a complex disk, preserving its Taylor coefficients. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter FormalMultilinearSeries
open scoped Topology

theorem extend_real {t : ℝ → ℝ} (h : AnalyticAt ℝ t 0) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T 0 ∧ ∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ) := by
  obtain ⟨p,r,hp⟩ := h
  let q : FormalMultilinearSeries ℂ ℂ ℂ := ofScalars ℂ (fun n => (p.coeff n:ℂ))
  have hr : p.radius ≤ q.radius := by
    apply radius_le_of_le
    intro n
    unfold q
    rw [ofScalars_norm,Complex.norm_real,norm_apply_eq_norm_coef]
  have hq : HasFPowerSeriesOnBall q.sum q 0 r := by
    refine ⟨hp.r_le.trans hr,hp.r_pos,?_⟩
    intro x hx
    rw [zero_add]
    exact q.hasSum (Metric.eball_subset_eball (hp.r_le.trans hr) hx)
  refine ⟨q.sum,hq.analyticAt,?_⟩
  filter_upwards [Metric.eball_mem_nhds (0:ℝ) hp.r_pos] with x hx
  have he := (hp.hasSum hx).tsum_eq
  rw [zero_add] at he
  rw [← he,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  unfold q
  rw [ofScalars_apply_eq,apply_eq_pow_smul_coeff,smul_eq_mul,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_pow,mul_comm]

open Lean in
run_cmd do
  for nm in #[``extend_real] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
