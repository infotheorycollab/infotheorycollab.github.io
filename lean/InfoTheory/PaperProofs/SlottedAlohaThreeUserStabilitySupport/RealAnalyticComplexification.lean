import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.RealDeriv

/-! A real-analytic complex-valued parameter extends holomorphically,
using the same one-variable power-series coefficients. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Metric
open scoped Topology

/-- Complexification of a real-analytic parameter and agreement of the
real and holomorphic derivatives. -/
theorem aloha_real_analytic_complexification {f : ℝ → ℂ} {t : ℝ}
    (hf : AnalyticAt ℝ f t) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (t : ℂ) ∧
      (∀ᶠ s : ℝ in 𝓝 t, F (s : ℂ) = f s) ∧ deriv F (t : ℂ) = deriv f t := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ p.coeff
  have hnorm (n : ℕ) : ‖q n‖ = ‖p n‖ := by
    calc
      ‖q n‖ = ‖p.coeff n‖ := FormalMultilinearSeries.ofScalars_norm ℂ p.coeff n
      _ = ‖p n‖ := FormalMultilinearSeries.norm_apply_eq_norm_coef.symm
  have hrad : q.radius = p.radius := by simp only [FormalMultilinearSeries.radius, hnorm]
  have hrq : 0 < q.radius := by rw [hrad]; exact hp.r_pos.trans_le hp.r_le
  let F := fun z : ℂ => q.sum (z - (t : ℂ))
  have hA : AnalyticAt ℂ F (t : ℂ) := by
    have hS := (q.hasFPowerSeriesOnBall hrq).analyticAt
    have hS' : AnalyticAt ℂ q.sum ((t : ℂ) - (t : ℂ)) := by simpa using hS
    exact hS'.comp (f := fun z : ℂ => z - (t : ℂ)) (analyticAt_id.sub analyticAt_const)
  have hEq : ∀ᶠ s : ℝ in 𝓝 t, F (s : ℂ) = f s := by
    filter_upwards [Metric.eball_mem_nhds t hp.r_pos] with s hs
    have hs0 : s - t ∈ Metric.eball (0 : ℝ) r := by
      simpa only [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] using hs
    have hS := hp.sum hs0
    rw [show t + (s - t) = s by abel] at hS
    rw [hS]
    change q.sum ((s : ℂ) - (t : ℂ)) = p.sum (s - t)
    rw [← Complex.ofReal_sub]
    refine tsum_congr fun n => ?_
    rw [show q n (fun _ => ((s - t : ℝ) : ℂ)) = p.coeff n • (((s - t : ℝ) : ℂ) ^ n) from
      FormalMultilinearSeries.ofScalars_apply_eq p.coeff _ n, smul_eq_mul,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    rw [Complex.real_smul, Complex.ofReal_pow, mul_comm]
  have hEq' : f =ᶠ[𝓝 t] (fun s : ℝ => F (s : ℂ)) := Filter.EventuallyEq.symm hEq
  exact ⟨F, hA, hEq, ((hA.differentiableAt.hasDerivAt.comp_ofReal).congr_of_eventuallyEq hEq').deriv.symm⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_real_analytic_complexification
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
