import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.DiscreteAuxiliaryEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SubcriticalAtomBound

/-! The vanishing maximum atom rules out exact attainment by a countable
causal auxiliary. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- In the subcritical regime every countable causal timing strategy has
rate strictly below capacity. -/
theorem theorem4_subcritical_countable_non_attainment {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hca : capNats q < aParam q) (D : DiscreteStrategy q) : D.rate < capNats q := by
  obtain ⟨⟨hc, _⟩, _⟩ := proposition2_attainment_of_exists hq0 hq1 (capNats_attained_flow hq0 hq1)
  have hS := sStar_pos hq0 hq1 hc hca
  let s := sStar q / 2
  have hs : 0 < s := half_pos hS
  obtain ⟨C, ε₀, hC, hε₀, hAtom⟩ := theorem4_subcritical_max_atom hq0 hq1 hca hs
    (by unfold s; linarith only [hS])
  by_contra! hRate
  have hPower := (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have hSmall : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hPower.const_mul C
  have hExp : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) < ε₀ := by
    have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hCast.eventually (eventually_gt_atTop (-Real.log ε₀))] with n hn
    exact (Real.exp_lt_exp.mpr (by linarith only [hn])).trans_eq (Real.exp_log hε₀)
  have hDpos := D.maxAtom_bounds.1
  obtain ⟨n, hn, hε⟩ := ((hSmall.eventually (gt_mem_nhds hDpos)).and hExp).exists
  have h := hAtom (Real.exp (-(n : ℝ))) D (Real.exp_pos _) hε (by linarith only [hRate, Real.exp_pos (-(n : ℝ))])
  rw [one_div, Real.log_inv, Real.log_exp, neg_neg] at h
  exact (not_lt_of_ge h) hn

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem4_subcritical_countable_non_attainment
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem4_subcritical_countable_non_attainment depends on disallowed axioms: {extra}"
