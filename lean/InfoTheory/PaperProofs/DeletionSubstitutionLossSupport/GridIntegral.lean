import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GridValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory Filter Topology
variable {H m : ℝ} {k : ℕ}

variable {h m' ρ : ℕ → ℝ} {K : ℕ → ℕ} {T B : ℝ}
abbrev domain (T B : ℝ) := Set.Ico (0:ℝ) T ×ˢ Set.Ico (0:ℝ) B

theorem envelope_integrable (T B C : ℝ) :
    Integrable ((domain T B).indicator (fun _ => C)) := by
  apply (integrable_indicator_iff (measurableSet_Ico.prod measurableSet_Ico)).mpr
  refine integrableOn_const ?_
  change volume.prod volume (domain T B) ≠ ⊤
  rw [domain,Measure.prod_prod]
  exact (ENNReal.mul_lt_top measure_Ico_lt_top measure_Ico_lt_top).ne

theorem regular_energy {b : Test} (hb : Regular b T B) :
    Integrable (fun z => b z ^ 2) := by
  obtain ⟨C,hC,hc⟩ := hb.bounded
  apply (envelope_integrable T B (C^2)).mono' (hb.measurable.pow_const 2).aestronglyMeasurable
  filter_upwards with z
  by_cases hz : z ∈ domain T B
  · rw [Set.indicator_of_mem hz,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc z) 2
  · rw [Set.indicator_of_notMem hz,hb.support z hz]
    norm_num

theorem grid_integral_limit (hh : Tendsto h atTop atTop) (hm : Tendsto m' atTop atTop)
    (hr : Tendsto (fun n => m' n/h n) atTop (𝓝 0))
    (hk : Tendsto (fun n => (K n:ℝ)/h n) atTop (𝓝 T))
    {b : Test} (hb : Regular b T B) :
    Tendsto (fun n => ∫ z, grid (K n) (h n) (m' n) b z) atTop (𝓝 (∫ z, b z^2)) := by
  obtain ⟨C,hC,hc⟩ := hb.bounded
  refine tendsto_integral_filter_of_dominated_convergence
    ((domain T B).indicator (fun _ => C^2)) ?_ ?_ (envelope_integrable _ _ _)
    (grid_limit hh hm hr hk hb)
  · filter_upwards [hh.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0)] with n hn hmn
    exact (step_integral hn hmn _).1.aestronglyMeasurable
  · filter_upwards [hh.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_gt_atTop 0)] with n hn hmn
    filter_upwards with z
    by_cases hz : z ∈ domain T B
    · rw [Set.indicator_of_mem hz,grid_value hn hmn]
      split
      · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc _) 2
      · simp [sq_nonneg]
    · rw [Set.indicator_of_notMem hz,grid_off hn hmn _ hb z hz,norm_zero]

theorem energy_limit (hh : Tendsto h atTop atTop) (hm : Tendsto m' atTop atTop)
    (hr : Tendsto (fun n => m' n/h n) atTop (𝓝 0))
    (hk : Tendsto (fun n => (K n:ℝ)/h n) atTop (𝓝 T))
    (hf : Tendsto (fun n => ρ n ^ 4 * h n * m' n) atTop (𝓝 1))
    {b : Test} (hb : Regular b T B) :
    Tendsto (fun n => energy (pairForm (K n) b (h n) (m' n) (ρ n))/2)
      atTop (𝓝 (∫ z, b z^2)) := by
  have hl := hf.mul (grid_integral_limit hh hm hr hk hb)
  rw [one_mul] at hl
  apply hl.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_gt_atTop 0)] with n hn hmn
  unfold grid
  rw [lag_energy,(step_integral hn hmn _).2]
  field_simp


run_cmd do
  for result in #[``envelope_integrable, ``regular_energy, ``grid_integral_limit, ``energy_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
