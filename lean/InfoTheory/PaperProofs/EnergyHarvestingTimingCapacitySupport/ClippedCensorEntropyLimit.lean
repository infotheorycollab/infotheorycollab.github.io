import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedTailEntropy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Entropies of finite truncations converge to the original finite-mean
countable output entropy, including after averaging conditional rows. -/

noncomputable section

open scoped Topology
open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DistN

/-- Entropy of the finite output with one atom for the whole tail above `N`. -/
def collapsedEntropy (d : DistN) (N : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (N + 1), negMulLog (d.p j)) + negMulLog (d.surv N)

/-- Finite output truncation preserves the countable entropy in the limit. -/
theorem collapsedEntropy_tendsto (d : DistN) (hd : d.FiniteMean) :
    Tendsto d.collapsedEntropy atTop (𝓝 d.entropy) := by
  have hP := (d.summable_entropy hd).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hCont : Continuous negMulLog := by unfold negMulLog; exact Real.continuous_mul_log.neg
  have hS := (hCont.tendsto 0).comp d.surv_tendsto_zero
  change Tendsto (fun N => (∑ j ∈ Finset.range (N + 1), negMulLog (d.p j)) + negMulLog (d.surv N))
    atTop (𝓝 (∑' j, negMulLog (d.p j)))
  simpa only [Function.comp_def, negMulLog_zero, add_zero] using hP.add hS

private theorem collapsedEntropy_nonneg (d : DistN) (N : ℕ) : 0 ≤ d.collapsedEntropy N := by
  have hS : d.surv N ≤ 1 := by
    rw [d.surv_eq_one_sub_sum]
    exact sub_le_self _ (Finset.sum_nonneg (fun j _ => d.nonneg j))
  exact add_nonneg
    (Finset.sum_nonneg (fun j _ => negMulLog_nonneg (d.nonneg j) (d.le_one j)))
    (negMulLog_nonneg (d.surv_nonneg N) hS)

/-- Finite output truncation also preserves conditional entropy in the limit
when the full row entropy is integrable. -/
theorem integral_collapsedEntropy_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : α → DistN) (hmeas : ∀ j, Measurable (fun a => (p a).p j))
    (hMean : ∀ᵐ a ∂μ, (p a).FiniteMean) (hInt : Integrable (fun a => (p a).entropy) μ) :
    Tendsto (fun N => ∫ a, (p a).collapsedEntropy N ∂μ) atTop (𝓝 (∫ a, (p a).entropy ∂μ)) := by
  have hCont : Continuous negMulLog := by unfold negMulLog; exact Real.continuous_mul_log.neg
  have hMeas (N : ℕ) : Measurable (fun a => (p a).collapsedEntropy N) := by
    have hp : Measurable (fun a => ∑ j ∈ Finset.range (N + 1), (p a).p j) :=
      Finset.measurable_sum (Finset.range (N + 1)) (fun j _ => hmeas j)
    have hs : Measurable (fun a => (p a).surv N) := by
      simp only [surv_eq_one_sub_sum]
      exact measurable_const.sub hp
    exact (Finset.measurable_sum (Finset.range (N + 1)) (fun j _ => hCont.measurable.comp (hmeas j))).add
      (hCont.measurable.comp hs)
  refine tendsto_integral_of_dominated_convergence _ (fun N => (hMeas N).aestronglyMeasurable) hInt ?_ ?_
  · intro N
    filter_upwards [hMean] with a ha
    rw [Real.norm_of_nonneg ((p a).collapsedEntropy_nonneg N)]
    exact (p a).censored_entropy_le ha N
  · exact hMean.mono (fun a h => (p a).collapsedEntropy_tendsto h)

end DistN

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DistN.collapsedEntropy_tendsto,
      ``DistN.integral_collapsedEntropy_tendsto] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
