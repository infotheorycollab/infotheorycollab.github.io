import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionLimitCalculus
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MovingCutoff

/-! Fatou's inequality with a moving open integration endpoint. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Only pointwise convergence strictly inside the limiting interval is
needed to carry a nonnegative integral inequality to a finite endpoint. -/
theorem lintegral_Ioo_le_of_movingCutoff_and_limsup {B : Type*}
    [MeasurableSpace B] {ν : Measure B}
    {T : ℕ → ℝ} {T₀ : ℝ} (hT : Tendsto T atTop (𝓝 T₀))
    {f : ℕ → ℝ → ℝ≥0∞} {F : ℝ → ℝ≥0∞} {g : ℕ → B → ℝ≥0∞} {G H : B → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, AEMeasurable (g n) ν)
    (hF : ∀ t ∈ Ioo 0 T₀, Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (hG : ∀ᵐ b ∂ν, limsup (fun n => g n b) atTop ≤ G b)
    (hH : ∀ n, g n ≤ᵐ[ν] H) (hHFin : (∫⁻ b, H b ∂ν) ≠ ∞)
    (hComparison : ∀ᶠ n in atTop, (∫⁻ t in Ioo 0 (T n), f n t) ≤ ∫⁻ b, g n b ∂ν) :
    (∫⁻ t in Ioo 0 T₀, F t) ≤ ∫⁻ b, G b ∂ν := by
  let q (n : ℕ) := (Ioo 0 (T n)).indicator (f n)
  refine lintegral_le_of_pointwise_limit_and_limsup (f := q)
    (fun n => ((hf n).indicator measurableSet_Ioo).aemeasurable) hg ?_ hG hH hHFin ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := T₀))]
      with t ht
    refine (hF t ht).congr' ?_
    filter_upwards [(tendsto_order.mp hT).1 t ht.2] with n hn
    exact (indicator_of_mem (show t ∈ Ioo 0 (T n) from ⟨ht.1, hn⟩) (f n)).symm
  · filter_upwards [hComparison] with n hn
    calc
      (∫⁻ t in Ioo 0 T₀, q n t) ≤ ∫⁻ t, q n t :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ t in Ioo 0 (T n), f n t := lintegral_indicator measurableSet_Ioo (f n)
      _ ≤ ∫⁻ b, g n b ∂ν := hn

/-- The moving-cutoff Fatou bound when the integral on the upper side
is fixed. -/
theorem lintegral_Ioo_le_of_movingCutoff {T : ℕ → ℝ} {T₀ : ℝ}
    (hT : Tendsto T atTop (𝓝 T₀)) {f : ℕ → ℝ → ℝ≥0∞} {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (hF : ∀ t ∈ Ioo 0 T₀, Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (hComparison : ∀ᶠ n in atTop, (∫⁻ t in Ioo 0 (T n), f n t) ≤ C) :
    (∫⁻ t in Ioo 0 T₀, F t) ≤ C :=
  moving_fatou hT f F hf hF tendsto_const_nhds hComparison

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
