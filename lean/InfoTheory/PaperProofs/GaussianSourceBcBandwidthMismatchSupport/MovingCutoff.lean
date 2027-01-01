module
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.OrderClosed

public section
namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem cutoff_converges {T U : ℝ} {u : ℕ → ℝ}
    (h : Tendsto u atTop (𝓝 U)) (hle : T ≤ U) :
    Tendsto (fun n => min T (u n)) atTop (𝓝 T) := by
  simpa only [min_eq_left hle] using
    (tendsto_const_nhds (x := T) (f := (atTop : Filter ℕ))).min h

theorem moving_fatou {T : ℝ} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 T))
    (F : ℕ → ℝ → ℝ≥0∞) (f : ℝ → ℝ≥0∞)
    (hm : ∀ n, Measurable (F n))
    (hf : ∀ x ∈ Ioo 0 T, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    {b : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 B))
    (bound : ∀ᶠ n in atTop, (∫⁻ x in Ioo 0 (t n), F n x) ≤ b n) :
    (∫⁻ x in Ioo 0 T, f x) ≤ B := by
  let G := fun n => (Ioo 0 (t n)).indicator (F n)
  have hG : ∀ n, Measurable (G n) := fun n => (hm n).indicator measurableSet_Ioo
  have heq : (∫⁻ x in Ioo 0 T, f x) =
      ∫⁻ x in Ioo 0 T, liminf (fun n => G n x) atTop := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hlim : Tendsto (fun n => G n x) atTop (𝓝 (f x)) := by
      apply (hf x hx).congr'
      filter_upwards [(tendsto_order.mp ht).1 x hx.2] with n hn
      exact (Set.indicator_of_mem (show x ∈ Ioo 0 (t n) from ⟨hx.1,hn⟩) (F n)).symm
    exact hlim.liminf_eq.symm
  rw [heq]
  refine (MeasureTheory.lintegral_liminf_le hG).trans ?_
  rw [← hb.liminf_eq]
  refine Filter.liminf_le_liminf ?_ ⟨0, Eventually.of_forall fun _ => bot_le⟩
    (isCoboundedUnder_ge_of_le atTop fun _ => le_top)
  filter_upwards [bound] with n hn
  calc
    _ ≤ ∫⁻ x, G n x := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_indicator measurableSet_Ioo (F n)
    _ ≤ _ := hn
end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
