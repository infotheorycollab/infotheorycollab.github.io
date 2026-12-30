import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.RandomizedCode

/-! Coordinate moments and real-valued block power for square-integrable codes. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

private def blockCoordinate {n : ℕ} (k : Fin n) : MacBlock n →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n => ℝ) k

theorem macBlock_memLp_coordinate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Ω → MacBlock n} (hX : MemLp X 2 μ) (k : Fin n) :
    MemLp (fun z => X z k) 2 μ := by
  have hMeas : AEStronglyMeasurable (fun z => X z k) μ :=
    (blockCoordinate k).continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  exact hX.norm.mono' hMeas (Filter.Eventually.of_forall fun z => PiLp.norm_apply_le (X z) k)

theorem macBlock_integral_norm_sq_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Ω → MacBlock n} (hX : MemLp X 2 μ) :
    (∫ z, ‖X z‖ ^ 2 ∂μ) = ∑ k, ∫ z, (X z k) ^ 2 ∂μ := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact integral_finsetSum _ fun k _ => (macBlock_memLp_coordinate hX k).integrable_sq

theorem macBlock_integral_coordinate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Ω → MacBlock n} (hX : Integrable X μ) (k : Fin n) :
    (∫ z, X z k ∂μ) = (∫ z, X z ∂μ) k :=
  (blockCoordinate k).integral_comp_comm hX

theorem macRandomized_real_power_le {n : ℕ} (hn : 0 < n) {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)]
    (code : RandomizedGaussianMacCode n R) (ρ : ℝ) (i : Fin 2) {p : ℝ}
    (hp : 0 ≤ p) (hPower : code.power seedLaw ρ i ≤ ENNReal.ofReal p) :
    (∑ k, ∫ z, (code.input ρ i z k) ^ 2 ∂macRandomizedLaw n seedLaw) / (n : ℝ) ≤ p := by
  have hX := code.input_memLp_of_finite_power seedLaw ρ i
    (hPower.trans_lt ENNReal.ofReal_lt_top)
  rw [← macBlock_integral_norm_sq_eq_sum hX]
  unfold RandomizedGaussianMacCode.power at hPower
  rw [← ofReal_integral_eq_lintegral_ofReal hX.norm.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)] at hPower
  exact (ENNReal.ofReal_le_ofReal_iff hp).mp hPower

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
