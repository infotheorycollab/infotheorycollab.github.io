import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryNormalTail
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.TreeCarry
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Normalization and second-moment tails for the Irwin–Hall CDF
-/

open MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

/-- CDF after subtracting the Irwin–Hall mean and dividing by its standard deviation. -/
noncomputable def irwinHallNormalizedCDF (n : ℕ) (x : ℝ) : ℝ :=
  irwinHallCDF n ((n : ℝ) / 2 + Real.sqrt ((n : ℝ) / 12) * x)

private theorem irwinHall_integrable_weighted (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun y => g y * irwinHallPDF n y) volume := by
  have hsupp (t : ℝ) (ht : t ∉ Set.Icc (0 : ℝ) (n : ℝ)) : irwinHallPDF n t = 0 := by
    by_cases h₀ : t < 0
    · exact irwinHallPDF_eq_zero_of_lt_zero n h₀
    · apply irwinHallPDF_eq_zero_of_ge n
      by_contra h
      exact ht ⟨le_of_not_gt h₀, le_of_lt (lt_of_not_ge h)⟩
  have hcompact : IsCompact (Set.Icc (0 : ℝ) (n : ℝ)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
  refine ((integrableOn_const (C := max M 0) (s := Set.Icc (0 : ℝ) (n : ℝ))
    (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
    (hg.measurable.mul (irwinHallPDF_measurable n)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (n : ℝ)
    · rw [Set.indicator_of_mem ht, abs_mul, abs_of_nonneg (irwinHallPDF_nonneg n t)]
      have hb : |g t| ≤ M := by simpa only [Real.norm_eq_abs] using hM t ht
      have hb' := hb.trans (le_max_left M 0)
      simpa using mul_le_mul hb' (irwinHallPDF_le_one n t) (irwinHallPDF_nonneg n t) (le_max_right _ _)
    · rw [Set.indicator_of_notMem ht, hsupp t ht, mul_zero, abs_zero]

private theorem irwinHall_secondMoment_tail_bound {n : ℕ} (hn : 1 ≤ n) {s : Set ℝ}
    (hs : MeasurableSet s) {x : ℝ} (hx : x ≠ 0)
    (hcut : ∀ y ∈ s, (Real.sqrt ((n : ℝ) / 12) * x) ^ 2 ≤ (y - (n : ℝ) / 2) ^ 2) :
    (∫ y in s, irwinHallPDF n y) ≤ 1 / x ^ 2 := by
  let V : ℝ := (n : ℝ) / 12
  have hV : 0 < V := div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  have hVx : 0 < V * x ^ 2 := by positivity
  let g (y : ℝ) := (1 / (V * x ^ 2)) * ((y - (n : ℝ) / 2) ^ 2 * irwinHallPDF n y)
  have hgi : Integrable g volume :=
    (irwinHall_integrable_weighted n ((continuous_id.sub continuous_const).pow 2)).const_mul _
  calc
    (∫ y in s, irwinHallPDF n y) ≤ ∫ y in s, g y := by
      apply setIntegral_mono_on (irwinHallPDF_integrable n).integrableOn hgi.integrableOn hs
      intro y hy
      have hc := hcut y hy
      rw [mul_pow, Real.sq_sqrt hV.le] at hc
      change V * x ^ 2 ≤ (y - (n : ℝ) / 2) ^ 2 at hc
      have hmul := mul_le_mul_of_nonneg_right hc (irwinHallPDF_nonneg n y)
      unfold g
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hVx).mpr (by simpa only [mul_comm] using hmul)
    _ ≤ ∫ y, g y := setIntegral_le_integral hgi (Eventually.of_forall fun y => by
      dsimp only [g]
      exact mul_nonneg (one_div_nonneg.mpr hVx.le)
        (mul_nonneg (sq_nonneg _) (irwinHallPDF_nonneg n y)))
    _ = 1 / x ^ 2 := by
      unfold g
      rw [integral_const_mul, (irwinHall_mean_and_var n hn).2]
      change 1 / (V * x ^ 2) * V = _
      field_simp [hV.ne', hx]

/-- The standardized Irwin–Hall CDF has the unit second-moment left-tail bound. -/
theorem irwinHallNormalizedCDF_left_tail {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x < 0) :
    irwinHallNormalizedCDF n x ≤ 1 / x ^ 2 := by
  unfold irwinHallNormalizedCDF irwinHallCDF
  refine irwinHall_secondMoment_tail_bound hn measurableSet_Iic hx.ne ?_
  intro y hy
  have hy' := Set.mem_Iic.mp hy
  have hs₀ : 0 ≤ Real.sqrt ((n : ℝ) / 12) := Real.sqrt_nonneg _
  have hsx : Real.sqrt ((n : ℝ) / 12) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs₀ hx.le
  have hneg : -(Real.sqrt ((n : ℝ) / 12) * x) ≤ - (y - (n : ℝ) / 2) := by linarith
  have hsq := pow_le_pow_left₀ (neg_nonneg.mpr hsx) hneg 2
  simpa only [neg_sq] using hsq

/-- The standardized Irwin–Hall CDF has the matching right-tail bound. -/
theorem irwinHallNormalizedCDF_right_tail {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    1 - irwinHallNormalizedCDF n x ≤ 1 / x ^ 2 := by
  unfold irwinHallNormalizedCDF irwinHallCDF
  let c := (n : ℝ) / 2 + Real.sqrt ((n : ℝ) / 12) * x
  have hc : (∫ y in Set.Ioi c, irwinHallPDF n y) =
      1 - ∫ y in Set.Iic c, irwinHallPDF n y := by
    rw [← Set.compl_Iic, setIntegral_compl measurableSet_Iic (irwinHallPDF_integrable n),
      irwinHallPDF_integral_one n hn]
  rw [← hc]
  refine irwinHall_secondMoment_tail_bound hn measurableSet_Ioi hx.ne' ?_
  intro y hy
  have hy' := (Set.mem_Ioi.mp hy).le
  apply pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hx.le)
  dsimp only [c] at hy'
  linarith

/-- Standardizing the carry CDF rescales its cumulative paired entropy. -/
theorem irwinHall_normalized_cpe {n : ℕ} (hn : 1 ≤ n) :
    cpe (irwinHallNormalizedCDF n) = cpe (irwinHallCDF n) / Real.sqrt ((n : ℝ) / 12) := by
  let μ : ℝ := (n : ℝ) / 2
  let d := Real.sqrt ((n : ℝ) / 12)
  let g (y : ℝ) := binEnt (irwinHallCDF n y)
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
  change (∫ x : ℝ, g (μ + d * x)) = (∫ y : ℝ, g y) / d
  calc
    _ = |d⁻¹| • ∫ y : ℝ, g (μ + y) := Measure.integral_comp_mul_left (fun y => g (μ + y)) d
    _ = _ := by
      have hs : (∫ y : ℝ, g (μ + y)) = ∫ y : ℝ, g y := by
        simpa only [sub_neg_eq_add, add_comm] using integral_sub_right_eq_self g (-μ)
      rw [hs, abs_of_nonneg (inv_nonneg.mpr hd.le), smul_eq_mul, inv_mul_eq_div]

/-- Pointwise convergence of standardized Irwin–Hall CDFs supplies the
normalized cumulative paired entropy limit with the paper's factor. -/
theorem cpe_irwinHall_tendsto_of_normalizedCDF {G : ℝ → ℝ}
    (hG : ∀ x, Tendsto (fun n : ℕ => irwinHallNormalizedCDF (n + 1) x) atTop (𝓝 (G x))) :
    Tendsto (fun n : ℕ => cpe (irwinHallCDF (n + 1)) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (cpe G / Real.sqrt 12)) := by
  have he := cpe_tendsto_of_cdf_chebyshev (F := fun n => irwinHallNormalizedCDF (n + 1))
    (fun n => (irwinHallCDF_mono _).measurable.comp
      (measurable_const.add (measurable_const.mul measurable_id)))
    (fun n x => ⟨irwinHallCDF_nonneg _ _, irwinHallCDF_le_one (by omega) _⟩)
    (fun n x hx => irwinHallNormalizedCDF_left_tail (by omega) (by linarith))
    (fun n x hx => irwinHallNormalizedCDF_right_tail (by omega) (by linarith)) hG
  change Tendsto (fun n : ℕ => cpe (irwinHallNormalizedCDF (n + 1))) atTop (𝓝 (cpe G)) at he
  refine (he.div_const (Real.sqrt 12)).congr ?_
  intro n
  rw [irwinHall_normalized_cpe (by omega), Real.sqrt_div (Nat.cast_nonneg _)]
  have hn : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
  have h₁₂ : 0 < Real.sqrt (12 : ℝ) := by positivity
  field_simp [hn.ne', h₁₂.ne']

run_cmd do
  for result in #[``irwinHallNormalizedCDF_left_tail, ``irwinHallNormalizedCDF_right_tail,
      ``irwinHall_normalized_cpe, ``cpe_irwinHall_tendsto_of_normalizedCDF] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
