import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem3Full
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert

/-!
# Theorem 4 (`thm:gap`): Uniform Separation Between One Use and Many Uses

Proves Theorem 4 of the paper directly on the actual `Thresholds.gammaN 1`, `Thresholds.gammaStar`,
`Thresholds.Qn 1`, and `Thresholds.Qcap`:
1. For every `0 < p ≤ 1/2`:
   `gammaN 1 p ≤ gOfK K0 p < gOfK 5 p ≤ gammaStar p ≤ 1/2`,
   with `gammaN 1 p < gOfK K0 p` strictly when `p < 1/2`.
2. For every `g ∈ [gOfK K0 p, gOfK 5 p)`, `Qn 1 g p = 0` and `0 < Qcap g p`.
3. Uniform gap width: `4 * (2 / 5 - g0) * (p * (1 - p)) ≤ gOfK 5 p - gOfK K0 p` and
   `(33 / 1000 : ℝ) * (p * (1 - p)) < gOfK 5 p - gOfK K0 p`.
4. Unconditional continuous extension to `p = 0`:
   `Tendsto gammaStar (𝓝[>] 0) (𝓝 (1 / 2))` (no external pinch hypothesis).
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem4Full

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.ConstantsCert
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.RepetitionBound
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem2Full
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem3Full

/-- **Theorem 4 (`thm:gap`), Part 1 (Uniform Separation & Width):**
for every `0 < p ≤ 1/2`:
1. `γ₁(p) ≤ g_{K₀}(p) < g₅(p) ≤ γ*(p) ≤ 1/2`, with `γ₁(p) < g_{K₀}(p)` for `p < 1/2`.
2. On `g_{K₀}(p) ≤ g < g₅(p)`, `Q₁(g, p) = 0 < Q(g, p)`.
3. `g₅(p) - g_{K₀}(p) ≥ 4 (2/5 - g₀) p(1 - p) > (33/1000) p(1 - p)`. -/
theorem theorem4_uniform_separation_full {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    gammaN 1 p ≤ gOfK K0 p ∧
    (p < 1 / 2 → gammaN 1 p < gOfK K0 p) ∧
    gOfK K0 p < gOfK 5 p ∧
    gOfK 5 p ≤ gammaStar p ∧
    gammaStar p ≤ 1 / 2 ∧
    (∀ g : ℝ, gOfK K0 p ≤ g → g < gOfK 5 p → Qn 1 g p = 0 ∧ 0 < Qcap g p) ∧
    4 * (2 / 5 - g0) * (p * (1 - p)) ≤ gOfK 5 p - gOfK K0 p ∧
    (33 / 1000 : ℝ) * (p * (1 - p)) < gOfK 5 p - gOfK K0 p := by
  have hK0_gt5 : (5 : ℝ) < K0 := by linarith [K0_bounds_and_width_const.1]
  have hK0_pos : 0 < K0 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have ⟨hγ_half, hKcut_half, _, hKcut_anti, hconv, _⟩ := theorem2_Kcut_and_universal_cutoff
  -- 1. `gammaN 1 p ≤ gOfK K0 p` (strict for `p < 1/2`)
  have hγ_le_gK0 : gammaN 1 p ≤ gOfK K0 p := by
    have h0 := hconv p K0 hp0 hp1 hK0_pos (le_refl _)
    exact (Qn_eq_zero_iff_ge_gammaN one_pos hp0.le hp_lt1.le
      (gOfK_pos hK0_pos.le hp0.le hp_lt1.le).le
      (by linarith [gOfK_lt_half hK0_pos hp0 hp_lt1])).mp h0
  have hγ_lt_gK0 : p < 1 / 2 → gammaN 1 p < gOfK K0 p := by
    intro hplt
    have hγ_pos : 0 < gammaN 1 p := (gammaN_pos_le_half one_pos hp0.le hp_lt1.le).1
    have hγ_lt_half : gammaN 1 p < 1 / 2 := lt_of_le_of_lt hγ_le_gK0 (gOfK_lt_half hK0_pos hp0 hp_lt1)
    have hKcut_gt : K0 < Kcut p := by
      rw [← hKcut_half]
      exact hKcut_anti ⟨hp0, hp1⟩ ⟨by norm_num, le_refl _⟩ hplt
    have hg_eq : gOfK (Kcut p) p = gammaN 1 p := gOfK_Kparam hγ_pos hγ_lt_half hp0 hp_lt1
    rw [← hg_eq]
    exact gOfK_strictAnti_K hp0 hp_lt1 hK0_pos.le hKcut_gt
  -- 2. `gOfK K0 p < gOfK 5 p`
  have hgK0_lt_g5 : gOfK K0 p < gOfK 5 p :=
    gOfK_strictAnti_K hp0 hp_lt1 (by norm_num) hK0_gt5
  -- 3. `gOfK 5 p ≤ gammaStar p ≤ 1/2`
  have hg5_pos : 0 < gOfK 5 p := gOfK_pos (by norm_num) hp0.le hp_lt1.le
  have hg5_lt_half : gOfK 5 p < 1 / 2 := gOfK_lt_half (by norm_num) hp0 hp_lt1
  have hQ_pos_lt_g5 : ∀ g : ℝ, 0 < g → g < gOfK 5 p → 0 < Qcap g p := by
    intro g hg0 hglt
    have hcrit := K_gt_five_implies_rep_criterion hp0 hp1 hg0 hglt
    exact (theorem3_repetition_code hg0 (by linarith) hp0 hp_lt1).2 (by linarith) hcrit
  have hg5_le_γstar : gOfK 5 p ≤ gammaStar p := by
    by_contra hlt; push Not at hlt
    -- Pick `g = max (gammaStar p) (gOfK 5 p / 2)`? Wait: if `gammaStar p < gOfK 5 p`,
    -- pick `g = (gammaStar p + gOfK 5 p) / 2 ∈ (gammaStar p, gOfK 5 p)`!
    set g := (gammaStar p + gOfK 5 p) / 2
    have ⟨hγs0, _⟩ := gammaStar_pos_le_half hp0.le hp_lt1.le
    have hg0 : 0 < g := by dsimp only [g]; linarith
    have hg_lt : g < gOfK 5 p := by dsimp only [g]; linarith
    have hg_gt : gammaStar p < g := by dsimp only [g]; linarith
    have hpos := hQ_pos_lt_g5 g hg0 hg_lt
    have hlt_γs := (Qcap_pos_iff_lt_gammaStar hp0.le hp_lt1.le hg0.le (by linarith)).mp hpos
    linarith
  have hγs_le_half : gammaStar p ≤ 1 / 2 := (gammaStar_pos_le_half hp0.le hp_lt1.le).2
  -- 4. On `[gOfK K0 p, gOfK 5 p)`, `Qn 1 g p = 0 ∧ 0 < Qcap g p`
  have hsep : ∀ g : ℝ, gOfK K0 p ≤ g → g < gOfK 5 p → Qn 1 g p = 0 ∧ 0 < Qcap g p := by
    intro g hg_ge hg_lt
    have hg0 : 0 < g := lt_of_lt_of_le (gOfK_pos hK0_pos.le hp0.le hp_lt1.le) hg_ge
    refine ⟨?_, hQ_pos_lt_g5 g hg0 hg_lt⟩
    exact (Qn_eq_zero_iff_ge_gammaN one_pos hp0.le hp_lt1.le hg0.le (by linarith)).mpr (hγ_le_gK0.trans hg_ge)
  -- 5. Uniform width lower bound from `ConstantsCert.uniform_width_lower_bound`
  have ⟨hw1, hw2⟩ := uniform_width_lower_bound hp0 hp1
  exact ⟨hγ_le_gK0, hγ_lt_gK0, hgK0_lt_g5, hg5_le_γstar, hγs_le_half, hsep, hw1, hw2⟩

/-- **Theorem 4 (`thm:gap`), Part 2 (Unconditional Limit at `p = 0`):**
`gammaStar p → 1 / 2` as `p ↓ 0` (no external pinch hypothesis). -/
theorem theorem4_limit_at_zero_full :
    Tendsto gammaStar (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hg5_lim : Tendsto (fun p : ℝ => gOfK 5 p) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hcont : ContinuousAt (fun p : ℝ => gOfK 5 p) 0 := by
      unfold gOfK
      have h1 : ContinuousAt (fun p : ℝ => 1 + Real.sqrt (1 + 5 * (p * (1 - p)))) 0 := by fun_prop
      have hne : 1 + Real.sqrt (1 + 5 * ((0 : ℝ) * (1 - 0))) ≠ 0 := by norm_num
      exact continuousAt_const.div h1 hne
    have hval : gOfK 5 0 = 1 / 2 := by unfold gOfK; norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg5_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    exact (theorem4_uniform_separation_full hp.1 hp.2.le).2.2.2.1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    exact (theorem4_uniform_separation_full hp.1 hp.2.le).2.2.2.2.1

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Theorem4Full
