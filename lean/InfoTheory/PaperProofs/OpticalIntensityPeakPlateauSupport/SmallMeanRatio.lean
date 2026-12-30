import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.SmallMean

/-! # H9: Small-mean capacity fraction under a sub-threshold peak `R = θ s`

For every `θ > 0`, as `m ↓ 0` with `s = √(2 ln(1/m))`,
`(capPeak (θ * s) m).toReal / (capMean m).toReal → min θ 1`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory Set Filter
open scoped ENNReal Topology

lemma level_tendsto_atTop : Tendsto level (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun m : ℝ => 1 / m) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun m : ℝ => 2 * Real.log (1 / m)) (𝓝[>] 0) atTop :=
    (Real.tendsto_log_atTop.comp h1).const_mul_atTop two_pos
  exact Real.tendsto_sqrt_atTop.comp h2

/-- **H9 (Small-mean peak-fraction law).** For every `θ > 0`,
`F_{θ s}(m) / C_A(m) → min θ 1` as `m ↓ 0`. -/
theorem small_mean_peak_ratio {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun m => (capPeak (θ * level m) m).toReal / (capMean m).toReal)
      (𝓝[>] 0) (𝓝 (min θ 1)) := by
  set α := min θ 1
  have hα0 : 0 < α := lt_min hθ zero_lt_one
  have hα_le1 : α ≤ 1 := min_le_right _ _
  have hα_leθ : α ≤ θ := min_le_left _ _
  -- Lower bound: `twoLevel (α * s) (m / (α * s))` is feasible for `capPeak (θ * s) m`
  -- and gives `F_{θ s}(m) ≥ m * (α * s / 2 - peakDensity - ...)`
  -- Upper bound: `F_{θ s}(m) ≤ min(θ * s * m / 2, C_A(m))`
  -- And `C_A(m) = m * (s / 2 + O(1))` from `small_mean`!
  have hlim_s := level_tendsto_atTop
  have hev_m : ∀ᶠ m in 𝓝[>] (0 : ℝ),
      0 < m ∧ m ≤ Real.exp (-(25 / 2)) ∧ 5 / α ≤ level m ∧
        Real.log (level m) / level m ≤ 1 := by
    have h1 : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < m := self_mem_nhdsWithin
    have h2 : ∀ᶠ m in 𝓝[>] (0 : ℝ), m ≤ Real.exp (-(25 / 2)) :=
      nhdsWithin_le_nhds (Iic_mem_nhds (Real.exp_pos _))
    have h3 : ∀ᶠ m in 𝓝[>] (0 : ℝ), max (5 / α) 5 ≤ level m :=
      hlim_s.eventually (eventually_ge_atTop _)
    filter_upwards [h1, h2, h3] with m hm0 hm1 hs
    have hs5 : 5 ≤ level m := (le_max_right _ _).trans hs
    have hls : Real.log (level m) ≤ level m :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact ⟨hm0, hm1, (le_max_left _ _).trans hs, (div_le_one (by linarith)).mpr hls⟩
  -- Sandwich between `α - C / s` and `α + C / s`!
  set C := 4 + 2 / α
  have hlow_lim : Tendsto (fun m => α - C / level m) (𝓝[>] 0) (𝓝 α) := by
    have h0 : Tendsto (fun m => C / level m) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlim_s
    simpa using tendsto_const_nhds.sub h0
  have hhigh_lim : Tendsto (fun m => α + C / level m) (𝓝[>] 0) (𝓝 α) := by
    have h0 : Tendsto (fun m => C / level m) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlim_s
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · -- Lower bound: `α - C / s ≤ F_{θ s}(m) / C_A(m)`
    filter_upwards [hev_m] with m ⟨hm0, hm1, hsα, hls1⟩
    set s := level m
    have hs5 : 5 ≤ s := level_ge hm0 hm1
    have hs0 : 0 < s := by linarith
    have hsm := small_mean (m := m) (R := s + Real.log s / s) hm0 hm1 le_rfl
    have hCA_pos : 0 < (capMean m).toReal := by
      have hc := peakDensity_lt
      have hmt : 1 ≤ mainTerm m - 1 / s := by
        unfold mainTerm
        have : 0 ≤ Real.log s / (2 * s) := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
        have : 1 / s ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hs5
        linarith
      nlinarith [hsm.1, hsm.2.1]
    have hCA_le : (capMean m).toReal ≤ m * (s / 2 + 1) := by
      have h1 := hsm.2.2
      have hmt : mainTerm m + 3 / (2 * s) ≤ s / 2 + 1 := by
        unfold mainTerm
        have : 0 < peakDensity := peakDensity_pos
        have : 3 / (2 * s) ≤ 3 / 10 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hls2 : Real.log s / (2 * s) ≤ 1 / 2 := by
          rw [show Real.log s / (2 * s) = (Real.log s / s) / 2 by ring]; linarith
        change s / 2 - peakDensity + Real.log s / (2 * s) + 3 / (2 * s) ≤ s / 2 + 1
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hmt hm0.le)
    -- Lower bound on `capPeak (θ * s) m` via `twoLevel (α * s) (m / (α * s))`
    set a := α * s
    have ha5 : 5 ≤ a := by simp only [a]; rwa [div_le_iff₀ hα0, mul_comm] at hsα
    have ha0 : 0 < a := by linarith
    have hm1' : m ≤ 1 := hm1.trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hp0 : 0 < m / a := div_pos hm0 ha0
    have hp1 : m / a < 1 := (div_lt_one ha0).mpr (by linarith)
    have hfeas : Feasible (Icc 0 (θ * s)) m (twoLevel a (m / a)) :=
      twoLevel_feasible hp0.le hp1.le ⟨le_rfl, mul_nonneg hθ.le hs0.le⟩
        ⟨ha0.le, mul_le_mul_of_nonneg_right hα_leθ hs0.le⟩
        (by rw [div_mul_cancel₀ _ ha0.ne'])
    have hF_ge_enn : ENNReal.ofReal (m / a * (-Real.log (m / a + Real.exp (-a ^ 2 / 2)) - a * peakDensity)) ≤
        capPeak (θ * s) m :=
      (info_two_ge ha0.le hp0 hp1).trans (info_le_capacityOn hfeas)
    have hF_ge : m / a * (-Real.log (m / a + Real.exp (-a ^ 2 / 2)) - a * peakDensity) ≤
        (capPeak (θ * s) m).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (capPeak_ne_top _ _)).mp hF_ge_enn
    -- Bound `-log(m / a + exp(-a^2/2)) ≥ a^2 / 2 - log 2`:
    -- Since `a ≤ s`, `m = exp(-s^2/2) ≤ exp(-a^2/2)`, and `m / a ≤ exp(-a^2/2)` (as `a ≥ 5 ≥ 1`)!
    have hm_le_exp : m / a ≤ Real.exp (-a ^ 2 / 2) := by
      have hsq : s ^ 2 / 2 = -Real.log m := level_sq hm0 hm1'
      have hm_eq : m = Real.exp (-s ^ 2 / 2) := by
        rw [show -s ^ 2 / 2 = Real.log m by linarith, Real.exp_log hm0]
      have ha_le_s : a ≤ s := by simp only [a]; nlinarith
      calc m / a ≤ m := div_le_self hm0.le (by linarith)
        _ = Real.exp (-s ^ 2 / 2) := hm_eq
        _ ≤ Real.exp (-a ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hlog_le : Real.log (m / a + Real.exp (-a ^ 2 / 2)) ≤ Real.log 2 - a ^ 2 / 2 := by
      have hsum : m / a + Real.exp (-a ^ 2 / 2) ≤ 2 * Real.exp (-a ^ 2 / 2) := by linarith
      have := Real.log_le_log (by positivity) hsum
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at this
      linarith
    have hF_ge2 : m * (a / 2 - 1) ≤ (capPeak (θ * s) m).toReal := by
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      have hc := peakDensity_lt
      have h1 : a ^ 2 / 2 - 1 - a * peakDensity ≤
          -Real.log (m / a + Real.exp (-a ^ 2 / 2)) - a * peakDensity := by linarith
      have h2 : m / a * (a ^ 2 / 2 - 1 - a * peakDensity) ≤ (capPeak (θ * s) m).toReal :=
        (mul_le_mul_of_nonneg_left h1 hp0.le).trans hF_ge
      have h3 : m / a * (a ^ 2 / 2 - 1 - a * peakDensity) = m * (a / 2 - 1 / a - peakDensity) := by
        field_simp [ha0.ne']
      have h4 : 1 / a ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) ha5
      rw [h3] at h2
      exact (mul_le_mul_of_nonneg_left (by linarith) hm0.le).trans h2
    rw [le_div_iff₀ hCA_pos]
    rcases le_or_gt (α - C / s) 0 with hneg | hpos
    · have hF0 : 0 ≤ (capPeak (θ * s) m).toReal := ENNReal.toReal_nonneg
      nlinarith
    · have h1 : (α - C / s) * (capMean m).toReal ≤ m * ((α - C / s) * (s / 2 + 1)) := by
        calc (α - C / s) * (capMean m).toReal ≤ (α - C / s) * (m * (s / 2 + 1)) :=
              mul_le_mul_of_nonneg_left hCA_le hpos.le
          _ = m * ((α - C / s) * (s / 2 + 1)) := by ring
      refine h1.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hm0.le) hF_ge2)
      simp only [a, C]
      have hmul : (α - (4 + 2 / α) / s) * (s / 2 + 1) =
          α * s / 2 + α - (2 + 1 / α) - (4 + 2 / α) / s := by
        field_simp [hs0.ne', hα0.ne']; ring
      rw [hmul]
      have hinv : 0 < 1 / α := by positivity
      have hcs : 0 < (4 + 2 / α) / s := by positivity
      linarith
  · -- Upper bound: `F_{θ s}(m) / C_A(m) ≤ α + C / s`
    filter_upwards [hev_m] with m ⟨hm0, hm1, hsα, _⟩
    set s := level m
    have hs5 : 5 ≤ s := level_ge hm0 hm1
    have hs0 : 0 < s := by linarith
    have hsm := small_mean (m := m) (R := s + Real.log s / s) hm0 hm1 le_rfl
    have hCA_ge : m * (s / 2 - 1) ≤ (capMean m).toReal := by
      have h1 := hsm.1.trans hsm.2.1
      have hmt : s / 2 - 1 ≤ mainTerm m - 1 / s := by
        unfold mainTerm
        have : 0 ≤ Real.log s / (2 * s) := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
        have : 1 / s ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hs5
        have := peakDensity_lt
        linarith
      exact (mul_le_mul_of_nonneg_left hmt hm0.le).trans h1
    have hCA_pos : 0 < (capMean m).toReal := by nlinarith
    rw [div_le_iff₀ hCA_pos]
    rcases le_total θ 1 with hθ1 | hθ1
    · -- `α = θ`, use `capPeak (θ * s) m ≤ θ * s * m / 2`!
      have hα_eq : α = θ := min_eq_left hθ1
      have hF_le : (capPeak (θ * s) m).toReal ≤ θ * s / 2 * m :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (capPeak_le_half (mul_nonneg hθ.le hs0.le))
      refine hF_le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hCA_ge (by positivity : 0 ≤ α + C / s)))
      rw [hα_eq, show θ * s / 2 * m = m * (θ * s / 2) by ring, ← mul_assoc, mul_comm (θ + C / s) m, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hm0.le
      have hmul : (θ + C / s) * (s / 2 - 1) = θ * s / 2 + (C / 2 - θ) - C / s := by
        field_simp [hs0.ne']; ring
      rw [hmul]
      have hC_ge : 4 ≤ C := by simp only [C]; linarith [div_pos two_pos hα0]
      have hCs : C / s ≤ C / 5 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hs5
      linarith
    · -- `α = 1`, use `capPeak (θ * s) m ≤ capMean m`!
      have hα_eq : α = 1 := min_eq_right hθ1
      have hF_le : (capPeak (θ * s) m).toReal ≤ (capMean m).toReal :=
        ENNReal.toReal_mono (capMean_ne_top m) (capPeak_le_capMean _ _)
      rw [hα_eq]
      have hpos : 0 ≤ C / s := by simp only [C]; positivity
      nlinarith

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
