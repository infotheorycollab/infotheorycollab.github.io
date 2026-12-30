import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Achievability

/-! The polynomial-sparsity corollary: `k = p^{θ+o(1)}`, that is `ln k / ln p → θ`. -/

open MeasureTheory Real Filter Finset
open scoped Topology

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {k : ℕ → ℕ} {θ : ℝ}

theorem log_natCast_tendsto : Tendsto (fun p : ℕ => log (p:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Two-sided polynomial bounds for `k = p^{θ+o(1)}`. -/
theorem poly_bounds (h : Tendsto (fun p => log (k p : ℝ) / log p) atTop (𝓝 θ)) {s t : ℝ} (hs0 : 0 < s)
    (hs : s < θ) (ht : θ < t) :
    ∀ᶠ p : ℕ in atTop, 1 ≤ k p ∧ (p:ℝ)^s ≤ k p ∧ (k p : ℝ) ≤ (p:ℝ)^t := by
  filter_upwards [h.eventually (lt_mem_nhds hs), h.eventually (gt_mem_nhds ht),
    log_natCast_tendsto.eventually_gt_atTop 0, eventually_ge_atTop 1] with p h1 h2 hl hp
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  rw [lt_div_iff₀ hl] at h1
  rw [div_lt_iff₀ hl] at h2
  have hk : 0 < k p := by
    by_contra h0
    have : k p = 0 := by omega
    rw [this, Nat.cast_zero, log_zero] at h1
    nlinarith
  have hkR : (0:ℝ) < k p := by exact_mod_cast hk
  refine ⟨hk, ?_, ?_⟩
  · rw [rpow_def_of_pos hpR, ← exp_log hkR]; exact exp_le_exp.mpr (by linarith)
  · rw [rpow_def_of_pos hpR, ← exp_log hkR]; exact exp_le_exp.mpr (by linarith)

/-- `L / ln p → 1 - θ`. -/
theorem poly_L (h : Tendsto (fun p => log (k p : ℝ) / log p) atTop (𝓝 θ)) (h0 : 0 < θ) :
    Tendsto (fun p => parL p (k p) / log p) atTop (𝓝 (1 - θ)) := by
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [poly_bounds h (half_pos h0) (half_lt_self h0) (lt_add_one θ),
    log_natCast_tendsto.eventually_gt_atTop 0, eventually_ge_atTop 1] with p hb hl hp
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hkR : (0:ℝ) < k p := by exact_mod_cast hb.1
  unfold parL
  rw [log_div hpR.ne' hkR.ne', sub_div, div_self hl.ne']

/-- Polynomial sparsity satisfies the scaling of Theorem 1; in particular `ka → ∞`. -/
theorem poly_regime (h : Tendsto (fun p => log (k p : ℝ) / log p) atTop (𝓝 θ)) (h0 : 0 < θ) (h1 : θ < 1) :
    Regime k := by
  obtain ⟨t, ht, ht1⟩ := exists_between h1
  have hb := poly_bounds h (half_pos h0) (half_lt_self h0) ht
  have hsmall : Tendsto (fun p => (k p : ℝ) / p) atTop (𝓝 0) := by
    have hz : Tendsto (fun p : ℕ => (p:ℝ)^(-(1-t))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun p => by positivity) ?_ hz
    filter_upwards [hb, eventually_ge_atTop 1] with p hb hp
    have hpR : (0:ℝ) < p := by exact_mod_cast hp
    rw [div_le_iff₀ hpR]
    calc _ ≤ (p:ℝ)^t := hb.2.2
      _ = (p:ℝ)^(-(1-t)) * (p:ℝ)^(1:ℝ) := by rw [← rpow_add hpR]; congr 1; ring
      _ = _ := by rw [rpow_one]
  have hL := parL_tendsto hsmall (hb.mono fun p hp => hp.1)
  refine ⟨hsmall, ?_⟩
  have hlow : Tendsto (fun p : ℕ => (p:ℝ)^(θ/2) / log p) atTop atTop := by
    have h2 : Tendsto (fun x : ℝ => log x / x^(θ/2)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (half_pos h0)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => log x / x^(θ/2)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨h2, ?_⟩
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (log_pos hx) (rpow_pos_of_pos (by linarith) _)
    refine (h3.inv_tendsto_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).congr fun p => ?_
    simp
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [hb, hL.eventually_ge_atTop (exp 1), eventually_ge_atTop 1,
    log_natCast_tendsto.eventually_gt_atTop 0] with p hb hLp hp hlp
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hkR : (1:ℝ) ≤ k p := by exact_mod_cast hb.1
  have hL0 : 0 < parL p (k p) := (exp_pos 1).trans_le hLp
  have hl1 : 1 ≤ parEll p (k p) := (le_log_iff_exp_le hL0).mpr hLp
  have hLlog : parL p (k p) ≤ log p := by
    unfold parL
    refine log_le_log (by positivity) (div_le_self hpR.le hkR)
  have hlL : parEll p (k p) ≤ log p := (log_le_sub_one_of_pos hL0).trans (by linarith)
  have ha : 1/log (p:ℝ) ≤ parA p (k p) := by
    unfold parA
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : parL p (k p) * parEll p (k p) ≤ log p * log p := by gcongr
    nlinarith
  calc (p:ℝ)^(θ/2) / log p = (p:ℝ)^(θ/2) * (1/log p) := by ring
    _ ≤ _ := mul_le_mul hb.2.1 ha (by positivity) (by positivity)

/-- `n = (1-θ+o(1)) 2 k ln p` at the sample size of Theorem 1. -/
theorem poly_sampleSize (h : Tendsto (fun p => log (k p : ℝ) / log p) atTop (𝓝 θ)) (h0 : 0 < θ)
    (h1 : θ < 1) (c : ℝ) :
    Tendsto (fun p => (sampleSize c p (k p) : ℝ) / (2 * k p * log p)) atTop (𝓝 (1 - θ)) := by
  have hR := poly_regime h h0 h1
  have h2 := ((sampleSize_ratio hR.L_top hR.k_pos c).mul (poly_L h h0)).div_const 2
  have e : 2 * (1 - θ) / 2 = 1 - θ := by ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [hR.L_top.eventually_gt_atTop 0, hR.k_pos, log_natCast_tendsto.eventually_gt_atTop 0]
    with p hL hk hl
  have hkR : (0:ℝ) < k p := by exact_mod_cast hk
  field_simp

/-- The polynomial-sparsity corollary: for `k = p^{θ+o(1)}` with `θ ∈ (0,1)`, `ka → ∞` and
`L = (1-θ+o(1)) ln p`, Algorithm 1 recovers `β` with probability `1-o(1)` for each `c < c_*`, and the sample
size is `(1-θ+o(1)) 2k ln p`. -/
theorem polynomial_sparsity (h : Tendsto (fun p => log (k p : ℝ) / log p) atTop (𝓝 θ)) (h0 : 0 < θ)
    (h1 : θ < 1) {α : ℝ} (hα : 0 < α) {c : ℝ} (hc : c < criticalConstant) :
    Tendsto (fun p => (k p : ℝ) * parA p (k p)) atTop atTop ∧
    Tendsto (fun p => parL p (k p) / log p) atTop (𝓝 (1 - θ)) ∧
    Tendsto (fun p => (sampleSize c p (k p) : ℝ) / (2 * k p * log p)) atTop (𝓝 (1 - θ)) ∧
    Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => {ω | algorithmOne (k p) ω.1 (observation S ω) = regressionIndicator S}) :=
  ⟨(poly_regime h h0 h1).large, poly_L h h0, poly_sampleSize h h0 h1 c,
    achievability (poly_regime h h0 h1) hα hc⟩

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
