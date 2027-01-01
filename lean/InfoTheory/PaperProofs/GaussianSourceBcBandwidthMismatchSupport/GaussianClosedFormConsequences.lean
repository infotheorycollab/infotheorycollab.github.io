import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianClosedFormOperational

/-! The exact rational benchmark and operational high-SNR penalty. -/

noncomputable section

open Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- At zero excess, sending the averaging parameter to zero gives the
closed-form inequality used for both consequences of Corollary 1(a). -/
theorem corollary1_closed_form_zero_excess_limit {P N1 N2 b D2 r : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b) (hb₁ : b < 1)
    (hAch : (p2pLimit P N1 b, D2) ∈ AchievableRegion2 P N1 N2 b)
    (hr : 0 ≤ r) (hrw : r < wParam P N1 N2) :
    let w := wParam P N1 N2
    let c := cParam P N1
    let d1 := p2pLimit P N1 b
    let d2 := p2pLimit P N2 b
    (1 + r) * (dFn b c r - D2) ≤ (w - r) * (b * (xPlus b D2 d2 - d1)) := by
  intro w c d1 d2
  let u (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hu (j : ℕ) : 0 < u j := by dsimp [u]; positivity
  have hU : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hN2 := hN1.trans hN12
  have hd1 : 0 < d1 := p2pLimit_pos hP hN1
  have hd2 : 0 < d2 := p2pLimit_pos hP hN2
  have hD₂ : d2 ≤ D2 := by
    simpa [d2, noisePair, distPair] using
      achievableRegionK_distortion_ge_p2pLimit hP hAch 1 (by simpa [noisePair] using hN2)
  have hDen : Tendsto (fun j => 1 + u j) atTop (𝓝 1) := by
    simpa only [add_zero] using hU.const_add (1 : ℝ)
  have hf (d : ℝ) : Tendsto (fun j => d / (1 + u j)) atTop (𝓝 d) := by
    have hDiv : ContinuousAt (fun z : ℝ => d / z) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    have hComp : Tendsto (fun j => d / (1 + u j)) atTop (𝓝 (d / 1)) :=
      hDiv.tendsto.comp hDen
    simpa only [div_one] using hComp
  have h1u (j : ℕ) : 0 < 1 + u j := add_pos zero_lt_one (hu j)
  have h1u_le (j : ℕ) : 1 ≤ 1 + u j := le_add_of_nonneg_right (hu j).le
  have hF₁ (j : ℕ) : (b, d1, d1 / (1 + u j)) ∈ varianceExtremaDomain :=
    ⟨hb, hb₁, div_pos hd1 (h1u j), div_le_self hd1.le (h1u_le j)⟩
  have hF₂ (j : ℕ) : (b, D2, d2 / (1 + u j)) ∈ varianceExtremaDomain :=
    ⟨hb, hb₁, div_pos hd2 (h1u j),
      (div_le_self hd2.le (h1u_le j)).trans hD₂⟩
  have hV₁ := (xMinus_continuousOn_varianceExtremaDomain (b, d1, d1) ⟨hb, hb₁, hd1, le_rfl⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hf d1)),
        Eventually.of_forall hF₁⟩)
  have hV₂ := (xPlus_continuousOn_varianceExtremaDomain (b, D2, d2) ⟨hb, hb₁, hd2, hD₂⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hf d2)),
        Eventually.of_forall hF₂⟩)
  have hK : Tendsto (fun j => closedFormKu b d1 D2 d1 d2 (u j))
      atTop (𝓝 (b * (xPlus b D2 d2 - d1))) := by
    simpa only [closedFormKu, Function.comp_apply, xMinus_self hb hb₁ hd1] using
      (hV₂.sub hV₁).const_mul b
  refine le_of_tendsto_of_tendsto
    (((hf (dFn b c r)).sub tendsto_const_nhds).const_mul (1 + r)) (hK.const_mul (w - r))
    (Eventually.of_forall fun j => ?_)
  have h := corollary1_closed_form_actual hP hN1 hN12 hb hb₁ hAch hr hrw (hu j)
  have hZero : deltaExcess (p2pLimit P N1 b) (p2pLimit P N1 b) = 0 := by
    unfold deltaExcess
    rw [div_self hd1.ne', Real.log_one]
  simpa only [hZero, closedFormRadical, ↓reduceIte, add_zero] using h

/-- The printed rational instance is an actual exclusion from the Gaussian
achievable region. -/
theorem corollary1_rational_witness_actual {D2 : ℝ}
    (hAch : ((1 / 2 : ℝ), D2) ∈ AchievableRegion2 3 1 (16 / 3) (1 / 2)) :
    (161 / 200 : ℝ) < D2 := by
  obtain ⟨h1, h2, hw⟩ := benchmark_params_exact
  have hAch' : (p2pLimit 3 1 (1 / 2), D2) ∈ AchievableRegion2 3 1 (16 / 3) (1 / 2) := by
    rwa [h1]
  have hD₂ : (4 / 5 : ℝ) ≤ D2 := by
    have h := achievableRegionK_distortion_ge_p2pLimit (by norm_num : (0 : ℝ) < 3)
      hAch 1 (by norm_num [noisePair])
    have h' : p2pLimit 3 (16 / 3) (1 / 2) ≤ D2 := by simpa [distPair, noisePair] using h
    exact h2 ▸ h'
  refine corollary1_rational_witness hD₂ ?_
  have h := corollary1_closed_form_zero_excess_limit (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 16 / 3)
    (by norm_num) (by norm_num) hAch' (r := 0) le_rfl (by rw [hw]; norm_num)
  simpa only [h1, h2, hw, dFn_zero, add_zero, one_mul, sub_zero] using h

/-- Corollary 1(b) for all achievable families on the actual optimal
strong-receiver slice. The constant depends only on bandwidth and noise ratio. -/
theorem corollary1_high_snr_penalty_actual {b N1 κ : ℝ}
    (hb : 0 < b) (hb₁ : b < 1) (hN1 : 0 < N1) (hκ : 1 < κ) (D2 : ℝ → ℝ)
    (hAch : ∀ P > 0, (p2pLimit P N1 b, D2 P) ∈ AchievableRegion2 P N1 (κ * N1) b) :
    1 < gammaConst b κ ∧
      ((gammaConst b κ : ℝ) : EReal) ≤
        liminf (fun P => ((D2 P / p2pLimit P (κ * N1) b : ℝ) : EReal)) atTop := by
  have hN12 : N1 < κ * N1 := by simpa only [one_mul] using mul_lt_mul_of_pos_right hκ hN1
  refine corollary1_high_snr_penalty hb hb₁ hN1 hκ D2 ?_ ?_
  · intro P hP
    simpa [noisePair, distPair] using
      achievableRegionK_distortion_ge_p2pLimit hP (hAch P hP) 1
        (by simpa [noisePair] using hN1.trans hN12)
  · intro P hP θ hθ
    have hw := wParam_pos hP hN1 hN12
    have h := corollary1_closed_form_zero_excess_limit hP hN1 hN12 hb hb₁ (hAch P hP)
      (mul_nonneg hθ.1.le hw.le) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hθ.2 hw)
    change _ ≤ (wParam P N1 (κ * N1) - θ * wParam P N1 (κ * N1)) * _ at h
    rw [show wParam P N1 (κ * N1) - θ * wParam P N1 (κ * N1) =
      (1 - θ) * wParam P N1 (κ * N1) by ring] at h
    exact h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
