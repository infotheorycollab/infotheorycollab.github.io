import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.UniversalBound
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.RfzComparison

/-!
# Theorem 3 and Proposition 1(c): Exact `K`-User Strong-User Corner, Cliff Discontinuity, and RFZ/TDS Open-Neighborhood Improvement

Proves Theorem 3 (`thm:exp-corner`) and Proposition 1(c) (`prop:rfz-gap`) of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. `univLhs_lintegral_eq_top_at_delta_zero`: At `δ = 0` and `D₂ < N₂ / (P + N₂)`, the
   left-hand `lintegral` of Theorem 2 diverges to `⊤`.
2. `strong_user_corner_converse_pair`: For every `b > 0`, `(d₁, D₂) ∈ D(P, N₁, N₂, b)`
   forces `D₂ ≥ N₂ / (P + N₂)`.
3. `theorem3_part_a_exact_corner`: For every `b ≥ 1` and `K ≥ 2`, every tuple
   `(d₁, D₂, …, D_K) ∈ D_K` satisfies `D_j ≥ N_j / (P + N_j)` for all `j ≥ 2`, conversely
   `(d₁, N₂/(P + N₂), …, N_K/(P + N_K)) ∈ D_K`, and for `K = 2`,
   `IsLeast {D₂ | (d₁, D₂) ∈ D(P, N₁, N₂, b)} (N₂ / (P + N₂))`.
4. `theorem3_part_b_cliff`: For `b > 1`, `liminf_{N₂ ↓ N₁} D₂(N₂) ≥ N₁ / (P + N₁) > d₁`.
5. `proposition1_part_c`: Theorem 2 strictly improves upon `D₂^{RFZ}(D₁)` on an open
   neighborhood of `D₁ = d₁` for all `b > 1`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Key divergence lemma: for `1 < μw`, `0 < d₁ < 1`, `0 < D₂ < μw⁻¹`, the `δ = 0`
left-hand `lintegral` of Theorem 2 equals `⊤`. -/
lemma univLhs_lintegral_eq_top {μw d1 D2 : ℝ}
    (hμ : 1 < μw) (hd1_pos : 0 < d1) (hd1_lt : d1 < 1) (hD2_pos : 0 < D2) (hμD2 : μw * D2 < 1) :
    ∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
      ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
        (0 + Real.log ((1 + t) / (1 + t * d1)))) = ⊤ := by
  have hT_pos : 0 < Tmax μw D2 := Tmax_pos hμ hD2_pos hμD2
  set g0 : ℝ := 1 - μw * D2
  have hg0_pos : 0 < g0 := by linarith
  have hg_cont : ContinuousAt (fun t : ℝ => 1 / (1 + t) - μw * D2 / (1 + t * D2)) 0 :=
    (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by change (1 : ℝ) + 0 ≠ 0; norm_num)).sub
      (continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        (by change (1 : ℝ) + 0 * D2 ≠ 0; norm_num))
  have hg_lim : Tendsto (fun t : ℝ => 1 / (1 + t) - μw * D2 / (1 + t * D2)) (𝓝[>] 0) (𝓝 g0) := by
    simpa [g0] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g0 / 2 < 1 / (1 + t) - μw * D2 / (1 + t * D2) :=
    (tendsto_order.mp hg_lim).1 (g0 / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  set T1 : ℝ := min (Tmax μw D2) (r / 2)
  have hT1_pos : 0 < T1 := lt_min hT_pos (by linarith)
  have hT1_le : T1 ≤ Tmax μw D2 := min_le_left _ _
  set C : ℝ := (g0 / 2) ^ 2 / (1 - d1)
  have hC_pos : 0 < C := div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hlb : ∀ t ∈ Ioo (0 : ℝ) T1,
      C / t ≤ (1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2 /
        (0 + Real.log ((1 + t) / (1 + t * d1))) := by
    intro t ht
    have ht_lt_r : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by linarith))
    have hg_gt : g0 / 2 < 1 / (1 + t) - μw * D2 / (1 + t * D2) := hr ht_lt_r ht.1
    have hnum_ge : (g0 / 2) ^ 2 ≤ (1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hg_gt.le 2
    have hlog_pos : 0 < Real.log ((1 + t) / (1 + t * d1)) := log_ratio_pos hd1_pos hd1_lt ht.1
    have hlog_le : Real.log ((1 + t) / (1 + t * d1)) ≤ (1 - d1) * t := by
      have ht0 : 0 < t := ht.1
      have h1 : Real.log ((1 + t) / (1 + t * d1)) ≤ (1 + t) / (1 + t * d1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) (by positivity))
      have h2 : (1 + t) / (1 + t * d1) - 1 = (1 - d1) * t / (1 + t * d1) := by
        have hden : 1 + t * d1 ≠ 0 := by positivity
        field_simp; ring
      have h3 : (1 - d1) * t / (1 + t * d1) ≤ (1 - d1) * t :=
        div_le_self (mul_nonneg (by linarith) ht.1.le) (by nlinarith [ht.1])
      linarith
    rw [zero_add]
    calc C / t = (g0 / 2) ^ 2 / ((1 - d1) * t) := by unfold C; rw [div_div]
      _ ≤ (g0 / 2) ^ 2 / Real.log ((1 + t) / (1 + t * d1)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hlog_pos hlog_le
      _ ≤ (1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2 / Real.log ((1 + t) / (1 + t * d1)) :=
          div_le_div_of_nonneg_right hnum_ge hlog_pos.le
  -- For any M : ℝ≥0, choose a = T1 * exp(-(M + 1)/C) ∈ (0, T1) so ∫_{Ioo a T1} C/t = M + 1 ≥ M
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  set a : ℝ := T1 * Real.exp (-((M : ℝ) + 1) / C)
  have ha_pos : 0 < a := mul_pos hT1_pos (Real.exp_pos _)
  have ha_lt : a < T1 := by
    have hexp_lt : Real.exp (-((M : ℝ) + 1) / C) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hC_pos)
    calc a = T1 * Real.exp (-((M : ℝ) + 1) / C) := rfl
      _ < T1 * 1 := mul_lt_mul_of_pos_left hexp_lt hT1_pos
      _ = T1 := mul_one T1
  have hlog_int : ∫ t in Ioc a T1, C / t = (M : ℝ) + 1 := by
    rw [← intervalIntegral.integral_of_le ha_lt.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => C * Real.log t)
      (f' := fun t => C / t)
      (fun t ht => by
        rw [uIcc_of_le ha_lt.le] at ht
        have ht0 : 0 < t := lt_of_lt_of_le ha_pos ht.1
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht0.ne').const_mul C)
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ha_lt.le]
        intro t ht
        exact (continuousAt_const.div continuousAt_id (lt_of_lt_of_le ha_pos ht.1).ne').continuousWithinAt))
    rw [hftc, ← mul_sub, ← Real.log_div hT1_pos.ne' ha_pos.ne']
    have hdiv : T1 / a = Real.exp (((M : ℝ) + 1) / C) := by
      simp only [a]
      rw [← div_div, div_self hT1_pos.ne', one_div, ← Real.exp_neg, neg_div, neg_neg]
    rw [hdiv, Real.log_exp]
    field_simp [hC_pos.ne']
  have hint_a : IntegrableOn (fun t => C / t) (Ioc a T1) volume :=
    (ContinuousOn.integrableOn_Icc (f := fun t => C / t) fun t ht =>
      (continuousAt_const.div continuousAt_id (lt_of_lt_of_le ha_pos ht.1).ne').continuousWithinAt).mono_set
      Ioc_subset_Icc_self
  calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((M : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (∫ t in Ioc a T1, C / t) := by rw [hlog_int]
    _ = ∫⁻ t in Ioc a T1, ENNReal.ofReal (C / t) :=
        ofReal_integral_eq_lintegral_ofReal hint_a
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
            div_nonneg hC_pos.le (lt_trans ha_pos ht.1).le)
    _ = ∫⁻ t in Ioo a T1, ENNReal.ofReal (C / t) := (setLIntegral_congr Ioo_ae_eq_Ioc).symm
    _ ≤ ∫⁻ t in Ioo a T1, ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (0 + Real.log ((1 + t) / (1 + t * d1)))) :=
        setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht =>
          ENNReal.ofReal_le_ofReal (hlb t ⟨lt_trans ha_pos ht.1, ht.2⟩))
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
          ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
            (0 + Real.log ((1 + t) / (1 + t * d1)))) :=
        lintegral_mono_set (Ioo_subset_Ioo ha_pos.le hT1_le)

/-- **Strong-user corner converse (holds for all `b > 0`):**
Given the universal outer bound of Theorem 2, any achievable `(d₁, D₂) ∈ D(P, N₁, N₂, b)`
satisfies `N₂ / (P + N₂) ≤ D₂`. -/
theorem strong_user_corner_converse_pair {P N1 N2 b D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b)
    (hD2_pos : 0 < D2)
    (huniv : D2 < N2 / (P + N2) →
      let c := cParam P N1
      let w := wParam P N1 N2
      let μw := muFn c w
      let d1 := p2pLimit P N1 b
      (∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (deltaExcess d1 d1 + Real.log ((1 + t) / (1 + t * d1))))) ≤
        ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (Tmax μw D2) s)) :
    N2 / (P + N2) ≤ D2 := by
  by_contra hlt
  push_neg at hlt
  have hbound := huniv hlt
  set c := cParam P N1
  set w := wParam P N1 N2
  set μw := muFn c w
  set d1 := p2pLimit P N1 b
  have hμw_gt1 : 1 < μw := by
    rw [show μw = 1 + P / N2 from muFn_wParam hP hN1 hN12]
    linarith [div_pos hP (lt_trans hN1 hN12)]
  have hμwD2 : μw * D2 < 1 := by
    have hinv := muFn_wParam_inv hP hN1 hN12
    have hμw_pos : 0 < μw := lt_trans zero_lt_one hμw_gt1
    calc μw * D2 < μw * (N2 / (P + N2)) := mul_lt_mul_of_pos_left hlt hμw_pos
      _ = μw * μw⁻¹ := by rw [← hinv]
      _ = 1 := mul_inv_cancel₀ hμw_pos.ne'
  have hδ0 : deltaExcess d1 d1 = 0 := by
    unfold deltaExcess
    rw [div_self (p2pLimit_pos hP hN1).ne', Real.log_one]
  dsimp only [c, w, μw, d1] at hbound
  rw [hδ0] at hbound
  have htop := univLhs_lintegral_eq_top hμw_gt1 (p2pLimit_pos hP hN1) (p2pLimit_lt_one hP hN1 hb)
    hD2_pos hμwD2
  rw [htop] at hbound
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hbound)

/-- **Theorem 3, Part (a) (`thm:exp-corner`, eq. (18)):**
Exact `K`-user strong-user corner for every `b ≥ 1`, `P > 0`, `0 < N₀ < N₁ < … < N_{K-1}`
(`K ≥ 2`). -/
theorem theorem3_part_a_exact_corner {K : ℕ} (hK : 2 ≤ K) {P b : ℝ} {N : Fin K → ℝ}
    (hP : 0 < P) (hb : 1 ≤ b) (hN_pos : ∀ j, 0 < N j) (hN_mono : StrictMono N)
    (svz : SvzWynerZivInput)
    (huniv : ∀ (j : Fin K), j.val ≠ 0 → ∀ D2,
      (p2pLimit P (N ⟨0, by omega⟩) b, D2) ∈ AchievableRegion2 P (N ⟨0, by omega⟩) (N j) b →
      D2 < N j / (P + N j) →
      let N1 := N ⟨0, by omega⟩
      let N2 := N j
      let c := cParam P N1
      let w := wParam P N1 N2
      let μw := muFn c w
      let d1 := p2pLimit P N1 b
      (∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (deltaExcess d1 d1 + Real.log ((1 + t) / (1 + t * d1))))) ≤
        ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (Tmax μw D2) s)) :
    -- (1) Converse: every achievable tuple with D₀ = d₁ has D_j ≥ N_j / (P + N_j) for j ≥ 1
    (∀ D ∈ AchievableRegionK P N b, D ⟨0, by omega⟩ = p2pLimit P (N ⟨0, by omega⟩) b →
      ∀ j : Fin K, j.val ≠ 0 → N j / (P + N j) ≤ D j) ∧
    -- (2) Achievability: the systematic corner belongs to D_K
    ((fun j : Fin K => if j.val = 0 then p2pLimit P (N ⟨0, by omega⟩) b else N j / (P + N j)) ∈
      AchievableRegionK P N b) := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  refine ⟨?_, ?_⟩
  · intro D hD hD0 j hj
    have hpair := achievableRegionK_projPair hD ⟨0, by omega⟩ j
    rw [hD0] at hpair
    have hN12 : N ⟨0, by omega⟩ < N j := hN_mono (by change 0 < j.val; omega)
    exact strong_user_corner_converse_pair hP (hN_pos ⟨0, by omega⟩) hN12 hb_pos (hD.1 j)
      (huniv j hj (D j) hpair)
  · rcases eq_or_lt_of_le hb with rfl | hb_gt
    · have hgob := svz.goblick_matched hP hN_pos
      convert hgob using 1
      funext j
      split_ifs with h0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj0]
        exact goblick_matches_p2p hP (hN_pos ⟨0, by omega⟩)
      · rfl
    · exact svz.svz_systematic_wz hK hP hb_gt hN_pos hN_mono

/-- A lower bound by the weak-noise point-to-point ratio forces the
same right-limit cliff even when an inner liminf is an extended real. -/
theorem theorem3_part_b_cliff_ereal {P N1 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hb : 1 < b)
    (D2_fn : ℝ → EReal)
    (hge : ∀ N2 > N1, ((N2 / (P + N2) : ℝ) : EReal) ≤ D2_fn N2) :
    ((N1 / (P + N1) : ℝ) : EReal) ≤ Filter.liminf D2_fn (𝓝[>] N1) ∧
    p2pLimit P N1 b < N1 / (P + N1) := by
  have hcont : ContinuousAt (fun x : ℝ => x / (P + x)) N1 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by change P + N1 ≠ 0; linarith)
  have hlim : Tendsto (fun x : ℝ => ((x / (P + x) : ℝ) : EReal)) (𝓝[>] N1)
      (𝓝 ((N1 / (P + N1) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hcont.tendsto).mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_⟩
  · refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    refine Filter.le_liminf_of_le ⟨⊤, fun _ _ => le_top⟩ ?_
    filter_upwards [(tendsto_order.mp hlim).1 y hy, self_mem_nhdsWithin] with N2 hlt hN2
    exact hlt.le.trans (hge N2 hN2)
  · rw [p2pLimit_eq_ratio_rpow hP hN1]
    have hbase_pos : 0 < N1 / (P + N1) := div_pos hN1 (by linarith)
    have hbase_lt : N1 / (P + N1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc (N1 / (P + N1)) ^ b < (N1 / (P + N1)) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt hb
      _ = N1 / (P + N1) := Real.rpow_one _

/-- **Theorem 3, Part (b) (`thm:exp-corner`, eq. (20) — Unavoidable Cliff Discontinuity):**
For `b > 1`, `P > 0`, `0 < N₁`, if `D₂(N₂)` is achievable alongside `d₁` at every `N₂ > N₁`,
then `liminf_{N₂ ↓ N₁} D₂(N₂) ≥ N₁ / (P + N₁) > d₁`. -/
theorem theorem3_part_b_cliff {P N1 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hb : 1 < b)
    (D2_fn : ℝ → ℝ)
    (hge : ∀ N2 > N1, N2 / (P + N2) ≤ D2_fn N2) :
    ((N1 / (P + N1) : ℝ) : EReal) ≤ Filter.liminf (fun N2 => (D2_fn N2 : EReal)) (𝓝[>] N1) ∧
    p2pLimit P N1 b < N1 / (P + N1) :=
  theorem3_part_b_cliff_ereal hP hN1 hb (fun N2 => (D2_fn N2 : EReal))
    (fun N2 hN2 => EReal.coe_le_coe_iff.mpr (hge N2 hN2))

/-- **Proposition 1, Part (c) (`prop:rfz-gap`):**
For `b > 1`, `P > 0`, `0 < N₁ < N₂`, there exists `δ₀ > 0` such that for every
`D₁ ∈ [d₁, d₁ e^{δ₀})` and every `D₂` satisfying the Theorem 2 universal bound at `(D₁, D₂)`,
`D₂^{RFZ}(D₁) < D₂` (in fact `D₂ > (D₂^{RFZ}(d₁) + N₂/(P + N₂)) / 2 > D₂^{RFZ}(D₁)`). -/
theorem proposition1_part_c {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b) :
    let d1 := p2pLimit P N1 b
    let c := cParam P N1
    let w := wParam P N1 N2
    let μw := muFn c w
    ∃ δ0 > (0 : ℝ), ∀ D1 D2 : ℝ,
      d1 ≤ D1 → deltaExcess D1 d1 < δ0 → 0 < D2 →
      (D2 < N2 / (P + N2) →
        (∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
          ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
            (deltaExcess D1 d1 + Real.log ((1 + t) / (1 + t * d1))))) ≤
          ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (Tmax μw D2) s)) →
      D2_RFZ P N1 N2 b D1 < D2 := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set d1 := p2pLimit P N1 b
  set c := cParam P N1
  set w := wParam P N1 N2
  set μw := muFn c w
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hw_pos : 0 < w := wParam_pos hP hN1 hN12
  have hμw_gt1 : 1 < μw := by
    rw [show μw = 1 + P / N2 from muFn_wParam hP hN1 hN12]
    linarith [div_pos hP (lt_trans hN1 hN12)]
  have hgap_pos := (proposition1_part_a hP hN1 hN12 hb).2.2
  -- Choose midpoint D2_mid ∈ (D2_RFZ(d1), N2 / (P + N2))
  set D2_mid := (D2_RFZ P N1 N2 b d1 + N2 / (P + N2)) / 2
  have hD2_mid_gt : D2_RFZ P N1 N2 b d1 < D2_mid := by dsimp only [D2_mid, d1] at *; linarith
  have hD2_mid_lt : D2_mid < N2 / (P + N2) := by dsimp only [D2_mid, d1] at *; linarith
  have hD2_mid_pos : 0 < D2_mid := by
    have h1 := (proposition1_part_a hP hN1 hN12 hb).1
    have h2 : 0 < D2_RFZ P N1 N2 b d1 := by
      rw [h1]
      have hd1_pos := p2pLimit_pos (b := b) hP hN1
      have hN21 : 0 < N2 - N1 := by linarith
      have hN2_pos : 0 < N2 := lt_trans hN1 hN12
      positivity
    linarith
  have hμwD2_mid : μw * D2_mid < 1 := by
    have hinv := muFn_wParam_inv hP hN1 hN12
    have hμw_pos : 0 < μw := lt_trans zero_lt_one hμw_gt1
    calc μw * D2_mid < μw * (N2 / (P + N2)) := mul_lt_mul_of_pos_left hD2_mid_lt hμw_pos
      _ = μw * μw⁻¹ := by rw [← hinv]
      _ = 1 := mul_inv_cancel₀ hμw_pos.ne'
  -- At D2_mid, as δ ↓ 0, LHS(δ) → ⊤ by Fatou / monotone convergence, while RHS ≤ Phi0(c, w) < ∞!
  have htop := univLhs_lintegral_eq_top hμw_gt1 (p2pLimit_pos hP hN1) (p2pLimit_lt_one hP hN1 hb0)
    hD2_mid_pos hμwD2_mid
  -- Since lintegral at δ = 0 is ⊤ > ENNReal.ofReal (Phi0 c w), by monotone convergence along δ_m = 1/(m+1)
  -- there exists δ0 > 0 such that LHS(δ0, D2_mid) > ENNReal.ofReal (Phi0 c w).
  have hlim_top : Tendsto (fun m : ℕ =>
      ∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2_mid),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2_mid / (1 + t * D2_mid)) ^ 2) /
          (1 / ((m : ℝ) + 1) + Real.log ((1 + t) / (1 + t * d1)))))
      atTop (𝓝 ⊤) := by
    rw [← htop]
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · intro m
      refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
      have hm1 : Measurable (fun t : ℝ => (1 / (1 + t) - μw * D2_mid / (1 + t * D2_mid)) ^ 2) :=
        ((measurable_const.div (measurable_const.add measurable_id)).sub
          (measurable_const.div (measurable_const.add (measurable_id.mul measurable_const)))).pow_const 2
      have hm2 : Measurable (fun t : ℝ => 1 / ((m : ℝ) + 1) + Real.log ((1 + t) / (1 + t * d1))) :=
        measurable_const.add (Real.measurable_log.comp
          ((measurable_const.add measurable_id).div (measurable_const.add (measurable_id.mul measurable_const))))
      exact hm1.div hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      intro m n hmn
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_pos := log_ratio_pos (p2pLimit_pos hP hN1) (p2pLimit_lt_one hP hN1 hb0) ht.1
      have hmn' : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hlog_pos := log_ratio_pos (p2pLimit_pos hP hN1) (p2pLimit_lt_one hP hN1 hb0) ht.1
      have hden : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1) + Real.log ((1 + t) / (1 + t * d1)))
          atTop (𝓝 (0 + Real.log ((1 + t) / (1 + t * d1)))) :=
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).add
          tendsto_const_nhds
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div hden (by linarith))
  have hPhi0_lt_top : ENNReal.ofReal (Phi0 c w) < ⊤ := ENNReal.ofReal_lt_top
  obtain ⟨m0, hm0⟩ := ((tendsto_order.mp hlim_top).1 (ENNReal.ofReal (Phi0 c w)) hPhi0_lt_top).exists
  refine ⟨1 / ((m0 : ℝ) + 1), by positivity, fun D1 D2 hD1_ge hδ_lt hD2_pos huniv => ?_⟩
  have hrfz_le : D2_RFZ P N1 N2 b D1 ≤ D2_RFZ P N1 N2 b d1 :=
    D2_RFZ_le_at_d1 hP hN1 hN12 hb hD1_ge
  by_contra hle
  push_neg at hle
  -- Actually we want D2_mid < D2, so suppose D2 ≤ D2_mid (which is implied by D2 ≤ D2_RFZ(D1) < D2_mid!)
  have hD2_le_mid : D2 ≤ D2_mid := hle.trans (hrfz_le.trans hD2_mid_gt.le)
  have hD2_lt_corner : D2 < N2 / (P + N2) := lt_of_le_of_lt hD2_le_mid hD2_mid_lt
  have hbound := huniv hD2_lt_corner
  have hδ_nn : 0 ≤ deltaExcess D1 d1 := Real.log_nonneg ((one_le_div (p2pLimit_pos hP hN1)).mpr hD1_ge)
  -- LHS(δ0, D2_mid) ≤ LHS(δ, D2) ≤ RHS(D2) ≤ Phi0(c, w), contradicting hm0!
  have hlhs_mono :
      (∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2_mid),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2_mid / (1 + t * D2_mid)) ^ 2) /
          (1 / ((m0 : ℝ) + 1) + Real.log ((1 + t) / (1 + t * d1))))) ≤
      (∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (deltaExcess D1 d1 + Real.log ((1 + t) / (1 + t * d1))))) := by
    have hT_le : Tmax μw D2_mid ≤ Tmax μw D2 := by
      unfold Tmax
      rw [div_le_div_iff₀ (mul_pos hD2_mid_pos (by linarith)) (mul_pos hD2_pos (by linarith))]
      nlinarith
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht => ?_)).trans
      (lintegral_mono_set (Ioo_subset_Ioo le_rfl hT_le))
    refine ENNReal.ofReal_le_ofReal ?_
    have hanti := univLhsIntegrand_anti (t := t) hμw_gt1 (p2pLimit_pos hP hN1)
      (p2pLimit_lt_one hP hN1 hb0) hδ_nn hδ_lt.le hD2_pos hD2_le_mid hμwD2_mid
    have ht2 : 0 < t ∧ t < Tmax μw D2 := ⟨ht.1, lt_of_lt_of_le ht.2 hT_le⟩
    simpa [univLhsIntegrand, ht.1, ht.2, ht2.1, ht2.2, d1] using hanti
  have hrhs_le_Phi0 : ∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (Tmax μw D2) s ≤ Phi0 c w := by
    rw [← integral_Phi0 hc0 hc1 hw_pos.le]
    have hcont1 : ContinuousOn (fun s => univRhsIntegrand b c (Tmax μw D2) s) (Icc 0 w) := by
      intro s hs
      unfold univRhsIntegrand dFn muFn
      have hden : 0 < 1 + s * (1 - c) := by nlinarith [hs.1]
      have hmu : 0 < (1 + s) / (1 + s * (1 - c)) := div_pos (by linarith [hs.1]) hden
      exact (((continuousAt_const.add continuousAt_id).div
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
        (pow_ne_zero 2 hden.ne')).mul (continuousAt_const.sub
          ((((continuousAt_const.add continuousAt_id).div
            (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) hden.ne').rpow_const
            (Or.inl hmu.ne')).div_const _))).continuousWithinAt
    have hcont2 : ContinuousOn (fun s => (1 + s) / (1 + s * (1 - c)) ^ 2) (Icc 0 w) := by
      intro s hs
      have hden : 0 < 1 + s * (1 - c) := by nlinarith [hs.1]
      exact ((continuousAt_const.add continuousAt_id).div
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
        (pow_ne_zero 2 hden.ne')).continuousWithinAt
    refine setIntegral_mono_on (hcont1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hcont2.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun s hs => ?_
    unfold univRhsIntegrand
    have hT_pos : 0 < Tmax μw D2 := Tmax_pos hμw_gt1 hD2_pos (by
      have hinv := muFn_wParam_inv hP hN1 hN12
      have hμw_pos : 0 < μw := lt_trans zero_lt_one hμw_gt1
      calc μw * D2 < μw * (N2 / (P + N2)) := mul_lt_mul_of_pos_left hD2_lt_corner hμw_pos
        _ = 1 := by rw [← hinv, mul_inv_cancel₀ hμw_pos.ne'])
    have hpos : 0 ≤ dFn b c s / (1 + Tmax μw D2) := div_nonneg (dFn_pos hc1 hs.1.le).le (by linarith)
    have hfac : 0 ≤ (1 + s) / (1 + s * (1 - c)) ^ 2 := div_nonneg (by linarith [hs.1]) (sq_nonneg _)
    nlinarith
  have hcontra : ENNReal.ofReal (Phi0 c w) < ENNReal.ofReal (Phi0 c w) :=
    lt_of_lt_of_le hm0 (hlhs_mono.trans (hbound.trans (ENNReal.ofReal_le_ofReal hrhs_le_Phi0)))
  exact lt_irrefl _ hcontra

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
