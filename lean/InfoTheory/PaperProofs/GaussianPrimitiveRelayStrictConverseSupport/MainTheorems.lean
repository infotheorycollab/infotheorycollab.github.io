import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.SyntheticAndTrial

/-!
# Proposition 1, Theorem 1, and Theorem 2 (Bin-Check Reduction)

Proves:
- **Proposition 1 (`proposition_1`)**: Per-SNR test
  `Φ(m(t) + w, w) ≤ β(ε) + √(2 S12 (m(t) + w) (1 + m(t)/w) κ(t))`
  combining Lemmas 2, 3, 6(3), 7, and 8.
- **Theorem 1 (`theorem_1_strict_gap`, `theorem_1_capacity`)**:
  On the entire open non-DF regime `0 < S12 < Λ`, there exists `ε₀ > 0` such that no code-induced
  profile `(d, k, m, L, κ)` satisfying Lemmas 3–5 and Proposition 1 exists at `ε = ε₀`, whence
  `Capacity(S12, S13, C0) ≤ C_EGN - ε₀ / ln 2 < C_EGN`.
- **Theorem 2 analytic bin-check reduction (`theorem_2_bin_reduction`, `theorem_2_capacity`)**:
  Any finite bin partition `0 = t_0 < t_1 < ... < t_N` with certified `L_i^+` bounds, strict
  per-bin checks (eq. (9)), and strict total-deficit sum `> k_max(ε) - d_min(ε)` rules out
  `i(X; Y, J) ≥ b - ε` for every code, giving `Capacity(S12, S13, C0) ≤ C_EGN - ε / ln 2`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-! ### Proposition 1: Per-SNR test -/

/-- **Proposition 1 (Per-SNR test)**:
combining Lemma 2 (deficit monotonicity), Lemma 3 (information pinning), Lemma 6(3) (MMSE cost
bound), Lemma 7 (emulation norm bound), and Lemma 8 (trial decoder inequality) + data processing
gives, for every `t ≥ 0` and `w > 0` with `q = m_t + w`:
`Φ(q, w) ≤ β(ε) + √(2 S12 q (1 + m_t / w) κ_t)`. -/
theorem proposition_1 (p : RelayParams) {ε m_t w κ_t iXAB_J iXUhat_J iXU_J iXY_J iXZ_J nrm_U : ℝ}
    (hε : 0 ≤ ε) (hm : 0 ≤ m_t) (hw : 0 < w) (hκ : 0 ≤ κ_t)
    -- Data processing: i(X; A, B | J) ≥ i(X; Û | J)
    (hdp : iXUhat_J ≤ iXAB_J)
    -- Lemma 8 (trial decoder): i(X; Û | J) ≥ i(X; U | J) - √((m_t + w) S12) ‖Û - U‖
    (htrial : iXU_J - Real.sqrt ((m_t + w) * p.S12) * nrm_U ≤ iXUhat_J)
    -- Lemma 7 (emulation error): ‖Û - U‖ ≤ √(2 (1 + m_t / w) κ_t)
    (hemul : nrm_U ≤ Real.sqrt (2 * (1 + m_t / w) * κ_t))
    -- Lemma 2 (deficit monotonicity): i(X; U | J) ≥ ½ ln(1 + min(q S12, S13)) - ½ ln(1 + S13) + i(X; Y | J)
    (hdef : (1 / 2 : ℝ) * Real.log (1 + min ((m_t + w) * p.S12) p.S13) -
        (1 / 2 : ℝ) * Real.log (1 + p.S13) + iXY_J ≤ iXU_J)
    -- Lemma 3 (information pinning):
    (hpin_Y : (1 / 2 : ℝ) * Real.log (1 + p.S13) - ε - (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a) ≤ iXY_J)
    (hpin_Z : iXZ_J ≤ p.U0 + ε)
    -- Lemma 6(3) (information cost):
    (hcost : iXAB_J ≤ iXZ_J + (1 / 2 : ℝ) * Real.log (1 + w * p.S12 / (1 + p.S12))) :
    p.Phi (m_t + w) w ≤
      p.beta ε + Real.sqrt (2 * p.S12 * (m_t + w) * (1 + m_t / w) * κ_t) := by
  have hq : 0 < m_t + w := by linarith
  have h12 : 0 < p.S12 := p.h12
  have hprod : Real.sqrt ((m_t + w) * p.S12) * nrm_U ≤
      Real.sqrt (2 * p.S12 * (m_t + w) * (1 + m_t / w) * κ_t) := by
    have h1 := mul_le_mul_of_nonneg_left hemul (Real.sqrt_nonneg ((m_t + w) * p.S12))
    refine le_trans h1 ?_
    rw [← Real.sqrt_mul (by positivity)]
    apply le_of_eq
    congr 1
    ring
  unfold RelayParams.Phi RelayParams.beta
  linarith

/-! ### Code-induced stability profile -/

/-- The code-induced functions `(d, k, m, L, κ)` obtained by applying Lemmas 3, 4, 5, and
Proposition 1 to a code satisfying `i(X; Y, J) ≥ b - ε`. -/
structure CodeProfile (p : RelayParams) (ε : ℝ) where
  d : ℝ
  k : ℝ
  m : ℝ → ℝ
  L : ℝ → ℝ
  κ : ℝ → ℝ
  hd_min : p.dMin ε ≤ d
  hd_le_k : d ≤ k
  hk_max : k ≤ p.kMax ε
  hk_le_one : k ≤ 1
  hm_anti : AntitoneOn m (Set.Ici 0)
  hm_nn : ∀ t, 0 ≤ t → 0 ≤ m t
  hm_le_inv : ∀ t, 0 ≤ t → m t ≤ 1 / (1 + t)
  hL_def : ∀ t, 0 ≤ t → L t = ∫ s in (0 : ℝ)..t, m s
  hκ_nn : ∀ t, 0 ≤ t → 0 ≤ κ t
  hκ_eq : ∀ t, 0 ≤ t → m t = d * Real.exp (-L t) * Real.exp (2 * κ t)
  htim : ∀ T, 0 < T → (∫ t in (0 : ℝ)..T, m t ^ 2) + d * Real.exp (-L T) ≤ k
  htest : ∀ t w, 0 ≤ t → 0 < w →
    p.Phi (m t + w) w ≤ p.beta ε + Real.sqrt (2 * p.S12 * (m t + w) * (1 + m t / w) * κ t)

/-- Monotonicity of `q ↦ Φ(q, w)` on `[0, ∞)`. -/
lemma Phi_mono_q (p : RelayParams) {q1 q2 w : ℝ} (hq1 : 0 ≤ q1) (hle : q1 ≤ q2) :
    p.Phi q1 w ≤ p.Phi q2 w := by
  unfold RelayParams.Phi
  have h12 : 0 < p.S12 := p.h12
  have h13 : 0 < p.S13 := p.h13
  have hmin_le : min (q1 * p.S12) p.S13 ≤ min (q2 * p.S12) p.S13 :=
    min_le_min_right p.S13 (mul_le_mul_of_nonneg_right hle h12.le)
  have hpos : 0 < 1 + min (q1 * p.S12) p.S13 := by
    have : 0 ≤ min (q1 * p.S12) p.S13 := le_min (mul_nonneg hq1 h12.le) h13.le
    linarith
  have hlog := Real.log_le_log hpos (add_le_add_right hmin_le 1)
  linarith

/-- Continuity of `q ↦ Φ(q, w)` at any `q > 0`. -/
lemma continuousAt_Phi_q (p : RelayParams) {q w : ℝ} (hq : 0 < q) :
    ContinuousAt (fun x => p.Phi x w) q := by
  unfold RelayParams.Phi
  have h12 : 0 < p.S12 := p.h12
  have h13 : 0 < p.S13 := p.h13
  have hpos : 1 + min (q * p.S12) p.S13 ≠ 0 := by
    have : 0 < min (q * p.S12) p.S13 := lt_min (mul_pos hq h12) h13
    linarith
  have hc_min : ContinuousAt (fun x : ℝ => 1 + min (x * p.S12) p.S13) q :=
    continuousAt_const.add ((continuousAt_id.mul continuousAt_const).min continuousAt_const)
  exact ((continuousAt_const.mul (hc_min.log hpos)).sub continuousAt_const).sub continuousAt_const

/-! ### Theorem 1: Strictness on the entire non-DF regime -/

/-- **Theorem 1 (Strict gap — analytic contradiction)**:
for every `p : RelayParams` (`0 < S12 < Λ`), there exists `ε₀ > 0` such that no `CodeProfile p ε₀`
can exist. -/
theorem theorem_1_strict_gap (p : RelayParams) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ IsEmpty (CodeProfile p ε0) := by
  -- Step 1: pick w0 > 0 with Φ(a + w0, w0) > 0 via Lemma 9(3)
  obtain ⟨w0, hw0, hPhi_pos⟩ := p.exists_w0_Phi_pos
  -- Step 2: by continuity of q ↦ Φ(q, w0) at a + w0, pick ζ ∈ (0, a) with Φ(a - ζ + w0, w0) ≥ 2η > 0
  set η : ℝ := p.Phi (p.a + w0) w0 / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hcont := continuousAt_Phi_q p (q := p.a + w0) (w := w0) (by linarith [p.a_pos])
  have hball : ∀ᶠ q in 𝓝 (p.a + w0), 2 * η ≤ p.Phi q w0 := by
    have hlt : 2 * η < p.Phi (p.a + w0) w0 := by dsimp [η]; linarith
    exact (hcont.tendsto.eventually (Ioi_mem_nhds hlt)).mono fun q hq => le_of_lt hq
  rw [Metric.eventually_nhds_iff] at hball
  obtain ⟨r, hr, hr_spec⟩ := hball
  set ζ : ℝ := min (p.a / 2) (r / 2)
  have hζ_pos : 0 < ζ := lt_min (by linarith [p.a_pos]) (by linarith)
  have hζ_lt_a : ζ < p.a := lt_of_le_of_lt (min_le_left _ _) (by linarith [p.a_pos])
  have hPhi_ζ : 2 * η ≤ p.Phi (p.a - ζ + w0) w0 := by
    apply hr_spec
    rw [Real.dist_eq]
    have h1 : p.a - ζ + w0 - (p.a + w0) = -ζ := by ring
    rw [h1, abs_neg, abs_of_pos hζ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Step 3: fix T > 0 with a / (1 + T) > a - ζ / 2 (e.g., T = ζ / (2 a))
  set T : ℝ := ζ / (2 * p.a)
  have hT_pos : 0 < T := div_pos hζ_pos (by linarith [p.a_pos])
  have hT_bound : p.a - ζ / 2 < p.a / (1 + T) := by
    have h1T : 0 < 1 + T := by linarith
    rw [lt_div_iff₀ h1T]
    have hTa : T * p.a = ζ / 2 := by dsimp [T]; field_simp [p.a_pos.ne']
    nlinarith [hζ_pos, hT_pos]
  -- Step 4: as ε → 0, a e^{-2ε} / (1 + T) → a / (1 + T) > a - ζ, and RHS → 0
  have hlim_q : Tendsto (fun ε : ℝ => p.dMin ε / (1 + T)) (𝓝 0) (𝓝 (p.a / (1 + T))) :=
    p.tendsto_dMin_zero.div_const (1 + T)
  have hlim_XT : Tendsto (fun ε : ℝ => (1 + T) * (p.kMax ε - p.dMin ε) / (p.dMin ε ^ 2 * T))
      (𝓝 0) (𝓝 0) := by
    have hnum : Tendsto (fun ε : ℝ => (1 + T) * (p.kMax ε - p.dMin ε)) (𝓝 0) (𝓝 0) := by
      simpa using p.tendsto_delta_zero.const_mul (1 + T)
    have hden : Tendsto (fun ε : ℝ => p.dMin ε ^ 2 * T) (𝓝 0) (𝓝 (p.a ^ 2 * T)) :=
      (p.tendsto_dMin_zero.pow 2).mul_const T
    have hden_ne : p.a ^ 2 * T ≠ 0 := by have := p.a_pos; positivity
    have hdiv := hnum.div hden hden_ne
    rw [zero_div] at hdiv
    exact hdiv
  have hlim_rhs : Tendsto (fun ε : ℝ => p.beta ε +
      Real.sqrt (p.S12 * (1 + w0) * (1 + 1 / w0) *
        ((1 + T) * (p.kMax ε - p.dMin ε) / (p.dMin ε ^ 2 * T)))) (𝓝 0) (𝓝 0) := by
    have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt (p.S12 * (1 + w0) * (1 + 1 / w0) *
        ((1 + T) * (p.kMax ε - p.dMin ε) / (p.dMin ε ^ 2 * T)))) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => p.S12 * (1 + w0) * (1 + 1 / w0) *
          ((1 + T) * (p.kMax ε - p.dMin ε) / (p.dMin ε ^ 2 * T))) (𝓝 0) (𝓝 0) := by
        simpa using hlim_XT.const_mul (p.S12 * (1 + w0) * (1 + 1 / w0))
      have h2 := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp h1
      rw [Real.sqrt_zero] at h2
      exact h2
    simpa using p.tendsto_beta_zero.add hsqrt
  -- Extract ε0 > 0 where both eventual inequalities hold
  have hev1 : ∀ᶠ ε in 𝓝 (0 : ℝ), p.a - ζ < p.dMin ε / (1 + T) :=
    hlim_q.eventually (Ioi_mem_nhds (by linarith))
  have hev2 : ∀ᶠ ε in 𝓝 (0 : ℝ), p.beta ε +
      Real.sqrt (p.S12 * (1 + w0) * (1 + 1 / w0) *
        ((1 + T) * (p.kMax ε - p.dMin ε) / (p.dMin ε ^ 2 * T))) < 2 * η :=
    hlim_rhs.eventually (Iio_mem_nhds (by linarith))
  have hev := hev1.and hev2
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r0, hr0, hr0_spec⟩ := hev
  set ε0 : ℝ := r0 / 2
  have hε0 : 0 < ε0 := by dsimp [ε0]; linarith
  have hspec := hr0_spec (y := ε0) (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; dsimp [ε0]; linarith)
  refine ⟨ε0, hε0, ⟨fun prof => ?_⟩⟩
  -- Now derive a contradiction from prof : CodeProfile p ε0!
  have hdMin_pos : 0 < p.dMin ε0 := mul_pos p.a_pos (Real.exp_pos _)
  have hd_pos : 0 < prof.d := lt_of_lt_of_le hdMin_pos prof.hd_min
  set δ := p.kMax ε0 - p.dMin ε0
  have hδ_nn : 0 ≤ δ := by linarith [prof.hd_min, prof.hd_le_k, prof.hk_max]
  set XT := (1 + T) * δ / (p.dMin ε0 ^ 2 * T)
  have hXT_nn : 0 ≤ XT := by positivity
  -- Lemma 4 deficit + Lemma 5(i): ∫₀ᵀ d_min² (1+t)⁻² g(κ(t)) dt ≤ δ
  have hdef_int : ∫ t in (0 : ℝ)..T, prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) ≤
      prof.k - prof.d :=
    lemma_4_deficit hT_pos hd_pos prof.hm_anti prof.hm_nn prof.hL_def prof.hκ_eq (prof.htim T hT_pos)
  have hL_le : ∀ t, 0 < t → prof.L t ≤ Real.log (1 + t) := fun t ht =>
    (lemma_5_part1 prof.hm_anti prof.hm_le_inv prof.hL_def t ht).2
  have hL_le0 : ∀ t, 0 ≤ t → prof.L t ≤ Real.log (1 + t) := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [prof.hL_def 0 le_rfl, intervalIntegral.integral_same, add_zero, Real.log_one]
    · exact hL_le t hpos
  -- Step 5: There exists t* ∈ [0, T] with transportG (prof.κ t*) ≤ XT
  have hex_tstar : ∃ tstar ∈ Set.Icc (0 : ℝ) T, transportG (prof.κ tstar) ≤ XT := by
    by_contra hall
    push Not at hall
    -- If g(κ(t)) > XT for all t ∈ [0, T], then the integral exceeds δ!
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
        p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT ≤
          prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) := fun t ht => by
      have hg_gt : XT < transportG (prof.κ t) := hall t ht
      have h1t : 0 < 1 + t := by linarith [ht.1]
      have hexp_ge : (1 + t) ^ (-(2 : ℤ)) ≤ Real.exp (-2 * prof.L t) := by
        have h1 : Real.exp (-2 * Real.log (1 + t)) ≤ Real.exp (-2 * prof.L t) :=
          Real.exp_le_exp.mpr (by linarith [hL_le0 t ht.1])
        have h2 : Real.exp (-2 * Real.log (1 + t)) = (1 + t) ^ (-(2 : ℤ)) := by
          rw [show (-2 : ℝ) * Real.log (1 + t) = -(2 * Real.log (1 + t)) by ring,
            Real.exp_neg, show (2 : ℝ) * Real.log (1 + t) = Real.log ((1 + t) ^ 2) by
              rw [Real.log_pow]; norm_num,
            Real.exp_log (by positivity), zpow_neg, zpow_two, sq]
        linarith
      have hd2 : p.dMin ε0 ^ 2 ≤ prof.d ^ 2 := by nlinarith [prof.hd_min, hdMin_pos]
      have hprod1 : p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) ≤ prof.d ^ 2 * Real.exp (-2 * prof.L t) :=
        mul_le_mul hd2 hexp_ge (by positivity) (by positivity)
      exact mul_le_mul hprod1 hg_gt.le hXT_nn (by positivity)
    -- Better: since hall gives STRICT inequality at every t ∈ [0, T], we use a strict lower bound
    -- Actually, we can pick a positive gap? Wait: if XT = 0, hall gives g(κ(t)) > 0; wait:
    -- ∫₀ᵀ (1+t)⁻² dt = T / (1 + T), so ∫₀ᵀ d_min² (1+t)⁻² XT dt = δ!
    -- Wait: to get STRICT contradiction from pointwise strict inequality without continuity of κ,
    -- we use the exact identity ∫₀ᵀ (m² - d m e^{-L}) ≤ δ, and note that if f ≥ g pointwise and
    -- ∫ f ≤ ∫ g, then f = g a.e., so there is tstar ∈ [0, T] where f(tstar) ≤ g(tstar)!
    -- Wait: if f(tstar) ≤ g(tstar) and d² e^{-2L} ≥ d_min² (1+t)⁻² > 0, then g(κ(tstar)) ≤ XT!
    -- YES!! `ae` existence avoids continuity of κ completely!!
    have hint_lhs : IntervalIntegrable (fun t : ℝ => p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT)
        volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((continuousOn_const.mul ?_).mul continuousOn_const)
      refine continuousOn_id.const_add (1 : ℝ) |>.zpow₀ (-2) fun t ht => ?_
      left; simp only [Set.uIcc_of_le hT_pos.le, Set.mem_Icc] at ht
      exact (by linarith [ht.1] : 0 < 1 + t).ne'
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ => prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t)) volume 0 T := by
      -- Equal on [0, T] to m(t)² - d * m(t) * exp(-L(t)), both antitone!
      have hL_mono : MonotoneOn prof.L (Set.Ici 0) := fun a ha b hb hab => by
        have ha' : 0 ≤ a := ha
        have hb' : 0 ≤ b := hb
        have hint_a : IntervalIntegrable prof.m volume 0 a :=
          (prof.hm_anti.mono fun u hu => by simp only [Set.uIcc_of_le ha', Set.mem_Icc] at hu; exact hu.1).intervalIntegrable
        have hint_ab : IntervalIntegrable prof.m volume a b :=
          (prof.hm_anti.mono fun u hu => by simp only [Set.uIcc_of_le hab, Set.mem_Icc] at hu; exact le_trans ha' hu.1).intervalIntegrable
        rw [prof.hL_def a ha', prof.hL_def b hb', ← intervalIntegral.integral_add_adjacent_intervals hint_a hint_ab]
        have hnn : 0 ≤ ∫ u in a..b, prof.m u :=
          intervalIntegral.integral_nonneg hab fun u hu => prof.hm_nn u (le_trans ha' hu.1)
        linarith
      have hm2_anti : AntitoneOn (fun t => prof.m t ^ 2) (Set.Ici 0) := fun a ha b hb hab => by
        have := prof.hm_anti ha hb hab; have := prof.hm_nn b hb; nlinarith
      have hprod_anti : AntitoneOn (fun t => prof.m t * Real.exp (-prof.L t)) (Set.Ici 0) := fun a ha b hb hab =>
        mul_le_mul (prof.hm_anti ha hb hab) (Real.exp_le_exp.mpr (neg_le_neg (hL_mono ha hb hab)))
          (Real.exp_pos _).le (prof.hm_nn a ha)
      have hint1 : IntervalIntegrable (fun t => prof.m t ^ 2) volume 0 T :=
        (hm2_anti.mono fun u hu => by simp only [Set.uIcc_of_le hT_pos.le, Set.mem_Icc] at hu; exact hu.1).intervalIntegrable
      have hint2 : IntervalIntegrable (fun t => prof.d * (prof.m t * Real.exp (-prof.L t))) volume 0 T :=
        ((hprod_anti.mono fun u hu => by simp only [Set.uIcc_of_le hT_pos.le, Set.mem_Icc] at hu; exact hu.1).intervalIntegrable).const_mul prof.d
      refine ⟨(hint1.1.sub hint2.1).congr_fun (fun t ht => ?_) measurableSet_Ioc,
        (hint1.2.sub hint2.2).congr_fun (fun t ht => by exfalso; linarith [ht.1, ht.2, hT_pos]) measurableSet_Ioc⟩
      simp only [Pi.sub_apply]
      rw [prof.hκ_eq t ht.1.le]
      unfold transportG
      have hexp : Real.exp (-2 * prof.L t) = Real.exp (-prof.L t) ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [hexp]; ring
    have hlhs_val : ∫ t in (0 : ℝ)..T, p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT = δ := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun x : ℝ => -(1 + x)⁻¹) ((1 + t) ^ (-(2 : ℤ))) t := fun t ht => by
        simp only [Set.uIcc_of_le hT_pos.le, Set.mem_Icc] at ht
        have hpos : 0 < 1 + t := by linarith [ht.1]
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
        have h2 := (h1.inv hpos.ne').neg
        convert h2 using 1
        rw [zpow_neg, zpow_two, sq]; field_simp [hpos.ne']
      have hint_z : IntervalIntegrable (fun t : ℝ => (1 + t) ^ (-(2 : ℤ))) volume 0 T := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_id.const_add (1 : ℝ) |>.zpow₀ (-2) fun t ht => ?_
        left; simp only [Set.uIcc_of_le hT_pos.le, Set.mem_Icc] at ht
        exact (by linarith [ht.1] : 0 < 1 + t).ne'
      have hbase : ∫ t in (0 : ℝ)..T, (1 + t) ^ (-(2 : ℤ)) = T / (1 + T) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_z]
        field_simp [(show 0 < 1 + T by linarith).ne']
        ring
      have hpull : ∫ t in (0 : ℝ)..T, p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT =
          (p.dMin ε0 ^ 2 * XT) * ∫ t in (0 : ℝ)..T, (1 + t) ^ (-(2 : ℤ)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by ring
      rw [hpull, hbase]
      dsimp [XT]
      field_simp [hdMin_pos.ne', hT_pos.ne', (show 0 < 1 + T by linarith).ne']
    -- Now ∫₀ᵀ (rhs - lhs) ≤ 0, while rhs - lhs > 0 everywhere on [0, T]!
    have hdiff_int : IntervalIntegrable
        (fun t : ℝ => prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) -
          p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT) volume 0 T :=
      hint_rhs.sub hint_lhs
    have hdiff_le0 : ∫ t in (0 : ℝ)..T, (prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) -
        p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT) ≤ 0 := by
      rw [intervalIntegral.integral_sub hint_rhs hint_lhs, hlhs_val]
      linarith [prof.hd_min, prof.hk_max]
    have hdiff_nn : ∀ t ∈ Set.Ioc (0 : ℝ) T,
        0 ≤ prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) -
          p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT := fun t ht =>
      sub_nonneg.mpr (hpt t ⟨ht.1.le, ht.2⟩)
    -- Rewrite intervalIntegral as set integral on Ioc 0 T, so integral = 0 implies a.e. 0!
    rw [intervalIntegral.integral_of_le hT_pos.le] at hdiff_le0
    have hset_nn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) T,
        (prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) -
          p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT) :=
      setIntegral_nonneg measurableSet_Ioc hdiff_nn
    have hset_eq0 : ∫ t in Set.Ioc (0 : ℝ) T,
        (prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) -
          p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT) = 0 :=
      le_antisymm hdiff_le0 hset_nn
    have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
        prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) -
          p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hdiff_int.1)).mp hset_eq0
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hdiff_nn t ht
    -- Since volume (Ioc 0 T) = ENNReal.ofReal T > 0, there exists t ∈ Ioc 0 T where the difference = 0!
    have hvol_ne0 : volume (Set.Ioc (0 : ℝ) T) ≠ 0 := by
      rw [Real.volume_Ioc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hT_pos).ne'
    have hne_ae : ∃ t ∈ Set.Ioc (0 : ℝ) T,
        prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) -
          p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT = 0 := by
      have : NeZero (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
        ⟨fun h0 => hvol_ne0 (by
          have h1 := congrArg (fun m : Measure ℝ => m Set.univ) h0
          simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at h1
          exact h1)⟩
      obtain ⟨t, ht_eq, ht_mem⟩ := (hae0.and (ae_restrict_mem measurableSet_Ioc)).exists
      exact ⟨t, ht_mem, ht_eq⟩
    obtain ⟨t, ht, ht_eq⟩ := hne_ae
    -- At this t, d² e^{-2L} g(κ) = d_min² (1+t)⁻² XT, contradicting g(κ) > XT!
    have hg_gt : XT < transportG (prof.κ t) := hall t ⟨ht.1.le, ht.2⟩
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hexp_ge : (1 + t) ^ (-(2 : ℤ)) ≤ Real.exp (-2 * prof.L t) := by
      have h1 : Real.exp (-2 * Real.log (1 + t)) ≤ Real.exp (-2 * prof.L t) :=
        Real.exp_le_exp.mpr (by linarith [hL_le0 t ht.1.le])
      have h2 : Real.exp (-2 * Real.log (1 + t)) = (1 + t) ^ (-(2 : ℤ)) := by
        rw [show (-2 : ℝ) * Real.log (1 + t) = -Real.log ((1 + t) ^ (2 : ℕ)) by
            rw [Real.log_pow]; norm_num,
          Real.exp_neg, Real.exp_log (by positivity), zpow_neg, zpow_two, sq]
      linarith
    have hcoeff_pos : 0 < prof.d ^ 2 * Real.exp (-2 * prof.L t) := by positivity
    have hcoeff_ge : p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) ≤ prof.d ^ 2 * Real.exp (-2 * prof.L t) :=
      mul_le_mul (by nlinarith [prof.hd_min, hdMin_pos]) hexp_ge (by positivity) (by positivity)
    have hstrict : p.dMin ε0 ^ 2 * (1 + t) ^ (-(2 : ℤ)) * XT <
        prof.d ^ 2 * Real.exp (-2 * prof.L t) * transportG (prof.κ t) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcoeff_ge hXT_nn)
        (mul_lt_mul_of_pos_left hg_gt hcoeff_pos)
    linarith
  -- Step 6: Evaluate Proposition 1 at (tstar, w0) and derive contradiction with hspec!
  obtain ⟨tstar, htstar, hg_le⟩ := hex_tstar
  have hκ_le : prof.κ tstar ≤ XT / 2 := by
    have h2x := transportG_ge_two_mul (prof.hκ_nn tstar htstar.1)
    linarith
  have hm_lo : p.dMin ε0 / (1 + T) ≤ prof.m tstar := by
    rw [prof.hκ_eq tstar htstar.1]
    have hge1 : 1 ≤ Real.exp (2 * prof.κ tstar) :=
      Real.one_le_exp (by linarith [prof.hκ_nn tstar htstar.1])
    have hL_le_T : prof.L tstar ≤ Real.log (1 + T) := by
      have h1 := hL_le0 tstar htstar.1
      have h2 := Real.log_le_log (by linarith [htstar.1]) (by linarith [htstar.2] : 1 + tstar ≤ 1 + T)
      linarith
    have hexp_ge : (1 + T)⁻¹ ≤ Real.exp (-prof.L tstar) := by
      have h1 : Real.exp (-Real.log (1 + T)) ≤ Real.exp (-prof.L tstar) :=
        Real.exp_le_exp.mpr (by linarith)
      rwa [Real.exp_neg, Real.exp_log (by linarith)] at h1
    have h1 : p.dMin ε0 * (1 + T)⁻¹ ≤ prof.d * Real.exp (-prof.L tstar) :=
      mul_le_mul prof.hd_min hexp_ge (by positivity) hd_pos.le
    have h2 : prof.d * Real.exp (-prof.L tstar) ≤
        prof.d * Real.exp (-prof.L tstar) * Real.exp (2 * prof.κ tstar) :=
      le_mul_of_one_le_right (by positivity) hge1
    rw [div_eq_mul_inv]
    linarith
  have hm_hi : prof.m tstar ≤ 1 := by
    have h1 := prof.hm_le_inv tstar htstar.1
    have h2 : 1 / (1 + tstar) ≤ 1 := (div_le_one (by linarith [htstar.1])).mpr (by linarith [htstar.1])
    linarith
  have htest := prof.htest tstar w0 htstar.1 hw0
  -- Lower bound LHS: 2 η ≤ Φ(a - ζ + w0, w0) ≤ Φ(dMin ε0 / (1+T) + w0, w0) ≤ Φ(m tstar + w0, w0)
  have hlhs_ge : 2 * η ≤ p.Phi (prof.m tstar + w0) w0 := by
    have h1 : p.Phi (p.a - ζ + w0) w0 ≤ p.Phi (p.dMin ε0 / (1 + T) + w0) w0 :=
      Phi_mono_q p (by linarith) (by linarith [hspec.1])
    have h2 : p.Phi (p.dMin ε0 / (1 + T) + w0) w0 ≤ p.Phi (prof.m tstar + w0) w0 :=
      Phi_mono_q p (by positivity) (by linarith)
    linarith
  -- Upper bound RHS: √(2 S12 (m + w0) (1 + m / w0) κ) ≤ √(S12 (1 + w0) (1 + 1 / w0) XT)
  have hrhs_le : Real.sqrt (2 * p.S12 * (prof.m tstar + w0) * (1 + prof.m tstar / w0) * prof.κ tstar) ≤
      Real.sqrt (p.S12 * (1 + w0) * (1 + 1 / w0) * XT) := by
    apply Real.sqrt_le_sqrt
    have hmw : prof.m tstar + w0 ≤ 1 + w0 := by linarith
    have hdiv : 1 + prof.m tstar / w0 ≤ 1 + 1 / w0 := by
      have := div_le_div_of_nonneg_right hm_hi hw0.le
      linarith
    have hm_nn : 0 ≤ prof.m tstar := prof.hm_nn tstar htstar.1
    have h12 : 0 < p.S12 := p.h12
    have hprod1 : (prof.m tstar + w0) * (1 + prof.m tstar / w0) ≤ (1 + w0) * (1 + 1 / w0) :=
      mul_le_mul hmw hdiv (by positivity) (by positivity)
    have hprod2 : 2 * p.S12 * ((prof.m tstar + w0) * (1 + prof.m tstar / w0)) * prof.κ tstar ≤
        2 * p.S12 * ((1 + w0) * (1 + 1 / w0)) * (XT / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hprod1 (by positivity)) hκ_le
        (prof.hκ_nn tstar htstar.1) (by positivity)
    linarith
  linarith [hspec.2]

/-- The operational consequence of excluding profiles at a fixed gap. -/
theorem capacity_bound_of_no_profile (p : RelayParams) {ε : ℝ}
    (hempty : IsEmpty (CodeProfile p ε))
    (hcode_to_prof : ∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
      0 < n → (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0) →
      p.b - ε ≤ C.rateMI p.S12 p.S13 → Nonempty (CodeProfile p ε)) :
    (∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
      0 < n → (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * p.C0) → C.rateMI p.S12 p.S13 < p.b - ε) ∧
      Capacity p.S12 p.S13 p.C0 ≤ p.CEGN - ε / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC0_nn : 0 ≤ p.C0 := by
    unfold RelayParams.C0
    exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith [p.h23]))
  have hbound : ∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
      0 < n → (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * p.C0) →
      C.rateMI p.S12 p.S13 < p.b - ε := by
    intro n M K _ _ C hn hK
    have hK_c0 : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0) := by
      have h2C0 : (2 : ℝ) ^ ((n : ℝ) * p.C0) = Real.exp ((n : ℝ) * p.c0) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        unfold RelayParams.C0 RelayParams.c0 Real.logb
        field_simp [hlog2.ne']
      rwa [h2C0] at hK
    by_contra hlt
    push Not at hlt
    exact hempty.false (hcode_to_prof n M K C hn hK_c0 hlt).some
  have hcap := capacity_le_of_rateMI_le hC0_nn (B := p.b - ε)
    (fun n M K _ _ C hn hK => (hbound n M K C hn hK).le)
  rw [p.CEGN_eq_b_div_log_two]
  rw [sub_div] at hcap
  exact ⟨hbound, hcap⟩

/-- **Theorem 1 (Operational capacity consequence)**:
if every code with `rateMI ≥ p.b - ε₀` induces a `CodeProfile p ε₀`, then
`Capacity(S12, S13, C0) ≤ C_EGN - ε₀ / ln 2 < C_EGN`. -/
theorem theorem_1_capacity (p : RelayParams)
    (hcode_to_prof : ∀ (ε : ℝ), 0 < ε →
      ∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
        0 < n → (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0) →
        p.b - ε ≤ C.rateMI p.S12 p.S13 → Nonempty (CodeProfile p ε)) :
    ∃ ε0 : ℝ, 0 < ε0 ∧
      Capacity p.S12 p.S13 p.C0 ≤ p.CEGN - ε0 / Real.log 2 ∧
      Capacity p.S12 p.S13 p.C0 < p.CEGN := by
  obtain ⟨ε0, hε0, hempty⟩ := theorem_1_strict_gap p
  have hcap := (capacity_bound_of_no_profile p hempty (hcode_to_prof ε0 hε0)).2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨ε0, hε0, hcap, by linarith [div_pos hε0 hlog2]⟩

/-! ### Theorem 2: Analytic bin-check reduction -/

/-- **Theorem 2 (Analytic bin-check reduction)**:
given a partition `0 = t_0 < t_1 < ... < t_N` and a subset `I` of certified bins with parameters
`(w_i, κ_i, L_i^+)` satisfying:
1. the `L_i^+` upper-bound certificate (either `L_i^+ = ln(1 + t_{i+1})` or the Lemma 5(iii) test);
2. the strict per-bin check (eq. (9));
3. the strict total-deficit sum `∑_{i ∈ I} (t_{i+1} - t_i) d_min(ε)² e^{-2 L_i^+} g(κ_i) > k_max(ε) - d_min(ε)`,
no `CodeProfile p ε` can exist. -/
theorem theorem_2_bin_reduction (p : RelayParams) {ε : ℝ} (hε : 0 ≤ ε)
    {N : ℕ} (hN : 0 < N)
    (t : Fin (N + 1) → ℝ) (ht0 : t 0 = 0)
    (ht_mono : ∀ i : Fin N, t i.castSucc < t i.succ)
    (I : Finset (Fin N))
    (w κ_bin Lplus : Fin N → ℝ)
    (hw_pos : ∀ i ∈ I, 0 < w i)
    (hκ_nn : ∀ i ∈ I, 0 ≤ κ_bin i)
    (hL_pos : ∀ i ∈ I, 0 < Lplus i)
    (hL_cert : ∀ i ∈ I,
      Lplus i = Real.log (1 + t i.succ) ∨
        p.kMax ε < Lplus i ^ 2 / t i.succ + p.dMin ε * Real.exp (-Lplus i))
    (hbin_check : ∀ i ∈ I,
      let s_minus := p.dMin ε * Real.exp (-Lplus i)
      let s_plus := min (1 / (1 + t i.castSucc))
        (p.kMax ε * Real.exp (2 * κ_bin i) / (1 + p.kMax ε * t i.castSucc))
      p.beta ε + Real.sqrt (2 * p.S12 * (s_plus + w i) * (1 + s_plus / w i) * κ_bin i) <
        p.Phi (s_minus + w i) (w i))
    (hsum_cert : p.kMax ε - p.dMin ε <
      ∑ i ∈ I, (t i.succ - t i.castSucc) * p.dMin ε ^ 2 * Real.exp (-2 * Lplus i) *
        transportG (κ_bin i)) :
    IsEmpty (CodeProfile p ε) := by
  refine ⟨fun prof => ?_⟩
  have hdMin_pos : 0 < p.dMin ε := mul_pos p.a_pos (Real.exp_pos _)
  have hd_pos : 0 < prof.d := lt_of_lt_of_le hdMin_pos prof.hd_min
  have hkMax_pos : 0 < p.kMax ε := lt_of_lt_of_le hd_pos (le_trans prof.hd_le_k prof.hk_max)
  -- Helper: t is strictly increasing, hence t k ≥ 0 for all k, and t i.succ > 0
  have ht_nonneg : ∀ k : Fin (N + 1), 0 ≤ t k := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simp [ht0]
    | succ k ih =>
      have hk' : k < N := Nat.lt_of_succ_lt_succ hk
      have hlt := ht_mono ⟨k, hk'⟩
      have hge := ih (Nat.lt_trans hk' (Nat.lt_succ_self N))
      exact le_trans hge hlt.le
  have ht_succ_pos : ∀ i : Fin N, 0 < t i.succ := fun i =>
    lt_of_le_of_lt (ht_nonneg i.castSucc) (ht_mono i)
  have hT_pos : 0 < t (Fin.last N) := by
    have h := ht_succ_pos ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    convert h using 2
    ext; simp; omega
  -- Helper: L is monotone and L(s) ≤ Lplus i on [t i.castSucc, t i.succ] for i ∈ I
  have hL_le_bin : ∀ i ∈ I, ∀ s : ℝ, t i.castSucc ≤ s → s ≤ t i.succ → prof.L s ≤ Lplus i := by
    intro i hi s hs_lo hs_hi
    have hs0 : 0 ≤ s := le_trans (ht_nonneg i.castSucc) hs_lo
    rcases hL_cert i hi with hlog | hconv
    · rw [hlog]
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · rw [prof.hL_def 0 le_rfl, intervalIntegral.integral_same]
        exact Real.log_nonneg (by linarith [ht_succ_pos i])
      · have h1 := (lemma_5_part1 prof.hm_anti prof.hm_le_inv prof.hL_def s hs_pos).2
        have h2 := Real.log_le_log (by linarith) (by linarith : 1 + s ≤ 1 + t i.succ)
        linarith
    · have h3 := (lemma_5_part3 (ht_succ_pos i) prof.hm_anti prof.hm_nn prof.hL_def
        (prof.htim (t i.succ) (ht_succ_pos i)) prof.hd_le_k).2
        hdMin_pos prof.hd_min prof.hk_max (hL_pos i hi) hconv s hs0 hs_hi
      exact h3.le
  -- Helper: on every certified bin i ∈ I, κ(s) > κ_bin i for all s ∈ [t i.castSucc, t i.succ]
  have hκ_gt_bin : ∀ i ∈ I, ∀ s : ℝ, t i.castSucc ≤ s → s ≤ t i.succ → κ_bin i < prof.κ s := by
    intro i hi s hs_lo hs_hi
    by_contra hle
    push Not at hle
    have hs0 : 0 ≤ s := le_trans (ht_nonneg i.castSucc) hs_lo
    -- Lower bound: s_minus ≤ m(s)
    have hm_lo : p.dMin ε * Real.exp (-Lplus i) ≤ prof.m s := by
      rw [prof.hκ_eq s hs0]
      have hge1 : 1 ≤ Real.exp (2 * prof.κ s) := Real.one_le_exp (by linarith [prof.hκ_nn s hs0])
      have hexp : Real.exp (-Lplus i) ≤ Real.exp (-prof.L s) :=
        Real.exp_le_exp.mpr (neg_le_neg (hL_le_bin i hi s hs_lo hs_hi))
      have h1 : p.dMin ε * Real.exp (-Lplus i) ≤ prof.d * Real.exp (-prof.L s) :=
        mul_le_mul prof.hd_min hexp (Real.exp_pos _).le hd_pos.le
      have h2 : prof.d * Real.exp (-prof.L s) ≤
          prof.d * Real.exp (-prof.L s) * Real.exp (2 * prof.κ s) :=
        le_mul_of_one_le_right (by positivity) hge1
      linarith
    -- Upper bound: m(s) ≤ s_plus
    have hm_hi : prof.m s ≤ min (1 / (1 + t i.castSucc))
        (p.kMax ε * Real.exp (2 * κ_bin i) / (1 + p.kMax ε * t i.castSucc)) := by
      refine le_min ?_ ?_
      · have h1 := prof.hm_le_inv s hs0
        have h2 : 1 / (1 + s) ≤ 1 / (1 + t i.castSucc) :=
          one_div_le_one_div_of_le (by linarith [ht_nonneg i.castSucc]) (by linarith)
        linarith
      · -- Use Lemma 5(ii) at s > 0, or direct bound at s = 0
        have hpart2 : prof.m s ≤ prof.d * Real.exp (2 * prof.κ s) / (1 + prof.d * s) := by
          rcases eq_or_lt_of_le hs0 with rfl | hs_pos
          · rw [prof.hκ_eq 0 le_rfl, prof.hL_def 0 le_rfl, intervalIntegral.integral_same,
              neg_zero, Real.exp_zero, mul_one, mul_zero, add_zero, div_one]
          · exact (lemma_5_part2 hd_pos prof.hm_anti prof.hm_nn prof.hL_def prof.hκ_nn prof.hκ_eq
              s hs_pos).2
        have hmon1 : prof.d / (1 + prof.d * s) ≤ prof.d / (1 + prof.d * t i.castSucc) :=
          div_le_div_of_nonneg_left hd_pos.le (by nlinarith [ht_nonneg i.castSucc])
            (by nlinarith [hs_lo])
        have hmon2 : prof.d / (1 + prof.d * t i.castSucc) ≤
            p.kMax ε / (1 + p.kMax ε * t i.castSucc) := by
          have hd_le_kM : prof.d ≤ p.kMax ε := le_trans prof.hd_le_k prof.hk_max
          have hden1 : 0 < 1 + prof.d * t i.castSucc := by nlinarith [ht_nonneg i.castSucc]
          have hden2 : 0 < 1 + p.kMax ε * t i.castSucc := by nlinarith [ht_nonneg i.castSucc]
          rw [div_le_div_iff₀ hden1 hden2]
          nlinarith [ht_nonneg i.castSucc]
        have hexp_le : Real.exp (2 * prof.κ s) ≤ Real.exp (2 * κ_bin i) :=
          Real.exp_le_exp.mpr (by linarith)
        have hden2 : 0 < 1 + p.kMax ε * t i.castSucc := by nlinarith [ht_nonneg i.castSucc]
        have hprod := mul_le_mul (le_trans hmon1 hmon2) hexp_le (Real.exp_pos _).le (div_nonneg hkMax_pos.le hden2.le)
        have heq1 : prof.d * Real.exp (2 * prof.κ s) / (1 + prof.d * s) =
            (prof.d / (1 + prof.d * s)) * Real.exp (2 * prof.κ s) := by ring
        have heq2 : p.kMax ε * Real.exp (2 * κ_bin i) / (1 + p.kMax ε * t i.castSucc) =
            (p.kMax ε / (1 + p.kMax ε * t i.castSucc)) * Real.exp (2 * κ_bin i) := by ring
        linarith
    -- Now contradict hbin_check i hi via prof.htest s (w i)!
    have htest := prof.htest s (w i) hs0 (hw_pos i hi)
    have hcheck := hbin_check i hi
    dsimp only at hcheck
    set s_minus := p.dMin ε * Real.exp (-Lplus i)
    set s_plus := min (1 / (1 + t i.castSucc))
      (p.kMax ε * Real.exp (2 * κ_bin i) / (1 + p.kMax ε * t i.castSucc))
    have hwi : 0 < w i := hw_pos i hi
    have hms_nn : 0 ≤ prof.m s := prof.hm_nn s hs0
    have hlhs : p.Phi (s_minus + w i) (w i) ≤ p.Phi (prof.m s + w i) (w i) :=
      Phi_mono_q p (by dsimp [s_minus]; positivity) (by linarith)
    have hrhs : Real.sqrt (2 * p.S12 * (prof.m s + w i) * (1 + prof.m s / w i) * prof.κ s) ≤
        Real.sqrt (2 * p.S12 * (s_plus + w i) * (1 + s_plus / w i) * κ_bin i) := by
      apply Real.sqrt_le_sqrt
      have h1 : prof.m s + w i ≤ s_plus + w i := by linarith
      have h2 : 1 + prof.m s / w i ≤ 1 + s_plus / w i := by
        have := div_le_div_of_nonneg_right hm_hi hwi.le
        linarith
      have hs_plus_nn : 0 ≤ s_plus := le_trans hms_nn hm_hi
      have hprod1 : (prof.m s + w i) * (1 + prof.m s / w i) ≤ (s_plus + w i) * (1 + s_plus / w i) :=
        mul_le_mul h1 h2 (by positivity) (by linarith)
      have h12 : 0 < p.S12 := p.h12
      have hprod2 : 2 * p.S12 * ((prof.m s + w i) * (1 + prof.m s / w i)) * prof.κ s ≤
          2 * p.S12 * ((s_plus + w i) * (1 + s_plus / w i)) * κ_bin i :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod1 (by positivity)) hle
          (prof.hκ_nn s hs0) (by positivity)
      linarith
    linarith
  -- Step 3: Split ∫₀^{t_N} d² e^{-2L} g(κ) into bin integrals and lower-bound each certified bin
  have hdef_int : ∫ s in (0 : ℝ)..t (Fin.last N),
      prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s) ≤ prof.k - prof.d :=
    lemma_4_deficit hT_pos hd_pos prof.hm_anti prof.hm_nn prof.hL_def prof.hκ_eq
      (prof.htim (t (Fin.last N)) hT_pos)
  -- Integrability on any subinterval [a, b] ⊆ [0, ∞)
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s => prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s))
        volume a b := fun a b ha hab => by
    have hL_mono : MonotoneOn prof.L (Set.Ici 0) := fun u hu v hv huv => by
      have hu' : 0 ≤ u := hu
      have hv' : 0 ≤ v := hv
      have h1 : IntervalIntegrable prof.m volume 0 u :=
        (prof.hm_anti.mono fun x hx => by simp only [Set.uIcc_of_le hu', Set.mem_Icc] at hx; exact hx.1).intervalIntegrable
      have h2 : IntervalIntegrable prof.m volume u v :=
        (prof.hm_anti.mono fun x hx => by simp only [Set.uIcc_of_le huv, Set.mem_Icc] at hx; exact le_trans hu' hx.1).intervalIntegrable
      rw [prof.hL_def u hu', prof.hL_def v hv', ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hnn : 0 ≤ ∫ x in u..v, prof.m x :=
        intervalIntegral.integral_nonneg huv fun x hx => prof.hm_nn x (le_trans hu' hx.1)
      linarith
    have hm2_anti : AntitoneOn (fun s => prof.m s ^ 2) (Set.Ici 0) := fun u hu v hv huv => by
      have := prof.hm_anti hu hv huv; have := prof.hm_nn v hv; nlinarith
    have hprod_anti : AntitoneOn (fun s => prof.m s * Real.exp (-prof.L s)) (Set.Ici 0) := fun u hu v hv huv =>
      mul_le_mul (prof.hm_anti hu hv huv) (Real.exp_le_exp.mpr (neg_le_neg (hL_mono hu hv huv)))
        (Real.exp_pos _).le (prof.hm_nn u hu)
    have h1 : IntervalIntegrable (fun s => prof.m s ^ 2) volume a b :=
      (hm2_anti.mono fun x hx => by simp only [Set.uIcc_of_le hab, Set.mem_Icc] at hx; exact le_trans ha hx.1).intervalIntegrable
    have h2 : IntervalIntegrable (fun s => prof.d * (prof.m s * Real.exp (-prof.L s))) volume a b :=
      ((hprod_anti.mono fun x hx => by simp only [Set.uIcc_of_le hab, Set.mem_Icc] at hx; exact le_trans ha hx.1).intervalIntegrable).const_mul prof.d
    refine ⟨(h1.1.sub h2.1).congr_fun (fun s hs => ?_) measurableSet_Ioc,
      (h1.2.sub h2.2).congr_fun (fun s hs => by exfalso; linarith [hs.1, hs.2, hab]) measurableSet_Ioc⟩
    simp only [Pi.sub_apply]
    rw [prof.hκ_eq s (le_trans ha hs.1.le)]
    unfold transportG
    have hexp : Real.exp (-2 * prof.L s) = Real.exp (-prof.L s) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hexp]; ring
  -- Split ∫₀^{t_N} = ∑_{i : Fin N} ∫_{t_i}^{t_{i+1}}
  have hsplit : ∀ k : ℕ, (hk : k ≤ N) →
      ∫ s in (0 : ℝ)..t ⟨k, Nat.lt_succ_of_le hk⟩,
        prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s) =
      ∑ j ∈ Finset.range k,
        if hj : j < N then
          ∫ s in t ⟨j, Nat.lt_succ_of_lt hj⟩..t ⟨j + 1, Nat.succ_lt_succ hj⟩,
            prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s)
        else 0 := by
    intro k hk
    induction k with
    | zero => simp [ht0]
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      simp only [hkN, ↓reduceDIte]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 (t ⟨k, Nat.lt_succ_of_lt hkN⟩) le_rfl (ht_nonneg _))
        (hint_sub (t ⟨k, Nat.lt_succ_of_lt hkN⟩) (t ⟨k + 1, Nat.succ_lt_succ hkN⟩)
          (ht_nonneg _) (ht_mono ⟨k, hkN⟩).le)).symm
  have hsplitN : ∫ s in (0 : ℝ)..t (Fin.last N),
      prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s) =
      ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
        prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s) := by
    have h := hsplit N le_rfl
    have hlast : (⟨N, Nat.lt_succ_of_le le_rfl⟩ : Fin (N + 1)) = Fin.last N := rfl
    rw [hlast] at h
    rw [h, ← Fin.sum_univ_eq_sum_range (fun j =>
      if hj : j < N then
        ∫ s in t ⟨j, Nat.lt_succ_of_lt hj⟩..t ⟨j + 1, Nat.succ_lt_succ hj⟩,
          prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s)
      else 0) N]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.isLt, ↓reduceDIte]
    rfl
  -- Nonnegativity of every bin integral, and lower bound on certified bins i ∈ I
  have hbin_nn : ∀ i : Fin N,
      0 ≤ ∫ s in t i.castSucc..t i.succ,
        prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s) := fun i =>
    intervalIntegral.integral_nonneg (ht_mono i).le fun s hs =>
      mul_nonneg (by positivity) (transportG_nonneg (prof.hκ_nn s (le_trans (ht_nonneg i.castSucc) hs.1)))
  have hbin_ge : ∀ i ∈ I,
      (t i.succ - t i.castSucc) * p.dMin ε ^ 2 * Real.exp (-2 * Lplus i) * transportG (κ_bin i) ≤
        ∫ s in t i.castSucc..t i.succ,
          prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s) := by
    intro i hi
    have hmono := intervalIntegral.integral_mono_on (ht_mono i).le
      (intervalIntegrable_const (c := p.dMin ε ^ 2 * Real.exp (-2 * Lplus i) * transportG (κ_bin i)))
      (hint_sub (t i.castSucc) (t i.succ) (ht_nonneg i.castSucc) (ht_mono i).le)
      (fun s hs => by
        have hd2 : p.dMin ε ^ 2 ≤ prof.d ^ 2 := by nlinarith [prof.hd_min, hdMin_pos]
        have hexp : Real.exp (-2 * Lplus i) ≤ Real.exp (-2 * prof.L s) :=
          Real.exp_le_exp.mpr (by linarith [hL_le_bin i hi s hs.1 hs.2])
        have hg : transportG (κ_bin i) ≤ transportG (prof.κ s) := by
          unfold transportG
          have h1 : Real.exp (2 * κ_bin i) ≤ Real.exp (2 * prof.κ s) :=
            Real.exp_le_exp.mpr (by linarith [hκ_gt_bin i hi s hs.1 hs.2])
          have h2 : 0 ≤ Real.exp (2 * κ_bin i) - 1 := by
            linarith [Real.one_le_exp (by linarith [hκ_nn i hi] : 0 ≤ 2 * κ_bin i)]
          nlinarith [Real.exp_pos (2 * κ_bin i)]
        exact mul_le_mul (mul_le_mul hd2 hexp (Real.exp_pos _).le (by positivity)) hg
          (transportG_nonneg (hκ_nn i hi)) (by positivity))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hsum_le : ∑ i ∈ I, (t i.succ - t i.castSucc) * p.dMin ε ^ 2 *
        Real.exp (-2 * Lplus i) * transportG (κ_bin i) ≤
      ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
        prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s) := by
    calc ∑ i ∈ I, (t i.succ - t i.castSucc) * p.dMin ε ^ 2 *
            Real.exp (-2 * Lplus i) * transportG (κ_bin i)
        ≤ ∑ i ∈ I, ∫ s in t i.castSucc..t i.succ,
            prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s) :=
          Finset.sum_le_sum hbin_ge
      _ ≤ ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
            prof.d ^ 2 * Real.exp (-2 * prof.L s) * transportG (prof.κ s) :=
          Finset.sum_le_univ_sum_of_nonneg hbin_nn
  linarith [prof.hd_min, prof.hk_max]

/-- The certified per-code and capacity bounds from the bin certificates and the
code-to-profile bridge at the verified margin. -/
theorem theorem_2_capacity (p : RelayParams) {ε : ℝ} (hε : 0 ≤ ε)
    {N : ℕ} (hN : 0 < N) (t : Fin (N + 1) → ℝ) (ht0 : t 0 = 0)
    (ht_mono : ∀ i : Fin N, t i.castSucc < t i.succ)
    (I : Finset (Fin N)) (w κ_bin Lplus : Fin N → ℝ)
    (hw_pos : ∀ i ∈ I, 0 < w i) (hκ_nn : ∀ i ∈ I, 0 ≤ κ_bin i)
    (hL_pos : ∀ i ∈ I, 0 < Lplus i)
    (hL_cert : ∀ i ∈ I,
      Lplus i = Real.log (1 + t i.succ) ∨
        p.kMax ε < Lplus i ^ 2 / t i.succ + p.dMin ε * Real.exp (-Lplus i))
    (hbin_check : ∀ i ∈ I,
      let s_minus := p.dMin ε * Real.exp (-Lplus i)
      let s_plus := min (1 / (1 + t i.castSucc))
        (p.kMax ε * Real.exp (2 * κ_bin i) / (1 + p.kMax ε * t i.castSucc))
      p.beta ε + Real.sqrt (2 * p.S12 * (s_plus + w i) * (1 + s_plus / w i) * κ_bin i) <
        p.Phi (s_minus + w i) (w i))
    (hsum_cert : p.kMax ε - p.dMin ε <
      ∑ i ∈ I, (t i.succ - t i.castSucc) * p.dMin ε ^ 2 * Real.exp (-2 * Lplus i) *
        transportG (κ_bin i))
    (hcode_to_prof : ∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
      0 < n → (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0) →
      p.b - ε ≤ C.rateMI p.S12 p.S13 → Nonempty (CodeProfile p ε)) :
    (∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
      0 < n → (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * p.C0) → C.rateMI p.S12 p.S13 < p.b - ε) ∧
      Capacity p.S12 p.S13 p.C0 ≤ p.CEGN - ε / Real.log 2 :=
  capacity_bound_of_no_profile p
    (theorem_2_bin_reduction p hε hN t ht0 ht_mono I w κ_bin Lplus hw_pos hκ_nn hL_pos
      hL_cert hbin_check hsum_cert)
    hcode_to_prof

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
