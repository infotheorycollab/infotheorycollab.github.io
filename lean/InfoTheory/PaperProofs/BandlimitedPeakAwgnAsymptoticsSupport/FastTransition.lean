import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Crossing

/-! # Near-optimal transitions with fast tails, spectral slack and a small lattice sum -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- The deficit of a transition vanishes at both ends. -/
lemma window_small {g : ℝ → ℝ} (hc : Continuous g) {v : ℝ} (hv : v ^ 2 = 1) {l : Filter ℝ}
    (hl : ∀ r : ℝ, ∀ p : ℝ → Prop, (∀ᶠ t in l, p t) → ∀ᶠ a in l, ∀ t ∈ Icc (a - r) (a + r), p t)
    (hg : Tendsto g l (𝓝 v)) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ a in l, ∫ t in Icc (a - r) (a + r), (1 - g t ^ 2) ≤ ε := by
  have h1 : Tendsto (fun t => 1 - g t ^ 2) l (𝓝 0) := by
    have := (hg.pow 2).const_sub 1
    rwa [hv, sub_self] at this
  have h2 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * r) by positivity))
  filter_upwards [hl r _ h2] with a ha
  calc _ ≤ ∫ _t in Icc (a - r) (a + r), ε / (2 * r) :=
        setIntegral_mono_on (integrableOn_deficit hc _ _) continuous_const.integrableOn_Icc
          measurableSet_Icc fun t ht => (ha t ht).le
    _ = ε := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        field_simp; ring

lemma window_atBot (r : ℝ) (p : ℝ → Prop) (h : ∀ᶠ t in atBot, p t) :
    ∀ᶠ a in atBot, ∀ t ∈ Icc (a - r) (a + r), p t := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 h
  filter_upwards [eventually_le_atBot (N - r)] with a ha t ht
  exact hN t (by linarith [ht.2])

lemma window_atTop (r : ℝ) (p : ℝ → Prop) (h : ∀ᶠ t in atTop, p t) :
    ∀ᶠ a in atTop, ∀ t ∈ Icc (a - r) (a + r), p t := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N + r)] with a ha t ht
  exact hN t (by linarith [ht.1])

/-- Rescaling a tail bound to a standard form. -/
lemma tail_standard {β C lam a : ℝ} (hβ : 0 < β) (hC : 0 < C) (hlam : 0 < lam) :
    ∃ K : ℝ, 0 < K ∧ ∀ (y : ℝ → ℝ), (∀ t, |y t| ≤ 2) → ∀ t : ℝ,
      (|y t| ≤ 4 * tl β C (lam * t - a) ∨ |t| ≤ |a| / lam) → |y t| ≤ K / (1 + |t|) ^ 8 := by
  set q := 1 + |a| / lam + 1 / (lam * β) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨4 * C * q ^ 8 + 2 * q ^ 8, by positivity, fun y hy t ht => ?_⟩
  have hpos : 0 < (1 + |t|) ^ 8 := by positivity
  rw [le_div_iff₀ hpos]
  rcases ht with ht | ht
  · have h1 : 1 + |t| ≤ q * (1 + β * |lam * t - a|) := by
      have h2 : lam * |t| ≤ |lam * t - a| + |a| := by
        calc lam * |t| = |lam * t| := by rw [abs_mul, abs_of_pos hlam]
          _ = |(lam * t - a) + a| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      have h3 : |t| ≤ |lam * t - a| / lam + |a| / lam := by
        rw [← add_div, le_div_iff₀ hlam]; linarith
      have h4 : |lam * t - a| / lam = 1 / (lam * β) * (β * |lam * t - a|) := by field_simp
      have h5 : 0 ≤ β * |lam * t - a| := by positivity
      have h6 : 0 ≤ |a| / lam := by positivity
      have h7 : 0 ≤ 1 / (lam * β) := by positivity
      rw [hq]; nlinarith
    have h8 : tl β C (lam * t - a) * (1 + |t|) ^ 8 ≤ C * q ^ 8 := by
      unfold tl
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc C * (1 + |t|) ^ 8 ≤ C * (q * (1 + β * |lam * t - a|)) ^ 8 := by gcongr
        _ = _ := by ring
    have h9 : |y t| * (1 + |t|) ^ 8 ≤ 4 * tl β C (lam * t - a) * (1 + |t|) ^ 8 := by gcongr
    have : 0 ≤ 2 * q ^ 8 := by positivity
    nlinarith
  · have h1 : 1 + |t| ≤ q := by
      have : 0 ≤ 1 / (lam * β) := by positivity
      rw [hq]; linarith
    have h2 : |y t| * (1 + |t|) ^ 8 ≤ 2 * q ^ 8 := by
      have := hy t
      gcongr
    have : 0 ≤ 4 * C * q ^ 8 := by positivity
    linarith

/-- Near-optimal transitions of type strictly below `π` with tails `O(|t|^{-8})`. -/
lemma exists_fast {τ : ℝ} (hτ : 0 < τ) : ∃ (g : ℝ → ℝ) (κ K : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < K ∧
    IsBernstein ((1 - κ) * Real.pi) g ∧ (∀ t, |g t| ≤ 1) ∧ Integrable (fun t => 1 - g t ^ 2) ∧
    ∫ t, (1 - g t ^ 2) ≤ transitionCost + τ ∧ (∀ t ≤ 0, |g t + 1| ≤ K / (1 + |t|) ^ 8) ∧
    ∀ t, 0 ≤ t → |g t - 1| ≤ K / (1 + |t|) ^ 8 := by
  set D := transitionCost with hD
  have hD0 : 0 < D := transitionCost_pos
  obtain ⟨-, ⟨g₀, hg₀, hi₀, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt transitionCosts_nonempty (show sInf transitionCosts < D + τ / 8 by
      rw [show sInf transitionCosts = D from rfl]; linarith)
  have hc₀ := hg₀.bernstein.continuous
  set κ := min (1 / 4) (τ / (16 * (D + τ))) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκD : κ * (D + τ) ≤ τ / 16 := by
    calc κ * (D + τ) ≤ τ / (16 * (D + τ)) * (D + τ) := by gcongr; exact min_le_right _ _
      _ = τ / 16 := by field_simp
  obtain ⟨β, C, hβ, hC, H⟩ := blend hκ0
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∫ t, tlOff β C r t < τ / 144 :=
    ((eventually_gt_atTop 0).and ((tendsto_integral_tlOff hβ hC.le).eventually
      (gt_mem_nhds (by positivity)))).exists
  have hneg := hg₀.atBot.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
  have hpos := hg₀.atTop.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨a, ha1, ha2, ha3⟩ := ((window_small hc₀ (by norm_num) window_atBot hg₀.atBot hr0
    (show 0 < τ / 16 by positivity)).and ((window_atBot r _ hneg).and
      (eventually_le_atBot (-r)))).exists
  obtain ⟨b, hb1, hb2, hb3⟩ := ((window_small hc₀ (by norm_num) window_atTop hg₀.atTop hr0
    (show 0 < τ / 16 by positivity)).and ((window_atTop r _ hpos).and
      (eventually_ge_atTop r))).exists
  obtain ⟨f, hfB, hf1, hfL, hfR, hcost⟩ := H g₀ a b r hg₀.bernstein hg₀.bound hr0.le
    (by linarith) (fun t ht => (ha2 t ht).le) (fun t ht => (hb2 t ht).le)
  obtain ⟨-, -, h3, h4⟩ := glued_cost hκ0.le hβ hC.le hc₀ hfB hf1 hfL hfR hcost
  have hfcost : ∫ t, (1 - f t ^ 2) ≤ D + 3 * τ / 8 := by
    have h5 : ∫ t in Icc (a - r) (b + r), (1 - g₀ t ^ 2) ≤ ∫ t, (1 - g₀ t ^ 2) :=
      setIntegral_le_integral hi₀ (Eventually.of_forall (deficit_nonneg hg₀.bound))
    linarith
  set lam := (1 - κ) / (1 + κ) with hlam
  have h1κ : 0 < 1 + κ := by linarith
  have h2κ : 0 < 1 - κ := by linarith
  have hlam0 : 0 < lam := by positivity
  obtain ⟨K₁, hK₁, T₁⟩ := tail_standard (a := a) hβ hC hlam0
  obtain ⟨K₂, hK₂, T₂⟩ := tail_standard (a := b) hβ hC hlam0
  have hfb := fun t => abs_le.1 (hf1 t)
  refine ⟨fun t => f (lam * t), κ, K₁ + K₂, hκ0, by linarith, by positivity, ?_, fun t => hf1 _,
    h3.comp_mul_left' hlam0.ne', ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h := hfB.comp_affine hlam0.le 0
    have e : lam * ((1 + κ) * Real.pi) = (1 - κ) * Real.pi := by rw [hlam]; field_simp
    rw [e] at h; simpa using h
  · rw [Measure.integral_comp_mul_left (fun t => 1 - f t ^ 2), smul_eq_mul,
      abs_of_pos (inv_pos.2 hlam0), hlam, inv_div, div_mul_eq_mul_div, div_le_iff₀ h2κ]
    have h6 : (1 + κ) * ∫ t, (1 - f t ^ 2) ≤ (1 + κ) * (D + 3 * τ / 8) := by gcongr
    nlinarith
  · have h7 := T₁ (fun t => f (lam * t) + 1)
      (fun t => abs_le.2 ⟨by linarith [(hfb (lam * t)).1], by linarith [(hfb (lam * t)).2]⟩) t (by
        rcases le_or_gt (lam * t) a with h | h
        · exact Or.inl (hfL _ h)
        · right
          rw [abs_of_nonpos ht, le_div_iff₀ hlam0, abs_of_nonpos (by linarith)]; nlinarith)
    refine h7.trans ?_
    gcongr; linarith
  · have h7 := T₂ (fun t => f (lam * t) - 1)
      (fun t => abs_le.2 ⟨by linarith [(hfb (lam * t)).1], by linarith [(hfb (lam * t)).2]⟩) t (by
        rcases le_or_gt b (lam * t) with h | h
        · exact Or.inl (hfR _ h)
        · right
          rw [abs_of_nonneg ht, le_div_iff₀ hlam0, abs_of_nonneg (by linarith)]; nlinarith)
    refine h7.trans ?_
    gcongr; linarith

/-- Some translate of the integer lattice samples a nonnegative integrable function with sum at
most its integral. -/
lemma exists_shift {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t) (hi : Integrable h) :
    ∃ θ ∈ Ioc (0 : ℝ) 1, ∀ F : Finset ℤ, ∑ k ∈ F, h (θ + k) ≤ ∫ t, h t := by
  set μ := (volume : Measure ℝ).restrict (Ioc 0 1) with hμ
  have hμP : IsProbabilityMeasure μ := ⟨by simp [hμ]⟩
  set Φ : ℝ → ℝ≥0∞ := fun θ => ∑' k : ℤ, ENNReal.ofReal (h (θ + k)) with hΦ
  have hm : ∀ k : ℤ, Measurable fun θ : ℝ => ENNReal.ofReal (h (θ + k)) := fun k =>
    (hc.comp (continuous_id.add continuous_const)).measurable.ennreal_ofReal
  have hΦm : Measurable Φ := Measurable.tsum hm
  have hI : ∫⁻ θ, Φ θ ∂μ = ENNReal.ofReal (∫ t, h t) := by
    rw [lintegral_tsum fun k => (hm k).aemeasurable]
    have h1 := hi.hasSum_intervalIntegral_comp_add_int
    have h2 : ∀ k : ℤ, ∫⁻ θ, ENNReal.ofReal (h (θ + k)) ∂μ
        = ENNReal.ofReal (∫ θ in (0 : ℝ)..1, h (θ + k)) := fun k => by
      rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
      · exact (hi.comp_add_right (k : ℝ)).integrableOn
      · exact Eventually.of_forall fun θ => h0 _
    simp_rw [h2]
    rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k =>
      intervalIntegral.integral_nonneg zero_le_one fun θ _ => h0 _) h1.summable]
  have hset : ∃ θ ∈ Ioc (0 : ℝ) 1, Φ θ ≤ ENNReal.ofReal (∫ t, h t) := by
    by_contra hcon
    push_neg at hcon
    have h3 : ∀ᵐ θ ∂μ, ENNReal.ofReal (∫ t, h t) < Φ θ :=
      (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hcon)
    have h4 : ∫⁻ _θ, ENNReal.ofReal (∫ t, h t) ∂μ < ∫⁻ θ, Φ θ ∂μ :=
      lintegral_strict_mono (IsProbabilityMeasure.ne_zero μ) hΦm.aemeasurable (by simp) h3
    rw [hI] at h4
    simp at h4
  obtain ⟨θ, hθ, hle⟩ := hset
  refine ⟨θ, hθ, fun F => ?_⟩
  have h5 : ENNReal.ofReal (∑ k ∈ F, h (θ + k)) ≤ ENNReal.ofReal (∫ t, h t) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => h0 _]
    exact (ENNReal.sum_le_tsum F).trans hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0)).1 h5

/-- **The transition used by the codes.** -/
theorem exists_code_transition {τ : ℝ} (hτ : 0 < τ) :
    ∃ (g : ℝ → ℝ) (κ K : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < K ∧
      IsBernstein ((1 - κ) * Real.pi) g ∧ (∀ t, |g t| ≤ 1) ∧
      (∀ F : Finset ℤ, ∑ k ∈ F, (1 - g k ^ 2) ≤ transitionCost + τ) ∧
      (∀ t < 0, |g t + 1| ≤ K / (1 + |t|) ^ 8) ∧ ∀ t, 0 ≤ t → |g t - 1| ≤ K / (1 + |t|) ^ 8 := by
  obtain ⟨g, κ, K, hκ0, hκ1, hK, hB, hb, hi, hcost, hL, hR⟩ := exists_fast hτ
  obtain ⟨θ, hθ, hsum⟩ := exists_shift (continuous_deficit hB.continuous) (deficit_nonneg hb) hi
  have hshift : ∀ t : ℝ, K / (1 + |θ + t|) ^ 8 ≤ 2 ^ 8 * K / (1 + |t|) ^ 8 := fun t => by
    have h1 : 1 + |t| ≤ 2 * (1 + |θ + t|) := by
      have h2 : |t| ≤ |θ + t| + |θ| := by
        calc |t| = |(θ + t) - θ| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      rw [abs_of_pos hθ.1] at h2
      linarith [hθ.2, abs_nonneg (θ + t)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc K * (1 + |t|) ^ 8 ≤ K * (2 * (1 + |θ + t|)) ^ 8 := by gcongr
      _ = _ := by ring
  refine ⟨fun t => g (θ + t), κ, (2 ^ 8 + 2 * 2 ^ 8) * (K + 1), hκ0, hκ1, by positivity, ?_,
    fun t => hb _, fun F => (hsum F).trans hcost, fun t ht => ?_, fun t ht => ?_⟩
  · have h := hB.comp_affine zero_le_one θ
    rw [one_mul] at h
    convert h using 2 with t
    ring
  · rcases le_or_gt (θ + t) 0 with h | h
    · refine (hL _ h).trans ((hshift t).trans ?_)
      gcongr <;> first | linarith | norm_num
    · have h1 : |g (θ + t) + 1| ≤ 2 := by
        have := abs_le.1 (hb (θ + t)); exact abs_le.2 ⟨by linarith, by linarith⟩
      refine h1.trans ?_
      have h2 : |t| ≤ 1 := by rw [abs_of_neg ht]; linarith [hθ.2]
      rw [le_div_iff₀ (by positivity)]
      calc 2 * (1 + |t|) ^ 8 ≤ 2 * 2 ^ 8 := by gcongr; linarith
        _ ≤ _ := by nlinarith
  · refine (hR _ (by linarith [hθ.1])).trans ((hshift t).trans ?_)
    gcongr <;> first | linarith | norm_num

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
