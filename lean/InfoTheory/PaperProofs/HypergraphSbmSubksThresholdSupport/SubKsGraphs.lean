import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.DivergingDegree
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.LargeDegree

/-! Weak recovery below the Kesten--Stigum bound on graphs, for every number of communities at
least five and exactly balanced labels. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q : ℕ}

theorem monoFrac_two : monoFrac q 2 = (q : ℝ)⁻¹ := by simp [monoFrac]

/-- Finite comparison: the balanced model on `N` vertices with average edge probability `z` and
signal `δ` carries, up to the probability that no balanced copy exists, at most the information
of the i.i.d. model on `n` vertices in the parametrization of the formula. -/
theorem balanced_le_of_formula {n N : ℕ} (hq : 2 ≤ q) {z δ ρ B : ℝ} (hn0 : (0 : ℝ) < n)
    (hz0 : 0 < z) (hzq : z * q ≤ 1) (hδ0 : 0 ≤ δ) (hρ0 : 0 < ρ)
    (hsig : δ ^ 2 * n < z * (1 - z) * ρ) (hρn : ρ ≤ n * z)
    (hform : sbmInfo 2 (iidPrior n q) (rmvIn q ρ (n * z) n) (rmvOut q ρ (n * z) n) / n ≤ B) :
    (1 - noCopyProb n N q) * sbmInfo 2 (balancedPrior N q) (z + δ * (q - 1)) (z - δ) ≤ B * n ∧
      0 ≤ B := by
  have hq0 : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) ≤ q - 1 := by linarith
  have hz1 : z < 1 := by
    have h1 : z * 2 ≤ z * q := mul_le_mul_of_nonneg_left hqR hz0.le
    linarith
  have hDz : (n : ℝ) * z / n = z := by field_simp
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = Real.sqrt (n * z * (1 - z)) / n * Real.sqrt ρ := ⟨_, rfl⟩
  have hin : rmvIn q ρ (n * z) n = z + δ' * (q - 1) := by unfold rmvIn; rw [hDz, hδ']; ring
  have hout : rmvOut q ρ (n * z) n = z - δ' := by unfold rmvOut; rw [hDz, hδ']
  have hδ'0 : 0 ≤ δ' := by rw [hδ']; positivity
  have hδ'sq : δ' ^ 2 = z * (1 - z) * ρ / n := by
    rw [hδ', mul_pow, div_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hn0.le hz0.le) (by linarith)),
      Real.sq_sqrt hρ0.le]
    field_simp
  clear hδ'
  have hδδ : δ < δ' := by
    refine lt_of_pow_lt_pow_left₀ 2 hδ'0 ?_
    rw [hδ'sq, lt_div_iff₀ hn0]
    exact hsig
  have hδ'z : δ' ≤ z := by
    refine le_of_sq_le_sq ?_ hz0.le
    rw [hδ'sq, div_le_iff₀ hn0]
    have h2 : z * (1 - z) * ρ ≤ z * ρ := by
      have h3 : 0 ≤ z * z * ρ := (mul_pos (mul_pos hz0 hz0) hρ0).le
      have h4 : z * (1 - z) * ρ = z * ρ - z * z * ρ := by ring
      linarith
    have h5 : z * ρ ≤ z * (n * z) := mul_le_mul_of_nonneg_left hρn hz0.le
    have h6 : z ^ 2 * n = z * (n * z) := by ring
    linarith
  have hup : z + δ' * (q - 1) ≤ 1 := by
    have h1 : δ' * (q - 1) ≤ z * (q - 1) := mul_le_mul_of_nonneg_right hδ'z hq1
    have h2 : z * (q - 1) = z * q - z := by ring
    linarith
  have hx1 : z + δ * (q - 1) ≤ 1 := by
    have h1 : δ * (q - 1) ≤ δ' * (q - 1) := mul_le_mul_of_nonneg_right hδδ.le hq1
    linarith
  have hx0 : 0 ≤ z + δ * (q - 1) := add_nonneg hz0.le (mul_nonneg hδ0 hq1)
  have hx0' : 0 ≤ z + δ' * (q - 1) := add_nonneg hz0.le (mul_nonneg hδ'0 hq1)
  have hI0 : 0 ≤ sbmInfo 2 (iidPrior n q) (z + δ' * (q - 1)) (z - δ') := by
    refine chanInfo_nonneg (fun σ => by unfold iidPrior; positivity) (iidPrior_sum hq0) ?_
    exact fun σ G hG => condLaw_nonneg' hx0' hup (by linarith) (by linarith) σ hG
  rw [hin, hout] at hform
  refine ⟨?_, (div_nonneg hI0 hn0.le).trans hform⟩
  exact ((sbmInfo_balanced_le_iid (n := n) (N := N) (d := 2) hq0 hx0 hx1 (by linarith)
    (by linarith)).trans (sbmInfo_mono_signal (fun σ => by unfold iidPrior; positivity) hδ0 hδδ
      hq1 (by linarith) hup)).trans ((div_le_iff₀ hn0).mp hform)

/-- The signal condition in terms of the degree parameters. -/
theorem signal_condition {c s K₀ ρ m x : ℝ} (hc : 0 < c) (hm : 0 < m) (hs : s ^ 2 = c * K₀)
    (h : K₀ * x < ρ * (m - c)) : (s / m) ^ 2 * x < c / m * (1 - c / m) * ρ := by
  have e1 : (s / m) ^ 2 * x = c * (K₀ * x) / m ^ 2 := by rw [div_pow, hs]; ring
  have e2 : c / m * (1 - c / m) * ρ = c * (ρ * (m - c)) / m ^ 2 := by field_simp
  rw [e1, e2]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hc) (by positivity)

/-- Balanced graphs of large bounded degree inherit the bound of the diverging-degree formula at
any ratio `ρ > K₀ (1 + η)`, up to the factor `1 + η`. -/
theorem entropy_liminf_ge (hF : DivergingDegreeFormula q) (hq : 2 ≤ q) {K₀ ρ η t ε : ℝ}
    (hK : 0 < K₀) (hη : 0 < η) (hρ : K₀ * (1 + η) < ρ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∀ᶠ s in atTop, 0 < ksBackground 2 K₀ s ∧
      Real.log q - (1 + η) * (rmvPotential q ρ t + ε) ≤
        liminf (entropyRate 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s)
          (ksBackground 2 K₀ s)) atTop := by
  have hq0 : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  obtain ⟨M, hM⟩ := hF.uniform hρ0 ht hε
  filter_upwards [eventually_gt_atTop (max 1 (K₀ * (M + ρ + 1)))] with s hs
  have hs1 : 1 < s := (le_max_left _ _).trans_lt hs
  have hs2 : K₀ * (M + ρ + 1) < s := (le_max_right _ _).trans_lt hs
  have hs0 : 0 < s := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = s ^ 2 / K₀ := ⟨_, rfl⟩
  have hsc : s ^ 2 = c * K₀ := by rw [hc]; field_simp
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcs : (M + ρ + 1) * s < c := by
    rw [hc, lt_div_iff₀ hK]
    have h1 := mul_lt_mul_of_pos_right hs2 hs0
    have h2 : (M + ρ + 1) * s * K₀ = K₀ * (M + ρ + 1) * s := by ring
    have h3 : s ^ 2 = s * s := by ring
    linarith
  have hcs' : M + ρ + 1 < c := by
    have h1 : (M + ρ + 1) * 1 ≤ (M + ρ + 1) * s :=
      mul_le_mul_of_nonneg_left hs1.le (by linarith)
    linarith
  have hcM : (M : ℝ) ≤ c := by linarith
  have hcρ : ρ ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hb : ksBackground 2 K₀ s = c - s := by unfold ksBackground; rw [hc]; norm_num
  have hb0 : 0 < c - s := by
    have h1 : (1 : ℝ) * s ≤ (M + ρ + 1) * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    linarith
  have ha : withinDegree 2 q (ksBackground 2 K₀ s) s = c + s * (q - 1) := by
    unfold withinDegree; rw [hb, monoFrac_two, div_inv_eq_mul]; ring
  rw [ha, hb]
  refine ⟨hb0, ?_⟩
  have ha0 : 0 ≤ c + s * (q - 1) := add_nonneg hc0.le (mul_nonneg hs0.le (by linarith))
  have hbd := entropyRate_bounds hq le_rfl ha0 hb0.le
  refine le_liminf_of_forall_eps (hbd.mono fun _ h => h.2) fun ζ hζ => ?_
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hdiv : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsig : ∀ᶠ N : ℕ in atTop, K₀ * ((1 + η) * N) < ρ * ((N : ℝ) - 1 - c) := by
    have hg : 0 < ρ - K₀ * (1 + η) := by linarith
    filter_upwards [hdiv.eventually_gt_atTop (ρ * (1 + c) / (ρ - K₀ * (1 + η)))] with N hN
    rw [div_lt_iff₀ hg] at hN
    have e : (N : ℝ) * (ρ - K₀ * (1 + η)) = ρ * N - K₀ * ((1 + η) * N) := by ring
    have e2 : ρ * ((N : ℝ) - 1 - c) = ρ * N - ρ * (1 + c) := by ring
    linarith
  filter_upwards [hsig, (noCopyProb_tendsto hq0 hη).eventually
      (eventually_lt_nhds (show (0 : ℝ) < ζ / (2 * (Real.log q + 1)) by positivity)),
    (log_card_rate hq).eventually
      (eventually_gt_nhds (show Real.log q - ζ / 2 < Real.log q by linarith)),
    hdiv.eventually_ge_atTop (c * (M + q + 1) + 2), hbd] with N hN1 hN2 hN3 hN4 hN5
  have hcMq : c * (M + q + 1) = c * M + c * q + c := by ring
  have hcM0 : 0 ≤ c * M := mul_nonneg hc0.le hM0
  have hcq0 : 0 ≤ c * q := mul_nonneg hc0.le (by linarith)
  have hN0 : (0 : ℝ) < N := by linarith
  have hNp : (0 : ℝ) < N - 1 := by linarith
  have hN1' : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun h => by rw [h] at hN0; simp at hN0
  have hslot : slotDegree N 2 = (N : ℝ) - 1 := by
    unfold slotDegree; rw [Nat.choose_one_right, Nat.cast_sub hN1']; simp
  have hnN : (N : ℝ) ≤ (N + ⌊η * N⌋₊ : ℕ) := by rw [Nat.cast_add]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hn1 : ((N + ⌊η * N⌋₊ : ℕ) : ℝ) ≤ (1 + η) * N := by
    have := Nat.floor_le (show 0 ≤ η * (N : ℝ) by positivity)
    push_cast; linarith
  generalize N + ⌊η * N⌋₊ = n at hnN hn1 hN2
  have hn0 : (0 : ℝ) < n := hN0.trans_le hnN
  have hx : (c + s * (q - 1)) / slotDegree N 2 = c / ((N : ℝ) - 1) + s / ((N : ℝ) - 1) * (q - 1) := by
    rw [hslot]; ring
  have hy : (c - s) / slotDegree N 2 = c / ((N : ℝ) - 1) - s / ((N : ℝ) - 1) := by rw [hslot]; ring
  have hent : entropyRate 2 q (c + s * (q - 1)) (c - s) N = labelEntropy N q 2
      (c / ((N : ℝ) - 1) + s / ((N : ℝ) - 1) * (q - 1)) (c / ((N : ℝ) - 1) - s / ((N : ℝ) - 1)) / N := by
    unfold entropyRate; rw [hx, hy]
  have hz0 : 0 < c / ((N : ℝ) - 1) := div_pos hc0 hNp
  have hDc : c ≤ n * (c / ((N : ℝ) - 1)) := by
    rw [mul_div_assoc', le_div_iff₀ hNp, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hc0.le
  have hDM : n * (c / ((N : ℝ) - 1)) * M ≤ n := by
    have h1 : c / ((N : ℝ) - 1) * M ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hNp]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
    have h3 : n * (c / ((N : ℝ) - 1)) * M = n * (c / ((N : ℝ) - 1) * M) := by ring
    linarith
  obtain ⟨hmain, hB0⟩ := balanced_le_of_formula (N := N) (δ := s / ((N : ℝ) - 1)) hq hn0 hz0
    (by rw [div_mul_eq_mul_div, div_le_one hNp]; linarith) (div_nonneg hs0.le hNp.le) hρ0
    (signal_condition hc0 hNp hsc ((mul_le_mul_of_nonneg_left hn1 hK.le).trans_lt hN1))
    (hcρ.trans hDc) (hM n _ (hcM.trans hDc) hDM)
  rw [sbmInfo_balanced hq0] at hmain
  rw [hent] at hN5 ⊢
  have hcardle := log_card_balanced_le hq0 N
  have hPnn : 0 ≤ noCopyProb n N q :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  generalize labelEntropy N q 2 _ _ = H at hmain hN5 ⊢
  generalize Real.log (balancedLabelings N q).card = C at hmain hN3 hcardle
  generalize noCopyProb n N q = P at hmain hN2 hPnn
  generalize rmvPotential q ρ t + ε = B at hmain hB0 ⊢
  have hH0 : 0 ≤ H := by
    have := mul_nonneg hN5.1 hN0.le
    rwa [div_mul_cancel₀ _ hN0.ne'] at this
  have h2 : B * n ≤ B * ((1 + η) * N) := mul_le_mul_of_nonneg_left hn1 hB0
  have h3 : P * (C - H) ≤ P * (N * Real.log q) := mul_le_mul_of_nonneg_left (by linarith) hPnn
  have h4 : (Real.log q - ζ / 2) * N < C := (lt_div_iff₀ hN0).mp hN3
  have h5 : P * Real.log q ≤ ζ / 2 := by
    have h6 : P * (2 * (Real.log q + 1)) < ζ := (lt_div_iff₀ (by positivity)).mp hN2
    have h7 : P * (2 * (Real.log q + 1)) = 2 * (P * Real.log q) + 2 * P := by ring
    linarith
  have h8 : P * Real.log q * N ≤ ζ / 2 * N := mul_le_mul_of_nonneg_right h5 hN0.le
  have e1 : (1 - P) * (C - H) = C - H - P * (C - H) := by ring
  have e2 : P * (N * Real.log q) = P * Real.log q * N := by ring
  rw [le_div_iff₀ hN0]
  have e3 : (Real.log q - (1 + η) * B - ζ) * N =
      (Real.log q - ζ / 2) * N - B * ((1 + η) * N) - ζ / 2 * N := by ring
  rw [e3]
  linarith

/-- A single value of the Gaussian information below the Kesten--Stigum quadratic gives
recovery below the threshold at large bounded degree. -/
theorem weakRecovery_of_gap (hF : DivergingDegreeFormula q) (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    (hgap : Real.log q - gaussianEntropy q (q * t) < (q - 1) * t / 2 - (q - 1) * t ^ 2 / 4) :
    ∃ K₁ < 1, 0 < K₁ ∧ ∀ K₀, K₁ < K₀ → K₀ < 1 →
      ∀ᶠ s in atTop, WeakRecovery 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s)
        (ksBackground 2 K₀ s) := by
  set J := Real.log q - gaussianEntropy q (q * t) with hJ
  let g : ℝ → ℝ := fun θ => (1 + θ) * (J + (q - 1) * (1 + 2 * θ - t) ^ 2 / (4 * (1 + 2 * θ)) + θ) -
    (1 - θ) * (q - 1) / 4
  have hgc : ContinuousAt g 0 := by
    have : (4 : ℝ) * (1 + 2 * 0) ≠ 0 := by norm_num
    fun_prop (disch := assumption)
  have hg0 : g 0 < 0 := by simp only [g]; ring_nf; ring_nf at hgap; linarith
  have hev := (hgc.eventually (eventually_lt_nhds hg0)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨θ, hθg, hθ⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hq1 : (1 : ℝ) ≤ q - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  refine ⟨1 - θ, by linarith [hθ.1], by linarith [hθ.2], fun K₀ h1 h2 => ?_⟩
  have hK : 0 < K₀ := by linarith [hθ.2]
  have hρ : K₀ * (1 + θ) < 1 + 2 * θ := by nlinarith [hθ.1]
  have hE := entropy_liminf_ge hF hq hK hθ.1 hρ ht.le hθ.1
  set A := (1 + θ) * (rmvPotential q (1 + 2 * θ) t + θ) with hA
  have hL : A < limitRate 2 q K₀ := by
    have e : limitRate 2 q K₀ = K₀ * (q - 1) / 4 := by unfold limitRate; norm_num
    have e2 : g θ = A - (1 - θ) * (q - 1) / 4 := rfl
    rw [e]
    nlinarith
  filter_upwards [hE, (likelihoodRate_tendsto hq le_rfl hK).eventually (eventually_gt_nhds hL),
    eventually_gt_atTop 0] with s h3 h4 h5
  refine weakRecovery_of_entropy hq le_rfl ?_ h3.1 ?_
  · unfold withinDegree
    rw [monoFrac_two, div_inv_eq_mul]
    have := h3.1
    positivity
  · linarith [h3.2]

/-- **Recovery below the Kesten--Stigum bound for every `q ≥ 5`.** For exactly balanced labels
there is `K_q < 1` such that, at every ratio in `(K_q, 1)`, weak recovery is possible on graphs of
every sufficiently large bounded degree. The mutual-information formula for diverging degree is
used only for `5 ≤ q ≤ 10`. -/
theorem weakRecovery_subKS_graphs (h5 : 5 ≤ q) (hF : q ≤ 10 → DivergingDegreeFormula q) :
    ∃ K₁ < 1, 0 < K₁ ∧ ∀ K₀, K₁ < K₀ → K₀ < 1 → ∀ᶠ s in atTop,
      ksRatio 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) = K₀ ∧
        WeakRecovery 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) := by
  have key : ∃ K₁ < 1, 0 < K₁ ∧ ∀ K₀, K₁ < K₀ → K₀ < 1 → ∀ᶠ s in atTop,
      WeakRecovery 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) := by
    by_cases h10 : q ≤ 10
    · obtain ⟨t, ht, hgap⟩ := gaussian_gap h5 h10
      exact weakRecovery_of_gap (hF h10) (by omega) ht hgap
    · have h11 : (11 : ℝ) ≤ q := by exact_mod_cast (by omega : 11 ≤ q)
      have hlog0 : 0 < Real.log q := Real.log_pos (by linarith)
      refine ⟨2 * (2 : ℕ) * ((2 - 1 : ℕ) : ℝ) * Real.log q / ((q : ℝ) ^ (2 - 1) - 1), ?_, ?_,
        fun K₀ h1 _ => weakRecovery_of_limitRate (by omega) le_rfl h1⟩
      · norm_num
        rw [div_lt_one (by linarith)]
        have h1 : Real.log q ≤ Real.log 11 + (q / 11 - 1) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q / 11 by positivity)
          rw [Real.log_div (by positivity) (by norm_num)] at this
          linarith
        have h2 : Real.log 11 < 5 / 2 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 2 by norm_num) 8
          refine lt_of_lt_of_le ?_ h
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      · norm_num
        exact div_pos (by linarith) (by linarith)
  obtain ⟨K₁, h1, h0, h⟩ := key
  refine ⟨K₁, h1, h0, fun K₀ h2 h3 => ?_⟩
  filter_upwards [h K₀ h2 h3, eventually_gt_atTop 0] with s h4 h5
  exact ⟨ksRatio_ksBackground (by omega) le_rfl (h0.trans h2) h5, h4⟩

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
