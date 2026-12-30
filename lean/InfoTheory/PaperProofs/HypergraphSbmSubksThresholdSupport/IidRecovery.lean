import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.GraphOverlap
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.SubKsGraphs

/-! Weak recovery on graphs with i.i.d. uniform labels: the information criterion with an explicit
overlap, and recovery below the Kesten--Stigum bound for every number of communities at least
five. The edge probabilities are `a / N n` and `b / N n` for any sequence with `N n / n → 1`, which
covers both `N n = n` and `N n = n - 1`. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q : ℕ}

/-- Weak recovery on graphs with i.i.d. uniform labels and edge probabilities `a / N n` inside
and `b / N n` between communities. -/
def IidWeakRecovery (q : ℕ) (N : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∃ δ > 0, ∃ T : ∀ n, Estimator n q, 1 / (q : ℝ) + δ ≤
    liminf (fun n => priorOverlap 2 (iidPrior n q) (a / N n) (b / N n) (T n)) atTop

theorem iidPrior_nonneg (n q : ℕ) (σ : Fin n → Fin q) : 0 ≤ iidPrior n q σ := by
  unfold iidPrior; positivity

theorem normalizer_tendsto {N : ℕ → ℝ} (hN : Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1)) :
    Tendsto N atTop atTop := by
  have h := hN.pos_mul_atTop one_pos (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Bernoulli divergence at vanishing probabilities, for a general normalizer. -/
theorem bernoulliKL_rate_general {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {x c : ℝ} (hx : 0 < x) :
    Tendsto (fun n => N n * bernoulliKL (x / N n) (c / N n)) atTop
      (𝓝 (x * Real.log (x / c) + (c - x))) := by
  have h1 (t : ℝ) : Tendsto (fun n => N n * Real.log (1 - t / N n)) atTop (𝓝 (-t)) := by
    refine ((Real.tendsto_mul_log_one_add_div_atTop (-t)).comp hN).congr fun n => ?_
    simp only [Function.comp_apply, neg_div, sub_eq_add_neg]
  have h2 : Tendsto (fun n => 1 - x / N n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hN)
  have h3 := (tendsto_const_nhds (x := x * Real.log (x / c))).add (h2.mul ((h1 x).sub (h1 c)))
  rw [show x * Real.log (x / c) + (1 - 0) * (-x - -c) = x * Real.log (x / c) + (c - x) by ring]
    at h3
  refine h3.congr' ?_
  filter_upwards [hN.eventually_gt_atTop x, hN.eventually_gt_atTop c] with n hnx hnc
  have hn : 0 < N n := hx.trans hnx
  have e1 : (0 : ℝ) < 1 - x / N n := sub_pos.mpr ((div_lt_one hn).mpr hnx)
  have e2 : (0 : ℝ) < 1 - c / N n := sub_pos.mpr ((div_lt_one hn).mpr hnc)
  unfold bernoulliKL
  rw [Real.log_div e1.ne' e2.ne', div_div_div_cancel_right₀ hn.ne']
  field_simp

/-- Relative entropy of the i.i.d. model, in closed form up to the mutual information. -/
theorem iidDivergence_eq {n : ℕ} (hq : 0 < q) {x y z : ℝ} (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y)
    (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1) :
    priorDivergence 2 (iidPrior n q) x y z = (n.choose 2 : ℝ) *
      ((q : ℝ)⁻¹ * bernoulliKL x z + (1 - (q : ℝ)⁻¹) * bernoulliKL y z) -
        sbmInfo 2 (iidPrior n q) x y := by
  rw [priorDivergence_eq _ (iidPrior_nonneg n q) hx hx1 hy hy1 hz hz1]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ slots n 2, ∑ σ : Fin n → Fin q,
      iidPrior n q σ * bernoulliKL (edgeProb x y σ e) z =
      (q : ℝ)⁻¹ * bernoulliKL x z + (1 - (q : ℝ)⁻¹) * bernoulliKL y z := by
    intro e he
    have h3 (σ : Fin n → Fin q) : iidPrior n q σ * bernoulliKL (edgeProb x y σ e) z =
        (if Monochromatic σ e then iidPrior n q σ else 0) * (bernoulliKL x z - bernoulliKL y z) +
          iidPrior n q σ * bernoulliKL y z := by
      unfold edgeProb; split_ifs <;> ring
    simp only [h3]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, iid_mono_prob hq he,
      iidPrior_sum hq]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  simp [slots, Finset.card_powersetCard]

theorem meanDegree_two (a b : ℝ) : meanDegree 2 q a b = (q : ℝ)⁻¹ * a + (1 - (q : ℝ)⁻¹) * b := by
  unfold meanDegree; rw [monoFrac_two]

/-- The edge divergence per vertex converges to the likelihood rate. -/
theorem iid_edge_rate (hq : 2 ≤ q) {N : ℕ → ℝ}
    (hN : Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n.choose 2 : ℝ) *
      ((q : ℝ)⁻¹ * bernoulliKL (a / N n) (meanDegree 2 q a b / N n) +
        (1 - (q : ℝ)⁻¹) * bernoulliKL (b / N n) (meanDegree 2 q a b / N n)) / n) atTop
      (𝓝 (likelihoodRate 2 q a b)) := by
  have hN' := normalizer_tendsto hN
  set c := meanDegree 2 q a b with hc
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / N n) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / n) atTop (𝓝 1) := by
      have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have h4 := h2.div hN one_ne_zero
    rw [div_one] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ this]
  have h5 := (h1.div_const 2).mul
    (((bernoulliKL_rate_general hN' (c := c) ha).const_mul (q : ℝ)⁻¹).add
      ((bernoulliKL_rate_general hN' (c := c) hb).const_mul (1 - (q : ℝ)⁻¹)))
  have hval : 1 / 2 * ((q : ℝ)⁻¹ * (a * Real.log (a / c) + (c - a)) +
      (1 - (q : ℝ)⁻¹) * (b * Real.log (b / c) + (c - b))) = likelihoodRate 2 q a b := by
    unfold likelihoodRate
    rw [← hc, monoFrac_two]
    have h6 : (q : ℝ)⁻¹ * (c - a) + (1 - (q : ℝ)⁻¹) * (c - b) = 0 := by
      rw [hc, meanDegree_two]; ring
    push_cast
    linear_combination h6 / 2
  rw [hval] at h5
  refine h5.congr' ?_
  filter_upwards [hN'.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h7 h8
  have h9 : (n : ℝ) ≠ 0 := by exact_mod_cast h8.ne'
  have h10 := h7.ne'
  rw [Nat.cast_choose_two]
  field_simp

/-- **Information criterion on graphs with i.i.d. labels, with an explicit overlap.** If the
information per vertex is eventually at most `B < L`, a posterior draw has asymptotic expected
overlap at least `1 / q + c (L - B) / ((a - b)² (1 - 1 / (2 q)))`. -/
theorem iid_overlap_of_information (hq : 2 ≤ q) {N : ℕ → ℝ}
    (hN : Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1)) {a b B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b)
    (hB : ∀ᶠ n : ℕ in atTop, sbmInfo 2 (iidPrior n q) (a / N n) (b / N n) / n ≤ B) :
    1 / (q : ℝ) + meanDegree 2 q a b * (likelihoodRate 2 q a b - B) /
        ((a - b) ^ 2 * (1 - 1 / (2 * q))) ≤
      liminf (fun n => priorOverlap 2 (iidPrior n q) (a / N n) (b / N n)
        (priorDraw 2 (by omega) (iidPrior n q) (a / N n) (b / N n))) atTop := by
  have hq0 : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hN' := normalizer_tendsto hN
  have hc := meanDegree_pos hq0 2 ha hb
  obtain ⟨c, hcdef⟩ : ∃ c, c = meanDegree 2 q a b := ⟨_, rfl⟩
  rw [← hcdef] at hc ⊢
  obtain ⟨L, hL⟩ : ∃ L, L = likelihoodRate 2 q a b := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 - 1 / (2 * q) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ, sub_pos, div_lt_one (by positivity)]; linarith
  rw [← hκ]
  have hs0 : 0 < (a - b) ^ 2 := by
    have := sub_ne_zero.mpr hab
    positivity
  obtain ⟨S, hS⟩ : ∃ S, S = (a - b) ^ 2 := ⟨_, rfl⟩
  rw [← hS] at hs0 ⊢
  have hrange (t : ℝ) (ht : 0 < t) : ∀ᶠ n in atTop, 0 < t / N n ∧ t / N n < 1 := by
    filter_upwards [hN'.eventually_gt_atTop t] with n hn
    exact ⟨div_pos ht (ht.trans hn), (div_lt_one (ht.trans hn)).mpr hn⟩
  -- the comparison factor tends to one
  let g : ℕ → ℝ := fun n => N n / n * (1 - c / N n)
  have hg : Tendsto g atTop (𝓝 1) := by
    have h1 := hN.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := c)).div_atTop hN'))
    simpa using h1
  have hE := (iid_edge_rate hq hN ha hb).sub_const B
  rw [← hL] at hE
  have hlim := ((hE.mul hg).mul_const (c / (S * κ)))
  rw [mul_one] at hlim
  refine le_liminf_of_forall_eps (M := 1) ?_ fun ε hε => ?_
  · filter_upwards [hrange a ha, hrange b hb, eventually_gt_atTop 0] with n h1 h2 hn
    exact (priorOverlap_bounds hq0 hn (iidPrior_nonneg n q) (iidPrior_sum hq0) h1.1.le h1.2.le
      h2.1.le h2.2.le _).2
  filter_upwards [hrange a ha, hrange b hb, hrange c hc, hB, eventually_gt_atTop 0,
    hN'.eventually_gt_atTop 0, hlim.eventually (eventually_gt_nhds
      (show (L - B) * (c / (S * κ)) - ε < (L - B) * (c / (S * κ)) by linarith))]
    with n h1 h2 h3 h4 hn hNn h5
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmain := priorDivergence_le hq0 hn (iidPrior_nonneg n q) (iidPrior_sum hq0) h1.1.le h1.2.le
    h2.1.le h2.2.le h3.1 h3.2 (by rw [hcdef, meanDegree_two]; ring)
  rw [iidDivergence_eq hq0 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2, ← hκ] at hmain
  rw [← hcdef] at h5
  generalize priorOverlap 2 (iidPrior n q) (a / N n) (b / N n) _ = O at hmain ⊢
  generalize (n.choose 2 : ℝ) * _ = E at hmain h5
  generalize sbmInfo 2 (iidPrior n q) (a / N n) (b / N n) = I at hmain h4
  have hz1 : 0 < 1 - c / N n := by linarith [h3.2]
  have e1 : (a / N n - b / N n) ^ 2 / (c / N n * (1 - c / N n)) * (n ^ 2 * κ * (O - 1 / q)) =
      n * (S * κ / c * (O - 1 / q)) / g n := by
    simp only [g]
    rw [hS]
    generalize hu : 1 - c / N n = u at hz1 ⊢
    field_simp
  have hgpos : 0 < g n := mul_pos (div_pos hNn hn') hz1
  rw [e1] at hmain
  have h6 : (E - I) / n * g n ≤ S * κ / c * (O - 1 / q) := by
    rw [le_div_iff₀ hgpos] at hmain
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    linarith
  have h7 : (E / n - B) * g n ≤ (E - I) / n * g n := by
    refine mul_le_mul_of_nonneg_right ?_ hgpos.le
    rw [sub_div]; linarith
  have h8 := mul_le_mul_of_nonneg_right (h7.trans h6) (by positivity : 0 ≤ c / (S * κ))
  have e2 : S * κ / c * (O - 1 / q) * (c / (S * κ)) = O - 1 / q := by field_simp
  have e3 : c * (L - B) / (S * κ) = (L - B) * (c / (S * κ)) := by ring
  rw [e2] at h8
  rw [e3]
  linarith

/-- Qualitative form of the criterion. -/
theorem iidWeakRecovery_of_information (hq : 2 ≤ q) {N : ℕ → ℝ}
    (hN : Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1)) {a b B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b)
    (hB : ∀ᶠ n : ℕ in atTop, sbmInfo 2 (iidPrior n q) (a / N n) (b / N n) / n ≤ B)
    (h : B < likelihoodRate 2 q a b) : IidWeakRecovery q N a b := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hκ0 : (0 : ℝ) < 1 - 1 / (2 * q) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hs0 : 0 < (a - b) ^ 2 := by
    have := sub_ne_zero.mpr hab
    positivity
  have hc := meanDegree_pos (by omega : 0 < q) 2 ha hb
  exact ⟨_, div_pos (mul_pos hc (sub_pos.mpr h)) (mul_pos hs0 hκ0), _,
    iid_overlap_of_information hq hN ha hb hab hB⟩

/-- The information is at most the entropy of the labels. -/
theorem sbmInfo_iid_le_log {n : ℕ} (hq : 0 < q) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) : sbmInfo 2 (iidPrior n q) x y ≤ n * Real.log q := by
  unfold sbmInfo
  rw [chanInfo_eq (condLaw_sum x y)]
  have h1 : 0 ≤ ∑ G ∈ (slots n 2).powerset, weightEntropy (fun σ : Fin n → Fin q =>
      iidPrior n q σ * condLaw 2 x y σ G) :=
    Finset.sum_nonneg fun G hG => weightEntropy_nonneg fun σ =>
      mul_nonneg (iidPrior_nonneg n q σ) (condLaw_nonneg' hx hx1 hy hy1 σ hG)
  have h2 : ∑ σ : Fin n → Fin q, Real.negMulLog (iidPrior n q σ) = n * Real.log q := by
    have hqn : ((q : ℝ) ^ n) ≠ 0 := by positivity
    simp only [iidPrior, Real.negMulLog, Real.log_inv, Real.log_pow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  rw [h2]; linarith

/-- Finite comparison of the i.i.d. model with the parametrization of the formula at a slightly
larger signal, on the same vertex set. -/
theorem iid_le_of_formula {n : ℕ} (hq : 2 ≤ q) {z δ ρ B : ℝ} (hn0 : (0 : ℝ) < n)
    (hz0 : 0 < z) (hzq : z * q ≤ 1) (hδ0 : 0 ≤ δ) (hρ0 : 0 < ρ)
    (hsig : δ ^ 2 * n < z * (1 - z) * ρ) (hρn : ρ ≤ n * z)
    (hform : sbmInfo 2 (iidPrior n q) (rmvIn q ρ (n * z) n) (rmvOut q ρ (n * z) n) / n ≤ B) :
    sbmInfo 2 (iidPrior n q) (z + δ * (q - 1)) (z - δ) / n ≤ B := by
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
  rw [hin, hout] at hform
  exact (div_le_div_of_nonneg_right (sbmInfo_mono_signal (iidPrior_nonneg n q) hδ0 hδδ hq1
    (by linarith) hup) hn0.le).trans hform

/-- I.i.d. graphs of large bounded degree inherit the bound of the diverging-degree formula at
any ratio `ρ > K₀`. -/
theorem iid_information_le (hF : DivergingDegreeFormula q) (hq : 2 ≤ q) {K₀ ρ t ε : ℝ}
    (hK : 0 < K₀) (hρ : K₀ < ρ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∀ᶠ s in atTop, 0 < ksBackground 2 K₀ s ∧
      ∀ N : ℕ → ℝ, Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1) → ∀ᶠ n : ℕ in atTop,
        sbmInfo 2 (iidPrior n q) (withinDegree 2 q (ksBackground 2 K₀ s) s / N n)
          (ksBackground 2 K₀ s / N n) / n ≤ rmvPotential q ρ t + ε := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hρ0 : 0 < ρ := hK.trans hρ
  obtain ⟨M, hM⟩ := hF.uniform hρ0 ht hε
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  filter_upwards [eventually_gt_atTop (max 1 (K₀ * (2 * (M + ρ + 1))))] with s hs
  have hs1 : 1 < s := (le_max_left _ _).trans_lt hs
  have hs2 : K₀ * (2 * (M + ρ + 1)) < s := (le_max_right _ _).trans_lt hs
  have hs0 : 0 < s := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = s ^ 2 / K₀ := ⟨_, rfl⟩
  have hsc : s ^ 2 = c * K₀ := by rw [hc]; field_simp
  have hcs : 2 * (M + ρ + 1) * s < c := by
    rw [hc, lt_div_iff₀ hK]
    have h1 := mul_lt_mul_of_pos_right hs2 hs0
    have h2 : 2 * (M + ρ + 1) * s * K₀ = K₀ * (2 * (M + ρ + 1)) * s := by ring
    have h3 : s ^ 2 = s * s := by ring
    linarith
  have hcs' : 2 * (M + ρ + 1) < c := by
    have h1 : 2 * (M + ρ + 1) * 1 ≤ 2 * (M + ρ + 1) * s :=
      mul_le_mul_of_nonneg_left hs1.le (by linarith)
    linarith
  have hc0 : 0 < c := by linarith
  have hb : ksBackground 2 K₀ s = c - s := by unfold ksBackground; rw [hc]; norm_num
  have hb0 : 0 < c - s := by
    have h1 : (1 : ℝ) * s ≤ 2 * (M + ρ + 1) * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    linarith
  have ha : withinDegree 2 q (ksBackground 2 K₀ s) s = c + s * (q - 1) := by
    unfold withinDegree; rw [hb, monoFrac_two, div_inv_eq_mul]; ring
  rw [ha, hb]
  refine ⟨hb0, fun N hN => ?_⟩
  have hN' := normalizer_tendsto hN
  have hsig : ∀ᶠ n : ℕ in atTop, K₀ / ρ < N n / n - c / n := by
    have h1 := hN.sub ((tendsto_const_nhds (x := c)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at h1
    exact h1.eventually (eventually_gt_nhds ((div_lt_one hρ0).mpr hρ))
  filter_upwards [hsig, hN'.eventually_gt_atTop (c * (M + q + 1)),
    hN.eventually (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num)), eventually_gt_atTop 0]
    with n h1 h2 h3 h4
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
  have hcMq : c * (M + q + 1) = c * M + c * q + c := by ring
  have hcM0 : 0 ≤ c * M := mul_nonneg hc0.le hM0
  have hcq0 : 0 ≤ c * q := mul_nonneg hc0.le (by linarith)
  have hNp : 0 < N n := by linarith
  rw [div_lt_iff₀ hn0] at h3
  have hs3 : K₀ * n < ρ * (N n - c) := by
    rw [← sub_div, div_lt_div_iff₀ hρ0 hn0] at h1
    linarith
  have hDc : c / 2 ≤ n * (c / N n) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) hNp]
    have := mul_le_mul_of_nonneg_left h3.le hc0.le
    linarith
  have hDM : n * (c / N n) * M ≤ n := by
    have h5 : c / N n * M ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hNp]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hn0.le
    have h7 : n * (c / N n) * M = n * (c / N n * M) := by ring
    linarith
  have hx : (c + s * (q - 1)) / N n = c / N n + s / N n * (q - 1) := by ring
  have hy : (c - s) / N n = c / N n - s / N n := by ring
  rw [hx, hy]
  exact iid_le_of_formula hq hn0 (div_pos hc0 hNp)
    (by rw [div_mul_eq_mul_div, div_le_one hNp]; linarith) (div_nonneg hs0.le hNp.le) hρ0
    (signal_condition hc0 hNp hsc hs3) (by linarith) (hM n _ (by linarith) hDM)

/-- A single value of the Gaussian information below the Kesten--Stigum quadratic gives recovery
below the threshold for i.i.d. labels. -/
theorem iidWeakRecovery_of_gap (hF : DivergingDegreeFormula q) (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    (hgap : Real.log q - gaussianEntropy q (q * t) < (q - 1) * t / 2 - (q - 1) * t ^ 2 / 4) :
    ∃ K₁ < 1, 0 < K₁ ∧ ∀ K₀, K₁ < K₀ → K₀ < 1 → ∀ᶠ s in atTop,
      ∀ N : ℕ → ℝ, Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1) →
        IidWeakRecovery q N (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) := by
  set J := Real.log q - gaussianEntropy q (q * t) with hJ
  let g : ℝ → ℝ := fun θ => (J + (q - 1) * (1 + θ - t) ^ 2 / (4 * (1 + θ)) + θ) -
    (1 - θ) * (q - 1) / 4
  have hgc : ContinuousAt g 0 := by
    have : (4 : ℝ) * (1 + 0) ≠ 0 := by norm_num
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
  have hI := iid_information_le hF hq hK (show K₀ < 1 + θ by linarith [hθ.1]) ht.le hθ.1
  set A := rmvPotential q (1 + θ) t + θ with hA
  have hL : A < limitRate 2 q K₀ := by
    have e : limitRate 2 q K₀ = K₀ * (q - 1) / 4 := by unfold limitRate; norm_num
    have e2 : g θ = A - (1 - θ) * (q - 1) / 4 := rfl
    rw [e]
    nlinarith
  filter_upwards [hI, (likelihoodRate_tendsto hq le_rfl hK).eventually (eventually_gt_nhds hL),
    eventually_gt_atTop 0] with s h3 h4 h5 N hN
  have hab : ksBackground 2 K₀ s < withinDegree 2 q (ksBackground 2 K₀ s) s := by
    unfold withinDegree
    rw [monoFrac_two, div_inv_eq_mul]
    have : 0 < s * q := mul_pos h5 (by linarith)
    linarith
  exact iidWeakRecovery_of_information hq hN (h3.1.trans hab) h3.1 hab.ne' (h3.2 N hN) h4

/-- **Recovery below the Kesten--Stigum bound for i.i.d. labels and every `q ≥ 5`.** There is
`K_q < 1` such that, at every ratio in `(K_q, 1)`, weak recovery is possible on graphs of every
sufficiently large bounded degree. The mutual-information formula for diverging degree is used
only for `5 ≤ q ≤ 10`. -/
theorem iidWeakRecovery_subKS_graphs (h5 : 5 ≤ q) (hF : q ≤ 10 → DivergingDegreeFormula q) :
    ∃ K₁ < 1, 0 < K₁ ∧ ∀ K₀, K₁ < K₀ → K₀ < 1 → ∀ᶠ s in atTop,
      ksRatio 2 q (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) = K₀ ∧
        ∀ N : ℕ → ℝ, Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1) →
          IidWeakRecovery q N (withinDegree 2 q (ksBackground 2 K₀ s) s)
            (ksBackground 2 K₀ s) := by
  have hq2 : 2 ≤ q := by omega
  have key : ∃ K₁ < 1, 0 < K₁ ∧ ∀ K₀, K₁ < K₀ → K₀ < 1 → ∀ᶠ s in atTop,
      ∀ N : ℕ → ℝ, Tendsto (fun n : ℕ => N n / n) atTop (𝓝 1) →
        IidWeakRecovery q N (withinDegree 2 q (ksBackground 2 K₀ s) s) (ksBackground 2 K₀ s) := by
    by_cases h10 : q ≤ 10
    · obtain ⟨t, ht, hgap⟩ := gaussian_gap h5 h10
      exact iidWeakRecovery_of_gap (hF h10) hq2 ht hgap
    · have h11 : (11 : ℝ) ≤ q := by exact_mod_cast (by omega : 11 ≤ q)
      have hlog0 : 0 < Real.log q := Real.log_pos (by linarith)
      have hlt : 4 * Real.log q < q - 1 := by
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
      have hq1 : (0 : ℝ) < q - 1 := by linarith
      refine ⟨4 * Real.log q / (q - 1), (div_lt_one hq1).mpr hlt, by positivity,
        fun K₀ h1 h2 => ?_⟩
      have hK : 0 < K₀ := lt_trans (by positivity) h1
      have hL : Real.log q < limitRate 2 q K₀ := by
        have e : limitRate 2 q K₀ = K₀ * (q - 1) / 4 := by unfold limitRate; norm_num
        rw [div_lt_iff₀ hq1] at h1
        rw [e]; linarith
      filter_upwards [(likelihoodRate_tendsto hq2 le_rfl hK).eventually (eventually_gt_nhds hL),
        (ksBackground_tendsto le_rfl hK).eventually_gt_atTop 0, eventually_gt_atTop 0] with s h4 h5 h6 N hN
      have hab : ksBackground 2 K₀ s < withinDegree 2 q (ksBackground 2 K₀ s) s := by
        unfold withinDegree
        rw [monoFrac_two, div_inv_eq_mul]
        have : 0 < s * q := mul_pos h6 (by linarith)
        linarith
      have hN' := normalizer_tendsto hN
      refine iidWeakRecovery_of_information hq2 hN (h5.trans hab) h5 hab.ne' ?_ h4
      filter_upwards [hN'.eventually_ge_atTop (withinDegree 2 q (ksBackground 2 K₀ s) s),
        eventually_gt_atTop 0] with n h7 h8
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h8
      have hNp : 0 < N n := (h5.trans hab).trans_le h7
      rw [div_le_iff₀ hn0, mul_comm]
      exact sbmInfo_iid_le_log (by omega) (div_nonneg (h5.trans hab).le hNp.le)
        ((div_le_one hNp).mpr h7) (div_nonneg h5.le hNp.le) ((div_le_one hNp).mpr (hab.le.trans h7))
  obtain ⟨K₁, h1, h0, h⟩ := key
  refine ⟨K₁, h1, h0, fun K₀ h2 h3 => ?_⟩
  filter_upwards [h K₀ h2 h3, eventually_gt_atTop 0] with s h4 h5
  exact ⟨ksRatio_ksBackground (by omega) le_rfl (h0.trans h2) h5, h4⟩

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
