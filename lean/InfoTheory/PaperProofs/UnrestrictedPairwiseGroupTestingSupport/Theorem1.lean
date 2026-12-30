import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Pairwise
import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Small
import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Cert

/-!
# Theorem 1: the optimal value, the limit, the entropy gap and the sharp interval

A randomized zero-error procedure is a probability distribution `μ` on deterministic trees such
that every tree in its support identifies every input (each input has positive prior
probability, so "correct with probability one" is exactly this). Its expected cost is
`∑' τ, μ τ · cost τ` in `ℝ≥0∞`. `Tstar p n` is the infimum over all of them.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset Real Filter Topology

variable {n : ℕ}

/-- Zero error: almost every random seed gives a tree that identifies every input. -/
def ZeroError (μ : PMF (Tree n)) : Prop := ∀ τ ∈ μ.support, Identifies (univ : Finset (Word n)) τ

/-- Expected number of tests of a randomized procedure. -/
noncomputable def expCost (p : ℝ) (μ : PMF (Tree n)) : ENNReal :=
  ∑' τ, μ τ * ENNReal.ofReal (cost p (univ : Finset (Word n)) τ)

/-- The optimal expected number of tests `T_n^*(p)` over randomized zero-error procedures. -/
noncomputable def Tstar (p : ℝ) (n : ℕ) : ENNReal :=
  ⨅ (μ : PMF (Tree n)) (_ : ZeroError μ), expCost p μ

lemma expCost_pure (p : ℝ) (τ : Tree n) :
    expCost p (PMF.pure τ) = ENNReal.ofReal (cost p (univ : Finset (Word n)) τ) := by
  unfold expCost
  rw [tsum_eq_single τ (fun b hb => by simp [PMF.pure_apply, hb])]
  simp

lemma zeroError_pure {τ : Tree n} (h : Identifies (univ : Finset (Word n)) τ) :
    ZeroError (PMF.pure τ) := by
  intro τ' hτ'
  rw [PMF.support_pure, Set.mem_singleton_iff] at hτ'
  rw [hτ']; exact h

lemma le_expCost {p : ℝ} {μ : PMF (Tree n)} (hμ : ZeroError μ) {b : ℝ}
    (hb : ∀ τ : Tree n, Identifies (univ : Finset (Word n)) τ → b ≤ cost p univ τ) :
    ENNReal.ofReal b ≤ expCost p μ := by
  unfold expCost
  calc ENNReal.ofReal b = ∑' τ, μ τ * ENNReal.ofReal b := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun τ => by
        by_cases h : τ ∈ μ.support
        · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hb τ (hμ τ h))) _
        · rw [PMF.mem_support_iff, not_not] at h; simp [h]

/-- If `b` is a lower bound attained by an identifying tree, then `T_n^* = b`. -/
theorem Tstar_eq {p b : ℝ}
    (hb : ∀ τ : Tree n, Identifies (univ : Finset (Word n)) τ → b ≤ cost p univ τ)
    (τ0 : Tree n) (h0 : Identifies (univ : Finset (Word n)) τ0) (hc : cost p univ τ0 = b) :
    Tstar p n = ENNReal.ofReal b := by
  apply le_antisymm
  · exact (iInf₂_le (PMF.pure τ0) (zeroError_pure h0)).trans (by rw [expCost_pure, hc])
  · exact le_iInf₂ fun μ hμ => le_expCost hμ hb

/-- Averaging: a randomized procedure attains the minimum `b` exactly when almost every seed
does. -/
theorem expCost_eq_iff {p : ℝ} {μ : PMF (Tree n)} (hμ : ZeroError μ) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ τ : Tree n, Identifies (univ : Finset (Word n)) τ → b ≤ cost p univ τ) :
    expCost p μ = ENNReal.ofReal b ↔ ∀ τ ∈ μ.support, cost p (univ : Finset (Word n)) τ = b := by
  constructor
  · intro he τ0 hτ0
    set d : Tree n → ENNReal := fun τ => ENNReal.ofReal (cost p univ τ) - ENNReal.ofReal b
    have hsplit : ∀ τ, μ τ * ENNReal.ofReal (cost p univ τ) = μ τ * ENNReal.ofReal b + μ τ * d τ := by
      intro τ
      by_cases h : τ ∈ μ.support
      · rw [← mul_add, add_tsub_cancel_of_le (ENNReal.ofReal_le_ofReal (hb τ (hμ τ h)))]
      · rw [PMF.mem_support_iff, not_not] at h; simp [h]
    have hsum : expCost p μ = ENNReal.ofReal b + ∑' τ, μ τ * d τ := by
      unfold expCost
      rw [tsum_congr hsplit, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [he] at hsum
    have h0 : ∑' τ, μ τ * d τ = 0 := by
      have := (ENNReal.add_right_inj (ENNReal.ofReal_ne_top (r := b))).1 (hsum.symm.trans (add_zero _).symm)
      exact this
    have h1 := ENNReal.tsum_eq_zero.1 h0 τ0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 ((PMF.mem_support_iff _ _).1 hτ0)
    · have h3 := tsub_eq_zero_iff_le.1 h2
      rw [ENNReal.ofReal_le_ofReal_iff hb0] at h3
      exact le_antisymm h3 (hb τ0 (hμ τ0 hτ0))
  · intro hall
    unfold expCost
    rw [tsum_congr (g := fun τ => μ τ * ENNReal.ofReal b) fun τ => by
      by_cases h : τ ∈ μ.support
      · rw [hall τ h]
      · rw [PMF.mem_support_iff, not_not] at h; simp [h]]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### The value -/

lemma Pn_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) : 0 ≤ Pn p n := by
  rw [← pwTree_cost hp0 hp1 n]; exact cost_nonneg hp0.le hp1.le _ _

/-- **Theorem 1, converse.** On `[R, U]` every zero-error tree costs at least `P_n`
(given Lemma 3). -/
theorem thm1_lower (hc : NumericCert) {p : ℝ} (hR : Rc ≤ p) (hU : p ≤ Uc) (τ : Tree n)
    (hid : Identifies (univ : Finset (Word n)) τ) : Pn p n ≤ cost p univ τ := by
  obtain ⟨t, M, N, ρ, z, h⟩ := exists_L2Hyp hc hR hU
  have := lemma2_val h τ univ univ ∅ ∅ isPS_univ hid
  rwa [root_bound h.p_pos h.p_lt] at this

/-- **Theorem 1, value.** `T_n^*(p) = P_n = n c + K (1 - (-q)^n)` on `[R, U]`, for every `n`,
over randomized zero-error procedures (given Lemma 3). -/
theorem thm1_value (hc : NumericCert) {p : ℝ} (hR : Rc ≤ p) (hU : p ≤ Uc) (n : ℕ) :
    Tstar p n = ENNReal.ofReal (Pn p n) := by
  have hp0 : 0 < p := lt_of_lt_of_le Rc_pos hR
  have hp1 : p < 1 := lt_of_le_of_lt hU Uc_lt_one
  exact Tstar_eq (thm1_lower hc hR hU) (pwTree n) (pwTree_identifies n) (pwTree_cost hp0 hp1 n)

/-- **Theorem 1, randomized optimality.** On `[R, U]` a randomized zero-error procedure is
optimal exactly when almost every seed gives an optimal tree (given Lemma 3). -/
theorem thm1_randomized (hc : NumericCert) {p : ℝ} (hR : Rc ≤ p) (hU : p ≤ Uc) {μ : PMF (Tree n)}
    (hμ : ZeroError μ) :
    expCost p μ = Tstar p n ↔ ∀ τ ∈ μ.support, cost p (univ : Finset (Word n)) τ = Pn p n := by
  have hp0 : 0 < p := lt_of_lt_of_le Rc_pos hR
  have hp1 : p < 1 := lt_of_le_of_lt hU Uc_lt_one
  rw [thm1_value hc hR hU]
  exact expCost_eq_iff hμ (Pn_nonneg hp0 hp1 n) (thm1_lower hc hR hU)

/-! ### The limit and the entropy gap -/

lemma Pn_div_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => Pn p n / n) atTop (𝓝 (cc p)) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have h0 : Tendsto (fun n : ℕ => KK p * (1 - (-(1 - p)) ^ n) / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (2 * |KK p|))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn', abs_mul]
    apply div_le_div_of_nonneg_right _ hn'.le
    have h1 : |(-(1 - p)) ^ n| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_nonneg hq0]; exact pow_le_one₀ hq0 (by linarith)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have : |1 - (-(1 - p)) ^ n| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (KK p)]
  have h1 : Tendsto (fun n : ℕ => cc p + KK p * (1 - (-(1 - p)) ^ n) / n) atTop (𝓝 (cc p)) := by
    simpa using h0.const_add (cc p)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Pn; field_simp

/-- **Theorem 1, limit.** `T_n^*(p)/n → c` on `[R, U]` (given Lemma 3). -/
theorem thm1_limit (hc : NumericCert) {p : ℝ} (hR : Rc ≤ p) (hU : p ≤ Uc) :
    Tendsto (fun n : ℕ => (Tstar p n).toReal / n) atTop (𝓝 (cc p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le Rc_pos hR
  have hp1 : p < 1 := lt_of_le_of_lt hU Uc_lt_one
  have e : ∀ n : ℕ, (Tstar p n).toReal = Pn p n := fun n => by
    rw [thm1_value hc hR hU, ENNReal.toReal_ofReal (Pn_nonneg hp0 hp1 n)]
  simp_rw [e]
  exact Pn_div_tendsto hp0 hp1

/-- **Theorem 1, entropy gap.** `c > h₂(p)` on `[R, U]` (given Lemma 3: `c - h₂(p) = B - tq`). -/
theorem thm1_gap (hc : NumericCert) {p : ℝ} (hR : Rc ≤ p) (hU : p ≤ Uc) : h2 p < cc p := by
  obtain ⟨t, M, N, ρ, z, h⟩ := exists_L2Hyp hc hR hU
  have := h.B_tq
  unfold Bc at this
  linarith

/-! ### The sharp interval -/

lemma q_sq_gt_of_lt_R {p : ℝ} (hp : p < Rc) : 1 / 2 < (1 - p) ^ 2 := by
  unfold Rc at hp
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hq : 1 / √2 < 1 - p := by linarith
  have hq0 : 0 < 1 / √2 := by positivity
  have : (1 / √2) ^ 2 < (1 - p) ^ 2 := pow_lt_pow_left₀ hq hq0.le (by norm_num)
  calc 1 / 2 = (1 / √2) ^ 2 := by field_simp; linarith
    _ < _ := this

lemma q_sq_lt_of_gt_U {p : ℝ} (hp : Uc < p) (hp1 : p < 1) : (1 - p) ^ 2 < p := by
  unfold Uc at hp
  have hs : √5 * √5 = 5 := mul_self_sqrt (by norm_num)
  have h5 : (2 : ℝ) < √5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hfac : (1 - p) ^ 2 - p = (p - (3 - √5) / 2) * (p - (3 + √5) / 2) := by nlinarith
  have : (p - (3 - √5) / 2) * (p - (3 + √5) / 2) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- **Theorem 1, sharpness.** For `p ∈ (0,1)`, the pairwise procedure minimizes the expected
cost over all zero-error trees for every `n ≥ 1` if and only if `R ≤ p ≤ U` (the `if` direction
given Lemma 3). -/
theorem thm1_iff (hc : NumericCert) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ τ : Tree n, Identifies (univ : Finset (Word n)) τ →
        cost p univ (pwTree n) ≤ cost p univ τ) ↔ Rc ≤ p ∧ p ≤ Uc := by
  constructor
  · intro hopt
    constructor
    · by_contra hR
      push_neg at hR
      have h := hopt 3 (by norm_num) triTree triTree_identifies
      rw [pwTree_cost hp0 hp1] at h
      have hg := triTree_gap (by linarith : p < 2)
      have hq := q_sq_gt_of_lt_R hR
      have : (1 - p) * (1 - 2 * (1 - p) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    · by_contra hU
      push_neg at hU
      have h := hopt 2 (by norm_num) indTree2 indTree2_identifies
      rw [pwTree_cost hp0 hp1] at h
      have hg := P2_gap (by linarith : p < 2)
      have hq := q_sq_lt_of_gt_U hU hp1
      linarith
  · rintro ⟨hR, hU⟩ n _ τ hid
    rw [pwTree_cost hp0 hp1]
    exact thm1_lower hc hR hU τ hid

/-- **Theorem 1, sharpness (randomized form).** -/
theorem thm1_iff_randomized (hc : NumericCert) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ μ : PMF (Tree n), ZeroError μ →
        expCost p (PMF.pure (pwTree n)) ≤ expCost p μ) ↔ Rc ≤ p ∧ p ≤ Uc := by
  rw [← thm1_iff hc hp0 hp1]
  constructor
  · intro h n hn τ hid
    have := h n hn (PMF.pure τ) (zeroError_pure hid)
    rw [expCost_pure, expCost_pure] at this
    exact (ENNReal.ofReal_le_ofReal_iff (cost_nonneg hp0.le hp1.le _ _)).1 this
  · intro h n hn μ hμ
    rw [expCost_pure]
    exact le_expCost hμ (h n hn)

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
