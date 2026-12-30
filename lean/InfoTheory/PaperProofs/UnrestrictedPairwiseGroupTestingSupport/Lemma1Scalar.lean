import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.TwoClasses

/-!
# Scalar steps of Lemma 1

Each lemma below is the (unnormalized) surplus estimate of one case of the proof of Lemma 1,
given the masses computed in `PairClasses`/`TwoClasses`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Real

/-! ### The entropy identity behind pair creation -/

/-- `2 h(p) = h(q²) + (1-q²) h(u) + p h(p)` (in nats). -/
lemma binEntropy_creation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEntropy ((1 - p) ^ 2) + (1 - (1 - p) ^ 2) * binEntropy ((1 - p) / (1 + (1 - p)))
      + p * binEntropy p = 2 * binEntropy p := by
  have hq : 0 < 1 - p := by linarith
  have hs : 0 < 2 - p := by linarith
  have e1 : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  have e2 : 1 + (1 - p) = 2 - p := by ring
  have e3 : 1 - (1 - p) / (2 - p) = (2 - p)⁻¹ := by field_simp; ring
  simp only [binEntropy, log_inv]
  rw [e1, e2, e3, log_pow, log_mul hp0.ne' hs.ne', log_div hq.ne' hs.ne', log_inv]
  field_simp
  ring

/-- Pair creation is exact: `L₂(q²) + (1-q²) D = 2B`. -/
lemma creation {p : ℝ} (t : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Lk 2 t ((1 - p) ^ 2) + (1 - (1 - p) ^ 2) * Dc p t = 2 * Bc p t := by
  have hl := log_two_pos'
  have hent := binEntropy_creation hp0 hp1
  have hs : 0 < 2 - p := by linarith
  unfold Lk Dc Bc g h2 cc uu Lk g h2
  have e2 : 1 + (1 - p) = 2 - p := by ring
  rw [e2] at hent ⊢
  field_simp
  have : binEntropy ((1 - p) ^ 2) = 2 * binEntropy p - p * binEntropy p
      - (1 - (1 - p) ^ 2) * binEntropy ((1 - p) / (2 - p)) := by linarith
  rw [this]
  ring

/-! ### Tangent bounds in unnormalized form -/

lemma W_mul_Lk (k : ℕ) (t : ℝ) {Wt W0 : ℝ} (hW : 0 < Wt) :
    Wt * Lk k t (W0 / Wt) = Wt * g (W0 / Wt) + k * t * W0 := by
  unfold Lk; field_simp

lemma W_mul_g_ge {z Wt W0 : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hW : 0 < Wt) (h0 : 0 ≤ W0)
    (h1 : W0 ≤ Wt) : Wt * g z + g' z * (W0 - z * Wt) ≤ Wt * g (W0 / Wt) := by
  have hy0 : 0 ≤ W0 / Wt := div_nonneg h0 hW.le
  have hy1 : W0 / Wt ≤ 1 := (div_le_one hW).2 h1
  have := g_ge_ell hz0 hz1 hy0 hy1
  unfold ell at this
  have h := mul_le_mul_of_nonneg_left this hW.le
  have e : Wt * (g z + g' z * (W0 / Wt - z)) = Wt * g z + g' z * (W0 - z * Wt) := by
    field_simp
  linarith

section cases
variable {p t M N ρ z : ℝ} (h : L1Hyp p t M N ρ z)
include h

/-- Testing a marked singleton. -/
lemma scal_single {Wt W0 e : ℝ} (hW : 0 < Wt) (hW0 : W0 = (1 - p) * (Wt - e)) (he0 : 0 ≤ e)
    (heW : e ≤ Wt) :
    Bc p t * Wt - M * e ≤ Wt * Lk 1 t (W0 / Wt) := by
  have hq := h.q_pos
  have h0 : 0 ≤ W0 := by rw [hW0]; exact mul_nonneg hq.le (by linarith)
  have h1 : W0 ≤ Wt := by rw [hW0]; nlinarith [mul_nonneg h.p_pos.le (sub_nonneg.2 heW)]
  have key := W_mul_g_ge h.rho_pos h.rho_lt hW h0 h1
  rw [W_mul_Lk 1 t hW]
  have hi := h.single_intercept
  have hs := h.single_slope
  unfold ell at hi
  subst hW0
  push_cast
  nlinarith [mul_nonneg hW.le hi, mul_nonneg he0 hs.le]

/-- Testing one member of a marked pair; the partner becomes a singleton mark. -/
lemma scal_pair {Wt W0 F α β γ : ℝ} (hW : 0 < Wt) (hsum : Wt = F + α + β + γ)
    (hW0 : W0 = uu p * F + (1 - p) * β) (hF : 0 ≤ F) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Dc p t * Wt - N * (α + β + γ)
      ≤ Wt * Lk 1 t (W0 / Wt) + (Bc p t * (Wt - W0) - M * (p * β + γ)) := by
  have hq := h.q_pos
  have hu := h.u_pos
  have huq := h.u_lt_q
  have hu1 : uu p < 1 := by linarith [h.q_lt]
  have h0 : 0 ≤ W0 := by rw [hW0]; positivity
  have h1 : W0 ≤ Wt := by
    rw [hW0, hsum]; nlinarith [mul_nonneg (sub_nonneg.2 hu1.le) hF, mul_nonneg h.p_pos.le hβ]
  have key := W_mul_g_ge hu hu1 hW h0 h1
  rw [W_mul_Lk 1 t hW]
  have hJ := h.J_pos
  have c1 : 0 ≤ α * (Jc p t * uu p + N) := mul_nonneg hα (by nlinarith [h.N_pos])
  have c2 := mul_nonneg hβ h.pairJ1.le
  have c3 := mul_nonneg hγ h.pairJ2.le
  unfold Jc at c1 c2 c3
  unfold Dc Lk
  subst hsum hW0
  push_cast
  nlinarith [key, c1, c2, c3]

/-- Testing two marked singletons; a pair mark is created on the positive branch. -/
lemma scal_two2 {Wt W0 F σ η e2 : ℝ} (hp : p < 1) (hW : 0 < Wt) (hsum : Wt = F + σ + η)
    (hW0 : W0 = (1 - p) ^ 2 * F) (hF : 0 ≤ F) (hσ : 0 ≤ σ) (hη : 0 ≤ η)
    (he : 2 * uu p * σ + η ≤ e2) :
    2 * Bc p t * Wt - M * e2 ≤ Wt * Lk 2 t (W0 / Wt) + (Dc p t * (Wt - W0) - N * η) := by
  have hq := h.q_pos
  have hq2 : 0 < (1 - p) ^ 2 := by positivity
  have hq21 : (1 - p) ^ 2 < 1 := by nlinarith [h.q_lt]
  have h0 : 0 ≤ W0 := by rw [hW0]; positivity
  have h1 : W0 ≤ Wt := by rw [hW0, hsum]; nlinarith
  have key := W_mul_g_ge hq2 hq21 hW h0 h1
  have cr := creation t h.p_pos h.p_lt
  rw [W_mul_Lk 2 t hW]
  have c1 := mul_nonneg hσ h.A1.le
  have c2 := mul_nonneg hη h.A2.le
  have c3 : 0 ≤ M * (e2 - (2 * uu p * σ + η)) := mul_nonneg h.M_pos.le (by linarith)
  unfold Ac at c1 c2
  unfold Lk at cr
  subst hsum hW0
  push_cast at cr ⊢
  nlinarith [key, c1, c2, c3, cr]

/-- The corner function: `ℓ_z(y) + 2ty + max(0, D(1-y) - N(1-y/q²)) ≥ ℓ_z(x) + 2tx > B`. -/
lemma corner_bound (y : ℝ) :
    Bc p t ≤ ell z y + 2 * t * y
      + max 0 (Dc p t * (1 - y) - N * (1 - y / (1 - p) ^ 2)) := by
  have hq := h.q_pos
  have hq2 : 0 < (1 - p) ^ 2 := by positivity
  have hq21 : (1 - p) ^ 2 < 1 := by nlinarith [h.q_lt]
  have hD := h.D_pos
  have hND := h.N_D
  have hden : 0 < N - Dc p t * (1 - p) ^ 2 := by nlinarith
  set x := xc p t N with hx
  have hax : Dc p t * (1 - x) - N * (1 - x / (1 - p) ^ 2) = 0 := by
    rw [hx]; unfold xc; field_simp; ring
  have hval := h.corner_val
  have s1 := h.corner_slope1
  have s2 := h.corner_slope2
  unfold ell at hval ⊢
  rw [← hx] at hval
  rcases le_total y x with hyx | hyx
  · have : 0 ≤ max 0 (Dc p t * (1 - y) - N * (1 - y / (1 - p) ^ 2)) := le_max_left _ _
    nlinarith
  · have ha : Dc p t * (1 - y) - N * (1 - y / (1 - p) ^ 2)
        = (N / (1 - p) ^ 2 - Dc p t) * (y - x) := by
      have : Dc p t * (1 - y) - N * (1 - y / (1 - p) ^ 2)
          = (Dc p t * (1 - x) - N * (1 - x / (1 - p) ^ 2)) + (N / (1 - p) ^ 2 - Dc p t) * (y - x) := by
        field_simp; ring
      rw [this, hax, zero_add]
    have hm : Dc p t * (1 - y) - N * (1 - y / (1 - p) ^ 2)
        ≤ max 0 (Dc p t * (1 - y) - N * (1 - y / (1 - p) ^ 2)) := le_max_right _ _
    nlinarith [mul_nonneg s2.le (sub_nonneg.2 hyx)]

/-- Testing one marked singleton together with an unmarked coordinate. -/
lemma scal_two1 {Wt W0 F σ η : ℝ} (hW : 0 < Wt) (hsum : Wt = F + σ + η)
    (hW0 : W0 = (1 - p) ^ 2 * F) (hF : 0 ≤ F) (hσ : 0 ≤ σ) (hη : 0 ≤ η) :
    Bc p t * Wt ≤ Wt * Lk 2 t (W0 / Wt) + max 0 (Dc p t * (Wt - W0) - N * η) := by
  have hq := h.q_pos
  have hq2 : 0 < (1 - p) ^ 2 := by positivity
  have h0 : 0 ≤ W0 := by rw [hW0]; positivity
  have h1 : W0 ≤ Wt := by
    rw [hW0, hsum]; nlinarith [show (1 - p) ^ 2 ≤ 1 by nlinarith [h.q_lt]]
  set y := W0 / Wt with hy
  have hy0 : 0 ≤ y := div_nonneg h0 hW.le
  have hy1 : y ≤ 1 := (div_le_one hW).2 h1
  have hc := corner_bound h y
  have hell := g_ge_ell h.z_pos h.z_lt hy0 hy1
  have hW0' : W0 = y * Wt := by rw [hy]; field_simp
  -- `η ≤ W - W0/q²`
  have hηle : η ≤ Wt - W0 / (1 - p) ^ 2 := by
    rw [hW0, mul_div_cancel_left₀ _ hq2.ne']; linarith
  have hmax : Wt * max 0 (Dc p t * (1 - y) - N * (1 - y / (1 - p) ^ 2))
      ≤ max 0 (Dc p t * (Wt - W0) - N * η) := by
    rw [mul_max_of_nonneg _ _ hW.le, mul_zero]
    refine max_le_max le_rfl ?_
    have : Wt * (Dc p t * (1 - y) - N * (1 - y / (1 - p) ^ 2))
        = Dc p t * (Wt - W0) - N * (Wt - W0 / (1 - p) ^ 2) := by
      rw [hW0']; field_simp
    rw [this]; nlinarith [h.N_pos]
  rw [W_mul_Lk 2 t hW, ← hy]
  have e : Wt * (2 * t * y) = ((2 : ℕ) : ℝ) * t * W0 := by rw [hW0']; push_cast; ring
  have h3 := mul_le_mul_of_nonneg_left hc hW.le
  have hg := mul_le_mul_of_nonneg_left hell hW.le
  rw [mul_add, mul_add] at h3
  linarith

/-- Generic dropping step. -/
lemma scal_drop {k : ℕ} {w m Wt W0 : ℝ} (hW : 0 < Wt) (h0 : 0 ≤ W0) (hle : W0 ≤ w * Wt)
    (hw0 : 0 < w) (hw1 : w < 1) (hslope : 0 < -(g' w + k * t)) (hval : 0 < Lk k t w - m) :
    m * Wt ≤ Wt * Lk k t (W0 / Wt) := by
  have hy0 : 0 ≤ W0 / Wt := div_nonneg h0 hW.le
  have hyw : W0 / Wt ≤ w := (div_le_iff₀ hW).2 hle
  have := Lk_ge_of_le (k := k) (t := t) hw0 hw1 hy0 hyw (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left this hW.le]

lemma q_pow_le_half {k : ℕ} (hk : 2 ≤ k) : (1 - p) ^ k ≤ 1 / 2 := by
  have hq := h.q_pos
  calc (1 - p) ^ k ≤ (1 - p) ^ 2 := pow_le_pow_of_le_one hq.le h.q_lt.le hk
    _ ≤ 1 / 2 := h.q_sq_le

/-- Pools of size `5..10`: drop all touched marks. -/
lemma scal_large {k : ℕ} (hk5 : 5 ≤ k) (hk10 : k ≤ 10) {Wt W0 : ℝ} (hW : 0 < Wt) (h0 : 0 ≤ W0)
    (hle : W0 ≤ (1 - p) ^ k * Wt) :
    k * Dc p t * Wt ≤ Wt * Lk k t (W0 / Wt) := by
  have hy0 : 0 ≤ W0 / Wt := div_nonneg h0 hW.le
  have hyw : W0 / Wt ≤ (1 - p) ^ k := (div_le_iff₀ hW).2 hle
  have hg := g_anti hy0 hyw (q_pow_le_half h (by omega))
  have hL := h.large k hk5 hk10
  rw [W_mul_Lk k t hW]
  have : 0 ≤ (k : ℝ) * t * W0 := by have := h.t_nonneg; positivity
  nlinarith

/-- The tail estimate for pools of size at least `11`. -/
lemma tail_poly {k : ℕ} (hk : 11 ≤ k) :
    (k : ℝ) * (7 / 100 * (1 - p) ^ k + 46 / 100 * (1 - p) ^ (k - 1))
      ≤ 11 * (7 / 100 * Qc ^ 11 + 46 / 100 * Qc ^ 10) := by
  have hq := h.q_pos
  have hqQ := h.q_le_Q
  have hQ : Qc = 72 / 100 := rfl
  -- `k Q^k` and `k Q^(k-1)` decrease for `k ≥ 11`
  have dec : ∀ m : ℕ, 11 ≤ m → (m : ℝ) * Qc ^ (m - 10) ≤ 11 * Qc := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have e : m + 1 - 10 = (m - 10) + 1 := by omega
      rw [e, pow_succ]
      have hm' : (11 : ℝ) ≤ m := by exact_mod_cast hm
      have hQp : 0 ≤ Qc ^ (m - 10) := by rw [hQ]; positivity
      have : ((m : ℝ) + 1) * Qc ≤ m := by rw [hQ]; nlinarith
      push_cast
      nlinarith
  have hk1 := dec k hk
  have hpow : ∀ j : ℕ, (1 - p) ^ j ≤ Qc ^ j := fun j => pow_le_pow_left₀ hq.le hqQ j
  have e1 : (1 - p) ^ k ≤ Qc ^ 10 * Qc ^ (k - 10) := by
    rw [← pow_add, show 10 + (k - 10) = k by omega]; exact hpow k
  have e2 : (1 - p) ^ (k - 1) ≤ Qc ^ 9 * Qc ^ (k - 10) := by
    rw [← pow_add, show 9 + (k - 10) = k - 1 by omega]; exact hpow (k - 1)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hQ9 : 0 ≤ Qc ^ 9 := by rw [hQ]; positivity
  have hQ10 : 0 ≤ Qc ^ 10 := by rw [hQ]; positivity
  calc (k : ℝ) * (7 / 100 * (1 - p) ^ k + 46 / 100 * (1 - p) ^ (k - 1))
      ≤ k * (7 / 100 * (Qc ^ 10 * Qc ^ (k - 10)) + 46 / 100 * (Qc ^ 9 * Qc ^ (k - 10))) := by
        gcongr
    _ = (7 / 100 * Qc ^ 10 + 46 / 100 * Qc ^ 9) * (k * Qc ^ (k - 10)) := by ring
    _ ≤ (7 / 100 * Qc ^ 10 + 46 / 100 * Qc ^ 9) * (11 * Qc) := by gcongr
    _ = 11 * (7 / 100 * Qc ^ 11 + 46 / 100 * Qc ^ 10) := by ring

lemma scal_tail_slack {k : ℕ} (hk : 11 ≤ k) {σ : ℝ}
    (hσ : 11 * (7 / 100 * Qc ^ 11 + 46 / 100 * Qc ^ 10) + σ ≤ g (Qc ^ 11)) {Wt W0 : ℝ}
    (hW : 0 < Wt) (h0 : 0 ≤ W0) (hle : W0 ≤ (1 - p) ^ k * Wt) :
    ((k : ℝ) * (7 / 100 * (1 - p) ^ k + 46 / 100 * (1 - p) ^ (k - 1)) + σ) * Wt
      ≤ Wt * Lk k t (W0 / Wt) := by
  have hq := h.q_pos
  have hy0 : 0 ≤ W0 / Wt := div_nonneg h0 hW.le
  have hyw : W0 / Wt ≤ (1 - p) ^ k := (div_le_iff₀ hW).2 hle
  have hQk : (1 - p) ^ k ≤ Qc ^ 11 :=
    le_trans (pow_le_pow_of_le_one hq.le h.q_lt.le hk) (pow_le_pow_left₀ hq.le h.q_le_Q 11)
  have hQhalf : Qc ^ 11 ≤ 1 / 2 := by unfold Qc; norm_num
  have hg := g_anti hy0 (le_trans hyw hQk) hQhalf
  have hp := tail_poly h hk
  rw [W_mul_Lk k t hW]
  have : 0 ≤ (k : ℝ) * t * W0 := by have := h.t_nonneg; positivity
  have hsum : (k : ℝ) * (7 / 100 * (1 - p) ^ k + 46 / 100 * (1 - p) ^ (k - 1)) + σ
      ≤ g (W0 / Wt) := by linarith
  have := mul_le_mul_of_nonneg_left hsum hW.le
  linarith

lemma scal_tail {k : ℕ} (hk : 11 ≤ k) {Wt W0 : ℝ} (hW : 0 < Wt) (h0 : 0 ≤ W0)
    (hle : W0 ≤ (1 - p) ^ k * Wt) :
    (k : ℝ) * (7 / 100 * (1 - p) ^ k + 46 / 100 * (1 - p) ^ (k - 1)) * Wt
      ≤ Wt * Lk k t (W0 / Wt) := by
  have := scal_tail_slack h hk (σ := 0) (by linarith [h.tail]) hW h0 hle
  linarith

end cases

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
