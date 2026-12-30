import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Strict
import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.RecursionBound

/-!
# Theorem 3: the explicit bound `Φ_d^* ≤ U(d)`

Stopping-time analysis of the recursion, written as an induction:
for every `n ≥ 1` and `p ∈ [0,1]` there is `m ∈ [1,n]` with
`Φ_n(p) ≤ (m/(m+1))^{n-m} V_m`, where `V_1 = 1`, `V_2 = log₂(5/4)` and
`V_m = b₁(m, 1/m)` for `m ≥ 3`; each such term is at most `U(d)`.
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Real Set

/-- The stopping value `V_m`. -/
noncomputable def Vstop (m : ℕ) : ℝ :=
  if m ≤ 1 then 1 else if m = 2 then logb 2 (5 / 4) else b1 m (1 / m)

/-- `F(t) = ln t + 1/t`. -/
noncomputable def Fn (t : ℝ) : ℝ := log t + 1 / t

lemma Fn_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ Fn t := by
  unfold Fn
  have := log_nonneg ht
  have : 0 < 1 / t := by positivity
  linarith

lemma Fn_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) : Fn s ≤ Fn t := by
  unfold Fn
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have h1 := one_sub_inv_le_log_of_pos (div_pos ht0 hs0)
  rw [log_div ht0.ne' hs0.ne', inv_div] at h1
  have h2 : 1 / s - 1 / t ≤ 1 - s / t := by
    rw [div_sub_div _ _ hs0.ne' ht0.ne', one_sub_div ht0.ne', div_le_div_iff₀ (by positivity) ht0]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) ht0.le) (sub_nonneg.mpr hs)]
  linarith

lemma Ubound_eq (d : ℕ) :
    Ubound d = 4 / (exp 1 * ((d : ℝ) - 1) ^ 2) * (Fn ((d : ℝ) - 1) / log 2) := by
  unfold Ubound Fn logb
  congr 1
  rw [add_div, div_div]

/-- Fact (2): `b₁(m, 1/m) ≤ (ln m + 1/m)/(m² ln 2)`. -/
lemma b1_inv_le {m : ℕ} (hm : 2 ≤ m) : b1 m (1 / m) ≤ 1 / (m : ℝ) ^ 2 * (Fn m / log 2) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set u : ℝ := 1 / m with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [hu, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have hlogm : log (m : ℝ) = - log u := by rw [hu, one_div, log_inv, neg_neg]
  have hE1 : binEntropy (u / m) = u ^ 2 * (2 * log m) - (1 - u ^ 2) * log (1 - u ^ 2) := by
    have e : u / m = u ^ 2 := by rw [hu]; ring
    rw [e, binEntropy, log_inv (1 - u ^ 2), log_inv, log_pow, hlogm]; push_cast; ring
  have hE2 : binEntropy u = u * log m - (1 - u) * log (1 - u) := by
    rw [binEntropy, log_inv (1 - u), log_inv, hlogm]; ring
  have hA : -(1 - u ^ 2) * log (1 - u ^ 2) ≤ u ^ 2 := by
    have hpos : 0 < 1 - u ^ 2 := by nlinarith
    have := one_sub_inv_le_log_of_pos hpos
    have h' : (1 - u ^ 2) * (1 - (1 - u ^ 2)⁻¹) = -u ^ 2 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left this hpos.le]
  have hB : u * (1 - u) * log (1 - u) ≤ u * (1 - u) * (-u) := by
    have := log_le_sub_one_of_pos (show 0 < 1 - u by linarith)
    apply mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
  unfold b1 h2
  rw [hE1, hE2]
  unfold Fn
  rw [← hu]
  have hl := log_two_pos'
  rw [show 1 / (m : ℝ) ^ 2 = u ^ 2 by rw [hu]; ring]
  have key : u ^ 2 * (2 * log m) - (1 - u ^ 2) * log (1 - u ^ 2) -
      u * (u * log m - (1 - u) * log (1 - u)) ≤ u ^ 2 * (log m + u) := by nlinarith
  have hL : (u ^ 2 * (2 * log m) - (1 - u ^ 2) * log (1 - u ^ 2)) / log 2 -
      u * ((u * log m - (1 - u) * log (1 - u)) / log 2) =
      (u ^ 2 * (2 * log m) - (1 - u ^ 2) * log (1 - u ^ 2) -
        u * (u * log m - (1 - u) * log (1 - u))) / log 2 := by ring
  have hR : u ^ 2 * ((log m + u) / log 2) = u ^ 2 * (log m + u) / log 2 := by ring
  rw [hL, hR]
  exact div_le_div_of_nonneg_right key hl.le

/-- Fact (1): `1/m ≤ p_max(m)` for `m ≥ 3`. -/
lemma inv_le_pMax {m : ℕ} (hm : 3 ≤ m) : 1 / (m : ℝ) ≤ pMax m := by
  rcases (show m = 3 ∨ 4 ≤ m by omega) with rfl | hm4
  · rw [pMax_three]; norm_num
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have ha := aCoef_pos (m := k + 1) (by omega)
  have haeq := aCoef_succ k
  unfold pMax
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  -- need `1 + a ≤ (k+1)^2 a`, i.e. `(k+1)^{k+1} ≤ (k+2) k^{k+1}`
  set r : ℝ := 1 / (k : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr3 : r ≤ 1 / 3 := by rw [hr, div_le_div_iff₀ hk0 (by norm_num)]; linarith
  have hpow : (1 + r) ^ (k + 1) ≤ 4 := by
    have h1 : (1 + r) ^ k ≤ exp 1 := by
      calc (1 + r) ^ k ≤ exp r ^ k := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp r]) _
        _ = exp 1 := by rw [← exp_nat_mul]; congr 1; rw [hr]; field_simp
    have he := exp_one_lt_d9
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 + r) ^ k := by positivity
    nlinarith
  have ek : (k : ℝ) + 1 = k * (1 + r) := by rw [hr]; field_simp
  rw [haeq]
  have hkpow : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hkpow1 : (0 : ℝ) < ((k : ℝ) + 1) ^ (k + 1) := by positivity
  rw [one_mul, one_add_div hkpow1.ne',
    show ((k : ℝ) + 1) * ((k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1)) * ((k : ℝ) + 1) =
      (((k : ℝ) + 1) ^ 2 * (k : ℝ) ^ k) / ((k : ℝ) + 1) ^ (k + 1) by ring,
    div_le_div_iff_of_pos_right hkpow1]
  have e2 : ((k : ℝ) + 1) ^ (k + 1) = (k : ℝ) ^ (k + 1) * (1 + r) ^ (k + 1) := by
    rw [ek, mul_pow]
  have hkk : (k : ℝ) ^ (k + 1) = k * k ^ k := by rw [pow_succ]; ring
  rw [e2, hkk]
  have h4 : (k : ℝ) * k ^ k * (1 + r) ^ (k + 1) ≤ 4 * (k * k ^ k) := by
    have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ k * k ^ k)
    linarith
  have h5 : (4 * (k : ℝ) + 1) * k ^ k ≤ ((k : ℝ) + 1) ^ 2 * k ^ k :=
    mul_le_mul_of_nonneg_right (by nlinarith) hkpow.le
  linarith

/-- **Stopping-time induction.** -/
lemma stopping : ∀ n : ℕ, 1 ≤ n → ∀ p ∈ Icc (0 : ℝ) 1, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
    (m = n ∨ 1 / ((m : ℝ) + 1) < p) ∧ Phi n p ≤ ((m : ℝ) / (m + 1)) ^ (n - m) * Vstop m := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro p hp
    refine ⟨1, le_rfl, le_rfl, Or.inl rfl, ?_⟩
    simp only [Nat.sub_self, pow_zero, one_mul, Vstop, le_refl, if_true]
    exact h2_le_one p
  | succ n hn IH =>
    intro p hp
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · refine ⟨2, by norm_num, le_rfl, Or.inl rfl, ?_⟩
      simp only [Nat.sub_self, pow_zero, one_mul, Vstop]
      norm_num
      rw [← PhiStar_two]; exact Phi_le_PhiStar 2 hp
    by_cases hsmall : p ≤ 1 / ((n : ℝ) + 1)
    · refine ⟨n + 1, by omega, le_rfl, Or.inl rfl, ?_⟩
      simp only [Nat.sub_self, pow_zero, one_mul, Vstop]
      rw [if_neg (by omega), if_neg (by omega)]
      have hpm := inv_le_pMax (m := n + 1) (by omega)
      push_cast at hpm ⊢
      exact (Phi_le_b1 (by omega) p).trans
        (b1_monotoneOn (by omega) ⟨hp.1, hsmall.trans hpm⟩ ⟨by positivity, hpm⟩ hsmall)
    push_neg at hsmall
    obtain ⟨s, hs, hseq⟩ := exists_eq_runMax (continuous_Phi n) (fun _ h => Phi_le_one n h) hp.1
    obtain ⟨m, hm1, hmn, hor, hb⟩ := IH s ⟨hs.1, hs.2.trans hp.2⟩
    have hpm : 1 / ((m : ℝ) + 1) < p := by
      rcases hor with h | h
      · rw [h]; exact hsmall
      · exact h.trans_le hs.2
    refine ⟨m, hm1, by omega, Or.inr hpm, ?_⟩
    have hrec := Phi_le_rec (d := n + 1) (by omega) p
    rw [show n + 1 - 1 = n from rfl, ← hseq] at hrec
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1p : 1 - p ≤ (m : ℝ) / (m + 1) := by
      have : (m : ℝ) / (m + 1) = 1 - 1 / ((m : ℝ) + 1) := by field_simp; ring
      rw [this]; linarith
    have hPhi0 := Phi_nonneg n ⟨hs.1, hs.2.trans hp.2⟩
    have hq0 : (0 : ℝ) ≤ (m : ℝ) / (m + 1) := by positivity
    calc Phi (n + 1) p ≤ (1 - p) * Phi n s := hrec
      _ ≤ (m : ℝ) / (m + 1) * Phi n s := mul_le_mul_of_nonneg_right h1p hPhi0
      _ ≤ (m : ℝ) / (m + 1) * (((m : ℝ) / (m + 1)) ^ (n - m) * Vstop m) :=
          mul_le_mul_of_nonneg_left hb hq0
      _ = ((m : ℝ) / (m + 1)) ^ (n + 1 - m) * Vstop m := by
          rw [show n + 1 - m = (n - m) + 1 by omega, pow_succ]; ring

/-! ### Bounding each stopping term by `U(d)` -/

lemma logb_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ logb 2 x := by
  calc (1 : ℝ) = logb 2 2 := (logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)).symm
    _ ≤ logb 2 x := logb_le_logb_of_le (by norm_num) (by norm_num) hx

lemma logb_ge_two {x : ℝ} (hx : 4 ≤ x) : 2 ≤ logb 2 x := by
  have h4 : logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_pow, logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    norm_num
  calc (2 : ℝ) = logb 2 4 := h4.symm
    _ ≤ logb 2 x := logb_le_logb_of_le (by norm_num) (by norm_num) hx

lemma Ubound_ge_log {d : ℕ} (hd : 3 ≤ d) :
    4 / (exp 1 * ((d : ℝ) - 1) ^ 2) * logb 2 ((d : ℝ) - 1) ≤ Ubound d := by
  unfold Ubound
  have hν : (2 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : 0 ≤ 1 / (((d : ℝ) - 1) * log 2) := by
    have := log_two_pos'; apply div_nonneg zero_le_one; nlinarith
  linarith

lemma nat_sq_le_pow_two (n : ℕ) : 8 * n ^ 2 ≤ 9 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases (show n ≤ 2 ∨ 3 ≤ n by omega) with h | h
    · interval_cases n <;> norm_num
    · have h2 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      calc 8 * (n + 1) ^ 2 ≤ 8 * (2 * n ^ 2) := Nat.mul_le_mul_left _ h2
        _ = 2 * (8 * n ^ 2) := by ring
        _ ≤ 2 * (9 * 2 ^ n) := Nat.mul_le_mul_left _ ih
        _ = 9 * 2 ^ (n + 1) := by ring

lemma nat_sq_le_pow_three (k : ℕ) : (k + 1) ^ 2 * 2 ^ k ≤ 5 * 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases (show k ≤ 3 ∨ 4 ≤ k by omega) with h | h
    · interval_cases k <;> norm_num
    · have : 2 * (k + 2) ^ 2 ≤ 3 * (k + 1) ^ 2 := by nlinarith
      rw [pow_succ, pow_succ]
      calc (k + 1 + 1) ^ 2 * (2 ^ k * 2) = 2 * (k + 2) ^ 2 * 2 ^ k := by ring
        _ ≤ 3 * (k + 1) ^ 2 * 2 ^ k := Nat.mul_le_mul_right _ this
        _ = 3 * ((k + 1) ^ 2 * 2 ^ k) := by ring
        _ ≤ 3 * (5 * 3 ^ k) := Nat.mul_le_mul_left _ ih
        _ = 5 * (3 ^ k * 3) := by ring

lemma exp_one_lt_three : exp 1 < 3 := by have := exp_one_lt_d9; norm_num at this ⊢; linarith

lemma exp_one_gt_two : 2 < exp 1 := by have := exp_one_gt_d9; norm_num at this ⊢; linarith

/-- Case `m = 1`. -/
lemma term_one_le {d : ℕ} (hd : 3 ≤ d) :
    ((1 : ℝ) / (1 + 1)) ^ (d - 1) * 1 ≤ Ubound d := by
  refine le_trans ?_ (Ubound_ge_log hd)
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [show n + 1 - 1 = n from rfl]
  push_cast
  rw [add_sub_cancel_right]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlog := logb_ge_one hn2
  have hnat : (8 : ℝ) * (n : ℝ) ^ 2 ≤ 9 * 2 ^ n := by exact_mod_cast nat_sq_le_pow_two n
  have he := exp_one_lt_three
  have he0 := exp_pos 1
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [mul_one, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, one_div_pow,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_div_mul_eq_div, div_le_iff₀ h2n]
  have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 4 * 2 ^ n),
    mul_le_mul_of_nonneg_right he.le hsq]

/-- Case `m = 2`. -/
lemma term_two_le {d : ℕ} (hd : 3 ≤ d) :
    ((2 : ℝ) / (2 + 1)) ^ (d - 2) * logb 2 (5 / 4) ≤ Ubound d := by
  refine le_trans ?_ (Ubound_ge_log hd)
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [show k + 2 - 2 = k from rfl]
  push_cast
  rw [show (k : ℝ) + 2 - 1 = k + 1 by ring]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hnat : ((k : ℝ) + 1) ^ 2 * 2 ^ k ≤ 5 * 3 ^ k := by exact_mod_cast nat_sq_le_pow_three k
  have hl54 := logb_five_fourths_le
  have hl54' := logb_five_fourths_pos
  have he := exp_one_lt_three
  have he0 := exp_pos 1
  have h3k : (0 : ℝ) < 3 ^ k := by positivity
  have hq : ((2 : ℝ) / (2 + 1)) ^ k = 2 ^ k / 3 ^ k := by rw [div_pow]; norm_num
  rw [hq, div_mul_eq_mul_div, div_le_iff₀ h3k, div_mul_eq_mul_div, mul_comm _ (3 ^ k : ℝ),
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  -- goal: `2^k * log₂(5/4) * (e (k+1)^2) ≤ 3^k * 4 * log₂(k+1)`
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · have hlog := logb_ge_one (x := (1 : ℝ) + 1) (by norm_num)
    push_cast at hlog ⊢; norm_num at hlog ⊢
    nlinarith
  · have hlog := logb_ge_one (x := (2 : ℝ) + 1) (by norm_num)
    push_cast at hlog ⊢; norm_num at hlog ⊢
    nlinarith
  · have hk3r : (4 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
    have hlog := logb_ge_two hk3r
    have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
    have hA : 2 ^ k * logb 2 (5 / 4) * (exp 1 * ((k : ℝ) + 1) ^ 2) ≤ 2 ^ k * (1 / 3) * (3 * ((k : ℝ) + 1) ^ 2) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hl54 h2k) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right he.le (by positivity)
    have hB : 2 ^ k * (1 / 3) * (3 * ((k : ℝ) + 1) ^ 2) ≤ 5 * 3 ^ k := by nlinarith
    have hC : 5 * 3 ^ k ≤ (3 : ℝ) ^ k * 4 * logb 2 ((k : ℝ) + 1) := by nlinarith
    linarith

/-- The geometric factor `(m/(m+1))^{d-m} / m² ≤ 4 / (e (d-1)²)` for `1 ≤ m ≤ d-1`. -/
lemma geom_factor_le {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m + 1 ≤ d) :
    ((m : ℝ) / (m + 1)) ^ (d - m) * (1 / (m : ℝ) ^ 2) ≤ 4 / (exp 1 * ((d : ℝ) - 1) ^ 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hM0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have he := exp_one_lt_three
  have he0 := exp_pos 1
  rcases (show m + 1 = d ∨ m + 2 ≤ d by omega) with h | h
  · subst h
    rw [show m + 1 - m = 1 by omega, pow_one]
    push_cast
    rw [add_sub_cancel_right]
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) * (exp 1 * m ^ 2) ≤ 4 * (((m : ℝ) + 1) * m ^ 2) := by
      have h3 : (0 : ℝ) ≤ (m : ℝ) * m ^ 2 := by positivity
      have h4 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show exp 1 ≤ 4 by linarith) h3]
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, d = m + 2 + k := ⟨d - (m + 2), by omega⟩
    subst hk
    rw [show m + 2 + k - m = k + 2 by omega]
    push_cast
    set M : ℝ := (m : ℝ) + 1 with hM
    have hν : (m : ℝ) + 2 + k - 1 = M + k := by rw [hM]; ring
    rw [hν]
    -- `(m/M)^{k+2} / m^2 = (m/M)^k / M^2`
    have e1 : ((m : ℝ) / M) ^ (k + 2) * (1 / (m : ℝ) ^ 2) = ((m : ℝ) / M) ^ k / M ^ 2 := by
      rw [pow_add]; field_simp
    rw [e1]
    have hq : (m : ℝ) / M = 1 + (-(1 / M)) := by rw [hM]; field_simp; ring
    have hq0 : (0 : ℝ) ≤ (m : ℝ) / M := by positivity
    have hpow : ((m : ℝ) / M) ^ k ≤ exp (-(k / M)) := by
      calc ((m : ℝ) / M) ^ k ≤ exp (-(1 / M)) ^ k :=
            pow_le_pow_left₀ hq0 (by rw [hq]; linarith [add_one_le_exp (-(1 / M))]) _
        _ = exp (-(k / M)) := by rw [← exp_nat_mul]; congr 1; ring
    set u : ℝ := (M + k) / M with hu
    have hu1 : 1 ≤ u := by
      rw [hu, le_div_iff₀ hM0]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hku : (k : ℝ) / M = u - 1 := by rw [hu]; field_simp; ring
    have hkey : u ^ 2 * exp (1 - u) ≤ 4 / exp 1 := by
      have h1 : u / 2 ≤ exp (u / 2 - 1) := by linarith [add_one_le_exp (u / 2 - 1)]
      have h2 : (u / 2) ^ 2 ≤ exp (u / 2 - 1) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      rw [← exp_nat_mul] at h2
      have h3 : exp ((2 : ℕ) * (u / 2 - 1)) * exp (1 - u) = exp (-1) := by
        rw [← exp_add]; congr 1; push_cast; ring
      have h4 : exp (-1) = 1 / exp 1 := by rw [exp_neg, one_div]
      have hpos := exp_pos (1 - u)
      have : u ^ 2 * exp (1 - u) ≤ 4 * (exp ((2 : ℕ) * (u / 2 - 1)) * exp (1 - u)) := by
        nlinarith
      rw [h3, h4] at this
      have e4 : 4 * (1 / exp 1) = 4 / exp 1 := by ring
      linarith
    rw [hku] at hpow
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- `(m/M)^k * (e (M+k)^2) ≤ 4 M^2`
    have hMk : (M + k) = u * M := by rw [hu]; field_simp
    rw [hMk]
    have e2 : exp (-(u - 1)) = exp (1 - u) := by congr 1; ring
    rw [e2] at hpow
    have hpos : (0 : ℝ) ≤ exp 1 * (u * M) ^ 2 := by positivity
    calc ((m : ℝ) / M) ^ k * (exp 1 * (u * M) ^ 2) ≤ exp (1 - u) * (exp 1 * (u * M) ^ 2) :=
          mul_le_mul_of_nonneg_right hpow hpos
      _ = exp 1 * M ^ 2 * (u ^ 2 * exp (1 - u)) := by ring
      _ ≤ exp 1 * M ^ 2 * (4 / exp 1) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 4 * M ^ 2 := by field_simp

/-- Case `3 ≤ m ≤ d - 1`. -/
lemma term_mid_le {d m : ℕ} (hm3 : 3 ≤ m) (hmd : m + 1 ≤ d) :
    ((m : ℝ) / (m + 1)) ^ (d - m) * b1 m (1 / m) ≤ Ubound d := by
  rw [Ubound_eq]
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmν : (m : ℝ) ≤ (d : ℝ) - 1 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hmd
    push_cast at this; linarith
  have hb := b1_inv_le (m := m) (by omega)
  have hF := Fn_mono hm1r hmν
  have hF0 := Fn_nonneg hm1r
  have hl := log_two_pos'
  have hg := geom_factor_le (by omega) hmd
  have hq0 : (0 : ℝ) ≤ ((m : ℝ) / (m + 1)) ^ (d - m) := by positivity
  calc ((m : ℝ) / (m + 1)) ^ (d - m) * b1 m (1 / m)
      ≤ ((m : ℝ) / (m + 1)) ^ (d - m) * (1 / (m : ℝ) ^ 2 * (Fn m / log 2)) :=
        mul_le_mul_of_nonneg_left hb hq0
    _ = (((m : ℝ) / (m + 1)) ^ (d - m) * (1 / (m : ℝ) ^ 2)) * (Fn m / log 2) := by ring
    _ ≤ 4 / (exp 1 * ((d : ℝ) - 1) ^ 2) * (Fn ((d : ℝ) - 1) / log 2) :=
        mul_le_mul hg (div_le_div_of_nonneg_right hF hl.le) (div_nonneg hF0 hl.le) (by positivity)

/-- Case `m = d`. -/
lemma term_top_le {d : ℕ} (hd : 3 ≤ d) : b1 d (1 / d) ≤ Ubound d := by
  rw [Ubound_eq]
  refine (b1_inv_le (by omega)).trans ?_
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set ν : ℝ := (d : ℝ) - 1 with hν
  have hν2 : 2 ≤ ν := by linarith
  have hdν : (d : ℝ) = ν + 1 := by rw [hν]; ring
  rw [hdν]
  unfold Fn
  have hl := log_two_pos'
  have hl2 := log_two_gt_d9
  have he := exp_one_lt_d9
  have he2 := exp_one_gt_two
  have hν0 : 0 < ν := by linarith
  -- `ln(ν+1) ≤ ln ν + 1/ν`
  have hlog1 : log (ν + 1) ≤ log ν + 1 / ν := by
    have := log_le_sub_one_of_pos (show 0 < (ν + 1) / ν by positivity)
    rw [log_div (by linarith) hν0.ne'] at this
    have e : (ν + 1) / ν - 1 = 1 / ν := by field_simp; ring
    linarith
  have hlogν : log 2 ≤ log ν := log_le_log (by norm_num) hν2
  -- reduce to `(ln ν + 2/ν) ≤ (4/e)(ln ν + 1/ν)` after scaling
  have hLHS : 1 / (ν + 1) ^ 2 * ((log (ν + 1) + 1 / (ν + 1)) / log 2) =
      ((log (ν + 1) + 1 / (ν + 1)) / (ν + 1) ^ 2) / log 2 := by ring
  have hRHS : 4 / (exp 1 * ν ^ 2) * ((log ν + 1 / ν) / log 2) =
      ((4 * (log ν + 1 / ν) / exp 1) / ν ^ 2) / log 2 := by ring
  rw [hLHS, hRHS]
  apply div_le_div_of_nonneg_right _ hl.le
  have hA : (log (ν + 1) + 1 / (ν + 1)) / (ν + 1) ^ 2 ≤ (log (ν + 1) + 1 / (ν + 1)) / ν ^ 2 := by
    apply div_le_div_of_nonneg_left _ (by positivity) (by nlinarith)
    have := log_nonneg (show (1 : ℝ) ≤ ν + 1 by linarith)
    have : 0 < 1 / (ν + 1) := by positivity
    linarith
  refine hA.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [le_div_iff₀ (exp_pos 1)]
  have h1 : 1 / (ν + 1) ≤ 1 / ν := one_div_le_one_div_of_le hν0 (by linarith)
  have h2 : 1 / ν ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hν2
  have h3 : 0 < 1 / ν := by positivity
  -- `(ln ν + 2/ν) e ≤ 4 (ln ν + 1/ν)` ⟸ `(2e - 4)/ν ≤ (4 - e) ln ν`
  have h4 : (2 * exp 1 - 4) * (1 / ν) ≤ (2 * exp 1 - 4) * (1 / 2) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h5 : (4 - exp 1) * log 2 ≤ (4 - exp 1) * log ν := mul_le_mul_of_nonneg_left hlogν (by linarith)
  norm_num at hl2 he
  nlinarith

/-- **Theorem 3 (finite part).** `Φ_d^* ≤ U(d)` for every `d ≥ 3`. -/
theorem PhiStar_le_Ubound {d : ℕ} (hd : 3 ≤ d) : PhiStar d ≤ Ubound d := by
  apply PhiStar_le
  intro p hp
  obtain ⟨m, hm1, hmd, -, hb⟩ := stopping d (by omega) p hp
  refine hb.trans ?_
  rcases (show m = 1 ∨ m = 2 ∨ (3 ≤ m ∧ m + 1 ≤ d) ∨ m = d by omega) with
    rfl | rfl | ⟨hm3, hmd'⟩ | rfl
  · simpa [Vstop] using term_one_le hd
  · simpa [Vstop] using term_two_le hd
  · have : Vstop m = b1 m (1 / m) := by
      simp only [Vstop]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; exact term_mid_le hm3 hmd'
  · have : Vstop m = b1 m (1 / m) := by
      simp only [Vstop]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this, Nat.sub_self, pow_zero, one_mul]; exact term_top_le hd

/-- **Theorem 3.** `R(d) ≤ Φ_d^* ≤ U(d)` for every `d ≥ 3`. -/
theorem rate_le_Ubound {d : ℕ} (hd : 3 ≤ d) : rate d ≤ PhiStar d ∧ PhiStar d ≤ Ubound d :=
  ⟨rate_le_PhiStar (by omega), PhiStar_le_Ubound hd⟩

/-- The numerical bracket `4/e ∈ [1.47151776, 1.47151777]` and `e/4 ∈ [0.67957045, 0.67957046]`. -/
theorem four_div_e_bracket :
    (1.47151776 : ℝ) ≤ 4 / exp 1 ∧ 4 / exp 1 ≤ 1.47151777 ∧
    (0.67957045 : ℝ) ≤ exp 1 / 4 ∧ exp 1 / 4 ≤ 0.67957046 := by
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have h0 := exp_pos 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h0]; norm_num at h1 h2 ⊢; nlinarith
  · rw [div_le_iff₀ h0]; norm_num at h1 h2 ⊢; nlinarith
  · norm_num at h1 h2 ⊢; linarith
  · norm_num at h1 h2 ⊢; linarith

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
