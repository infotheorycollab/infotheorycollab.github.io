import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Sieve

/-! Partial summation for Theorem 3.

* A discrete Abel summation identity and the lower bound
  `∑_{p ∈ 𝒜_a} 1/p ≥ κ (log log V - log log t₁) - 1` from a linear lower bound
  `θ_{a,Y}(n) ≥ κ n` (Step 1).
* The upper bound `∑_{p ≤ X, p ≡ 1 (ℓ)} 1/p ≤ (1 + log ℓ)/ℓ + (6 + 6 log log X)/(ℓ - 1)`,
  from the cited Brun–Titchmarsh inequality (Step 2). -/

noncomputable section

open Real Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

/-- Discrete Abel summation. -/
theorem abel_identity (g w : ℕ → ℝ) {M V : ℕ} (hMV : M ≤ V) :
    ∑ m ∈ Ioc M V, g m * w m = (∑ m ∈ Ioc M V, g m) * w V +
      ∑ n ∈ Ico M V, (∑ m ∈ Ioc M n, g m) * (w n - w (n + 1)) := by
  induction V, hMV using Nat.le_induction with
  | base => simp
  | succ V hMV ih =>
    rw [sum_Ioc_succ_top hMV, sum_Ioc_succ_top hMV, sum_Ico_succ_top hMV, ih]
    ring

lemma sum_Ico_telescope (f : ℕ → ℝ) {M V : ℕ} (h : M ≤ V) :
    ∑ n ∈ Ico M V, (f (n + 1) - f n) = f V - f M := by
  induction V, h using Nat.le_induction with
  | base => simp
  | succ V h ih => rw [sum_Ico_succ_top h, ih]; ring

lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- `log log (n+2) - log log (n+1) ≤ n (w(n) - w(n+1))` with `w(n) = 1/(n log n)`. -/
lemma loglog_step {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log ((n : ℝ) + 1 + 1)) - Real.log (Real.log ((n : ℝ) + 1)) ≤
      (n : ℝ) * (1 / ((n : ℝ) * Real.log n) - 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 < Real.log n := Real.log_pos (by linarith)
  have hL01 : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have hL12 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1 + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hL1 : 0 < Real.log ((n : ℝ) + 1) := by linarith
  have hL2 : 0 < Real.log ((n : ℝ) + 1 + 1) := by linarith
  have hi : Real.log (Real.log ((n : ℝ) + 1 + 1)) - Real.log (Real.log ((n : ℝ) + 1)) ≤
      (Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1)) / Real.log ((n : ℝ) + 1) := by
    rw [← Real.log_div hL2.ne' hL1.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hL2 hL1)
    rw [sub_div, div_self hL1.ne']
    exact this
  have hii : Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) by positivity)
    have h' : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      field_simp; ring
    linarith
  have hiii : (n : ℝ) * (1 / ((n : ℝ) * Real.log n) - 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)))
      = 1 / Real.log n - (n : ℝ) / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [mul_sub, mul_one_div, mul_one_div, div_mul_cancel_left₀ hn0, one_div]
  have hiv : 1 / Real.log ((n : ℝ) + 1) ≤ 1 / Real.log n := one_div_le_one_div_of_le hL0 hL01
  have hv : 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))
      = 1 / Real.log ((n : ℝ) + 1) - (n : ℝ) / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by
    field_simp; ring
  have hvi : (Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1)) / Real.log ((n : ℝ) + 1)
      ≤ 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by
    rw [div_le_iff₀ hL1]
    calc _ ≤ 1 / ((n : ℝ) + 1) := hii
      _ = 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) * Real.log ((n : ℝ) + 1) := by
        field_simp
  linarith

/-- **Partial summation, lower bound.** -/
theorem recip_sum_lower (Y a t1 V : ℕ) (ht1 : 4 ≤ t1) (hV : t1 ≤ V) (κ : ℝ) (hκ : 0 ≤ κ)
    (hθ : ∀ n ∈ Icc t1 V, κ * n ≤ thetaSieve Y a n) :
    κ * (Real.log (Real.log ((V : ℝ) + 1)) - Real.log (Real.log ((t1 : ℝ) + 1))) - 1 ≤
      ∑ p ∈ Ioc t1 V with p.Prime ∧ p ≡ a [MOD 8] ∧ Sieved Y p, (1 / (p : ℝ)) := by
  let g : ℕ → ℝ := fun n => if n.Prime ∧ n ≡ a [MOD 8] ∧ Sieved Y n then Real.log n else 0
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log n)
  have hgw : ∑ p ∈ Ioc t1 V with p.Prime ∧ p ≡ a [MOD 8] ∧ Sieved Y p, (1 / (p : ℝ))
      = ∑ m ∈ Ioc t1 V, g m * w m := by
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    simp only [g, w]
    split_ifs with h
    · have h2 : (1 : ℝ) < m := by exact_mod_cast h.1.one_lt
      have hl : 0 < Real.log m := Real.log_pos h2
      have hm : (0 : ℝ) < m := by linarith
      field_simp
    · simp
  have htheta : ∀ n, thetaSieve Y a n = ∑ m ∈ Ioc 0 n, g m := fun n => by
    unfold thetaSieve; rw [sum_filter]
  have hD : thetaSieve Y a t1 ≤ Real.log 4 * t1 := by
    have h1 : thetaSieve Y a t1 ≤ Chebyshev.theta t1 := by
      unfold thetaSieve Chebyshev.theta
      rw [Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
      · intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
      · exact Real.log_natCast_nonneg p
    exact h1.trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _))
  have hG : ∀ n ∈ Icc t1 V, κ * n - thetaSieve Y a t1 ≤ ∑ m ∈ Ioc t1 n, g m := by
    intro n hn
    have hc := sum_Ioc_consecutive g (Nat.zero_le t1) (mem_Icc.1 hn).1
    have e1 := htheta t1
    have e2 := htheta n
    have := hθ n hn
    linarith
  have ht1r : (4 : ℝ) ≤ t1 := by exact_mod_cast ht1
  have hwpos : ∀ n : ℕ, 4 ≤ n → 0 < w n := fun n hn => by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    exact one_div_pos.2 (mul_pos (by linarith) hl)
  have hmono : ∀ n ∈ Ico t1 V, w (n + 1) ≤ w n := by
    intro n hn
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast le_trans ht1 (mem_Ico.1 hn).1
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hl' : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    simp only [w]
    push_cast
    apply one_div_le_one_div_of_le (mul_pos (by linarith) hl)
    exact mul_le_mul (by linarith) hl' hl.le (by linarith)
  have hab := abel_identity g w hV
  have hlow : (κ * V - thetaSieve Y a t1) * w V +
      ∑ n ∈ Ico t1 V, (κ * n - thetaSieve Y a t1) * (w n - w (n + 1))
      ≤ ∑ m ∈ Ioc t1 V, g m * w m := by
    rw [hab]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (hG V (mem_Icc.2 ⟨hV, le_rfl⟩)) (hwpos V (ht1.trans hV)).le
    · exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
        (hG n (Ico_subset_Icc_self hn)) (sub_nonneg.2 (hmono n hn))
  have hexpand : (κ * V - thetaSieve Y a t1) * w V +
      ∑ n ∈ Ico t1 V, (κ * n - thetaSieve Y a t1) * (w n - w (n + 1))
      = κ * (V * w V + ∑ n ∈ Ico t1 V, (n : ℝ) * (w n - w (n + 1)))
        - thetaSieve Y a t1 * (w V + ∑ n ∈ Ico t1 V, (w n - w (n + 1))) := by
    have : ∀ n : ℕ, (κ * n - thetaSieve Y a t1) * (w n - w (n + 1))
        = κ * ((n : ℝ) * (w n - w (n + 1))) - thetaSieve Y a t1 * (w n - w (n + 1)) :=
      fun n => by ring
    simp_rw [this]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    ring
  have htel : w V + ∑ n ∈ Ico t1 V, (w n - w (n + 1)) = w t1 := by
    have := sum_Ico_telescope (fun n => -w n) hV
    simp only [neg_sub_neg] at this
    rw [this]; ring
  let v : ℕ → ℝ := fun n => Real.log (Real.log ((n : ℝ) + 1))
  have hsum : v V - v t1 ≤ ∑ n ∈ Ico t1 V, (n : ℝ) * (w n - w (n + 1)) := by
    rw [← sum_Ico_telescope v hV]
    refine sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := by have := (mem_Ico.1 hn).1; omega
    have := loglog_step hn2
    simp only [v, w]
    push_cast
    exact this
  have hVw : 0 ≤ (V : ℝ) * w V := mul_nonneg (Nat.cast_nonneg _) (hwpos V (ht1.trans hV)).le
  have hDw : thetaSieve Y a t1 * w t1 ≤ 1 := by
    have hl : 0 < Real.log t1 := Real.log_pos (by linarith)
    have hl4 : Real.log 4 ≤ Real.log t1 := Real.log_le_log (by norm_num) ht1r
    calc thetaSieve Y a t1 * w t1 ≤ Real.log 4 * t1 * w t1 :=
          mul_le_mul_of_nonneg_right hD (hwpos t1 ht1).le
      _ = Real.log 4 / Real.log t1 := by
          simp only [w]; field_simp
      _ ≤ 1 := by rw [div_le_one hl]; exact hl4
  have hκsum : κ * (v V - v t1) ≤ κ * (V * w V + ∑ n ∈ Ico t1 V, (n : ℝ) * (w n - w (n + 1))) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ
  rw [hgw]
  have : κ * (Real.log (Real.log ((V : ℝ) + 1)) - Real.log (Real.log ((t1 : ℝ) + 1)))
      = κ * (v V - v t1) := rfl
  rw [this]
  rw [htel] at hexpand
  linarith [hlow, hexpand]

/-! ### Primes in progressions to a prime modulus -/

lemma one_le_of_modEq_one {p ℓ : ℕ} (hp : p.Prime) (h : p ≡ 1 [MOD ℓ]) : ℓ ∣ p - 1 :=
  (Nat.modEq_iff_dvd' hp.one_le).1 h.symm

/-- The Montgomery–Vaughan inequality in the form used: for `n ≥ ℓ² + 1`,
`π(n; ℓ, 1) ≤ 6n / ((ℓ - 1) log n)`. -/
theorem bt_count_bound (hBT : BrunTitchmarsh) {ℓ n : ℕ} (hℓ : ℓ.Prime) (hn : ℓ ^ 2 + 1 ≤ n) :
    (#{p ∈ Ioc 0 n | p.Prime ∧ p ≡ 1 [MOD ℓ]} : ℝ) ≤
      6 * n / (((ℓ : ℝ) - 1) * Real.log n) := by
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hnr : (ℓ : ℝ) ^ 2 + 1 ≤ n := by exact_mod_cast hn
  have hn4 : (5 : ℝ) ≤ n := by nlinarith
  have hlt : (ℓ : ℝ) < (n : ℝ) - 1 := by nlinarith
  have h := hBT 1 ((n : ℝ) - 1) one_pos ℓ 1 hℓ.pos (Nat.coprime_one_left ℓ) hlt
  have e1 : primeCountAP (1 + ((n : ℝ) - 1)) ℓ 1 = #{p ∈ Ioc 0 n | p.Prime ∧ p ≡ 1 [MOD ℓ]} := by
    unfold primeCountAP
    rw [show (1 + ((n : ℝ) - 1)) = ((n : ℕ) : ℝ) by ring, Nat.floor_natCast]
  have e0 : primeCountAP 1 ℓ 1 = 0 := by
    unfold primeCountAP
    rw [Nat.floor_one, card_eq_zero, filter_eq_empty_iff]
    intro p hp h'
    have := mem_Ioc.1 hp
    have hp1 : p = 1 := by omega
    subst hp1
    exact Nat.not_prime_one h'.1
  rw [e1, e0, Nat.totient_prime hℓ, Nat.cast_sub hℓ.one_le] at h
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one] at h
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  -- `log((n-1)/ℓ) ≥ (1/3) log n`
  have hq : (n : ℝ) - 1 ≤ (((n : ℝ) - 1) / ℓ) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hA : Real.log ((n : ℝ) - 1) ≤ 2 * Real.log (((n : ℝ) - 1) / ℓ) := by
    have e : Real.log ((((n : ℝ) - 1) / ℓ) ^ 2) = 2 * Real.log (((n : ℝ) - 1) / ℓ) := by
      rw [Real.log_pow]; norm_num
    rw [← e]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hq)
  have hB : 2 * Real.log n ≤ 3 * Real.log ((n : ℝ) - 1) := by
    have e1 : Real.log ((n : ℝ) ^ 2) = 2 * Real.log n := by rw [Real.log_pow]; norm_num
    have e2 : Real.log (((n : ℝ) - 1) ^ 3) = 3 * Real.log ((n : ℝ) - 1) := by
      rw [Real.log_pow]; norm_num
    rw [← e1, ← e2]
    apply Real.log_le_log (by positivity)
    have h0 : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 4) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hC : Real.log n / 3 ≤ Real.log (((n : ℝ) - 1) / ℓ) := by linarith
  have hCpos : 0 < Real.log (((n : ℝ) - 1) / ℓ) := by linarith
  calc (#{p ∈ Ioc 0 n | p.Prime ∧ p ≡ 1 [MOD ℓ]} : ℝ)
      ≤ 2 * ((n : ℝ) - 1) / (((ℓ : ℝ) - 1) * Real.log (((n : ℝ) - 1) / ℓ)) := h.le
    _ ≤ 2 * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log n / 3)) := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left hC hℓ1.le
    _ = 6 * n / (((ℓ : ℝ) - 1) * Real.log n) := by field_simp; ring

/-- `1/(n log n) ≤ log log n - log log (n - 1)` for `n ≥ 4`. -/
lemma loglog_step_up {n : ℕ} (hn : 4 ≤ n) :
    1 / ((n : ℝ) * Real.log n) ≤
      Real.log (Real.log n) - Real.log (Real.log ((n : ℝ) - 1)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < Real.log ((n : ℝ) - 1) := Real.log_pos (by linarith)
  have hab : Real.log ((n : ℝ) - 1) ≤ Real.log n := Real.log_le_log (by linarith) (by linarith)
  have hb : 0 < Real.log n := by linarith
  have h1 : (Real.log n - Real.log ((n : ℝ) - 1)) / Real.log n ≤
      Real.log (Real.log n) - Real.log (Real.log ((n : ℝ) - 1)) := by
    have := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at this
    rw [sub_div, div_self hb.ne']
    linarith
  have h2 : 1 / (n : ℝ) ≤ Real.log n - Real.log ((n : ℝ) - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) - 1) / n by
      apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) (by linarith)] at this
    have h' : ((n : ℝ) - 1) / n - 1 = -(1 / (n : ℝ)) := by field_simp; ring
    linarith
  calc 1 / ((n : ℝ) * Real.log n) = (1 / (n : ℝ)) / Real.log n := by
        rw [div_div]
    _ ≤ (Real.log n - Real.log ((n : ℝ) - 1)) / Real.log n :=
        div_le_div_of_nonneg_right h2 hb.le
    _ ≤ _ := h1

lemma loglog_nonneg_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 ≤ Real.log (Real.log x) := by
  apply Real.log_nonneg
  have := Real.log_le_log (by norm_num) hx
  linarith [log_three_gt_one]

/-- **Partial summation with Brun–Titchmarsh** for primes `ℓ² < p ≤ X`, `p ≡ 1 (mod ℓ)`. -/
theorem bt_recip_bound (hBT : BrunTitchmarsh) {ℓ X : ℕ} (hℓ : ℓ.Prime) (hX : 3 ≤ X) :
    ∑ p ∈ Ioc (ℓ ^ 2) X with p.Prime ∧ p ≡ 1 [MOD ℓ], (1 / (p : ℝ)) ≤
      (6 + 6 * Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := by
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hll : 0 ≤ Real.log (Real.log X) := loglog_nonneg_of_three_le hX3
  have hlogX : 1 ≤ Real.log X := by
    have := Real.log_le_log (by norm_num) hX3
    linarith [log_three_gt_one]
  have hRHS : 0 ≤ (6 + 6 * Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := by positivity
  rcases le_or_gt X (ℓ ^ 2) with hle | hlt
  · rw [Ioc_eq_empty (by omega)]; simpa using hRHS
  have hM4 : 4 ≤ ℓ ^ 2 := by nlinarith [hℓ.two_le]
  let g : ℕ → ℝ := fun n => if n.Prime ∧ n ≡ 1 [MOD ℓ] then 1 else 0
  let w : ℕ → ℝ := fun n => 1 / (n : ℝ)
  have hgw : ∑ p ∈ Ioc (ℓ ^ 2) X with p.Prime ∧ p ≡ 1 [MOD ℓ], (1 / (p : ℝ))
      = ∑ m ∈ Ioc (ℓ ^ 2) X, g m * w m := by
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    simp only [g, w]; split_ifs <;> simp
  have hab := abel_identity g w hlt.le
  have hGc : ∀ n ∈ Icc (ℓ ^ 2) X, ∑ m ∈ Ioc (ℓ ^ 2) n, g m ≤
      6 * n / (((ℓ : ℝ) - 1) * Real.log n) := by
    intro n hn
    rcases (mem_Icc.1 hn).1.eq_or_lt with heq | hgt
    · rw [← heq, Ioc_self, sum_empty]
      have : (4 : ℝ) ≤ (ℓ ^ 2 : ℕ) := by exact_mod_cast hM4
      have : 0 < Real.log ((ℓ ^ 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
      positivity
    · have h1 : ∑ m ∈ Ioc (ℓ ^ 2) n, g m = (#{p ∈ Ioc (ℓ ^ 2) n | p.Prime ∧ p ≡ 1 [MOD ℓ]} : ℝ) := by
        simp only [g]; rw [sum_boole]
      rw [h1]
      refine le_trans ?_ (bt_count_bound hBT hℓ hgt)
      exact_mod_cast card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le _)))
  have hGnn : ∀ n, 0 ≤ ∑ m ∈ Ioc (ℓ ^ 2) n, g m := fun n =>
    sum_nonneg fun m _ => by simp only [g]; split_ifs <;> norm_num
  -- the boundary term
  have hX0 : (0 : ℝ) < X := by linarith
  have hb1 : (∑ m ∈ Ioc (ℓ ^ 2) X, g m) * w X ≤ 6 / ((ℓ : ℝ) - 1) := by
    have := hGc X (mem_Icc.2 ⟨hlt.le, le_rfl⟩)
    calc (∑ m ∈ Ioc (ℓ ^ 2) X, g m) * w X ≤ 6 * X / (((ℓ : ℝ) - 1) * Real.log X) * w X :=
          mul_le_mul_of_nonneg_right this (by simp only [w]; positivity)
      _ = 6 / (((ℓ : ℝ) - 1) * Real.log X) := by simp only [w]; field_simp
      _ ≤ 6 / ((ℓ : ℝ) - 1) := by
          apply div_le_div_of_nonneg_left (by norm_num) hℓ1
          nlinarith
  -- the interior terms
  have hb2 : ∀ n ∈ Ico (ℓ ^ 2) X, (∑ m ∈ Ioc (ℓ ^ 2) n, g m) * (w n - w (n + 1)) ≤
      6 / ((ℓ : ℝ) - 1) * (1 / ((n : ℝ) * Real.log n)) := by
    intro n hn
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast le_trans hM4 (mem_Ico.1 hn).1
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hwd : w n - w (n + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      simp only [w]; push_cast; field_simp; ring
    rw [hwd]
    have hG := hGc n (Ico_subset_Icc_self hn)
    calc (∑ m ∈ Ioc (ℓ ^ 2) n, g m) * (1 / ((n : ℝ) * ((n : ℝ) + 1)))
        ≤ 6 * n / (((ℓ : ℝ) - 1) * Real.log n) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hG (by positivity)
      _ = 6 / ((ℓ : ℝ) - 1) * (1 / (((n : ℝ) + 1) * Real.log n)) := by field_simp
      _ ≤ 6 / ((ℓ : ℝ) - 1) * (1 / ((n : ℝ) * Real.log n)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
  have htel : ∑ n ∈ Ico (ℓ ^ 2) X, 1 / ((n : ℝ) * Real.log n) ≤ Real.log (Real.log X) := by
    let h : ℕ → ℝ := fun n => Real.log (Real.log ((n : ℝ) - 1))
    have hs := sum_Ico_telescope h hlt.le
    have hle : ∑ n ∈ Ico (ℓ ^ 2) X, 1 / ((n : ℝ) * Real.log n) ≤
        ∑ n ∈ Ico (ℓ ^ 2) X, (h (n + 1) - h n) := by
      refine sum_le_sum fun n hn => ?_
      have := loglog_step_up (le_trans hM4 (mem_Ico.1 hn).1)
      simp only [h]; push_cast
      rw [add_sub_cancel_right]
      exact this
    rw [hs] at hle
    have hM : 0 ≤ h (ℓ ^ 2) := by
      simp only [h]
      apply loglog_nonneg_of_three_le
      have : (4 : ℝ) ≤ (ℓ ^ 2 : ℕ) := by exact_mod_cast hM4
      linarith
    have hXm : h X ≤ Real.log (Real.log X) := by
      simp only [h]
      have h1 : 0 < Real.log ((X : ℝ) - 1) := Real.log_pos (by linarith)
      apply Real.log_le_log h1
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  rw [hgw, hab]
  calc (∑ m ∈ Ioc (ℓ ^ 2) X, g m) * w X +
        ∑ n ∈ Ico (ℓ ^ 2) X, (∑ m ∈ Ioc (ℓ ^ 2) n, g m) * (w n - w (n + 1))
      ≤ 6 / ((ℓ : ℝ) - 1) + ∑ n ∈ Ico (ℓ ^ 2) X, 6 / ((ℓ : ℝ) - 1) * (1 / ((n : ℝ) * Real.log n)) :=
        add_le_add hb1 (sum_le_sum hb2)
    _ = 6 / ((ℓ : ℝ) - 1) + 6 / ((ℓ : ℝ) - 1) * ∑ n ∈ Ico (ℓ ^ 2) X, 1 / ((n : ℝ) * Real.log n) := by
        rw [mul_sum]
    _ ≤ 6 / ((ℓ : ℝ) - 1) + 6 / ((ℓ : ℝ) - 1) * Real.log (Real.log X) := by
        gcongr
    _ = (6 + 6 * Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := by ring

/-- The small range `p ≤ ℓ²`: `p = kℓ + 1` with `1 ≤ k ≤ ℓ - 1`. -/
theorem small_range_bound {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∑ p ∈ Ioc 0 (ℓ ^ 2) with p.Prime ∧ p ≡ 1 [MOD ℓ], (1 / (p : ℝ)) ≤
      (1 + Real.log ℓ) / ℓ := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  set s := (Ioc 0 (ℓ ^ 2)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD ℓ]) with hs
  let f : ℕ → ℕ := fun p => (p - 1) / ℓ
  have hspec : ∀ p ∈ s, ℓ * f p = p - 1 ∧ 1 ≤ f p ∧ f p ≤ ℓ - 1 := by
    intro p hp
    rw [hs, mem_filter, mem_Ioc] at hp
    have hd : ℓ ∣ p - 1 := one_le_of_modEq_one hp.2.1 hp.2.2
    have h1 : ℓ * f p = p - 1 := Nat.mul_div_cancel' hd
    have hp2 := hp.2.1.two_le
    refine ⟨h1, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (f p) with h0 | h0
      · rw [h0] at h1; omega
      · exact h0
    · by_contra hc
      have : ℓ ≤ f p := by omega
      have : ℓ * ℓ ≤ ℓ * f p := Nat.mul_le_mul_left _ this
      have : ℓ ^ 2 = ℓ * ℓ := by ring
      omega
  have hinj : Set.InjOn f s := by
    intro p hp q hq hpq
    have h1 := (hspec p hp).1
    have h2 := (hspec q hq).1
    have hp1 := (mem_filter.1 hp).2.1.one_le
    have hq1 := (mem_filter.1 hq).2.1.one_le
    have : p - 1 = q - 1 := by rw [← h1, ← h2]; simp only [f] at hpq ⊢; rw [hpq]
    omega
  calc ∑ p ∈ s, (1 / (p : ℝ))
      ≤ ∑ p ∈ s, (1 / ((ℓ : ℝ) * (f p : ℝ))) := by
        refine sum_le_sum fun p hp => ?_
        have ⟨h1, h2, _⟩ := hspec p hp
        have hp1 := (mem_filter.1 hp).2.1.one_le
        have hfp : (1 : ℝ) ≤ f p := by exact_mod_cast h2
        apply one_div_le_one_div_of_le (by positivity)
        have : ((ℓ * f p : ℕ) : ℝ) ≤ p := by rw [h1]; exact_mod_cast Nat.sub_le p 1
        push_cast at this; exact this
    _ = ∑ k ∈ s.image f, (1 / ((ℓ : ℝ) * (k : ℝ))) :=
        (sum_image (f := fun k : ℕ => 1 / ((ℓ : ℝ) * (k : ℝ))) hinj).symm
    _ ≤ ∑ k ∈ Icc 1 (ℓ - 1), (1 / ((ℓ : ℝ) * (k : ℝ))) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
          have ⟨_, h2, h3⟩ := hspec p hp
          exact mem_Icc.2 ⟨h2, h3⟩
        · intro k _ _; positivity
    _ = (1 / (ℓ : ℝ)) * (harmonic (ℓ - 1) : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        ring
    _ ≤ (1 / (ℓ : ℝ)) * (1 + Real.log ℓ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (harmonic_le_one_add_log (ℓ - 1)).trans ?_
        have hl1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.one_le
        rcases Nat.eq_zero_or_pos (ℓ - 1) with h0 | h0
        · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
          linarith [Real.log_nonneg hl1]
        · have : ((ℓ - 1 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast Nat.sub_le ℓ 1
          have hpos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast h0
          linarith [Real.log_le_log hpos this]
    _ = (1 + Real.log ℓ) / ℓ := by ring

/-- **The per-`ℓ` bound** `∑_{p ≤ X, p ≡ 1 (ℓ)} 1/p ≤ (1 + log ℓ)/ℓ + (6 + 6 log log X)/(ℓ - 1)`. -/
theorem recip_AP_bound (hBT : BrunTitchmarsh) {ℓ X : ℕ} (hℓ : ℓ.Prime) (hX : 3 ≤ X) :
    ∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ 1 [MOD ℓ], (1 / (p : ℝ)) ≤
      (1 + Real.log ℓ) / ℓ + (6 + 6 * Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := by
  have h1 := small_range_bound hℓ
  have h2 := bt_recip_bound hBT hℓ hX
  have hnn : ∀ (A : Finset ℕ), 0 ≤ ∑ p ∈ A with p.Prime ∧ p ≡ 1 [MOD ℓ], (1 / (p : ℝ)) :=
    fun A => sum_nonneg fun _ _ => by positivity
  rcases le_or_gt X (ℓ ^ 2) with hle | hlt
  · have hsub : ∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ 1 [MOD ℓ], (1 / (p : ℝ)) ≤
        ∑ p ∈ Ioc 0 (ℓ ^ 2) with p.Prime ∧ p ≡ 1 [MOD ℓ], (1 / (p : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hle))
        (fun _ _ _ => by positivity)
    have := hnn (Ioc (ℓ ^ 2) X)
    linarith
  · have hsplit := sum_Ioc_consecutive
      (fun p => if p.Prime ∧ p ≡ 1 [MOD ℓ] then 1 / (p : ℝ) else 0)
      (Nat.zero_le (ℓ ^ 2)) hlt.le
    simp only [← sum_filter] at hsplit
    linarith

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
