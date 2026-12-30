import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Mass

/-! # Lemma 3: uniform output bounds and endpoint exclusion -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

lemma rho_nonneg' {s : ℕ} (hs : 1 ≤ s) : 0 ≤ rho s := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 := le_rho hs
  have h3 : 1 / (360 * (s : ℝ) ^ 3) ≤ 1 / (12 * s) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (s : ℝ) ≤ (s : ℝ) ^ 3 := le_self_pow₀ h1 (by norm_num)
    nlinarith
  linarith

/-- The mode probability: `P(Y = s) ≥ (s+1)^{-1/2}/4` for `Y ~ Bin(n,s/n)`, `1 ≤ s < n`. -/
lemma mode_prob {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    1 / (4 * √((s : ℝ) + 1)) ≤ binW n ((s : ℝ) / n) s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt : (s : ℝ) < n := by exact_mod_cast hsn
  have ht : 1 ≤ n - s := by omega
  have htc : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := Nat.cast_sub hsn.le
  have ht0 : (0 : ℝ) < (n : ℝ) - s := by linarith
  have hpi := Real.pi_pos
  have hp0 : 0 < (s : ℝ) / n := by positivity
  have hq0 : 0 < 1 - (s : ℝ) / n := by rw [sub_pos, div_lt_one hn0]; exact hlt
  have hW : 0 < binW n ((s : ℝ) / n) s := binW_pos hp0 (by linarith) hsn.le
  -- logarithm
  have hlog : Real.log (binW n ((s : ℝ) / n) s) = rho n - rho s - rho (n - s) +
      (Real.log n - Real.log (2 * Real.pi * s) - Real.log ((n : ℝ) - s)) / 2 := by
    unfold binW
    have hcp : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hsn.le
    rw [Real.log_mul (by positivity) (pow_pos hq0 _).ne', Real.log_mul hcp.ne'
      (pow_pos hp0 _).ne', Real.log_pow, Real.log_pow,
      Nat.cast_choose ℝ hsn.le, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), log_factorial_eq n, log_factorial_eq s,
      log_factorial_eq (n - s), htc]
    have e : 1 - (s : ℝ) / n = ((n : ℝ) - s) / n := by field_simp
    rw [e, Real.log_div hs0.ne' hn0.ne', Real.log_div ht0.ne' hn0.ne',
      Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hn0.ne',
      Real.log_mul (by positivity : 2 * Real.pi ≠ 0) ht0.ne']
    ring
  have h1 := rho_nonneg' (by omega : 1 ≤ n)
  have h2 := rho_le hs
  have h3 := rho_le ht
  have h4 : 1 / (12 * (s : ℝ)) ≤ 1 / 12 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have h5 : 1 / (12 * ((n - s : ℕ) : ℝ)) ≤ 1 / 12 := by
    have : (1 : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast ht
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have h6 : Real.log ((n : ℝ) - s) ≤ Real.log n := Real.log_le_log ht0 (by linarith)
  have h7 : -(1 / 6) - Real.log (2 * Real.pi * s) / 2 ≤ Real.log (binW n ((s : ℝ) / n) s) := by
    rw [hlog]; linarith
  -- compare with `ln (1/(4√(s+1)))`
  rw [← Real.log_le_log_iff (by positivity) hW]
  refine le_trans ?_ h7
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity),
    Real.log_sqrt (by positivity)]
  have h8 : Real.log (2 * Real.pi * s) ≤ Real.log (6.4 * ((s : ℝ) + 1)) := by
    apply Real.log_le_log (by positivity)
    have := Real.pi_lt_d2
    nlinarith
  rw [Real.log_mul (by norm_num : (6.4 : ℝ) ≠ 0) (by positivity : (s : ℝ) + 1 ≠ 0)] at h8
  have h9 : 1 / 3 + Real.log 6.4 ≤ 2 * Real.log 4 := by
    have a : 2 * Real.log 4 - Real.log 6.4 = Real.log 2.5 := by
      have : (4 : ℝ) ^ 2 = 6.4 * 2.5 := by norm_num
      have h := congrArg Real.log this
      rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at h
      push_cast at h; linarith
    have b := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2.5)
    norm_num at a b ⊢; linarith
  linarith

/-- Entropy bound: `-∑_y W_y ln W_y ≤ 1 + ln(s+1)` for a binomial law of mean `s`. -/
lemma entropy_le {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    -∑ y ∈ Finset.range (n + 1), binW n ((s : ℝ) / n) y * Real.log (binW n ((s : ℝ) / n) y) ≤
      1 + Real.log ((s : ℝ) + 1) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set p := (s : ℝ) / n with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hsn)
  set g : ℕ → ℝ := fun y => 1 / ((s : ℝ) + 1) * ((s : ℝ) / (s + 1)) ^ y with hg
  have hg0 : ∀ y, 0 < g y := fun y => by simp only [hg]; positivity
  have hgs : ∑ y ∈ Finset.range (n + 1), g y ≤ 1 := by
    have hr : (s : ℝ) / (s + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h1 := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ (s : ℝ) / (s + 1)) hr).mul_left
      (1 / ((s : ℝ) + 1))
    have h2 : 1 / ((s : ℝ) + 1) * (1 - (s : ℝ) / (s + 1))⁻¹ = 1 := by
      have : 1 - (s : ℝ) / (s + 1) = 1 / (s + 1) := by field_simp; ring
      rw [this]; field_simp
    rw [h2] at h1
    exact sum_le_hasSum _ (fun y _ => (hg0 y).le) h1
  -- Gibbs
  have h3 : ∀ y ∈ Finset.range (n + 1), binW n p y * Real.log (g y) + binW n p y - g y ≤
      binW n p y * Real.log (binW n p y) := by
    intro y _
    have h4 := Hent_nonneg (binW_nonneg hp0 hp1 y (n := n)) (hg0 y)
    unfold Hent at h4
    rcases (binW_nonneg hp0 hp1 y (n := n)).eq_or_lt with h | h
    · rw [← h]; simp [(hg0 y).le]
    · rw [Real.log_div h.ne' (hg0 y).ne'] at h4; nlinarith
  have h5 := Finset.sum_le_sum h3
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, binW_sum] at h5
  have h6 : ∑ y ∈ Finset.range (n + 1), binW n p y * Real.log (g y) =
      -(Real.log ((s : ℝ) + 1)) - s * (Real.log ((s : ℝ) + 1) - Real.log s) := by
    have e : ∀ y : ℕ, binW n p y * Real.log (g y) = -(Real.log ((s : ℝ) + 1)) * binW n p y -
        (Real.log ((s : ℝ) + 1) - Real.log s) * (binW n p y * y) := by
      intro y
      simp only [hg]
      rw [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv, Real.log_pow,
        Real.log_div hs0.ne' (by positivity)]
      ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, binW_sum, binW_mean]
    have : (n : ℝ) * p = s := by rw [hp]; field_simp
    rw [this]; ring
  have h7 : s * (Real.log ((s : ℝ) + 1) - Real.log s) ≤ 1 := by
    rw [← Real.log_div (by positivity) hs0.ne']
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((s : ℝ) + 1) / s)
    calc (s : ℝ) * Real.log (((s : ℝ) + 1) / s) ≤ s * (((s : ℝ) + 1) / s - 1) := by gcongr
      _ = 1 := by field_simp; ring
  rw [h6] at h5
  linarith

lemma log_42_le : Real.log 42 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (42 : ℝ) ≤ 2.7 ^ 4 := by norm_num
    _ ≤ _ := by gcongr; linarith

/-- Lower output bound for `2s ≤ n`. -/
lemma neg_log_aa_left {n : ℕ} (hn : 1 ≤ n)
    {π : Measure ℝ} (h : IsCapAch n π) {s : ℕ} (hs : 2 * s ≤ n) :
    -Real.log (aa n π s) ≤ 24 * √((s : ℝ) + 1) * Real.log ((s : ℝ) + 2) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · rw [aa_zero hn h]; simp; positivity
  have hsn : s ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set p := (s : ℝ) / n with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hsn)
  -- KKT at `p = s/n`
  have hG := Gn_nonneg hn h ⟨hp0, hp1⟩
  rw [← Cap_sub_kl hn h ⟨hp0, hp1⟩] at hG
  have hkl : kl n p (out n π) - Cap n = ∑ y ∈ Finset.range (n + 1),
      (binW n p y * Real.log (binW n p y) - binW n p y * Real.log (aa n π y)) := by
    have e : Cap n = ∑ y ∈ Finset.range (n + 1), binW n p y * Cap n := by
      rw [← Finset.sum_mul, binW_sum, one_mul]
    rw [e]; unfold kl
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have ha := aa_pos hn h (mem_range_succ'.1 hy)
    have ho : 0 < out n π y := by
      unfold aa at ha; exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 ha
    rcases (binW_nonneg hp0 hp1 y (n := n)).eq_or_lt with hw | hw
    · rw [← hw]; simp
    · unfold aa
      rw [Real.log_div hw.ne' ho.ne', Real.log_mul (Real.exp_ne_zero _) ho.ne', Real.log_exp]
      ring
  have h1 : ∑ y ∈ Finset.range (n + 1),
      (binW n p y * Real.log (binW n p y) - binW n p y * Real.log (aa n π y)) ≤ 0 := by
    rw [← hkl]; linarith
  rw [Finset.sum_sub_distrib] at h1
  have h2 := entropy_le hs1 hsn
  -- isolate `y = s`
  have hmem : s ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  have h3 : ∑ y ∈ Finset.range (n + 1), binW n p y * Real.log (aa n π y) ≤
      binW n p s * Real.log (aa n π s) + 4 := by
    rw [← Finset.add_sum_erase _ _ hmem]
    gcongr
    calc ∑ y ∈ (Finset.range (n + 1)).erase s, binW n p y * Real.log (aa n π y)
        ≤ ∑ y ∈ (Finset.range (n + 1)).erase s, binW n p y * 4 := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hy' := mem_range_succ'.1 (Finset.mem_of_mem_erase hy)
          have hb := binW_nonneg hp0 hp1 y (n := n)
          gcongr
          exact (Real.log_le_log (aa_pos hn h hy') (aa_le hn h hy')).trans log_42_le
      _ ≤ ∑ y ∈ Finset.range (n + 1), binW n p y * 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun y _ _ =>
            mul_nonneg (binW_nonneg hp0 hp1 y) (by norm_num)
      _ = 4 := by rw [← Finset.sum_mul, binW_sum, one_mul]
  have h4 : binW n p s * (-Real.log (aa n π s)) ≤ 5 + Real.log ((s : ℝ) + 1) := by linarith
  have h5 := mode_prob hs1 (by omega : s < n)
  rw [← hp] at h5
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hl1 : 1 ≤ Real.log ((s : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hl2 : Real.log ((s : ℝ) + 1) ≤ Real.log ((s : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsq : 0 < √((s : ℝ) + 1) := by positivity
  rcases le_or_gt (-Real.log (aa n π s)) 0 with h6 | h6
  · exact h6.trans (by positivity)
  · have h7 : 1 / (4 * √((s : ℝ) + 1)) * (-Real.log (aa n π s)) ≤ 6 * Real.log ((s : ℝ) + 2) := by
      calc _ ≤ binW n p s * (-Real.log (aa n π s)) := by gcongr
        _ ≤ _ := by linarith
    calc -Real.log (aa n π s) = 4 * √((s : ℝ) + 1) *
          (1 / (4 * √((s : ℝ) + 1)) * (-Real.log (aa n π s))) := by field_simp
      _ ≤ 4 * √((s : ℝ) + 1) * (6 * Real.log ((s : ℝ) + 2)) := by gcongr
      _ = _ := by ring

/-- Lemma 3, lower output bound. -/
theorem neg_log_aa_le {n : ℕ} (hn : 1 ≤ n)
    {π : Measure ℝ} (h : IsCapAch n π) {s : ℕ} (hs : s ≤ n) :
    -Real.log (aa n π s) ≤ 24 * √(((min s (n - s) : ℕ) : ℝ) + 1) *
      Real.log (((min s (n - s) : ℕ) : ℝ) + 2) := by
  rcases le_total s (n - s) with h1 | h1
  · rw [min_eq_left h1]; exact neg_log_aa_left hn h (by omega)
  · rw [min_eq_right h1]
    have h2 := neg_log_aa_left hn (isCapAch_refl hn h) (s := n - s) (by omega)
    rwa [aa_refl n π (Nat.sub_le _ _), Nat.sub_sub_self hs] at h2

/-- Quadratic bound on `ln a_{n,s}`. -/
lemma abs_log_aa_le {n : ℕ} (hn : 1 ≤ n)
    {π : Measure ℝ} (h : IsCapAch n π) {s : ℕ} (hs : s ≤ n) :
    |Real.log (aa n π s)| ≤ 28 * ((s : ℝ) + 1) ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h1 := neg_log_aa_le hn h hs
  have h2 : Real.log (aa n π s) ≤ 4 :=
    (Real.log_le_log (aa_pos hn h hs) (aa_le hn h hs)).trans log_42_le
  have hm : (((min s (n - s) : ℕ) : ℝ)) ≤ s := by exact_mod_cast min_le_left _ _
  have hm0 : (0 : ℝ) ≤ ((min s (n - s) : ℕ) : ℝ) := Nat.cast_nonneg _
  set m := (((min s (n - s) : ℕ) : ℝ))
  have h3 : √(m + 1) ≤ (s : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h4 : Real.log (m + 2) ≤ (s : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < m + 2); linarith
  have h5 : 0 ≤ Real.log (m + 2) := Real.log_nonneg (by linarith)
  have h6 : 24 * √(m + 1) * Real.log (m + 2) ≤ 24 * ((s : ℝ) + 1) * ((s : ℝ) + 1) := by gcongr
  rw [abs_le]; constructor <;> nlinarith

/-! ### The analytic form of `G_n` -/

/-- `β_{n,s} = ln (C(n,s)/n^s) - ln a_{n,s}`. -/
noncomputable def betn (n : ℕ) (π : Measure ℝ) (s : ℕ) : ℝ :=
  Real.log ((n.choose s : ℝ) / (n : ℝ) ^ s) - Real.log (aa n π s)

lemma betn_zero {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) : betn n π 0 = 0 := by
  unfold betn; rw [aa_zero hn h]; simp

lemma abs_log_choose_le {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) :
    |Real.log ((n.choose s : ℝ) / (n : ℝ) ^ s)| ≤ 3 * ((s : ℝ) + 1) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hc : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hs
  have hq : 0 < (n.choose s : ℝ) / (n : ℝ) ^ s := by positivity
  have h1 : (n.choose s : ℝ) / (n : ℝ) ^ s ≤ 1 := by
    rw [div_le_one (by positivity)]
    refine (Nat.choose_le_pow_div s n).trans (div_le_self (by positivity) ?_)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero s)
  have h2 : Real.log ((n.choose s : ℝ) / (n : ℝ) ^ s) ≤ 0 := Real.log_nonpos hq.le h1
  rw [abs_of_nonpos h2]
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hls : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hls0 : 0 ≤ Real.log s := Real.log_nonneg hs1'
  rcases hs.eq_or_lt with rfl | hsn
  · rw [Nat.choose_self, Nat.cast_one, one_div, Real.log_inv, Real.log_pow, neg_neg]
    nlinarith
  · have h3 := mode_prob hs1 hsn
    have hp1 : (s : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hs)
    have h4 : binW n ((s : ℝ) / n) s ≤ (n.choose s : ℝ) / (n : ℝ) ^ s * (s : ℝ) ^ s := by
      unfold binW
      have h5 : (1 - (s : ℝ) / n) ^ (n - s) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith [div_nonneg hs0 hn0.le])
      calc (n.choose s : ℝ) * ((s : ℝ) / n) ^ s * (1 - (s : ℝ) / n) ^ (n - s)
          ≤ (n.choose s : ℝ) * ((s : ℝ) / n) ^ s * 1 := by gcongr
        _ = _ := by rw [div_pow]; field_simp
    have h6 := Real.log_le_log (by positivity) (h3.trans h4)
    rw [Real.log_mul hq.ne' (by positivity), Real.log_pow, one_div, Real.log_inv,
      Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity)] at h6
    have h7 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h8 : Real.log ((s : ℝ) + 1) ≤ s :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    nlinarith

lemma abs_betn_le {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ}
    (h : IsCapAch n π) {s : ℕ} (hs : s ≤ n) : |betn n π s| ≤ 31 * ((s : ℝ) + 1) ^ 2 := by
  unfold betn
  refine (abs_sub _ _).trans ?_
  linarith [abs_log_choose_le hn hs, abs_log_aa_le hn h hs]

/-- `G_n(x/n) = -x ln x - (n-x) ln(1-x/n) - ∑_s W_{n,x/n}(s) β_{n,s}`. -/
theorem Gn_scaled {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < n) :
    Gn n π (x / n) = -(x * Real.log x) - ((n : ℝ) - x) * Real.log (1 - x / n) -
      ∑ s ∈ Finset.range (n + 1), binW n (x / n) s * betn n π s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : x / n < 1 := (div_lt_one hn0).2 h1
  rcases h0.eq_or_lt with rfl | h0
  · have hG0 : Gn n π 0 = 0 := by
      have := (Gn_eq_zero hn h (zero_mem_support hn h)).2
      exact this
    have hs : ∑ s ∈ Finset.range (n + 1), binW n (0 / n) s * betn n π s = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · rw [betn_zero hn h, mul_zero]
      · simp [binW, hs.ne']
    rw [hs, zero_div, hG0]; simp
  · have hp0 : 0 < x / n := by positivity
    rw [Gn_eq_entropy hn h hp0 hp1]
    have hsum : ∑ s ∈ Finset.range (n + 1),
        binW n (x / n) s * Real.log ((n.choose s : ℝ) / aa n π s) =
        x * Real.log n + ∑ s ∈ Finset.range (n + 1), binW n (x / n) s * betn n π s := by
      have hm := binW_mean n (x / n)
      rw [mul_div_cancel₀ _ hn0.ne'] at hm
      have hm2 : x * Real.log n =
          ∑ s ∈ Finset.range (n + 1), binW n (x / n) s * s * Real.log n := by
        rw [← Finset.sum_mul, hm]
      rw [hm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := mem_range_succ'.1 hs
      have hc : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hs'
      unfold betn
      rw [Real.log_div hc.ne' (aa_pos hn h hs').ne', Real.log_div hc.ne' (by positivity),
        Real.log_pow]
      ring
    rw [hsum, Real.log_div h0.ne' hn0.ne']
    field_simp
    ring

/-! ### Endpoint exclusion -/

/-- The constant `∑_s 31 (s+1)² e/s!`. -/
noncomputable def Cx : ℝ := ∑' s : ℕ, 31 * (((s : ℝ) + 1) ^ 2 * Ms 1 s)

lemma Cx_nonneg : 0 ≤ Cx := tsum_nonneg fun s => by have := Ms_nonneg zero_le_one s; positivity

/-- For `0 ≤ x ≤ 1`, `x < n`: `G_n(x/n) ≥ -x ln x - C x`. -/
lemma Gn_lower {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ}
    (h : IsCapAch n π) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < n) (hx1 : x ≤ 1) :
    -(x * Real.log x) - Cx * x ≤ Gn n π (x / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Gn_scaled hn h h0 h1]
  have hp0 : 0 ≤ x / n := div_nonneg h0 hn0.le
  have hp1 : x / n < 1 := (div_lt_one hn0).2 h1
  have h2 : ((n : ℝ) - x) * Real.log (1 - x / n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  have h3 : ∑ s ∈ Finset.range (n + 1), binW n (x / n) s * betn n π s ≤ Cx * x := by
    calc _ ≤ ∑ s ∈ Finset.range (n + 1), 31 * (((s : ℝ) + 1) ^ 2 * Ms 1 s) * x := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs' := mem_range_succ'.1 hs
          have hM := Ms_nonneg zero_le_one s
          rcases Nat.eq_zero_or_pos s with rfl | hs1
          · rw [betn_zero hn h, mul_zero]; positivity
          · have hb := binW_le_pow hn s h0 h1.le
            have hb0 : 0 ≤ binW n (x / n) s := binW_nonneg hp0 hp1.le s
            have hxs : x ^ s ≤ x := by
              calc x ^ s ≤ x ^ 1 := pow_le_pow_of_le_one h0 hx1 hs1
                _ = x := pow_one x
            have hMs : 1 / (s ! : ℝ) ≤ Ms 1 s := by
              unfold Ms; rw [one_pow, one_mul]
              have := Real.one_le_exp (zero_le_one' ℝ)
              gcongr
            calc binW n (x / n) s * betn n π s ≤ binW n (x / n) s * |betn n π s| := by
                  gcongr; exact le_abs_self _
              _ ≤ x ^ s / (s ! : ℝ) * (31 * ((s : ℝ) + 1) ^ 2) := by
                  gcongr; exact abs_betn_le hn h hs'
              _ ≤ x * (1 / (s ! : ℝ)) * (31 * ((s : ℝ) + 1) ^ 2) := by
                  rw [div_eq_mul_one_div]; gcongr
              _ ≤ x * Ms 1 s * (31 * ((s : ℝ) + 1) ^ 2) := by gcongr
              _ = _ := by ring
      _ ≤ Cx * x := by
          rw [← Finset.sum_mul]
          gcongr
          exact ((summable_sq_Ms 1).mul_left 31).sum_le_tsum _ fun s _ => by
            have := Ms_nonneg zero_le_one s; positivity
  linarith

/-- The exclusion radius `c_0 = e^{-C-1}`. -/
noncomputable def c0 : ℝ := Real.exp (-(Cx + 1))

lemma c0_pos : 0 < c0 := Real.exp_pos _

lemma c0_lt_one : c0 < 1 := by
  unfold c0; rw [Real.exp_lt_one_iff]; linarith [Cx_nonneg]

lemma lower_pos {x : ℝ} (h0 : 0 < x) (h1 : x < c0) : 0 < -(x * Real.log x) - Cx * x := by
  have h2 : Real.log x < -(Cx + 1) := by
    rw [Real.log_lt_iff_lt_exp h0]; exact h1
  nlinarith

/-- No support point of a capacity-achieving prior lies in `(0, c_0/n)`. -/
lemma exclusion_left {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ}
    (h : IsCapAch n π) {p : ℝ} (hp : p ∈ π.support) : ¬(0 < n * p ∧ n * p < c0) := by
  rintro ⟨h1, h2⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h3 := (Gn_eq_zero hn h hp).2
  have h4 := Gn_lower hn h h1.le (h2.trans (c0_lt_one.trans_le hn1)) (h2.trans c0_lt_one).le
  rw [mul_div_cancel_left₀ _ hn0, h3] at h4
  linarith [lower_pos h1 h2]

lemma mem_support_refl {π : Measure ℝ} {p : ℝ} (hp : p ∈ π.support) : 1 - p ∈ (refl π).support := by
  rw [Measure.mem_support_iff_forall] at hp ⊢
  intro U hU
  unfold refl
  have hc : ContinuousAt (fun q : ℝ => 1 - q) p := by fun_prop
  have h1 : (fun q : ℝ => 1 - q) ⁻¹' U ∈ 𝓝 p := hc hU
  exact (hp _ h1).trans_le (Measure.le_map_apply measurable_one_sub.aemeasurable _)

/-- **Lemma 3** (uniform output bounds and endpoint exclusion), with a constant upper bound. -/
theorem uniform_bounds :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ π : Measure ℝ, IsCapAch n π →
      (∀ s ≤ n, 0 < aa n π s ∧ aa n π s ≤ 42 ∧ -Real.log (aa n π s) ≤
        24 * √(((min s (n - s) : ℕ) : ℝ) + 1) * Real.log (((min s (n - s) : ℕ) : ℝ) + 2)) ∧
      (∀ p ∈ π.support, ¬(0 < n * p ∧ n * p < c₀) ∧ ¬(0 < n * (1 - p) ∧ n * (1 - p) < c₀)) := by
  refine ⟨c0, c0_pos, fun n hn π h => ⟨fun s hs =>
    ⟨aa_pos hn h hs, aa_le hn h hs, neg_log_aa_le hn h hs⟩, fun p hp =>
    ⟨exclusion_left hn h hp, ?_⟩⟩⟩
  exact exclusion_left hn (isCapAch_refl hn h) (mem_support_refl hp)

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
