import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Elementary

/-! # Lemma 1(a): the divergence identity for the harmonic reference -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Interval

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Two binomial recursions -/

lemma binW_sizeBias_term (m : ℕ) (p : ℝ) (s : ℕ) :
    binW (m + 1) p (s + 1) * ((s : ℝ) + 1) = ((m : ℝ) + 1) * p * binW m p s := by
  have h : ((m : ℝ) + 1) * (m.choose s : ℝ) = ((m + 1).choose (s + 1) : ℝ) * ((s : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m s
  unfold binW
  rw [Nat.add_sub_add_right, pow_succ]
  linear_combination (-(p ^ s * p * (1 - p) ^ (m - s))) * h

/-- Size-bias identity `E[S f(S-1)] = (m+1) p E f(B)`, `S ~ Bin(m+1,p)`, `B ~ Bin(m,p)`. -/
lemma binW_sizeBias (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range (m + 2), binW (m + 1) p s * ((s : ℝ) * f (s - 1)) =
      ((m : ℝ) + 1) * p * ∑ s ∈ Finset.range (m + 1), binW m p s * f s := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := binW_sizeBias_term m p s
  push_cast
  linear_combination (f s) * this

lemma binW_pascal (m : ℕ) (p : ℝ) (s : ℕ) :
    binW (m + 1) p (s + 1) = p * binW m p s + (1 - p) * binW m p (s + 1) := by
  unfold binW
  rw [Nat.add_sub_add_right, Nat.choose_succ_succ']
  rcases lt_or_ge s m with h | h
  · have e : m - s = (m - (s + 1)) + 1 := by omega
    rw [e]; push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < s + 1)]; push_cast; ring

lemma binW_expect_succ (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range (m + 2), binW (m + 1) p s * f s =
      p * ∑ s ∈ Finset.range (m + 1), binW m p s * f (s + 1) +
        (1 - p) * ∑ s ∈ Finset.range (m + 1), binW m p s * f s := by
  rw [Finset.sum_range_succ']
  have h0 : binW (m + 1) p 0 = (1 - p) * binW m p 0 := by simp [binW, pow_succ]; ring
  have hs : ∑ s ∈ Finset.range (m + 1), binW m p s * f s =
      ∑ s ∈ Finset.range (m + 1), binW m p (s + 1) * f (s + 1) + binW m p 0 * f 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun s => binW m p (s + 1) * f (s + 1))]
    simp [binW]
  rw [h0, hs, mul_add, Finset.mul_sum, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [binW_pascal]; ring
  · ring

lemma binW_mean (n : ℕ) (p : ℝ) :
    ∑ s ∈ Finset.range (n + 1), binW n p s * (s : ℝ) = n * p := by
  cases n with
  | zero => simp
  | succ m =>
    have := binW_sizeBias m p (fun _ => 1)
    simp only [mul_one, binW_sum] at this
    rw [this]; push_cast; ring

/-- `p E[1/(B+1)] = (1 - (1-p)^(m+1))/(m+1)`. -/
lemma binW_inv_succ (m : ℕ) (p : ℝ) :
    p * ∑ s ∈ Finset.range (m + 1), binW m p s * (1 / ((s : ℝ) + 1)) =
      (1 - (1 - p) ^ (m + 1)) / ((m : ℝ) + 1) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have h1 := binW_sum (m + 1) p
  rw [Finset.sum_range_succ'] at h1
  have h0 : binW (m + 1) p 0 = (1 - p) ^ (m + 1) := by simp [binW]
  rw [h0] at h1
  have h2 : 1 - (1 - p) ^ (m + 1) = ∑ s ∈ Finset.range (m + 1), binW (m + 1) p (s + 1) := by
    linarith
  rw [eq_div_iff hm, h2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (s : ℝ) + 1 ≠ 0 := by positivity
  have := binW_sizeBias_term m p s
  field_simp
  linear_combination -this

/-- The finite sum `∑_{j=1}^m (1-p)^j/j`. -/
noncomputable def geoS (m : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (1 - p) ^ (j + 1) / ((j : ℝ) + 1)

/-- `E H_B = H_m - ∑_{j=1}^m (1-p)^j/j` for `B ~ Bin(m,p)`. -/
lemma binW_harmonic (m : ℕ) (p : ℝ) :
    ∑ s ∈ Finset.range (m + 1), binW m p s * Hn s = Hn m - geoS m p := by
  induction m with
  | zero => simp [geoS, Hn, binW]
  | succ m ih =>
    have h1 : geoS (m + 1) p = geoS m p + (1 - p) ^ (m + 1) / ((m : ℝ) + 1) :=
      Finset.sum_range_succ _ _
    have h2 : ∑ s ∈ Finset.range (m + 1), binW m p s * Hn (s + 1) =
        ∑ s ∈ Finset.range (m + 1), binW m p s * Hn s +
          ∑ s ∈ Finset.range (m + 1), binW m p s * (1 / ((s : ℝ) + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [Hn_succ]; ring
    rw [binW_expect_succ, h1, Hn_succ, h2, mul_add, binW_inv_succ, ih]
    ring

/-! ### The penalty `R_n` -/

lemma intervalIntegrable_pen (m : ℕ) {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    IntervalIntegrable (fun u : ℝ => (1 - u) ^ m / u) volume p 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h1]
  intro u hu
  have : u ≠ 0 := by linarith [hu.1]
  exact ((by fun_prop : ContinuousAt (fun u : ℝ => (1 - u) ^ m) u).div continuousAt_id
    this).continuousWithinAt

/-- `∫_p^1 (1-u)^m u^{-1} du = -ln p - ∑_{j=1}^m (1-p)^j/j`. -/
lemma integral_pen (m : ℕ) {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    ∫ u in p..1, (1 - u) ^ m / u = -Real.log p - geoS m p := by
  induction m with
  | zero =>
    simp only [pow_zero, geoS, Finset.range_zero, Finset.sum_empty, sub_zero]
    rw [integral_one_div_of_pos hp one_pos, Real.log_div one_ne_zero hp.ne']
    simp
  | succ m ih =>
    have h2 : ∫ u in p..1, (1 - u) ^ m = (1 - p) ^ (m + 1) / ((m : ℝ) + 1) := by
      have := intervalIntegral.integral_comp_sub_left (a := p) (b := 1) (fun u : ℝ => u ^ m) 1
      rw [this, integral_pow]; simp
    have h3 : ∫ u in p..1, (1 - u) ^ (m + 1) / u =
        ∫ u in p..1, ((1 - u) ^ m / u - (1 - u) ^ m) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le h1] at hu
      have : u ≠ 0 := by linarith [hu.1]
      simp only
      field_simp; ring
    rw [h3, intervalIntegral.integral_sub (intervalIntegrable_pen m hp h1)
      (by apply Continuous.intervalIntegrable; fun_prop), ih, h2]
    unfold geoS
    rw [Finset.sum_range_succ]; ring

lemma RL_zero (n : ℕ) : RL n 0 = 0 := by simp [RL]
lemma RL_one (n : ℕ) : RL n 1 = 0 := by simp [RL]

/-- Closed form of `R_n^L` on `[0,1]`: `R_n^L(p) = E h_S - n p (H_{n-1} + ln p)`. -/
lemma RL_eq (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    RL n p = ∑ s ∈ Finset.range (n + 1), binW n p s * hh s -
      n * p * (Hn (n - 1) + Real.log p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs : ∑ s ∈ Finset.range (m + 1 + 1), binW (m + 1) p s * hh s =
      ((m : ℝ) + 1) * p * (Hn m - geoS m p) := by
    rw [← binW_harmonic]; exact binW_sizeBias m p Hn
  rw [hs, Nat.add_sub_cancel]
  rcases h0.eq_or_lt with rfl | h0
  · simp [RL]
  · unfold RL
    rw [Nat.add_sub_cancel, integral_pen m h0 h1]
    push_cast; ring

lemma RL_nonneg (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ RL n p := by
  unfold RL
  have : 0 ≤ ∫ u in p..1, (1 - u) ^ (n - 1) / u := by
    apply intervalIntegral.integral_nonneg h1
    intro u hu
    have : 0 ≤ 1 - u := by linarith [hu.2]
    have : 0 ≤ u := by linarith [hu.1]
    positivity
  positivity

lemma RL_le (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : RL n p ≤ (1 - p) ^ n := by
  have hq : 0 ≤ 1 - p := by linarith
  rcases h0.eq_or_lt with rfl | h0
  · rw [RL_zero]; positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2 : ∫ u in p..1, (1 - u) ^ m / p = (1 - p) ^ (m + 1) / ((m : ℝ) + 1) / p := by
    have := intervalIntegral.integral_comp_sub_left (a := p) (b := 1) (fun u : ℝ => u ^ m) 1
    rw [intervalIntegral.integral_div, this, integral_pow]; simp
  have h3 : ∫ u in p..1, (1 - u) ^ m / u ≤ ∫ u in p..1, (1 - u) ^ m / p := by
    apply intervalIntegral.integral_mono_on h1 (intervalIntegrable_pen m h0 h1)
    · apply Continuous.intervalIntegrable; fun_prop
    · intro u hu
      have : 0 ≤ 1 - u := by linarith [hu.2]
      exact div_le_div_of_nonneg_left (by positivity) h0 hu.1
  unfold RL
  rw [Nat.add_sub_cancel]
  calc ((m + 1 : ℕ) : ℝ) * p * ∫ u in p..1, (1 - u) ^ m / u
      ≤ ((m + 1 : ℕ) : ℝ) * p * ((1 - p) ^ (m + 1) / ((m : ℝ) + 1) / p) := by
        rw [← h2]; gcongr
    _ = (1 - p) ^ (m + 1) := by push_cast; field_simp

lemma RR_nonneg (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ RR n p :=
  add_nonneg (RL_nonneg n h0 h1) (RL_nonneg n (by linarith) (by linarith))

/-- `0 ≤ R_n(p) ≤ p^n + (1-p)^n`. -/
lemma RR_le (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    RR n p ≤ p ^ n + (1 - p) ^ n := by
  have a := RL_le n hn h0 h1
  have b := RL_le n hn (p := 1 - p) (by linarith) (by linarith)
  rw [sub_sub_cancel] at b
  unfold RR; linarith

lemma RR_symm (n : ℕ) (p : ℝ) : RR n (1 - p) = RR n p := by
  unfold RR; rw [sub_sub_cancel, add_comm]

/-! ### The divergence identity -/

lemma binW_reflect (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range (n + 1), binW n p s * f (n - s) =
      ∑ s ∈ Finset.range (n + 1), binW n (1 - p) s * f s := by
  rw [← Finset.sum_range_reflect (fun s => binW n (1 - p) s * f s)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ n := by simpa [Nat.lt_succ_iff] using hs
  have : n + 1 - 1 - s = n - s := by omega
  simp only [this, binW_symm hs']

/-- Unnormalized form of the divergence identity: `∑_s W_{n,p}(s) ln(W_{n,p}(s)/v_{n,s}) = -R_n(p)`. -/
theorem sum_log_reference (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ s ∈ Finset.range (n + 1), binW n p s * Real.log (binW n p s / vv n s) = -RR n p := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [Finset.sum_eq_single 0]
    · simp [binW_zero_zero, vv_zero, RR, RL_zero, RL_one]
    · intro s _ hs; simp [binW, hs]
    · simp
  rcases h1.eq_or_lt with rfl | h1
  · rw [Finset.sum_eq_single n]
    · simp [binW_one_self, vv_self, RR, RL_zero, RL_one]
    · intro s hs hsn
      have : n - s ≠ 0 := by have := Finset.mem_range.1 hs; omega
      simp [binW, this]
    · simp
  have hq : 0 < 1 - p := by linarith
  have key : ∀ s ∈ Finset.range (n + 1), binW n p s * Real.log (binW n p s / vv n s) =
      Real.log p * (binW n p s * s) + Real.log (1 - p) * (binW n p s * ((n - s : ℕ) : ℝ))
        - binW n p s * hh s - binW n p s * hh (n - s) + hh n * binW n p s := by
    intro s hs
    have hs' : s ≤ n := by simpa [Nat.lt_succ_iff] using hs
    have hc : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hs'
    have e : binW n p s / vv n s =
        p ^ s * (1 - p) ^ (n - s) * Real.exp (-(hh s + hh (n - s) - hh n)) := by
      unfold binW vv; rw [Real.exp_neg]; field_simp
    rw [e, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, binW_sum, binW_mean]
  rw [binW_reflect n p (fun s => ((s : ℕ) : ℝ)), binW_mean, binW_reflect n p hh]
  have a := RL_eq n hn h0.le h1.le
  have b := RL_eq n hn hq.le (by linarith : 1 - p ≤ 1)
  have hhn : hh n = n * Hn (n - 1) := rfl
  unfold RR
  rw [a, b, hhn]; ring

/-- **Lemma 1(a)**: `D(W_{n,p} ‖ v_n/Z_n) = ln Z_n - R_n(p)`. -/
theorem reference_divergence (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    kl n p (fun s => vv n s / ZZ n) = Real.log (ZZ n) - RR n p := by
  have hZ := ZZ_pos n
  have key : ∀ s ∈ Finset.range (n + 1), binW n p s * Real.log (binW n p s / (vv n s / ZZ n)) =
      binW n p s * Real.log (binW n p s / vv n s) + Real.log (ZZ n) * binW n p s := by
    intro s hs
    have hv := vv_pos (n := n) (s := s) (by simpa [Nat.lt_succ_iff] using hs)
    rcases eq_or_ne (binW n p s) 0 with h | h
    · simp [h]
    · have : binW n p s / (vv n s / ZZ n) = binW n p s / vv n s * ZZ n := by field_simp
      rw [this, Real.log_mul (div_ne_zero h hv.ne') hZ.ne']; ring
  unfold kl
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, sum_log_reference n hn h0 h1,
    ← Finset.mul_sum, binW_sum]
  ring

/-! ### Continuity and integrability on `[0,1]` -/

lemma continuousOn_RL (n : ℕ) (hn : 1 ≤ n) : ContinuousOn (RL n) (Icc 0 1) := by
  have : ContinuousOn (fun p : ℝ => ∑ s ∈ Finset.range (n + 1), binW n p s * hh s -
      (n * Hn (n - 1) * p + n * (p * Real.log p))) (Icc 0 1) := by
    apply Continuous.continuousOn
    have h1 := Real.continuous_mul_log
    have h2 : Continuous fun p => ∑ s ∈ Finset.range (n + 1), binW n p s * hh s :=
      continuous_finsetSum _ fun s _ => (continuous_binW n s).mul continuous_const
    fun_prop
  refine this.congr fun p hp => ?_
  rw [RL_eq n hn hp.1 hp.2]; ring

lemma continuousOn_RR (n : ℕ) (hn : 1 ≤ n) : ContinuousOn (RR n) (Icc 0 1) := by
  refine (continuousOn_RL n hn).add ((continuousOn_RL n hn).comp (by fun_prop) ?_)
  intro p hp; exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

lemma IsInput.restrict_eq {ν : Measure ℝ} (h : IsInput ν) : ν.restrict (Icc 0 1) = ν :=
  Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h.supp)

lemma IsInput.ae_mem {ν : Measure ℝ} (h : IsInput ν) : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]; exact h.supp

lemma IsInput.integrable {ν : Measure ℝ} (h : IsInput ν) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : Integrable f ν := by
  have := h.finite
  rw [← h.restrict_eq]
  exact hf.integrableOn_compact isCompact_Icc

lemma IsPrior.isInput {π : Measure ℝ} (h : IsPrior π) : IsInput π :=
  ⟨by have := h.prob; infer_instance, h.supp⟩

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
