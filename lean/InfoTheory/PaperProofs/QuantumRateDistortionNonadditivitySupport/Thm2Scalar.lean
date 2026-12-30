import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.ConvFacts
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Calculus
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Numerics

/-!
# Theorem 2: from the spectral facts to `S(Ψ_RX) ≥ h(q)`
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Real

variable {p q s m E : ℝ}

/-- Lemma 1(4) in the form used below. -/
theorem entropy_lower (F : ConvFacts p q s m E) (hs : 0 < s) :
    binaryEntropy s + s * binaryEntropy ((s - m) / s) ≤ E ∧
      binaryEntropy s + s * (-log2 (m / s)) ≤ E := by
  have hm := F.mpos hs
  have hb : binaryEntropy s = negPLogP s + negPLogP (1 - s) := rfl
  constructor
  · have := F.grp
    have e := tail_split hs F.m0 F.ms
    linarith
  · have := F.minent hm
    have e := min_split hs hm
    linarith

/-- `H ≥ 2f`: the tail entropy pays at least `2(s - m)`. -/
theorem entropy_lower_two (F : ConvFacts p q s m E) (hs : 0 < s) :
    binaryEntropy s + 2 * (s - m) ≤ E := by
  obtain ⟨h1, h2⟩ := entropy_lower F hs
  have hm := F.mpos hs
  set f := (s - m) / s
  have hf0 : 0 ≤ f := div_nonneg (by linarith [F.ms]) hs.le
  have hsf : s * f = s - m := by simp only [f]; field_simp
  have hmf : m / s = 1 - f := by simp only [f]; field_simp; ring
  by_cases hf : f ≤ 1 / 2
  · have := two_mul_le_binaryEntropy hf0 hf
    nlinarith
  · push Not at hf
    have hf1 : f < 1 := by
      rw [div_lt_one hs]; linarith
    have := two_mul_le_neg_log2 hf.le hf1
    rw [hmf] at h2
    nlinarith

/-- The common output of the dual implications: `√q ≤ √s + T (s - m)/(2√s)`, `T = 1/k - 1`. -/
theorem sqrtq_of_d6 {k : ℝ} (hs : 0 < s) (hm0 : 0 ≤ m) (hk : 0 < k)
    (h : √q ≤ √m + (s - m) / (2 * (k * √s))) :
    √q ≤ √s + (1 / k - 1) * (s - m) / (2 * √s) := by
  have hU : 0 < √s := sqrt_pos.mpr hs
  have hU2 : √s ^ 2 = s := sq_sqrt hs.le
  have hV2 : √m ^ 2 = m := sq_sqrt hm0
  have hamgm : √m ≤ (s + m) / (2 * √s) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (√s - √m)]
  have e : (s + m) / (2 * √s) + (s - m) / (2 * (k * √s)) = √s + (1 / k - 1) * (s - m) / (2 * √s) := by
    field_simp; rw [hU2]; ring
  linarith

theorem sqrtq_of_d7 {k : ℝ} (hs : 0 < s) (hk : 0 < k) (hk1 : k ≤ 1) (hmk : m < k ^ 2 * s)
    (h : √q ≤ k * √s / 2 + s / (2 * (k * √s))) :
    √q ≤ √s + (1 / k - 1) * (s - m) / (2 * √s) := by
  have hU : 0 < √s := sqrt_pos.mpr hs
  have hU2 : √s ^ 2 = s := sq_sqrt hs.le
  have hT : 0 ≤ 1 / k - 1 := by rw [sub_nonneg, le_div_iff₀ hk]; linarith
  have hk2 : k ^ 2 ≤ k := by nlinarith
  have hsm : (1 - k) * s ≤ s - m := by nlinarith [mul_le_mul_of_nonneg_right hk2 hs.le]
  have e1 : k * √s / 2 + s / (2 * (k * √s)) = √s + (1 / k - 1) * ((1 - k) * s) / (2 * √s) := by
    field_simp; rw [hU2]; ring
  have : (1 / k - 1) * ((1 - k) * s) / (2 * √s) ≤ (1 / k - 1) * (s - m) / (2 * √s) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsm hT) (by positivity)
  linarith

/-- Squaring the common bound: `q - s ≤ (s - m)(T + T²/4)`. -/
theorem q_sub_s_le {T : ℝ} (hs : 0 < s) (hm0 : 0 ≤ m) (hms : m ≤ s) (hT : 0 ≤ T) (hq0 : 0 ≤ q)
    (h : √q ≤ √s + T * (s - m) / (2 * √s)) : q - s ≤ (s - m) * (T + T ^ 2 / 4) := by
  have hU : 0 < √s := sqrt_pos.mpr hs
  have hU2 : √s ^ 2 = s := sq_sqrt hs.le
  have hr : 0 ≤ √s + T * (s - m) / (2 * √s) := by
    have : 0 ≤ T * (s - m) / (2 * √s) := div_nonneg (mul_nonneg hT (by linarith)) (by positivity)
    linarith
  have hq : q ≤ (√s + T * (s - m) / (2 * √s)) ^ 2 := by
    rw [← sq_sqrt hq0]; exact pow_le_pow_left₀ (sqrt_nonneg _) h 2
  have e : (√s + T * (s - m) / (2 * √s)) ^ 2 = s + T * (s - m) + T ^ 2 * (s - m) ^ 2 / (4 * s) := by
    field_simp; rw [hU2]; ring
  have h2 : T ^ 2 * (s - m) ^ 2 / (4 * s) ≤ T ^ 2 * (s - m) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (s - m) ^ 2 ≤ (s - m) * s := by nlinarith
    nlinarith [sq_nonneg T]
  nlinarith

/-- Tangent comparison of `√(A - s) + k√s` with its value at `s₁` (concavity). -/
theorem sqrt_pair_le {A k s s₁ : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) (hss : s ≤ s₁) (hs₁ : 0 < s₁)
    (hA : s₁ < A) (hcond : s₁ * (1 + k ^ 2) ≤ k ^ 2 * A) :
    √(A - s) + k * √s ≤ √(A - s₁) + k * √s₁ := by
  have ha : 0 < √(A - s₁) := sqrt_pos.mpr (by linarith)
  have hb : 0 < √s₁ := sqrt_pos.mpr hs₁
  have t1 : √(A - s) ≤ √(A - s₁) + ((A - s) - (A - s₁)) / (2 * √(A - s₁)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(A - s) - √(A - s₁)), sq_sqrt (by linarith : 0 ≤ A - s),
      sq_sqrt (by linarith : 0 ≤ A - s₁)]
  have t2 : √s ≤ √s₁ + (s - s₁) / (2 * √s₁) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√s - √s₁), sq_sqrt hs, sq_sqrt hs₁.le]
  -- the combined slope is nonpositive: √s₁ ≤ k √(A - s₁)
  have hslope : √s₁ ≤ k * √(A - s₁) := by
    rw [← sqrt_sq hk, ← sqrt_mul (sq_nonneg k)]
    exact sqrt_le_sqrt (by nlinarith)
  have key : (s₁ - s) / (2 * √(A - s₁)) + k * ((s - s₁) / (2 * √s₁)) ≤ 0 := by
    have e : (s₁ - s) / (2 * √(A - s₁)) + k * ((s - s₁) / (2 * √s₁)) =
        (s₁ - s) * (√s₁ - k * √(A - s₁)) / (2 * √(A - s₁) * √s₁) := by field_simp; ring
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (by linarith)) (by positivity)
  have e2 : (A - s) - (A - s₁) = s₁ - s := by ring
  rw [e2] at t1
  nlinarith

theorem cs_pair_sq {A k s : ℝ} (hs : 0 ≤ s) (hA : s ≤ A) :
    (√(A - s) + k * √s) ^ 2 ≤ (1 + k ^ 2) * A := by
  have h1 := sq_sqrt (by linarith : 0 ≤ A - s)
  have h2 := sq_sqrt hs
  nlinarith [sq_nonneg (k * √(A - s) - √s)]

/-- Condition (17) of Part 1: `√(1 - p - s) + k√s ≤ √p`, in the three intervals. -/
theorem part1_cond {k : ℝ} (hp : 3 / 5 ≤ p) (hs : 0 < s) (hsp : s < 1 - p)
    (hk : (s ≤ 1 / 50 ∧ k = 1) ∨ (1 / 50 < s ∧ s ≤ 1 / 20 ∧ k = 4 / 5) ∨
      (1 / 20 < s ∧ k = 141 / 200)) :
    √(1 - p - s) + k * √s ≤ √p := by
  have hk0 : 0 ≤ k := by rcases hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have h1 : √(1 - p - s) ≤ √(2 / 5 - s) := sqrt_le_sqrt (by linarith)
  have h2 : √(3 / 5) ≤ √p := sqrt_le_sqrt hp
  suffices √(2 / 5 - s) + k * √s ≤ √(3 / 5) by linarith
  rcases hk with ⟨hs1, rfl⟩ | ⟨_, hs1, rfl⟩ | ⟨_, rfl⟩
  · refine (sqrt_pair_le (A := 2 / 5) (s₁ := 1 / 50) (by norm_num) hs.le hs1 (by norm_num)
      (by norm_num) (by norm_num)).trans ?_
    rw [one_mul, le_sqrt (by positivity) (by norm_num)]
    have e : (√(2 / 5 - 1 / 50) + √(1 / 50)) ^ 2 = 2 / 5 + 2 * √((2 / 5 - 1 / 50) * (1 / 50)) := by
      rw [add_sq, sq_sqrt (by norm_num), sq_sqrt (by norm_num), sqrt_mul (by norm_num)]; ring
    rw [e]
    have : √((2 / 5 - 1 / 50 : ℝ) * (1 / 50)) ≤ 1 / 10 := by
      rw [sqrt_le_left (by norm_num)]; norm_num
    linarith
  · refine (sqrt_pair_le (A := 2 / 5) (s₁ := 1 / 20) (by norm_num) hs.le hs1 (by norm_num)
      (by norm_num) (by norm_num)).trans ?_
    rw [le_sqrt (by positivity) (by norm_num)]
    have e : (√(2 / 5 - 1 / 20) + 4 / 5 * √(1 / 20)) ^ 2 =
        2 / 5 - 1 / 20 + 16 / 25 * (1 / 20) + 8 / 5 * √((2 / 5 - 1 / 20) * (1 / 20)) := by
      rw [add_sq, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num), sqrt_mul (by norm_num)]
      ring
    rw [e]
    have : √((2 / 5 - 1 / 20 : ℝ) * (1 / 20)) ≤ 13229 / 100000 := by
      rw [sqrt_le_left (by norm_num)]; norm_num
    linarith
  · rw [le_sqrt (by positivity) (by norm_num)]
    refine (cs_pair_sq hs.le (by linarith)).trans ?_
    norm_num

/-- **Theorem 2, Part 1** (scalar form): for `p ≥ 3/5`, `h(q) ≤ S(Ψ_RX)`. -/
theorem part1 (F : ConvFacts p q s m E) (hp : 3 / 5 ≤ p) (hq0 : 0 ≤ q) (hq : q ≤ 1 - p) :
    binaryEntropy q ≤ E := by
  by_cases hqs : q ≤ s
  · exact F.top hqs (by linarith)
  push Not at hqs
  have hpl : p < 1 - s := by linarith
  have hfw := F.fw hpl
  have hs : 0 < s := by
    rcases F.s0.eq_or_lt with h | h
    · rw [← h] at hfw; linarith
    · exact h
  have hm := F.mpos hs
  have hs12 : s ≤ 1 / 2 := by linarith
  -- choose k and its log bound
  obtain ⟨k, Lk, hkint, hk0, hk1, hL, hTL⟩ : ∃ k Lk : ℝ,
      ((s ≤ 1 / 50 ∧ k = 1) ∨ (1 / 50 < s ∧ s ≤ 1 / 20 ∧ k = 4 / 5) ∨
        (1 / 20 < s ∧ k = 141 / 200)) ∧ 0 < k ∧ k ≤ 1 ∧
      log2 ((1 - s) / s) ≤ Lk ∧ ((1 / k - 1) + (1 / k - 1) ^ 2 / 4) * Lk ≤ 2 := by
    rcases le_or_gt s (1 / 50) with h1 | h1
    · refine ⟨1, log2 ((1 - s) / s), Or.inl ⟨h1, rfl⟩, by norm_num, le_rfl, le_rfl, by norm_num⟩
    rcases le_or_gt s (1 / 20) with h2 | h2
    · refine ⟨4 / 5, 6, Or.inr (Or.inl ⟨h1, h2, rfl⟩), by norm_num, by norm_num, ?_, by norm_num⟩
      refine le_trans ?_ log2_49_lt.le
      unfold log2
      refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) hs) ?_)
        log_two_pos'.le
      rw [div_le_iff₀ hs]; linarith
    · refine ⟨141 / 200, 17 / 4, Or.inr (Or.inr ⟨h2, rfl⟩), by norm_num, by norm_num, ?_,
        by norm_num⟩
      refine le_trans ?_ log2_19_lt.le
      unfold log2
      refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) hs) ?_)
        log_two_pos'.le
      rw [div_le_iff₀ hs]; linarith
  have hcond := part1_cond hp hs (by linarith) hkint
  set U := √s
  set σ := √p
  set b := σ - k * U
  have hU : 0 < U := sqrt_pos.mpr hs
  have hr : 0 < √(1 - p - s) := sqrt_pos.mpr (by linarith)
  have hb : 0 < b := by simp only [b]; linarith
  have hb2 : (1 - s) - p ≤ b ^ 2 := by
    have : √(1 - p - s) ≤ b := by simp only [b]; linarith
    have := pow_le_pow_left₀ hr.le this 2
    rw [sq_sqrt (by linarith)] at this; linarith
  have habc : b + k * U = σ := by simp only [b]; ring
  have hc : 0 < k * U := by positivity
  have hτ : √q ≤ √s + (1 / k - 1) * (s - m) / (2 * √s) := by
    by_cases hcV : k * U ≤ √m
    · have hcd : (1 - s) - p ≤ b * (b + √m - k * U) := by nlinarith
      exact sqrtq_of_d6 hs F.m0 hk0 (F.d6 b (k * U) hb hc habc hcV hpl.le hcd)
    · push Not at hcV
      have hmk : m < k ^ 2 * s := by
        have := pow_lt_pow_left₀ hcV (sqrt_nonneg m) two_ne_zero
        rw [sq_sqrt F.m0, mul_pow, sq_sqrt hs.le] at this; exact this
      have := F.d7 b (k * U) hb hc habc hpl.le hb2
      exact sqrtq_of_d7 hs hk0 hk1 hmk this
  have hT : 0 ≤ 1 / k - 1 := by rw [sub_nonneg, le_div_iff₀ hk0]; linarith
  have hqs := q_sub_s_le hs F.m0 F.ms hT hq0 hτ
  have htan := binaryEntropy_tangent hs (by linarith) hq0 (by linarith)
  have hℓ0 : 0 ≤ log2 ((1 - s) / s) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hs]; linarith)) log_two_pos'.le
  have hE := entropy_lower_two F hs
  have hsm : 0 ≤ s - m := by linarith [F.ms]
  have h1 : (q - s) * log2 ((1 - s) / s) ≤ (s - m) * ((1 / k - 1 + (1 / k - 1) ^ 2 / 4) * Lk) := by
    calc (q - s) * log2 ((1 - s) / s) ≤ (s - m) * (1 / k - 1 + (1 / k - 1) ^ 2 / 4) *
          log2 ((1 - s) / s) := mul_le_mul_of_nonneg_right hqs hℓ0
      _ ≤ (s - m) * (1 / k - 1 + (1 / k - 1) ^ 2 / 4) * Lk :=
          mul_le_mul_of_nonneg_left hL (mul_nonneg hsm (by positivity))
      _ = _ := by ring
  have h2 : (s - m) * ((1 / k - 1 + (1 / k - 1) ^ 2 / 4) * Lk) ≤ (s - m) * 2 :=
    mul_le_mul_of_nonneg_left hTL hsm
  linarith

/-- `Q(p) = (4/25)(2 - 25p/21)` of Theorem 2, Part 2. -/
def Qp (p : ℝ) : ℝ := 4 / 25 * (2 - 25 * p / 21)

/-- Part 2, first step: `q ≥ Q(p)` and `q ≤ s(2 - p/(1-s))` force `s ≥ 4/25`. -/
theorem part2_s_ge (hp : 1 / 2 ≤ p) (hp35 : p < 3 / 5) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hfw : q ≤ s * (2 - p / (1 - s))) (hQ : Qp p ≤ q) : 4 / 25 ≤ s := by
  by_contra h
  push Not at h
  have h1s : 0 < 1 - s := by linarith
  have hq1 : q * (1 - s) ≤ s * (2 * (1 - s) - p) := by
    have := mul_le_mul_of_nonneg_right hfw h1s.le
    have e : s * (2 - p / (1 - s)) * (1 - s) = s * (2 * (1 - s) - p) := by field_simp
    linarith
  have hQ1 := mul_le_mul_of_nonneg_right hQ h1s.le
  have key : s * (2 * (1 - s) - p) < Qp p * (1 - s) := by
    unfold Qp
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 4 / 25 - s)
      (by linarith : (0 : ℝ) < 2 - 2 * s - 25 * p / 21)]
  linarith

/-- Part 2, second step: `(h(q) - h(s))/s < 0.85` bits. -/
theorem part2_gap (hs0 : 4 / 25 ≤ s) (hsq : s < q) (hq : q ≤ 1 / 2)
    (hL : q ≤ 59 / 42 * s) : binaryEntropy q - binaryEntropy s < 85 / 100 * s := by
  have hs : 0 < s := by linarith
  set y := q / s
  have hy1 : 1 ≤ y := by rw [le_div_iff₀ hs]; linarith
  have hyL : y ≤ 59 / 42 := by rw [div_le_iff₀ hs]; linarith
  have hsy : s * y = q := by simp only [y]; field_simp
  have hA := PhiD_antitone hy1 (by norm_num : (0 : ℝ) < 4 / 25) hs0 (by rw [hsy]; linarith)
  unfold PhiD at hA
  rw [hsy] at hA
  -- monotonicity of `h` on `[0, 1/2]`
  have hmono : binEntropy (4 / 25 * y) ≤ binEntropy (118 / 525) := by
    apply binEntropy_strictMonoOn.monotoneOn
    · constructor <;> nlinarith
    · constructor <;> norm_num
    · nlinarith
  have hgap := h_gap_lt
  rw [binaryEntropy_nats (by norm_num) (by norm_num), binaryEntropy_nats (by norm_num) (by norm_num),
    ← sub_div, div_lt_iff₀ log_two_pos'] at hgap
  rw [binaryEntropy_nats (by linarith) (by linarith), binaryEntropy_nats hs.le (by linarith),
    ← sub_div, div_lt_iff₀ log_two_pos']
  have h1 : (binEntropy q - binEntropy s) / s ≤ (binEntropy (118 / 525) - binEntropy (4 / 25)) / (4 / 25) :=
    hA.trans (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  rw [div_le_div_iff₀ hs (by norm_num)] at h1
  have hl := log_two_pos'
  nlinarith

/-- The polynomial inequality behind the dual-6 condition in Part 2. -/
theorem part2_poly {σ U : ℝ} (hσ : 1 / 2 ≤ σ ^ 2) (hσ1 : σ ^ 2 < 3 / 5) (hσ0 : 0 ≤ σ)
    (hU : 2 / 5 ≤ U) (hU1 : U ^ 2 ≤ 1 / 2) :
    0 ≤ 2 * σ ^ 2 - 1 - 11 / 20 * σ * U + 5207 / 5000 * U ^ 2 := by
  have hσ0' : 7071 / 10000 ≤ σ := by nlinarith
  have hσ1' : σ ≤ 7746 / 10000 := by nlinarith
  have hP : 0 ≤ 2 * σ ^ 2 - 1 - 11 / 20 * σ * (2 / 5) + 5207 / 5000 * (2 / 5) ^ 2 := by nlinarith
  have hU' : U ≤ 7072 / 10000 := by nlinarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ U - 2 / 5)
    (by nlinarith : (0 : ℝ) ≤ 5207 / 5000 * (U + 2 / 5) - 11 / 20 * σ)]

/-- **Theorem 2, Part 2** (scalar form): for `1/2 ≤ p < 3/5` and `q ≥ Q(p)`, `h(q) ≤ S(Ψ_RX)`. -/
theorem part2 (F : ConvFacts p q s m E) (hp : 1 / 2 ≤ p) (hp35 : p < 3 / 5) (hq : q ≤ 1 - p)
    (hQ : Qp p ≤ q) : binaryEntropy q ≤ E := by
  have hq0 : 0 ≤ q := le_trans (by unfold Qp; nlinarith) hQ
  by_cases hqs : q ≤ s
  · exact F.top hqs (by linarith)
  push Not at hqs
  have hpl : p < 1 - s := by linarith
  have hfw := F.fw hpl
  have hs4 := part2_s_ge hp hp35 F.s0 (by linarith) hfw hQ
  have hs : 0 < s := by linarith
  have hm := F.mpos hs
  have hL : q ≤ 59 / 42 * s := by
    have h1s : 0 < 1 - s := by linarith
    have : 25 / 42 ≤ p / (1 - s) := by
      rw [le_div_iff₀ h1s]; nlinarith
    nlinarith
  have hgap := part2_gap hs4 hqs (by linarith) hL
  obtain ⟨hEf, hElog⟩ := entropy_lower F hs
  set f := (s - m) / s with hfdef
  have hf0 : 0 ≤ f := div_nonneg (by linarith [F.ms]) hs.le
  have hsf : s * f = s - m := by rw [hfdef]; field_simp
  by_cases hf3 : 3 / 10 ≤ f
  · -- large tail entropy
    have hH : 87 / 100 ≤ binaryEntropy f ∨ 87 / 100 ≤ -log2 (m / s) := by
      by_cases hf5 : f ≤ 1 / 2
      · left
        exact h_3_10_gt.le.trans (binaryEntropy_mono (by norm_num) hf3 hf5)
      · right
        push Not at hf5
        have hf1 : f < 1 := by rw [hfdef, div_lt_one hs]; linarith
        have hmf : m / s = 1 - f := by rw [hfdef]; field_simp; ring
        rw [hmf]
        have := two_mul_le_neg_log2 hf5.le hf1
        linarith
    rcases hH with h | h
    · have := mul_le_mul_of_nonneg_left h hs.le
      linarith
    · have := mul_le_mul_of_nonneg_left h hs.le
      linarith
  · push Not at hf3
    -- the dual-6 implication with `k = 23/50`
    set U := √s
    set σ := √p
    have hU : 0 < U := sqrt_pos.mpr hs
    have hU2 : U ^ 2 = s := sq_sqrt hs.le
    have hσ2 : σ ^ 2 = p := sq_sqrt (by linarith)
    have hσ0 : 0 ≤ σ := sqrt_nonneg _
    have hUσ : U ≤ σ := sqrt_le_sqrt (by linarith)
    have hU25 : 2 / 5 ≤ U := by
      rw [show (2 / 5 : ℝ) = √(4 / 25) by
        rw [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt hs4
    have hm7 : 7 / 10 * s ≤ m := by
      have : s - m < 3 / 10 * s := by rw [← hsf]; nlinarith [mul_lt_mul_of_pos_left hf3 hs]
      linarith
    have hV : 83 / 100 * U ≤ √m := by
      rw [show 83 / 100 * U = √((83 / 100) ^ 2 * s) by
        rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by linarith)
    set k : ℝ := 23 / 50
    set b := σ - k * U
    have hb : 0 < b := by simp only [b, k]; linarith
    have hc : 0 < k * U := by positivity
    have habc : b + k * U = σ := by simp only [b]; ring
    have hcV : k * U ≤ √m := by simp only [k]; linarith
    have hcond : (1 - s) - p ≤ b * (b + √m - k * U) := by
      have hpoly := part2_poly (by rw [hσ2]; exact hp) (by rw [hσ2]; exact hp35) hσ0 hU25
        (by rw [hU2]; linarith)
      have h1 : (σ - k * U) * (σ + (83 / 100 - 2 * k) * U) ≤ b * (b + √m - k * U) := by
        apply mul_le_mul_of_nonneg_left _ hb.le
        simp only [b]; linarith
      simp only [k] at h1 hpoly ⊢
      linarith
    have hτ := sqrtq_of_d6 hs F.m0 (by norm_num : (0 : ℝ) < k)
      (F.d6 b (k * U) hb hc habc hcV hpl.le hcond)
    -- tangent of `x ↦ h(x²)` at `U`
    have hsqq : U ≤ √q := sqrt_le_sqrt hqs.le
    have hq34 : √q ≤ 3 / 4 := by
      rw [sqrt_le_left (by norm_num)]; linarith
    have htan := phi_tangent hU25 hsqq hq34
    rw [sq_sqrt hq0, hU2] at htan
    have hpsi : psiD U = U * Real.log ((1 - s) / s) := by
      unfold psiD
      rw [Real.log_div (by linarith) hs.ne', ← hU2, Real.log_pow]; push_cast; ring
    have hℓ0 : 0 ≤ Real.log ((1 - s) / s) :=
      Real.log_nonneg (by rw [le_div_iff₀ hs]; linarith)
    have hℓ1 : Real.log ((1 - s) / s) ≤ Real.log (21 / 4) :=
      Real.log_le_log (div_pos (by linarith) hs) (by rw [div_le_iff₀ hs]; linarith)
    have hlog21 : Real.log (21 / 4) < 12 / 5 * Real.log 2 := by
      have := log2_21_4_lt; rw [log2, div_lt_iff₀ log_two_pos'] at this; exact this
    have hT : (1 / k - 1) = 27 / 23 := by simp only [k]; norm_num
    rw [hT] at hτ
    have hstep : √q - U ≤ 27 / 23 * (s - m) / (2 * U) := by linarith
    -- `h(q) - h(s) ≤ (s - m) (27/23) log(21/4)` in nats
    have hnat : binEntropy q - binEntropy s ≤ (s - m) * (27 / 23) * Real.log (21 / 4) := by
      refine htan.trans ?_
      rw [hpsi]
      have e1 : 2 * (U * Real.log ((1 - s) / s)) * (27 / 23 * (s - m) / (2 * U)) =
          (s - m) * (27 / 23) * Real.log ((1 - s) / s) := by field_simp
      have h2 : 2 * (U * Real.log ((1 - s) / s)) * (√q - U) ≤
          2 * (U * Real.log ((1 - s) / s)) * (27 / 23 * (s - m) / (2 * U)) :=
        mul_le_mul_of_nonneg_left hstep (by have := mul_nonneg hU.le hℓ0; linarith)
      rw [e1] at h2
      refine h2.trans ?_
      exact mul_le_mul_of_nonneg_left hℓ1 (mul_nonneg (by linarith [F.ms]) (by norm_num))
    -- `s·h(f) ≥ 2.9 (s - m)`
    have hchord := binaryEntropy_chord hf0 hf3.le (by norm_num)
    have h87 := h_3_10_gt
    have hsh : 29 / 10 * (s - m) ≤ s * binaryEntropy f := by
      have : f / (3 / 10) * (87 / 100) ≤ binaryEntropy f :=
        le_trans (mul_le_mul_of_nonneg_left h87.le (by positivity)) hchord
      have := mul_le_mul_of_nonneg_left this hs.le
      rw [← hsf]; linarith
    have hl := log_two_pos'
    have hsm : 0 ≤ s - m := by linarith [F.ms]
    have hbits : binaryEntropy q - binaryEntropy s ≤ 324 / 115 * (s - m) := by
      rw [binaryEntropy_nats hq0 (by linarith), binaryEntropy_nats hs.le (by linarith), ← sub_div,
        div_le_iff₀ hl]
      have := mul_le_mul_of_nonneg_left hlog21.le (by positivity : (0 : ℝ) ≤ (s - m) * (27 / 23))
      linarith
    linarith

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
