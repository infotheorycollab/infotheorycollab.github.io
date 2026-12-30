import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.EntropyCalc

/-!
# Certified rational enclosures (Appendix A)

Every logarithm is enclosed by the alternating-free `artanh` series
`ln((1+x)/(1-x)) = 2 ∑ x^{2i+1}/(2i+1)` with an explicit geometric tail, after scaling by a power
of two; `ln 2` is enclosed in `(0.693147180, 0.693147181)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Real

theorem log_bounds' (r : ℝ) (k n : ℕ) (h1 : (2 : ℝ) ^ k ≤ r) :
    let x := (r - 2 ^ k) / (r + 2 ^ k)
    k * Real.log 2 + 2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log r ∧
      Real.log r ≤ k * Real.log 2 + 2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) +
        2 * (x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  intro x
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hr : 0 < r := lt_of_lt_of_le hk h1
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := by rw [div_lt_one (by linarith)]; linarith
  have he : r = 2 ^ k * ((1 + x) / (1 - x)) := by
    simp only [x]; field_simp; ring
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  obtain ⟨hl, hu⟩ := log_scaled_bounds hx0 hx1 n
  rw [he, Real.log_mul hk.ne' hpos.ne', Real.log_pow]
  constructor <;> linarith

theorem ln2_lo : (693147180 / 10 ^ 9 : ℝ) < Real.log 2 := log_two_certificate.1
theorem ln2_hi : Real.log 2 < (693147181 / 10 ^ 9 : ℝ) := log_two_certificate.2

theorem binEntropy_eq_logs {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    binEntropy a = a * Real.log (1 / a) + (1 - a) * Real.log (1 / (1 - a)) := by
  simp [binEntropy, one_div]

/-- `h(4/25) > 0.634` bits (Theorem 1). -/
theorem h_4_25_gt : (634 / 1000 : ℝ) < binaryEntropy (4 / 25) := by
  rw [binaryEntropy_nats (by norm_num) (by norm_num), lt_div_iff₀ log_two_pos',
    binEntropy_eq_logs (by norm_num) (by norm_num)]
  have h1 := (log_bounds' (25 / 4) 2 6 (by norm_num)).1
  have h2 := (log_bounds' (25 / 21) 0 4 (by norm_num)).1
  norm_num [Finset.sum_range_succ] at h1 h2 ⊢
  nlinarith [ln2_lo, ln2_hi]

/-- `h(3/10) > 0.87` bits (Theorem 2, Part 2). -/
theorem h_3_10_gt : (87 / 100 : ℝ) < binaryEntropy (3 / 10) := by
  rw [binaryEntropy_nats (by norm_num) (by norm_num), lt_div_iff₀ log_two_pos',
    binEntropy_eq_logs (by norm_num) (by norm_num)]
  have h1 := (log_bounds' (10 / 3) 1 6 (by norm_num)).1
  have h2 := (log_bounds' (10 / 7) 0 6 (by norm_num)).1
  norm_num [Finset.sum_range_succ] at h1 h2 ⊢
  nlinarith [ln2_lo, ln2_hi]

/-- `(h(118/525) - h(4/25)) / (4/25) < 0.85` bits (Theorem 2, Part 2). -/
theorem h_gap_lt : binaryEntropy (118 / 525) - binaryEntropy (4 / 25) < 85 / 100 * (4 / 25) := by
  rw [binaryEntropy_nats (by norm_num) (by norm_num), binaryEntropy_nats (by norm_num) (by norm_num),
    ← sub_div, div_lt_iff₀ log_two_pos',
    binEntropy_eq_logs (by norm_num) (by norm_num), binEntropy_eq_logs (by norm_num) (by norm_num)]
  have h1 := (log_bounds' (25 / 4) 2 6 (by norm_num)).1
  have h2 := (log_bounds' (25 / 21) 0 4 (by norm_num)).1
  have h3 := (log_bounds' (525 / 118) 2 5 (by norm_num)).2
  have h4 := (log_bounds' (525 / 407) 0 6 (by norm_num)).2
  norm_num [Finset.sum_range_succ] at h1 h2 h3 h4 ⊢
  nlinarith [ln2_lo, ln2_hi]

/-- `log₂(21/4) < 12/5`, from `(21/4)^5 < 2^12`. -/
theorem log2_21_4_lt : log2 (21 / 4) < 12 / 5 := by
  rw [log2, div_lt_iff₀ log_two_pos']
  have h : Real.log ((21 / 4 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 12) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- `log₂ 49 < 6`. -/
theorem log2_49_lt : log2 49 < 6 := by
  rw [log2, div_lt_iff₀ log_two_pos']
  have h : Real.log (49 : ℝ) < Real.log ((2 : ℝ) ^ 6) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h; push_cast at h; linarith

/-- `log₂ 19 < 17/4`, from `19⁴ < 2¹⁷`. -/
theorem log2_19_lt : log2 19 < 17 / 4 := by
  rw [log2, div_lt_iff₀ log_two_pos']
  have h : Real.log ((19 : ℝ) ^ 4) < Real.log ((2 : ℝ) ^ 17) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

/-- Enclosure of `√(7/10)`. -/
theorem sqrt_7_10_bounds : (83666002 / 10 ^ 8 : ℝ) < √(7 / 10) ∧ √(7 / 10) < 83666003 / 10 ^ 8 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The amplitude-damping value at `p = 1/2`, `D = 3/10`: `q = 2(√(7/10) - 1/2)²` and
`0.772178 < h(q) < 0.772179`. -/
theorem h_q_3_10_bounds :
    (772178 / 10 ^ 6 : ℝ) < binaryEntropy (2 * (√(7 / 10) - 1 / 2) ^ 2) ∧
      binaryEntropy (2 * (√(7 / 10) - 1 / 2) ^ 2) < 772179 / 10 ^ 6 := by
  obtain ⟨ha, hb⟩ := sqrt_7_10_bounds
  have hsq : √(7 / 10) ^ 2 = 7 / 10 := Real.sq_sqrt (by norm_num)
  have hq : 2 * (√(7 / 10) - 1 / 2) ^ 2 = 19 / 10 - 2 * √(7 / 10) := by nlinarith
  rw [hq]
  set lo : ℝ := 22667994 / 10 ^ 8
  set hi : ℝ := 22667996 / 10 ^ 8
  have hlo : lo ≤ 19 / 10 - 2 * √(7 / 10) := by simp only [lo]; linarith
  have hhi : 19 / 10 - 2 * √(7 / 10) ≤ hi := by simp only [hi]; linarith
  have m1 := binaryEntropy_mono (by norm_num [lo]) hlo (by linarith [show hi ≤ 1 / 2 by norm_num [hi]])
  have m2 := binaryEntropy_mono (by linarith [show (0 : ℝ) ≤ lo by norm_num [lo]]) hhi
    (by norm_num [hi])
  constructor
  · refine lt_of_lt_of_le ?_ m1
    rw [binaryEntropy_nats (by norm_num [lo]) (by norm_num [lo]), lt_div_iff₀ log_two_pos',
      binEntropy_eq_logs (by norm_num [lo]) (by norm_num [lo])]
    have h1 := (log_bounds' (1 / lo) 2 6 (by norm_num [lo])).1
    have h2 := (log_bounds' (1 / (1 - lo)) 0 7 (by norm_num [lo])).1
    norm_num [Finset.sum_range_succ, lo] at h1 h2 ⊢
    nlinarith [ln2_lo, ln2_hi]
  · refine lt_of_le_of_lt m2 ?_
    rw [binaryEntropy_nats (by norm_num [hi]) (by norm_num [hi]), div_lt_iff₀ log_two_pos',
      binEntropy_eq_logs (by norm_num [hi]) (by norm_num [hi])]
    have h1 := (log_bounds' (1 / hi) 2 6 (by norm_num [hi])).2
    have h2 := (log_bounds' (1 / (1 - hi)) 0 7 (by norm_num [hi])).2
    norm_num [Finset.sum_range_succ, hi] at h1 h2 ⊢
    nlinarith [ln2_lo, ln2_hi]

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
