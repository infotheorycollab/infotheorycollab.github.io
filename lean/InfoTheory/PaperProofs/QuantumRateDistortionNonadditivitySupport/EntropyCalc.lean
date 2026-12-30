import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Grouping
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.BiasThreshold

/-!
# Binary-entropy inequalities used in Theorems 1 and 2
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Real

theorem log_two_pos' : 0 < Real.log 2 := log_pos one_lt_two

theorem binaryEntropy_nats {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    binaryEntropy x = binEntropy x / Real.log 2 := Known.binaryEntropy_eq_binEntropy h0 h1

/-- Tangent-line bound for the concave binary entropy (bits), via `log t ≤ t - 1`. -/
theorem binaryEntropy_tangent {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    binaryEntropy y ≤ binaryEntropy x + (y - x) * log2 ((1 - x) / x) := by
  rw [binaryEntropy_nats hy0 hy1, binaryEntropy_nats hx0.le hx1.le, log2,
    log_div (by linarith) hx0.ne']
  have t1 : negMulLog y ≤ -y * Real.log x + (x - y) := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h, negMulLog_zero]; linarith
    · have := log_le_sub_one_of_pos (div_pos hx0 h)
      rw [log_div hx0.ne' h.ne'] at this
      unfold negMulLog
      have e : y * (x / y - 1) = x - y := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left this h.le]
  have t2 : negMulLog (1 - y) ≤ -(1 - y) * Real.log (1 - x) + (y - x) := by
    rcases (sub_nonneg.2 hy1).eq_or_lt with h | h
    · rw [← h, negMulLog_zero]; linarith
    · have hx' : 0 < 1 - x := by linarith
      have := log_le_sub_one_of_pos (div_pos hx' h)
      rw [log_div hx'.ne' h.ne'] at this
      unfold negMulLog
      have e : (1 - y) * ((1 - x) / (1 - y) - 1) = y - x := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left this h.le]
  have key : binEntropy y ≤ binEntropy x + (y - x) * (Real.log (1 - x) - Real.log x) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold negMulLog at t1 t2 ⊢
    nlinarith
  calc binEntropy y / Real.log 2
      ≤ (binEntropy x + (y - x) * (Real.log (1 - x) - Real.log x)) / Real.log 2 :=
        div_le_div_of_nonneg_right key log_two_pos'.le
    _ = _ := by ring

/-- Chord bound from concavity and `h(0) = 0`: `(f/a) h(a) ≤ h(f)` for `0 ≤ f ≤ a ≤ 1`. -/
theorem binaryEntropy_chord {f a : ℝ} (hf : 0 ≤ f) (hfa : f ≤ a) (ha : a ≤ 1) :
    f / a * binaryEntropy a ≤ binaryEntropy f := by
  rcases (hf.trans hfa).eq_or_lt with h | h
  · rw [← h]; simp only [div_zero, zero_mul]; exact Known.binaryEntropy_nonneg hf (by linarith)
  have hA : 0 ≤ 1 - f / a := by rw [sub_nonneg, div_le_one h]; exact hfa
  have hc := strictConcave_binEntropy.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show a ∈ Set.Icc 0 1 from ⟨h.le, ha⟩) hA (div_nonneg hf h.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, binEntropy_zero] at hc
  rw [div_mul_cancel₀ _ h.ne'] at hc
  rw [binaryEntropy_nats hf (hfa.trans ha), binaryEntropy_nats h.le ha]
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hc log_two_pos'.le

theorem two_mul_le_binaryEntropy {f : ℝ} (hf : 0 ≤ f) (hf2 : f ≤ 1 / 2) :
    2 * f ≤ binaryEntropy f := by
  have := binaryEntropy_chord hf hf2 (by norm_num)
  rw [Known.binaryEntropy_half] at this
  have e : f / (1 / 2) * 1 = 2 * f := by ring
  linarith

theorem two_mul_le_neg_log2 {f : ℝ} (hf : 1 / 2 ≤ f) (hf1 : f < 1) :
    2 * f ≤ -log2 (1 - f) := by
  set u := 1 / (1 - f)
  have h1f : 0 < 1 - f := by linarith
  have hu : 2 ≤ u := by rw [le_div_iff₀ h1f]; linarith
  have hlog : Real.log u = -Real.log (1 - f) := by simp [u, log_inv]
  have hu0 : 0 < u := by linarith
  -- log u = log 2 + log (u/2) ≥ log 2 + (1 - 2/u)
  have h2 : 1 - 2 / u ≤ Real.log (u / 2) := by
    have := log_le_sub_one_of_pos (div_pos two_pos hu0)
    rw [log_div two_ne_zero hu0.ne'] at this
    rw [log_div hu0.ne' two_ne_zero]; linarith
  rw [log_div hu0.ne' two_ne_zero] at h2
  have hf' : f = 1 - 1 / u := by simp [u]
  have hl2 := log_two_pos'
  have hl1 : Real.log 2 < 1 := by
    have := log_two_certificate.2; linarith
  have h2u : 2 / u ≤ 1 := by rw [div_le_one hu0]; exact hu
  have hprod : 0 ≤ (1 - 2 / u) * (1 - Real.log 2) := mul_nonneg (by linarith) (by linarith)
  have key : 2 * f * Real.log 2 ≤ Real.log u := by
    rw [hf']
    have e : 2 * (1 - 1 / u) * Real.log 2 = 2 * Real.log 2 - (2 / u) * Real.log 2 := by ring
    rw [e]; nlinarith
  have e2 : -log2 (1 - f) = Real.log u / Real.log 2 := by rw [log2, hlog]; ring
  rw [e2, le_div_iff₀ hl2]
  exact key

/-- Splitting the tail entropy: `η(m) + η(s - m) = η(s) + s h((s-m)/s)`. -/
theorem tail_split {s m : ℝ} (hs : 0 < s) (hm0 : 0 ≤ m) (hms : m ≤ s) :
    negPLogP m + negPLogP (s - m) = negPLogP s + s * binaryEntropy ((s - m) / s) := by
  set f := (s - m) / s with hfdef
  have hf0 : 0 ≤ f := div_nonneg (by linarith) hs.le
  have hf1 : 0 ≤ 1 - f := by rw [sub_nonneg, hfdef, div_le_one hs]; linarith
  have e1 : s * (1 - f) = m := by rw [hfdef]; field_simp; ring
  have e2 : s * f = s - m := by rw [hfdef]; field_simp
  have A := negPLogP_mul' hs.le hf1
  have B := negPLogP_mul' hs.le hf0
  rw [e1] at A
  rw [e2] at B
  rw [A, B, binaryEntropy]
  ring

theorem min_split {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    s * (-log2 m) = negPLogP s + s * (-log2 (m / s)) := by
  rw [negPLogP, if_neg (not_le.mpr hs), log2, log2, log2, log_div hm.ne' hs.ne']
  ring

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
