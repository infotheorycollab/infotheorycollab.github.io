import Mathlib

/-!
# Proposition 1: the single-cycle substitution barrier

For `d ≥ 2` and `0 ≤ c ≤ 2^{d-1}`, a root `ρ > 2` of `X^d = (2^d + 1 - 2c) + cX` satisfies
`ρ - 2 < 1/((d-1) 2^{d-1})` and `ρ - 2 < d/(d-1) · (z - 2)`, where `z > 0` solves `z^d = 2^d + 1`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Barrier

/-- `(n+1) b^n (a - b) ≤ a^{n+1} - b^{n+1}` for `0 ≤ b ≤ a`. -/
theorem pow_sub_pow_ge {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    ∀ n : ℕ, ((n : ℝ) + 1) * b ^ n * (a - b) ≤ a ^ (n + 1) - b ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_pow_ge hb hab n
    have e : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) = a * (a ^ (n + 1) - b ^ (n + 1)) +
        b ^ (n + 1) * (a - b) := by ring
    rw [e]
    have ha : 0 ≤ a := hb.trans hab
    have h1 : a * (((n : ℝ) + 1) * b ^ n * (a - b)) ≤ a * (a ^ (n + 1) - b ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h2 : 0 ≤ ((n : ℝ) + 1) * b ^ n * (a - b) * (a - b) := by
      have := pow_nonneg hb n
      have : 0 ≤ a - b := by linarith
      positivity
    push_cast
    have e2 : ((n : ℝ) + 1 + 1) * b ^ (n + 1) * (a - b) =
        b * (((n : ℝ) + 1) * b ^ n * (a - b)) + b ^ (n + 1) * (a - b) := by ring
    rw [e2]
    nlinarith

/-- Strict version: `(n+2) b^{n+1} (a - b) < a^{n+2} - b^{n+2}` for `0 < b < a`. -/
theorem pow_sub_pow_gt {a b : ℝ} (hb : 0 < b) (hab : b < a) (n : ℕ) :
    ((n : ℝ) + 2) * b ^ (n + 1) * (a - b) < a ^ (n + 2) - b ^ (n + 2) := by
  have ih := pow_sub_pow_ge hb.le hab.le n
  have e : a ^ (n + 2) - b ^ (n + 2) = a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by
    ring
  rw [e]
  have ha : 0 < a := hb.trans hab
  have h1 : a * (((n : ℝ) + 1) * b ^ n * (a - b)) ≤ a * (a ^ (n + 1) - b ^ (n + 1)) :=
    mul_le_mul_of_nonneg_left ih ha.le
  have h2 : 0 < ((n : ℝ) + 1) * b ^ n * (a - b) * (a - b) := by
    have := pow_pos hb n
    have : 0 < a - b := by linarith
    positivity
  have e2 : ((n : ℝ) + 2) * b ^ (n + 1) * (a - b) =
      b * (((n : ℝ) + 1) * b ^ n * (a - b)) + b ^ (n + 1) * (a - b) := by ring
  rw [e2]
  nlinarith

/-- **Proposition 1.** The single-cycle substitution barrier. -/
theorem barrier {d : ℕ} (hd : 2 ≤ d) {c ρ z : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2 ^ (d - 1))
    (hρ : 2 < ρ) (hρeq : ρ ^ d = (2 ^ d + 1 - 2 * c) + c * ρ)
    (hz : 0 < z) (hzeq : z ^ d = 2 ^ d + 1) :
    ρ - 2 < 1 / (((d : ℝ) - 1) * 2 ^ (d - 1)) ∧ ρ - 2 < (d : ℝ) / ((d : ℝ) - 1) * (z - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  simp only [show n + 2 - 1 = n + 1 by omega] at hc ⊢
  push_cast
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2pos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have hcε : c * (ρ - 2) ≤ 2 ^ (n + 1) * (ρ - 2) := mul_le_mul_of_nonneg_right hc (by linarith)
  have key := pow_sub_pow_gt (by norm_num : (0 : ℝ) < 2) hρ n
  have hpow : ρ ^ (n + 2) - 2 ^ (n + 2) = 1 + c * (ρ - 2) := by rw [hρeq]; ring
  rw [hpow] at key
  constructor
  · rw [lt_div_iff₀ (mul_pos (by linarith) h2pos)]
    nlinarith
  · -- `z > 2` and `ρ ≥ z`
    have hz2 : 2 < z := by
      by_contra! h
      have := pow_le_pow_left₀ hz.le h (n + 2)
      linarith
    have hρz : z ≤ ρ := by
      by_contra! h
      have := pow_lt_pow_left₀ h (by linarith) (by omega : n + 2 ≠ 0)
      nlinarith
    have hgoal : ((n : ℝ) + 1) * (ρ - 2) < ((n : ℝ) + 2) * (z - 2) := by
      rcases hρz.lt_or_eq with hlt | heq
      · have k2 := pow_sub_pow_gt (by linarith : (0 : ℝ) < z) hlt n
        have hzp : (2 : ℝ) ^ (n + 1) ≤ z ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hz2.le _
        have hdiff : ρ ^ (n + 2) - z ^ (n + 2) = c * (ρ - 2) := by rw [hρeq, hzeq]; ring
        rw [hdiff] at k2
        have h3 : ((n : ℝ) + 2) * 2 ^ (n + 1) * (ρ - z) ≤ ((n : ℝ) + 2) * z ^ (n + 1) * (ρ - z) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_left hzp (by positivity)
        by_contra hcon
        push_neg at hcon
        have h4 := mul_le_mul_of_nonneg_left hcon h2pos.le
        nlinarith
      · subst heq; nlinarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    have e : (n : ℝ) + 2 - 1 = (n : ℝ) + 1 := by ring
    rw [e]
    nlinarith

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Barrier
