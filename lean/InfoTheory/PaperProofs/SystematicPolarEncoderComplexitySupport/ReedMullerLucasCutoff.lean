import Mathlib.Data.Nat.Choose.Lucas

/-! The Lucas identity for the central Reed--Muller cutoff. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The binary coefficient at an index that is a power of two reads the
corresponding digit of the upper index. -/
theorem choose_pow_two_mod_bit (n q : ℕ) :
    (n.choose (2 ^ q) : ZMod 2) = ((n / 2 ^ q : ℕ) : ZMod 2) := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ']
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
      (n := n) (k := 2 * 2 ^ q)
    have hmod : (2 * 2 ^ q) % 2 = 0 := by simp
    have hdiv : (2 * 2 ^ q) / 2 = 2 ^ q := Nat.mul_div_cancel_left _ (by decide)
    rw [hmod, hdiv, Nat.choose_zero_right, one_mul] at h
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h, ih, Nat.div_div_eq_div_mul]

/-- At the self-dual power-of-two cutoff, the low-weight indicator is one
plus the binomial coefficient at the middle index, in the binary field. -/
theorem choose_pow_two_cutoff (n q : ℕ) (hn : n < 2 ^ (q + 1)) :
    (if n ≤ 2 ^ q - 1 then (1 : ZMod 2) else 0) = 1 + (n.choose (2 ^ q) : ZMod 2) := by
  have hp : 0 < (2 : ℕ) ^ q := by positivity
  rw [choose_pow_two_mod_bit]
  by_cases h : n < 2 ^ q
  · have hc : n ≤ 2 ^ q - 1 := by omega
    simp [hc, Nat.div_eq_of_lt h]
  · have hc : ¬ n ≤ 2 ^ q - 1 := by omega
    have hlow : 1 ≤ n / 2 ^ q := (Nat.le_div_iff_mul_le hp).2 (by simpa using Nat.le_of_not_gt h)
    have hhigh : n / 2 ^ q < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_succ, Nat.mul_comm] using hn)
    have hdiv : n / 2 ^ q = 1 := by omega
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    simp [hc, hdiv, htwo]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
