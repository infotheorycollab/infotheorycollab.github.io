import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Order.Lemmas

/-! # Encoding bounds for rational enclosure endpoints -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Reducing an integer fraction can only divide its original denominator. -/
theorem den_dvd_of_int_div_nat (n : ℤ) (d : ℕ) :
    ((n : ℚ) / (d : ℚ)).den ∣ d := by
  rw [← Int.natCast_dvd_natCast]
  simpa [Rat.divInt_eq_div] using Rat.den_dvd n (d : ℤ)

/-- A magnitude bound and a denominator bound control the reduced numerator. -/
theorem natAbs_num_le_mul_den (q : ℚ) {m : ℕ} (hm : |(q : ℝ)| ≤ m) :
    q.num.natAbs ≤ m * q.den := by
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast q.num_div_den.symm
  rw [hq, abs_div, abs_of_nonneg hden.le, div_le_iff₀ hden] at hm
  have hi : |q.num| ≤ ((m * q.den : ℕ) : ℤ) := by exact_mod_cast hm
  rw [Int.abs_eq_natAbs] at hi
  exact Int.ofNat_le.mp hi

/-- The signed binary exponent has magnitude at most the larger input bit bound. -/
theorem binaryLogIndex_bound {q : ℚ} (hq : 0 < q) (bits : ℕ)
    (hn : q.num.natAbs ≤ 2 ^ bits) (hd : q.den ≤ 2 ^ bits) :
    (Int.log 2 q).natAbs ≤ bits := by
  let E : ℚ := 2 ^ bits
  have hE : 0 < E := by positivity
  have hden₀ : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  have hden₁ : (1 : ℚ) ≤ q.den := by exact_mod_cast q.pos
  have hdenE : (q.den : ℚ) ≤ E := by
    change (q.den : ℚ) ≤ (2 : ℚ) ^ bits
    exact_mod_cast hd
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hnum₁ : (1 : ℚ) ≤ (q.num : ℚ) := by
    exact_mod_cast (show (1 : ℤ) ≤ q.num by omega)
  have hnumE : (q.num : ℚ) ≤ E := by
    have h := Int.natAbs_of_nonneg hnum.le
    change (q.num : ℚ) ≤ (2 : ℚ) ^ bits
    exact_mod_cast (show q.num ≤ ((2 ^ bits : ℕ) : ℤ) by
      rw [← h]
      exact_mod_cast hn)
  have hlo : 1 / E ≤ q := by
    calc
      1 / E ≤ (q.num : ℚ) / (q.den : ℚ) :=
        div_le_div₀ (zero_le_one.trans hnum₁) hnum₁ hden₀ hdenE
      _ = q := q.num_div_den
  have hhi : q ≤ E := by
    rw [← q.num_div_den]
    exact (div_le_self (zero_le_one.trans hnum₁) hden₁).trans hnumE
  have hpow (n : ℤ) : Int.log 2 ((2 : ℚ) ^ n) = n := by
    exact Int.log_zpow (R := ℚ) (b := 2) (by decide) n
  have hlo' : (2 : ℚ) ^ (-(bits : ℤ)) ≤ q := by
    simpa [E, zpow_neg, one_div] using hlo
  have hhi' : q ≤ (2 : ℚ) ^ (bits : ℤ) := by
    simpa [E] using hhi
  have hleft := Int.log_mono_right (b := 2) (zpow_pos (by norm_num : (0 : ℚ) < 2) _) hlo'
  have hright := Int.log_mono_right (b := 2) hq hhi'
  rw [hpow] at hleft hright
  have hsq : (Int.log 2 q) * (Int.log 2 q) ≤ (bits : ℤ) * bits := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hright) (by linarith : 0 ≤ (bits : ℤ) + Int.log 2 q)]
  simpa using Int.natAbs_le_iff_mul_self_le.mpr hsq

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
