import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoLargeOverlapRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Combine the high-agreement counts with their uniform exponent savings. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem centeredOrder_cube_le_power {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, (m n : ℝ) ^ 3 ≤ (n : ℝ) ^ (3 / 10 : ℝ) := by
  have hLn2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLog := (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPoly := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 3 / 10)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    (lengthTwoCenteredOrder_tendsto hm).eventually_lt_const (by norm_num : (4 : ℝ) < 5),
    hPoly.bound (show 0 < Real.log 2 ^ 3 / 125 by positivity)]
    with n hn hL hM hBound
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change (1 : ℝ) ≤ log2 (n : ℝ) at hL
  have hL0 : 0 < log2 (n : ℝ) := by linarith
  have hm₁ := ((div_lt_iff₀ hL0).mp hM).le
  change ‖Real.log (n : ℝ) ^ (3 : ℝ)‖ ≤ Real.log 2 ^ 3 / 125 * ‖(n : ℝ) ^ (3 / 10 : ℝ)‖ at hBound
  rw [show Real.log (n : ℝ) ^ (3 : ℝ) = Real.log (n : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ 3,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hnR) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hBound
  calc
    _ ≤ (5 * log2 (n : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm₁ 3
    _ = 125 * Real.log (n : ℝ) ^ 3 / Real.log 2 ^ 3 := by unfold log2; rw [mul_pow, div_pow]; ring
    _ ≤ _ := (div_le_iff₀ (pow_pos hLn2 3)).mpr (by nlinarith only [hBound])

/-- A high-agreement fiber, weighted relative to the success probability
of one candidate, is eventually at most twice the printed geometric
factor. All integer overlap and agreement choices use the same cutoff. -/
theorem eventually_lengthTwo_highAgreement_term_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ b d : ℕ, d ≤ b → b ≤ m n → (9 / 10 : ℝ) * (m n : ℝ) < (d : ℝ) →
      let t := m n - d
      let h := m n - b
      let saving := (lengthTwoR (m n) : ℝ) - ((lengthTwoR b : ℝ) + lengthTwoR d) / 2
      (n : ℝ) ^ h * (m n : ℝ) ^ (3 * t) * (2 : ℝ) ^ (-saving) ≤
        2 * (n : ℝ) ^ (-(t : ℝ) / 2) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), centeredOrder_cube_le_power hm,
    eventually_lengthTwo_highOverlap_savings hm] with n hn hM hSave b d hdb hbm hd
  intro t h saving
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have ht : (t : ℝ) = (m n : ℝ) - d := Nat.cast_sub (hdb.trans hbm)
  have hh : (h : ℝ) = (m n : ℝ) - b := Nat.cast_sub hbm
  have hTH : (h : ℝ) ≤ t := by rw [ht, hh]; exact sub_le_sub_left (by exact_mod_cast hdb) _
  have hSavings := (hSave b d hdb hbm hd).1
  change (9 / 10 : ℝ) * (2 * ((m n : ℝ) - d) - ((b : ℝ) - d)) * log2 (n : ℝ) - 1 ≤ saving at hSavings
  rw [← ht, show (b : ℝ) - d = (t : ℝ) - (h : ℝ) by rw [ht, hh]; ring] at hSavings
  have hScale : (9 / 10 : ℝ) * ((t : ℝ) + h) * log2 (n : ℝ) - 1 ≤ saving := by linarith only [hSavings]
  have hPow : (m n : ℝ) ^ (3 * t) ≤ (n : ℝ) ^ ((3 / 10 : ℝ) * (t : ℝ)) := by
    rw [pow_mul, Real.rpow_mul hn0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hM _
  have hExp : (2 : ℝ) ^ (-saving) ≤ 2 * (n : ℝ) ^ (-(9 / 10 : ℝ) * ((t : ℝ) + h)) := by
    calc
      _ ≤ (2 : ℝ) ^ (1 - (9 / 10 : ℝ) * ((t : ℝ) + h) * log2 (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hScale])
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        congr 1
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn0]
        congr 1
        unfold log2
        field_simp [ne_of_gt (Real.log_pos one_lt_two)] <;> ring
  calc
    _ ≤ (n : ℝ) ^ h * (n : ℝ) ^ ((3 / 10 : ℝ) * (t : ℝ)) *
          (2 * (n : ℝ) ^ (-(9 / 10 : ℝ) * ((t : ℝ) + h))) := by gcongr
    _ = 2 * ((n : ℝ) ^ h * (n : ℝ) ^ ((3 / 10 : ℝ) * (t : ℝ)) *
          (n : ℝ) ^ (-(9 / 10 : ℝ) * ((t : ℝ) + h))) := by ring
    _ = 2 * (n : ℝ) ^ ((h : ℝ) + 3 / 10 * (t : ℝ) - 9 / 10 * ((t : ℝ) + h)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      congr 1
      ring
    _ ≤ _ := by
      gcongr
      linarith only [hTH]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
