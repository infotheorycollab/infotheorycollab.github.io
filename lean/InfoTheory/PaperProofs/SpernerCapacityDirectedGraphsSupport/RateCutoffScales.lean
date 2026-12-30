import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Real-variable scales used in the simultaneous all-length concentration proof. -/

noncomputable section

open Filter Asymptotics

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The two cutoff lengths have scales `√(ln L)` and `√L`. -/
def rateShortCutoff (L : ℝ) : ℕ := ⌊Real.sqrt (Real.log L) / 4⌋₊

/-- Calibrated deviation at the first intermediate length. -/
def rateTolerance (j : ℝ) : ℝ := 12 * (Real.log j) ^ (3 / 2 : ℝ) / Real.sqrt j

/-- The short cutoff tends to infinity with the logarithmic size parameter. -/
theorem rateShortCutoff_tendsto : Tendsto rateShortCutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).atTop_div_const
    (by norm_num : (0 : ℝ) < 4))

theorem rateTolerance_tendsto : Tendsto rateTolerance atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  unfold rateTolerance
  simpa only [Real.sqrt_eq_rpow, ← mul_div_assoc, mul_zero] using h.const_mul (12 : ℝ)

theorem rateTolerance_calibration {j : ℝ} (hj : 1 ≤ j) :
    (rateTolerance j) ^ 2 * j = 144 * Real.log j ^ 3 := by
  have hj₀ : 0 < j := zero_lt_one.trans_le hj
  have hlog := Real.log_nonneg hj
  have hpow : ((Real.log j) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = Real.log j ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog, show (3 / 2 : ℝ) * ↑(2 : ℕ) = ↑(3 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [rateTolerance, div_pow, mul_pow, Real.sq_sqrt hj₀.le, hpow, div_mul_cancel₀ _ hj₀.ne']
  norm_num

/-- The calibrated deviations have the printed triple-logarithmic upper bound. -/
theorem rateTolerance_cutoff_upper {L : ℝ} (hL : 0 < L) (hLarge : 64 ≤ Real.log L) :
    rateTolerance (rateShortCutoff L : ℝ) ≤
      36 * (Real.log (Real.log L)) ^ (3 / 2 : ℝ) / (Real.log L) ^ (1 / 4 : ℝ) := by
  let B := Real.log L
  let j : ℝ := rateShortCutoff L
  have hB : 0 < B := by dsimp [B]; linarith
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hsqrt : 8 ≤ Real.sqrt B := by
    rw [Real.le_sqrt (by norm_num) hB.le]
    norm_num
    exact hLarge
  have hj₁ : Real.sqrt B / 8 ≤ j := by
    have hfloor := Nat.lt_floor_add_one (Real.sqrt B / 4)
    change Real.sqrt B / 4 < j + 1 at hfloor
    linarith
  have hj₂ : j ≤ B := by
    have hfloor := Nat.floor_le (show 0 ≤ Real.sqrt B / 4 by positivity)
    have hsq : Real.sqrt B ≤ B := by
      rw [Real.sqrt_le_left hB.le]
      nlinarith
    exact hfloor.trans (by linarith)
  have hj1 : 1 ≤ j := by linarith
  have hj0 : 0 < j := zero_lt_one.trans_le hj1
  have hlog := Real.log_le_log hj0 hj₂
  have hdenom : B ^ (1 / 4 : ℝ) ≤ 3 * Real.sqrt j := by
    have h := Real.sqrt_le_sqrt hj₁
    have hSqrtEq : Real.sqrt (Real.sqrt B) = B ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le]
      norm_num
    rw [Real.sqrt_div (Real.sqrt_nonneg _), hSqrtEq, div_le_iff₀ (by positivity : 0 < Real.sqrt (8 : ℝ))] at h
    have h3 : Real.sqrt (8 : ℝ) ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact h.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg j))
  have hnum := Real.rpow_le_rpow (Real.log_nonneg hj1) hlog (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  have hjS : 0 < Real.sqrt j := Real.sqrt_pos.mpr hj0
  change 12 * (Real.log j) ^ (3 / 2 : ℝ) / Real.sqrt j ≤
    36 * (Real.log B) ^ (3 / 2 : ℝ) / B ^ (1 / 4 : ℝ)
  rw [div_le_div_iff₀ hjS (Real.rpow_pos_of_pos hB _)]
  have h1 := mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hB.le (1 / 4))
  have h2 := mul_le_mul_of_nonneg_left hdenom (Real.rpow_nonneg (Real.log_nonneg hB1) (3 / 2))
  nlinarith

/-- A lower bound on the calibrated deviation suffices to count the grid endpoints. -/
theorem rate_grid_size_le {L z : ℝ} (hL : 1 ≤ L) (hz : L ^ (-(1 / 16 : ℝ)) ≤ z) :
    (↑(⌊L / z⌋₊ + 1) * (2 + 2 * ↑(⌊(L / z) ^ 2⌋₊ + 1) * ↑(⌊L / z⌋₊ + 1)) : ℝ) ≤
      20 * L ^ (8 : ℕ) := by
  have hL0 := zero_lt_one.trans_le hL
  have hz0 := (Real.rpow_pos_of_pos hL0 _).trans_le hz
  have hdiv : L / z ≤ L ^ (2 : ℕ) := by
    apply (div_le_iff₀ hz0).mpr
    calc
      L = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ L ^ (31 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L ^ (2 : ℕ) * L ^ (-(1 / 16 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
  have h12 := Nat.floor_le (show 0 ≤ L / z by positivity)
  have h22 := Nat.floor_le (sq_nonneg (L / z))
  have h2 : (1 : ℝ) ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
  have h4 : (1 : ℝ) ≤ L ^ (4 : ℕ) := one_le_pow₀ hL
  have h6 : (1 : ℝ) ≤ L ^ (6 : ℕ) := one_le_pow₀ hL
  have h1Bound : (↑(⌊L / z⌋₊ + 1) : ℝ) ≤ 2 * L ^ (2 : ℕ) := by
    push_cast
    linarith
  have h2Bound : (↑(⌊(L / z) ^ 2⌋₊ + 1) : ℝ) ≤ 2 * L ^ (4 : ℕ) := by
    have hSq := pow_le_pow_left₀ (show 0 ≤ L / z by positivity) hdiv 2
    rw [← pow_mul] at hSq
    push_cast
    linarith
  calc
    _ ≤ 2 * L ^ (2 : ℕ) * (2 + 2 * (2 * L ^ (4 : ℕ)) * (2 * L ^ (2 : ℕ))) := by gcongr
    _ = (2 * L ^ (2 : ℕ)) * (2 + 8 * L ^ (6 : ℕ)) := by ring
    _ ≤ (2 * L ^ (2 : ℕ)) * (10 * L ^ (6 : ℕ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring

/-- A transitive slice of order the ceiling of the natural logarithm exists even
after one vertex is removed, for all sufficiently large tournaments. -/
theorem ceil_log_transitive_size :
    ∀ᶠ n : ℕ in atTop, 2 ^ (⌈Real.log (n : ℝ)⌉₊ - 1) ≤ n - 1 := by
  have hLn := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (16 : ℕ), hLn.eventually_ge_atTop 1] with n hn hL
  let L := Real.log (n : ℝ)
  let t := ⌈L⌉₊
  change 1 ≤ L at hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ t := by
    have h := (show (1 : ℝ) ≤ L from hL).trans (Nat.le_ceil L)
    exact_mod_cast h
  have htL : ((t - 1 : ℕ) : ℝ) ≤ L := by
    rw [Nat.cast_sub ht, Nat.cast_one]
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    linarith
  have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hpow : (2 : ℝ) ^ (t - 1) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn0]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (Real.log (n : ℝ)) (3 / 4)]
    exact mul_le_mul hlog2 htL (Nat.cast_nonneg _) (by norm_num)
  have hnQuarter : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hn16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hh : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [hh] at h
  have hhalf : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hnQuarter (by positivity)
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  have hfinal : (2 : ℝ) ^ (t - 1) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact (hpow.trans hhalf).trans (by linarith)
  exact_mod_cast hfinal

/-- The tolerance is eventually at least a small inverse power of `L`; this
allows all the logarithmic tail prefactors to be controlled by powers of `L`. -/
theorem rateTolerance_cutoff_lower :
    ∀ᶠ L : ℝ in atTop, L ^ (-(1 / 16 : ℝ)) ≤ rateTolerance (rateShortCutoff L : ℝ) := by
  have hJ := (tendsto_natCast_atTop_atTop (R := ℝ)).comp rateShortCutoff_tendsto
  have hJlog := Real.tendsto_log_atTop.comp hJ
  have hB := Real.tendsto_log_atTop
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hJlog.eventually_ge_atTop 1,
    hB.eventually_ge_atTop 1, hsmall] with L hL hJL hB hLog
  let B := Real.log L
  let j : ℝ := rateShortCutoff L
  change 1 ≤ Real.log j at hJL
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hjs : j ≤ B := by
    have h := Nat.floor_le (show 0 ≤ Real.sqrt B / 4 by positivity)
    have hh : Real.sqrt B ≤ B := (Real.sqrt_le_left hB0.le).mpr (by
      nlinarith only [mul_nonneg hB0.le (sub_nonneg.mpr (show 1 ≤ B from hB))])
    exact h.trans (by linarith)
  have hJ1 : 1 ≤ j := by
    have hj0 : 0 < j := by
      have h : j ≠ 0 := by
        intro he
        rw [he, Real.log_zero] at hJL
        linarith
      exact lt_of_le_of_ne (Nat.cast_nonneg _) h.symm
    exact (Real.log_le_log_iff zero_lt_one hj0).mp (by simpa using (zero_le_one.trans hJL))
  have hLog' : B ≤ L ^ (1 / 8 : ℝ) := by
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (show 0 ≤ Real.log L from hB0.le),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _)] using hLog
  have hden : Real.sqrt j ≤ L ^ (1 / 16 : ℝ) := by
    have h := Real.sqrt_le_sqrt (hjs.trans hLog')
    rw [Real.sqrt_eq_rpow (L ^ (1 / 8 : ℝ)), ← Real.rpow_mul hL0.le,
      show (1 / 8 : ℝ) * (1 / 2) = 1 / 16 by norm_num] at h
    exact h
  rw [Real.rpow_neg hL0.le, rateTolerance]
  have hnum : 1 ≤ 12 * (Real.log j) ^ (3 / 2 : ℝ) := by
    have h := Real.one_le_rpow hJL (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    linarith
  calc
    _ ≤ (Real.sqrt j)⁻¹ := inv_anti₀ (by positivity : 0 < Real.sqrt j) hden
    _ ≤ _ := by rw [← one_div]; exact div_le_div_of_nonneg_right hnum (by positivity)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
