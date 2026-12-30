import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Rate rounding for equal-weight subcodes -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Asymptotics
open scoped Topology

/-- Rounding the message count upward increases it by at most a factor of two. -/
theorem Mn_upper {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (Mn n R : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
  have hPow : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.one_le_rpow (by norm_num) (by positivity)
  unfold Mn
  have h := Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) ^ ((n : ℝ) * R) by positivity)
  linarith

theorem Mn_ge_two {n : ℕ} {R : ℝ} (hn : 0 < n) (hR : 0 < R) : 2 ≤ Mn n R := by
  have hPow : 1 < (2 : ℝ) ^ ((n : ℝ) * R) := Real.one_lt_rpow one_lt_two (by positivity)
  have h : (1 : ℝ) < Mn n R := hPow.trans_le (Nat.le_ceil _)
  have hNat : 1 < Mn n R := by exact_mod_cast h
  omega

theorem log2_Mn_bounds (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (n : ℝ) * R ≤ log2 (Mn n R) ∧ log2 (Mn n R) ≤ (n : ℝ) * R + 1 := by
  have hPow : 0 < (2 : ℝ) ^ ((n : ℝ) * R) := by positivity
  have hMn : (0 : ℝ) < Mn n R := hPow.trans_le (Nat.le_ceil _)
  have hLog : log2 ((2 : ℝ) ^ ((n : ℝ) * R)) = (n : ℝ) * R := by rw [log2_rpow zero_lt_two, log2_two, mul_one]
  refine ⟨?_, ?_⟩
  · simpa only [hLog] using log2_le_log2 hPow (show (2 : ℝ) ^ ((n : ℝ) * R) ≤ (Mn n R : ℝ) from Nat.le_ceil _)
  · have h := log2_le_log2 hMn (Mn_upper (n := n) hR)
    rw [log2_mul (by norm_num) hPow.ne', log2_two, hLog, add_comm] at h
    exact h

/-- A fixed positive rate gap eventually pays the full best-half and
constant-weight-class size loss, with the ceilings kept on both sides. -/
theorem eventually_Mn_le_pruned_size {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∀ᶠ n : ℕ in atTop, (Mn n r : ℝ) ≤ (Mn n R : ℝ) / (2 * ((n : ℝ) + 1)) := by
  let c := Real.log 2 * (R - r)
  have hc : 0 < c := mul_pos log2_pos_log2 (sub_pos.mpr hR)
  have ho := (isLittleO_pow_exp_pos_mul_atTop 1 hc).bound (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  simp only [pow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_pos (Real.exp_pos (c * (n : ℝ)))] at hn
  have hScale : 4 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * (R - r)) := by
    rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * ((n : ℝ) * (R - r)) = c * n by dsimp [c]; ring]
    linarith
  apply (le_div_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 1))).mpr
  calc
    _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * r)) * (2 * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (Mn_upper hr.le) (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) * r) * (4 * ((n : ℝ) + 1)) := by ring
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ ((n : ℝ) * (R - r)) :=
      mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) * R) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    _ ≤ (Mn n R : ℝ) := Nat.le_ceil _

/-- The log of the number of binary Hamming shells is sublinear in blocklength. -/
theorem tendsto_log2_succ_over_n :
    Tendsto (fun n : ℕ => log2 ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSucc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).mpr hNat
  have hLog := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hSucc).div_const (Real.log 2)
  have hInv := hNat.inv_tendsto_atTop
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hRatio := hOne.add hInv
  have h := hLog.mul hRatio
  simp only [zero_div, add_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hSucc' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) / Real.log 2 * (1 + (n : ℝ)⁻¹) =
    log2 ((n : ℝ) + 1) / (n : ℝ)
  unfold log2
  field_simp [hn'.ne', hSucc'.ne', log2_pos_log2.ne']

/-- The logarithm of the polynomial pruning penalty, divided by blocklength,
vanishes for every fixed output alphabet. -/
theorem tendsto_pruning_penalty (k : ℕ) :
    Tendsto (fun n : ℕ => (log2 (4 * (1 + ((n / 2 : ℕ) : ℝ)) ^ (2 * (k - 1))) + 1) / (n : ℝ))
      atTop (𝓝 0) := by
  let u (n : ℕ) := log2 (1 + ((n / 2 : ℕ) : ℝ)) / (n : ℝ)
  have hULow (n : ℕ) : 0 ≤ u n := by
    unfold u
    apply div_nonneg _ (Nat.cast_nonneg n)
    rw [← log2_one]
    exact log2_le_log2 zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) (n / 2)])
  have hUUp (n : ℕ) : u n ≤ log2 ((n : ℝ) + 1) / (n : ℝ) := by
    have hNat : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
    exact div_le_div_of_nonneg_right (log2_le_log2 (by positivity) (by linarith)) (Nat.cast_nonneg n)
  have hU : Tendsto u atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_log2_succ_over_n hULow hUUp
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hCombined := (hNat.inv_tendsto_atTop.const_mul 3).add (hU.const_mul ((2 * (k - 1) : ℕ) : ℝ))
  simp only [mul_zero, add_zero] at hCombined
  refine hCombined.congr' (Eventually.of_forall fun n => ?_)
  have h4 : log2 4 = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_pow, log2_two]; norm_num
  change 3 * (n : ℝ)⁻¹ + ((2 * (k - 1) : ℕ) : ℝ) * u n =
    (log2 (4 * (1 + ((n / 2 : ℕ) : ℝ)) ^ (2 * (k - 1))) + 1) / (n : ℝ)
  rw [log2_mul (by norm_num) (by positivity), h4, log2_pow]
  unfold u
  simp only [div_eq_mul_inv]
  ring

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
