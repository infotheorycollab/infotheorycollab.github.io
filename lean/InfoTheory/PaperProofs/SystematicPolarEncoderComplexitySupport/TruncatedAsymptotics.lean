import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedDepth
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Depth and block-error limits for subexponential polar thresholds. -/

open Filter InfoTheory Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def truncationDepth (C : ℝ) (f : ℕ → ℝ) (m : ℕ) : ℕ :=
  ⌈C * (log2 m + log2 (f m))⌉₊

theorem log2_blockLength (m : ℕ) : log2 ((2 : ℝ) ^ m) = m := by
  unfold log2
  rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem truncationDepth_bound {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m) (hf : 1 ≤ f m) :
    (truncationDepth C f m : ℝ) ≤ (C + 1) * (log2 m + log2 (f m)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : 1 ≤ log2 m := by
    unfold log2
    exact (le_div_iff₀ hlog).2 (by simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 2) hm')
  have hlogf : 0 ≤ log2 (f m) := div_nonneg (Real.log_nonneg hf) hlog.le
  have hsum : 1 ≤ log2 m + log2 (f m) := by linarith only [hlogm, hlogf]
  have hceiling := (Nat.ceil_lt_add_one (mul_nonneg hC (zero_le_one.trans hsum))).le
  unfold truncationDepth
  linarith only [hceiling, hsum]

theorem truncationDepth_isBigO {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ) (hf : ∀ᶠ m in atTop, 1 ≤ f m) :
    (fun m => (truncationDepth C f m : ℝ)) =O[atTop]
      fun m => log2 (log2 ((2 : ℝ) ^ m)) + log2 (f m) := by
  refine IsBigO.of_bound (C + 1) ?_
  filter_upwards [eventually_ge_atTop 2, hf] with m hm hfm
  rw [log2_blockLength, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  have hsum := truncationDepth_bound hC f hm hfm
  exact hsum.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith))

theorem truncationCircuit_scales {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ) (hf : ∀ᶠ m in atTop, 1 ≤ f m) :
    ((fun m => 2 * (truncationDepth C f m : ℝ)) =O[atTop]
      fun m => log2 (log2 ((2 : ℝ) ^ m)) + log2 (f m)) ∧
    ((fun m => (truncationDepth C f m : ℝ) * (2 : ℝ) ^ m) =O[atTop]
      fun m => (2 : ℝ) ^ m * (log2 (log2 ((2 : ℝ) ^ m)) + log2 (f m))) := by
  have h := truncationDepth_isBigO hC f hf
  refine ⟨h.const_mul_left 2, ?_⟩
  simpa only [mul_comm] using h.mul (isBigO_refl (fun m : ℕ => (2 : ℝ) ^ m) atTop)

theorem truncationDepth_parallel_bound {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ) {m : ℕ}
    (hm : 2 ≤ m) (hf : 1 ≤ f m) : (2 : ℝ) ^ truncationDepth C f m ≤ ((m : ℝ) * f m) ^ (C + 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hf0 : 0 < f m := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (2 : ℝ) ^ truncationDepth C f m = (2 : ℝ) ^ (truncationDepth C f m : ℝ) := by
      rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((C + 1) * (log2 m + log2 (f m))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (truncationDepth_bound hC f hm hf)
    _ = _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (mul_pos hm0 hf0)]
      congr 1
      unfold log2
      rw [Real.log_mul hm0.ne' hf0.ne']
      field_simp

theorem truncationDepth_parallel_polynomial {C k : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ) {m : ℕ}
    (hm : 2 ≤ m) (hf : 1 ≤ f m) (hk : f m ≤ (m : ℝ) ^ k) :
    (2 : ℝ) ^ truncationDepth C f m ≤ (m : ℝ) ^ ((1 + k) * (C + 1)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine (truncationDepth_parallel_bound hC f hm hf).trans ?_
  calc
    _ ≤ ((m : ℝ) * (m : ℝ) ^ k) ^ (C + 1) :=
      Real.rpow_le_rpow (mul_nonneg hm0.le (by linarith)) (mul_le_mul_of_nonneg_left hk hm0.le) (by linarith)
    _ = _ := by
      nth_rewrite 1 [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm0, ← Real.rpow_mul hm0.le]

theorem truncationDepth_div_tendsto_zero {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ)
    (hf : ∀ᶠ m in atTop, 1 ≤ f m)
    (hGrowth : Tendsto (fun m : ℕ => log2 (f m) / m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (truncationDepth C f m : ℝ) / m) atTop (𝓝 0) ∧
      (∀ᶠ m in atTop, truncationDepth C f m < m) := by
  have hlog : Tendsto (fun m : ℕ => log2 (m : ℝ) / m) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun m : ℕ => ((C + 1) * (log2 m + log2 (f m))) / m) atTop (𝓝 0) := by
    simpa only [← add_div, ← mul_div_assoc, add_zero, mul_zero] using (hlog.add hGrowth).const_mul (C + 1)
  have hlim : Tendsto (fun m : ℕ => (truncationDepth C f m : ℝ) / m) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · exact Filter.Eventually.of_forall fun _ => by positivity
    · filter_upwards [eventually_ge_atTop 2, hf] with m hm hfm
      exact div_le_div_of_nonneg_right (truncationDepth_bound hC f hm hfm) (Nat.cast_nonneg _)
  refine ⟨hlim, ?_⟩
  filter_upwards [(tendsto_order.1 hlim).2 1 zero_lt_one, eventually_ge_atTop 2] with m hm h₂
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hle : (truncationDepth C f m : ℝ) < m := by simpa using (div_lt_iff₀ hp).1 hm
  exact_mod_cast hle

theorem polarThreshold_error_tendsto_zero (f : ℕ → ℝ)
    (hError : Tendsto (fun m : ℕ => f m - m) atTop atTop) :
    Tendsto (fun m : ℕ => Real.exp (((m : ℝ) - f m) * Real.log 2)) atTop (𝓝 0) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hneg : Tendsto (fun m : ℕ => (m : ℝ) - f m) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp hError
    change Tendsto (fun m : ℕ => -(f m - m)) atTop atBot at h
    simpa only [neg_sub] using h
  exact Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hlog hneg)

/-- With a subexponential threshold and sublinear truncation depth, the residual
Rate-0 capacity term is smaller than every inverse power of the block depth. -/
theorem truncatedRateDeficit_isLittleO {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ)
    (hf : ∀ᶠ m in atTop, 1 ≤ f m)
    (hGrowth : Tendsto (fun m : ℕ => log2 (f m) / m) atTop (𝓝 0)) (c : ℝ) :
    (fun m : ℕ => f m / (2 : ℝ) ^ (m - truncationDepth C f m)) =o[atTop]
      fun m : ℕ => (m : ℝ) ^ (-c) := by
  obtain ⟨hlim, hlt⟩ := truncationDepth_div_tendsto_zero hC f hf hGrowth
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : 0 < Real.log 2 / 2 := by positivity
  have hExp := (isLittleO_exp_neg_mul_rpow_atTop hhalf (-c)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdom : (fun m : ℕ => f m / (2 : ℝ) ^ (m - truncationDepth C f m)) =O[atTop]
      fun m : ℕ => Real.exp (-(Real.log 2 / 2) * (m : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hf, hlt, (tendsto_order.1 hGrowth).2 (1 / 4) (by norm_num),
      (tendsto_order.1 hlim).2 (1 / 4) (by norm_num), eventually_ge_atTop 2] with m hfm hs hsmall hs' hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hf0 : 0 < f m := by linarith
    have hf' : Real.log (f m) ≤ ((m : ℝ) / 4) * Real.log 2 := by
      have h := (div_lt_iff₀ hm0).1 hsmall
      unfold log2 at h
      nlinarith only [(div_lt_iff₀ hlog).1 h]
    have hsBound : (truncationDepth C f m : ℝ) ≤ (m : ℝ) / 4 := by
      linarith only [(div_lt_iff₀ hm0).1 hs']
    let t := m - truncationDepth C f m
    have ht : (t : ℝ) = (m : ℝ) - (truncationDepth C f m : ℝ) := Nat.cast_sub hs.le
    have hchange : f m / (2 : ℝ) ^ t = Real.exp (Real.log (f m) - (t : ℝ) * Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log hf0, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [one_mul, Real.norm_of_nonneg (div_nonneg hf0.le (by positivity)), Real.norm_of_nonneg (Real.exp_pos _).le]
    change f m / (2 : ℝ) ^ t ≤ Real.exp (-(Real.log 2 / 2) * (m : ℝ))
    rw [hchange, ht]
    apply Real.exp_le_exp.mpr
    nlinarith only [hf', mul_le_mul_of_nonneg_right hsBound hlog.le]
  exact hdom.trans_isLittleO hExp

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
