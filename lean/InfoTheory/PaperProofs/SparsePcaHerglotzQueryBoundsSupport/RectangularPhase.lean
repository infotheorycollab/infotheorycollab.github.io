import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ScanLimit
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ShiftMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Corollary 1: Rectangular hard-phase indistinguishability, automatic validity of `λ/p ≤ M³`,
asymptotic rates for `A`, `m`, `M`, vanishing of the TV bound for `q = o(p/λ)` and `D = o(M⁻¹)`,
and the square specialization `β = 1`. -/

open Real Filter Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- Auxiliary: `⌊x⌋₊ / x → 1` as `x → ∞`. -/
private theorem floor_div_self_tendsto_one :
    Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℝ) / x) atTop (𝓝 1) := by
  have h1 : ∀ᶠ x : ℝ in atTop, 1 - 1 / x ≤ ((⌊x⌋₊ : ℕ) : ℝ) / x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hlt := Nat.sub_one_lt_floor x
    exact (by rw [sub_div, div_self hx.ne'] : 1 - 1 / x = (x - 1) / x).trans_le
      (div_le_div_of_nonneg_right hlt.le hx.le)
  have h2 : ∀ᶠ x : ℝ in atTop, ((⌊x⌋₊ : ℕ) : ℝ) / x ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_le_one hx]
    exact Nat.floor_le hx.le
  have hlow : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds h1 h2

/-- `p(n) / n^β → 1` for `β > 0`. -/
theorem ambientDimension_ratio_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (ambientDimension β n : ℝ) / (n : ℝ) ^ β) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  exact floor_div_self_tendsto_one.comp hpow

/-- `k(n) / n^{αβ} → 1` for `α > 0, β > 0`. -/
theorem spikeSparsity_ratio_tendsto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (spikeSparsity α β n : ℝ) / (n : ℝ) ^ (α * β)) atTop (𝓝 1) := by
  have hp_top : Tendsto (fun n : ℕ => (ambientDimension β n : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop :=
      (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
    have h1 := ambientDimension_ratio_tendsto hβ
    have hmul := h1.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hpow
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
    exact div_mul_cancel₀ _ (rpow_pos_of_pos hn0 β).ne'
  have hpa_top : Tendsto (fun n : ℕ => (ambientDimension β n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp hp_top
  have hratio1 : Tendsto (fun n : ℕ => (spikeSparsity α β n : ℝ) / (ambientDimension β n : ℝ) ^ α)
      atTop (𝓝 1) :=
    floor_div_self_tendsto_one.comp hpa_top
  have hratio2 : Tendsto (fun n : ℕ => ((ambientDimension β n : ℝ) / (n : ℝ) ^ β) ^ α) atTop (𝓝 1) := by
    have h := ((ambientDimension_ratio_tendsto hβ).rpow_const (p := α) (Or.inl (by norm_num)))
    simpa [one_rpow] using h
  have hmul := hratio1.mul hratio2
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hp_top.eventually_gt_atTop 0] with n hn hp0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  rw [div_rpow hp0.le (rpow_pos_of_pos hn0 β).le, ← rpow_mul hn0.le, mul_comm β α]
  field_simp [(rpow_pos_of_pos hp0 α).ne', (rpow_pos_of_pos hn0 (α * β)).ne']

/-- Eventual parameter validity in the rectangular hard phase: `2 ≤ n`, `2 ≤ p`, `1 ≤ k`, `k^2 < p`. -/
theorem rectangular_dims_eventually {α β : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 2 ≤ ambientDimension β n ∧ 1 ≤ spikeSparsity α β n ∧
      (spikeSparsity α β n) ^ 2 < ambientDimension β n := by
  have hp_ratio := ambientDimension_ratio_tendsto hβ
  have hk_ratio := spikeSparsity_ratio_tendsto hα0 hβ
  have hp_ge : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ) ^ β ≤ ambientDimension β n := by
    filter_upwards [hp_ratio.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop (1 : ℕ)] with n hn h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le h1)
    rwa [le_div_iff₀ (rpow_pos_of_pos hn0 β)] at hn
  have hk_le : ∀ᶠ n : ℕ in atTop, (spikeSparsity α β n : ℝ) ≤ 2 * (n : ℝ) ^ (α * β) := by
    filter_upwards [hk_ratio.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop (1 : ℕ)] with n hn h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le h1)
    rwa [div_le_iff₀ (rpow_pos_of_pos hn0 (α * β))] at hn
  have hk_ge : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ) ^ (α * β) ≤ spikeSparsity α β n := by
    filter_upwards [hk_ratio.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop (1 : ℕ)] with n hn h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le h1)
    rwa [le_div_iff₀ (rpow_pos_of_pos hn0 (α * β))] at hn
  have hexp : 0 < (1 - 2 * α) * β := mul_pos (by linarith) hβ
  have hgap : ∀ᶠ n : ℕ in atTop, (8 : ℝ) < (n : ℝ) ^ ((1 - 2 * α) * β) :=
    ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 8
  have hp_big : ∀ᶠ n : ℕ in atTop, (4 : ℝ) < (n : ℝ) ^ β :=
    ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 4
  have hk_big : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < (n : ℝ) ^ (α * β) :=
    ((tendsto_rpow_atTop (mul_pos hα0 hβ)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 2
  filter_upwards [eventually_ge_atTop (2 : ℕ), hp_ge, hk_le, hk_ge, hgap, hp_big, hk_big]
    with n hn hp_lo hk_hi hk_lo hgap' hp_big' hk_big'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  refine ⟨hn, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ≤ ambientDimension β n := by linarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ spikeSparsity α β n := by linarith
    exact_mod_cast this
  · have hk2 : ((spikeSparsity α β n : ℝ) ^ 2) < (ambientDimension β n : ℝ) := by
      have h1 : (spikeSparsity α β n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 * α * β) := by
        calc (spikeSparsity α β n : ℝ) ^ 2
            ≤ (2 * (n : ℝ) ^ (α * β)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hk_hi 2
          _ = 4 * ((n : ℝ) ^ (α * β)) ^ 2 := by ring
          _ = 4 * (n : ℝ) ^ (2 * α * β) := by
              rw [← rpow_natCast ((n : ℝ) ^ (α * β)) 2, ← rpow_mul hn0.le]
              congr 2; push_cast; ring
      have h2 : 4 * (n : ℝ) ^ (2 * α * β) < (1 / 2 : ℝ) * (n : ℝ) ^ β := by
        have hmul : (n : ℝ) ^ (2 * α * β) * (n : ℝ) ^ ((1 - 2 * α) * β) = (n : ℝ) ^ β := by
          rw [← rpow_add hn0]; congr 1; ring
        have hpos : 0 < (n : ℝ) ^ (2 * α * β) := rpow_pos_of_pos hn0 _
        nlinarith [mul_lt_mul_of_pos_left hgap' hpos]
      linarith
    exact_mod_cast hk2

/-- Corollary 1(1): `A / ln n → (1 - 2α)β`, `A → ∞`, `m / n^{2αβ + 2γ - 1} → 1`, `m → ∞`,
`M / (n^{-(αβ + γ - 1/2)/2} (ln n)^{-3/4}) → ((1 - 2α)β)^{-3/4}`, and `M → 0`. -/
theorem corollary1_asymptotics {α β γ : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) (hβ : 0 < β)
    (hγ_lo : 1 / 2 - α * β < γ) :
    Tendsto (fun n : ℕ => paramA (ambientDimension β n) (spikeSparsity α β n) / Real.log n)
      atTop (𝓝 ((1 - 2 * α) * β)) ∧
    Tendsto (fun n : ℕ => paramA (ambientDimension β n) (spikeSparsity α β n)) atTop atTop ∧
    Tendsto (fun n : ℕ => paramSmallM n (spikeSparsity α β n) (signalStrength γ n) /
      (n : ℝ) ^ (2 * α * β + 2 * γ - 1)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => paramSmallM n (spikeSparsity α β n) (signalStrength γ n)) atTop atTop ∧
    Tendsto (fun n : ℕ => paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n))
      atTop (𝓝 0) := by
  have hp_ratio := ambientDimension_ratio_tendsto hβ
  have hk_ratio := spikeSparsity_ratio_tendsto hα0 hβ
  -- `A(n) / log n → (1 - 2α)β`
  have hA_ratio : Tendsto (fun n : ℕ => paramA (ambientDimension β n) (spikeSparsity α β n) / Real.log n)
      atTop (𝓝 ((1 - 2 * α) * β)) := by
    have hq_ratio : Tendsto (fun n : ℕ =>
        ((ambientDimension β n : ℝ) / (spikeSparsity α β n : ℝ) ^ 2) /
          (n : ℝ) ^ ((1 - 2 * α) * β)) atTop (𝓝 1) := by
      have hdiv := hp_ratio.div (hk_ratio.pow 2) (by norm_num)
      simp only [one_pow, div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
      have h1 : (n : ℝ) ^ β / ((n : ℝ) ^ (α * β)) ^ 2 = (n : ℝ) ^ ((1 - 2 * α) * β) := by
        rw [← rpow_natCast ((n : ℝ) ^ (α * β)) 2, ← rpow_mul hn0.le, ← rpow_sub hn0]
        congr 1; push_cast; ring
      change ((ambientDimension β n : ℝ) / (n : ℝ) ^ β) /
          ((spikeSparsity α β n : ℝ) / (n : ℝ) ^ (α * β)) ^ 2 = _
      rw [div_pow, div_div_div_comm, h1]
    have hlog_q : Tendsto (fun n : ℕ =>
        Real.log (((ambientDimension β n : ℝ) / (spikeSparsity α β n : ℝ) ^ 2) /
          (n : ℝ) ^ ((1 - 2 * α) * β))) atTop (𝓝 0) := by
      rw [← Real.log_one]
      exact (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hq_ratio
    have hlog_div : Tendsto (fun n : ℕ =>
        Real.log (((ambientDimension β n : ℝ) / (spikeSparsity α β n : ℝ) ^ 2) /
          (n : ℝ) ^ ((1 - 2 * α) * β)) / Real.log n) atTop (𝓝 0) :=
      hlog_q.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hadd := hlog_div.add (tendsto_const_nhds (x := (1 - 2 * α) * β))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [rectangular_dims_eventually hα0 hα hβ] with n ⟨hn2, hp2, hk1, _⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn2)).ne'
    have hp0 : (0 : ℝ) < ambientDimension β n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2)
    have hk0 : (0 : ℝ) < spikeSparsity α β n := by exact_mod_cast (zero_lt_one.trans_le hk1)
    unfold paramA
    rw [Real.log_div (by positivity) (rpow_pos_of_pos hn0 _).ne', Real.log_rpow hn0]
    field_simp [hlog0]; ring
  have hA_top : Tendsto (fun n : ℕ => paramA (ambientDimension β n) (spikeSparsity α β n)) atTop atTop := by
    have hpos : 0 < (1 - 2 * α) * β := mul_pos (by linarith) hβ
    have hmul := hA_ratio.pos_mul_atTop hpos (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    exact div_mul_cancel₀ _ hlog0
  -- `m(n) / n^{2αβ + 2γ - 1} → 1`
  have hm_ratio : Tendsto (fun n : ℕ =>
      paramSmallM n (spikeSparsity α β n) (signalStrength γ n) /
        (n : ℝ) ^ (2 * α * β + 2 * γ - 1)) atTop (𝓝 1) := by
    have h2 := hk_ratio.pow 2
    rw [one_pow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
    have hsig : (signalStrength γ n : ℝ) = (n : ℝ) ^ (-γ) := rfl
    change ((spikeSparsity α β n : ℝ) / (n : ℝ) ^ (α * β)) ^ 2 = _
    unfold paramSmallM
    rw [hsig, div_pow]
    have hpow : (n : ℝ) * ((n : ℝ) ^ (-γ)) ^ 2 * (n : ℝ) ^ (2 * α * β + 2 * γ - 1) =
        ((n : ℝ) ^ (α * β)) ^ 2 := by
      rw [mul_assoc, ← rpow_natCast ((n : ℝ) ^ (-γ)) 2, ← rpow_mul hn0.le, ← rpow_add hn0,
        ← rpow_natCast ((n : ℝ) ^ (α * β)) 2, ← rpow_mul hn0.le]
      conv_lhs => arg 1; rw [← rpow_one (n : ℝ)]
      rw [← rpow_add hn0]
      congr 1; push_cast; ring
    rw [div_div, hpow]
  have hm_top : Tendsto (fun n : ℕ =>
      paramSmallM n (spikeSparsity α β n) (signalStrength γ n)) atTop atTop := by
    have hexp : 0 < 2 * α * β + 2 * γ - 1 := by linarith
    have hmul := hm_ratio.pos_mul_atTop (by norm_num : (0 : ℝ) < 1)
      ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
    exact div_mul_cancel₀ _ (rpow_pos_of_pos hn0 _).ne'
  -- `M(n) → 0`
  have hM_zero : Tendsto (fun n : ℕ =>
      paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n)) atTop (𝓝 0) := by
    have hmA3_top : Tendsto (fun n : ℕ =>
        paramSmallM n (spikeSparsity α β n) (signalStrength γ n) *
          (paramA (ambientDimension β n) (spikeSparsity α β n)) ^ 3) atTop atTop :=
      hm_top.atTop_mul_atTop₀ ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hA_top)
    have hinv : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    refine (hinv.comp hmA3_top).congr' ?_
    filter_upwards [rectangular_dims_eventually hα0 hα hβ] with n ⟨hn2, _, hk1, hkp⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hlam : 0 < (signalStrength γ n : ℝ) := rpow_pos_of_pos hn0 _
    exact (paramM_eq_inv_quarter (by omega) hk1 hkp hlam).symm
  exact ⟨hA_ratio, hA_top, hm_ratio, hm_top, hM_zero⟩

/-- Corollary 1(2): The condition `λ/p ≤ M³` holds automatically for all sufficiently large `n`. -/
theorem corollary1_lambda_div_p_le_M_cube {α β γ : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) (hβ : 0 < β)
    (hγ_hi : γ < (1 - α * β) / 2) :
    ∀ᶠ n : ℕ in atTop,
      (signalStrength γ n : ℝ) / (ambientDimension β n : ℝ) ≤
        (paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n)) ^ 3 := by
  have hp_ratio := ambientDimension_ratio_tendsto hβ
  have hk_ratio := spikeSparsity_ratio_tendsto hα0 hβ
  -- Show `k^3 A^{9/2} / (p^2 n^{3/2}) ≤ λ` eventually, which is equivalent to `λ / p ≤ M^3`!
  have hmargin : 0 < (3 / 2 - γ) + (2 - 3 * α) * β := by
    have h1 : 0 < (2 - 3 * α) * β := mul_pos (by linarith) hβ
    have h2 : γ < 1 / 2 := by nlinarith [mul_pos hα0 hβ]
    linarith
  have hlog_o := isLittleO_log_rpow_atTop (show (0 : ℝ) < ((3 / 2 - γ) + (2 - 3 * α) * β) / 5 by positivity)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ (9 / 2 : ℝ) * (32 * β ^ (9 / 2 : ℝ)) ≤
        (n : ℝ) ^ ((3 / 2 - γ) + (2 - 3 * α) * β) := by
    set δ := ((3 / 2 - γ) + (2 - 3 * α) * β)
    have hδ : 0 < δ := hmargin
    have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (δ / 9) := by
      have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / 9 by positivity)).bound (by norm_num : (0 : ℝ) < 1)
      filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1.le),
        Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (by linarith) _)] at hx
      exact hx
    have h2 : ∀ᶠ n : ℕ in atTop, (32 * β ^ (9 / 2 : ℝ)) ≤ (n : ℝ) ^ (δ / 2) :=
      ((tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, h2, eventually_ge_atTop (2 : ℕ)]
      with n hlogn hconst hn2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    calc (Real.log n) ^ (9 / 2 : ℝ) * (32 * β ^ (9 / 2 : ℝ))
        ≤ ((n : ℝ) ^ (δ / 9)) ^ (9 / 2 : ℝ) * (n : ℝ) ^ (δ / 2) :=
          mul_le_mul (rpow_le_rpow hlog_nn hlogn (by norm_num)) hconst (by positivity) (by positivity)
      _ = (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := by
          rw [← rpow_mul hn0.le]; congr 2; ring
      _ = (n : ℝ) ^ δ := by rw [← rpow_add hn0]; congr 1; ring
  have hp_ge : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ) ^ β ≤ ambientDimension β n := by
    filter_upwards [hp_ratio.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop (1 : ℕ)] with n hn h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le h1)
    rwa [le_div_iff₀ (rpow_pos_of_pos hn0 β)] at hn
  have hk_le : ∀ᶠ n : ℕ in atTop, (spikeSparsity α β n : ℝ) ≤ 2 * (n : ℝ) ^ (α * β) := by
    filter_upwards [hk_ratio.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop (1 : ℕ)] with n hn h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le h1)
    rwa [div_le_iff₀ (rpow_pos_of_pos hn0 (α * β))] at hn
  filter_upwards [rectangular_dims_eventually hα0 hα hβ, hp_ge, hk_le, hsmall]
    with n ⟨hn2, hp2, hk1, hkp⟩ hp_lo hk_hi hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
  have hp0 : (0 : ℝ) < ambientDimension β n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2)
  have hk0 : (0 : ℝ) < spikeSparsity α β n := by exact_mod_cast (zero_lt_one.trans_le hk1)
  have hlam : 0 < (signalStrength γ n : ℝ) := rpow_pos_of_pos hn0 _
  have hA_pos := paramA_pos hk1 hkp
  have hA_le : paramA (ambientDimension β n) (spikeSparsity α β n) ≤ β * Real.log n := by
    unfold paramA
    have h1 : Real.log ((ambientDimension β n : ℝ) / (spikeSparsity α β n : ℝ) ^ 2) ≤
        Real.log ((n : ℝ) ^ β) := by
      apply Real.log_le_log (by positivity)
      have hk1' : (1 : ℝ) ≤ (spikeSparsity α β n : ℝ) := by exact_mod_cast hk1
      exact (div_le_self (Nat.cast_nonneg _) (by nlinarith)).trans (Nat.floor_le (rpow_nonneg hn0.le β))
    rwa [Real.log_rpow hn0] at h1
  -- Show `(λ / p)^4 ≤ (M^3)^4 = (n λ^2 / (k^2 A^3))^3`
  have hpow4 : ((signalStrength γ n : ℝ) / (ambientDimension β n : ℝ)) ^ 4 ≤
      ((paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n)) ^ 3) ^ 4 := by
    have hM4 : (paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n)) ^ 4 =
        (n : ℝ) * (signalStrength γ n : ℝ) ^ 2 /
          ((spikeSparsity α β n : ℝ) ^ 2 * (paramA (ambientDimension β n) (spikeSparsity α β n)) ^ 3) := by
      unfold paramM
      rw [← rpow_natCast, ← rpow_mul (by positivity)]
      norm_num
    rw [← pow_mul, mul_comm 3 4, pow_mul, hM4]
    set lam := (signalStrength γ n : ℝ)
    set p := (ambientDimension β n : ℝ)
    set k := (spikeSparsity α β n : ℝ)
    set A := paramA (ambientDimension β n) (spikeSparsity α β n)
    -- `lam^4 / p^4 ≤ n^3 lam^6 / (k^6 A^9) ↔ k^6 A^9 ≤ p^4 n^3 lam^2`
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hkey : k ^ 3 * A ^ (9 / 2 : ℝ) ≤ p ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ) * lam := by
      have hk3 : k ^ 3 ≤ 8 * (n : ℝ) ^ (3 * α * β) := by
        calc k ^ 3 ≤ (2 * (n : ℝ) ^ (α * β)) ^ 3 := pow_le_pow_left₀ hk0.le hk_hi 3
          _ = 8 * ((n : ℝ) ^ (α * β)) ^ 3 := by ring
          _ = 8 * (n : ℝ) ^ (3 * α * β) := by
              rw [← rpow_natCast ((n : ℝ) ^ (α * β)) 3, ← rpow_mul hn0.le]
              congr 2; push_cast; ring
      have hp2_lo : (1 / 4 : ℝ) * (n : ℝ) ^ (2 * β) ≤ p ^ 2 := by
        calc (1 / 4 : ℝ) * (n : ℝ) ^ (2 * β)
            = ((1 / 2 : ℝ) * (n : ℝ) ^ β) ^ 2 := by
              rw [mul_pow, ← rpow_natCast ((n : ℝ) ^ β) 2, ← rpow_mul hn0.le]
              have h2b : β * ((2 : ℕ) : ℝ) = 2 * β := by push_cast; ring
              rw [h2b]; norm_num
          _ ≤ p ^ 2 := pow_le_pow_left₀ (by positivity) hp_lo 2
      have hA92 : A ^ (9 / 2 : ℝ) ≤ β ^ (9 / 2 : ℝ) * (Real.log n) ^ (9 / 2 : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        calc A ^ (9 / 2 : ℝ) ≤ (β * Real.log n) ^ (9 / 2 : ℝ) :=
              rpow_le_rpow hA_pos.le hA_le (by norm_num)
          _ = β ^ (9 / 2 : ℝ) * (Real.log n) ^ (9 / 2 : ℝ) := mul_rpow hβ.le hlog_nn
      calc k ^ 3 * A ^ (9 / 2 : ℝ)
          ≤ (8 * (n : ℝ) ^ (3 * α * β)) * (β ^ (9 / 2 : ℝ) * (Real.log n) ^ (9 / 2 : ℝ)) :=
            mul_le_mul hk3 hA92 (by positivity) (by positivity)
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (3 * α * β) *
              ((Real.log n) ^ (9 / 2 : ℝ) * (32 * β ^ (9 / 2 : ℝ))) := by ring
        _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (3 * α * β) *
              (n : ℝ) ^ ((3 / 2 - γ) + (2 - 3 * α) * β) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (2 * β) * (n : ℝ) ^ (3 / 2 : ℝ) * lam := by
            change _ = (1 / 4 : ℝ) * (n : ℝ) ^ (2 * β) * (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-γ)
            rw [mul_assoc (1 / 4 : ℝ), ← rpow_add hn0, mul_assoc (1 / 4 : ℝ),
              mul_assoc (1 / 4 : ℝ), ← rpow_add hn0, ← rpow_add hn0]
            congr 2; ring
        _ ≤ p ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ) * lam := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp2_lo (by positivity)) hlam.le
    have hsq := pow_le_pow_left₀ (by positivity) hkey 2
    have hA9 : (A ^ (9 / 2 : ℝ)) ^ 2 = A ^ 9 := by
      rw [← rpow_natCast, ← rpow_mul hA_pos.le]; norm_num
    have hn3 : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
      rw [← rpow_natCast, ← rpow_mul hn0.le]; norm_num
    simp only [mul_pow, ← pow_mul, hA9, hn3] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ lam ^ 4)
    calc lam ^ 4 * (k ^ 2 * A ^ 3) ^ 3
        = k ^ (3 * 2) * A ^ 9 * lam ^ 4 := by ring
      _ ≤ p ^ (2 * 2) * (n : ℝ) ^ 3 * lam ^ 2 * lam ^ 4 := hmul
      _ = ((n : ℝ) * lam ^ 2) ^ 3 * p ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
    (pow_nonneg (paramM_pos (by omega) hk1 hkp hlam).le 3) hpow4

/-- Corollary 1(3): In the rectangular hard phase (`0 < α < 1/2`, `αβ < 1`, `1/2 - αβ < γ < (1 - αβ)/2`),
for any `q = o(p/λ)` and `D = o(M⁻¹)`, we have `D ≤ n` eventually and
`(1/2) √(q λ / p) + C D M → 0` for every constant `C ≥ 0`. -/
theorem corollary1_tv_bound_tendsto_zero {α β γ C : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2) (hβ : 0 < β) (hαβ : α * β < 1)
    (hγ_lo : 1 / 2 - α * β < γ) (hγ_hi : γ < (1 - α * β) / 2)
    (q D : ℕ → ℕ)
    (hq : (fun n : ℕ => (q n : ℝ)) =o[atTop]
      (fun n : ℕ => (ambientDimension β n : ℝ) / (signalStrength γ n : ℝ)))
    (hD : (fun n : ℕ => (D n : ℝ)) =o[atTop]
      (fun n : ℕ => (paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n))⁻¹)) :
    (∀ᶠ n : ℕ in atTop, D n ≤ n) ∧
    Tendsto (fun n : ℕ =>
      (1 / 2 : ℝ) * Real.sqrt ((q n : ℝ) * (signalStrength γ n : ℝ) / (ambientDimension β n : ℝ)) +
        C * (D n : ℝ) * paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ =>
      (q n : ℝ) * (signalStrength γ n : ℝ) / (ambientDimension β n : ℝ)) atTop (𝓝 0) := by
    have ht := hq.tendsto_div_nhds_zero
    refine ht.congr' ?_
    filter_upwards [rectangular_dims_eventually hα0 hα hβ] with n ⟨hn2, hp2, _, _⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hp0 : (0 : ℝ) < ambientDimension β n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2)
    have hlam : 0 < (signalStrength γ n : ℝ) := rpow_pos_of_pos hn0 _
    field_simp [hp0.ne', hlam.ne']
  have h2 : Tendsto (fun n : ℕ =>
      (D n : ℝ) * paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n))
      atTop (𝓝 0) := by
    have ht := hD.tendsto_div_nhds_zero
    refine ht.congr' ?_
    filter_upwards [rectangular_dims_eventually hα0 hα hβ] with n ⟨hn2, _, hk1, hkp⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hlam : 0 < (signalStrength γ n : ℝ) := rpow_pos_of_pos hn0 _
    have hM0 : 0 < paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n) :=
      paramM_pos (by omega) hk1 hkp hlam
    rw [div_inv_eq_mul]
  have htv : Tendsto (fun n : ℕ =>
      (1 / 2 : ℝ) * Real.sqrt ((q n : ℝ) * (signalStrength γ n : ℝ) / (ambientDimension β n : ℝ)) +
        C * (D n : ℝ) * paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n))
      atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ =>
        (1 / 2 : ℝ) * Real.sqrt ((q n : ℝ) * (signalStrength γ n : ℝ) / (ambientDimension β n : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul (1 / 2 : ℝ)
    have hb : Tendsto (fun n : ℕ =>
        C * ((D n : ℝ) * paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n)))
        atTop (𝓝 0) := by
      simpa using h2.const_mul C
    simpa [mul_assoc] using ha.add hb
  refine ⟨?_, htv⟩
  -- Prove `D n ≤ n` eventually from `D = o(M⁻¹)` and `M⁻¹ = o(n)` (since `(αβ + γ - 1/2)/2 < 1/4 < 1`)
  have hM_inv_le_n : ∀ᶠ n : ℕ in atTop,
      (paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n))⁻¹ ≤ (n : ℝ) := by
    have ⟨_, _, hm_ratio, _, _⟩ := corollary1_asymptotics hα0 hα hβ hγ_lo
    have hsmall : ∀ᶠ n : ℕ in atTop,
        2 * (n : ℝ) ^ (2 * α * β + 2 * γ - 1) * (β * Real.log n) ^ 3 ≤ (n : ℝ) ^ 4 := by
      -- Since `2αβ + 2γ - 1 < αβ < 1 < 4`, `4 - (2αβ + 2γ - 1) > 3 > 0`
      have hgap : 0 < 4 - (2 * α * β + 2 * γ - 1) := by linarith
      have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (4 - (2 * α * β + 2 * γ - 1)) / 6 by positivity)).bound
        (by norm_num : (0 : ℝ) < 1)
      have hconst : ∀ᶠ n : ℕ in atTop, 2 * β ^ 3 ≤ (n : ℝ) ^ ((4 - (2 * α * β + 2 * γ - 1)) / 2) :=
        ((tendsto_rpow_atTop (by positivity : 0 < (4 - (2 * α * β + 2 * γ - 1)) / 2)).comp
          tendsto_natCast_atTop_atTop).eventually_ge_atTop _
      filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, hconst, eventually_ge_atTop (2 : ℕ)]
        with n hlogn hc hn2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg hlog_nn, Real.norm_eq_abs,
        abs_of_nonneg (rpow_nonneg hn0.le _)] at hlogn
      calc 2 * (n : ℝ) ^ (2 * α * β + 2 * γ - 1) * (β * Real.log n) ^ 3
          = (2 * β ^ 3) * (n : ℝ) ^ (2 * α * β + 2 * γ - 1) * (Real.log n) ^ 3 := by ring
        _ ≤ (n : ℝ) ^ ((4 - (2 * α * β + 2 * γ - 1)) / 2) *
              (n : ℝ) ^ (2 * α * β + 2 * γ - 1) *
              ((n : ℝ) ^ ((4 - (2 * α * β + 2 * γ - 1)) / 6)) ^ 3 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hc (rpow_nonneg hn0.le _))
              (pow_le_pow_left₀ hlog_nn hlogn 3) (by positivity) (by positivity)
        _ = (n : ℝ) ^ (4 : ℝ) := by
            rw [← rpow_natCast ((n : ℝ) ^ _) 3, ← rpow_mul hn0.le, ← rpow_add hn0, ← rpow_add hn0]
            congr 1; push_cast; ring
        _ = (n : ℝ) ^ 4 := rpow_natCast _ 4
    have hm_le : ∀ᶠ n : ℕ in atTop,
        paramSmallM n (spikeSparsity α β n) (signalStrength γ n) ≤
          2 * (n : ℝ) ^ (2 * α * β + 2 * γ - 1) := by
      filter_upwards [hm_ratio.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)),
        eventually_ge_atTop (1 : ℕ)] with n hn h1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le h1)
      rwa [div_le_iff₀ (rpow_pos_of_pos hn0 _)] at hn
    filter_upwards [rectangular_dims_eventually hα0 hα hβ, hm_le, hsmall] with n ⟨hn2, _, hk1, hkp⟩ hm' hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hlam : 0 < (signalStrength γ n : ℝ) := rpow_pos_of_pos hn0 _
    have hA_le : paramA (ambientDimension β n) (spikeSparsity α β n) ≤ β * Real.log n := by
      unfold paramA
      have h1 : Real.log ((ambientDimension β n : ℝ) / (spikeSparsity α β n : ℝ) ^ 2) ≤
          Real.log ((n : ℝ) ^ β) := by
        apply Real.log_le_log (by positivity)
        have hk1' : (1 : ℝ) ≤ (spikeSparsity α β n : ℝ) := by exact_mod_cast hk1
        exact (div_le_self (Nat.cast_nonneg _) (by nlinarith)).trans (Nat.floor_le (rpow_nonneg hn0.le β))
      rwa [Real.log_rpow hn0] at h1
    have hA_pos := paramA_pos hk1 hkp
    have hMeq := paramM_eq_inv_quarter (n := n) (by omega) hk1 hkp hlam
    rw [hMeq, ← rpow_neg (by unfold paramSmallM; positivity), neg_neg]
    have hbase : paramSmallM n (spikeSparsity α β n) (signalStrength γ n) *
        (paramA (ambientDimension β n) (spikeSparsity α β n)) ^ 3 ≤ (n : ℝ) ^ 4 := by
      calc _ ≤ (2 * (n : ℝ) ^ (2 * α * β + 2 * γ - 1)) * (β * Real.log n) ^ 3 :=
            mul_le_mul hm' (pow_le_pow_left₀ hA_pos.le hA_le 3) (by positivity) (by positivity)
        _ ≤ (n : ℝ) ^ 4 := hs
    calc (paramSmallM n (spikeSparsity α β n) (signalStrength γ n) *
          (paramA (ambientDimension β n) (spikeSparsity α β n)) ^ 3) ^ (1 / 4 : ℝ)
        ≤ ((n : ℝ) ^ 4) ^ (1 / 4 : ℝ) := rpow_le_rpow (by unfold paramSmallM; positivity) hbase (by norm_num)
      _ = (n : ℝ) := by rw [← rpow_natCast, ← rpow_mul hn0.le]; norm_num
  filter_upwards [hD.bound (by norm_num : (0 : ℝ) < 1), hM_inv_le_n,
    rectangular_dims_eventually hα0 hα hβ] with n hDn hMn ⟨hn2, _, hk1, hkp⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
  have hlam : 0 < (signalStrength γ n : ℝ) := rpow_pos_of_pos hn0 _
  have hM0 : 0 < paramM n (ambientDimension β n) (spikeSparsity α β n) (signalStrength γ n) :=
    paramM_pos (by omega) hk1 hkp hlam
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hM0.le)] at hDn
  exact_mod_cast (hDn.trans hMn)

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
