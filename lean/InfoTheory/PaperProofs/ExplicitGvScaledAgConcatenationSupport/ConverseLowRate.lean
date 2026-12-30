import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseTowerAssembly
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateScales
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.EntropyScale
import Lean.Util.CollectAxioms

/-!
# Theorem 4(a): Low-Rate Averaged-Chernoff Threshold (`1 < D < 3`)

Instantiates `agTower_converse_three_region` in the low-rate regime `p > 2`,
`1 < D = p(1 - A/c) < 3`, discharging `hcoll_mid` via Proposition 1 (`prop1_collision_tail`),
Chebyshev's lower bound on `Bin(m, p₁(s'))`, and `binTailGe_le_pow` on `Bin(m, p₂(s'))`.
-/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

noncomputable section

/-- Elementary bounds on `collP1 s` and `collP2 s` for `s ∈ (0, 1)`. -/
lemma collP1_collP2_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    s / 4 ≤ collP1 s ∧ collP1 s ≤ s ∧ collP2 s ≤ s ^ 2 := by
  obtain ⟨ht0, ht1, _, _, _, _, _⟩ := prop1_algebraic_ids hs0 hs1
  have hsqrt_le : Real.sqrt (1 - s ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg s))).trans_eq Real.sqrt_one
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
  have ht_ge : s / 2 ≤ collT s := by
    rw [collT]
    exact div_le_div_of_nonneg_left hs0.le (by linarith) (by linarith)
  have ht_le : collT s ≤ s := by
    rw [collT]
    calc s / (1 + Real.sqrt (1 - s ^ 2)) ≤ s / 1 :=
          div_le_div_of_nonneg_left hs0.le zero_lt_one (by linarith)
      _ = s := div_one s
  refine ⟨?_, ?_, ?_⟩
  · rw [collP1]
    calc s / 4 = (s / 2) / 2 := by ring
      _ ≤ collT s / 2 := div_le_div_of_nonneg_right ht_ge (by norm_num)
      _ ≤ collT s / (1 + collT s) := div_le_div_of_nonneg_left ht0.le (by linarith) (by linarith)
  · rw [collP1]
    calc collT s / (1 + collT s) ≤ collT s / 1 :=
          div_le_div_of_nonneg_left ht0.le zero_lt_one (by linarith)
      _ = collT s := div_one _
      _ ≤ s := ht_le
  · rw [collP2]
    calc collT s ^ 2 / (1 + collT s ^ 2) ≤ collT s ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (by nlinarith)
      _ = collT s ^ 2 := div_one _
      _ ≤ s ^ 2 := pow_le_pow_left₀ ht0.le ht_le 2

/-- Elementary lower bound `t / 2 ≤ Real.log (1 + t)` for `0 ≤ t ≤ 1`. -/
lemma half_le_log_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.log (1 + t) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 + t by linarith))
  rw [Real.log_inv] at h
  have h2 : t / (1 + t) = 1 - (1 + t)⁻¹ := by
    field_simp [(show 1 + t ≠ 0 by linarith)]; ring
  have h3 : t / 2 ≤ t / (1 + t) := div_le_div_of_nonneg_left ht0 (by linarith) (by linarith)
  linarith

/-- Helper limit: for any `α > 0`, `x ^ α → 0` as `x → 0⁺`. -/
lemma rpow_tendsto_zero_nhdsGT {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => x ^ α) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ α) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ α)) :=
    ((Real.continuous_rpow_const hα.le).tendsto 0).mono_left nhdsWithin_le_nhds
  rwa [Real.zero_rpow hα.ne'] at h

/-- Helper limit: for any `α > 0`, `x ^ α * log2 (1 / x) → 0` as `x → 0⁺`. -/
lemma rpow_mul_log2_inv_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => x ^ α * log2 (1 / x)) (𝓝[>] 0) (𝓝 0) := by
  have h0 := ((isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp
    tendsto_inv_nhdsGT_zero).div_const (Real.log 2)
  simp only [zero_div] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with x hx
  have hx0 : 0 < x := hx
  simp only [Function.comp_def, log2, one_div]
  rw [Real.inv_rpow hx0.le, div_inv_eq_mul]
  ring

/-- Helper limit: for any `α > 0`, `x ^ (-α) / log2 (1 / x) → ∞` as `x → 0⁺`. -/
lemma rpow_neg_div_log2_inv_tendsto_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => x ^ (-α) / log2 (1 / x)) (𝓝[>] 0) atTop := by
  have h0 := rpow_mul_log2_inv_tendsto_zero hα
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ^ α * log2 (1 / x) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with x hx hx1
    have hx0 : 0 < x := hx
    have hlog : 0 < log2 (1 / x) := by
      rw [log2]
      exact div_pos (Real.log_pos ((one_lt_div hx0).mpr hx1)) (Real.log_pos (by norm_num))
    exact mul_pos (Real.rpow_pos_of_pos hx0 α) hlog
  have hinv : Tendsto (fun x : ℝ => (x ^ α * log2 (1 / x))⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with x hx
  have hx0 : 0 < x := hx
  rw [mul_inv, ← Real.rpow_neg hx0.le, ← div_eq_mul_inv]

set_option maxHeartbeats 1600000 in
/-- **Theorem 4(a) (Low-Rate Averaged-Chernoff Threshold `1 < D < 3`).**
    In the low-rate setting with `p > 2` and `1 < D = p(1 - A/c) < 3`, for every sufficiently
    small `x > 0`, every compatible `AbstractAGTower F`, and all sufficiently large tower
    levels `i`, every one-point AG code `C` at level `i` and every injective binary linear
    inner map `G` satisfy `chernoffSum iso G C δ s' ≥ 2^(x^4 * N / 2) > 1` for all
    `s' ∈ [0, 1)`. -/
theorem theorem4a_lowRate_converse_tower
    {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (hD1 : 1 < p * (1 - Real.sqrt (2 / Real.log 2) / c))
    (hD3 : p * (1 - Real.sqrt (2 / Real.log 2) / c) < 3) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
        ∃ b : ℝ, 0 < b ∧ b < 1 / 2 ∧
          let δ := (1 - b) / 2
          RGV δ = x ^ 2 + x ^ 4 ∧
          ∀ᶠ i in atTop,
            let n := tower.n i
            let K := ⌊u * (n : ℝ)⌋₊
            ∀ (C : AbstractAGCode F n K (tower.g i)) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
              Function.Injective (innerEncode G) →
              ∀ s' : ℝ, 0 ≤ s' → s' < 1 →
                (2 : ℝ) ^ (x ^ 4 * ((n : ℝ) * (m : ℝ)) / 2) ≤ chernoffSum iso G C δ s' ∧
                1 < chernoffSum iso G C δ s' := by
  let l := Real.log 2
  let a := Real.sqrt (2 * l)
  let A := Real.sqrt (2 / l)
  let D := p * (1 - A / c)
  let C_tilt := Real.sqrt (16 * l / 3)
  let εD := min ((D - 1) / 4) ((3 - D) / 4)
  let L : ℕ := ⌈p⌉₊ + 1
  have hl : 0 < l := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA_eq : A = a / l := by
    rw [eq_div_iff hl.ne']
    dsimp only [A, a]
    have h1 : Real.sqrt (2 / l) * l = Real.sqrt (2 / l) * Real.sqrt (l ^ 2) := by
      rw [Real.sqrt_sq hl.le]
    rw [h1, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hl.ne']
  have hC_tilt : 0 < C_tilt := Real.sqrt_pos.mpr (by positivity)
  have hεD : 0 < εD := lt_min (by linarith) (by linarith)
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hD_lo : 1 + εD < D - εD := by
    have : εD ≤ (D - 1) / 4 := min_le_left _ _
    linarith
  have hD_hi : D + εD < 3 - εD := by
    have : εD ≤ (3 - D) / 4 := min_le_right _ _
    linarith
  have hD_lt_p : D < p := by
    have hpos : 0 < p * (A / c) := mul_pos hp0 (div_pos hA hc)
    change p * (1 - A / c) < p
    nlinarith only [hpos]
  have hL_gt_p : p < (L : ℝ) := by
    have : p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
    dsimp only [L]; push_cast; linarith
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  -- Key eventual properties as `x → 0⁺`
  -- 1. `log2(1/x) → ∞`
  have hlog_top : Tendsto (fun x : ℝ => log2 (1 / x)) (𝓝[>] 0) atTop := by
    have h := (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const hl
    simpa only [Function.comp_def, log2, one_div] using h
  -- 2. `m * x / log2(1/x) → p / c`
  have hm_norm : Tendsto (fun x : ℝ =>
      (lowRateLength c x (lowRateDimension p x) : ℝ) * x / log2 (1 / x)) (𝓝[>] 0) (𝓝 (p / c)) := by
    have h := (lowRateDimension_div_log_tendsto hp0).div (lowRateInnerRate_div_tendsto hp0 hc) hc.ne'
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      hlog_top.eventually_gt_atTop 0,
      (lowRateDimension_tendsto_atTop hp0).eventually_gt_atTop 0] with x hx hlog hk
    have hx0 : 0 < x := hx
    have hkR : (0 : ℝ) < (lowRateDimension p x : ℝ) := by exact_mod_cast hk
    have hmR : (0 : ℝ) < (lowRateLength c x (lowRateDimension p x) : ℝ) :=
      (div_pos hkR (mul_pos hc hx0)).trans_le (Nat.le_ceil _)
    change ((lowRateDimension p x : ℝ) / log2 (1 / x)) /
        (((lowRateDimension p x : ℝ) / (lowRateLength c x (lowRateDimension p x) : ℝ)) / x) =
      (lowRateLength c x (lowRateDimension p x) : ℝ) * x / log2 (1 / x)
    field_simp [hkR.ne', hmR.ne', hx0.ne', hlog.ne']
  -- 3. Collect all small-`x` conditions into one `∀ᶠ x in 𝓝[>] 0` filter, then extract `x₀ > 0`
  have hα_L : 0 < 1 - (D + εD) / (L : ℝ) := by
    have hεD_lt1 : εD < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hL_ge_p1 : p + 1 ≤ (L : ℝ) := by
      have : p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
      dsimp only [L]; push_cast; linarith
    have hDL : D + εD < (L : ℝ) := by linarith
    have : (D + εD) / (L : ℝ) < 1 := (div_lt_one (by positivity)).mpr hDL
    linarith
  have hα_3 : 0 < 3 - (D + εD) := by linarith
  have hα_1 : 0 < D - εD - 1 := by linarith
  have hBconst : 0 ≤ (2 * l + (32 / 9 : ℝ) * l ^ 2) / a := by positivity
  let B_cub := (2 * l + (32 / 9 : ℝ) * l ^ 2) / a
  have hscale_ev : ∀ᶠ x : ℝ in 𝓝[>] 0,
      0 < x ∧ x < 1 / 4 ∧
      Real.log 2 * (x ^ 2 + x ^ 4) < 1 / 8 ∧
      2 ≤ lowRateDimension p x ∧
      (Real.sqrt ((2 : ℝ) ^ lowRateDimension p x) - 1)⁻¹ <
        min (1 / (4 * c)) ((D - 1) / (8 * c * (p + 2))) * x ∧
      (p / (2 * c)) * log2 (1 / x) ≤ (lowRateLength c x (lowRateDimension p x) : ℝ) * x ∧
      (lowRateLength c x (lowRateDimension p x) : ℝ) * x ≤ (2 * p / c) * log2 (1 / x) ∧
      -- `s_lo` and `s_hi` bounds around `a * x`
      (B_cub * x ^ 2 + C_tilt * x) ≤ a / 4 ∧
      a * x + B_cub * x ^ 3 + C_tilt * x ^ 2 < 1 / 2 ∧
      -- `(1 + s')^m / Q` bracket `x^(D + εD) ≤ (1 + s')^m / Q ≤ x^(D - εD)`
      |((lowRateLength c x (lowRateDimension p x) : ℝ) * x / log2 (1 / x)) *
          ((a + B_cub * x ^ 2 + C_tilt * x) / l) - (p * A / c)| < εD / 4 ∧
      |((lowRateLength c x (lowRateDimension p x) : ℝ) * x / log2 (1 / x)) *
          ((a - B_cub * x ^ 2 - C_tilt * x) / l -
            (a + B_cub * x ^ 2 + C_tilt * x) ^ 2 * x / l) - (p * A / c)| < εD / 4 ∧
      2 / log2 (1 / x) < εD / 4 ∧
      -- `qbar` and contraction bounds
      x ^ (D - εD) < x / (2 * c) ∧
      2 * c * Real.exp 1 * x ^ (D - εD - 1) ≤ x ^ ((D - 1) / 2) ∧
      -- Chebyshev & `binTailGe_le_pow` bounds
      (L : ℝ) ≤ (lowRateLength c x (lowRateDimension p x) : ℝ) / 2 ∧
      max (2 * (L : ℝ)) 32 ≤ (lowRateLength c x (lowRateDimension p x) : ℝ) * (a * x / 8) ∧
      (Real.exp 1 * (2 * p / c) * (2 * a) ^ 2) * (x * log2 (1 / x)) ≤
        ((1 / 4 : ℝ) ^ (1 / (L : ℝ))) * x ^ ((D + εD) / (L : ℝ)) ∧
      -- Final collision exponent `log2(1 + (1/2) x^(D+εD)) / m ≥ 2 x^4`
      (1 / 2 : ℝ) * x ^ (D + εD) ≤ 1 ∧
      2 * x ^ 4 ≤ ((1 / 2 : ℝ) * x ^ (D + εD) / (2 * l)) / ((2 * p / c) * log2 (1 / x) / x) ∧
      -- `x^4 / 2 < x^2`
      x ^ 4 / 2 < x ^ 2 := by
    have hε_g : 0 < min (1 / (4 * c)) ((D - 1) / (8 * c * (p + 2))) :=
      lt_min (by positivity) (by positivity)
    have hx_zero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    -- Limits for the two bracket expressions
    have hlim_hi : Tendsto (fun x : ℝ =>
        ((lowRateLength c x (lowRateDimension p x) : ℝ) * x / log2 (1 / x)) *
          ((a + B_cub * x ^ 2 + C_tilt * x) / l)) (𝓝[>] 0) (𝓝 (p * A / c)) := by
      have h2 : Tendsto (fun x : ℝ => (a + B_cub * x ^ 2 + C_tilt * x) / l) (𝓝[>] 0) (𝓝 (a / l)) := by
        have hsq : Tendsto (fun x : ℝ => B_cub * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using (hx_zero.pow 2).const_mul B_cub
        have hlin : Tendsto (fun x : ℝ => C_tilt * x) (𝓝[>] 0) (𝓝 0) := by
          simpa using hx_zero.const_mul C_tilt
        simpa using ((tendsto_const_nhds.add hsq).add hlin).div_const l
      have hmul := hm_norm.mul h2
      rwa [show p / c * (a / l) = p * A / c by rw [hA_eq]; ring] at hmul
    have hlim_lo : Tendsto (fun x : ℝ =>
        ((lowRateLength c x (lowRateDimension p x) : ℝ) * x / log2 (1 / x)) *
          ((a - B_cub * x ^ 2 - C_tilt * x) / l -
            (a + B_cub * x ^ 2 + C_tilt * x) ^ 2 * x / l)) (𝓝[>] 0) (𝓝 (p * A / c)) := by
      have hsq : Tendsto (fun x : ℝ => B_cub * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hx_zero.pow 2).const_mul B_cub
      have hlin : Tendsto (fun x : ℝ => C_tilt * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using hx_zero.const_mul C_tilt
      have h1 : Tendsto (fun x : ℝ => (a - B_cub * x ^ 2 - C_tilt * x) / l) (𝓝[>] 0) (𝓝 (a / l)) := by
        simpa using ((tendsto_const_nhds.sub hsq).sub hlin).div_const l
      have h2 : Tendsto (fun x : ℝ => (a + B_cub * x ^ 2 + C_tilt * x) ^ 2 * x / l) (𝓝[>] 0) (𝓝 0) := by
        have hbase : Tendsto (fun x : ℝ => a + B_cub * x ^ 2 + C_tilt * x) (𝓝[>] 0) (𝓝 a) := by
          simpa using (tendsto_const_nhds.add hsq).add hlin
        simpa using ((hbase.pow 2).mul hx_zero).div_const l
      have hmul := hm_norm.mul (h1.sub h2)
      simp only [sub_zero] at hmul
      rwa [show p / c * (a / l) = p * A / c by rw [hA_eq]; ring] at hmul
    -- Limits for power ratios
    have hpow1 : Tendsto (fun x : ℝ => x ^ (D - εD - 1)) (𝓝[>] 0) (𝓝 0) :=
      rpow_tendsto_zero_nhdsGT hα_1
    have hpow_cont : Tendsto (fun x : ℝ => x ^ (D - εD - 1 - (D - 1) / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hexp : 0 < D - εD - 1 - (D - 1) / 2 := by
        have : εD ≤ (D - 1) / 4 := min_le_left _ _
        linarith
      exact rpow_tendsto_zero_nhdsGT hexp
    have hpow_L := rpow_mul_log2_inv_tendsto_zero hα_L
    have hpow_3 := rpow_neg_div_log2_inv_tendsto_atTop hα_3
    have hinv_log : Tendsto (fun x : ℝ => 2 / log2 (1 / x)) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hlog_top)
      simp only [mul_zero] at h
      exact h.congr fun x => by simp only [Function.comp_def, div_eq_mul_inv]
    have hB_lim : Tendsto (fun x : ℝ => B_cub * x ^ 2 + C_tilt * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hx_zero.pow 2).const_mul B_cub).add (hx_zero.const_mul C_tilt)
    have hB3_lim : Tendsto (fun x : ℝ => a * x + B_cub * x ^ 3 + C_tilt * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hx_zero.const_mul a).add ((hx_zero.pow 3).const_mul B_cub)).add
        ((hx_zero.pow 2).const_mul C_tilt)
    have hpowD_lim : Tendsto (fun x : ℝ => x ^ (D + εD)) (𝓝[>] 0) (𝓝 0) :=
      rpow_tendsto_zero_nhdsGT (by linarith)
    filter_upwards [
      self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)).filter_mono nhdsWithin_le_nhds,
      (lowRateDimension_tendsto_atTop hp0).eventually_ge_atTop 2,
      (tendsto_order.1 (lowRate_genusRatio_div_tendsto_zero hp)).2 _ hε_g,
      (tendsto_order.1 hm_norm).1 (p / (2 * c)) (by
        have : p / (2 * c) < p / c := div_lt_div_of_pos_left hp0 hc (by linarith)
        exact this),
      (tendsto_order.1 hm_norm).2 (2 * p / c) (by
        have : p / c < 2 * p / c := div_lt_div_of_pos_right (by linarith) hc
        exact this),
      (tendsto_order.1 hB_lim).2 (a / 4) (by positivity),
      (tendsto_order.1 hB3_lim).2 (1 / 2) (by norm_num),
      (Metric.tendsto_nhds.mp hlim_hi) (εD / 4) (by positivity),
      (Metric.tendsto_nhds.mp hlim_lo) (εD / 4) (by positivity),
      (tendsto_order.1 hinv_log).2 (εD / 4) (by positivity),
      (tendsto_order.1 hpow1).2 (1 / (2 * c)) (by positivity),
      (tendsto_order.1 hpow_cont).2 (1 / (2 * c * Real.exp 1)) (by positivity),
      hlog_top.eventually_ge_atTop (max (4 * c * (L : ℝ) / p) (16 * c * max (2 * (L : ℝ)) 32 / (p * a))),
      (tendsto_order.1 hpow_L).2 (((1 / 4 : ℝ) ^ (1 / (L : ℝ))) / (Real.exp 1 * (2 * p / c) * (2 * a) ^ 2)) (by positivity),
      (tendsto_order.1 hpowD_lim).2 2 (by norm_num),
      hpow_3.eventually_ge_atTop (2 * (2 * l) * (2 * p / c) * 2)
    ] with x hx0_mem hxhalf hk2 hγ_ev hm_lo hm_hi hB_ev hB3_ev hhi_ev hlo_ev hinv_ev
        hpow1_ev hpow_cont_ev hlog_big hpowL_ev hpowD_ev hpow3_ev
    have hx0 : 0 < x := hx0_mem
    have hlog_pos : 0 < log2 (1 / x) := by
      rw [log2]
      exact div_pos (Real.log_pos ((one_lt_div hx0).mpr (by linarith))) hl
    have hm_lo' : (p / (2 * c)) * log2 (1 / x) ≤
        (lowRateLength c x (lowRateDimension p x) : ℝ) * x :=
      ((lt_div_iff₀ hlog_pos).mp hm_lo).le
    have hm_hi' : (lowRateLength c x (lowRateDimension p x) : ℝ) * x ≤
        (2 * p / c) * log2 (1 / x) :=
      ((div_lt_iff₀ hlog_pos).mp hm_hi).le
    refine ⟨hx0, hxhalf, ?_, hk2, ?_, hm_lo', hm_hi', hB_ev.le, hB3_ev, ?_, ?_, hinv_ev,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hx2 : x ^ 2 < 1 / 16 := by nlinarith only [hx0, hxhalf]
      have hx4 : x ^ 4 < 1 / 16 := by nlinarith only [hx2, sq_nonneg x]
      have hl1 : l ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      nlinarith only [hx2, hx4, hl, hl1]
    · exact (div_lt_iff₀ hx0).mp hγ_ev
    · simpa only [Real.dist_eq] using hhi_ev
    · simpa only [Real.dist_eq] using hlo_ev
    · have hmul := mul_lt_mul_of_pos_right hpow1_ev hx0
      have hrpow : x ^ (D - εD - 1) * x = x ^ (D - εD) := by
        rw [← Real.rpow_add_one hx0.ne']; congr 1; ring
      rw [hrpow] at hmul
      linarith only [hmul, show 1 / (2 * c) * x = x / (2 * c) by ring]
    · have h1 : 2 * c * Real.exp 1 * x ^ (D - εD - 1 - (D - 1) / 2) ≤ 1 := by
        have hlt := (lt_div_iff₀ (show 0 < 2 * c * Real.exp 1 by positivity)).mp hpow_cont_ev
        linarith only [hlt]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le ((D - 1) / 2))
      rw [one_mul, mul_assoc, ← Real.rpow_add hx0] at hmul
      simpa only [sub_add_cancel] using hmul
    · have hlog1 : 4 * c * (L : ℝ) / p ≤ log2 (1 / x) := le_trans (le_max_left _ _) hlog_big
      have h2 : 2 * (L : ℝ) ≤ (lowRateLength c x (lowRateDimension p x) : ℝ) * x := by
        calc 2 * (L : ℝ) = (p / (2 * c)) * (4 * c * (L : ℝ) / p) := by field_simp [hp0.ne', hc.ne']; ring
          _ ≤ (p / (2 * c)) * log2 (1 / x) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
          _ ≤ _ := hm_lo'
      have h3 : (lowRateLength c x (lowRateDimension p x) : ℝ) * x ≤
          (lowRateLength c x (lowRateDimension p x) : ℝ) / 2 := by
        have : (0 : ℝ) ≤ (lowRateLength c x (lowRateDimension p x) : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    · have hlog2 : 16 * c * max (2 * (L : ℝ)) 32 / (p * a) ≤ log2 (1 / x) :=
        le_trans (le_max_right _ _) hlog_big
      calc max (2 * (L : ℝ)) 32
          = (p / (2 * c)) * (16 * c * max (2 * (L : ℝ)) 32 / (p * a)) * (a / 8) := by
              field_simp [hp0.ne', hc.ne', ha.ne']; ring
        _ ≤ (p / (2 * c)) * log2 (1 / x) * (a / 8) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2 (by positivity)) (by positivity)
        _ ≤ ((lowRateLength c x (lowRateDimension p x) : ℝ) * x) * (a / 8) :=
              mul_le_mul_of_nonneg_right hm_lo' (by positivity)
        _ = (lowRateLength c x (lowRateDimension p x) : ℝ) * (a * x / 8) := by ring
    · have hmul := (lt_div_iff₀ (show 0 < Real.exp 1 * (2 * p / c) * (2 * a) ^ 2 by positivity)).mp hpowL_ev
      have hmul2 := mul_le_mul_of_nonneg_right hmul.le (Real.rpow_nonneg hx0.le ((D + εD) / (L : ℝ)))
      have hrpow : x ^ (1 - (D + εD) / (L : ℝ)) * log2 (1 / x) * x ^ ((D + εD) / (L : ℝ)) =
          x * log2 (1 / x) := by
        calc x ^ (1 - (D + εD) / (L : ℝ)) * log2 (1 / x) * x ^ ((D + εD) / (L : ℝ))
            = (x ^ (1 - (D + εD) / (L : ℝ)) * x ^ ((D + εD) / (L : ℝ))) * log2 (1 / x) := by ring
          _ = x ^ (1 - (D + εD) / (L : ℝ) + (D + εD) / (L : ℝ)) * log2 (1 / x) := by
              rw [← Real.rpow_add hx0]
          _ = x * log2 (1 / x) := by rw [sub_add_cancel, Real.rpow_one]
      calc (Real.exp 1 * (2 * p / c) * (2 * a) ^ 2) * (x * log2 (1 / x))
          = (x ^ (1 - (D + εD) / (L : ℝ)) * log2 (1 / x) *
              (Real.exp 1 * (2 * p / c) * (2 * a) ^ 2)) * x ^ ((D + εD) / (L : ℝ)) := by
              rw [← hrpow]; ring
        _ ≤ (1 / 4 : ℝ) ^ (1 / (L : ℝ)) * x ^ ((D + εD) / (L : ℝ)) := hmul2
    · linarith
    · have hmul := mul_le_mul_of_nonneg_right hpow3_ev (pow_nonneg hx0.le 4)
      have hrpow : x ^ (-(3 - (D + εD))) / log2 (1 / x) * x ^ 4 =
          x ^ (D + εD) * x / log2 (1 / x) := by
        have h1 : x ^ (-(3 - (D + εD))) * x ^ (4 : ℝ) = x ^ (D + εD + 1) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        have h2 : x ^ (D + εD + 1) = x ^ (D + εD) * x := Real.rpow_add_one hx0.ne' (D + εD)
        rw [div_mul_eq_mul_div, ← Real.rpow_natCast x 4]
        norm_num at h1 ⊢
        rw [h1, h2]
      rw [hrpow] at hmul
      have hdiv : 2 * x ^ 4 ≤ (x ^ (D + εD) * x / log2 (1 / x)) / ((2 * l) * (2 * p / c) * 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc 2 * x ^ 4
          ≤ (x ^ (D + εD) * x / log2 (1 / x)) / ((2 * l) * (2 * p / c) * 2) := hdiv
        _ = (1 / 2 * x ^ (D + εD) / (2 * l)) / (2 * p / c * log2 (1 / x) / x) := by
            field_simp [hx0.ne', hlog_pos.ne', hl.ne', hp0.ne', hc.ne']
    · have hx2 : x ^ 2 < 1 / 4 := by nlinarith only [hx0, hxhalf]
      have hx4 : x ^ 4 ≤ x ^ 2 / 4 := by nlinarith only [hx2, sq_nonneg x]
      linarith only [hx4, sq_pos_of_pos hx0]
  -- Extract `x₀ > 0` from `∀ᶠ x in 𝓝[>] 0`
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hscale_ev
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hscale_ev
  refine ⟨r₀ / 2, by positivity, ?_⟩
  intro x hx0 hx_le k m u F _ _ _ iso tower
  have hprop := hr₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; linarith) hx0
  obtain ⟨_, hxhalf, hx24_lt1, hk2, hγ_ev, hm_lo, hm_hi, hB_ev, hB3_ev,
    hhi_ev, hlo_ev, hinv_ev, hpow1_ev, hpow_cont_ev, hLm_half, hcheb_big,
    hpowL_ev, hpowD_le1, hcoll_final, hx4_lt⟩ := hprop
  have hx1 : x < 1 := by linarith
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hmR_pos : (0 : ℝ) < (m : ℝ) := (div_pos hkR (mul_pos hc hx0)).trans_le (Nat.le_ceil _)
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hmR_pos)
  have hlog_pos : 0 < log2 (1 / x) := by
    rw [log2]; exact div_pos (Real.log_pos ((one_lt_div hx0).mpr hx1)) hl
  -- Existence of `b ∈ (0, 1/2)` with `RGV δ = x^2 + x^4`
  obtain ⟨b, hb0, hb_half, hb_def⟩ := exists_balanceDeficit_parameter hx0 hx24_lt1
  have hRGV : RGV ((1 - b) / 2) = x ^ 2 + x ^ 4 :=
    lowRate_RGV_of_balanceDeficit hb0.le hb_half.le hb_def
  let δ := (1 - b) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith only [hb_half]
  have hδ1 : δ < 1 / 2 := by dsimp [δ]; linarith only [hb0]
  have hb_eq : 1 - 2 * δ = b := by dsimp [δ]; ring
  refine ⟨b, hb0, hb_half, hRGV, ?_⟩
  -- Cubic scale on `b`: `|b - a * x| ≤ B_cub * x^3`
  have hcub := balanceDeficit_cubic_scale hx0 hx1.le hb0.le hb_half.le hb_def
  let s_lo := b - C_tilt * x ^ 2
  let s_hi := b + C_tilt * x ^ 2
  have hslo_ge : 3 * a * x / 4 ≤ s_lo := by
    have h1 : a * x - B_cub * x ^ 3 ≤ b := by linarith only [(abs_le.mp hcub).1]
    have h2 : B_cub * x ^ 3 + C_tilt * x ^ 2 = (B_cub * x ^ 2 + C_tilt * x) * x := by ring
    have h3 : (B_cub * x ^ 2 + C_tilt * x) * x ≤ (a / 4) * x :=
      mul_le_mul_of_nonneg_right hB_ev hx0.le
    dsimp only [s_lo]; linarith only [h1, h2, h3]
  have hslo0 : 0 < s_lo := by linarith only [hslo_ge, mul_pos ha hx0]
  have hslo_lt : s_lo < 1 - 2 * δ := by
    rw [hb_eq]; dsimp only [s_lo]; linarith only [mul_pos hC_tilt (sq_pos_of_pos hx0)]
  have hshi_gt : 1 - 2 * δ < s_hi := by
    rw [hb_eq]; dsimp only [s_hi]; linarith only [mul_pos hC_tilt (sq_pos_of_pos hx0)]
  have hshi_le : s_hi ≤ a * x + B_cub * x ^ 3 + C_tilt * x ^ 2 := by
    dsimp only [s_hi]; linarith only [(abs_le.mp hcub).2]
  have hshi_half : s_hi < 1 / 2 := lt_of_le_of_lt hshi_le hB3_ev
  have hshi1 : s_hi < 1 := by linarith only [hshi_half]
  have hshi_2ax : s_hi ≤ 2 * a * x := by
    have h2 : B_cub * x ^ 3 + C_tilt * x ^ 2 = (B_cub * x ^ 2 + C_tilt * x) * x := by ring
    have h3 : (B_cub * x ^ 2 + C_tilt * x) * x ≤ (a / 4) * x :=
      mul_le_mul_of_nonneg_right hB_ev hx0.le
    linarith only [hshi_le, h2, h3, mul_pos ha hx0]
  -- Card of `F` equals `2^k`
  let Q := (2 : ℝ) ^ k
  have hQeq : (Fintype.card F : ℝ) = Q := by
    have hCard : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    dsimp only [Q]
    exact_mod_cast hCard
  have hQ0 : 0 < Q := by dsimp [Q]; positivity
  -- Bounds on `u` and `γ`
  have hu_ge : x / c ≤ u := (lowRateOuterRate_bounds hc hx0 hk0).1
  have hu0 : 0 < u := lt_of_lt_of_le (div_pos hx0 hc) hu_ge
  have hu1 : u < 1 := by
    have hu_le : u ≤ x / c + x ^ 2 / (k : ℝ) := (lowRateOuterRate_bounds hc hx0 hk0).2.le
    have h1 : x / c ≤ 1 / 4 := by
      have hAc : A < c := by
        have hpos : 0 < 1 - A / c := by
          have : 0 < p * (1 - A / c) := by linarith only [hD1]
          exact pos_of_mul_pos_right this hp0.le
        exact (div_lt_one hc).mp (by linarith only [hpos])
      have hA1 : 1 < A := by
        dsimp only [A]
        rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div hl]
        have hl1 : l ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith only [this]
        linarith only [hl1]
      have hc1 : 1 < c := lt_trans hA1 hAc
      exact div_le_of_le_mul₀ hc.le (by norm_num) (by nlinarith only [hxhalf, hc1])
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have h2 : x ^ 2 / (k : ℝ) ≤ (1 / 4) ^ 2 / 2 := by
      have hx2 : x ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith only [hx0, hxhalf]
      calc x ^ 2 / (k : ℝ) ≤ (1 / 4) ^ 2 / (k : ℝ) := div_le_div_of_nonneg_right hx2 hkR.le
        _ ≤ (1 / 4) ^ 2 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk_ge2
    linarith only [hu_le, h1, h2]
  let γ := (Real.sqrt Q - 1)⁻¹
  have hγ_half : γ < u / 2 := by
    have h1 : γ < (1 / (4 * c)) * x := lt_of_lt_of_le hγ_ev (mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le)
    linarith [show (1 / (4 * c)) * x = (x / c) / 4 by ring]
  -- Two-sided power bracket for `(1 + s')^m / Q` on `[s_lo, s_hi]`
  have hQU_bracket : ∀ s' : ℝ, s_lo ≤ s' → s' ≤ s_hi →
      x ^ (D + εD) ≤ (1 + s') ^ m / Q ∧ (1 + s') ^ m / Q ≤ x ^ (D - εD) := by
    intro s' hs'lo hs'hi
    have hs'0 : 0 < s' := lt_of_lt_of_le hslo0 hs'lo
    have hlogQ_lo : p * log2 (1 / x) ≤ (k : ℝ) := by
      have h1 := (lowRateAlphabet_bounds hp0 hx0 hx1).1
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos hx0 (-p)) h1
      rw [Real.log_rpow hx0, Real.log_pow] at h2
      have h3 : -p * Real.log x / l ≤ (k : ℝ) := (div_le_iff₀ hl).mpr (by linarith only [h2])
      have hEq : p * log2 (1 / x) = -p * Real.log x / l := by
        rw [log2, one_div, Real.log_inv]; dsimp only [l]; ring
      linarith only [h3, hEq]
    have hlogQ_hi : (k : ℝ) ≤ p * log2 (1 / x) + 2 := by
      have h1 := (lowRateAlphabet_bounds hp0 hx0 hx1).2.le
      have h2 := Real.log_le_log hQ0 h1
      rw [Real.log_pow, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 (-p)).ne',
        Real.log_rpow hx0] at h2
      have hlog4 : Real.log 4 = 2 * l := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; dsimp only [l]
      rw [hlog4] at h2
      have h3 : (k : ℝ) ≤ 2 + (-p * Real.log x) / l := by
        have h4 : ((k : ℝ) - 2) * l ≤ -p * Real.log x := by dsimp only [l] at h2 ⊢; linarith only [h2]
        have h5 : (k : ℝ) - 2 ≤ (-p * Real.log x) / l := (le_div_iff₀ hl).mpr h4
        linarith only [h5]
      have hEq : p * log2 (1 / x) = (-p * Real.log x) / l := by
        rw [log2, one_div, Real.log_inv]; dsimp only [l]; ring
      linarith only [h3, hEq]
    have hlog2_Q : log2 Q = (k : ℝ) := by
      dsimp only [Q]; rw [log2, Real.log_pow, mul_div_cancel_right₀ _ hl.ne']
    have hlog2_ratio : log2 ((1 + s') ^ m / Q) = (m : ℝ) * log2 (1 + s') - (k : ℝ) := by
      rw [log2, Real.log_div (pow_ne_zero m (by linarith)) hQ0.ne', Real.log_pow, sub_div,
        mul_div_assoc]
      change (m : ℝ) * log2 (1 + s') - log2 Q = _
      rw [hlog2_Q]
    have hlog2_rpow : ∀ α : ℝ, log2 (x ^ α) = -α * log2 (1 / x) := by
      intro α
      rw [log2, Real.log_rpow hx0, log2, one_div, Real.log_inv]
      ring
    -- Upper bound: `log(1 + s') ≤ s' ≤ (a + B_cub x^2 + C_tilt x) * x`
    have hlog1s_hi : log2 (1 + s') ≤ (a + B_cub * x ^ 2 + C_tilt * x) * x / l := by
      rw [log2]
      apply div_le_div_of_nonneg_right _ hl.le
      calc Real.log (1 + s') ≤ s' := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + s' by linarith)]
        _ ≤ s_hi := hs'hi
        _ ≤ a * x + B_cub * x ^ 3 + C_tilt * x ^ 2 := hshi_le
        _ = (a + B_cub * x ^ 2 + C_tilt * x) * x := by ring
    -- Lower bound: `log(1 + s') ≥ s' - s'^2` (for `s' ∈ (0, 1/2)`)
    have hlog1s_lo : ((a - B_cub * x ^ 2 - C_tilt * x) / l -
        (a + B_cub * x ^ 2 + C_tilt * x) ^ 2 * x / l) * x ≤ log2 (1 + s') := by
      have hs'1 : s' < 1 / 2 := lt_of_le_of_lt hs'hi hshi_half
      have hlog_sub : s' - s' ^ 2 ≤ Real.log (1 + s') := by
        have h1s : 0 < 1 + s' := by linarith only [hs'0]
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1s)
        rw [Real.log_inv] at h
        have h2 : s' - s' ^ 2 ≤ 1 - (1 + s')⁻¹ := by
          have heq : 1 - (1 + s')⁻¹ = s' / (1 + s') := by field_simp [h1s.ne']; ring
          rw [heq, le_div_iff₀ h1s]
          nlinarith only [pow_nonneg hs'0.le 3, sq_nonneg s', hs'0]
        linarith only [h, h2]
      have hs'_lo_bound : (a - B_cub * x ^ 2 - C_tilt * x) * x ≤ s' := by
        have h1 : a * x - B_cub * x ^ 3 ≤ b := by linarith only [(abs_le.mp hcub).1]
        have h2 : a * x - B_cub * x ^ 3 - C_tilt * x ^ 2 ≤ s_lo := by dsimp [s_lo]; linarith only [h1]
        linarith only [h2, hs'lo, show (a - B_cub * x ^ 2 - C_tilt * x) * x = a * x - B_cub * x ^ 3 - C_tilt * x ^ 2 by ring]
      have hs'_hi_bound : s' ≤ (a + B_cub * x ^ 2 + C_tilt * x) * x := by
        linarith only [hs'hi, hshi_le, show (a + B_cub * x ^ 2 + C_tilt * x) * x = a * x + B_cub * x ^ 3 + C_tilt * x ^ 2 by ring]
      have hs'_sq : s' ^ 2 ≤ ((a + B_cub * x ^ 2 + C_tilt * x) * x) ^ 2 :=
        pow_le_pow_left₀ hs'0.le hs'_hi_bound 2
      rw [log2]
      apply (le_div_iff₀ hl).mpr
      have hring : ((a - B_cub * x ^ 2 - C_tilt * x) / l -
          (a + B_cub * x ^ 2 + C_tilt * x) ^ 2 * x / l) * x * l =
          (a - B_cub * x ^ 2 - C_tilt * x) * x - ((a + B_cub * x ^ 2 + C_tilt * x) * x) ^ 2 := by
        field_simp [hl.ne']
      linarith only [hlog_sub, hs'_lo_bound, hs'_sq, hring]
    -- Convert log2 inequalities back to `(1 + s')^m / Q`
    have hfrom_log2 : ∀ u₁ u₂ : ℝ, 0 < u₁ → 0 < u₂ → log2 u₁ ≤ log2 u₂ → u₁ ≤ u₂ := by
      intro u₁ u₂ hu₁ hu₂ hle
      rw [log2, log2] at hle
      exact (Real.log_le_log_iff hu₁ hu₂).mp ((div_le_div_iff_of_pos_right hl).mp hle)
    constructor
    · apply hfrom_log2 _ _ (Real.rpow_pos_of_pos hx0 _) (div_pos (pow_pos (by linarith only [hs'0]) m) hQ0)
      rw [hlog2_rpow, hlog2_ratio]
      have h1 : ((m : ℝ) * x / log2 (1 / x)) *
          ((a - B_cub * x ^ 2 - C_tilt * x) / l - (a + B_cub * x ^ 2 + C_tilt * x) ^ 2 * x / l) *
          log2 (1 / x) ≤ (m : ℝ) * log2 (1 + s') := by
        have heq : ((m : ℝ) * x / log2 (1 / x)) *
            ((a - B_cub * x ^ 2 - C_tilt * x) / l - (a + B_cub * x ^ 2 + C_tilt * x) ^ 2 * x / l) *
            log2 (1 / x) =
            (m : ℝ) * (((a - B_cub * x ^ 2 - C_tilt * x) / l -
              (a + B_cub * x ^ 2 + C_tilt * x) ^ 2 * x / l) * x) := by
          field_simp [hlog_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left hlog1s_lo hmR_pos.le
      have h2 : p * A / c - εD / 4 ≤ ((m : ℝ) * x / log2 (1 / x)) *
          ((a - B_cub * x ^ 2 - C_tilt * x) / l - (a + B_cub * x ^ 2 + C_tilt * x) ^ 2 * x / l) :=
        by linarith only [(abs_lt.mp hlo_ev).1]
      have h2' := mul_le_mul_of_nonneg_right h2 hlog_pos.le
      have h3 : 2 ≤ (εD / 4) * log2 (1 / x) := ((div_lt_iff₀ hlog_pos).mp hinv_ev).le
      have hD_eq : -(D + εD) * log2 (1 / x) = (p * A / c - εD / 4) * log2 (1 / x) -
          (p * log2 (1 / x) + (3 * εD / 4) * log2 (1 / x)) := by dsimp only [D]; ring
      have hε_pos_mul : 0 < εD * log2 (1 / x) := mul_pos hεD hlog_pos
      linarith only [h1, h2', h3, hlogQ_hi, hD_eq, hε_pos_mul]
    · apply hfrom_log2 _ _ (div_pos (pow_pos (by linarith only [hs'0]) m) hQ0) (Real.rpow_pos_of_pos hx0 _)
      rw [hlog2_rpow, hlog2_ratio]
      have h1 : (m : ℝ) * log2 (1 + s') ≤ ((m : ℝ) * x / log2 (1 / x)) *
          ((a + B_cub * x ^ 2 + C_tilt * x) / l) * log2 (1 / x) := by
        have heq : ((m : ℝ) * x / log2 (1 / x)) * ((a + B_cub * x ^ 2 + C_tilt * x) / l) *
            log2 (1 / x) = (m : ℝ) * ((a + B_cub * x ^ 2 + C_tilt * x) * x / l) := by
          field_simp [hlog_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left hlog1s_hi hmR_pos.le
      have h2 : ((m : ℝ) * x / log2 (1 / x)) * ((a + B_cub * x ^ 2 + C_tilt * x) / l) ≤
          p * A / c + εD / 4 := by linarith only [(abs_lt.mp hhi_ev).2]
      have h2' := mul_le_mul_of_nonneg_right h2 hlog_pos.le
      have hD_eq : -(D - εD) * log2 (1 / x) = (p * A / c + εD / 4) * log2 (1 / x) -
          p * log2 (1 / x) + (3 * εD / 4) * log2 (1 / x) := by dsimp only [D]; ring
      have hε_pos_mul : 0 < εD * log2 (1 / x) := mul_pos hεD hlog_pos
      linarith only [h1, h2', hlogQ_lo, hD_eq, hε_pos_mul]
  -- Set `qbar = (Q * UParam m s_hi)⁻¹ = (1 + s_hi)^m / Q`
  let qbar := (Q * UParam m s_hi)⁻¹
  have hqbar_eq : qbar = (1 + s_hi) ^ m / Q := by
    dsimp only [qbar, UParam]; field_simp [hQ0.ne']
  have hqbar0 : 0 < qbar := by rw [hqbar_eq]; positivity
  have hqbar_hi : qbar ≤ x ^ (D - εD) := by
    rw [hqbar_eq]; exact (hQU_bracket s_hi (hslo_lt.le.trans hshi_gt.le) le_rfl).2
  have hx2c_eq : x / (2 * c) = (x / c) / 2 := by ring
  have hqbar_lt : qbar < u / 2 :=
    lt_of_le_of_lt hqbar_hi (lt_of_lt_of_le hpow1_ev (by linarith only [hu_ge, hx2c_eq]))
  -- Contraction `Q^γ * (e * qbar / (u - γ))^(u - γ) < 1`
  have hcontract : Q ^ γ * (Real.exp 1 * qbar / (u - γ)) ^ (u - γ) < 1 := by
    have huγ : x / (2 * c) ≤ u - γ := by linarith only [hu_ge, hγ_half, hx2c_eq]
    have huγ_pos : 0 < u - γ := lt_of_lt_of_le (by positivity) huγ
    have hratio : Real.exp 1 * qbar / (u - γ) ≤ x ^ ((D - 1) / 2) := by
      calc Real.exp 1 * qbar / (u - γ)
          ≤ Real.exp 1 * x ^ (D - εD) / (x / (2 * c)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqbar_hi (Real.exp_pos _).le)
              (by positivity) huγ
        _ = 2 * c * Real.exp 1 * (x ^ (D - εD) / x) := by
            field_simp [hx0.ne', hc.ne']
        _ = 2 * c * Real.exp 1 * x ^ (D - εD - 1) := by
            rw [← Real.rpow_sub_one hx0.ne']
        _ ≤ x ^ ((D - 1) / 2) := hpow_cont_ev
    have hbase_pos : 0 < Real.exp 1 * qbar / (u - γ) := by positivity
    have h1 : Q ^ γ * (Real.exp 1 * qbar / (u - γ)) ^ (u - γ) ≤
        Q ^ γ * (x ^ ((D - 1) / 2)) ^ (u - γ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase_pos.le hratio huγ_pos.le)
        (Real.rpow_nonneg hQ0.le _)
    refine h1.trans_lt ?_
    have hQγ_pos : 0 < Q ^ γ := Real.rpow_pos_of_pos hQ0 _
    have hxpow_pos : 0 < (x ^ ((D - 1) / 2)) ^ (u - γ) :=
      Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx0 _) _
    apply (Real.log_lt_log_iff (mul_pos hQγ_pos hxpow_pos) zero_lt_one).mp
    rw [Real.log_mul hQγ_pos.ne' hxpow_pos.ne', Real.log_rpow hQ0,
      Real.log_rpow (Real.rpow_pos_of_pos hx0 _), Real.log_rpow hx0, Real.log_one]
    have hlogQ_up : Real.log Q ≤ (p + 2) * (-Real.log x) :=
      lowRateAlphabet_log_upper hp0 hx0 (by linarith only [hxhalf])
    have hγ0 : 0 ≤ γ := by
      have hQ4 : (4 : ℝ) ≤ Q := by
        simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk2)
      exact inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith)))
    have hγ_gap : γ * (p + 2) < ((D - 1) / 2) * (u - γ) := by
      have h1 : γ < ((D - 1) / (8 * c * (p + 2))) * x :=
        lt_of_lt_of_le hγ_ev (mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le)
      have h2 : γ * (p + 2) < ((D - 1) / (8 * c)) * x := by
        calc γ * (p + 2) < (((D - 1) / (8 * c * (p + 2))) * x) * (p + 2) :=
              mul_lt_mul_of_pos_right h1 (by positivity)
          _ = ((D - 1) / (8 * c)) * x := by field_simp [(show p + 2 ≠ 0 by positivity), hc.ne']
      have h3 : ((D - 1) / (8 * c)) * x ≤ ((D - 1) / 2) * (x / (2 * c)) := by
        have : (D - 1) / 2 * (x / (2 * c)) = (D - 1) / (4 * c) * x := by ring
        rw [this]
        have : (D - 1) / (8 * c) ≤ (D - 1) / (4 * c) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right this hx0.le
      exact h2.trans_le (h3.trans (mul_le_mul_of_nonneg_left huγ (by linarith)))
    have hlogx_neg : Real.log x < 0 := Real.log_neg hx0 hx1
    calc γ * Real.log Q + (u - γ) * (((D - 1) / 2) * Real.log x)
        ≤ γ * ((p + 2) * (-Real.log x)) + (u - γ) * (((D - 1) / 2) * Real.log x) :=
          add_le_add (mul_le_mul_of_nonneg_left hlogQ_up hγ0) le_rfl
      _ = (((D - 1) / 2) * (u - γ) - γ * (p + 2)) * Real.log x := by ring
      _ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hγ_gap) hlogx_neg
  -- Rate identities
  have hBopt : Bdelta δ (1 - 2 * δ) = -(x ^ 2 + x ^ 4) := by
    rw [Bdelta_at_opt hδ0 hδ1, hRGV]
  have hku : (k : ℝ) / (m : ℝ) * u = x ^ 2 := by
    dsimp only [u]; field_simp [hkR.ne', hmR_pos.ne']
  have hrate : -(x ^ 4) ≤ (k : ℝ) / (m : ℝ) * u + Bdelta δ (1 - 2 * δ) := by
    rw [hku, hBopt]; linarith
  have hzero_rate : x ^ 4 / 2 < (k : ℝ) / (m : ℝ) * u := by rw [hku]; exact hx4_lt
  -- Curvature bounds `hB_left` and `hB_hi`
  have hB_quad : ∀ s' : ℝ, 0 < s' → s' < 1 → C_tilt * x ^ 2 ≤ |s' - (1 - 2 * δ)| →
      2 * x ^ 4 ≤ Bdelta δ s' - Bdelta δ (1 - 2 * δ) := by
    intro s' hs'0 hs'1 hdist
    have h1 := Bdelta_sub_opt_ge hδ0 hδ1 hs'0.le hs'1
    have h1b2 : 3 / 4 ≤ 1 - (1 - 2 * δ) ^ 2 := by rw [hb_eq]; nlinarith only [hb0, hb_half]
    have hsq : (C_tilt * x ^ 2) ^ 2 ≤ (s' - (1 - 2 * δ)) ^ 2 := by
      rw [← sq_abs (s' - (1 - 2 * δ))]
      exact pow_le_pow_left₀ (by positivity) hdist 2
    have hCsq : C_tilt ^ 2 = 16 * l / 3 := Real.sq_sqrt (by positivity)
    have h2 : (3 / 4 : ℝ) / (2 * l) * (C_tilt * x ^ 2) ^ 2 = 2 * x ^ 4 := by
      rw [mul_pow, hCsq]; field_simp [hl.ne']; ring
    have h3 : (3 / 4 : ℝ) / (2 * l) ≤ (1 - (1 - 2 * δ) ^ 2) / (2 * l) :=
      div_le_div_of_nonneg_right h1b2 (by positivity)
    calc 2 * x ^ 4
        = (3 / 4 : ℝ) / (2 * l) * (C_tilt * x ^ 2) ^ 2 := h2.symm
      _ ≤ (1 - (1 - 2 * δ) ^ 2) / (2 * l) * (C_tilt * x ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ ≤ (1 - (1 - 2 * δ) ^ 2) / (2 * l) * (s' - (1 - 2 * δ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (div_nonneg (by linarith only [h1b2]) (by positivity))
      _ ≤ Bdelta δ s' - Bdelta δ (1 - 2 * δ) := h1
  have hB_left : ∀ s' : ℝ, 0 < s' → s' ≤ s_lo → 2 * x ^ 4 ≤ Bdelta δ s' - Bdelta δ (1 - 2 * δ) := by
    intro s' hs'0 hs'lo
    apply hB_quad s' hs'0 (lt_trans (lt_of_le_of_lt hs'lo hslo_lt) (by linarith only [hb_eq, hb_half]))
    rw [hb_eq, abs_of_nonpos (by dsimp [s_lo] at hs'lo; linarith only [hs'lo, mul_pos hC_tilt (sq_pos_of_pos hx0)])]
    dsimp [s_lo] at hs'lo; linarith only [hs'lo]
  have hB_hi : 2 * x ^ 4 ≤ Bdelta δ s_hi - Bdelta δ (1 - 2 * δ) := by
    apply hB_quad s_hi (lt_trans hslo0 (lt_trans hslo_lt hshi_gt)) hshi1
    rw [hb_eq, abs_of_nonneg (by dsimp [s_hi]; linarith only [mul_pos hC_tilt (sq_pos_of_pos hx0)])]
    dsimp [s_hi]; linarith only []
  -- Collision bound `hcoll_mid` via Proposition 1 (`prop1_collision_tail`)
  have hcoll_mid : ∀ (G : Matrix (Fin k) (Fin m) (ZMod 2)),
      Function.Injective (innerEncode G) →
      ∀ s' : ℝ, s_lo ≤ s' → s' ≤ s_hi → 2 * x ^ 4 ≤ log2 (1 + EsVal G s') / (m : ℝ) := by
    intro G _ s' hs'lo hs'hi
    have hs'0 : 0 < s' := lt_of_lt_of_le hslo0 hs'lo
    have hs'1 : s' < 1 := lt_of_le_of_lt hs'hi hshi1
    have hLm : L ≤ m := by
      have : (L : ℝ) ≤ (m : ℝ) := by linarith only [hLm_half, hmR_pos]
      exact_mod_cast this
    have hprop1 := prop1_collision_tail G hs'0 hs'1 hLm
    obtain ⟨hp1_ge, hp1_le, hp2_le⟩ := collP1_collP2_bounds hs'0 hs'1
    obtain ⟨_, _, _, _, hp2_pos, hp2_lt_p1, hp1_lt_half⟩ := prop1_algebraic_ids hs'0 hs'1
    have hp1_pos : 0 < collP1 s' := lt_trans hp2_pos hp2_lt_p1
    have hp1_lt1 : collP1 s' < 1 := by linarith only [hp1_lt_half]
    have hp2_lt1 : collP2 s' < 1 := by linarith only [hp2_lt_p1, hp1_lt_half]
    -- 1. Chebyshev lower bound: `binTailGe m (collP1 s') L ≥ 7/8`
    have hmp1_ge : max (2 * (L : ℝ)) 32 ≤ (m : ℝ) * collP1 s' := by
      have h1 : a * x / 8 ≤ collP1 s' := by linarith only [hslo_ge, hs'lo, hp1_ge, mul_pos ha hx0]
      exact hcheb_big.trans (mul_le_mul_of_nonneg_left h1 hmR_pos.le)
    have hmp1_2L : 2 * (L : ℝ) ≤ (m : ℝ) * collP1 s' := le_trans (le_max_left _ _) hmp1_ge
    have hmp1_32 : 32 ≤ (m : ℝ) * collP1 s' := le_trans (le_max_right _ _) hmp1_ge
    have hcheb := binTailGe_chebyshev_lower hp1_pos.le hp1_lt1.le hLm (by linarith only [hmp1_2L, hL_pos, show (0 : ℝ) < (L : ℝ) by positivity])
    have htail1 : (7 / 8 : ℝ) ≤ binTailGe m (collP1 s') L := by
      have hdiff : (m : ℝ) * collP1 s' / 2 ≤ (m : ℝ) * collP1 s' - (L : ℝ) := by linarith only [hmp1_2L]
      have hmp1_pos : 0 < (m : ℝ) * collP1 s' := mul_pos hmR_pos hp1_pos
      have hsq : ((m : ℝ) * collP1 s' / 2) ^ 2 ≤ ((m : ℝ) * collP1 s' - (L : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hmp1_pos]) hdiff 2
      have hvar_le : (m : ℝ) * collP1 s' * (1 - collP1 s') ≤ (m : ℝ) * collP1 s' := by
        nlinarith only [hmp1_pos, hp1_pos]
      have hfrac : (m : ℝ) * collP1 s' * (1 - collP1 s') / ((m : ℝ) * collP1 s' - (L : ℝ)) ^ 2 ≤ 1 / 8 := by
        calc (m : ℝ) * collP1 s' * (1 - collP1 s') / ((m : ℝ) * collP1 s' - (L : ℝ)) ^ 2
            ≤ (m : ℝ) * collP1 s' / ((m : ℝ) * collP1 s' / 2) ^ 2 :=
              div_le_div₀ hmp1_pos.le hvar_le (sq_pos_of_pos (by linarith only [hmp1_pos])) hsq
          _ = 4 / ((m : ℝ) * collP1 s') := by field_simp [hmp1_pos.ne']; ring
          _ ≤ 4 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmp1_32
          _ = 1 / 8 := by norm_num
      linarith only [hcheb, hfrac]
    -- 2. Upper bound on `binTailGe m (collP2 s') L ≤ (1/4) * x^(D + εD)`
    have htail2 : binTailGe m (collP2 s') L ≤ (1 / 4 : ℝ) * x ^ (D + εD) := by
      have hpow := binTailGe_le_pow hL_pos hLm hp2_pos hp2_lt1
      have hbase_le : Real.exp 1 * (m : ℝ) * collP2 s' / (L : ℝ) ≤
          ((1 / 4 : ℝ) ^ (1 / (L : ℝ))) * x ^ ((D + εD) / (L : ℝ)) := by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
        have hs'sq : collP2 s' ≤ (2 * a) ^ 2 * x ^ 2 := by
          have h1 : s' ^ 2 ≤ (2 * a * x) ^ 2 := pow_le_pow_left₀ hs'0.le (hs'hi.trans hshi_2ax) 2
          linarith only [hp2_le, h1, show (2 * a * x) ^ 2 = (2 * a) ^ 2 * x ^ 2 by ring]
        calc Real.exp 1 * (m : ℝ) * collP2 s' / (L : ℝ)
            ≤ Real.exp 1 * (m : ℝ) * collP2 s' := div_le_self (by positivity) hL1
          _ ≤ Real.exp 1 * (m : ℝ) * ((2 * a) ^ 2 * x ^ 2) :=
              mul_le_mul_of_nonneg_left hs'sq (by positivity)
          _ = Real.exp 1 * ((m : ℝ) * x) * (2 * a) ^ 2 * x := by ring
          _ ≤ Real.exp 1 * ((2 * p / c) * log2 (1 / x)) * (2 * a) ^ 2 * x := by
              have h1 := mul_le_mul_of_nonneg_left hm_hi (Real.exp_pos 1).le
              have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 * a) ^ 2 * x)
              linarith only [h2]
          _ = (Real.exp 1 * (2 * p / c) * (2 * a) ^ 2) * (x * log2 (1 / x)) := by ring
          _ ≤ ((1 / 4 : ℝ) ^ (1 / (L : ℝ))) * x ^ ((D + εD) / (L : ℝ)) := hpowL_ev
      have hpow_le := pow_le_pow_left₀ (by positivity) hbase_le L
      rw [mul_pow, ← Real.rpow_natCast ((1 / 4 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le] at hpow_le
      have hLne : (L : ℝ) ≠ 0 := by positivity
      rw [one_div_mul_cancel hLne, div_mul_cancel₀ _ hLne, Real.rpow_one] at hpow_le
      exact hpow.trans hpow_le
    -- 3. Combine into `EsVal G s' ≥ (1/2) * x^(D + εD)`
    have hE_ge : (1 / 2 : ℝ) * x ^ (D + εD) ≤ EsVal G s' := by
      have hQU_lo := (hQU_bracket s' hs'lo hs'hi).1
      have hsq : (3 / 4 : ℝ) ≤ (binTailGe m (collP1 s') L) ^ 2 := by nlinarith only [htail1]
      have hterm1 : (3 / 4 : ℝ) * x ^ (D + εD) ≤
          (binTailGe m (collP1 s') L) ^ 2 * ((1 + s') ^ m / (2 : ℝ) ^ k) :=
        mul_le_mul hsq hQU_lo (Real.rpow_nonneg hx0.le _) (sq_nonneg _)
      linarith only [hprop1, hterm1, htail2]
    -- 4. Convert to `log2 (1 + EsVal G s') / m ≥ 2 * x^4`
    have hlogE : (1 / 2 : ℝ) * x ^ (D + εD) / (2 * l) ≤ log2 (1 + EsVal G s') := by
      have h1 : (1 / 2 : ℝ) * x ^ (D + εD) / 2 ≤ Real.log (1 + (1 / 2 : ℝ) * x ^ (D + εD)) :=
        half_le_log_one_add (by positivity) hpowD_le1
      have h2 : Real.log (1 + (1 / 2 : ℝ) * x ^ (D + εD)) ≤ Real.log (1 + EsVal G s') :=
        Real.log_le_log (by positivity) (by linarith only [hE_ge])
      rw [log2, ← div_div]
      exact div_le_div_of_nonneg_right (h1.trans h2) hl.le
    have hm_le_div : (m : ℝ) ≤ (2 * p / c) * log2 (1 / x) / x := (le_div_iff₀ hx0).mpr hm_hi
    have hnum_nn : 0 ≤ (1 / 2 : ℝ) * x ^ (D + εD) / (2 * l) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
        (mul_nonneg (by norm_num) hl.le)
    have hdiv : ((1 / 2 : ℝ) * x ^ (D + εD) / (2 * l)) / ((2 * p / c) * log2 (1 / x) / x) ≤
        log2 (1 + EsVal G s') / (m : ℝ) :=
      div_le_div₀ (hnum_nn.trans hlogE) hlogE hmR_pos hm_le_div
    exact hcoll_final.trans hdiv
  -- Invoke `agTower_converse_three_region`
  have hmain := agTower_converse_three_region hm1 iso tower hδ0 hδ1 (by positivity : 0 < x ^ 4)
    hslo0 hslo_lt hshi_gt hshi1 hu0 hu1
    (by simpa only [hQeq] using hγ_half) hqbar0 hqbar_lt
    (by rw [hQeq]) (by simpa only [hQeq] using hcontract) hrate hzero_rate hB_left hB_hi hcoll_mid
  filter_upwards [hmain, tower.n_tendsto.eventually_gt_atTop 0] with i hi hni
  intro n K C G hInj s' hs'0 hs'1
  have hge := hi C G hInj s' hs'0 hs'1
  have hgt1 : 1 < (2 : ℝ) ^ (x ^ 4 * ((n : ℝ) * (m : ℝ)) / 2) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  exact ⟨hge, lt_of_lt_of_le hgt1 hge⟩

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``collP1_collP2_bounds, ``half_le_log_one_add,
      ``rpow_mul_log2_inv_tendsto_zero, ``rpow_neg_div_log2_inv_tendsto_atTop,
      ``theorem4a_lowRate_converse_tower] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
