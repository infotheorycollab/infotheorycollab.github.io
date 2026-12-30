import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseAchievability3

/-!
# Theorem 3(1) Part 4: Asymptotic Parameter Selection and `C_async(W) ⊆ C_α(W)`

Completes the proof of Theorem 3(1) (`theorem3_part1`) from `exists_good_shift_code`,
`gv_prefixed_outer_code`, and `FarkasKoi2014Input`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Elementary exponential decay: for any `c > 0` and `K > 0`, `K * x³ * exp(-c * x) < 1`
    for all sufficiently large `x`. -/
lemma poly3_mul_exp_lt_one {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → K * x ^ 3 * Real.exp (-c * x) < 1 := by
  refine ⟨max 1 (25 * K / c ^ 4 + 1), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 25 * K / c ^ 4 + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hcx_nn : 0 ≤ c * x := by positivity
  -- From `Real.sum_le_exp_of_nonneg`: `(c * x)^4 / 24 ≤ Real.exp (c * x)`.
  have hexp_ge : (c * x) ^ 4 / 24 ≤ Real.exp (c * x) := by
    have hsum := Real.sum_le_exp_of_nonneg hcx_nn 5
    have h4 : (c * x) ^ 4 / (Nat.factorial 4 : ℝ) ≤ ∑ i ∈ Finset.range 5, (c * x) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (c * x) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num))
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac] at h4
    exact le_trans h4 hsum
  have hcx_pos : 0 < (c * x) ^ 4 / 24 := by positivity
  have hexp_le : Real.exp (-c * x) ≤ 24 / (c * x) ^ 4 := by
    rw [show -c * x = -(c * x) by ring, Real.exp_neg]
    calc (Real.exp (c * x))⁻¹ ≤ ((c * x) ^ 4 / 24)⁻¹ := inv_anti₀ hcx_pos hexp_ge
      _ = 24 / (c * x) ^ 4 := by rw [inv_div]
  have hmul : K * x ^ 3 * Real.exp (-c * x) ≤ 24 * K / (c ^ 4 * x) := by
    calc K * x ^ 3 * Real.exp (-c * x) ≤ K * x ^ 3 * (24 / (c * x) ^ 4) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 24 * K / (c ^ 4 * x) := by
          have hx0 : x ≠ 0 := by linarith
          have hc0 : c ≠ 0 := hc.ne'
          rw [mul_pow]; field_simp
  have hlt : 24 * K / (c ^ 4 * x) < 1 := by
    rw [div_lt_one (by positivity)]
    have : 25 * K < c ^ 4 * x := by
      have h1 : 25 * K / c ^ 4 < x := by linarith
      have h2 := (div_lt_iff₀ (show (0 : ℝ) < c ^ 4 by positivity)).mp h1
      linarith
    linarith
  exact lt_of_le_of_lt hmul hlt

/-- Elementary log₂ growth bound: for any `a > 0`, `log₂(2 * x + 1) ≤ a * x` for all sufficiently large `x`. -/
lemma log2_linear_le {a : ℝ} (ha : 0 < a) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → log2 (2 * x + 1) ≤ a * x := by
  -- Use `Real.log y ≤ y - 1` applied to `y = (2 * x + 1) / K` or simply `2 * x + 1 ≤ 2^(a * x)` via `exp`:
  -- `log2(2x+1) = ln(2x+1) / ln 2`, and `ln(t) ≤ t / K + ln K - 1` for any `K > 0`!
  let K : ℝ := 4 / (a * Real.log 2)
  have hK : 0 < K := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  refine ⟨max 1 ((2 / a) * (1 / K + Real.log K / Real.log 2) + 2), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 / a) * (1 / K + Real.log K / Real.log 2) + 2 ≤ x := le_trans (le_max_right _ _) hx
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (2 * x + 1) ≤ (2 * x + 1) / K + Real.log K := by
    have h1 : Real.log ((2 * x + 1) / K) ≤ (2 * x + 1) / K - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hK.ne'] at h1
    linarith
  have hdiv : log2 (2 * x + 1) ≤ (2 * x + 1) / (K * Real.log 2) + Real.log K / Real.log 2 := by
    unfold log2
    calc Real.log (2 * x + 1) / Real.log 2
        ≤ ((2 * x + 1) / K + Real.log K) / Real.log 2 := div_le_div_of_nonneg_right hlog hln2.le
      _ = (2 * x + 1) / (K * Real.log 2) + Real.log K / Real.log 2 := by
          rw [add_div, div_div]
  have hKmul : K * Real.log 2 = 4 / a := by
    dsimp only [K]; field_simp
  rw [hKmul] at hdiv
  have hsimp : (2 * x + 1) / (4 / a) = (a / 2) * x + a / 4 := by field_simp; ring
  rw [hsimp] at hdiv
  -- Need `(a / 2) * x + a / 4 + Real.log K / Real.log 2 ≤ a * x`, i.e., `a / 4 + log K / ln 2 ≤ (a / 2) * x`.
  have hbound : a / 4 + Real.log K / Real.log 2 ≤ (a / 2) * x := by
    have h1 : 1 / K + Real.log K / Real.log 2 ≤ (a / 2) * (x - 2) := by
      have : (2 / a) * (1 / K + Real.log K / Real.log 2) ≤ x - 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ a / 2 by positivity)
      have hcancel : (a / 2) * (2 / a) = 1 := by field_simp
      linarith [show (a / 2) * ((2 / a) * (1 / K + Real.log K / Real.log 2)) =
        1 / K + Real.log K / Real.log 2 by rw [← mul_assoc, hcancel, one_mul]]
    have hK_nn : 0 ≤ 1 / K := by positivity
    linarith
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 3(1):** For every finite DM-MAC `W` and every `α ∈ [0, 1)`, assuming
    `FarkasKoi2014Input W` and `McDiarmid1989Input`, `C_async(W) ⊆ C_α(W)`. -/
theorem theorem3_part1
    (W : MACChannel X₁ X₂ Y) [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (hfk : FarkasKoi2014Input W) (hmc : McDiarmid1989Input)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    cAsync W ⊆ partAsyncMacCapacityRegion W α := by
  intro ⟨R₁, R₂⟩ hR
  -- First, `(R₁, R₂) ∈ cAsync W` implies `0 ≤ R₁ ∧ 0 ≤ R₂`.
  have hR_nn : 0 ≤ R₁ ∧ 0 ≤ R₂ := by
    simp only [cAsync, Set.mem_iUnion] at hR
    obtain ⟨_, _, h1, h2, _⟩ := hR
    exact ⟨h1, h2⟩
  -- Since `partAsyncMacCapacityRegion W α = closure { p | IsPartAsyncMacAchievable W α p.1 p.2 }`,
  -- it suffices to show that for every `δ > 0`, the slightly reduced point
  -- `(R₁', R₂')` with `R_i' = if R_i = 0 then 0 else max 0 (R_i - δ)` is achievable!
  rw [partAsyncMacCapacityRegion, Metric.mem_closure_iff]
  intro δ hδ
  let δ' := δ / 2
  have hδ' : 0 < δ' := by positivity
  let R₁' : ℝ := if R₁ = 0 then 0 else max 0 (R₁ - δ')
  let R₂' : ℝ := if R₂ = 0 then 0 else max 0 (R₂ - δ')
  refine ⟨(R₁', R₂'), ?_, ?_⟩
  · -- Prove `IsPartAsyncMacAchievable W α R₁' R₂'`!
    have hR₁'_nn : 0 ≤ R₁' := by dsimp only [R₁']; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
    have hR₂'_nn : 0 ≤ R₂' := by dsimp only [R₂']; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
    refine ⟨hR₁'_nn, hR₂'_nn, fun ε hε => ?_⟩
    -- Trivial case: both `R₁' = 0` and `R₂' = 0` → `M₁' = M₂' = 1`, zero error!
    by_cases hboth0 : R₁' = 0 ∧ R₂' = 0
    · refine ⟨2, by omega, fun n hn => ?_⟩
      have hM1 : max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁')⌋₊ = 1 := by simp [hboth0.1]
      have hM2 : max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂')⌋₊ = 1 := by simp [hboth0.2]
      let x₁₀ : X₁ := Classical.arbitrary X₁
      let x₂₀ : X₂ := Classical.arbitrary X₂
      have hM1_pos : 0 < max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁')⌋₊ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hM2_pos : 0 < max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂')⌋₊ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      refine ⟨fun _ _ => x₁₀, fun _ _ => x₂₀, fun _ => (⟨0, hM1_pos⟩, ⟨0, hM2_pos⟩),
        fun d₁ d₂ hd₁ hd₂ => ?_⟩
      unfold asyncMacBlockError
      have hne : ¬ (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁')⌋₊ = 0 ∨ max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂')⌋₊ = 0) := by omega
      rw [if_neg hne]
      have h1 : ∀ (m₁c : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁')⌋₊)), m₁c = ⟨0, hM1_pos⟩ :=
        fun m₁c => Fin.ext (by have := m₁c.isLt; omega)
      have h2 : ∀ (m₂c : Fin (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂')⌋₊)), m₂c = ⟨0, hM2_pos⟩ :=
        fun m₂c => Fin.ext (by have := m₂c.isLt; omega)
      simp [h1, h2, hε.le]
    · -- Non-trivial case: at least one of `R₁', R₂'` is strictly positive!
      have hR₁_nn : 0 ≤ R₁ := hR_nn.1
      have hR₂_nn : 0 ≤ R₂ := hR_nn.2
      have h1α : 0 < 1 - α := by linarith
      -- Choose `ρ, γ, δ_R, m₀, ξ, η` from `(R₁, R₂, δ', α, ε)`
      let ρ : ℝ := min (1 / 16) (min ((1 - α) / 4) (δ' / (16 * (R₁ + R₂ + 2))))
      let γ : ℝ := min (1 / 16) (δ' / (32 * (R₁ + R₂ + 2)))
      have hρ_pos : 0 < ρ := by
        dsimp only [ρ]; apply lt_min (by norm_num) (lt_min (by linarith) (by positivity))
      have hγ_pos : 0 < γ := by
        dsimp only [γ]; apply lt_min (by norm_num) (by positivity)
      have hρ_le16 : ρ ≤ 1 / 16 := min_le_left _ _
      have hρ_leα : ρ ≤ (1 - α) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hρ_rate : ρ * (R₁ + R₂ + 2) ≤ δ' / 16 := by
        have h1 : ρ ≤ δ' / (16 * (R₁ + R₂ + 2)) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ R₁ + R₂ + 2 by linarith)
        have hne : R₁ + R₂ + 2 ≠ 0 := by linarith
        calc ρ * (R₁ + R₂ + 2) ≤ δ' / (16 * (R₁ + R₂ + 2)) * (R₁ + R₂ + 2) := h2
          _ = δ' / 16 := by field_simp
      have hγ_rate : 2 * γ * (R₁ + R₂ + 2) ≤ δ' / 16 := by
        have h1 : γ ≤ δ' / (32 * (R₁ + R₂ + 2)) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (R₁ + R₂ + 2) by linarith)
        have hne : R₁ + R₂ + 2 ≠ 0 := by linarith
        calc 2 * γ * (R₁ + R₂ + 2) = γ * (2 * (R₁ + R₂ + 2)) := by ring
          _ ≤ δ' / (32 * (R₁ + R₂ + 2)) * (2 * (R₁ + R₂ + 2)) := h2
          _ = δ' / 16 := by field_simp; norm_num
      let c_eth : ℝ := min (ρ / 24) (γ / 4)
      have hc_eth : 0 < c_eth := lt_min (by positivity) (by positivity)
      let ξ : ℝ := min (1 / 2) (ε * c_eth / 16)
      let η : ℝ := ε * c_eth / 8
      have hξ_pos : 0 < ξ := lt_min (by norm_num) (by positivity)
      have hη_pos : 0 < η := by positivity
      let δ_R : ℝ := δ' / 16
      have hδ_R : 0 < δ_R := by positivity
      let m₀ : ℕ := Nat.ceil (16 / δ') + 2
      have hm₀ : 1 ≤ m₀ := by omega
      -- Invoke Farkas–Kói (2014) to obtain the short code `(m, L, M₁, M₂, enc₁, enc₂, dec)`!
      obtain ⟨m, L, M₁, M₂, hm_ge, hL, hM₁, hM₂, enc₁, enc₂, dec, hR10, hR20, hR1pos, hR2pos, hfk_err⟩ :=
        hfk.short_async_code R₁ R₂ hR ξ δ_R hξ_pos hδ_R m₀ hm₀
      have hm : 0 < m := by omega
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have h1m : 1 / (m : ℝ) ≤ δ' / 16 := by
        have h1 : 16 / δ' ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (16 / δ') ≤ m by omega))
        rw [div_le_div_iff₀ hm_r (by norm_num)]
        have := (div_le_iff₀ hδ').mp h1
        linarith
      -- Show `log2 M₁ / m ≤ R₁ + 1`? Actually we don't even need an upper bound on `log2 M₁ / m`!
      -- Wait: in GV rate loss `(ρ + 2γ) * (log2 M_i / m)`, if `log2 M_i / m` is HUGE, we STILL have
      -- `(1 - ρ - 2γ) * (log2 M_i / m) ≥ (1 - ρ - 2γ) * (R_i - δ_R) ≥ R_i - δ_R - (ρ + 2γ) * R_i`!!
      -- Because `1 - ρ - 2γ > 0` (since `ρ ≤ 1/16, γ ≤ 1/16` gives `1 - ρ - 2γ ≥ 13/16 > 0`)!
      have h1rg : 0 < 1 - ρ - 2 * γ := by
        have := min_le_left (1 / 16 : ℝ) (δ' / (32 * (R₁ + R₂ + 2)))
        linarith
      -- Get asymptotic thresholds for exponential tails and `log2(2*γ*B + 1)`
      let c₁ : ℝ := η ^ 2 / ((6 * L + 6 : ℝ) ^ 2)
      let c₂ : ℝ := ρ ^ 2 / 600
      have hc₁ : 0 < c₁ := by positivity
      have hc₂ : 0 < c₂ := by positivity
      obtain ⟨T₁, hX₁⟩ := poly3_mul_exp_lt_one hc₁ (show (0 : ℝ) < 2 * (2 * (m : ℝ)) ^ 2 by positivity)
      obtain ⟨T₂, hX₂⟩ := poly3_mul_exp_lt_one hc₂ (show (0 : ℝ) < 2 * (2 * (m : ℝ)) ^ 2 * (2 * (4 / ε) * 2) by positivity)
      obtain ⟨T₃, hX₃⟩ := log2_linear_le (show (0 : ℝ) < δ' / 16 by positivity)
      -- Choose `N` large enough that `B = n / m` exceeds all thresholds!
      let B₀ : ℕ := max (Nat.ceil (max T₁ (max T₂ T₃)) + 10)
        (max (Nat.ceil ((12 * (12 * L + 36 : ℝ) + 12) / ρ) + 10)
          (max (Nat.ceil ((12 * L + 36 : ℝ) / c_eth) + 10)
            (max (Nat.ceil (16 * (R₁ + R₂ + 2) / δ') + 10)
              (max (Nat.ceil (16 / ((1 - α) * ρ)) + 10) (2 * L + 100)))))
      refine ⟨max 2 (B₀ * m + 2 * m), by omega, fun n hn => ?_⟩
      let d := min ⌊α * (n : ℝ)⌋₊ (n - 1)
      let M₁' := max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁')⌋₊
      let M₂' := max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂')⌋₊
      have hd : d < n := Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)
      let B : ℕ := n / m
      have hBm : B * m ≤ n := Nat.div_mul_le_self n m
      have hnBm : n < (B + 1) * m := by
        have := Nat.div_add_mod' n m; have := Nat.mod_lt n hm; rw [add_mul, one_mul]; dsimp only [B]; omega
      have hB_ge : B₀ ≤ B := by
        have : B₀ * m ≤ n := by omega
        exact (Nat.le_div_iff_mul_le hm).mpr this
      have hB_X : Nat.ceil (max T₁ (max T₂ T₃)) ≤ B :=
        le_trans (Nat.le_add_right _ 10) (le_trans (le_max_left _ _) hB_ge)
      have hB_rho : Nat.ceil ((12 * (12 * L + 36 : ℝ) + 12) / ρ) ≤ B :=
        le_trans (Nat.le_add_right _ 10) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hB_ge))
      have hB_eth : Nat.ceil ((12 * L + 36 : ℝ) / c_eth) ≤ B :=
        le_trans (Nat.le_add_right _ 10) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB_ge)))
      have hB_rate : Nat.ceil (16 * (R₁ + R₂ + 2) / δ') ≤ B :=
        le_trans (Nat.le_add_right _ 10) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB_ge))))
      have hB_alpha : Nat.ceil (16 / ((1 - α) * ρ)) ≤ B :=
        le_trans (Nat.le_add_right _ 10) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB_ge)))))
      have hB_L : 2 * L + 100 ≤ B :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB_ge))))
      have hB_pos : 0 < B := by omega
      have hB_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
      have hn_le_2Bm : (n : ℝ) ≤ 2 * (B : ℝ) * (m : ℝ) := by
        have : n < 2 * B * m := by
          have : (B + 1) * m ≤ 2 * B * m := Nat.mul_le_mul_right m (by omega)
          omega
        exact_mod_cast this.le
      let h : ℕ := ⌊ρ * (B : ℝ)⌋₊
      let t_err : ℕ := ⌊γ * (B : ℝ)⌋₊
      have hhB : h ≤ B := by
        have : (h : ℝ) ≤ ρ * (B : ℝ) := Nat.floor_le (by positivity)
        have : (h : ℝ) ≤ (B : ℝ) := le_trans this (by nlinarith)
        exact_mod_cast this
      have hρB_sub : ρ * (B : ℝ) - 1 < (h : ℝ) := Nat.sub_one_lt_floor _
      have hγB_sub : γ * (B : ℝ) - 1 < (t_err : ℝ) := Nat.sub_one_lt_floor _
      have hh_le_ρB : (h : ℝ) ≤ ρ * (B : ℝ) := Nat.floor_le (by positivity)
      have ht_le_γB : (t_err : ℝ) ≤ γ * (B : ℝ) := Nat.floor_le (by positivity)
      -- Check `h ≤ (n - d) / m`
      have hh_nd : h ≤ (n - d) / m := by
        have hd_le_αn : (d : ℝ) ≤ α * (n : ℝ) :=
          le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
        have hnd_ge : (1 - α) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
          rw [Nat.cast_sub hd.le]; linarith
        have hBm_le_n : (B : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBm
        have hhm : ((h + 1 : ℕ) : ℝ) * (m : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
          have h1 : (h : ℝ) + 1 ≤ ρ * (B : ℝ) + 1 := by linarith
          have hB_big : 16 / ((1 - α) * ρ) ≤ (B : ℝ) :=
            le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hB_alpha)
          have h1_le : (1 : ℝ) ≤ (1 - α) * (B : ℝ) / 2 := by
            have h1' : 16 ≤ (B : ℝ) * ((1 - α) * ρ) := (div_le_iff₀ (mul_pos h1α hρ_pos)).mp hB_big
            nlinarith
          have h2 : ρ * (B : ℝ) + 1 ≤ (1 - α) * (B : ℝ) := by nlinarith
          calc ((h + 1 : ℕ) : ℝ) * (m : ℝ) = ((h : ℝ) + 1) * (m : ℝ) := by push_cast; ring
            _ ≤ (1 - α) * (B : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hm_r.le
            _ ≤ (1 - α) * (n : ℝ) := by nlinarith
            _ ≤ ((n - d : ℕ) : ℝ) := hnd_ge
        have hhm_nat : (h + 1) * m ≤ n - d := by exact_mod_cast hhm
        exact le_trans (Nat.le_succ h) ((Nat.le_div_iff_mul_le hm).mpr hhm_nat)
      -- Check `12 * (12 * L + 36) ≤ h`
      have h12L : 12 * (12 * L + 36) ≤ h := by
        have hB_big : (12 * (12 * L + 36 : ℝ) + 12) / ρ ≤ (B : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hB_rho)
        have h1 : 12 * (12 * L + 36 : ℝ) + 12 ≤ ρ * (B : ℝ) := by
          linarith [(div_le_iff₀ hρ_pos).mp hB_big]
        have : (12 * (12 * L + 36 : ℕ) : ℝ) ≤ (h : ℝ) := by push_cast; linarith
        exact_mod_cast this
      -- Helper: construct outer codebook `C_i : Fin M_i' → Fin B → Fin M_i` for user `i`!
      have houter : ∀ (R_i R_i' : ℝ) (M_i M_i' : ℕ) (hMi : 0 < M_i) (hMi' : M_i' = max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R_i')⌋₊),
          R_i' = (if R_i = 0 then 0 else max 0 (R_i - δ')) →
          (0 ≤ R_i) → (R_i ≤ R₁ + R₂) →
          (0 < R_i → R_i - δ_R ≤ log2 (M_i : ℝ) / (m : ℝ)) →
          ∃ C : Fin M_i' → Fin B → Fin M_i,
            (M_i' ≠ 1 → 2 ≤ M_i) ∧
            (M_i' ≠ 1 → ∀ m : Fin M_i', ∀ k : Fin B, k.val < h → C m k = ⟨0, hMi⟩) ∧
            (M_i' ≠ 1 → ∀ m m' : Fin M_i', m ≠ m' → 2 * t_err < hammingDist (C m) (C m')) := by
        intro R_i R_i' M_i M_i' hMi hMi' hRi'_eq hRi_nn hRi_le hRi_rate
        by_cases h1 : M_i' = 1
        · refine ⟨fun _ _ => ⟨0, hMi⟩, fun h => absurd h1 h, fun h => absurd h1 h, fun h => absurd h1 h⟩
        · -- `M_i' ≠ 1` implies `R_i' > 0`, hence `R_i > δ' > 0` and `R_i' = R_i - δ'`!
          have hRi'_pos : 0 < R_i' := by
            by_contra hle; push_neg at hle
            have h0 : R_i' = 0 := le_antisymm hle (by rw [hRi'_eq]; split_ifs <;> [exact le_rfl; exact le_max_left _ _])
            have : M_i' = 1 := by rw [hMi', h0]; simp
            exact h1 this
          have hRi_pos : 0 < R_i := by
            by_contra hle; push_neg at hle
            have h0 : R_i = 0 := le_antisymm hle hRi_nn
            rw [hRi'_eq, if_pos h0] at hRi'_pos; linarith
          have hRi'_val : R_i' = R_i - δ' := by
            rw [hRi'_eq, if_neg hRi_pos.ne'] at hRi'_pos ⊢
            exact max_eq_right (by by_contra hlt; push_neg at hlt; rw [max_eq_left hlt.le] at hRi'_pos; linarith)
          have hrate := hRi_rate hRi_pos
          have hMi_ge2 : 2 ≤ M_i := by
            by_contra hlt; push_neg at hlt
            have hMi1 : M_i = 1 := by omega
            have hlog0 : log2 (M_i : ℝ) = 0 := by rw [hMi1]; simp [log2]
            rw [hlog0, zero_div] at hrate
            dsimp only [δ_R] at hrate
            have : δ' < R_i := by linarith
            linarith
          -- Apply `gv_prefixed_outer_code B h (2 * t_err) M_i`
          obtain ⟨Cset, hCpref, hCpack, hCcard⟩ := gv_prefixed_outer_code B h (2 * t_err) M_i hhB hMi
          -- Show `M_i' ≤ Cset.card` via `log2`!
          have hcard_ge : M_i' ≤ Cset.card := by
            have hCpos : 0 < Cset.card := by
              by_contra hc0; push_neg at hc0
              have hc : Cset.card = 0 := Nat.eq_zero_of_le_zero hc0
              rw [hc, zero_mul] at hCcard
              have : 0 < M_i ^ (B - h) := pow_pos hMi _
              omega
            have hlogMi : 0 < log2 (M_i : ℝ) := by
              unfold log2
              exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < M_i by omega))) (Real.log_pos (by norm_num))
            -- Take `log2` of `M_i^(B - h) ≤ Cset.card * ((2 * t_err + 1) * 2^(B - h) * M_i^(2 * t_err))`
            have hCcard_r : ((M_i : ℝ) ^ (B - h)) ≤
                (Cset.card : ℝ) * (((2 * t_err + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (B - h) * (M_i : ℝ) ^ (2 * t_err)) := by
              exact_mod_cast hCcard
            have hlog_ineq : ((B - h : ℕ) : ℝ) * log2 (M_i : ℝ) ≤
                log2 (Cset.card : ℝ) + log2 ((2 * t_err + 1 : ℕ) : ℝ) + ((B - h : ℕ) : ℝ) +
                ((2 * t_err : ℕ) : ℝ) * log2 (M_i : ℝ) := by
              have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have hCpos_r : (0 : ℝ) < (Cset.card : ℝ) := Nat.cast_pos.mpr hCpos
              have hMi_r : (0 : ℝ) < (M_i : ℝ) := Nat.cast_pos.mpr hMi
              have ht1_r : (0 : ℝ) < ((2 * t_err + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              have h2pow_r : (0 : ℝ) < (2 : ℝ) ^ (B - h) := pow_pos (by norm_num) _
              have hMpow_r : (0 : ℝ) < (M_i : ℝ) ^ (2 * t_err) := pow_pos hMi_r _
              have hle := Real.log_le_log (pow_pos hMi_r _) hCcard_r
              have hlhs : Real.log ((M_i : ℝ) ^ (B - h)) = ((B - h : ℕ) : ℝ) * Real.log (M_i : ℝ) := Real.log_pow _ _
              have hrhs : Real.log ((Cset.card : ℝ) * (((2 * t_err + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (B - h) * (M_i : ℝ) ^ (2 * t_err))) =
                  Real.log (Cset.card : ℝ) + Real.log ((2 * t_err + 1 : ℕ) : ℝ) +
                  ((B - h : ℕ) : ℝ) * Real.log 2 + ((2 * t_err : ℕ) : ℝ) * Real.log (M_i : ℝ) := by
                rw [Real.log_mul hCpos_r.ne' (mul_pos (mul_pos ht1_r h2pow_r) hMpow_r).ne',
                    Real.log_mul (mul_pos ht1_r h2pow_r).ne' hMpow_r.ne',
                    Real.log_mul ht1_r.ne' h2pow_r.ne',
                    Real.log_pow, Real.log_pow]; ring
              rw [hlhs, hrhs] at hle
              unfold log2
              have hdiv := div_le_div_of_nonneg_right hle hln2.le
              have : (((B - h : ℕ) : ℝ) * Real.log 2) / Real.log 2 = ((B - h : ℕ) : ℝ) := by field_simp
              linarith [show (Real.log (Cset.card : ℝ) + Real.log ((2 * t_err + 1 : ℕ) : ℝ) +
                  ((B - h : ℕ) : ℝ) * Real.log 2 + ((2 * t_err : ℕ) : ℝ) * Real.log (M_i : ℝ)) / Real.log 2 =
                  Real.log (Cset.card : ℝ) / Real.log 2 + Real.log ((2 * t_err + 1 : ℕ) : ℝ) / Real.log 2 +
                  ((B - h : ℕ) : ℝ) + ((2 * t_err : ℕ) : ℝ) * (Real.log (M_i : ℝ) / Real.log 2) by
                rw [add_div, add_div, add_div, this, mul_div_assoc],
                show ((B - h : ℕ) : ℝ) * Real.log (M_i : ℝ) / Real.log 2 =
                  ((B - h : ℕ) : ℝ) * (Real.log (M_i : ℝ) / Real.log 2) by rw [mul_div_assoc]]
            -- Lower-bound `log2 Cset.card ≥ n * R_i'`!
            have hB_ge_X3 : T₃ ≤ (B : ℝ) :=
              le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (Nat.le_ceil _)))
                (Nat.cast_le.mpr hB_X)
            have hlog_err : log2 ((2 * t_err + 1 : ℕ) : ℝ) ≤ (δ' / 16) * (B : ℝ) := by
              have hle1 : ((2 * t_err + 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ) + 1 := by
                push_cast; have : γ ≤ 1 := by linarith [min_le_left (1 / 16 : ℝ) (δ' / (32 * (R₁ + R₂ + 2)))]
                nlinarith
              have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have hmono : log2 ((2 * t_err + 1 : ℕ) : ℝ) ≤ log2 (2 * (B : ℝ) + 1) :=
                div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hle1) hln2.le
              exact le_trans hmono (hX₃ (B : ℝ) hB_ge_X3)
            have hBh_sub : ((B - h : ℕ) : ℝ) = (B : ℝ) - (h : ℝ) := Nat.cast_sub hhB
            have hcoeff : (1 - ρ - 2 * γ) * (B : ℝ) ≤ ((B - h : ℕ) : ℝ) - ((2 * t_err : ℕ) : ℝ) := by
              rw [hBh_sub]; push_cast; linarith
            have hmain : (n : ℝ) * R_i' ≤ log2 (Cset.card : ℝ) := by
              have hBm_ge_n : (n : ℝ) - (m : ℝ) ≤ (B : ℝ) * (m : ℝ) := by
                have : n < (B + 1) * m := hnBm
                have : (n : ℝ) < ((B : ℝ) + 1) * (m : ℝ) := by exact_mod_cast this
                linarith
              have hB_ge_rate : 16 * (R₁ + R₂ + 2) / δ' ≤ (B : ℝ) :=
                le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hB_rate)
              have hRm_small : (m : ℝ) * R_i ≤ (δ' / 16) * (B : ℝ) * (m : ℝ) := by
                have h1 : 16 * (R₁ + R₂ + 2) ≤ δ' * (B : ℝ) := by linarith [(div_le_iff₀ hδ').mp hB_ge_rate]
                have h2 : R_i ≤ (δ' / 16) * (B : ℝ) := by linarith
                have h3 := mul_le_mul_of_nonneg_right h2 hm_r.le
                linarith
              have hlogMi_ge : (R_i - δ_R) * (m : ℝ) ≤ log2 (M_i : ℝ) := (le_div_iff₀ hm_r).mp hrate
              have hprod1 : (1 - ρ - 2 * γ) * (B : ℝ) * ((R_i - δ_R) * (m : ℝ)) ≤
                  (((B - h : ℕ) : ℝ) - ((2 * t_err : ℕ) : ℝ)) * log2 (M_i : ℝ) := by
                calc (1 - ρ - 2 * γ) * (B : ℝ) * ((R_i - δ_R) * (m : ℝ))
                    ≤ (1 - ρ - 2 * γ) * (B : ℝ) * log2 (M_i : ℝ) :=
                      mul_le_mul_of_nonneg_left hlogMi_ge (mul_nonneg h1rg.le hB_r.le)
                  _ ≤ (((B - h : ℕ) : ℝ) - ((2 * t_err : ℕ) : ℝ)) * log2 (M_i : ℝ) :=
                      mul_le_mul_of_nonneg_right hcoeff hlogMi.le
              have hB_le_m : (B : ℝ) ≤ (δ' / 16) * (B : ℝ) * (m : ℝ) := by
                have h1 : 1 ≤ (δ' / 16) * (m : ℝ) := by linarith [(div_le_iff₀ hm_r).mp h1m]
                have h2 := mul_le_mul_of_nonneg_left h1 hB_r.le
                linarith
              have hlogerr_le : (δ' / 16) * (B : ℝ) ≤ (δ' / 16) * (B : ℝ) * (m : ℝ) := by
                have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (show (0 : ℝ) ≤ δ' / 16 by linarith) hB_r.le)
                linarith
              have hrg_R : (ρ + 2 * γ) * (R_i - δ_R) ≤ δ' / 8 := by
                have h1 : (ρ + 2 * γ) * (R₁ + R₂ + 2) ≤ δ' / 8 := by linarith
                have h2 : R_i - δ_R ≤ R₁ + R₂ + 2 := by linarith
                have h3 : 0 ≤ ρ + 2 * γ := by linarith
                exact le_trans (mul_le_mul_of_nonneg_left h2 h3) h1
              have hfinal_B : (B : ℝ) * (m : ℝ) * (R_i - 5 * δ' / 16) ≤ log2 (Cset.card : ℝ) := by
                have h1 : R_i - 3 * δ' / 16 ≤ (1 - ρ - 2 * γ) * (R_i - δ_R) := by
                  have : (1 - ρ - 2 * γ) * (R_i - δ_R) = (R_i - δ_R) - (ρ + 2 * γ) * (R_i - δ_R) := by ring
                  dsimp only [δ_R] at this hrg_R ⊢; linarith
                have h1m' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hB_r.le hm_r.le)
                have h2 : ((B - h : ℕ) : ℝ) ≤ (B : ℝ) := by rw [hBh_sub]; linarith
                linarith [show (1 - ρ - 2 * γ) * (B : ℝ) * ((R_i - δ_R) * (m : ℝ)) =
                  (B : ℝ) * (m : ℝ) * ((1 - ρ - 2 * γ) * (R_i - δ_R)) by ring]
              have hfinal_n : (n : ℝ) * (R_i - δ') ≤ (B : ℝ) * (m : ℝ) * (R_i - 5 * δ' / 16) := by
                have h1 : (n : ℝ) * R_i ≤ (B : ℝ) * (m : ℝ) * R_i + (m : ℝ) * R_i := by
                  have := mul_le_mul_of_nonneg_right hBm_ge_n hRi_nn; linarith
                have h2 : (B : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBm
                have h3 : (B : ℝ) * (m : ℝ) * (5 * δ' / 16) ≤ (n : ℝ) * (5 * δ' / 16) :=
                  mul_le_mul_of_nonneg_right h2 (by linarith)
                have h4 : (B : ℝ) * (m : ℝ) * (δ' / 16) ≤ (n : ℝ) * (δ' / 16) :=
                  mul_le_mul_of_nonneg_right h2 (by linarith)
                have h5 : (0 : ℝ) ≤ (n : ℝ) * δ' := mul_nonneg (Nat.cast_nonneg n) hδ'.le
                linarith
              rw [hRi'_val]; linarith
            -- Exponentiate `n * R_i' ≤ log2 Cset.card` → `2^(n * R_i') ≤ Cset.card` → `M_i' ≤ Cset.card`!
            have hpow_le : (2 : ℝ) ^ ((n : ℝ) * R_i') ≤ (Cset.card : ℝ) := by
              have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have h1 : (n : ℝ) * R_i' * Real.log 2 ≤ Real.log (Cset.card : ℝ) := by
                unfold log2 at hmain; exact (le_div_iff₀ hln2).mp hmain
              calc (2 : ℝ) ^ ((n : ℝ) * R_i') = Real.exp (Real.log 2 * ((n : ℝ) * R_i')) := by
                    rw [Real.rpow_def_of_pos (by norm_num)]
                _ ≤ Real.exp (Real.log (Cset.card : ℝ)) := Real.exp_le_exp.mpr (by linarith)
                _ = (Cset.card : ℝ) := Real.exp_log (Nat.cast_pos.mpr hCpos)
            have hfl : ⌊(2 : ℝ) ^ ((n : ℝ) * R_i')⌋₊ ≤ Cset.card :=
              Nat.floor_le_of_le hpow_le
            rw [hMi']; exact max_le hCpos hfl
          obtain ⟨C, hCinj, hCmem⟩ := exists_inj_from_finset hcard_ge
          refine ⟨C, fun _ => hMi_ge2, fun _ m k hk => hCpref (C m) (hCmem m) k hk,
            fun _ m m' hne => hCpack (C m) (hCmem m) (C m') (hCmem m') (fun h => hne (hCinj h))⟩
      obtain ⟨C₁, hM1_ge2, hpref1, hpack1⟩ := houter R₁ R₁' M₁ M₁' hM₁ rfl rfl hR_nn.1 (by linarith) hR1pos
      obtain ⟨C₂, hM2_ge2, hpref2, hpack2⟩ := houter R₂ R₂' M₂ M₂' hM₂ rfl rfl hR_nn.2 (by linarith) hR2pos
      -- Check `E_thresh = c_eth * B`, Markov bound, and union bound!
      let E_thresh : ℝ := c_eth * (B : ℝ)
      have hEth_pos : 0 < E_thresh := mul_pos hc_eth hB_r
      have h12L_eth : (12 * L + 36 : ℝ) ≤ c_eth * (B : ℝ) := by
        have h1 : (12 * L + 36 : ℝ) / c_eth ≤ (B : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hB_eth)
        linarith [(div_le_iff₀ hc_eth).mp h1]
      have hEth_h : 6 * ((12 * L + 36 : ℝ) + E_thresh) ≤ (h : ℝ) := by
        have h1 : c_eth ≤ ρ / 24 := min_le_left _ _
        have hB_big : (12 * (12 * L + 36 : ℝ) + 12) / ρ ≤ (B : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hB_rho)
        have hρB_ge : 12 ≤ ρ * (B : ℝ) := by
          have := (div_le_iff₀ hρ_pos).mp hB_big; linarith [Nat.cast_nonneg (α := ℝ) L]
        have h2 : c_eth * (B : ℝ) ≤ (ρ / 24) * (B : ℝ) := mul_le_mul_of_nonneg_right h1 hB_r.le
        dsimp only [E_thresh]; linarith
      have hEth_t : (12 * L + 36 : ℝ) + E_thresh ≤ (t_err : ℝ) := by
        have h1 : c_eth ≤ γ / 4 := min_le_right _ _
        have hB_big : (12 * L + 36 : ℝ) / c_eth ≤ (B : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hB_eth)
        have h2 : c_eth * (B : ℝ) ≤ (γ / 4) * (B : ℝ) := mul_le_mul_of_nonneg_right h1 hB_r.le
        have hγB_ge : 4 ≤ γ * (B : ℝ) := by
          have := (div_le_iff₀ hc_eth).mp hB_big
          have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          linarith
        dsimp only [E_thresh]; linarith
      have hmarkov : ((2 * (B : ℝ) + 4) * ξ + η * (B : ℝ)) / E_thresh ≤ ε / 2 := by
        rw [div_le_iff₀ hEth_pos]
        have hξ_le : ξ ≤ ε * c_eth / 16 := min_le_right _ _
        have hB4 : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 4 ≤ B by omega)
        have h1 : (2 * (B : ℝ) + 4) * ξ ≤ 3 * (B : ℝ) * (ε * c_eth / 16) := by
          calc (2 * (B : ℝ) + 4) * ξ ≤ (3 * (B : ℝ)) * ξ := mul_le_mul_of_nonneg_right (by linarith) hξ_pos.le
            _ ≤ (3 * (B : ℝ)) * (ε * c_eth / 16) := mul_le_mul_of_nonneg_left hξ_le (by linarith)
        dsimp only [E_thresh, η]
        have hpos_prod : 0 < ε * c_eth * (B : ℝ) := mul_pos (mul_pos hε hc_eth) hB_r
        linarith [show 3 * (B : ℝ) * (ε * c_eth / 16) + ε * c_eth / 8 * (B : ℝ) = (5 / 16) * (ε * c_eth * (B : ℝ)) by ring,
                  show ε / 2 * (c_eth * (B : ℝ)) = (8 / 16) * (ε * c_eth * (B : ℝ)) by ring]
      have hunion :
          ((d + 1 : ℝ) ^ 2) * (
            Real.exp (-2 * (η * (B : ℝ)) ^ 2 / (2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2))) +
            2 * (4 / ε) * ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) < 1 := by
        have hd_le_2Bm : (d + 1 : ℝ) ≤ 2 * (m : ℝ) * (B : ℝ) := by
          have h1 : d + 1 ≤ n := hd
          have h2 : (n : ℝ) ≤ 2 * (B : ℝ) * (m : ℝ) := hn_le_2Bm
          have h3 : ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
          push_cast at h3; linarith
        have hdm_r : (d : ℝ) / (m : ℝ) + 1 ≤ 2 * (B : ℝ) := by
          have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd.le
          have h1 : (n : ℝ) ≤ ((B : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hnBm.le
          have h2 : (d : ℝ) / (m : ℝ) ≤ (B : ℝ) + 1 := (div_le_iff₀ hm_r).mpr (by linarith)
          have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 2 ≤ B by omega)
          linarith
        have hB_ge_X1 : T₁ ≤ (B : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (Nat.le_ceil _))
            (Nat.cast_le.mpr hB_X)
        have hB_ge_X2 : T₂ ≤ (B : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (Nat.le_ceil _)))
            (Nat.cast_le.mpr hB_X)
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
        -- Term 1 `< 1 / 2`
        have hexp1_eq : -2 * (η * (B : ℝ)) ^ 2 / (2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2)) = -c₁ * (B : ℝ) := by
          dsimp only [c₁]; have hB0 : (B : ℝ) ≠ 0 := hB_r.ne'; field_simp
        have ht1 : ((d + 1 : ℝ) ^ 2) * Real.exp (-2 * (η * (B : ℝ)) ^ 2 / (2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2))) < 1 / 2 := by
          rw [hexp1_eq]
          have hX := hX₁ (B : ℝ) hB_ge_X1
          have hsq : (d + 1 : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 * (B : ℝ) ^ 3 := by
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
            have h1 : (d + 1 : ℝ) ^ 2 ≤ (2 * (m : ℝ) * (B : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hd_nn hd_le_2Bm 2
            have h2 : (B : ℝ) ^ 2 ≤ (B : ℝ) ^ 3 := by
              have := mul_le_mul_of_nonneg_left hB1 (sq_nonneg (B : ℝ)); linarith [show (B : ℝ) ^ 2 * (B : ℝ) = (B : ℝ) ^ 3 by ring]
            calc (d + 1 : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 * (B : ℝ) ^ 2 := by rw [← mul_pow]; exact h1
              _ ≤ (2 * (m : ℝ)) ^ 2 * (B : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          have hmul : 2 * (((d + 1 : ℝ) ^ 2) * Real.exp (-c₁ * (B : ℝ))) ≤
              2 * (2 * (m : ℝ)) ^ 2 * (B : ℝ) ^ 3 * Real.exp (-c₁ * (B : ℝ)) := by
            have he := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-c₁ * (B : ℝ))).le
            linarith
          linarith
        -- Term 2 `< 1 / 2`
        have hh_ge : (3 / 4 : ℝ) * ρ * (B : ℝ) ≤ (h : ℝ) := by
          have hB_big : (12 * (12 * L + 36 : ℝ) + 12) / ρ ≤ (B : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil ((12 * (12 * L + 36 : ℝ) + 12) / ρ) ≤ B by omega))
          have hρB_ge : 12 ≤ ρ * (B : ℝ) := by
            have := (div_le_iff₀ hρ_pos).mp hB_big; linarith [Nat.cast_nonneg (α := ℝ) L]
          linarith
        have hexp2_le : Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))) ≤ Real.exp (-c₂ * (B : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hsq : ((3 / 4 : ℝ) * ρ * (B : ℝ) / 8) ^ 2 ≤ ((h : ℝ) / 8) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ_pos.le) hB_r.le) (by norm_num))
              (by linarith) 2
          have hden : (0 : ℝ) < 9 * (B : ℝ) := mul_pos (by norm_num) hB_r
          have h1 : -2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)) ≤ -2 * (((3 / 4 : ℝ) * ρ * (B : ℝ) / 8) ^ 2) / (9 * (B : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) hden.le
          have h2 : -2 * (((3 / 4 : ℝ) * ρ * (B : ℝ) / 8) ^ 2) / (9 * (B : ℝ)) = -(1 / 512) * ρ ^ 2 * (B : ℝ) := by
            have hB0 : (B : ℝ) ≠ 0 := hB_r.ne'; field_simp; ring
          dsimp only [c₂]
          rw [h2] at h1
          have h3 : (0 : ℝ) ≤ ρ ^ 2 * (B : ℝ) := mul_nonneg (sq_nonneg ρ) hB_r.le
          linarith
        have ht2 : ((d + 1 : ℝ) ^ 2) * (2 * (4 / ε) * ((d / m + 1 : ℝ)) *
            Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) < 1 / 2 := by
          have hX := hX₂ (B : ℝ) hB_ge_X2
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
          have hdm_nn : (0 : ℝ) ≤ (d : ℝ) / (m : ℝ) + 1 := by
            have := div_nonneg (Nat.cast_nonneg (α := ℝ) d) hm_r.le; linarith
          have hsq : (d + 1 : ℝ) ^ 2 * ((d / m + 1 : ℝ)) ≤ (2 * (m : ℝ)) ^ 2 * 2 * (B : ℝ) ^ 3 := by
            have h1 : (d + 1 : ℝ) ^ 2 ≤ (2 * (m : ℝ) * (B : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hd_nn hd_le_2Bm 2
            calc (d + 1 : ℝ) ^ 2 * (d / m + 1 : ℝ)
                ≤ (2 * (m : ℝ) * (B : ℝ)) ^ 2 * (2 * (B : ℝ)) :=
                  mul_le_mul h1 hdm_r hdm_nn (sq_nonneg _)
              _ = (2 * (m : ℝ)) ^ 2 * 2 * (B : ℝ) ^ 3 := by ring
          have hmul : 2 * (((d + 1 : ℝ) ^ 2) * (2 * (4 / ε) * ((d / m + 1 : ℝ)) *
              Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ))))) ≤
              2 * (2 * (m : ℝ)) ^ 2 * (2 * (4 / ε) * 2) * (B : ℝ) ^ 3 * Real.exp (-c₂ * (B : ℝ)) := by
            have h3 : (0 : ℝ) ≤ 2 * (4 / ε) := mul_nonneg (by norm_num) (div_nonneg (by norm_num) hε.le)
            have h1 : ((d + 1 : ℝ) ^ 2) * (2 * (4 / ε) * ((d / m + 1 : ℝ)) *
                Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) ≤
              ((d + 1 : ℝ) ^ 2) * (2 * (4 / ε) * ((d / m + 1 : ℝ)) * Real.exp (-c₂ * (B : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2_le (mul_nonneg h3 hdm_nn)) (sq_nonneg _)
            have h2 : 2 * (4 / ε) * ((d + 1 : ℝ) ^ 2 * ((d / m + 1 : ℝ))) * Real.exp (-c₂ * (B : ℝ)) ≤
                2 * (4 / ε) * ((2 * (m : ℝ)) ^ 2 * 2 * (B : ℝ) ^ 3) * Real.exp (-c₂ * (B : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h3) (Real.exp_pos _).le
            linarith
          linarith
        linarith [show ((d + 1 : ℝ) ^ 2) * (
            Real.exp (-2 * (η * (B : ℝ)) ^ 2 / (2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2))) +
            2 * (4 / ε) * ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) =
          ((d + 1 : ℝ) ^ 2) * Real.exp (-2 * (η * (B : ℝ)) ^ 2 / (2 * (B : ℝ) * ((6 * L + 6 : ℝ) ^ 2))) +
          ((d + 1 : ℝ) ^ 2) * (2 * (4 / ε) * ((d / m + 1 : ℝ)) * Real.exp (-2 * ((h : ℝ) / 8) ^ 2 / (9 * (B : ℝ)))) by ring]
      -- Invoke `exists_good_shift_code`!
      let x₁₀ : X₁ := Classical.arbitrary X₁
      let x₂₀ : X₂ := Classical.arbitrary X₂
      have hM1'_pos : 0 < M₁' := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hM2'_pos : 0 < M₂' := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      obtain ⟨z₁, z₂, hz⟩ := exists_good_shift_code hmc W x₁₀ x₂₀ hm hL hM₁ hM₂ hM1'_pos hM2'_pos
        hd hBm hnBm (by omega) hhB hh_nd h12L enc₁ enc₂ dec hξ_pos.le hfk_err C₁ C₂
        hM1_ge2 hM2_ge2 hpref1 hpref2 hpack1 hpack2 hη_pos hε hEth_pos hEth_h hEth_t hmarkov hunion
      exact ⟨fun msg => shiftedLongEnc hm hM₁ enc₁ x₁₀ (C₁ msg) z₁,
             fun msg => shiftedLongEnc hm hM₂ enc₂ x₂₀ (C₂ msg) z₂,
             longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM1'_pos hM2'_pos dec C₁ C₂ z₁ z₂, hz⟩
  · -- Distance `dist (R₁', R₂') (R₁, R₂) < δ`!
    rw [Prod.dist_eq, max_lt_iff]
    constructor <;> dsimp only [R₁', R₂'] <;> split_ifs with h0
    · simp [h0, hδ]
    · rw [Real.dist_eq, abs_lt]
      have h1 : R₁ - δ' ≤ max 0 (R₁ - δ') := le_max_right _ _
      have h2 : max 0 (R₁ - δ') ≤ R₁ := max_le hR_nn.1 (by linarith)
      dsimp only [δ'] at h1 h2 ⊢
      constructor <;> linarith
    · simp [h0, hδ]
    · rw [Real.dist_eq, abs_lt]
      have h1 : R₂ - δ' ≤ max 0 (R₂ - δ') := le_max_right _ _
      have h2 : max 0 (R₂ - δ') ≤ R₂ := max_le hR_nn.2 (by linarith)
      dsimp only [δ'] at h1 h2 ⊢
      constructor <;> linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
