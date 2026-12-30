import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Eventual inequalities in `L = log₂ m` used by Theorem 5 (isolated full-wreath rate bound).

`Iso5Cond N₁ ℓ K L` bundles the finitely many inequalities that the proof of Theorem 5 needs at
`L = log₂ m`, for a channel with `p ≥ 2^{-ℓ}` and a success floor entering through `K`;
`ev_iso5cond` shows that they hold for all large `L`, and `exists_nat_of_eventually` turns this
into a threshold `m₀` on the block degree. No constant is evaluated: only existence is used. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Real Filter Asymptotics

/-- `K (3 + 2 L³) ≤ 2^{c L}` for all large `L`. -/
theorem ev_poly_le {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, K * (3 + 2 * L ^ 3) ≤ (2 : ℝ) ^ (c * L) := by
  have hb : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have h3 := (isLittleO_pow_exp_pos_mul_atTop 3 hb).bound (show (0 : ℝ) < 1 / (4 * K) by positivity)
  have h0 := (isLittleO_pow_exp_pos_mul_atTop 0 hb).bound (show (0 : ℝ) < 1 / (8 * K) by positivity)
  filter_upwards [h3, h0, eventually_ge_atTop 0] with L hL3 hL0 hL
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at hL3 hL0
  rw [pow_zero] at hL0
  rw [Real.rpow_def_of_pos (by norm_num), show Real.log 2 * (c * L) = c * Real.log 2 * L by ring]
  set E := Real.exp (c * Real.log 2 * L)
  have e1 : K * L ^ 3 ≤ E / 4 := by
    have := mul_le_mul_of_nonneg_left hL3 hK.le
    calc K * L ^ 3 ≤ K * (1 / (4 * K) * E) := this
      _ = E / 4 := by field_simp
  have e2 : K ≤ E / 8 := by
    have := mul_le_mul_of_nonneg_left hL0 hK.le
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * (1 / (8 * K) * E) := this
      _ = E / 8 := by field_simp
  nlinarith

/-- `M (log₂ L)² < L` for all large `L`. -/
theorem ev_logb_sq {M : ℝ} (hM : 0 < M) : ∀ᶠ L : ℝ in atTop, M * (logb 2 L) ^ 2 < L := by
  have h1 := (isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 / (8 * M) by positivity)
  filter_upwards [h1, eventually_gt_atTop 1] with L hL hL1
  have hL0 : 0 < L := by linarith
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg hL0.le] at hL
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h22 : (1 / 4 : ℝ) < (Real.log 2) ^ 2 := by nlinarith
  rw [logb, div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
  have h2 : M * (Real.log L) ^ 2 ≤ L / 8 := by
    have := mul_le_mul_of_nonneg_left hL hM.le
    calc M * (Real.log L) ^ 2 ≤ M * (1 / (8 * M) * L) := this
      _ = L / 8 := by field_simp
  nlinarith

/-- The inequalities at `L = log₂ m` used by Theorem 5. -/
structure Iso5Cond (N₁ ℓ : ℕ) (K L : ℝ) : Prop where
  hN : (N₁ : ℝ) ≤ L
  h128 : 128 ≤ L
  hlog : 64 * ℓ * (logb 2 L) ^ 2 < L
  hA2 : 1 + 2 * logb 2 L ≤ (2 : ℝ) ^ L / (2 ^ 41 * ℓ)
  hA3 : K + 2 * L ^ 3 ≤ (2 : ℝ) ^ (L / 2) / 2 ^ 41
  hA5 : K + 2 * L ^ 3 < ((2 : ℝ) ^ L / (2 ^ 14 * ℓ) - 1) * (2 : ℝ) ^ (-(L / 2))
  hA6 : K + 2 * L ^ 3 < ((2 : ℝ) ^ L / 32 - 1) * (2 : ℝ) ^ (-((2 : ℝ) ^ 17 * ℓ ^ 2))

theorem ev_iso5cond (N₁ : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, Iso5Cond N₁ ℓ K L := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hA := ev_poly_le (K := 2 ^ 41 * ℓ) (c := 1) (by positivity) one_pos
  have hB := ev_poly_le (K := 2 ^ 41 * (K + 1)) (c := 1 / 2) (by positivity) (by norm_num)
  have hC := ev_poly_le (K := 2 ^ 14 * ℓ * (K + 1)) (c := 1 / 2) (by positivity) (by norm_num)
  have hD := ev_poly_le (K := 64 * (2 : ℝ) ^ ((2 : ℝ) ^ 17 * ℓ ^ 2) * (K + 1)) (c := 1)
    (by positivity) one_pos
  filter_upwards [hA, hB, hC, hD, ev_logb_sq (M := 64 * ℓ) (by positivity),
    eventually_ge_atTop (N₁ : ℝ), eventually_ge_atTop 128] with L hA hB hC hD hlog hN h128
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have hKL : K + 2 * L ^ 3 + 2 ≤ (K + 1) * (3 + 2 * L ^ 3) := by nlinarith [mul_nonneg hK hL3]
  have hlogL : logb 2 L ≤ L := by
    by_contra hc
    push_neg at hc
    have h1 : L ^ 2 < (logb 2 L) ^ 2 := pow_lt_pow_left₀ hc (by linarith) two_ne_zero
    have h2 : (logb 2 L) ^ 2 ≤ 64 * ℓ * (logb 2 L) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    nlinarith
  refine ⟨hN, h128, hlog, ?_, ?_, ?_, ?_⟩
  · rw [one_mul] at hA
    rw [le_div_iff₀ (by positivity)]
    have h1 : L ≤ L ^ 3 := by
      have h1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ L by linarith)]
    have h2 : (1 + 2 * logb 2 L) * (2 ^ 41 * ℓ) ≤ (3 + 2 * L ^ 3) * (2 ^ 41 * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [le_div_iff₀ (by positivity)]
    rw [show 1 / 2 * L = L / 2 by ring] at hB
    have := mul_le_mul_of_nonneg_right hKL (show (0 : ℝ) ≤ 2 ^ 41 by positivity)
    nlinarith
  · rw [show 1 / 2 * L = L / 2 by ring] at hC
    have hsplit : ((2 : ℝ) ^ L / (2 ^ 14 * ℓ) - 1) * (2 : ℝ) ^ (-(L / 2)) =
        (2 : ℝ) ^ (L / 2) / (2 ^ 14 * ℓ) - (2 : ℝ) ^ (-(L / 2)) := by
      rw [sub_mul, one_mul, div_mul_eq_mul_div, ← Real.rpow_add (by norm_num)]
      ring_nf
    have hle1 : (2 : ℝ) ^ (-(L / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h1 : (K + 1) * (3 + 2 * L ^ 3) ≤ (2 : ℝ) ^ (L / 2) / (2 ^ 14 * ℓ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [hsplit]
    linarith
  · rw [one_mul] at hD
    set M : ℝ := (2 : ℝ) ^ 17 * ℓ ^ 2
    have hM0 : 0 ≤ M := by positivity
    have hK1 : (2 : ℝ) ^ M * (2 : ℝ) ^ (-M) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hKinv : (0 : ℝ) < (2 : ℝ) ^ (-M) := by positivity
    have hKinv1 : (2 : ℝ) ^ (-M) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    set P := (2 : ℝ) ^ M
    set Q := (2 : ℝ) ^ (-M)
    set R := (K + 1) * (3 + 2 * L ^ 3)
    have h1 : 2 * P * R ≤ (2 : ℝ) ^ L / 32 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have h2 : (2 * P * R - 1) * Q ≤ ((2 : ℝ) ^ L / 32 - 1) * Q :=
      mul_le_mul_of_nonneg_right (by linarith) hKinv.le
    have h3 : (2 * P * R - 1) * Q = 2 * R - Q := by
      have : 2 * P * R * Q = 2 * R * (P * Q) := by ring
      rw [sub_mul, this, hK1]; ring
    linarith

/-- Turn an eventual statement in `L` into a threshold on `m` with `L = log₂ m`. -/
theorem exists_nat_of_eventually {P : ℝ → Prop} (h : ∀ᶠ L in atTop, P L) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → P (logb 2 (m : ℝ)) := by
  have ht : Tendsto (fun m : ℕ => logb 2 (m : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (ht.eventually h)
  exact ⟨m₀, hm₀⟩

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
