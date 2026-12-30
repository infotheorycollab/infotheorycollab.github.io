import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.CitedInputs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Lemma 1: Period Separation and Hadamard Order Asymptotics

Proves Lemma 1 (`lem:period`) of `paper/hamming-weight-square-root/main.tex` from the
cited Brent–Osborn–Smith Hadamard order gap theorem (`HadamardGapInput`):

For `m = ⌈ln t⌉`, `L = max { h ≤ √(2t) : IsHadamardOrder h }`, `x = 4t / (m L)`,
`K_0 > K_1 > ... > K_{m-1}` the `m` largest distinct Hadamard orders at most `x`,
`K_* = K_{m-1}`, `P_i = L K_i`, `P_min = L K_*`, `P_max = L K_0`:
1. For all sufficiently large `t`, no integer `1 ≤ j ≤ 2t` is divisible by two distinct `P_i`.
2. `|L - √(2t)| ≤ C_L * t^(1/8)` and `0 ≤ x - K_* ≤ C_K * m * x^(1/4)`.
3. `m * K_* / √t → 2 √2` and `P_min / (4t / m) → 1` as `t → ∞`.
-/

noncomputable section

open scoped BigOperators Classical
open Filter Topology

namespace InfoTheory.PaperProofs.HammingWeightSquareRoot

/-! ### 1. Definitions of `m, L, x, K_i, K_*, P_i, P_min, P_max` -/

/-- The finite set of all Hadamard orders at most `x`. -/
def hadamardOrdersLe (x : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor x + 1)).filter IsHadamardOrder

/-- The largest Hadamard order at most `x` (or `0` if none exists). -/
def maxHadamardOrderLe (x : ℝ) : ℕ :=
  if h : (hadamardOrdersLe x).Nonempty then (hadamardOrdersLe x).max' h else 0

lemma mem_hadamardOrdersLe_iff {x : ℝ} (hx : 0 ≤ x) {h : ℕ} :
    h ∈ hadamardOrdersLe x ↔ IsHadamardOrder h ∧ (h : ℝ) ≤ x := by
  unfold hadamardOrdersLe
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hle, hH⟩
    exact ⟨hH, le_trans (Nat.cast_le.mpr hle) (Nat.floor_le hx)⟩
  · rintro ⟨hH, hle⟩
    exact ⟨Nat.le_floor hle, hH⟩

lemma maxHadamardOrderLe_spec {x : ℝ} (hx : 1 ≤ x) :
    IsHadamardOrder (maxHadamardOrderLe x) ∧
    (maxHadamardOrderLe x : ℝ) ≤ x ∧
    ∀ h : ℕ, IsHadamardOrder h → (h : ℝ) ≤ x → h ≤ maxHadamardOrderLe x := by
  have h1 : 1 ∈ hadamardOrdersLe x :=
    (mem_hadamardOrdersLe_iff (by linarith)).mpr ⟨isHadamardOrder_one, by simpa using hx⟩
  have hne : (hadamardOrdersLe x).Nonempty := ⟨1, h1⟩
  have hdef : maxHadamardOrderLe x = (hadamardOrdersLe x).max' hne := dif_pos hne
  rw [hdef]
  have hmem := (mem_hadamardOrdersLe_iff (by linarith)).mp (Finset.max'_mem _ hne)
  refine ⟨hmem.1, hmem.2, fun h hH hle => ?_⟩
  exact Finset.le_max' _ h ((mem_hadamardOrdersLe_iff (by linarith)).mpr ⟨hH, hle⟩)

/-- Number of staggered partitions `m = ⌈ln t⌉`. -/
def numPartitions (t : ℕ) : ℕ := Nat.ceil (Real.log (t : ℝ))

/-- Common interval length `L = max { h ≤ √(2t) : IsHadamardOrder h }`. -/
def blockL (t : ℕ) : ℕ := maxHadamardOrderLe (Real.sqrt (2 * (t : ℝ)))

/-- Target upper threshold `x = 4t / (m L)`. -/
def targetX (t : ℕ) : ℝ := (4 * (t : ℝ)) / ((numPartitions t : ℝ) * (blockL t : ℝ))

/-- Iterated largest Hadamard orders below `x`:
    `K_0 = max { h ≤ x : Hadamard }`, `K_{r+1} = max { h ≤ K_r - 1 : Hadamard }`. -/
def topHadamardOrders (x : ℝ) : ℕ → ℕ
  | 0 => maxHadamardOrderLe x
  | r + 1 => maxHadamardOrderLe ((topHadamardOrders x r : ℝ) - 1)

/-- The `i`-th Hadamard order `K_i` for `0 ≤ i < m`. -/
def blockK (t i : ℕ) : ℕ := topHadamardOrders (targetX t) i

/-- The smallest chosen Hadamard order `K_* = K_{m-1}`. -/
def blockKMin (t : ℕ) : ℕ := blockK t (numPartitions t - 1)

/-- Period `P_i = L K_i` of partition `i`. -/
def blockP (t i : ℕ) : ℕ := blockL t * blockK t i

/-- Minimum period `P_min = L K_*`. -/
def blockPMin (t : ℕ) : ℕ := blockL t * blockKMin t

/-- Maximum period `P_max = L K_0`. -/
def blockPMax (t : ℕ) : ℕ := blockL t * blockK t 0

/-! ### 2. Elementary Real-Analysis Helpers -/

/-- Elementary log-vs-power bound: for `y > 0` and `α > 0`, `ln y ≤ y^α / α`. -/
lemma log_le_rpow_div_self {y α : ℝ} (hy : 0 < y) (hα : 0 < α) :
    Real.log y ≤ y ^ α / α := by
  have h1 : Real.log (y ^ α) ≤ y ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy α)
  rw [Real.log_rpow hy] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- For `t ≥ 3`, `1 < ln t` and `2 ≤ m = ⌈ln t⌉ ≤ 17 * t^(1/16)`. -/
lemma numPartitions_bounds {t : ℕ} (ht : 3 ≤ t) :
    (2 : ℕ) ≤ numPartitions t ∧
    Real.log (t : ℝ) ≤ (numPartitions t : ℝ) ∧
    (numPartitions t : ℝ) ≤ Real.log (t : ℝ) + 1 ∧
    (numPartitions t : ℝ) ≤ 17 * (t : ℝ) ^ ((1 : ℝ) / 16) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog_gt_one : 1 < Real.log (t : ℝ) := by
    have he : Real.exp 1 < (t : ℝ) := by
      have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt ht_pos).mpr he
  have hm_ge2 : 2 ≤ numPartitions t := by
    unfold numPartitions
    have h1 : 1 < Nat.ceil (Real.log (t : ℝ)) := Nat.lt_ceil.mpr (by simpa using hlog_gt_one)
    omega
  have hm_ge : Real.log (t : ℝ) ≤ (numPartitions t : ℝ) := Nat.le_ceil _
  have hm_le : (numPartitions t : ℝ) ≤ Real.log (t : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (le_of_lt (by linarith)))
  have hlog_pow : Real.log (t : ℝ) ≤ 16 * (t : ℝ) ^ ((1 : ℝ) / 16) := by
    have h := log_le_rpow_div_self ht_pos (show (0 : ℝ) < 1 / 16 by norm_num)
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ ((1 : ℝ) / 16) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ t)) (by norm_num)
  exact ⟨hm_ge2, hm_ge, hm_le, by linarith⟩

/-- Any power `y^p` with `p > 0` grows arbitrarily large: `∃ Y, ∀ y ≥ Y, M ≤ y^p`. -/
lemma exists_rpow_ge {p : ℝ} (hp : 0 < p) (M : ℝ) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → M ≤ y ^ p := by
  let Y := max 1 ((max M 1) ^ (1 / p))
  refine ⟨Y, le_max_left _ _, fun y hy => ?_⟩
  have hM1 : 1 ≤ max M 1 := le_max_right _ _
  have hY2 : (max M 1) ^ (1 / p) ≤ y := le_trans (le_max_right _ _) hy
  have h1 : ((max M 1) ^ (1 / p)) ^ p ≤ y ^ p :=
    Real.rpow_le_rpow (by positivity) hY2 (le_of_lt hp)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hp), Real.rpow_one] at h1
  exact le_trans (le_max_left M 1) h1

/-! ### 3. Inductively Tracking `K_0 > K_1 > ... > K_{m-1}` -/

lemma topHadamardOrders_step (gap : HadamardGapInput) {x : ℝ} {m : ℕ}
    (hx_ge : gap.X₀ ≤ x)
    (hmargin : (m : ℝ) * (1 + gap.C) * x ^ ((1 : ℝ) / 4) ≤ x - gap.X₀) :
    ∀ r < m,
      IsHadamardOrder (topHadamardOrders x r) ∧
      (topHadamardOrders x r : ℝ) ≤ x ∧
      x - ((r + 1 : ℕ) : ℝ) * (1 + gap.C) * x ^ ((1 : ℝ) / 4) ≤ (topHadamardOrders x r : ℝ) ∧
      (∀ r' < r, topHadamardOrders x r < topHadamardOrders x r') := by
  have hx1 : 1 ≤ x := le_trans gap.hX₀ hx_ge
  have hx_pos : 0 < x := by linarith
  have hx14_ge1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx1 (by norm_num)
  have hC_pos : 0 < gap.C := gap.hC
  -- Prove by induction on `r`.
  intro r
  induction r with
  | zero =>
    intro hm
    have hspec := maxHadamardOrderLe_spec hx1
    obtain ⟨h0, hh0_ord, hh0_le, hh0_ge⟩ := gap.exists_hadamard_order x hx_ge
    have hK0_ge : h0 ≤ maxHadamardOrderLe x := hspec.2.2 h0 hh0_ord hh0_le
    refine ⟨hspec.1, hspec.2.1, ?_, fun r' hr' => absurd hr' (Nat.not_lt_zero _)⟩
    dsimp [topHadamardOrders]
    have hK0_r : (h0 : ℝ) ≤ (maxHadamardOrderLe x : ℝ) := Nat.cast_le.mpr hK0_ge
    push_cast
    nlinarith [hx14_ge1]
  | succ r ih =>
    intro hrm
    have hr_lt : r < m := Nat.lt_of_succ_lt hrm
    obtain ⟨hKr_ord, hKr_le, hKr_ge, hKr_dec⟩ := ih hr_lt
    -- Show `y := K_r - 1 ≥ gap.X₀`.
    let y : ℝ := (topHadamardOrders x r : ℝ) - 1
    have hy_ge : gap.X₀ ≤ y := by
      have hr1_le : ((r + 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
        have : r + 2 ≤ m := hrm
        have : ((r + 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr this
        push_cast at this ⊢; linarith
      have h1_le : 1 ≤ (1 + gap.C) * x ^ ((1 : ℝ) / 4) := by nlinarith [hx14_ge1, hC_pos]
      have hr_bound : ((r + 1 : ℕ) : ℝ) * (1 + gap.C) * x ^ ((1 : ℝ) / 4) + 1 ≤
          (m : ℝ) * (1 + gap.C) * x ^ ((1 : ℝ) / 4) := by
        nlinarith [hr1_le, h1_le]
      dsimp [y]; linarith
    have hy1 : 1 ≤ y := le_trans gap.hX₀ hy_ge
    have hy_le_x : y ≤ x := by dsimp [y]; linarith
    have hspec := maxHadamardOrderLe_spec hy1
    obtain ⟨h1, hh1_ord, hh1_le, hh1_ge⟩ := gap.exists_hadamard_order y hy_ge
    have hK1_ge : h1 ≤ maxHadamardOrderLe y := hspec.2.2 h1 hh1_ord hh1_le
    have hstrict : topHadamardOrders x (r + 1) < topHadamardOrders x r := by
      change maxHadamardOrderLe y < topHadamardOrders x r
      have hle_r : (maxHadamardOrderLe y : ℝ) ≤ (topHadamardOrders x r : ℝ) - 1 := hspec.2.1
      have hlt_r : (maxHadamardOrderLe y : ℝ) < (topHadamardOrders x r : ℝ) := by linarith
      exact_mod_cast hlt_r
    refine ⟨hspec.1, le_trans hspec.2.1 hy_le_x, ?_, ?_⟩
    · change x - ((r + 2 : ℕ) : ℝ) * (1 + gap.C) * x ^ ((1 : ℝ) / 4) ≤ (maxHadamardOrderLe y : ℝ)
      have hy14 : y ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by linarith) hy_le_x (by norm_num)
      have hK1_r : (h1 : ℝ) ≤ (maxHadamardOrderLe y : ℝ) := Nat.cast_le.mpr hK1_ge
      have hpush : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hpush]
      dsimp [y] at hh1_ge
      nlinarith [hx14_ge1, hC_pos]
    · intro r' hr'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
      · exact lt_trans hstrict (hKr_dec r' hlt)
      · exact hstrict

/-! ### 4. Master Quantitative Bounds for Large `t` -/

set_option maxHeartbeats 600000 in
/-- Explicit quantitative package holding for all `t ≥ T₀` (given `HadamardGapInput`):
    gives `L = √(2t) + O(t^{1/8})`, `x - K_* = O(m x^{1/4})`, strict monotonicity of `K_i`,
    period separation on `[1, 2t]`, and quantitative bounds for both limits. -/
theorem lemma1_quantitative (gap : HadamardGapInput) :
    ∃ T₀ : ℕ, 3 ≤ T₀ ∧ ∀ t : ℕ, T₀ ≤ t →
      let m := numPartitions t
      let L := blockL t
      let x := targetX t
      let K_star := blockKMin t
      let P_min := blockPMin t
      -- (1) Positivity & Hadamard order properties
      2 ≤ m ∧
      IsHadamardOrder L ∧
      (∀ i < m, IsHadamardOrder (blockK t i)) ∧
      (∀ i < m, ∀ j < i, blockK t i < blockK t j) ∧
      (∀ i < m, blockKMin t ≤ blockK t i ∧ (blockK t i : ℝ) ≤ x) ∧
      -- (2) Quantitative gap bounds
      |(L : ℝ) - Real.sqrt (2 * (t : ℝ))| ≤ gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8) ∧
      (0 ≤ x - (K_star : ℝ) ∧ x - (K_star : ℝ) ≤ (m : ℝ) * (1 + gap.C) * x ^ ((1 : ℝ) / 4)) ∧
      -- (3) Lower bounds `L ≥ (1/2) √(2t)`, `x ≥ (1/10) t^(7/16)`, `K_* ≥ x / 2`
      Real.sqrt (2 * (t : ℝ)) / 2 ≤ (L : ℝ) ∧
      (L : ℝ) ≤ Real.sqrt (2 * (t : ℝ)) ∧
      (1 : ℝ) / 10 * (t : ℝ) ^ ((7 : ℝ) / 16) ≤ x ∧
      x / 2 ≤ (K_star : ℝ) ∧
      -- (4) Period separation: no `1 ≤ j ≤ 2t` is divisible by two distinct `P_i`
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 * t → ∀ i₁ < m, ∀ i₂ < m,
        blockP t i₁ ∣ j → blockP t i₂ ∣ j → i₁ = i₂) ∧
      -- (5) `P_min ≥ 2 * L` (needed for Lemma 2)
      2 * L ≤ P_min := by
  have hC : 0 < gap.C := gap.hC
  -- Choose `T₀` large enough so all power inequalities hold simultaneously.
  obtain ⟨Y1, hY1_ge1, hY1⟩ := exists_rpow_ge (p := (3 : ℝ) / 8) (by norm_num)
    (2 * gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) / Real.sqrt 2 + 1)
  obtain ⟨Y2, hY2_ge1, hY2⟩ := exists_rpow_ge (p := (7 : ℝ) / 16) (by norm_num)
    (40 * gap.X₀ + 10)
  obtain ⟨Y3, hY3_ge1, hY3⟩ := exists_rpow_ge (p := (13 : ℝ) / 64) (by norm_num)
    (20000 * (1 + gap.C) + 10)
  obtain ⟨Y4, hY4_ge1, hY4⟩ := exists_rpow_ge (p := (1 : ℝ) / 2) (by norm_num)
    (gap.X₀ + 10)
  obtain ⟨Y5, hY5_ge1, hY5⟩ := exists_rpow_ge (p := (1 : ℝ) / 16) (by norm_num) 100
  let Y := max (max (max Y1 Y2) (max Y3 Y4)) (max Y5 100)
  let T₀ := max 3 (Nat.ceil Y)
  refine ⟨T₀, le_max_left _ _, fun t ht => ?_⟩
  have ht3 : 3 ≤ t := le_trans (le_max_left _ _) ht
  have htY : Y ≤ (t : ℝ) := le_trans (Nat.le_ceil Y) (by exact_mod_cast (le_trans (le_max_right _ _) ht))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have ht_Y1 : Y1 ≤ (t : ℝ) := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) htY
  have ht_Y2 : Y2 ≤ (t : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) htY
  have ht_Y3 : Y3 ≤ (t : ℝ) := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) htY
  have ht_Y4 : Y4 ≤ (t : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) htY
  have ht_Y5 : Y5 ≤ (t : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htY
  have ht_100 : (100 : ℝ) ≤ (t : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htY
  -- Bound `m`.
  obtain ⟨hm2, hm_log, hm_log1, hm_pow⟩ := numPartitions_bounds ht3
  have hm_pos : (0 : ℝ) < (numPartitions t : ℝ) := by exact_mod_cast (by omega : 0 < numPartitions t)
  -- Bound `L` using `gap` at `√(2t)`.
  have hsqrt2t_ge : gap.X₀ ≤ Real.sqrt (2 * (t : ℝ)) := by
    have h1 := hY4 (t : ℝ) ht_Y4
    have h2 : (t : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (t : ℝ) := (Real.sqrt_eq_rpow (t : ℝ)).symm
    have h3 : Real.sqrt (t : ℝ) ≤ Real.sqrt (2 * (t : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hsqrt2t_ge1 : 1 ≤ Real.sqrt (2 * (t : ℝ)) := le_trans gap.hX₀ hsqrt2t_ge
  have hL_spec := maxHadamardOrderLe_spec hsqrt2t_ge1
  obtain ⟨hL0, hL0_ord, hL0_le, hL0_ge⟩ := gap.exists_hadamard_order (Real.sqrt (2 * (t : ℝ))) hsqrt2t_ge
  have hL_ge_hL0 : (hL0 : ℝ) ≤ (blockL t : ℝ) :=
    Nat.cast_le.mpr (hL_spec.2.2 hL0 hL0_ord hL0_le)
  have hL_le : (blockL t : ℝ) ≤ Real.sqrt (2 * (t : ℝ)) := hL_spec.2.1
  have hrpow18 : (Real.sqrt (2 * (t : ℝ))) ^ ((1 : ℝ) / 4) =
      (2 : ℝ) ^ ((1 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num) (le_of_lt ht_pos)]
    norm_num
  have hL_gap : |(blockL t : ℝ) - Real.sqrt (2 * (t : ℝ))| ≤
      gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [abs_le]
    constructor
    · rw [hrpow18] at hL0_ge; linarith
    · have : 0 ≤ gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8) := by positivity
      linarith
  have hL_half : Real.sqrt (2 * (t : ℝ)) / 2 ≤ (blockL t : ℝ) := by
    have hpow38 : 2 * gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) / Real.sqrt 2 ≤ (t : ℝ) ^ ((3 : ℝ) / 8) := by
      have := hY1 (t : ℝ) ht_Y1; linarith
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : 2 * gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ Real.sqrt 2 * (t : ℝ) ^ ((3 : ℝ) / 8) := by
      have := (div_le_iff₀ hsqrt2_pos).mp hpow38; linarith
    have hmul2 : 2 * gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8) ≤
        Real.sqrt 2 * ((t : ℝ) ^ ((3 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8)) := by
      have hpos18 : 0 ≤ (t : ℝ) ^ ((1 : ℝ) / 8) := by positivity
      nlinarith
    have hcombine : (t : ℝ) ^ ((3 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8) = Real.sqrt (t : ℝ) := by
      rw [← Real.rpow_add ht_pos, Real.sqrt_eq_rpow]; norm_num
    rw [hcombine, ← Real.sqrt_mul (by norm_num)] at hmul2
    have hlo : Real.sqrt (2 * (t : ℝ)) - gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8) ≤
        (blockL t : ℝ) := by linarith [(abs_le.mp hL_gap).1]
    linarith
  have hL_pos : (0 : ℝ) < (blockL t : ℝ) := by
    have : 0 < Real.sqrt (2 * (t : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    linarith
  -- Lower bound `x = 4t / (m L) ≥ (1/10) t^(7/16)`.
  have hx_ge_pow : (1 : ℝ) / 10 * (t : ℝ) ^ ((7 : ℝ) / 16) ≤ targetX t := by
    unfold targetX
    rw [le_div_iff₀ (mul_pos hm_pos hL_pos)]
    have hmL : (numPartitions t : ℝ) * (blockL t : ℝ) ≤
        17 * (t : ℝ) ^ ((1 : ℝ) / 16) * Real.sqrt (2 * (t : ℝ)) :=
      mul_le_mul hm_pow hL_le (le_of_lt hL_pos) (by positivity)
    have hsqrt2 : Real.sqrt (2 * (t : ℝ)) = Real.sqrt 2 * (t : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num) (t : ℝ), Real.sqrt_eq_rpow (t : ℝ)]
    have hsqrt2_lt : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hpow_comb : (t : ℝ) ^ ((7 : ℝ) / 16) * ((t : ℝ) ^ ((1 : ℝ) / 16) * (t : ℝ) ^ ((1 : ℝ) / 2)) = (t : ℝ) := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; norm_num
    calc (1 : ℝ) / 10 * (t : ℝ) ^ ((7 : ℝ) / 16) * ((numPartitions t : ℝ) * (blockL t : ℝ))
        ≤ (1 : ℝ) / 10 * (t : ℝ) ^ ((7 : ℝ) / 16) * (17 * (t : ℝ) ^ ((1 : ℝ) / 16) * Real.sqrt (2 * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hmL (by positivity)
      _ = (17 / 10 * Real.sqrt 2) *
            ((t : ℝ) ^ ((7 : ℝ) / 16) * ((t : ℝ) ^ ((1 : ℝ) / 16) * (t : ℝ) ^ ((1 : ℝ) / 2))) := by
          rw [hsqrt2]; ring
      _ = (17 / 10 * Real.sqrt 2) * (t : ℝ) := by rw [hpow_comb]
      _ ≤ 4 * (t : ℝ) := by nlinarith [ht_pos]
  -- Show `x ≥ 2 * gap.X₀` (so `x ≥ gap.X₀` and `x / 2 ≤ x - gap.X₀`).
  have hx_ge_2X0 : 2 * gap.X₀ ≤ targetX t := by
    have := hY2 (t : ℝ) ht_Y2; linarith [gap.hX₀]
  have hx_ge_X0 : gap.X₀ ≤ targetX t := by linarith [gap.hX₀]
  have hx_pos : 0 < targetX t := by linarith [gap.hX₀]
  -- Bound `m^2 * (1 + C) * x^(-3/4) < 1 / 4` (which gives both the margin and period separation!).
  have hratio_small :
      (numPartitions t : ℝ) ^ 2 * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4) < targetX t / 4 := by
    -- Equivalently, `4 * m^2 * (1 + C) < x^(3/4)`.
    have hx34 : (1 / 10 : ℝ) ^ ((3 : ℝ) / 4) * (t : ℝ) ^ ((21 : ℝ) / 64) ≤ (targetX t) ^ ((3 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hx_ge_pow (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (le_of_lt ht_pos)] at h1
      norm_num at h1; exact h1
    have h10 : (1 / 10 : ℝ) ≤ (1 / 10 : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : ((1 / 10 : ℝ) ^ (1 : ℝ)) ≤ (1 / 10 : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      simpa using h1
    have hx34' : (1 / 10 : ℝ) * (t : ℝ) ^ ((21 : ℝ) / 64) ≤ (targetX t) ^ ((3 : ℝ) / 4) := by
      have : 0 ≤ (t : ℝ) ^ ((21 : ℝ) / 64) := by positivity
      nlinarith
    have hm2_pow : (numPartitions t : ℝ) ^ 2 ≤ 289 * (t : ℝ) ^ ((8 : ℝ) / 64) := by
      have hsq : (numPartitions t : ℝ) ^ 2 ≤ (17 * (t : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 := by
        nlinarith [hm_pos]
      have hr : ((t : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 = (t : ℝ) ^ ((8 : ℝ) / 64) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht_pos)]; norm_num
      rw [mul_pow, hr] at hsq
      linarith
    have hY3_t := hY3 (t : ℝ) ht_Y3
    -- `4 * 289 * (1 + C) = 1156 * (1 + C) < (1/10) * 4000 * (1 + C) + 1 ≤ (1/10) * t^(13/64)`.
    have hstep1 : 4 * (numPartitions t : ℝ) ^ 2 * (1 + gap.C) < (targetX t) ^ ((3 : ℝ) / 4) := by
      have hpow_add : (t : ℝ) ^ ((8 : ℝ) / 64) * (t : ℝ) ^ ((13 : ℝ) / 64) = (t : ℝ) ^ ((21 : ℝ) / 64) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      have h8pos : 0 < (t : ℝ) ^ ((8 : ℝ) / 64) := Real.rpow_pos_of_pos ht_pos _
      calc 4 * (numPartitions t : ℝ) ^ 2 * (1 + gap.C)
          ≤ 4 * (289 * (t : ℝ) ^ ((8 : ℝ) / 64)) * (1 + gap.C) := by
            have h1 : 4 * (numPartitions t : ℝ) ^ 2 ≤ 4 * (289 * (t : ℝ) ^ ((8 : ℝ) / 64)) := by linarith
            exact mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = (1156 * (1 + gap.C)) * (t : ℝ) ^ ((8 : ℝ) / 64) := by ring
        _ < ((1 / 10 : ℝ) * (t : ℝ) ^ ((13 : ℝ) / 64)) * (t : ℝ) ^ ((8 : ℝ) / 64) := by
            apply mul_lt_mul_of_pos_right _ h8pos
            linarith [hC]
        _ = (1 / 10 : ℝ) * (t : ℝ) ^ ((21 : ℝ) / 64) := by rw [← hpow_add]; ring
        _ ≤ (targetX t) ^ ((3 : ℝ) / 4) := hx34'
    have hx14_pos : 0 < (targetX t) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
    have hmul := mul_lt_mul_of_pos_right hstep1 hx14_pos
    have hcomb : (targetX t) ^ ((3 : ℝ) / 4) * (targetX t) ^ ((1 : ℝ) / 4) = targetX t := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [hcomb] at hmul
    linarith
  -- Deduce the margin `m * (1 + C) * x^(1/4) ≤ x / 2 ≤ x - gap.X₀`.
  have hm_ge1 : (1 : ℝ) ≤ (numPartitions t : ℝ) := by exact_mod_cast (by omega : 1 ≤ numPartitions t)
  have hmargin_half : (numPartitions t : ℝ) * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4) ≤ targetX t / 2 := by
    have h1 : (numPartitions t : ℝ) ≤ (numPartitions t : ℝ) ^ 2 := by nlinarith
    have h2 : 0 ≤ (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4) := by positivity
    nlinarith [hratio_small]
  have hmargin : (numPartitions t : ℝ) * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4) ≤ targetX t - gap.X₀ := by
    linarith
  -- Apply `topHadamardOrders_step`.
  have hK_all := topHadamardOrders_step gap hx_ge_X0 hmargin
  have hm_sub_lt : numPartitions t - 1 < numPartitions t := by omega
  have hKmin_spec := hK_all (numPartitions t - 1) hm_sub_lt
  have hKmin_ge : targetX t - (numPartitions t : ℝ) * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4) ≤
      (blockKMin t : ℝ) := by
    have h := hKmin_spec.2.2.1
    have hsub : ((numPartitions t - 1 + 1 : ℕ) : ℝ) = (numPartitions t : ℝ) := by
      have : numPartitions t - 1 + 1 = numPartitions t := by omega
      rw [this]
    rw [hsub] at h
    exact h
  have hKmin_half : targetX t / 2 ≤ (blockKMin t : ℝ) := by linarith
  -- Period separation: no `1 ≤ j ≤ 2t` is divisible by two distinct `P_i`.
  have hperiod_sep : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * t → ∀ i₁ < numPartitions t, ∀ i₂ < numPartitions t,
      blockP t i₁ ∣ j → blockP t i₂ ∣ j → i₁ = i₂ := by
    intro j hj1 hj2 i₁ hi₁ i₂ hi₂ hd₁ hd₂
    by_contra hne
    -- WLOG `i₁ < i₂`, so `K_{i₂} < K_{i₁}` and `P_{i₂} < P_{i₁}`.
    suffices hsym : ∀ a < numPartitions t, ∀ b < numPartitions t, a < b →
        blockP t a ∣ j → blockP t b ∣ j → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsym i₁ hi₁ i₂ hi₂ hlt hd₁ hd₂
      · exact hsym i₂ hi₂ i₁ hi₁ hgt hd₂ hd₁
    intro a ha b hb hab hda hdb
    rcases hda with ⟨q1, hq1⟩
    rcases hdb with ⟨q2, hq2⟩
    have hKb_lt_Ka : blockK t b < blockK t a := (hK_all b hb).2.2.2 a hab
    have hL_pos_nat : 0 < blockL t := hL_spec.1.1
    have hPb_lt_Pa : blockP t b < blockP t a := Nat.mul_lt_mul_of_pos_left hKb_lt_Ka hL_pos_nat
    have hq1_pos : 0 < q1 := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hq1; omega
    have hq1_lt_q2 : q1 < q2 := by
      by_contra hle; push_neg at hle
      have h1 : blockP t b * q2 < blockP t a * q1 :=
        calc blockP t b * q2 ≤ blockP t b * q1 := Nat.mul_le_mul_left _ hle
          _ < blockP t a * q1 := Nat.mul_lt_mul_of_pos_right hPb_lt_Pa hq1_pos
      omega
    -- On the other hand, `1 ≤ q2 - q1 = j / P_b - j / P_a ≤ 2t (K_a - K_b) / (L K_a K_b) < 1`.
    have hdiff_ge1 : (1 : ℝ) ≤ (q2 : ℝ) - (q1 : ℝ) := by
      have : q1 + 1 ≤ q2 := hq1_lt_q2
      have : (q1 : ℝ) + 1 ≤ (q2 : ℝ) := by exact_mod_cast this
      linarith
    have hKa_ge : targetX t / 2 ≤ (blockK t a : ℝ) := by
      have hle : blockKMin t ≤ blockK t a := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((hK_all (numPartitions t - 1) hm_sub_lt).2.2.2 a hlt)
      have : (blockKMin t : ℝ) ≤ (blockK t a : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hKb_ge : targetX t / 2 ≤ (blockK t b : ℝ) := by
      have hle : blockKMin t ≤ blockK t b := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hb) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((hK_all (numPartitions t - 1) hm_sub_lt).2.2.2 b hlt)
      have : (blockKMin t : ℝ) ≤ (blockK t b : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hKa_pos : (0 : ℝ) < (blockK t a : ℝ) := by linarith
    have hKb_pos : (0 : ℝ) < (blockK t b : ℝ) := by linarith
    have hKa_le : (blockK t a : ℝ) ≤ targetX t := (hK_all a ha).2.1
    have hKb_ge_min : (blockKMin t : ℝ) ≤ (blockK t b : ℝ) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hb) with rfl | hlt
      · exact le_rfl
      · exact Nat.cast_le.mpr (le_of_lt ((hK_all (numPartitions t - 1) hm_sub_lt).2.2.2 b hlt))
    have hgap_ab : (blockK t a : ℝ) - (blockK t b : ℝ) ≤
        (numPartitions t : ℝ) * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4) := by
      linarith
    have hPa_pos : (0 : ℝ) < (blockP t a : ℝ) := by
      unfold blockP; push_cast; exact mul_pos hL_pos hKa_pos
    have hPb_pos : (0 : ℝ) < (blockP t b : ℝ) := by
      unfold blockP; push_cast; exact mul_pos hL_pos hKb_pos
    have hq_diff : (q2 : ℝ) - (q1 : ℝ) =
        (j : ℝ) * ((blockK t a : ℝ) - (blockK t b : ℝ)) /
          ((blockL t : ℝ) * (blockK t a : ℝ) * (blockK t b : ℝ)) := by
      have hq1_r : (j : ℝ) = (blockL t : ℝ) * (blockK t a : ℝ) * (q1 : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hq1
        unfold blockP at this; push_cast at this; linarith
      have hq2_r : (j : ℝ) = (blockL t : ℝ) * (blockK t b : ℝ) * (q2 : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hq2
        unfold blockP at this; push_cast at this; linarith
      have hLne : (blockL t : ℝ) ≠ 0 := ne_of_gt hL_pos
      have hKane : (blockK t a : ℝ) ≠ 0 := ne_of_gt hKa_pos
      have hKbne : (blockK t b : ℝ) ≠ 0 := ne_of_gt hKb_pos
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero hLne hKane) hKbne)]
      calc ((q2 : ℝ) - (q1 : ℝ)) * ((blockL t : ℝ) * (blockK t a : ℝ) * (blockK t b : ℝ))
          = ((blockL t : ℝ) * (blockK t b : ℝ) * (q2 : ℝ)) * (blockK t a : ℝ) -
            ((blockL t : ℝ) * (blockK t a : ℝ) * (q1 : ℝ)) * (blockK t b : ℝ) := by ring
        _ = (j : ℝ) * (blockK t a : ℝ) - (j : ℝ) * (blockK t b : ℝ) := by rw [← hq1_r, ← hq2_r]
        _ = (j : ℝ) * ((blockK t a : ℝ) - (blockK t b : ℝ)) := by ring
    have hj_le : (j : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hj2
    have hnum_le : (j : ℝ) * ((blockK t a : ℝ) - (blockK t b : ℝ)) ≤
        2 * (t : ℝ) * ((numPartitions t : ℝ) * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4)) :=
      mul_le_mul hj_le hgap_ab (by linarith [Nat.cast_le (α := ℝ).mpr (le_of_lt hKb_lt_Ka)]) (by positivity)
    have hden_ge : (blockL t : ℝ) * (targetX t / 2) * (targetX t / 2) ≤
        (blockL t : ℝ) * (blockK t a : ℝ) * (blockK t b : ℝ) := by
      have h1 : (targetX t / 2) * (targetX t / 2) ≤ (blockK t a : ℝ) * (blockK t b : ℝ) :=
        mul_le_mul hKa_ge hKb_ge (by positivity) (by linarith)
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos)
    have hL_x : (blockL t : ℝ) * targetX t = 4 * (t : ℝ) / (numPartitions t : ℝ) := by
      unfold targetX; field_simp [ne_of_gt hL_pos, ne_of_gt hm_pos]
    have hden_eq : (blockL t : ℝ) * (targetX t / 2) * (targetX t / 2) =
        (t : ℝ) * targetX t / (numPartitions t : ℝ) := by
      have : (blockL t : ℝ) * (targetX t / 2) * (targetX t / 2) =
          ((blockL t : ℝ) * targetX t) * (targetX t / 4) := by ring
      rw [this, hL_x]; ring
    have hlt_one : (q2 : ℝ) - (q1 : ℝ) < 1 := by
      rw [hq_diff, div_lt_one (by positivity)]
      calc (j : ℝ) * ((blockK t a : ℝ) - (blockK t b : ℝ))
          ≤ 2 * (t : ℝ) * ((numPartitions t : ℝ) * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4)) := hnum_le
        _ < (t : ℝ) * targetX t / (numPartitions t : ℝ) := by
            rw [lt_div_iff₀ hm_pos]
            have : 2 * (t : ℝ) * ((numPartitions t : ℝ) * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4)) *
                (numPartitions t : ℝ) =
                2 * (t : ℝ) * ((numPartitions t : ℝ) ^ 2 * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4)) := by ring
            rw [this]
            have h1 := mul_lt_mul_of_pos_left hratio_small (mul_pos (by norm_num : (0 : ℝ) < 2) ht_pos)
            have h2 : 2 * (t : ℝ) * (targetX t / 4) = (t : ℝ) * targetX t / 2 := by ring
            have h3 : (t : ℝ) * targetX t / 2 < (t : ℝ) * targetX t := by
              have : 0 < (t : ℝ) * targetX t := mul_pos ht_pos hx_pos
              linarith
            linarith
        _ = (blockL t : ℝ) * (targetX t / 2) * (targetX t / 2) := hden_eq.symm
        _ ≤ (blockL t : ℝ) * (blockK t a : ℝ) * (blockK t b : ℝ) := hden_ge
    linarith
  -- Show `2 * L ≤ P_min` (i.e. `2 ≤ K_*`).
  have h2L_le_Pmin : 2 * blockL t ≤ blockPMin t := by
    unfold blockPMin
    have hKmin_ge2 : 2 ≤ blockKMin t := by
      have h1 : (2 : ℝ) ≤ (blockKMin t : ℝ) := by
        have hY2_t := hY2 (t : ℝ) ht_Y2
        linarith [gap.hX₀, hx_ge_pow, hKmin_half]
      exact_mod_cast h1
    rw [mul_comm]
    exact Nat.mul_le_mul_left (blockL t) hKmin_ge2
  have hKmin_le : (blockKMin t : ℝ) ≤ targetX t := hKmin_spec.2.1
  refine ⟨hm2, hL_spec.1, fun i hi => (hK_all i hi).1, fun i hi j hj => (hK_all i hi).2.2.2 j hj,
    fun i hi => ⟨?_, (hK_all i hi).2.1⟩, hL_gap, ⟨by linarith, by linarith⟩,
    hL_half, hL_le, hx_ge_pow, hKmin_half, hperiod_sep, h2L_le_Pmin⟩
  · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with rfl | hlt
    · exact le_rfl
    · exact le_of_lt ((hK_all (numPartitions t - 1) hm_sub_lt).2.2.2 i hlt)

/-! ### 5. Lemma 1: Asymptotic Limits `m K_* / √t → 2 √2` and `P_min / (4t / m) → 1` -/

/-- **Lemma 1 (Asymptotic Part 1):** `P_min / (4t / m) → 1` as `t → ∞`. -/
theorem lemma1_Pmin_asymp (gap : HadamardGapInput) :
    Tendsto (fun t : ℕ => (blockPMin t : ℝ) / (4 * (t : ℝ) / (numPartitions t : ℝ)))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀3, hquant⟩ := lemma1_quantitative gap
  obtain ⟨Y, _, hY⟩ := exists_rpow_ge (p := (17 : ℝ) / 64) (by norm_num)
    (200 * (1 + gap.C) / ε + 1)
  refine ⟨max T₀ (Nat.ceil Y), fun t ht => ?_⟩
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have htY : Y ≤ (t : ℝ) := le_trans (Nat.le_ceil Y) (by exact_mod_cast (le_trans (le_max_right _ _) ht))
  have ht3 : 3 ≤ t := le_trans hT₀3 htT₀
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  obtain ⟨hm2, hL_ord, _, _, _, _, ⟨hxK_nonneg, hxK_le⟩, hL_half, hL_le, hx_pow, _, _, _⟩ := hquant t htT₀
  obtain ⟨_, _, _, hm_pow⟩ := numPartitions_bounds ht3
  have hL_pos : (0 : ℝ) < (blockL t : ℝ) := Nat.cast_pos.mpr hL_ord.1
  have hm_pos : (0 : ℝ) < (numPartitions t : ℝ) := by exact_mod_cast (by omega : 0 < numPartitions t)
  have hx_pos : 0 < targetX t := by
    have : 0 < (1 : ℝ) / 10 * (t : ℝ) ^ ((7 : ℝ) / 16) := by positivity
    linarith
  -- Note `P_min / (4t / m) = K_* / x`.
  have hratio_eq : (blockPMin t : ℝ) / (4 * (t : ℝ) / (numPartitions t : ℝ)) =
      (blockKMin t : ℝ) / targetX t := by
    unfold blockPMin targetX
    push_cast
    field_simp [ne_of_gt hL_pos, ne_of_gt hm_pos, ne_of_gt ht_pos]
  rw [Real.dist_eq, hratio_eq]
  have hsub : |(blockKMin t : ℝ) / targetX t - 1| = (targetX t - (blockKMin t : ℝ)) / targetX t := by
    have h1 : (blockKMin t : ℝ) / targetX t - 1 = -((targetX t - (blockKMin t : ℝ)) / targetX t) := by
      field_simp [ne_of_gt hx_pos]; ring
    rw [h1, abs_neg, abs_of_nonneg (div_nonneg hxK_nonneg (le_of_lt hx_pos))]
  rw [hsub, div_lt_iff₀ hx_pos]
  -- Show `m * (1 + C) * x^(1/4) < ε * x`, i.e. `m * (1 + C) < ε * x^(3/4)`.
  have hx34 : (1 / 10 : ℝ) * (t : ℝ) ^ ((21 : ℝ) / 64) ≤ (targetX t) ^ ((3 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hx_pow (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (le_of_lt ht_pos)] at h1
    norm_num at h1
    have h10 : (1 / 10 : ℝ) ≤ (1 / 10 : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : (1 / 10 : ℝ) ^ (1 : ℝ) ≤ (1 / 10 : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      simpa using h1
    have : 0 ≤ (t : ℝ) ^ ((21 : ℝ) / 64) := by positivity
    nlinarith
  have hstep : (numPartitions t : ℝ) * (1 + gap.C) < ε * (targetX t) ^ ((3 : ℝ) / 4) := by
    have hpow_add : (t : ℝ) ^ ((4 : ℝ) / 64) * (t : ℝ) ^ ((17 : ℝ) / 64) = (t : ℝ) ^ ((21 : ℝ) / 64) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have h4eq : (t : ℝ) ^ ((1 : ℝ) / 16) = (t : ℝ) ^ ((4 : ℝ) / 64) := by congr 1; norm_num
    have h4pos : 0 < (t : ℝ) ^ ((4 : ℝ) / 64) := Real.rpow_pos_of_pos ht_pos _
    have hYt := hY (t : ℝ) htY
    have hC : 0 < gap.C := gap.hC
    calc (numPartitions t : ℝ) * (1 + gap.C)
        ≤ (17 * (t : ℝ) ^ ((4 : ℝ) / 64)) * (1 + gap.C) := by rw [← h4eq]; nlinarith
      _ = (17 * (1 + gap.C)) * (t : ℝ) ^ ((4 : ℝ) / 64) := by ring
      _ < (ε * (1 / 10 : ℝ) * (t : ℝ) ^ ((17 : ℝ) / 64)) * (t : ℝ) ^ ((4 : ℝ) / 64) := by
          apply mul_lt_mul_of_pos_right _ h4pos
          have : 200 * (1 + gap.C) < ε * (t : ℝ) ^ ((17 : ℝ) / 64) := by
            have h1 := (div_lt_iff₀ hε).mp (by linarith : 200 * (1 + gap.C) / ε < (t : ℝ) ^ ((17 : ℝ) / 64))
            linarith
          linarith
      _ = ε * ((1 / 10 : ℝ) * (t : ℝ) ^ ((21 : ℝ) / 64)) := by
          rw [← hpow_add]; ring
      _ ≤ ε * (targetX t) ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hx34 (le_of_lt hε)
  have hx14_pos : 0 < (targetX t) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
  have hmul := mul_lt_mul_of_pos_right hstep hx14_pos
  have hcomb : (targetX t) ^ ((3 : ℝ) / 4) * (targetX t) ^ ((1 : ℝ) / 4) = targetX t := by
    rw [← Real.rpow_add hx_pos]; norm_num
  calc targetX t - (blockKMin t : ℝ)
      ≤ (numPartitions t : ℝ) * (1 + gap.C) * (targetX t) ^ ((1 : ℝ) / 4) := hxK_le
    _ < ε * (targetX t) ^ ((3 : ℝ) / 4) * (targetX t) ^ ((1 : ℝ) / 4) := hmul
    _ = ε * targetX t := by rw [mul_assoc, hcomb]

/-- **Lemma 1 (Asymptotic Part 2):** `L / √(2t) → 1` as `t → ∞`. -/
lemma lemma1_L_asymp (gap : HadamardGapInput) :
    Tendsto (fun t : ℕ => (blockL t : ℝ) / Real.sqrt (2 * (t : ℝ))) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, _, hquant⟩ := lemma1_quantitative gap
  obtain ⟨Y, _, hY⟩ := exists_rpow_ge (p := (3 : ℝ) / 8) (by norm_num)
    (gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) / (ε * Real.sqrt 2) + 1)
  refine ⟨max T₀ (Nat.ceil Y), fun t ht => ?_⟩
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have htY : Y ≤ (t : ℝ) := le_trans (Nat.le_ceil Y) (by exact_mod_cast (le_trans (le_max_right _ _) ht))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (1 : ℝ) ≤ (t : ℝ) := by
      have : 3 ≤ t := by
        obtain ⟨_, h3, _⟩ := lemma1_quantitative gap
        -- use `T₀ ≥ 3`
        omega
      exact_mod_cast (by omega : 1 ≤ t)
    linarith
  obtain ⟨_, _, _, _, _, hL_gap, _, _, _, _, _, _, _⟩ := hquant t htT₀
  have hsqrt_pos : 0 < Real.sqrt (2 * (t : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.dist_eq]
  have h1 : (blockL t : ℝ) / Real.sqrt (2 * (t : ℝ)) - 1 =
      ((blockL t : ℝ) - Real.sqrt (2 * (t : ℝ))) / Real.sqrt (2 * (t : ℝ)) := by
    field_simp [ne_of_gt hsqrt_pos]
  rw [h1, abs_div, abs_of_pos hsqrt_pos, div_lt_iff₀ hsqrt_pos]
  have hsqrt_eq : Real.sqrt (2 * (t : ℝ)) = Real.sqrt 2 * (t : ℝ) ^ ((3 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [Real.sqrt_mul (by norm_num) (t : ℝ), Real.sqrt_eq_rpow (t : ℝ), mul_assoc, ← Real.rpow_add ht_pos]
    congr 2; norm_num
  have hYt := hY (t : ℝ) htY
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgt : gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) < ε * Real.sqrt 2 * (t : ℝ) ^ ((3 : ℝ) / 8) := by
    have h2 := (div_lt_iff₀ (mul_pos hε hsqrt2_pos)).mp (by linarith :
      gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) / (ε * Real.sqrt 2) < (t : ℝ) ^ ((3 : ℝ) / 8))
    linarith
  have h18_pos : 0 < (t : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos ht_pos _
  calc |(blockL t : ℝ) - Real.sqrt (2 * (t : ℝ))|
      ≤ gap.C * (2 : ℝ) ^ ((1 : ℝ) / 8) * (t : ℝ) ^ ((1 : ℝ) / 8) := hL_gap
    _ < (ε * Real.sqrt 2 * (t : ℝ) ^ ((3 : ℝ) / 8)) * (t : ℝ) ^ ((1 : ℝ) / 8) :=
        mul_lt_mul_of_pos_right hgt h18_pos
    _ = ε * Real.sqrt (2 * (t : ℝ)) := by rw [hsqrt_eq]; ring

/-- **Lemma 1 (Asymptotic Part 3):** `m * K_* / √t → 2 √2` as `t → ∞`. -/
theorem lemma1_mKmin_asymp (gap : HadamardGapInput) :
    Tendsto (fun t : ℕ => ((numPartitions t : ℝ) * (blockKMin t : ℝ)) / Real.sqrt (t : ℝ))
      atTop (nhds (2 * Real.sqrt 2)) := by
  have hP := lemma1_Pmin_asymp gap
  have hL := lemma1_L_asymp gap
  have hdiv : Tendsto (fun t : ℕ =>
      (2 * Real.sqrt 2) *
        ((blockPMin t : ℝ) / (4 * (t : ℝ) / (numPartitions t : ℝ))) /
        ((blockL t : ℝ) / Real.sqrt (2 * (t : ℝ))))
      atTop (nhds ((2 * Real.sqrt 2) * 1 / 1)) := by
    exact (tendsto_const_nhds.mul hP).div hL (by norm_num)
  simp only [mul_one, div_one] at hdiv
  refine hdiv.congr' ?_
  obtain ⟨T₀, hT₀3, hquant⟩ := lemma1_quantitative gap
  filter_upwards [Filter.eventually_ge_atTop T₀] with t ht
  obtain ⟨hm2, hL_ord, _, _, _, _, _, _, _, _, _, _, _⟩ := hquant t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 3 ≤ t := le_trans hT₀3 ht
    positivity
  have hL_pos : (0 : ℝ) < (blockL t : ℝ) := Nat.cast_pos.mpr hL_ord.1
  have hm_pos : (0 : ℝ) < (numPartitions t : ℝ) := by exact_mod_cast (by omega : 0 < numPartitions t)
  have hsqrt_t : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have hsqrt2 : Real.sqrt (2 * (t : ℝ)) = Real.sqrt 2 * Real.sqrt (t : ℝ) := Real.sqrt_mul (by norm_num) _
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqt : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  unfold blockPMin
  push_cast
  rw [hsqrt2]
  field_simp [ne_of_gt hL_pos, ne_of_gt hm_pos, ne_of_gt ht_pos, ne_of_gt hsqrt_t,
    ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num))]
  rw [hsq2, hsqt]; ring

end InfoTheory.PaperProofs.HammingWeightSquareRoot
