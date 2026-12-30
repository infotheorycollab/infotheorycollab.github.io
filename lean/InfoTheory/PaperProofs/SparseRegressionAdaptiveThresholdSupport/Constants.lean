import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Cascade
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Kernel-checked enclosures for the table of transition constants, and Lemma 4(b) in Lambert form. -/

open Real Set Filter
open scoped Topology

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

/-- Lemma 4(b): for `0 < H' < 1/e` the recursion `x_{r+1} = H' e^{x_r}`, `x_0 = 0`, increases strictly to
`-W₀(-H') ∈ (0,1)`, the only solution of `x = H' e^x` in `(0,1)`. -/
theorem cascade_stalls_at_lambert {H : ℝ} (hH₀ : 0 < H) (hH : H < (exp 1)⁻¹) (x : ℕ → ℝ) (hx₀ : x 0 = 0)
    (hstep : ∀ r, x (r+1) = H * exp (x r)) :
    let s := -principalLambertOnNegative (-H)
    s ∈ Ioo 0 1 ∧ s = H * exp s ∧ (∀ u ∈ Ioo (0:ℝ) 1, u = H * exp u → u = s) ∧ StrictMono x ∧
      Tendsto x atTop (𝓝 s) := by
  obtain ⟨s, hs, hfix, hm, _, hlim⟩ := cascade_stalls hH₀ hH x hx₀ hstep
  have he : -principalLambertOnNegative (-H) = s := by
    rw [principalLambertOnNegative_fixedPoint ⟨hs.1.le, hs.2.le⟩ hfix, neg_neg]
  intro s'
  change -principalLambertOnNegative (-H) ∈ Ioo 0 1 ∧ _
  rw [show s' = s from he, he]
  exact ⟨hs, hfix, fun u hu hu' => (cascade_unique_fixedPoint hH₀ hH).unique ⟨hu, hu'⟩ ⟨hs, hfix⟩, hm, hlim⟩

/-- `Δ(H(c)) = (c_* - c)/2` for `c ∈ [-ln(4π), c_*]`. -/
theorem cascadeIncrement_parameter {c : ℝ} (hc : -log (4*π) ≤ c) :
    cascadeIncrement (cascadeParameter c) = (criticalConstant - c)/2 := by
  have h : cascadeParameter c ≤ 1 := by
    rw [cascadeParameter_eq_exp, exp_le_one_iff]; unfold criticalConstant; linarith
  unfold cascadeIncrement
  rw [if_pos h, cascadeParameter_eq_exp, log_exp]; ring

theorem cascadeParameter_offset (d : ℝ) : cascadeParameter (criticalConstant + d) = exp (-1 - d/2) := by
  rw [cascadeParameter_eq_exp]; congr 1; ring

/-- Rational enclosure of `exp` on `[-1,1]` from thirteen Taylor terms. -/
theorem exp_taylor {x : ℝ} (hx : |x| ≤ 1) :
    |exp x - (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 + x^8/40320 + x^9/362880 +
      x^10/3628800 + x^11/39916800 + x^12/479001600)| ≤ 1/5000000000 := by
  have h := exp_bound hx (n := 13) (by norm_num)
  have h1 : |x|^13 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have h2 : |x|^13 * (1/5782233600 : ℝ) ≤ 1/5000000000 := by nlinarith [pow_nonneg (abs_nonneg x) 13]
  exact h.trans h2

/-- `c_* = 2 - ln(4π) ∈ [-0.531025, -0.531024]`. -/
theorem criticalConstant_mem : criticalConstant ∈ Icc (-0.531025:ℝ) (-0.531024) := by
  have hp : 0 < 4*π := by positivity
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have h3 := pi_gt_d20
  have h4 := pi_lt_d20
  have hsplit (u : ℝ) : exp (2 + u) = exp 1 * exp 1 * exp u := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have hlo : 2.531024 ≤ log (4*π) := by
    rw [le_log_iff_exp_le hp, show (2.531024:ℝ) = 2 + 0.531024 by norm_num, hsplit]
    have h5 := abs_le.mp (exp_taylor (x := 0.531024) (by norm_num))
    have h6 : exp (0.531024:ℝ) ≤ 1.70067293 := by norm_num at h5 ⊢; linarith [h5.2]
    have h7 : exp 1 * exp 1 ≤ 2.7182818286 * 2.7182818286 :=
      mul_le_mul h2.le h2.le (exp_pos 1).le (by norm_num)
    calc _ ≤ (2.7182818286 * 2.7182818286) * 1.70067293 := mul_le_mul h7 h6 (exp_pos _).le (by norm_num)
      _ ≤ 4 * 3.14159265358979323846 := by norm_num
      _ ≤ _ := by linarith
  have hhi : log (4*π) ≤ 2.531025 := by
    rw [log_le_iff_le_exp hp, show (2.531025:ℝ) = 2 + 0.531025 by norm_num, hsplit]
    have h5 := abs_le.mp (exp_taylor (x := 0.531025) (by norm_num))
    have h6 : 1.70067459 ≤ exp (0.531025:ℝ) := by norm_num at h5 ⊢; linarith [h5.1]
    have h7 : 2.7182818283 * 2.7182818283 ≤ exp 1 * exp 1 :=
      mul_le_mul h1.le h1.le (by norm_num) (exp_pos 1).le
    calc 4*π ≤ 4 * 3.14159265358979323847 := by linarith
      _ ≤ (2.7182818283 * 2.7182818283) * 1.70067459 := by norm_num
      _ ≤ _ := mul_le_mul h7 h6 (by norm_num) (by positivity)
  unfold criticalConstant
  constructor <;> linarith

theorem mul_exp_neg_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : x * exp (-x) < y * exp (-y) := by
  have hy₀ : 0 < y := hx.trans_lt hxy
  have h1 : x ≤ y * (1 + (x - y)) := by nlinarith
  have h2 : 1 + (x - y) < exp (x - y) := by
    have := add_one_lt_exp (show x - y ≠ 0 by linarith)
    linarith
  have h3 : x < y * exp (x - y) := h1.trans_lt (mul_lt_mul_of_pos_left h2 hy₀)
  calc x * exp (-x) < y * exp (x - y) * exp (-x) := mul_lt_mul_of_pos_right h3 (exp_pos _)
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

/-- Two sign checks enclose the smaller fixed point. -/
theorem fixedPoint_enclosure {H s lo hi : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hfix : s = H * exp s) (hlo0 : 0 ≤ lo)
    (hlo1 : lo ≤ 1) (hhi0 : 0 ≤ hi) (hhi1 : hi ≤ 1) (hlo : lo < H * exp lo) (hhi : H * exp hi < hi) :
    s ∈ Icc lo hi := by
  have hH : s * exp (-s) = H := by
    conv_lhs => rw [hfix]
    rw [mul_assoc, ← hfix, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  constructor
  · by_contra h
    have h1 := mul_exp_neg_lt hs.1.le (not_le.mp h) hlo1
    rw [hH] at h1
    have h2 := mul_lt_mul_of_pos_right h1 (exp_pos lo)
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h2
    linarith
  · by_contra h
    have h1 := mul_exp_neg_lt hhi0 (not_le.mp h) hs.2.le
    rw [hH] at h1
    have h2 := mul_lt_mul_of_pos_right h1 (exp_pos hi)
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h2
    linarith

/-- The stall point at `c = c_* + d`. -/
def stallPoint (c : ℝ) : ℝ := -principalLambertOnNegative (-cascadeParameter c)

theorem stallPoint_enclosure {d lo hi : ℝ} (hd : 0 < d) (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (hhi0 : 0 ≤ hi)
    (hhi1 : hi ≤ 1) (hlo : lo < exp (-1 - d/2 + lo)) (hhi : exp (-1 - d/2 + hi) < hi) :
    stallPoint (criticalConstant + d) ∈ Icc lo hi := by
  have hc : criticalConstant < criticalConstant + d := by linarith
  have h := cascade_stalls_at_lambert (by unfold cascadeParameter; positivity)
    ((cascadeParameter_subcritical _).mpr hc)
    (fun r => (fun u => cascadeParameter (criticalConstant + d) * exp u)^[r] 0) rfl
    (fun r => Function.iterate_succ_apply' _ _ _)
  refine fixedPoint_enclosure (H := cascadeParameter (criticalConstant + d)) h.1 h.2.1 hlo0 hlo1 hhi0 hhi1 ?_ ?_
  · rw [cascadeParameter_offset, ← exp_add]; exact hlo
  · rw [cascadeParameter_offset, ← exp_add]; exact hhi

/-- Column `c` of the table: shifting the enclosure of `c_*`. -/
theorem table_c (d : ℝ) : criticalConstant + d ∈ Icc (-0.531025 + d) (-0.531024 + d) :=
  ⟨by linarith [criticalConstant_mem.1], by linarith [criticalConstant_mem.2]⟩

/-- Column `H(c)` of the table; the row `d = 0` is `1/e`. -/
theorem table_H :
    cascadeParameter (criticalConstant + (-0.5)) ∈ Icc (0.472366:ℝ) 0.472367 ∧
    cascadeParameter (criticalConstant + (-0.2)) ∈ Icc (0.406569:ℝ) 0.406570 ∧
    cascadeParameter (criticalConstant + (-0.05)) ∈ Icc (0.377192:ℝ) 0.377193 ∧
    cascadeParameter (criticalConstant + 0) ∈ Icc (0.367879:ℝ) 0.367880 ∧
    cascadeParameter (criticalConstant + 0.05) ∈ Icc (0.358796:ℝ) 0.358797 ∧
    cascadeParameter (criticalConstant + 0.2) ∈ Icc (0.332871:ℝ) 0.332872 ∧
    cascadeParameter (criticalConstant + 0.5) ∈ Icc (0.286504:ℝ) 0.286505 := by
  have hsq (u : ℝ) : exp (2*u) = exp u * exp u := by rw [← exp_add]; congr 1; ring
  have small (x lo hi : ℝ) (hx : |x| ≤ 1) (h1 : lo + 1/5000000000 ≤ 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 +
      x^7/5040 + x^8/40320 + x^9/362880 + x^10/3628800 + x^11/39916800 + x^12/479001600)
      (h2 : 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 + x^8/40320 + x^9/362880 + x^10/3628800 +
      x^11/39916800 + x^12/479001600 ≤ hi - 1/5000000000) : exp x ∈ Icc lo hi := by
    have h := abs_le.mp (exp_taylor hx)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have square (u lo hi : ℝ) (hu : exp u ∈ Icc lo hi) (h0 : 0 ≤ lo) (a b : ℝ) (ha : a ≤ lo*lo) (hb : hi*hi ≤ b) :
      exp (2*u) ∈ Icc a b := by
    rw [hsq]
    exact ⟨ha.trans (mul_le_mul hu.1 hu.1 h0 (exp_pos u).le),
      (mul_le_mul hu.2 hu.2 (exp_pos u).le (h0.trans (hu.1.trans hu.2))).trans hb⟩
  simp only [cascadeParameter_offset]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine small _ _ _ ?_ ?_ ?_ <;> norm_num [abs_le]
  · refine small _ _ _ ?_ ?_ ?_ <;> norm_num [abs_le]
  · refine small _ _ _ ?_ ?_ ?_ <;> norm_num [abs_le]
  · refine small _ _ _ ?_ ?_ ?_ <;> norm_num [abs_le]
  · rw [show (-1 - 0.05/2 : ℝ) = 2 * (-0.5125) by norm_num]
    refine square _ 0.5989961 0.5989963 (small _ _ _ ?_ ?_ ?_) ?_ _ _ ?_ ?_ <;> norm_num [abs_le]
  · rw [show (-1 - 0.2/2 : ℝ) = 2 * (-0.55) by norm_num]
    refine square _ 0.5769498 0.5769499 (small _ _ _ ?_ ?_ ?_) ?_ _ _ ?_ ?_ <;> norm_num [abs_le]
  · rw [show (-1 - 0.5/2 : ℝ) = 2 * (-0.625) by norm_num]
    refine square _ 0.5352614 0.5352615 (small _ _ _ ?_ ?_ ?_) ?_ _ _ ?_ ?_ <;> norm_num [abs_le]

/-- `1/e ∈ [0.367879, 0.367880]`. -/
theorem inv_e_mem : (exp 1)⁻¹ ∈ Icc (0.367879:ℝ) 0.367880 := by
  have h := table_H.2.2.2.1
  rw [cascadeParameter_offset] at h
  rw [← exp_neg]; norm_num at h ⊢; exact h

/-- Escaping rows of the table: `Δ(H) = 0.25, 0.10, 0.025` exactly, and tangency at `c_*`. -/
theorem table_escape :
    cascadeIncrement (cascadeParameter (criticalConstant + (-0.5))) = 0.25 ∧
    cascadeIncrement (cascadeParameter (criticalConstant + (-0.2))) = 0.1 ∧
    cascadeIncrement (cascadeParameter (criticalConstant + (-0.05))) = 0.025 ∧
    cascadeIncrement (cascadeParameter criticalConstant) = 0 := by
  have h (d : ℝ) (hd : -2 ≤ d) : cascadeIncrement (cascadeParameter (criticalConstant + d)) = -d/2 := by
    rw [cascadeIncrement_parameter (by unfold criticalConstant; linarith)]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h _ (by norm_num)]; norm_num
  · rw [h _ (by norm_num)]; norm_num
  · rw [h _ (by norm_num)]; norm_num
  · rw [← add_zero criticalConstant, h 0 (by norm_num)]; norm_num

/-- Stalling rows of the table. -/
theorem table_stall :
    stallPoint (criticalConstant + 0.05) ∈ Icc (0.792739:ℝ) 0.792740 ∧
    stallPoint (criticalConstant + 0.2) ∈ Icc (0.616816:ℝ) 0.616817 ∧
    stallPoint (criticalConstant + 0.5) ∈ Icc (0.448782:ℝ) 0.448783 := by
  have lower (x a : ℝ) (hx : |x| ≤ 1) (h1 : a + 1/5000000000 < 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 +
      x^7/5040 + x^8/40320 + x^9/362880 + x^10/3628800 + x^11/39916800 + x^12/479001600) : a < exp x := by
    linarith [(abs_le.mp (exp_taylor hx)).1]
  have upper (x a : ℝ) (hx : |x| ≤ 1) (h1 : 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 + x^8/40320 +
      x^9/362880 + x^10/3628800 + x^11/39916800 + x^12/479001600 < a - 1/5000000000) : exp x < a := by
    linarith [(abs_le.mp (exp_taylor hx)).2]
  refine ⟨stallPoint_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (lower _ _ ?_ ?_) (upper _ _ ?_ ?_), stallPoint_enclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (lower _ _ ?_ ?_) (upper _ _ ?_ ?_), stallPoint_enclosure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (lower _ _ ?_ ?_) (upper _ _ ?_ ?_)⟩ <;> norm_num [abs_le]

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
