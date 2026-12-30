import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-! Exact rational comparisons for the nonasymptotic BEC cost in Theorem 1(c). -/

open InfoTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem log2_le_on_pos {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_nonneg (by norm_num))

private theorem log2_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))

theorem bec_inverse_contraction_log_lt :
    1 / log2 (1 / Real.sqrt (7/8 : ℝ)) < 10.383 := by
  have hnum := Solutions.RelayChannelSupport.ChongMotani.artanh_log_lower
    (by norm_num : 0 ≤ (1/15 : ℝ)) (by norm_num : (1/15 : ℝ) < 1)
  rw [show (1 + (1/15 : ℝ)) / (1 - (1/15 : ℝ)) = 8/7 by norm_num] at hnum
  have hden := Real.log_two_lt_d9
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < Real.log (8/7 : ℝ) := Real.log_pos (by norm_num)
  have hrew : log2 (1 / Real.sqrt (7/8 : ℝ)) = Real.log (8/7 : ℝ) / (2 * Real.log 2) := by
    unfold log2
    rw [one_div, Real.log_inv, Real.log_sqrt (by norm_num),
      show (7/8 : ℝ) = (8/7 : ℝ)⁻¹ by norm_num, Real.log_inv]
    field_simp
  rw [hrew]
  have hpos : 0 < Real.log (8/7 : ℝ) / (2 * Real.log 2) :=
    div_pos hp (mul_pos (by norm_num) hl)
  apply (div_lt_iff₀ hpos).2
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hl)).2
  nlinarith only [hnum, hden]

private theorem log2_ten_thirds_lt : log2 (10/3 : ℝ) < 1.74 := by
  have hlog := Solutions.RelayChannelSupport.ChongMotani.artanh_log_upper
    (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num : (1/4 : ℝ) < 1)
  rw [show (1 + (1/4 : ℝ)) / (1 - (1/4 : ℝ)) = 5/3 by norm_num] at hlog
  unfold log2
  rw [show (10/3 : ℝ) = (5/3) * 2 by norm_num,
    Real.log_mul (by norm_num : (5/3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  linarith only [hlog, Real.log_two_gt_d9]

/-- Including the mixed-block cost of at most N/4, the exact ceiling choices
fit the printed cost per coordinate in Theorem 1(c). -/
theorem bec_depth_cost_perCoordinate {m f : ℝ} (hm : 2 ≤ m) (hf : 1 ≤ f) :
    let M := m+f+2
    let s₂ := ⌈12 * log2 (2*M)⌉₊
    let s₁ := ⌈(s₂ + 2 + 2 * log2 (2*m)) / log2 (1 / Real.sqrt (7/8 : ℝ))⌉₊
    (s₁ : ℝ) + s₂ + 1/4 ≤ 158 * log2 (m+f) + 292 := by
  let M := m+f+2
  let D := log2 (1 / Real.sqrt (7/8 : ℝ))
  let L := log2 (2*M)
  let R := log2 (2*m)
  let s₂ := ⌈12 * L⌉₊
  let s₁ := ⌈((s₂:ℝ) + 2 + 2 * R) / D⌉₊
  change (s₁ : ℝ) + s₂ + 1/4 ≤ 158 * log2 (m+f) + 292
  have hL : 0 < L := log2_pos_of_one_lt (by dsimp [M]; linarith)
  have hR : 0 < R := log2_pos_of_one_lt (by linarith)
  have hV : 0 < log2 (m+f) := log2_pos_of_one_lt (by linarith)
  have hD : 0 < D := by
    apply log2_pos_of_one_lt
    apply (lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 7/8))).2
    simpa using (Real.sqrt_lt' (x := (7/8 : ℝ)) (show (0:ℝ) < 1 by norm_num)).mpr (by norm_num)
  have h₂ : (s₂ : ℝ) ≤ 12 * L + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * L)).le
  have hnon : 0 ≤ (s₂:ℝ) + 2 + 2 * R := by positivity
  have h₁ : (s₁ : ℝ) ≤ 10.383 * ((s₂:ℝ) + 2 + 2 * R) + 1 := by
    refine (Nat.ceil_lt_add_one (div_nonneg hnon hD.le)).le.trans ?_
    have hC : 1 / D ≤ 10.383 := bec_inverse_contraction_log_lt.le
    rw [div_eq_mul_one_div, mul_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hC hnon) 1
  have hL' : L ≤ log2 (m+f) + 1.74 := by
    have h := log2_le_on_pos (by dsimp [M]; linarith : 0 < 2*M)
       (by dsimp [M]; linarith : 2*M ≤ (10/3)*(m+f))
    rw [Bridge.log2_mul_pos (by norm_num : (0:ℝ)<10/3) (by linarith : 0 < m+f)] at h
    linarith only [h, log2_ten_thirds_lt]
  have hR' : R ≤ log2 (m+f) + 1 := by
    have h := log2_le_on_pos (by linarith : 0 < 2*m) (by linarith : 2*m ≤ 2*(m+f))
    rw [Bridge.log2_mul_pos (by norm_num : (0:ℝ)<2) (by linarith : 0 < m+f)] at h
    have htwo : log2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    linarith only [h, htwo]
  linarith only [h₂,h₁,hL',hR',hV]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
