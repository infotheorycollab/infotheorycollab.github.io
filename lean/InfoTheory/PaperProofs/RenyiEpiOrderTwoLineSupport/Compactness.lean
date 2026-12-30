import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.EulerLagrange
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences

/-!
# Compactness Toolkit for Lemma 1 (Attainment)

Provides the complete, self-contained analytic machinery for Lemma 1(b,c):
1. Concrete witness density `tentDensity(x) = max 0 (1 - |x|)` establishing `cStar ≤ 9800/9801 < 1`
   and `jConst ≥ 99/140 > 0`.
2. Domination envelope `domEnv(x) = min ((2|x|)⁻¹) (|x|^(-1/2))` and its `L^(4/3)` integrability.
3. Young's convolution inequality `(4/3, 4/3; 2)` via two Cauchy–Schwarz steps and Fubini.
4. Helly's selection theorem for symmetric decreasing sequences dominated by `domEnv`.
5. `L^(4/3)` dominated convergence, `L²` convergence of convolutions, and Fatou's lemma for
   `L¹` and `L²` norms.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set Filter

noncomputable section

/-! ### 1. Tent density witness (`cStar < 1`, `jConst > 0`) -/

/-- Tent density `t(x) = max 0 (1 - |x|)` supported on `[-1, 1]`. -/
def tentDensity (x : ℝ) : ℝ := max 0 (1 - |x|)

lemma tentDensity_cont : Continuous tentDensity :=
  continuous_const.max (continuous_const.sub continuous_abs)

lemma tentDensity_even : IsEvenFn tentDensity := fun x => by
  unfold tentDensity; rw [abs_neg]

lemma tentDensity_nonneg (x : ℝ) : 0 ≤ tentDensity x := le_max_left _ _

lemma tentDensity_eq_zero_of_abs_ge {x : ℝ} (hx : 1 ≤ |x|) : tentDensity x = 0 :=
  max_eq_left (by linarith)

lemma tentDensity_eq_sub_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    tentDensity x = 1 - |x| :=
  max_eq_right (by linarith [abs_le.mpr hx])

lemma isDensity_tent : IsDensity tentDensity := by
  have hind : tentDensity = (Icc (-1 : ℝ) 1).indicator tentDensity := by
    ext x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hgt : 1 ≤ |x| := by
        rw [Set.mem_Icc, not_and_or] at hx
        rcases hx with h | h
        · push Not at h; rw [abs_of_neg (by linarith)]; linarith
        · push Not at h; rw [abs_of_nonneg (by linarith)]; linarith
      exact tentDensity_eq_zero_of_abs_ge hgt
  have hint : Integrable tentDensity volume := by
    rw [hind]
    exact tentDensity_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨tentDensity_cont.aestronglyMeasurable, tentDensity_nonneg, hint, ?_⟩
  rw [hind, integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (tentDensity_cont.intervalIntegrable _ _) (tentDensity_cont.intervalIntegrable _ _)]
  have h1 : ∫ x in (-1 : ℝ)..0, tentDensity x = 1 / 2 := by
    have hcongr : EqOn tentDensity (fun x => 1 + x) (uIcc (-1 : ℝ) 0) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      rw [tentDensity_eq_sub_of_mem_Icc ⟨hx.1, hx.2.trans (by norm_num)⟩, abs_of_nonpos hx.2]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x + x ^ 2 / 2) (f' := fun x : ℝ => 1 + x) (a := -1) (b := 0)
      (fun x _ => by
        have h := (hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)
        convert h using 1
        · ext y; simp
        · norm_num)
      ((by fun_prop : Continuous fun x : ℝ => 1 + x).intervalIntegrable _ _)
    rw [hftc]; norm_num
  have h2 : ∫ x in (0 : ℝ)..1, tentDensity x = 1 / 2 := by
    have hcongr : EqOn tentDensity (fun x => 1 - x) (uIcc (0 : ℝ) 1) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      rw [tentDensity_eq_sub_of_mem_Icc ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩, abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x - x ^ 2 / 2) (f' := fun x : ℝ => 1 - x) (a := 0) (b := 1)
      (fun x _ => by
        have h := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
        convert h using 1
        · ext y; simp
        · norm_num)
      ((by fun_prop : Continuous fun x : ℝ => 1 - x).intervalIntegrable _ _)
    rw [hftc]; norm_num
  linarith

lemma hasFiniteL2_tent : HasFiniteL2 tentDensity := by
  have hind : (fun x => tentDensity x ^ 2) = (Icc (-1 : ℝ) 1).indicator (fun x => tentDensity x ^ 2) := by
    ext x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hgt : 1 ≤ |x| := by
        rw [Set.mem_Icc, not_and_or] at hx
        rcases hx with h | h
        · push Not at h; rw [abs_of_neg (by linarith)]; linarith
        · push Not at h; rw [abs_of_nonneg (by linarith)]; linarith
      rw [tentDensity_eq_zero_of_abs_ge hgt]; norm_num
  rw [HasFiniteL2, memLp_two_iff_integrable_sq tentDensity_cont.aestronglyMeasurable, hind]
  exact (tentDensity_cont.pow 2).integrableOn_Icc.integrable_indicator measurableSet_Icc

lemma l2Sq_tent : l2Sq tentDensity = 2 / 3 := by
  unfold l2Sq
  have hind : (fun x => tentDensity x ^ 2) = (Icc (-1 : ℝ) 1).indicator (fun x => tentDensity x ^ 2) := by
    ext x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hgt : 1 ≤ |x| := by
        rw [Set.mem_Icc, not_and_or] at hx
        rcases hx with h | h
        · push Not at h; rw [abs_of_neg (by linarith)]; linarith
        · push Not at h; rw [abs_of_nonneg (by linarith)]; linarith
      rw [tentDensity_eq_zero_of_abs_ge hgt]; norm_num
  rw [hind, integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      ((by exact tentDensity_cont.pow 2 : Continuous fun x => tentDensity x ^ 2).intervalIntegrable _ _)
      ((by exact tentDensity_cont.pow 2 : Continuous fun x => tentDensity x ^ 2).intervalIntegrable _ _)]
  have h1 : ∫ x in (-1 : ℝ)..0, tentDensity x ^ 2 = 1 / 3 := by
    have hcongr : EqOn (fun x => tentDensity x ^ 2) (fun x => (1 + x) ^ 2) (uIcc (-1 : ℝ) 0) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      dsimp only
      rw [tentDensity_eq_sub_of_mem_Icc ⟨hx.1, hx.2.trans (by norm_num)⟩, abs_of_nonpos hx.2]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (1 + x) ^ 3 / 3) (f' := fun x : ℝ => (1 + x) ^ 2) (a := -1) (b := 0)
      (fun x _ => by
        have h := ((hasDerivAt_pow 3 (1 + x)).comp x ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))).div_const 3
        convert h using 1
        · ext y; simp
        · norm_num)
      ((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ 2).intervalIntegrable _ _)
    rw [hftc]; norm_num
  have h2 : ∫ x in (0 : ℝ)..1, tentDensity x ^ 2 = 1 / 3 := by
    have hcongr : EqOn (fun x => tentDensity x ^ 2) (fun x => (1 - x) ^ 2) (uIcc (0 : ℝ) 1) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      dsimp only
      rw [tentDensity_eq_sub_of_mem_Icc ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩, abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -((1 - x) ^ 3 / 3)) (f' := fun x : ℝ => (1 - x) ^ 2) (a := 0) (b := 1)
      (fun x _ => by
        have h := (((hasDerivAt_pow 3 (1 - x)).comp x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).div_const 3).neg
        convert h using 1
        · ext y; simp
        · norm_num; ring)
      ((by fun_prop : Continuous fun x : ℝ => (1 - x) ^ 2).intervalIntegrable _ _)
    rw [hftc]; norm_num
  linarith

lemma conv_tent_on_Icc01 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    conv tentDensity tentDensity x = 2 / 3 - x ^ 2 + x ^ 3 / 2 := by
  unfold conv
  have hcont : Continuous (fun y => tentDensity y * tentDensity (x - y)) :=
    tentDensity_cont.mul (tentDensity_cont.comp (continuous_const.sub continuous_id))
  have hind : (fun y => tentDensity y * tentDensity (x - y)) =
      (Icc (x - 1) 1).indicator (fun y => tentDensity y * tentDensity (x - y)) := by
    ext y
    by_cases hy : y ∈ Icc (x - 1) 1
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      rw [Set.mem_Icc, not_and_or] at hy
      rcases hy with h1 | h2
      · push Not at h1
        have : 1 ≤ |x - y| := by rw [abs_of_nonneg (by linarith)]; linarith
        rw [tentDensity_eq_zero_of_abs_ge this, mul_zero]
      · push Not at h2
        have : 1 ≤ |y| := by rw [abs_of_nonneg (by linarith)]; linarith
        rw [tentDensity_eq_zero_of_abs_ge this, zero_mul]
  rw [hind, integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hx.1, hx.2])]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := x) (c := 1)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  -- Piece 1: `[x - 1, 0]` where `y ≤ 0` and `x - y ≥ 0`
  have hp1 : ∫ y in (x - 1)..0, tentDensity y * tentDensity (x - y) =
      x * (1 - x) ^ 2 / 2 + (1 - x) ^ 3 / 3 := by
    have hcongr : EqOn (fun y => tentDensity y * tentDensity (x - y))
        (fun y => (1 + y) * (1 - x + y)) (uIcc (x - 1) 0) := by
      intro y hy
      rw [uIcc_of_le (by linarith [hx.2])] at hy
      dsimp only
      rw [tentDensity_eq_sub_of_mem_Icc ⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩,
          tentDensity_eq_sub_of_mem_Icc ⟨by linarith [hx.1, hy.2], by linarith [hy.1]⟩,
          abs_of_nonpos hy.2, abs_of_nonneg (by linarith [hx.1, hy.2])]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => (1 - x) * y + (2 - x) * y ^ 2 / 2 + y ^ 3 / 3)
      (f' := fun y : ℝ => (1 + y) * (1 - x + y)) (a := x - 1) (b := 0)
      (fun y _ => by
        have h := (((hasDerivAt_id y).const_mul (1 - x)).add
          (((hasDerivAt_pow 2 y).const_mul (2 - x)).div_const 2)).add
          ((hasDerivAt_pow 3 y).div_const 3)
        convert h using 1
        · ext y; simp
        · norm_num; ring)
      ((by fun_prop : Continuous fun y : ℝ => (1 + y) * (1 - x + y)).intervalIntegrable _ _)
    rw [hftc]; ring
  -- Piece 2: `[0, x]` where `y ≥ 0` and `x - y ≥ 0`
  have hp2 : ∫ y in (0 : ℝ)..x, tentDensity y * tentDensity (x - y) =
      x - x ^ 2 + x ^ 3 / 6 := by
    have hcongr : EqOn (fun y => tentDensity y * tentDensity (x - y))
        (fun y => (1 - y) * (1 - x + y)) (uIcc 0 x) := by
      intro y hy
      rw [uIcc_of_le hx.1] at hy
      dsimp only
      rw [tentDensity_eq_sub_of_mem_Icc ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩,
          tentDensity_eq_sub_of_mem_Icc ⟨by linarith [hy.2], by linarith [hy.1, hx.2]⟩,
          abs_of_nonneg hy.1, abs_of_nonneg (by linarith [hy.2])]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => (1 - x) * y + x * y ^ 2 / 2 - y ^ 3 / 3)
      (f' := fun y : ℝ => (1 - y) * (1 - x + y)) (a := 0) (b := x)
      (fun y _ => by
        have h := (((hasDerivAt_id y).const_mul (1 - x)).add
          (((hasDerivAt_pow 2 y).const_mul x).div_const 2)).sub
          ((hasDerivAt_pow 3 y).div_const 3)
        convert h using 1
        · ext y; simp
        · norm_num; ring)
      ((by fun_prop : Continuous fun y : ℝ => (1 - y) * (1 - x + y)).intervalIntegrable _ _)
    rw [hftc]; ring
  -- Piece 3: `[x, 1]` where `y ≥ 0` and `x - y ≤ 0`
  have hp3 : ∫ y in x..1, tentDensity y * tentDensity (x - y) =
      x * (1 - x) ^ 2 / 2 + (1 - x) ^ 3 / 3 := by
    have hcongr : EqOn (fun y => tentDensity y * tentDensity (x - y))
        (fun y => (1 - y) * (1 + x - y)) (uIcc x 1) := by
      intro y hy
      rw [uIcc_of_le hx.2] at hy
      dsimp only
      rw [tentDensity_eq_sub_of_mem_Icc ⟨by linarith [hx.1, hy.1], hy.2⟩,
          tentDensity_eq_sub_of_mem_Icc ⟨by linarith [hx.1, hy.2], by linarith [hy.1]⟩,
          abs_of_nonneg (by linarith [hx.1, hy.1]), abs_of_nonpos (by linarith [hy.1])]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => (1 + x) * y - (2 + x) * y ^ 2 / 2 + y ^ 3 / 3)
      (f' := fun y : ℝ => (1 - y) * (1 + x - y)) (a := x) (b := 1)
      (fun y _ => by
        have h := (((hasDerivAt_id y).const_mul (1 + x)).sub
          (((hasDerivAt_pow 2 y).const_mul (2 + x)).div_const 2)).add
          ((hasDerivAt_pow 3 y).div_const 3)
        convert h using 1
        · ext y; simp
        · norm_num; ring)
      ((by fun_prop : Continuous fun y : ℝ => (1 - y) * (1 + x - y)).intervalIntegrable _ _)
    rw [hftc]; ring
  linarith

lemma J_tent_ge : (33 / 70 : ℝ) ≤ J tentDensity := by
  have hconv_l2 : HasFiniteL2 (conv tentDensity tentDensity) :=
    hasFiniteL2_conv isDensity_tent.2.2.1 hasFiniteL2_tent
  have hconv_even : IsEvenFn (conv tentDensity tentDensity) :=
    isEven_conv tentDensity_even tentDensity_even
  unfold J l2Sq
  have hmono : ∫ x in Icc (-1 : ℝ) 1, conv tentDensity tentDensity x ^ 2 ≤
      ∫ x, conv tentDensity tentDensity x ^ 2 :=
    setIntegral_le_integral hconv_l2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
  have h01 : ∫ x in (0 : ℝ)..1, conv tentDensity tentDensity x ^ 2 = 33 / 140 := by
    have hcongr : EqOn (fun x => conv tentDensity tentDensity x ^ 2)
        (fun x => (2 / 3 - x ^ 2 + x ^ 3 / 2) ^ 2) (uIcc (0 : ℝ) 1) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      dsimp only; rw [conv_tent_on_Icc01 hx]
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (4 / 9) * x - (4 / 9) * x ^ 3 + (1 / 6) * x ^ 4 +
        (1 / 5) * x ^ 5 - (1 / 6) * x ^ 6 + (1 / 28) * x ^ 7)
      (f' := fun x : ℝ => (2 / 3 - x ^ 2 + x ^ 3 / 2) ^ 2) (a := 0) (b := 1)
      (fun x _ => by
        have h := ((((((hasDerivAt_id x).const_mul (4 / 9 : ℝ)).sub
          ((hasDerivAt_pow 3 x).const_mul (4 / 9 : ℝ))).add
          ((hasDerivAt_pow 4 x).const_mul (1 / 6 : ℝ))).add
          ((hasDerivAt_pow 5 x).const_mul (1 / 5 : ℝ))).sub
          ((hasDerivAt_pow 6 x).const_mul (1 / 6 : ℝ))).add
          ((hasDerivAt_pow 7 x).const_mul (1 / 28 : ℝ))
        convert h using 1
        · ext y; simp
        · norm_num; ring)
      ((by fun_prop : Continuous fun x : ℝ => (2 / 3 - x ^ 2 + x ^ 3 / 2) ^ 2).intervalIntegrable _ _)
    rw [hftc]; norm_num
  have h10 : ∫ x in (-1 : ℝ)..0, conv tentDensity tentDensity x ^ 2 = 33 / 140 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0)
      (f := fun x => conv tentDensity tentDensity x ^ 2)
    have hev : (fun x => conv tentDensity tentDensity (-x) ^ 2) =
        fun x => conv tentDensity tentDensity x ^ 2 := by
      ext x; rw [hconv_even x]
    rw [hev] at hcomp
    simpa [h01] using hcomp
  have hIcc : ∫ x in Icc (-1 : ℝ) 1, conv tentDensity tentDensity x ^ 2 = 33 / 70 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont_c : Continuous (fun x => conv tentDensity tentDensity x ^ 2) :=
      (continuous_conv_of_hasFiniteL2 hasFiniteL2_tent hasFiniteL2_tent).pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
        (hcont_c.intervalIntegrable _ _) (hcont_c.intervalIntegrable _ _), h10, h01]
    norm_num
  linarith

lemma Phi_tent_le : Phi tentDensity tentDensity ≤ 9800 / 9801 := by
  rw [Phi_self, l2Sq_tent]
  have hJ : (33 / 70 : ℝ) ≤ J tentDensity := J_tent_ge
  have hratio : (99 / 140 : ℝ) ≤ J tentDensity / (2 / 3) := by linarith
  have hden1 : (0 : ℝ) < 2 * (J tentDensity / (2 / 3)) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < 2 * (99 / 140 : ℝ) ^ 2 := by norm_num
  have h1 : 1 / (2 * (J tentDensity / (2 / 3)) ^ 2) ≤ 1 / (2 * (99 / 140 : ℝ) ^ 2) := by
    rw [one_div_le_one_div hden1 hden2]; nlinarith
  linarith [show (1 : ℝ) / (2 * (99 / 140 : ℝ) ^ 2) = 9800 / 9801 by norm_num]

lemma cStar_lt_one : cStar < 1 := by
  have hmem : Phi tentDensity tentDensity ∈
      {r : ℝ | ∃ f g, IsDensity f ∧ HasFiniteL2 f ∧ IsDensity g ∧ HasFiniteL2 g ∧ r = Phi f g} :=
    ⟨tentDensity, tentDensity, isDensity_tent, hasFiniteL2_tent, isDensity_tent, hasFiniteL2_tent, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ f g, IsDensity f ∧ HasFiniteL2 f ∧ IsDensity g ∧ HasFiniteL2 g ∧ r = Phi f g} := by
    refine ⟨0, fun r hr => ?_⟩
    rcases hr with ⟨f, g, _, _, _, _, rfl⟩
    unfold Phi; positivity
  have hle : cStar ≤ Phi tentDensity tentDensity := csInf_le hbdd hmem
  linarith [Phi_tent_le]

lemma jConst_ge_tent : (99 / 140 : ℝ) ≤ jConst := by
  have hmem : J tentDensity / l2Sq tentDensity ∈
      {r : ℝ | ∃ f, IsDensity f ∧ HasFiniteL2 f ∧ 0 < l2Sq f ∧ r = J f / l2Sq f} :=
    ⟨tentDensity, isDensity_tent, hasFiniteL2_tent, by rw [l2Sq_tent]; norm_num, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ f, IsDensity f ∧ HasFiniteL2 f ∧ 0 < l2Sq f ∧ r = J f / l2Sq f} := by
    refine ⟨1, fun r hr => ?_⟩
    rcases hr with ⟨f, hf, hf2, hpos, rfl⟩
    rw [div_le_one hpos]
    exact (l2Sq_conv_le_min hf hf2 hf hf2).trans (min_le_left _ _)
  have hle : J tentDensity / l2Sq tentDensity ≤ jConst := le_csSup hbdd hmem
  rw [l2Sq_tent] at hle
  linarith [J_tent_ge]

/-! ### 2. Domination envelope `domEnv` and its `L^(4/3)` integrability -/

/-- Domination envelope `φ(x) = min ((2|x|)⁻¹) (|x|^(-1/2))` for symmetric decreasing densities
with `l2Sq q ≤ 2`. -/
def domEnv (x : ℝ) : ℝ :=
  min ((2 * |x|)⁻¹) (|x| ^ (-(1 / 2 : ℝ)))

lemma domEnv_nonneg (x : ℝ) : 0 ≤ domEnv x := by
  unfold domEnv
  exact le_min (by positivity) (Real.rpow_nonneg (abs_nonneg x) _)

lemma domEnv_even : IsEvenFn domEnv := fun x => by
  unfold domEnv; rw [abs_neg]

lemma domEnv_measurable : Measurable domEnv := by
  unfold domEnv
  exact ((measurable_const.mul continuous_abs.measurable).inv).min (continuous_abs.measurable.pow_const _)

lemma domEnv_rpow_integrable : Integrable (fun x => (domEnv x) ^ (4 / 3 : ℝ)) volume := by
  have hmeas : AEStronglyMeasurable (fun x => (domEnv x) ^ (4 / 3 : ℝ)) volume :=
    (domEnv_measurable.pow_const _).aestronglyMeasurable
  -- Split into `(-1, 1)` (dominated by `|x|^(-2/3)`) and `{|x| ≥ 1}` (dominated by `|x|^(-4/3)`)
  have h01 : IntegrableOn (fun x : ℝ => x ^ (-(2 / 3 : ℝ))) (Ioo 0 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  have h1inf : IntegrableOn (fun x : ℝ => x ^ (-(4 / 3 : ℝ))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hpos_01 : IntegrableOn (fun x => (domEnv x) ^ (4 / 3 : ℝ)) (Ioo 0 1) volume := by
    refine h01.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (domEnv_nonneg x) _)]
    have h1 : domEnv x ≤ x ^ (-(1 / 2 : ℝ)) := by
      unfold domEnv; rw [abs_of_pos hx.1]; exact min_le_right _ _
    calc (domEnv x) ^ (4 / 3 : ℝ)
        ≤ (x ^ (-(1 / 2 : ℝ))) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (domEnv_nonneg x) h1 (by norm_num)
      _ = x ^ (-(2 / 3 : ℝ)) := by rw [← Real.rpow_mul hx.1.le]; norm_num
  have hpos_1inf : IntegrableOn (fun x => (domEnv x) ^ (4 / 3 : ℝ)) (Ioi 1) volume := by
    refine h1inf.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (domEnv_nonneg x) _)]
    have h1 : domEnv x ≤ x ^ (-1 : ℝ) := by
      unfold domEnv; rw [abs_of_pos hx0, Real.rpow_neg_one]
      exact (min_le_left _ _).trans (inv_anti₀ hx0 (by linarith))
    calc (domEnv x) ^ (4 / 3 : ℝ)
        ≤ (x ^ (-1 : ℝ)) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (domEnv_nonneg x) h1 (by norm_num)
      _ = x ^ (-(4 / 3 : ℝ)) := by rw [← Real.rpow_mul hx0.le]; norm_num
  have hIoi : IntegrableOn (fun x => (domEnv x) ^ (4 / 3 : ℝ)) (Ioi 0) volume := by
    have hunion : (Ioo (0 : ℝ) 1 ∪ Ioi 1 : Set ℝ) =ᵐ[volume] Ioi (0 : ℝ) := by
      rw [MeasureTheory.ae_eq_set]
      constructor
      · refine measure_mono_null (fun x hx => ?_) (measure_singleton (1 : ℝ))
        rcases hx with ⟨h1 | h1, h2⟩
        · exact absurd (Set.mem_Ioi.mpr h1.1) h2
        · exact absurd (Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp h1))) h2
      · refine measure_mono_null (fun x hx => ?_) (measure_singleton (1 : ℝ))
        rcases hx with ⟨h1, h2⟩
        simp only [mem_union, mem_Ioo, mem_Ioi, not_or, not_and, not_lt] at h2
        exact Set.mem_singleton_iff.mpr (le_antisymm h2.2 (h2.1 h1))
    exact (hpos_01.union hpos_1inf).congr_set_ae hunion.symm
  have hIio : IntegrableOn (fun x => (domEnv x) ^ (4 / 3 : ℝ)) (Iio 0) volume := by
    have h1 : Integrable ((Ioi (0 : ℝ)).indicator (fun x => (domEnv x) ^ (4 / 3 : ℝ))) volume :=
      hIoi.integrable_indicator measurableSet_Ioi
    have h2 : Integrable (fun x => (Ioi (0 : ℝ)).indicator (fun y => (domEnv y) ^ (4 / 3 : ℝ)) (-x)) volume :=
      h1.comp_neg
    have heq : (fun x => (Ioi (0 : ℝ)).indicator (fun y => (domEnv y) ^ (4 / 3 : ℝ)) (-x)) =
        (Iio (0 : ℝ)).indicator (fun x => (domEnv x) ^ (4 / 3 : ℝ)) := by
      ext x
      by_cases hx : x < 0
      · have hnx : -x ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (neg_pos.mpr hx)
        rw [Set.indicator_of_mem hnx, Set.indicator_of_mem (Set.mem_Iio.mpr hx), domEnv_even x]
      · have hnx : -x ∉ Ioi (0 : ℝ) := fun h => hx (neg_pos.mp h)
        rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hx)]
    rw [heq] at h2
    exact (integrable_indicator_iff measurableSet_Iio).mp h2
  have huniv : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · simp
    · refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : ℝ))
      rcases hx with ⟨_, h2⟩
      simp only [mem_union, mem_Iio, mem_Ioi, not_or, not_lt] at h2
      exact Set.mem_singleton_iff.mpr (le_antisymm h2.2 h2.1)
  rw [← integrableOn_univ]
  exact (hIio.union hIoi).congr_set_ae huniv.symm

/-! ### 3. Young's convolution inequality `(4/3, 4/3; 2)` via two Cauchy–Schwarz steps -/

/-- **Young's convolution inequality `(4/3, 4/3; 2)`**:
For `a, b ∈ L^(4/3)(ℝ)`, `a * b ∈ L²(ℝ)` and
`‖a * b‖₂² ≤ (∫ |a|^(4/3))^(3/2) * (∫ |b|^(4/3))^(3/2)`. -/
lemma young_four_thirds_l2 {a b : ℝ → ℝ}
    (ha_m : AEStronglyMeasurable a volume) (hb_m : AEStronglyMeasurable b volume)
    (ha : Integrable (fun x => |a x| ^ (4 / 3 : ℝ)) volume)
    (hb : Integrable (fun x => |b x| ^ (4 / 3 : ℝ)) volume) :
    HasFiniteL2 (conv a b) ∧
    l2Sq (conv a b) ≤ (∫ x, |a x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) *
      (∫ x, |b x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  set Ia := ∫ x, |a x| ^ (4 / 3 : ℝ)
  set Ib := ∫ x, |b x| ^ (4 / 3 : ℝ)
  have hIa_nn : 0 ≤ Ia := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hIb_nn : 0 ≤ Ib := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  -- Product integrability of `|a y|^(4/3) * |b (x - y)|^(4/3)`
  have hprod0 : Integrable (fun p : ℝ × ℝ => |b p.1| ^ (4 / 3 : ℝ) * |a p.2| ^ (4 / 3 : ℝ))
      (volume.prod volume) := hb.mul_prod ha
  have hprod : Integrable (fun p : ℝ × ℝ => |a p.2| ^ (4 / 3 : ℝ) * |b (p.1 - p.2)| ^ (4 / 3 : ℝ))
      (volume.prod volume) := by
    have h := (measurePreserving_sub_snd_prod.integrable_comp_emb subSndEquiv.measurableEmbedding).mpr hprod0
    have heq : (fun p : ℝ × ℝ => |a p.2| ^ (4 / 3 : ℝ) * |b (p.1 - p.2)| ^ (4 / 3 : ℝ)) =
        (fun p : ℝ × ℝ => |b p.1| ^ (4 / 3 : ℝ) * |a p.2| ^ (4 / 3 : ℝ)) ∘ subSndEquiv := by
      ext p; simp [subSndEquiv, mul_comm]
    rwa [heq]
  have hslice_ae : ∀ᵐ x : ℝ, Integrable (fun y => |a y| ^ (4 / 3 : ℝ) * |b (x - y)| ^ (4 / 3 : ℝ)) volume :=
    hprod.prod_right_ae
  -- Pointwise bound at every `x` where `y ↦ |a y|^(4/3) |b (x - y)|^(4/3)` is integrable
  have hpt : ∀ x, Integrable (fun y => |a y| ^ (4 / 3 : ℝ) * |b (x - y)| ^ (4 / 3 : ℝ)) volume →
      (conv a b x) ^ 2 ≤
        (∫ y, |a y| ^ (4 / 3 : ℝ) * |b (x - y)| ^ (4 / 3 : ℝ)) * (Real.sqrt Ia * Real.sqrt Ib) := by
    intro x hxy
    have ha23_m : AEStronglyMeasurable (fun y => |a y| ^ (2 / 3 : ℝ)) volume :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable ha_m)
    have hb23_m : AEStronglyMeasurable (fun y => |b (x - y)| ^ (2 / 3 : ℝ)) volume :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable (hb_m.comp_measurePreserving (measurePreserving_sub_left_vol x)))
    have ha23_l2 : HasFiniteL2 (fun y => |a y| ^ (2 / 3 : ℝ)) := by
      rw [HasFiniteL2, memLp_two_iff_integrable_sq ha23_m]
      have heq : (fun y => (|a y| ^ (2 / 3 : ℝ)) ^ 2) = fun y => |a y| ^ (4 / 3 : ℝ) := by
        ext y; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
      rwa [heq]
    have hb23_l2 : HasFiniteL2 (fun y => |b (x - y)| ^ (2 / 3 : ℝ)) := by
      rw [HasFiniteL2, memLp_two_iff_integrable_sq hb23_m]
      have heq : (fun y => (|b (x - y)| ^ (2 / 3 : ℝ)) ^ 2) = fun y => |b (x - y)| ^ (4 / 3 : ℝ) := by
        ext y; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
      rw [heq]
      exact hb.comp_sub_left x
    -- Second Cauchy–Schwarz: `∫ |a y|^(2/3) |b (x - y)|^(2/3) ≤ √Ia * √Ib`
    have hcs2 : ∫ y, |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ) ≤ Real.sqrt Ia * Real.sqrt Ib := by
      have h := l2Inner_le_mul_l2Norm ha23_l2 hb23_l2
      have hnn : 0 ≤ l2Inner (fun y => |a y| ^ (2 / 3 : ℝ)) (fun y => |b (x - y)| ^ (2 / 3 : ℝ)) :=
        integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [abs_of_nonneg hnn] at h
      have hna : l2Norm (fun y => |a y| ^ (2 / 3 : ℝ)) = Real.sqrt Ia := by
        unfold l2Norm l2Sq; congr 1; congr 1; ext y
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
      have hnb : l2Norm (fun y => |b (x - y)| ^ (2 / 3 : ℝ)) = Real.sqrt Ib := by
        unfold l2Norm l2Sq; congr 1
        have heq : (fun y => (|b (x - y)| ^ (2 / 3 : ℝ)) ^ 2) = fun y => |b (x - y)| ^ (4 / 3 : ℝ) := by
          ext y; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
        rw [heq, integral_sub_left_eq_self (fun z => |b z| ^ (4 / 3 : ℝ)) volume x]
      rwa [hna, hnb] at h
    -- First Cauchy–Schwarz: `|conv a b x| ≤ ‖|a|^(2/3) |b(x-·)|^(2/3)‖₂ * ‖|a|^(1/3) |b(x-·)|^(1/3)‖₂`
    have hf1_l2 : HasFiniteL2 (fun y => |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ)) := by
      have hm : AEStronglyMeasurable (fun y => |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ)) volume :=
        ha23_m.mul hb23_m
      rw [HasFiniteL2, memLp_two_iff_integrable_sq hm]
      have heq : (fun y => (|a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ)) ^ 2) =
          fun y => |a y| ^ (4 / 3 : ℝ) * |b (x - y)| ^ (4 / 3 : ℝ) := by
        ext y; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                   ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]; norm_num
      rwa [heq]
    have ha13_m : AEStronglyMeasurable (fun y => |a y| ^ (1 / 3 : ℝ)) volume :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable ha_m)
    have hb13_m : AEStronglyMeasurable (fun y => |b (x - y)| ^ (1 / 3 : ℝ)) volume :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable (hb_m.comp_measurePreserving (measurePreserving_sub_left_vol x)))
    have hf2_l2 : HasFiniteL2 (fun y => |a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) := by
      have hm : AEStronglyMeasurable (fun y => |a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) volume :=
        ha13_m.mul hb13_m
      rw [HasFiniteL2, memLp_two_iff_integrable_sq hm]
      have heq : (fun y => (|a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) ^ 2) =
          fun y => |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ) := by
        ext y; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                   ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]; norm_num
      rw [heq]
      exact integrable_fun_mul ha23_l2 hb23_l2
    have hprod_eq : (fun y => |a y * b (x - y)|) =
        fun y => (|a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ)) *
                 (|a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) := by
      ext y; rw [abs_mul]
      have ha1 : |a y| ^ (2 / 3 : ℝ) * |a y| ^ (1 / 3 : ℝ) = |a y| := by
        by_cases h0 : |a y| = 0
        · rw [h0, Real.zero_rpow (by norm_num), zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))]; norm_num
      have hb1 : |b (x - y)| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ) = |b (x - y)| := by
        by_cases h0 : |b (x - y)| = 0
        · rw [h0, Real.zero_rpow (by norm_num), zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))]; norm_num
      calc |a y| * |b (x - y)|
          = (|a y| ^ (2 / 3 : ℝ) * |a y| ^ (1 / 3 : ℝ)) *
            (|b (x - y)| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) := by rw [ha1, hb1]
        _ = (|a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ)) *
            (|a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) := by ring
    have hcs1 := l2Inner_le_mul_l2Norm hf1_l2 hf2_l2
    have habs_le : |conv a b x| ≤ l2Norm (fun y => |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ)) *
        l2Norm (fun y => |a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) := by
      calc |conv a b x|
          ≤ ∫ y, |a y * b (x - y)| := abs_integral_le_integral_abs
        _ = l2Inner (fun y => |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ))
              (fun y => |a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) := by
            unfold l2Inner; rw [hprod_eq]
        _ ≤ |l2Inner (fun y => |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ))
              (fun y => |a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ))| := le_abs_self _
        _ ≤ _ := hcs1
    have hsq : (conv a b x) ^ 2 ≤
        l2Sq (fun y => |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ)) *
        l2Sq (fun y => |a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) := by
      have h := mul_self_le_mul_self (abs_nonneg _) habs_le
      rw [← sq, sq_abs, ← sq, mul_pow, l2Norm_sq, l2Norm_sq] at h
      exact h
    have hsq1 : l2Sq (fun y => |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ)) =
        ∫ y, |a y| ^ (4 / 3 : ℝ) * |b (x - y)| ^ (4 / 3 : ℝ) := by
      unfold l2Sq; congr 1; ext y
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]; norm_num
    have hsq2 : l2Sq (fun y => |a y| ^ (1 / 3 : ℝ) * |b (x - y)| ^ (1 / 3 : ℝ)) =
        ∫ y, |a y| ^ (2 / 3 : ℝ) * |b (x - y)| ^ (2 / 3 : ℝ) := by
      unfold l2Sq; congr 1; ext y
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]; norm_num
    rw [hsq1, hsq2] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left hcs2
      (integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
  -- Integrability of the RHS by Fubini
  have hRHS_int : Integrable (fun x => (∫ y, |a y| ^ (4 / 3 : ℝ) * |b (x - y)| ^ (4 / 3 : ℝ)) *
      (Real.sqrt Ia * Real.sqrt Ib)) volume :=
    hprod.integral_prod_left.mul_const _
  have hRHS_val : ∫ x, (∫ y, |a y| ^ (4 / 3 : ℝ) * |b (x - y)| ^ (4 / 3 : ℝ)) *
      (Real.sqrt Ia * Real.sqrt Ib) = Ia ^ (3 / 2 : ℝ) * Ib ^ (3 / 2 : ℝ) := by
    rw [integral_mul_const, integral_integral_swap hprod]
    have hin : ∀ y, ∫ x, |a y| ^ (4 / 3 : ℝ) * |b (x - y)| ^ (4 / 3 : ℝ) =
        |a y| ^ (4 / 3 : ℝ) * Ib := fun y => by
      rw [integral_const_mul, integral_sub_right_eq_self (fun z => |b z| ^ (4 / 3 : ℝ)) y]
    simp_rw [hin, integral_mul_const]
    have h32 : ∀ {c : ℝ}, 0 ≤ c → c * Real.sqrt c = c ^ (3 / 2 : ℝ) := by
      intro c hc
      rw [Real.sqrt_eq_rpow]
      by_cases h0 : c = 0
      · rw [h0, zero_mul, Real.zero_rpow (by norm_num)]
      · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm h0)
        calc c * c ^ (1 / 2 : ℝ) = c ^ (1 : ℝ) * c ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = c ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hpos _ _).symm
          _ = c ^ (3 / 2 : ℝ) := by norm_num
    calc Ia * Ib * (Real.sqrt Ia * Real.sqrt Ib)
        = (Ia * Real.sqrt Ia) * (Ib * Real.sqrt Ib) := by ring
      _ = Ia ^ (3 / 2 : ℝ) * Ib ^ (3 / 2 : ℝ) := by rw [h32 hIa_nn, h32 hIb_nn]
  have hconv_m : AEStronglyMeasurable (conv a b) volume := by
    have hprod_m : AEStronglyMeasurable (fun p : ℝ × ℝ => a p.2 * b (p.1 - p.2)) (volume.prod volume) :=
      ha_m.comp_snd.mul (hb_m.comp_fst.comp_measurePreserving measurePreserving_sub_snd_prod)
    exact hprod_m.integral_prod_right'
  have hconv_l2 : HasFiniteL2 (conv a b) := by
    rw [HasFiniteL2, memLp_two_iff_integrable_sq hconv_m]
    refine hRHS_int.mono' (hconv_m.pow 2) (hslice_ae.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x hx
  refine ⟨hconv_l2, ?_⟩
  rw [← hRHS_val]
  exact integral_mono_ae hconv_l2.integrable_sq hRHS_int (hslice_ae.mono fun x hx => hpt x hx)

/-! ### 4. Helly's selection theorem for symmetric decreasing sequences dominated by `domEnv` -/

/-- Diagonal extraction: given a sequence `u : ℕ → ℕ → ℝ` with `u n k ∈ [0, M k]` for all `n, k`,
there exists a strictly increasing `φ : ℕ → ℕ` such that `k ↦ u (φ k) m` converges for every `m`. -/
private lemma diagonal_subseq_Icc {M : ℕ → ℝ} (hM : ∀ m, 0 ≤ M m)
    {u : ℕ → ℕ → ℝ} (hu : ∀ n m, u n m ∈ Icc 0 (M m)) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      (∀ m, L m ∈ Icc 0 (M m)) ∧
      (∀ m, Tendsto (fun k => u (φ k) m) atTop (nhds (L m))) := by
  -- Step 1: inductively build nested strictly increasing subsequences `sub m : ℕ → ℕ`
  have hstep : ∀ (m : ℕ) (prev : ℕ → ℕ),
      ∃ (ψ : ℕ → ℕ) (l : ℝ), StrictMono ψ ∧ l ∈ Icc 0 (M m) ∧
        Tendsto (fun k => u (prev (ψ k)) m) atTop (nhds l) := by
    intro m prev
    obtain ⟨l, hl, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq (x := fun k => u (prev k) m)
      (fun k => hu (prev k) m)
    exact ⟨ψ, l, hψ, hl, ht⟩
  -- Define `chain : ℕ → (ℕ → ℕ)` recursively: `chain 0 = id`, `chain (m + 1) = chain m ∘ ψ_m`
  let nextSub : ∀ (m : ℕ) (prev : ℕ → ℕ), {ψ : ℕ → ℕ // StrictMono ψ ∧
      ∃ l ∈ Icc 0 (M m), Tendsto (fun k => u (prev (ψ k)) m) atTop (nhds l)} := fun m prev =>
    ⟨Classical.choose (hstep m prev),
     (Classical.choose_spec (hstep m prev)).choose_spec.1,
     (Classical.choose_spec (hstep m prev)).choose,
     (Classical.choose_spec (hstep m prev)).choose_spec.2.1,
     (Classical.choose_spec (hstep m prev)).choose_spec.2.2⟩
  let chain : ℕ → ℕ → ℕ := Nat.rec id (fun m prev => prev ∘ (nextSub m prev).1)
  have hchain_mono : ∀ m, StrictMono (chain m) := by
    intro m; induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (nextSub m (chain m)).2.1
  -- For `m ≤ n`, `chain n` factors through `chain m` via a strictly increasing map
  have hfactor : ∀ {m n : ℕ}, m ≤ n → ∃ θ : ℕ → ℕ, StrictMono θ ∧ chain n = chain m ∘ θ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      rcases ih with ⟨θ, hθ, hceq⟩
      refine ⟨θ ∘ (nextSub k (chain k)).1, hθ.comp (nextSub k (chain k)).2.1, ?_⟩
      change chain k ∘ (nextSub k (chain k)).1 = chain m ∘ (θ ∘ (nextSub k (chain k)).1)
      rw [hceq]; rfl
  -- Diagonal `φ k = chain (k + 1) k`
  let φ : ℕ → ℕ := fun k => chain (k + 1) k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change chain (k + 1) k < chain (k + 2) (k + 1)
    have hstep_eq : chain (k + 2) = chain (k + 1) ∘ (nextSub (k + 1) (chain (k + 1))).1 := rfl
    rw [hstep_eq, Function.comp_apply]
    have hge : k + 1 ≤ (nextSub (k + 1) (chain (k + 1))).1 (k + 1) :=
      (nextSub (k + 1) (chain (k + 1))).2.1.id_le (k + 1)
    exact hchain_mono (k + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hge)
  let L : ℕ → ℝ := fun m => Classical.choose (nextSub m (chain m)).2.2
  have hL_mem : ∀ m, L m ∈ Icc 0 (M m) := fun m => (Classical.choose_spec (nextSub m (chain m)).2.2).1
  have hL_tend : ∀ m, Tendsto (fun k => u (chain (m + 1) k) m) atTop (nhds (L m)) :=
    fun m => (Classical.choose_spec (nextSub m (chain m)).2.2).2
  refine ⟨φ, L, hφ_mono, hL_mem, fun m => ?_⟩
  -- For `k ≥ m`, `φ k = chain (k + 1) k = chain (m + 1) (θ_k k)` with `θ_k k ≥ k`
  have htail : ∀ k ≥ m, ∃ j ≥ k, φ k = chain (m + 1) j := by
    intro k hk
    obtain ⟨θ, hθ, hceq⟩ := hfactor (Nat.add_le_add_right hk 1)
    exact ⟨θ k, hθ.id_le k, congr_fun hceq k⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hL_tend m) ε hε
  refine ⟨max N m, fun k hk => ?_⟩
  obtain ⟨j, hjk, hφk⟩ := htail k (le_trans (le_max_right N m) hk)
  rw [hφk]
  exact hN j (le_trans (le_max_left N m) (le_trans hk hjk))

/-- **Helly's selection theorem for symmetric decreasing sequences dominated by `domEnv`**:
Every sequence `f : ℕ → ℝ → ℝ` of even, `(0, ∞)`-antitone functions with `0 ≤ f n x ≤ domEnv x`
for `x ≠ 0` has a subsequence converging a.e. to an even, `(0, ∞)`-antitone function `F`
with `0 ≤ F x ≤ domEnv x` for `x ≠ 0`. -/
lemma helly_symmDecr_subseq {f : ℕ → ℝ → ℝ}
    (heven : ∀ n, IsEvenFn (f n))
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnn : ∀ n x, 0 ≤ f n x)
    (hdom : ∀ n x, x ≠ 0 → f n x ≤ domEnv x) :
    ∃ (φ : ℕ → ℕ) (F : ℝ → ℝ),
      StrictMono φ ∧
      IsEvenFn F ∧
      AntitoneOn F (Ioi 0) ∧
      (∀ x, 0 ≤ F x) ∧
      (∀ x, x ≠ 0 → F x ≤ domEnv x) ∧
      (∀ᵐ x : ℝ, Tendsto (fun k => f (φ k) x) atTop (nhds (F x))) := by
  -- Enumerate `{q : ℚ // 0 < q}`
  have hne : Nonempty {q : ℚ // (0 : ℚ) < q} := ⟨⟨1, by norm_num⟩⟩
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat {q : ℚ // (0 : ℚ) < q}
  let qval : ℕ → ℝ := fun m => ((enum m).1 : ℝ)
  have hqval_pos : ∀ m, 0 < qval m := fun m => Rat.cast_pos.mpr (enum m).2
  have hM_nn : ∀ m, 0 ≤ domEnv (qval m) := fun m => domEnv_nonneg _
  have hu_mem : ∀ n m, f n (qval m) ∈ Icc 0 (domEnv (qval m)) :=
    fun n m => ⟨hnn n _, hdom n _ (hqval_pos m).ne'⟩
  obtain ⟨φ, L, hφ_mono, hL_mem, hL_tend⟩ :=
    diagonal_subseq_Icc hM_nn hu_mem
  -- Define `g : {q : ℚ // 0 < q} → ℝ` as the limit along `φ`
  have hg_exists : ∀ q : {q : ℚ // (0 : ℚ) < q}, ∃ l ∈ Icc 0 (domEnv (q.1 : ℝ)),
      Tendsto (fun k => f (φ k) (q.1 : ℝ)) atTop (nhds l) := by
    intro q
    obtain ⟨m, rfl⟩ := henum_surj q
    exact ⟨L m, hL_mem m, hL_tend m⟩
  let g : {q : ℚ // (0 : ℚ) < q} → ℝ := fun q => Classical.choose (hg_exists q)
  have hg_mem : ∀ q, g q ∈ Icc 0 (domEnv (q.1 : ℝ)) := fun q => (Classical.choose_spec (hg_exists q)).1
  have hg_tend : ∀ q, Tendsto (fun k => f (φ k) (q.1 : ℝ)) atTop (nhds (g q)) :=
    fun q => (Classical.choose_spec (hg_exists q)).2
  have hg_anti : ∀ q₁ q₂ : {q : ℚ // (0 : ℚ) < q}, (q₁.1 : ℝ) ≤ (q₂.1 : ℝ) → g q₂ ≤ g q₁ := by
    intro q₁ q₂ hle
    exact le_of_tendsto_of_tendsto (hg_tend q₂) (hg_tend q₁)
      (Eventually.of_forall fun k => hanti (φ k) (Set.mem_Ioi.mpr (Rat.cast_pos.mpr q₁.2))
        (Set.mem_Ioi.mpr (Rat.cast_pos.mpr q₂.2)) hle)
  -- Right-continuous extension `Fpos(x) = sSup {g q | q > x}` on `(0, ∞)`, extended evenly to `ℝ`
  let S : ℝ → Set ℝ := fun x => {y : ℝ | ∃ q : {q : ℚ // (0 : ℚ) < q}, x < (q.1 : ℝ) ∧ y = g q}
  have hS_ne : ∀ x : ℝ, (S x).Nonempty := by
    intro x
    obtain ⟨q, hq⟩ := exists_rat_gt (max x 0)
    have hq0 : (0 : ℚ) < q := Rat.cast_lt.mp (lt_of_le_of_lt (le_max_right x 0) hq)
    exact ⟨g ⟨q, hq0⟩, ⟨q, hq0⟩, lt_of_le_of_lt (le_max_left x 0) hq, rfl⟩
  have hS_bdd : ∀ x > 0, BddAbove (S x) := by
    intro x hx
    obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := exists_rat_btwn hx
    have hq₀_pos : (0 : ℚ) < q₀ := Rat.cast_pos.mp hq₀_gt
    refine ⟨g ⟨q₀, hq₀_pos⟩, ?_⟩
    rintro y ⟨q, hxq, rfl⟩
    exact hg_anti ⟨q₀, hq₀_pos⟩ q (hq₀_lt.trans hxq).le
  let F : ℝ → ℝ := fun x => if x = 0 then 0 else sSup (S |x|)
  have hF_even : IsEvenFn F := fun x => by
    dsimp only [F]
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, neg_eq_zero, abs_neg]
  have hF_nn : ∀ x, 0 ≤ F x := by
    intro x; dsimp only [F]
    split_ifs with hx
    · exact le_rfl
    · obtain ⟨y, hy⟩ := hS_ne |x|
      rcases hy with ⟨q, _, rfl⟩
      exact (hg_mem q).1.trans (le_csSup (hS_bdd |x| (abs_pos.mpr hx)) ⟨q, ‹_›, rfl⟩)
  have hF_anti : AntitoneOn F (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have hy0 : y ≠ 0 := (Set.mem_Ioi.mp hy).ne'
    dsimp only [F]
    rw [if_neg hx0, if_neg hy0, abs_of_pos (Set.mem_Ioi.mp hx), abs_of_pos (Set.mem_Ioi.mp hy)]
    refine csSup_le_csSup (hS_bdd x hx) (hS_ne y) ?_
    rintro z ⟨q, hyq, rfl⟩
    exact ⟨q, hxy.trans_lt hyq, rfl⟩
  have hF_dom : ∀ x, x ≠ 0 → F x ≤ domEnv x := by
    intro x hx
    have habs_pos : 0 < |x| := abs_pos.mpr hx
    dsimp only [F]; rw [if_neg hx]
    refine csSup_le (hS_ne |x|) ?_
    rintro y ⟨q, hxq, rfl⟩
    have hdom_mono : domEnv (q.1 : ℝ) ≤ domEnv x := by
      unfold domEnv
      have hq_pos : 0 < (q.1 : ℝ) := Rat.cast_pos.mpr q.2
      rw [abs_of_pos hq_pos]
      exact min_le_min
        (inv_anti₀ (by positivity) (by linarith))
        (Real.rpow_le_rpow_of_nonpos habs_pos hxq.le (by norm_num))
    exact (hg_mem q).2.trans hdom_mono
  -- Sandwich: for `0 < q₁ < x < q₂`, `g q₂ ≤ F x ≤ g q₁`
  have hF_ge_g : ∀ {x : ℝ} (hx : 0 < x) (q : {q : ℚ // (0 : ℚ) < q}), x < (q.1 : ℝ) → g q ≤ F x := by
    intro x hx q hxq
    dsimp only [F]; rw [if_neg hx.ne', abs_of_pos hx]
    exact le_csSup (hS_bdd x hx) ⟨q, hxq, rfl⟩
  have hF_le_g : ∀ {x : ℝ} (hx : 0 < x) (q : {q : ℚ // (0 : ℚ) < q}), (q.1 : ℝ) < x → F x ≤ g q := by
    intro x hx q hqx
    dsimp only [F]; rw [if_neg hx.ne', abs_of_pos hx]
    refine csSup_le (hS_ne x) ?_
    rintro y ⟨q', hxq', rfl⟩
    exact hg_anti q q' (hqx.trans hxq').le
  -- Convergence at every `x > 0` where `F` is continuous within `Ioi 0`
  have hconv_pos : ∀ x ∈ Ioi (0 : ℝ), ContinuousWithinAt F (Ioi 0) x →
      Tendsto (fun k => f (φ k) x) atTop (nhds (F x)) := by
    intro x hx hcont
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_spec⟩ := hcont ε hε
    -- Pick rationals `0 < q₁' < q₁ < x < q₂ < q₂'` inside `(x - δ, x + δ) ∩ (0, ∞)`
    have hlo_lt : max 0 (x - δ) < x := max_lt hx (by linarith)
    obtain ⟨q₁', hq₁'_lo, hq₁'_hi⟩ := exists_rat_btwn hlo_lt
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn hq₁'_hi
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show x < x + δ by linarith)
    obtain ⟨q₂', hq₂'_lo, hq₂'_hi⟩ := exists_rat_btwn hq₂_hi
    have hq₁'_pos : (0 : ℚ) < q₁' := Rat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) hq₁'_lo)
    have hq₁_pos : (0 : ℚ) < q₁ := Rat.cast_pos.mp ((Rat.cast_pos.mpr hq₁'_pos).trans hq₁_lo)
    have hq₂_pos : (0 : ℚ) < q₂ := Rat.cast_pos.mp (hx.trans hq₂_lo)
    have hq₂'_pos : (0 : ℚ) < q₂' := Rat.cast_pos.mp ((Rat.cast_pos.mpr hq₂_pos).trans hq₂'_lo)
    -- `F q₂' ≤ g q₂ ≤ F x ≤ g q₁ ≤ F q₁'`
    have h1 : F (q₂' : ℝ) ≤ g ⟨q₂, hq₂_pos⟩ := hF_le_g (Rat.cast_pos.mpr hq₂'_pos) ⟨q₂, hq₂_pos⟩ hq₂'_lo
    have h2 : g ⟨q₁, hq₁_pos⟩ ≤ F (q₁' : ℝ) := hF_ge_g (Rat.cast_pos.mpr hq₁'_pos) ⟨q₁, hq₁_pos⟩ hq₁_lo
    have hd1 : dist (F (q₁' : ℝ)) (F x) < ε := by
      apply hδ_spec (Set.mem_Ioi.mpr (Rat.cast_pos.mpr hq₁'_pos))
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [lt_of_le_of_lt (le_max_right 0 (x - δ)) hq₁'_lo]
    have hd2 : dist (F (q₂' : ℝ)) (F x) < ε := by
      apply hδ_spec (Set.mem_Ioi.mpr (Rat.cast_pos.mpr hq₂'_pos))
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    rw [Real.dist_eq, abs_lt] at hd1 hd2
    -- `g q₁ - F x < ε` and `F x - g q₂ < ε`
    have hε₁ : 0 < ε - (g ⟨q₁, hq₁_pos⟩ - F x) := by linarith
    have hε₂ : 0 < ε - (F x - g ⟨q₂, hq₂_pos⟩) := by linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg_tend ⟨q₁, hq₁_pos⟩) _ hε₁
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hg_tend ⟨q₂, hq₂_pos⟩) _ hε₂
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have hfk_hi : f (φ k) x ≤ f (φ k) (q₁ : ℝ) :=
      hanti (φ k) (Set.mem_Ioi.mpr (Rat.cast_pos.mpr hq₁_pos)) hx hq₁_hi.le
    have hfk_lo : f (φ k) (q₂ : ℝ) ≤ f (φ k) x :=
      hanti (φ k) hx (Set.mem_Ioi.mpr (Rat.cast_pos.mpr hq₂_pos)) hq₂_lo.le
    have hk1 := hN₁ k (le_trans (le_max_left _ _) hk)
    have hk2 := hN₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, abs_lt] at hk1 hk2 ⊢
    constructor <;> linarith
  -- Exceptional set of discontinuities is countable ⇒ measure zero
  have hD_count : {x ∈ Ioi (0 : ℝ) | ¬ContinuousWithinAt F (Ioi 0) x}.Countable :=
    hF_anti.countable_not_continuousWithinAt
  have hbad_null : volume ({(0 : ℝ)} ∪ {x ∈ Ioi (0 : ℝ) | ¬ContinuousWithinAt F (Ioi 0) x} ∪
      Neg.neg '' {x ∈ Ioi (0 : ℝ) | ¬ContinuousWithinAt F (Ioi 0) x}) = 0 := by
    have hcount : ({(0 : ℝ)} ∪ {x ∈ Ioi (0 : ℝ) | ¬ContinuousWithinAt F (Ioi 0) x} ∪
        Neg.neg '' {x ∈ Ioi (0 : ℝ) | ¬ContinuousWithinAt F (Ioi 0) x}).Countable :=
      ((Set.countable_singleton 0).union hD_count).union (hD_count.image _)
    exact hcount.measure_zero volume
  refine ⟨φ, F, hφ_mono, hF_even, hF_anti, hF_nn, hF_dom, ?_⟩
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hbad_null
  by_contra hnot
  simp only [mem_union, mem_singleton_iff, mem_setOf_eq, mem_image, not_or, not_and,
             Classical.not_not] at hnot
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hpos' : 0 < -x := neg_pos.mpr hneg
    have hcont' : ContinuousWithinAt F (Ioi 0) (-x) := by
      by_contra hnc
      exact hnot.2 ⟨-x, ⟨hpos', hnc⟩, neg_neg x⟩
    have ht := hconv_pos (-x) hpos' hcont'
    have heq_fn : (fun k => f (φ k) x) = fun k => f (φ k) (-x) := by
      ext k; exact (heven (φ k) x).symm
    change ¬Tendsto (fun k => f (φ k) x) atTop (nhds (F x)) at hx
    rw [heq_fn, ← hF_even x] at hx
    exact hx ht
  · exact hnot.1.1 rfl
  · exact hx (hconv_pos x hpos (hnot.1.2 hpos))

/-! ### 5. Dominated convergence in `L^(4/3)`, convolution convergence, and Fatou -/

lemma l43_tendsto_zero_of_ae_tendsto {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hf_m : ∀ n, AEStronglyMeasurable (f n) volume)
    (hF_m : AEStronglyMeasurable F volume)
    (hf_nn : ∀ n x, 0 ≤ f n x)
    (hF_nn : ∀ x, 0 ≤ F x)
    (hf_dom : ∀ n x, x ≠ 0 → f n x ≤ domEnv x)
    (hF_dom : ∀ x, x ≠ 0 → F x ≤ domEnv x)
    (hae : ∀ᵐ x : ℝ, Tendsto (fun n => f n x) atTop (nhds (F x))) :
    Tendsto (fun n => ∫ x, |f n x - F x| ^ (4 / 3 : ℝ)) atTop (nhds 0) := by
  have hzero : ∫ _x : ℝ, (0 : ℝ) = 0 := integral_zero ℝ ℝ
  rw [← hzero]
  refine tendsto_integral_of_dominated_convergence (fun x => (domEnv x) ^ (4 / 3 : ℝ))
    (fun n => (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable ((hf_m n).sub hF_m)))
    domEnv_rpow_integrable ?_ ?_
  · intro n
    have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne0] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have habs : |f n x - F x| ≤ domEnv x := by
      rw [abs_le]; constructor <;> linarith [hf_nn n x, hF_nn x, hf_dom n x hx, hF_dom x hx]
    exact Real.rpow_le_rpow (abs_nonneg _) habs (by norm_num)
  · filter_upwards [hae] with x hx
    have hsub : Tendsto (fun n => |f n x - F x|) atTop (nhds 0) := by
      have h := (hx.sub (tendsto_const_nhds (x := F x))).abs
      simpa using h
    have hrpow := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).tendsto 0).comp hsub
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)] using hrpow

lemma l2Sq_conv_tendsto_of_ae_tendsto {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hf_m : ∀ n, AEStronglyMeasurable (f n) volume)
    (hg_m : ∀ n, AEStronglyMeasurable (g n) volume)
    (hF_m : AEStronglyMeasurable F volume)
    (hG_m : AEStronglyMeasurable G volume)
    (hf_nn : ∀ n x, 0 ≤ f n x) (hg_nn : ∀ n x, 0 ≤ g n x)
    (hF_nn : ∀ x, 0 ≤ F x) (hG_nn : ∀ x, 0 ≤ G x)
    (hf_dom : ∀ n x, x ≠ 0 → f n x ≤ domEnv x)
    (hg_dom : ∀ n x, x ≠ 0 → g n x ≤ domEnv x)
    (hF_dom : ∀ x, x ≠ 0 → F x ≤ domEnv x)
    (hG_dom : ∀ x, x ≠ 0 → G x ≤ domEnv x)
    (hf_ae : ∀ᵐ x : ℝ, Tendsto (fun n => f n x) atTop (nhds (F x)))
    (hg_ae : ∀ᵐ x : ℝ, Tendsto (fun n => g n x) atTop (nhds (G x))) :
    HasFiniteL2 (conv F G) ∧
    Tendsto (fun n => l2Sq (conv (f n) (g n))) atTop (nhds (l2Sq (conv F G))) := by
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  have hint43 : ∀ {h : ℝ → ℝ}, AEStronglyMeasurable h volume → (∀ x, 0 ≤ h x) →
      (∀ x, x ≠ 0 → h x ≤ domEnv x) → Integrable (fun x => |h x| ^ (4 / 3 : ℝ)) volume := by
    intro h hm hnn hdom
    refine domEnv_rpow_integrable.mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
        (by simpa only [Real.norm_eq_abs] using hm.norm)) ?_
    filter_upwards [hne0] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (hnn x)]
    exact Real.rpow_le_rpow (hnn x) (hdom x hx) (by norm_num)
  have hF43 := hint43 hF_m hF_nn hF_dom
  have hG43 := hint43 hG_m hG_nn hG_dom
  have hFG_l2 := (young_four_thirds_l2 hF_m hG_m hF43 hG43).1
  refine ⟨hFG_l2, ?_⟩
  -- Show `l2Norm (conv (f n) (g n) - conv F G) → 0`, then square!
  have hnorm_tend : Tendsto (fun n => l2Norm (fun x => conv (f n) (g n) x - conv F G x)) atTop (nhds 0) := by
    have htf := l43_tendsto_zero_of_ae_tendsto hf_m hF_m hf_nn hF_nn hf_dom hF_dom hf_ae
    have htg := l43_tendsto_zero_of_ae_tendsto hg_m hG_m hg_nn hG_nn hg_dom hG_dom hg_ae
    set Cdom := (∫ x, (domEnv x) ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)
    have hCdom_nn : 0 ≤ Cdom := Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (domEnv_nonneg _) _) _
    have hbd : ∀ n, l2Norm (fun x => conv (f n) (g n) x - conv F G x) ≤
        Real.sqrt ((∫ x, |f n x - F x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) * Cdom) +
        Real.sqrt (Cdom * (∫ x, |g n x - G x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by
      intro n
      have hfn43 := hint43 (hf_m n) (hf_nn n) (hf_dom n)
      have hgn43 := hint43 (hg_m n) (hg_nn n) (hg_dom n)
      have hsub_f43 : Integrable (fun x => |f n x - F x| ^ (4 / 3 : ℝ)) volume := by
        refine domEnv_rpow_integrable.mono'
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
            (continuous_abs.comp_aestronglyMeasurable ((hf_m n).sub hF_m))) ?_
        filter_upwards [hne0] with x hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have habs : |f n x - F x| ≤ domEnv x := by
          rw [abs_le]; constructor <;> linarith [hf_nn n x, hF_nn x, hf_dom n x hx, hF_dom x hx]
        exact Real.rpow_le_rpow (abs_nonneg _) habs (by norm_num)
      have hsub_g43 : Integrable (fun x => |g n x - G x| ^ (4 / 3 : ℝ)) volume := by
        refine domEnv_rpow_integrable.mono'
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
            (continuous_abs.comp_aestronglyMeasurable ((hg_m n).sub hG_m))) ?_
        filter_upwards [hne0] with x hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have habs : |g n x - G x| ≤ domEnv x := by
          rw [abs_le]; constructor <;> linarith [hg_nn n x, hG_nn x, hg_dom n x hx, hG_dom x hx]
        exact Real.rpow_le_rpow (abs_nonneg _) habs (by norm_num)
      have ⟨h1_l2, h1_sq⟩ := young_four_thirds_l2 ((hf_m n).sub hF_m) (hg_m n) hsub_f43 hgn43
      have ⟨h2_l2, h2_sq⟩ := young_four_thirds_l2 hF_m ((hg_m n).sub hG_m) hF43 hsub_g43
      -- Pointwise a.e. identity `conv (f n) (g n) x - conv F G x = conv (f n - F) (g n) x + conv F (g n - G) x`
      -- Note: all four convolutions are finite a.e. (and in fact we only need a.e. equality for `l2Norm`!)
      have hsplit_ae : (fun x => conv (f n) (g n) x - conv F G x) =ᵐ[volume]
          fun x => conv (fun y => f n y - F y) (g n) x + conv F (fun y => g n y - G y) x := by
        -- For a.e. `x`, `y ↦ domEnv y * domEnv (x - y)` is integrable (since `domEnv ∈ L^(4/3)`)!
        have hdom_l2 := (young_four_thirds_l2 domEnv_measurable.aestronglyMeasurable
          domEnv_measurable.aestronglyMeasurable
          (by simpa only [abs_of_nonneg (domEnv_nonneg _)] using domEnv_rpow_integrable)
          (by simpa only [abs_of_nonneg (domEnv_nonneg _)] using domEnv_rpow_integrable)).1
        -- Even simpler: `y ↦ |domEnv y|^(4/3) * |domEnv (x - y)|^(4/3)` is integrable a.e.,
        -- hence `y ↦ domEnv y * domEnv (x - y)` is integrable a.e. by Young's CS!
        have hprod0 : Integrable (fun p : ℝ × ℝ => (domEnv p.1) ^ (4 / 3 : ℝ) * (domEnv p.2) ^ (4 / 3 : ℝ))
            (volume.prod volume) := domEnv_rpow_integrable.mul_prod domEnv_rpow_integrable
        have hprod : Integrable (fun p : ℝ × ℝ => (domEnv p.2) ^ (4 / 3 : ℝ) * (domEnv (p.1 - p.2)) ^ (4 / 3 : ℝ))
            (volume.prod volume) := by
          have h := (measurePreserving_sub_snd_prod.integrable_comp_emb subSndEquiv.measurableEmbedding).mpr hprod0
          have heq : (fun p : ℝ × ℝ => (domEnv p.2) ^ (4 / 3 : ℝ) * (domEnv (p.1 - p.2)) ^ (4 / 3 : ℝ)) =
              (fun p : ℝ × ℝ => (domEnv p.1) ^ (4 / 3 : ℝ) * (domEnv p.2) ^ (4 / 3 : ℝ)) ∘ subSndEquiv := by
            ext p; simp [subSndEquiv, mul_comm]
          rwa [heq]
        filter_upwards [hprod.prod_right_ae] with x hxy
        have hdom_xy : Integrable (fun y => domEnv y * domEnv (x - y)) volume := by
          have hd23_m : AEStronglyMeasurable (fun y => (domEnv y) ^ (2 / 3 : ℝ)) volume :=
            (domEnv_measurable.pow_const _).aestronglyMeasurable
          have hd23_sub_m : AEStronglyMeasurable (fun y => (domEnv (x - y)) ^ (2 / 3 : ℝ)) volume :=
            ((domEnv_measurable.comp (measurable_const.sub measurable_id)).pow_const _).aestronglyMeasurable
          have hd23_l2 : HasFiniteL2 (fun y => (domEnv y) ^ (2 / 3 : ℝ)) := by
            rw [HasFiniteL2, memLp_two_iff_integrable_sq hd23_m]
            have heq : (fun y => ((domEnv y) ^ (2 / 3 : ℝ)) ^ 2) = fun y => (domEnv y) ^ (4 / 3 : ℝ) := by
              ext y; rw [← Real.rpow_natCast, ← Real.rpow_mul (domEnv_nonneg _)]; norm_num
            rw [heq]; exact domEnv_rpow_integrable
          have hd23_sub_l2 : HasFiniteL2 (fun y => (domEnv (x - y)) ^ (2 / 3 : ℝ)) := by
            rw [HasFiniteL2, memLp_two_iff_integrable_sq hd23_sub_m]
            have heq : (fun y => ((domEnv (x - y)) ^ (2 / 3 : ℝ)) ^ 2) = fun y => (domEnv (x - y)) ^ (4 / 3 : ℝ) := by
              ext y; rw [← Real.rpow_natCast, ← Real.rpow_mul (domEnv_nonneg _)]; norm_num
            rw [heq]; exact domEnv_rpow_integrable.comp_sub_left x
          have hA_l2 : HasFiniteL2 (fun y => (domEnv y) ^ (2 / 3 : ℝ) * (domEnv (x - y)) ^ (2 / 3 : ℝ)) := by
            have hm : AEStronglyMeasurable (fun y => (domEnv y) ^ (2 / 3 : ℝ) * (domEnv (x - y)) ^ (2 / 3 : ℝ)) volume :=
              hd23_m.mul hd23_sub_m
            rw [HasFiniteL2, memLp_two_iff_integrable_sq hm]
            have heq : (fun y => ((domEnv y) ^ (2 / 3 : ℝ) * (domEnv (x - y)) ^ (2 / 3 : ℝ)) ^ 2) =
                fun y => (domEnv y) ^ (4 / 3 : ℝ) * (domEnv (x - y)) ^ (4 / 3 : ℝ) := by
              ext y; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                         ← Real.rpow_mul (domEnv_nonneg _), ← Real.rpow_mul (domEnv_nonneg _)]; norm_num
            rwa [heq]
          have hB_l2 : HasFiniteL2 (fun y => (domEnv y) ^ (1 / 3 : ℝ) * (domEnv (x - y)) ^ (1 / 3 : ℝ)) := by
            have hd13_m : AEStronglyMeasurable (fun y => (domEnv y) ^ (1 / 3 : ℝ)) volume :=
              (domEnv_measurable.pow_const _).aestronglyMeasurable
            have hd13_sub_m : AEStronglyMeasurable (fun y => (domEnv (x - y)) ^ (1 / 3 : ℝ)) volume :=
              ((domEnv_measurable.comp (measurable_const.sub measurable_id)).pow_const _).aestronglyMeasurable
            have hm : AEStronglyMeasurable (fun y => (domEnv y) ^ (1 / 3 : ℝ) * (domEnv (x - y)) ^ (1 / 3 : ℝ)) volume :=
              hd13_m.mul hd13_sub_m
            rw [HasFiniteL2, memLp_two_iff_integrable_sq hm]
            have heq : (fun y => ((domEnv y) ^ (1 / 3 : ℝ) * (domEnv (x - y)) ^ (1 / 3 : ℝ)) ^ 2) =
                fun y => (domEnv y) ^ (2 / 3 : ℝ) * (domEnv (x - y)) ^ (2 / 3 : ℝ) := by
              ext y; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                         ← Real.rpow_mul (domEnv_nonneg _), ← Real.rpow_mul (domEnv_nonneg _)]; norm_num
            rw [heq]; exact integrable_fun_mul hd23_l2 hd23_sub_l2
          have hprod_eq : (fun y => domEnv y * domEnv (x - y)) =
              fun y => ((domEnv y) ^ (2 / 3 : ℝ) * (domEnv (x - y)) ^ (2 / 3 : ℝ)) *
                       ((domEnv y) ^ (1 / 3 : ℝ) * (domEnv (x - y)) ^ (1 / 3 : ℝ)) := by
            ext y
            have h1 : (domEnv y) ^ (2 / 3 : ℝ) * (domEnv y) ^ (1 / 3 : ℝ) = domEnv y := by
              by_cases h0 : domEnv y = 0
              · rw [h0, Real.zero_rpow (by norm_num), zero_mul]
              · rw [← Real.rpow_add (lt_of_le_of_ne (domEnv_nonneg _) (Ne.symm h0))]; norm_num
            have h2 : (domEnv (x - y)) ^ (2 / 3 : ℝ) * (domEnv (x - y)) ^ (1 / 3 : ℝ) = domEnv (x - y) := by
              by_cases h0 : domEnv (x - y) = 0
              · rw [h0, Real.zero_rpow (by norm_num), zero_mul]
              · rw [← Real.rpow_add (lt_of_le_of_ne (domEnv_nonneg _) (Ne.symm h0))]; norm_num
            calc domEnv y * domEnv (x - y)
                = ((domEnv y) ^ (2 / 3 : ℝ) * (domEnv y) ^ (1 / 3 : ℝ)) *
                  ((domEnv (x - y)) ^ (2 / 3 : ℝ) * (domEnv (x - y)) ^ (1 / 3 : ℝ)) := by rw [h1, h2]
              _ = _ := by ring
          rw [hprod_eq]; exact integrable_fun_mul hA_l2 hB_l2
        have hdom_mul : ∀ {p q : ℝ → ℝ}, AEStronglyMeasurable p volume → AEStronglyMeasurable q volume →
            (∀ y, 0 ≤ p y) → (∀ y, 0 ≤ q y) → (∀ y, y ≠ 0 → p y ≤ domEnv y) → (∀ y, y ≠ 0 → q y ≤ domEnv y) →
            Integrable (fun y => p y * q (x - y)) volume := by
          intro p q hp_m hq_m hp_nn hq_nn hp_d hq_d
          have hne_sub : ∀ᵐ y : ℝ, x - y ≠ 0 := by
            have h := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae hne0
            simpa only [Function.comp_def] using h
          refine hdom_xy.mono' (hp_m.mul (hq_m.comp_measurePreserving (measurePreserving_sub_left_vol x))) ?_
          filter_upwards [hne0, hne_sub] with y hy1 hy2
          rw [Real.norm_of_nonneg (mul_nonneg (hp_nn y) (hq_nn (x - y)))]
          exact mul_le_mul (hp_d y hy1) (hq_d (x - y) hy2) (hq_nn _) (domEnv_nonneg _)
        have hi_fg := hdom_mul (hf_m n) (hg_m n) (hf_nn n) (hg_nn n) (hf_dom n) (hg_dom n)
        have hi_Fg := hdom_mul hF_m (hg_m n) hF_nn (hg_nn n) hF_dom (hg_dom n)
        have hi_FG := hdom_mul hF_m hG_m hF_nn hG_nn hF_dom hG_dom
        unfold conv
        have h1 : (fun y => (f n y - F y) * g n (x - y)) =
            fun y => f n y * g n (x - y) - F y * g n (x - y) := by ext y; ring
        have h2 : (fun y => F y * (g n (x - y) - G (x - y))) =
            fun y => F y * g n (x - y) - F y * G (x - y) := by ext y; ring
        rw [h1, h2, integral_sub hi_fg hi_Fg, integral_sub hi_Fg hi_FG]; ring
      have hnorm_eq : l2Norm (fun x => conv (f n) (g n) x - conv F G x) =
          l2Norm (fun x => conv (fun y => f n y - F y) (g n) x + conv F (fun y => g n y - G y) x) := by
        unfold l2Norm l2Sq; congr 1
        exact integral_congr_ae (hsplit_ae.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
      rw [hnorm_eq]
      have htri := l2Norm_add_le h1_l2 h2_l2
      have hgn_le : (∫ x, |g n x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ Cdom := by
        refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ (by norm_num)
        refine integral_mono_ae hgn43 domEnv_rpow_integrable (hne0.mono fun x hx => ?_)
        dsimp only; rw [abs_of_nonneg (hg_nn n x)]
        exact Real.rpow_le_rpow (hg_nn n x) (hg_dom n x hx) (by norm_num)
      have hF_le : (∫ x, |F x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ Cdom := by
        refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ (by norm_num)
        refine integral_mono_ae hF43 domEnv_rpow_integrable (hne0.mono fun x hx => ?_)
        dsimp only; rw [abs_of_nonneg (hF_nn x)]
        exact Real.rpow_le_rpow (hF_nn x) (hF_dom x hx) (by norm_num)
      have hb1 : l2Norm (conv (fun y => f n y - F y) (g n)) ≤
          Real.sqrt ((∫ x, |f n x - F x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) * Cdom) := by
        unfold l2Norm
        exact Real.sqrt_le_sqrt (h1_sq.trans (mul_le_mul_of_nonneg_left hgn_le
          (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)))
      have hb2 : l2Norm (conv F (fun y => g n y - G y)) ≤
          Real.sqrt (Cdom * (∫ x, |g n x - G x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by
        unfold l2Norm
        exact Real.sqrt_le_sqrt (h2_sq.trans (mul_le_mul_of_nonneg_right hF_le
          (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)))
      exact htri.trans (add_le_add hb1 hb2)
    have hrhs_tend : Tendsto (fun n =>
        Real.sqrt ((∫ x, |f n x - F x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) * Cdom) +
        Real.sqrt (Cdom * (∫ x, |g n x - G x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => Real.sqrt ((∫ x, |f n x - F x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) * Cdom))
          atTop (nhds 0) := by
        have h0 : Tendsto (fun n => (∫ x, |f n x - F x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) * Cdom) atTop (nhds 0) := by
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
            (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).tendsto 0).comp htf).mul_const Cdom
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h0
      have h2 : Tendsto (fun n => Real.sqrt (Cdom * (∫ x, |g n x - G x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)))
          atTop (nhds 0) := by
        have h0 : Tendsto (fun n => Cdom * (∫ x, |g n x - G x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)) atTop (nhds 0) := by
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
            tendsto_const_nhds.mul (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).tendsto 0).comp htg)
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h0
      simpa using h1.add h2
    exact squeeze_zero (fun n => l2Norm_nonneg _) hbd hrhs_tend
  -- From `‖conv (f n) (g n) - conv F G‖₂ → 0`, get `l2Norm (conv (f n) (g n)) → l2Norm (conv F G)`, then square!
  have hnorm_fg : Tendsto (fun n => l2Norm (conv (f n) (g n))) atTop (nhds (l2Norm (conv F G))) := by
    have hdiff_le : ∀ n, |l2Norm (conv (f n) (g n)) - l2Norm (conv F G)| ≤
        l2Norm (fun x => conv (f n) (g n) x - conv F G x) := by
      intro n
      have hfg_l2 := (young_four_thirds_l2 (hf_m n) (hg_m n)
        (hint43 (hf_m n) (hf_nn n) (hf_dom n)) (hint43 (hg_m n) (hg_nn n) (hg_dom n))).1
      have h1 : l2Norm (conv (f n) (g n)) ≤
          l2Norm (fun x => conv (f n) (g n) x - conv F G x) + l2Norm (conv F G) := by
        have heq : conv (f n) (g n) = fun x => (conv (f n) (g n) x - conv F G x) + conv F G x := by
          ext x; ring
        conv_lhs => rw [heq]
        exact l2Norm_add_le (hasFiniteL2_fun_sub hfg_l2 hFG_l2) hFG_l2
      have h2 : l2Norm (conv F G) ≤
          l2Norm (fun x => conv (f n) (g n) x - conv F G x) + l2Norm (conv (f n) (g n)) := by
        have heq : conv F G = fun x => conv (f n) (g n) x - (conv (f n) (g n) x - conv F G x) := by
          ext x; ring
        conv_lhs => rw [heq]
        have := l2Norm_sub_le hfg_l2 (hasFiniteL2_fun_sub hfg_l2 hFG_l2)
        linarith
      rw [abs_le]; constructor <;> linarith
    rw [Metric.tendsto_atTop] at hnorm_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hnorm_tend ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l2Norm_nonneg _)] at h
    exact (hdiff_le n).trans_lt h
  have hsq_tend := hnorm_fg.pow 2
  simpa only [l2Norm_sq] using hsq_tend

/-- Fatou's lemma for nonnegative real functions: if `f n ≥ 0`, `f n → F` a.e., and `∫ f n ≤ C`,
then `Integrable F volume` and `∫ F ≤ C`. -/
lemma fatou_integral_le {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {C : ℝ}
    (hf_int : ∀ n, Integrable (f n) volume)
    (hF_m : AEStronglyMeasurable F volume)
    (hf_nn : ∀ n x, 0 ≤ f n x) (hF_nn : ∀ x, 0 ≤ F x)
    (hae : ∀ᵐ x : ℝ, Tendsto (fun n => f n x) atTop (nhds (F x)))
    (hle : ∀ n, ∫ x, f n x ≤ C) (hC : 0 ≤ C) :
    Integrable F volume ∧ ∫ x, F x ≤ C := by
  have hlint_le : ∫⁻ x, ENNReal.ofReal (F x) ≤ ENNReal.ofReal C := by
    have hliminf : (fun x => ENNReal.ofReal (F x)) =ᵐ[volume]
        fun x => liminf (fun n => ENNReal.ofReal (f n x)) atTop := by
      filter_upwards [hae] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto (F x)).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hliminf]
    calc ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop
        ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x)) atTop :=
          lintegral_liminf_le' (fun n => (hf_int n).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (ae_of_all _ (hf_nn n))]
          exact ENNReal.ofReal_le_ofReal (hle n)
  have hF_int : Integrable F volume := by
    refine ⟨hF_m, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x => ‖F x‖ₑ) = fun x => ENNReal.ofReal (F x) := by
      ext x; rw [Real.enorm_eq_ofReal (hF_nn x)]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC,
      ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nn)]
  exact hlint_le

/-- Fatou's lemma for `L²`: if `f n ≥ 0`, `f n → F` a.e., and `l2Sq (f n) ≤ U n` with `U n → U`,
then `HasFiniteL2 F` and `l2Sq F ≤ U`. -/
lemma fatou_l2Sq_le {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {U : ℕ → ℝ} {U₀ : ℝ}
    (hf_l2 : ∀ n, HasFiniteL2 (f n))
    (hF_m : AEStronglyMeasurable F volume)
    (hae : ∀ᵐ x : ℝ, Tendsto (fun n => f n x) atTop (nhds (F x)))
    (hle : ∀ n, l2Sq (f n) ≤ U n)
    (hU_tend : Tendsto U atTop (nhds U₀)) (hU₀ : 0 ≤ U₀) :
    HasFiniteL2 F ∧ l2Sq F ≤ U₀ := by
  have hlint_le : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ≤ ENNReal.ofReal U₀ := by
    have hliminf : (fun x => ENNReal.ofReal (F x ^ 2)) =ᵐ[volume]
        fun x => liminf (fun n => ENNReal.ofReal (f n x ^ 2)) atTop := by
      filter_upwards [hae] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto (F x ^ 2)).comp (hx.pow 2)).liminf_eq.symm
    rw [lintegral_congr_ae hliminf]
    calc ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x ^ 2)) atTop
        ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x ^ 2)) atTop :=
          lintegral_liminf_le' (fun n => (hf_l2 n).integrable_sq.aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun n => ENNReal.ofReal (U n)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
            (by isBoundedDefault) (by isBoundedDefault)
          rw [← ofReal_integral_eq_lintegral_ofReal (hf_l2 n).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal U₀ := ((ENNReal.continuous_ofReal.tendsto U₀).comp hU_tend).liminf_eq
  have hsq_int : Integrable (fun x => F x ^ 2) volume := by
    refine ⟨hF_m.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x => ‖F x ^ 2‖ₑ) = fun x => ENNReal.ofReal (F x ^ 2) := by
      ext x; rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hF_m).mpr hsq_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hU₀, l2Sq,
      ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ => sq_nonneg _)]
  exact hlint_le

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
