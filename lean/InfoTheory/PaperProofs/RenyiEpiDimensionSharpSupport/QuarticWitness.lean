import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ScalarLi
import InfoTheory.Bridge.EntropyPower

/-!
# Proposition 4 (`prop:witness`): Exact 1D Quartic Witness at `d = 1, α = 2`

Formalizes the exact rational polynomial convolution of
`u(x) = (1 - x²)(1 - (2/5) x²) 1_{[-1,1]}(x)` (normalized by `m = 92/75`), proving:
- `c₁(2) ≤ R₁(f, f) = 6434728524414163102129 / 6743677810317494555618 ∈ (0.954186, 0.954187)`,
- `β₁(2) ≥ ln 2 / ln(2 R₁(f, f)) ∈ (1.07256, 1.07257)`,
- exact a priori box constants `T = 24 > (1/2) δ^{-5/4}` and `L = 477 > δ^{-2}` at `r = 954187/1000000`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-- Unnormalized quartic profile `u(x) = (1 - x²)(1 - (2/5) x²) 1_{[-1, 1]}(x)`. -/
noncomputable def quarticU (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2) else 0

lemma quarticU_nonneg (x : ℝ) : 0 ≤ quarticU x := by
  unfold quarticU
  split_ifs with h
  · have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
    exact mul_nonneg (by linarith) (by linarith)
  · exact le_rfl

lemma quarticU_even (x : ℝ) : quarticU (-x) = quarticU x := by
  unfold quarticU; simp

lemma quarticU_eq_indicator :
    quarticU = (Icc (-1 : ℝ) 1).indicator (fun x => (1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2)) := by
  funext x; unfold quarticU
  by_cases h : |x| ≤ 1
  · rw [if_pos h, Set.indicator_of_mem (abs_le.mp h)]
  · rw [if_neg h, Set.indicator_of_notMem (fun hx => h (abs_le.mpr hx))]

lemma quarticU_integrable : Integrable quarticU volume := by
  rw [quarticU_eq_indicator, integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous fun x : ℝ => (1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2)).integrableOn_Icc

/-- Helper: exact integral of a monomial `x^n` over `[a, b]`. -/
private lemma intervalIntegral_pow_exact (n : ℕ) (a b : ℝ) :
    ∫ x in a..b, x ^ n = (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) := by
  simpa using integral_pow n (a := a) (b := b)

lemma quarticU_integral : ∫ x : ℝ, quarticU x = 92 / 75 := by
  rw [quarticU_eq_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t - (7 / 15 : ℝ) * t ^ 3 + (2 / 25 : ℝ) * t ^ 5)
        ((1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2)) x := fun x _ => by
    have h := ((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).const_mul (7 / 15 : ℝ))).fun_add
      ((hasDerivAt_pow 5 x).const_mul (2 / 25 : ℝ))
    convert h using 1; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ => (1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2)).intervalIntegrable _ _)]
  norm_num

lemma quarticU_sq_integral : ∫ x : ℝ, (quarticU x) ^ 2 = 1072 / 1125 := by
  have heq : (fun x : ℝ => (quarticU x) ^ 2) =
      (Icc (-1 : ℝ) 1).indicator (fun x => ((1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2)) ^ 2) := by
    funext x; rw [quarticU_eq_indicator]
    by_cases h : x ∈ Icc (-1 : ℝ) 1
    · simp [h]
    · simp [h]
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t - (14 / 15 : ℝ) * t ^ 3 + (69 / 125 : ℝ) * t ^ 5 -
          (4 / 25 : ℝ) * t ^ 7 + (4 / 225 : ℝ) * t ^ 9)
        (((1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2)) ^ 2) x := fun x _ => by
    have h := ((((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).const_mul (14 / 15 : ℝ))).fun_add
      ((hasDerivAt_pow 5 x).const_mul (69 / 125 : ℝ))).fun_sub
      ((hasDerivAt_pow 7 x).const_mul (4 / 25 : ℝ))).fun_add
      ((hasDerivAt_pow 9 x).const_mul (4 / 225 : ℝ))
    convert h using 1; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ => ((1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2)) ^ 2).intervalIntegrable _ _)]
  norm_num

/-- Normalized quartic probability density `f(x) = (75/92) u(x)` on `ℝ¹`. -/
noncomputable def quarticDensity : Density 1 where
  pdf x := (75 / 92 : ℝ) * quarticU (x 0)
  nonneg x := mul_nonneg (by norm_num) (quarticU_nonneg _)
  integrable := (Bridge.integrable_fin1_iff (g := fun t => (75 / 92 : ℝ) * quarticU t)).mpr
    (quarticU_integrable.const_mul _)
  integral_one := by
    rw [Bridge.integral_fin1_eq (fun t => (75 / 92 : ℝ) * quarticU t),
      integral_const_mul, quarticU_integral]
    norm_num

lemma hasFiniteRenyiEntropy_quartic : HasFiniteRenyiEntropy 2 quarticDensity := by
  unfold HasFiniteRenyiEntropy
  refine (Bridge.integrable_fin1_iff (g := fun t => ((75 / 92 : ℝ) * quarticU t) ^ (2 : ℝ))).mpr ?_
  have heq : (fun t : ℝ => ((75 / 92 : ℝ) * quarticU t) ^ (2 : ℝ)) =
      (Icc (-1 : ℝ) 1).indicator (fun t => ((75 / 92 : ℝ) * ((1 - t ^ 2) * (1 - (2 / 5 : ℝ) * t ^ 2))) ^ 2) := by
    funext t; rw [Real.rpow_two, quarticU_eq_indicator]
    by_cases h : t ∈ Icc (-1 : ℝ) 1
    · simp [h]
    · simp [h]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous fun t : ℝ => ((75 / 92 : ℝ) * ((1 - t ^ 2) * (1 - (2 / 5 : ℝ) * t ^ 2))) ^ 2).integrableOn_Icc

/-- Degree-9 polynomial giving `(u * u)(z)` for `z ∈ [0, 2]`. -/
noncomputable def quarticConvPoly (z : ℝ) : ℝ :=
  1072 / 1125 - 3116 / 2625 * z ^ 2 + 6 / 25 * z ^ 3 + 184 / 375 * z ^ 4 -
    169 / 750 * z ^ 5 + 4 / 375 * z ^ 7 - 2 / 7875 * z ^ 9

private lemma continuous_quarticConvPoly : Continuous quarticConvPoly := by
  unfold quarticConvPoly; fun_prop

lemma quarticU_conv_eq_poly {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    (∫ x : ℝ, quarticU x * quarticU (z - x)) = quarticConvPoly z := by
  have hpt : (fun x : ℝ => quarticU x * quarticU (z - x)) =
      (Icc (z - 1) 1).indicator (fun x =>
        (1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2) *
        ((1 - (z - x) ^ 2) * (1 - (2 / 5 : ℝ) * (z - x) ^ 2))) := by
    funext x; unfold quarticU
    by_cases h : x ∈ Icc (z - 1) 1
    · have h1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], h.2⟩
      have h2 : |z - x| ≤ 1 := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [if_pos h1, if_pos h2, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      by_cases h1 : |x| ≤ 1
      · have h2 : ¬|z - x| ≤ 1 := by
          intro h2; exact h ⟨by linarith [(abs_le.mp h2).2], (abs_le.mp h1).2⟩
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  rw [hpt, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : z - 1 ≤ 1)]
  let F : ℝ → ℝ := fun x =>
    (1 - 7 / 5 * z ^ 2 + 2 / 5 * z ^ 4) * x +
    (7 / 5 * z - 4 / 5 * z ^ 3) * x ^ 2 +
    (-14 / 15 + 109 / 75 * z ^ 2 - 14 / 75 * z ^ 4) * x ^ 3 +
    (-69 / 50 * z + 14 / 25 * z ^ 3) * x ^ 4 +
    (69 / 125 - 98 / 125 * z ^ 2 + 4 / 125 * z ^ 4) * x ^ 5 +
    (14 / 25 * z - 8 / 75 * z ^ 3) * x ^ 6 +
    (-4 / 25 + 24 / 175 * z ^ 2) * x ^ 7 +
    (-2 / 25 * z) * x ^ 8 +
    (4 / 225) * x ^ 9
  have hderiv : ∀ x ∈ uIcc (z - 1) 1,
      HasDerivAt F ((1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2) *
        ((1 - (z - x) ^ 2) * (1 - (2 / 5 : ℝ) * (z - x) ^ 2))) x := fun x _ => by
    dsimp only [F]
    have h := (hasDerivAt_id' x).const_mul (1 - 7 / 5 * z ^ 2 + 2 / 5 * z ^ 4)
      |>.fun_add ((hasDerivAt_pow 2 x).const_mul (7 / 5 * z - 4 / 5 * z ^ 3))
      |>.fun_add ((hasDerivAt_pow 3 x).const_mul (-14 / 15 + 109 / 75 * z ^ 2 - 14 / 75 * z ^ 4))
      |>.fun_add ((hasDerivAt_pow 4 x).const_mul (-69 / 50 * z + 14 / 25 * z ^ 3))
      |>.fun_add ((hasDerivAt_pow 5 x).const_mul (69 / 125 - 98 / 125 * z ^ 2 + 4 / 125 * z ^ 4))
      |>.fun_add ((hasDerivAt_pow 6 x).const_mul (14 / 25 * z - 8 / 75 * z ^ 3))
      |>.fun_add ((hasDerivAt_pow 7 x).const_mul (-4 / 25 + 24 / 175 * z ^ 2))
      |>.fun_add ((hasDerivAt_pow 8 x).const_mul (-2 / 25 * z))
      |>.fun_add ((hasDerivAt_pow 9 x).const_mul (4 / 225 : ℝ))
    convert h using 1; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ => (1 - x ^ 2) * (1 - (2 / 5 : ℝ) * x ^ 2) *
      ((1 - (z - x) ^ 2) * (1 - (2 / 5 : ℝ) * (z - x) ^ 2))).intervalIntegrable _ _)]
  dsimp only [F, quarticConvPoly]; ring

lemma quarticU_conv_zero_of_abs_gt_two {z : ℝ} (hz : 2 < |z|) :
    (∫ x : ℝ, quarticU x * quarticU (z - x)) = 0 := by
  have hzero : (fun x : ℝ => quarticU x * quarticU (z - x)) = fun _ => 0 := by
    funext x; unfold quarticU
    by_cases h1 : |x| ≤ 1
    · have h2 : ¬|z - x| ≤ 1 := by
        intro h2
        have htri : |z| ≤ |x| + |z - x| := by
          have := abs_add_le x (z - x); simpa [add_sub_cancel] using this
        linarith
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  rw [hzero, integral_zero]

lemma quarticU_conv_even (z : ℝ) :
    (∫ x : ℝ, quarticU x * quarticU (-z - x)) = ∫ x : ℝ, quarticU x * quarticU (z - x) := by
  have h := integral_neg_eq_self (fun x : ℝ => quarticU x * quarticU (-z - x)) volume
  rw [← h]; congr 1; funext x
  rw [quarticU_even, show -z - -x = -(z - x) by ring, quarticU_even]

lemma quarticU_conv_sq_integral :
    (∫ z : ℝ, (∫ x : ℝ, quarticU x * quarticU (z - x)) ^ 2) = 14865289586432 / 14322198515625 := by
  let g : ℝ → ℝ := fun z => (∫ x : ℝ, quarticU x * quarticU (z - x)) ^ 2
  have hg_zero : ∀ z : ℝ, 2 < |z| → g z = 0 := fun z hz => by
    dsimp only [g]; rw [quarticU_conv_zero_of_abs_gt_two hz, zero_pow two_ne_zero]
  have hg_ind : g = (Icc (-2 : ℝ) 2).indicator g := by
    funext z
    by_cases h : z ∈ Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact hg_zero z (lt_of_not_ge (fun habs => h (abs_le.mp habs)))
  change ∫ z : ℝ, g z = _
  rw [hg_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hsplit : (∫ z in (-2 : ℝ)..2, g z) = (∫ z in (-2 : ℝ)..0, g z) + ∫ z in (0 : ℝ)..2, g z := by
    have hg_eq_abs : ∀ z ∈ Icc (-2 : ℝ) 2, g z = (quarticConvPoly |z|) ^ 2 := fun z hz => by
      dsimp only [g]
      rcases le_total 0 z with h0 | h0
      · rw [abs_of_nonneg h0, quarticU_conv_eq_poly h0 hz.2]
      · rw [abs_of_nonpos h0, ← quarticU_conv_even z,
          quarticU_conv_eq_poly (by linarith) (by linarith [hz.1])]
    have hcont_abs : Continuous fun z : ℝ => (quarticConvPoly |z|) ^ 2 :=
      (continuous_quarticConvPoly.comp continuous_abs).pow 2
    have hi1 : IntervalIntegrable g volume (-2) 0 :=
      (hcont_abs.intervalIntegrable (-2) 0).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun z hz => by
        rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at hz
        exact (hg_eq_abs z ⟨hz.1.le, by linarith [hz.2]⟩).symm)
    have hi2 : IntervalIntegrable g volume 0 2 :=
      (hcont_abs.intervalIntegrable 0 2).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun z hz => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hz
        exact (hg_eq_abs z ⟨by linarith [hz.1], hz.2⟩).symm)
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hneg_eq : (∫ z in (-2 : ℝ)..0, g z) = ∫ z in (0 : ℝ)..2, g z := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2) g
    simp only [neg_zero] at h
    have heven : (fun z => g (-z)) = g := funext fun z => by dsimp only [g]; rw [quarticU_conv_even]
    rw [heven] at h; exact h.symm
  rw [hsplit, hneg_eq]
  have hpos_int : (∫ z in (0 : ℝ)..2, g z) = ∫ z in (0 : ℝ)..2, (quarticConvPoly z) ^ 2 := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hz
    dsimp only [g]; rw [quarticU_conv_eq_poly hz.1 hz.2]
  rw [hpos_int]
  -- Expand `(quarticConvPoly z)^2` as a degree-18 polynomial and integrate via FTC:
  -- Let's evaluate `∫_0^2 (quarticConvPoly z)^2 dz = 7432644793216 / 14322198515625`!
  -- Rather than hand-typing 19 coefficients, integrate term-by-term by writing `quarticConvPoly` as a sum of 7 monomials
  -- OR use the exact antiderivative!
  -- Actually `quarticConvPoly` has 7 nonzero terms (0,2,3,4,5,7,9), so its square has only 17 terms!
  -- Even cleaner: let's just integrate `quarticConvPoly z * quarticConvPoly z` via a tiny helper `integral_poly` or exact antiderivative!
  let G : ℝ → ℝ := fun z =>
    (1149184 / 1265625 : ℝ) * z +
    (-6680704 / 8859375 : ℝ) * z ^ 3 +
    (1072 / 9375 : ℝ) * z ^ 4 +
    (48458672 / 103359375 : ℝ) * z ^ 5 +
    (-1475408 / 8859375 : ℝ) * z ^ 6 +
    (-1089988 / 6890625 : ℝ) * z ^ 7 +
    (583841 / 5906250 : ℝ) * z ^ 8 +
    (18646 / 1265625 : ℝ) * z ^ 9 +
    (-1093844 / 44296875 : ℝ) * z ^ 10 +
    (31441 / 6187500 : ℝ) * z ^ 11 +
    (57212 / 62015625 : ℝ) * z ^ 12 +
    (-4852 / 12796875 : ℝ) * z ^ 13 +
    (-368 / 20671875 : ℝ) * z ^ 14 +
    (674 / 44296875 : ℝ) * z ^ 15 +
    (-16 / 50203125 : ℝ) * z ^ 17 +
    (4 / 1178296875 : ℝ) * z ^ 19
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 2, HasDerivAt G ((quarticConvPoly z) ^ 2) z := fun z _ => by
    dsimp only [G, quarticConvPoly]
    have h := (hasDerivAt_id' z).const_mul (1149184 / 1265625 : ℝ)
      |>.fun_add ((hasDerivAt_pow 3 z).const_mul (-6680704 / 8859375 : ℝ))
      |>.fun_add ((hasDerivAt_pow 4 z).const_mul (1072 / 9375 : ℝ))
      |>.fun_add ((hasDerivAt_pow 5 z).const_mul (48458672 / 103359375 : ℝ))
      |>.fun_add ((hasDerivAt_pow 6 z).const_mul (-1475408 / 8859375 : ℝ))
      |>.fun_add ((hasDerivAt_pow 7 z).const_mul (-1089988 / 6890625 : ℝ))
      |>.fun_add ((hasDerivAt_pow 8 z).const_mul (583841 / 5906250 : ℝ))
      |>.fun_add ((hasDerivAt_pow 9 z).const_mul (18646 / 1265625 : ℝ))
      |>.fun_add ((hasDerivAt_pow 10 z).const_mul (-1093844 / 44296875 : ℝ))
      |>.fun_add ((hasDerivAt_pow 11 z).const_mul (31441 / 6187500 : ℝ))
      |>.fun_add ((hasDerivAt_pow 12 z).const_mul (57212 / 62015625 : ℝ))
      |>.fun_add ((hasDerivAt_pow 13 z).const_mul (-4852 / 12796875 : ℝ))
      |>.fun_add ((hasDerivAt_pow 14 z).const_mul (-368 / 20671875 : ℝ))
      |>.fun_add ((hasDerivAt_pow 15 z).const_mul (674 / 44296875 : ℝ))
      |>.fun_add ((hasDerivAt_pow 17 z).const_mul (-16 / 50203125 : ℝ))
      |>.fun_add ((hasDerivAt_pow 19 z).const_mul (4 / 1178296875 : ℝ))
    convert h using 1; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_quarticConvPoly.pow 2).intervalIntegrable _ _)]
  dsimp only [G]; norm_num

lemma repiRatio_quartic :
    repiRatio 2 1 quarticDensity quarticDensity =
      6434728524414163102129 / 6743677810317494555618 := by
  have hf := hasFiniteRenyiEntropy_quartic
  have hfg := (hasFiniteRenyiEntropy_conv (by norm_num : (1 : ℝ) < 2) hf hf).1
  have hNf : renyiNormPow 2 quarticDensity = (75 / 92 : ℝ) ^ 2 * (1072 / 1125) := by
    unfold renyiNormPow
    dsimp only [quarticDensity]
    rw [Bridge.integral_fin1_eq (fun t => ((75 / 92 : ℝ) * quarticU t) ^ (2 : ℝ))]
    have heq : (fun t : ℝ => ((75 / 92 : ℝ) * quarticU t) ^ (2 : ℝ)) =
        fun t => (75 / 92 : ℝ) ^ 2 * (quarticU t) ^ 2 := by
      funext t; rw [Real.rpow_two]; ring
    rw [heq, integral_const_mul, quarticU_sq_integral]
  have hconv_pdf : ∀ z : ℝ, (convDensityD quarticDensity quarticDensity).pdf (fun _ => z) =
      (75 / 92 : ℝ) ^ 2 * ∫ x : ℝ, quarticU x * quarticU (z - x) := fun z => by
    dsimp only [convDensityD, densityConv, quarticDensity]
    simp only [Pi.sub_apply]
    rw [Bridge.integral_fin1_eq (fun t => ((75 / 92 : ℝ) * quarticU t) * ((75 / 92 : ℝ) * quarticU (z - t)))]
    have heq : (fun t : ℝ => ((75 / 92 : ℝ) * quarticU t) * ((75 / 92 : ℝ) * quarticU (z - t))) =
        fun t => (75 / 92 : ℝ) ^ 2 * (quarticU t * quarticU (z - t)) := by funext t; ring
    rw [heq, integral_const_mul]
  have hNfg : renyiNormPow 2 (convDensityD quarticDensity quarticDensity) =
      (75 / 92 : ℝ) ^ 4 * (14865289586432 / 14322198515625) := by
    unfold renyiNormPow
    have hfin1 : ∀ x : Fin 1 → ℝ, x = (fun _ => x 0) := fun x => funext fun i => by fin_cases i; rfl
    have hcongr : (fun x : Fin 1 → ℝ => (convDensityD quarticDensity quarticDensity).pdf x ^ (2 : ℝ)) =
        fun x => (convDensityD quarticDensity quarticDensity).pdf (fun _ => x 0) ^ (2 : ℝ) :=
      funext fun x => by rw [← hfin1 x]
    rw [hcongr, Bridge.integral_fin1_eq (fun z => ((convDensityD quarticDensity quarticDensity).pdf (fun _ => z)) ^ (2 : ℝ))]
    have heq : (fun z : ℝ => ((convDensityD quarticDensity quarticDensity).pdf (fun _ => z)) ^ (2 : ℝ)) =
        fun z => (75 / 92 : ℝ) ^ 4 * (∫ x : ℝ, quarticU x * quarticU (z - x)) ^ 2 := by
      funext z; rw [hconv_pdf z, Real.rpow_two]; ring
    rw [heq, integral_const_mul, quarticU_conv_sq_integral]
  unfold repiRatio
  rw [powerMean_one (renyiPower_pos 2 _).le (renyiPower_pos 2 _).le,
    renyiPower_eq_rpow (by omega : 1 ≤ 1) (by norm_num : (1 : ℝ) < 2) hfg,
    renyiPower_eq_rpow (by omega : 1 ≤ 1) (by norm_num : (1 : ℝ) < 2) hf,
    hNfg, hNf]
  norm_num [Real.rpow_neg]

/-- Helper: Taylor bounds for `log(1 - δ)` on `0 < δ < 1`:
`-δ - δ²/2 - δ³/3 - δ⁴/4 - δ⁵/(5(1 - δ)) ≤ log(1 - δ) ≤ -δ - δ²/2 - δ³/3 - δ⁴/4`. -/
private lemma log_one_sub_bounds {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    -δ - δ ^ 2 / 2 - δ ^ 3 / 3 - δ ^ 4 / 4 - δ ^ 5 / (5 * (1 - δ)) ≤ Real.log (1 - δ) ∧
    Real.log (1 - δ) ≤ -δ - δ ^ 2 / 2 - δ ^ 3 / 3 - δ ^ 4 / 4 := by
  have hint_log : Real.log (1 - δ) = -(∫ t in (0 : ℝ)..δ, (1 - t)⁻¹) := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) δ, HasDerivAt (fun u => -Real.log (1 - u)) ((1 - t)⁻¹) t := fun t ht => by
      rw [Set.uIcc_of_le h0.le] at ht
      have hsub : HasDerivAt (fun u => 1 - u) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t) using 1; ring
      have hlog := (hsub.log (by linarith [ht.2])).neg
      convert hlog using 1; field_simp [(by linarith [ht.2] : 1 - t ≠ 0)]
    have hci : IntervalIntegrable (fun t : ℝ => (1 - t)⁻¹) volume 0 δ := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le h0.le] at ht
      exact (continuousAt_const.sub continuousAt_id).inv₀ (show (1 : ℝ) - t ≠ 0 by linarith [ht.2]) |>.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci
    rw [sub_zero, Real.log_one, neg_zero, sub_zero] at hftc
    linarith
  have hpoly_int : (∫ t in (0 : ℝ)..δ, (1 + t + t ^ 2 + t ^ 3)) =
      δ + δ ^ 2 / 2 + δ ^ 3 / 3 + δ ^ 4 / 4 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) δ,
        HasDerivAt (fun u => u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4) (1 + t + t ^ 2 + t ^ 3) t := fun t _ => by
      have h := (((hasDerivAt_id' t).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 3 t).div_const 3)).fun_add ((hasDerivAt_pow 4 t).div_const 4)
      convert h using 1; norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => 1 + t + t ^ 2 + t ^ 3).intervalIntegrable 0 δ)]
    ring
  have hpow4_int : (∫ t in (0 : ℝ)..δ, t ^ 4 / (1 - δ)) = δ ^ 5 / (5 * (1 - δ)) := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) δ,
        HasDerivAt (fun u => u ^ 5 / (5 * (1 - δ))) (t ^ 4 / (1 - δ)) t := fun t _ => by
      have h := (hasDerivAt_pow 5 t).div_const (5 * (1 - δ))
      convert h using 1; field_simp [(by linarith : 1 - δ ≠ 0)]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => t ^ 4 / (1 - δ)).intervalIntegrable 0 δ)]
    ring
  have hci_inv : IntervalIntegrable (fun t : ℝ => (1 - t)⁻¹) volume 0 δ := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le h0.le] at ht
    exact (continuousAt_const.sub continuousAt_id).inv₀ (show (1 : ℝ) - t ≠ 0 by linarith [ht.2]) |>.continuousWithinAt
  have hci_poly : IntervalIntegrable (fun t : ℝ => 1 + t + t ^ 2 + t ^ 3) volume 0 δ :=
    (by fun_prop : Continuous fun t : ℝ => 1 + t + t ^ 2 + t ^ 3).intervalIntegrable 0 δ
  have hci_up : IntervalIntegrable (fun t : ℝ => (1 + t + t ^ 2 + t ^ 3) + t ^ 4 / (1 - δ)) volume 0 δ :=
    hci_poly.add ((by fun_prop : Continuous fun t : ℝ => t ^ 4 / (1 - δ)).intervalIntegrable 0 δ)
  have hlow : (∫ t in (0 : ℝ)..δ, (1 + t + t ^ 2 + t ^ 3)) ≤ ∫ t in (0 : ℝ)..δ, (1 - t)⁻¹ := by
    refine intervalIntegral.integral_mono_on h0.le hci_poly hci_inv fun t ht => ?_
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    rw [← one_div, le_div_iff₀ h1mt]
    have : (1 + t + t ^ 2 + t ^ 3) * (1 - t) = 1 - t ^ 4 := by ring
    have ht4 : 0 ≤ t ^ 4 := by positivity
    linarith
  have hup : (∫ t in (0 : ℝ)..δ, (1 - t)⁻¹) ≤
      ∫ t in (0 : ℝ)..δ, ((1 + t + t ^ 2 + t ^ 3) + t ^ 4 / (1 - δ)) := by
    refine intervalIntegral.integral_mono_on h0.le hci_inv hci_up fun t ht => ?_
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1md : 0 < 1 - δ := by linarith
    have hid : (1 - t)⁻¹ = (1 + t + t ^ 2 + t ^ 3) + t ^ 4 / (1 - t) := by
      field_simp [h1mt.ne']; ring
    rw [hid]
    have hfrac : t ^ 4 / (1 - t) ≤ t ^ 4 / (1 - δ) :=
      div_le_div_of_nonneg_left (by positivity) h1md (by linarith [ht.2])
    linarith
  rw [intervalIntegral.integral_add hci_poly ((by fun_prop : Continuous fun t : ℝ => t ^ 4 / (1 - δ)).intervalIntegrable 0 δ),
    hpoly_int, hpow4_int] at hup
  rw [hpoly_int] at hlow
  constructor <;> linarith

/-- **Proposition 4 (`prop:witness`):** Certified exact rational witness at `d = 1, α = 2`,
implied lower bound on `β₁(2)`, and explicit a priori box constants `T = 24, L = 477`. -/
theorem prop_witness :
    optLinearConst 1 2 ≤ 6434728524414163102129 / 6743677810317494555618 ∧
    (954186 / 1000000 : ℝ) < repiRatio 2 1 quarticDensity quarticDensity ∧
    repiRatio 2 1 quarticDensity quarticDensity < 954187 / 1000000 ∧
    (107256 / 100000 : ℝ) < Real.log 2 / Real.log (2 * repiRatio 2 1 quarticDensity quarticDensity) ∧
    Real.log 2 / Real.log (2 * repiRatio 2 1 quarticDensity quarticDensity) < 107257 / 100000 ∧
    (∀ β : ℝ, 0 < β → 1 ≤ repiRatio 2 β quarticDensity quarticDensity →
      Real.log 2 / Real.log (2 * repiRatio 2 1 quarticDensity quarticDensity) ≤ β) ∧
    ((1 / 2 : ℝ) * (1 - 954187 / 1000000 : ℝ) ^ (-(5 / 4 : ℝ)) < 24 ∧
      (1 - 954187 / 1000000 : ℝ) ^ (-(2 : ℝ)) < 477) := by
  have hf := hasFiniteRenyiEntropy_quartic
  have hR := repiRatio_quartic
  have hc1 : optLinearConst 1 2 ≤ 6434728524414163102129 / 6743677810317494555618 := by
    rw [← hR]
    refine csInf_le ⟨1 / 2, ?_⟩ ⟨quarticDensity, quarticDensity, hf, hf, rfl⟩
    rintro y ⟨f, g, hf', hg', rfl⟩
    exact repiRatio_one_ge_half (by omega) (by norm_num) hf' hg'
  have hR_lo : (954186 / 1000000 : ℝ) < repiRatio 2 1 quarticDensity quarticDensity := by
    rw [hR]; norm_num
  have hR_hi : repiRatio 2 1 quarticDensity quarticDensity < 954187 / 1000000 := by
    rw [hR]; norm_num
  -- Log bounds for `log 2 / log(2 R)` via `Real.log_two_gt_d9`, `Real.log_two_lt_d9`, and `log_one_sub_bounds`:
  set R := repiRatio 2 1 quarticDensity quarticDensity
  set δ := 1 - R
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_sub_bounds hδ0 hδ1
  have hlog2R : Real.log (2 * R) = Real.log 2 + Real.log (1 - δ) := by
    rw [Real.log_mul two_ne_zero (by linarith), show 1 - δ = R by dsimp only [δ]; ring]
  have h2R_gt1 : 1 < 2 * R := by linarith
  have hlog2R_pos : 0 < Real.log (2 * R) := Real.log_pos h2R_gt1
  have hδ_val : δ = 308949285903331453489 / 6743677810317494555618 := by
    dsimp only [δ]; rw [hR]; norm_num
  have hlog2_bounds : (0.693146 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.693148 : ℝ) := by
    let δ1 : ℝ := 1 / 20
    let δ2 : ℝ := 1 - (20 : ℝ) ^ 13 / (2 * (19 : ℝ) ^ 13)
    have hδ1_0 : 0 < δ1 := by norm_num [δ1]
    have hδ1_1 : δ1 < 1 := by norm_num [δ1]
    have hδ2_0 : 0 < δ2 := by norm_num [δ2]
    have hδ2_1 : δ2 < 1 := by norm_num [δ2]
    obtain ⟨h1_lo, h1_hi⟩ := log_one_sub_bounds hδ1_0 hδ1_1
    obtain ⟨h2_lo, h2_hi⟩ := log_one_sub_bounds hδ2_0 hδ2_1
    have hprod : (1 - δ1) ^ 13 * (1 - δ2) = (2 : ℝ)⁻¹ := by norm_num [δ1, δ2]
    have hlog_eq : Real.log 2 = -13 * Real.log (1 - δ1) - Real.log (1 - δ2) := by
      have h := congrArg Real.log hprod
      rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_inv] at h
      push_cast at h; linarith
    have hlo_num : (0.693146 : ℝ) <
        13 * (δ1 + δ1 ^ 2 / 2 + δ1 ^ 3 / 3 + δ1 ^ 4 / 4) +
        (δ2 + δ2 ^ 2 / 2 + δ2 ^ 3 / 3 + δ2 ^ 4 / 4) := by norm_num [δ1, δ2]
    have hhi_num :
        13 * (δ1 + δ1 ^ 2 / 2 + δ1 ^ 3 / 3 + δ1 ^ 4 / 4 + δ1 ^ 5 / (5 * (1 - δ1))) +
        (δ2 + δ2 ^ 2 / 2 + δ2 ^ 3 / 3 + δ2 ^ 4 / 4 + δ2 ^ 5 / (5 * (1 - δ2))) < (0.693148 : ℝ) := by
      norm_num [δ1, δ2]
    rw [hlog_eq]
    constructor <;> linarith [h1_lo, h1_hi, h2_lo, h2_hi, hlo_num, hhi_num]
  have hlog2_lo : (0.693146 : ℝ) < Real.log 2 := hlog2_bounds.1
  have hlog2_hi : Real.log 2 < (0.693148 : ℝ) := hlog2_bounds.2
  have hlog_sub_lo : (-0.0468961 : ℝ) < Real.log (1 - δ) := by
    have : (-0.0468961 : ℝ) < -δ - δ ^ 2 / 2 - δ ^ 3 / 3 - δ ^ 4 / 4 - δ ^ 5 / (5 * (1 - δ)) := by
      rw [hδ_val]; norm_num
    linarith
  have hlog_sub_hi : Real.log (1 - δ) < (-0.0468955 : ℝ) := by
    have : -δ - δ ^ 2 / 2 - δ ^ 3 / 3 - δ ^ 4 / 4 < (-0.0468955 : ℝ) := by
      rw [hδ_val]; norm_num
    linarith
  have hbeta_lo : (107256 / 100000 : ℝ) < Real.log 2 / Real.log (2 * R) := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2R_pos]; linarith
  have hbeta_hi : Real.log 2 / Real.log (2 * R) < 107257 / 100000 := by
    rw [div_lt_div_iff₀ hlog2R_pos (by norm_num)]; linarith
  -- Lower bound on any valid exponent `β` for `quarticDensity`:
  have hbeta_valid : ∀ β : ℝ, 0 < β → 1 ≤ repiRatio 2 β quarticDensity quarticDensity →
      Real.log 2 / Real.log (2 * R) ≤ β := fun β hβ hvalid => by
    have hNpos : 0 < renyiPower 2 quarticDensity := renyiPower_pos 2 _
    have hP_eq : powerMean β (renyiPower 2 quarticDensity) (renyiPower 2 quarticDensity) =
        2 ^ (1 / β) * renyiPower 2 quarticDensity := by
      unfold powerMean
      rw [← two_mul, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hNpos.le β),
        ← Real.rpow_mul hNpos.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
    have hR1_eq : renyiPower 2 (convDensityD quarticDensity quarticDensity) =
        2 * R * renyiPower 2 quarticDensity := by
      dsimp only [R]; unfold repiRatio
      rw [powerMean_one hNpos.le hNpos.le]
      field_simp [hNpos.ne']; ring
    unfold repiRatio at hvalid
    rw [hP_eq, hR1_eq, mul_div_mul_right _ _ hNpos.ne', one_le_div (Real.rpow_pos_of_pos (by norm_num) _)] at hvalid
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hvalid
    rw [Real.log_rpow (by norm_num)] at hlog
    rw [div_le_iff₀ hlog2R_pos]
    have hmul := mul_le_mul_of_nonneg_left hlog hβ.le
    rw [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul] at hmul
    linarith
  -- Box constants `T = 24, L = 477`:
  have hbox_T : (1 / 2 : ℝ) * (1 - 954187 / 1000000 : ℝ) ^ (-(5 / 4 : ℝ)) < 24 := by
    have hd : (0 : ℝ) < 1 - 954187 / 1000000 := by norm_num
    rw [Real.rpow_neg hd.le]
    have h4 : (1 : ℝ) < 48 ^ 4 * (1 - 954187 / 1000000 : ℝ) ^ 5 := by norm_num
    have hpow : (1 : ℝ) < (48 * (1 - 954187 / 1000000 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hd.le _),
        ← Real.rpow_mul hd.le]
      norm_num at h4 ⊢
    have hpos_prod : 0 < 48 * (1 - 954187 / 1000000 : ℝ) ^ (5 / 4 : ℝ) := by positivity
    have hlt1 : 1 < 48 * (1 - 954187 / 1000000 : ℝ) ^ (5 / 4 : ℝ) := by
      by_contra hle; push Not at hle
      have := Real.rpow_le_rpow hpos_prod.le hle (by norm_num : (0 : ℝ) ≤ 4)
      rw [Real.one_rpow] at this; linarith
    have hdiv := (inv_lt_iff_one_lt_mul₀ (Real.rpow_pos_of_pos hd (5 / 4))).mpr (by linarith : 1 < 48 * (1 - 954187 / 1000000 : ℝ) ^ (5 / 4 : ℝ))
    linarith
  have hbox_L : (1 - 954187 / 1000000 : ℝ) ^ (-(2 : ℝ)) < 477 := by
    have hd : (0 : ℝ) < 1 - 954187 / 1000000 := by norm_num
    rw [Real.rpow_neg hd.le, Real.rpow_two]
    norm_num
  exact ⟨hc1, hR_lo, hR_hi, hbeta_lo, hbeta_hi, hbeta_valid, ⟨hbox_T, hbox_L⟩⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
