import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Defs

/-!
# Elementary Exact Real Constants and Analytic Inequalities

Proves all elementary numerical bounds used across Lemma 1 and Theorems 1–2 in Lean 4
with zero floating-point operations:
- `0.693147 < ln 2 < 0.693148` (and `0.6931 < ln 2 < 0.6932`, `1 / ln 2 < 1.45`,
  `4 / ln 2 > 5.76`, `√(ln 2) < 0.83256`)
- `1.414213 < √2 < 1.414214` (and `0.414 < a* < 0.415`)
- `log₂ 3 < 1.585`
- `C_Sh^{(3)} = log₂(2 + 2√2) < 2.271555`
- `log₂(2^{1.4228} + 2) < 2.226834 < C_Sh^{(3)}`
- Analytic `atanh` upper bound for `log((1+y)/(1-y))` (used in Lemma 1 and constant certificates)
- Analytic `exp` upper bound on `[0, 1)` (used for `2^{0.4228} < 1.340527`).
-/

open InfoTheory

namespace InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac

lemma ln2_gt_0693147 : (693147 : ℝ) / 1000000 < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

lemma ln2_lt_0693148 : Real.log 2 < (693148 : ℝ) / 1000000 := by
  have h := Real.log_two_lt_d9
  linarith

lemma ln2_gt_06931 : (6931 : ℝ) / 10000 < Real.log 2 := by
  linarith [ln2_gt_0693147]

lemma ln2_lt_06932 : Real.log 2 < (6932 : ℝ) / 10000 := by
  linarith [ln2_lt_0693148]

lemma ln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma inv_ln2_lt_145 : 1 / Real.log 2 < (145 : ℝ) / 100 := by
  rw [div_lt_iff₀ ln2_pos]
  linarith [ln2_gt_0693147]

lemma four_div_ln2_gt_576 : (576 : ℝ) / 100 < 4 / Real.log 2 := by
  rw [lt_div_iff₀ ln2_pos]
  linarith [ln2_lt_0693148]

lemma sqrt_ln2_lt : Real.sqrt (Real.log 2) < (83256 : ℝ) / 100000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have h := ln2_lt_0693148
  linarith [show ((83256 : ℝ) / 100000) ^ 2 > (693148 : ℝ) / 1000000 by norm_num]

lemma sqrt2_gt : (1414213 : ℝ) / 1000000 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt2_lt : Real.sqrt 2 < (1414214 : ℝ) / 1000000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma aStar_gt : (414213 : ℝ) / 1000000 < aStar := by
  unfold aStar; linarith [sqrt2_gt]

lemma aStar_lt : aStar < (414214 : ℝ) / 1000000 := by
  unfold aStar; linarith [sqrt2_lt]

lemma aStar_gt_0414 : (414 : ℝ) / 1000 < aStar := by linarith [aStar_gt]
lemma aStar_lt_0415 : aStar < (415 : ℝ) / 1000 := by linarith [aStar_lt]

/-- Analytic upper bound for `log ((1 + y) / (1 - y))` on `[0, 1)`:
    `log ((1 + y) / (1 - y)) ≤ 2 * (y + y^3/3 + y^5/5 + y^7 / (7 * (1 - y^2)))`. -/
lemma log_one_add_div_one_sub_le_deg7 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.log ((1 + y) / (1 - y)) ≤
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - y ^ 2))) := by
  let f : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) - Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt f (4 * t ^ 8 / (7 * (1 - t ^ 2) ^ 2)) t := by
    intro t ht0 ht1
    have h1mt : 1 - t ≠ 0 := by linarith
    have h1pt : 1 + t ≠ 0 := by linarith
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hdiv : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1pt h1mt
    have hd1 : HasDerivAt (fun s : ℝ => s + s ^ 3 / 3 + s ^ 5 / 5) (1 + t ^ 2 + t ^ 4) t := by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by
        simpa [Nat.cast_ofNat] using (hasDerivAt_pow 5 t).div_const (5 : ℝ)
      exact ((hasDerivAt_id' t).add h3).add h5
    have hd2 : HasDerivAt (fun s : ℝ => s ^ 7 / (7 * (1 - s ^ 2)))
        ((7 * t ^ 6 * (7 * (1 - t ^ 2)) - t ^ 7 * (-14 * t)) / (7 * (1 - t ^ 2)) ^ 2) t := by
      have hden : HasDerivAt (fun s : ℝ => 7 * (1 - s ^ 2)) (-14 * t) t := by
        have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
          simpa [Nat.cast_ofNat] using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
        convert hsq.const_mul (7 : ℝ) using 1; ring
      have hnum : HasDerivAt (fun s : ℝ => s ^ 7) (7 * t ^ 6) t := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 7 t
      exact hnum.div hden (by positivity)
    have hd3 : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have hn : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      have hq : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
        have := hn.div hd h1mt
        convert this using 1; field_simp; ring
      have := hq.log hdiv
      convert this using 1; field_simp; ring
    have hcomb := ((hd1.add hd2).const_mul 2).sub hd3
    convert hcomb using 1
    field_simp; ring
  suffices h : 0 ≤ f y by dsimp only [f] at h; linarith
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  have hmono : MonotoneOn f (Set.Icc 0 y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    · intro t ht
      exact (hderiv t ht.1 (lt_of_le_of_lt ht.2 hy1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ht.1.le (lt_trans ht.2 hy1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ht.1.le (lt_trans ht.2 hy1)).deriv]
      positivity
  exact hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0

/-- `log₂ 3 < 1.585`. -/
lemma log2_three_lt : log2 3 < (1585 : ℝ) / 1000 := by
  unfold log2
  rw [div_lt_iff₀ ln2_pos]
  have hlog3 : Real.log 3 = Real.log 2 + Real.log ((1 + (1 : ℝ) / 5) / (1 - 1 / 5)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hbound := log_one_add_div_one_sub_le_deg7 (y := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  have hln2 := ln2_gt_0693147
  linarith

/-- `C_Sh^{(3)} = log₂(2 + 2√2) < 2.271555`. -/
lemma Csh3_lt_2271555 : Csh3 < (2271555 : ℝ) / 1000000 := by
  unfold Csh3 log2
  rw [div_lt_iff₀ ln2_pos]
  have harg : 2 + 2 * Real.sqrt 2 < (4828428 : ℝ) / 1000000 := by linarith [sqrt2_lt]
  have hpos : 0 < 2 + 2 * Real.sqrt 2 := by positivity
  have h1 : Real.log (2 + 2 * Real.sqrt 2) < Real.log ((4828428 : ℝ) / 1000000) :=
    Real.log_lt_log hpos harg
  let y : ℝ := (207107 : ℝ) / 2207107
  have h2 : Real.log ((4828428 : ℝ) / 1000000) = 2 * Real.log 2 + Real.log ((1 + y) / (1 - y)) := by
    have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; ring
    rw [h4, ← Real.log_mul (by norm_num) (by norm_num [y])]
    congr 1; norm_num [y]
  have h3 := log_one_add_div_one_sub_le_deg7 (y := y) (by norm_num [y]) (by norm_num [y])
  have hnum : 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - y ^ 2))) <
      (271555 : ℝ) / 1000000 * ((693147 : ℝ) / 1000000) := by
    norm_num [y]
  have hln2 := ln2_gt_0693147
  linarith

/-- Analytic upper bound for `exp t` on `[0, 1)`:
    `exp t ≤ 1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120 + t^6/720 + t^7 / (5040 * (1 - t))`. -/
lemma exp_le_deg7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
      t ^ 6 / 720 + t ^ 7 / (5040 * (1 - t)) := by
  let g : ℝ → ℝ := fun s =>
    Real.exp (-s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 +
      s ^ 6 / 720 + s ^ 7 / (5040 * (1 - s)))
  have hderiv : ∀ s : ℝ, 0 ≤ s → s < 1 →
      HasDerivAt g (Real.exp (-s) * (s ^ 7 * (7 - 6 * s) / (5040 * (1 - s) ^ 2))) s := by
    intro s hs0 hs1
    have h1ms : 0 < 1 - s := by linarith
    have hden : HasDerivAt (fun x : ℝ => 5040 * (1 - x)) (-5040) s := by
      have := ((hasDerivAt_id' s).const_sub (1 : ℝ)).const_mul (5040 : ℝ)
      convert this using 1; ring
    have h1 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720)
        (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120) s := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id' s).const_add 1
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        have := (hasDerivAt_pow 2 s).div_const (2 : ℝ); convert this using 1; ring
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (s ^ 2 / 2) s := by
        have := (hasDerivAt_pow 3 s).div_const (6 : ℝ); convert this using 1; ring
      have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (s ^ 3 / 6) s := by
        have := (hasDerivAt_pow 4 s).div_const (24 : ℝ); convert this using 1; ring
      have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 120) (s ^ 4 / 24) s := by
        have := (hasDerivAt_pow 5 s).div_const (120 : ℝ); convert this using 1; ring
      have h6 : HasDerivAt (fun x : ℝ => x ^ 6 / 720) (s ^ 5 / 120) s := by
        have := (hasDerivAt_pow 6 s).div_const (720 : ℝ); convert this using 1; ring
      exact ((((ha.add h2).add h3).add h4).add h5).add h6
    have h7 : HasDerivAt (fun x : ℝ => x ^ 7 / (5040 * (1 - x)))
        ((7 * s ^ 6 * (5040 * (1 - s)) - s ^ 7 * (-5040)) / (5040 * (1 - s)) ^ 2) s := by
      have hnum : HasDerivAt (fun x : ℝ => x ^ 7) (7 * s ^ 6) s := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 7 s
      exact hnum.div hden (by positivity)
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id' s).neg.exp
    have hhd := he.mul (h1.add h7)
    convert hhd using 1
    dsimp only [Pi.add_apply]; field_simp; ring
  suffices hg : 1 ≤ g t by
    have hexp : 0 < Real.exp t := Real.exp_pos t
    have hmul := mul_le_mul_of_nonneg_left hg hexp.le
    simp only [g, mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hg0 : g 0 = 1 := by simp [g]
  rw [← hg0]
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs
      exact (hderiv s hs.1 (lt_of_le_of_lt hs.2 ht1)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s hs.1.le (lt_trans hs.2 ht1)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s hs.1.le (lt_trans hs.2 ht1)).deriv]
      have : 0 < s := hs.1
      have : 0 < 1 - s := by linarith [hs.2]
      have : 0 < 7 - 6 * s := by linarith [hs.2]
      positivity
  exact hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0

/-- `log₂(2^{1.4228} + 2) < 2.226834` (Theorem 2(b) numerical certificate). -/
lemma corner_akkn_lt :
    log2 ((2 : ℝ) ^ ((14228 : ℝ) / 10000) + 2) < (2226834 : ℝ) / 1000000 := by
  have hpow : (2 : ℝ) ^ ((4228 : ℝ) / 10000) < (1340527 : ℝ) / 1000000 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    set u : ℝ := Real.log 2 * ((4228 : ℝ) / 10000)
    have hu_lt : u < (2930627 : ℝ) / 10000000 := by
      have := Real.log_two_lt_d9
      dsimp [u]; linarith
    have hexp1 : Real.exp u < Real.exp ((2930627 : ℝ) / 10000000) := Real.exp_lt_exp.mpr hu_lt
    have hexp2 := exp_le_deg7 (t := (2930627 : ℝ) / 10000000) (by norm_num) (by norm_num)
    have hnum : 1 + (2930627 : ℝ) / 10000000 + ((2930627 : ℝ) / 10000000) ^ 2 / 2 +
        ((2930627 : ℝ) / 10000000) ^ 3 / 6 + ((2930627 : ℝ) / 10000000) ^ 4 / 24 +
        ((2930627 : ℝ) / 10000000) ^ 5 / 120 + ((2930627 : ℝ) / 10000000) ^ 6 / 720 +
        ((2930627 : ℝ) / 10000000) ^ 7 / (5040 * (1 - (2930627 : ℝ) / 10000000)) <
        (1340527 : ℝ) / 1000000 := by norm_num
    linarith
  have hsum : (2 : ℝ) ^ ((14228 : ℝ) / 10000) + 2 < 4 * ((11702635 : ℝ) / 10000000) := by
    have hsplit : (2 : ℝ) ^ ((14228 : ℝ) / 10000) = 2 * (2 : ℝ) ^ ((4228 : ℝ) / 10000) := by
      have : (14228 : ℝ) / 10000 = 1 + (4228 : ℝ) / 10000 := by norm_num
      rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    linarith
  unfold log2
  rw [div_lt_iff₀ ln2_pos]
  have hpos : 0 < (2 : ℝ) ^ ((14228 : ℝ) / 10000) + 2 := by positivity
  have hlog1 : Real.log ((2 : ℝ) ^ ((14228 : ℝ) / 10000) + 2) <
      Real.log (4 * ((11702635 : ℝ) / 10000000)) := Real.log_lt_log hpos hsum
  let y : ℝ := (1702635 : ℝ) / 21702635
  have hlog2 : Real.log (4 * ((11702635 : ℝ) / 10000000)) =
      2 * Real.log 2 + Real.log ((1 + y) / (1 - y)) := by
    have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; ring
    rw [h4, ← Real.log_mul (by norm_num) (by norm_num [y])]
    congr 1; norm_num [y]
  have h3 := log_one_add_div_one_sub_le_deg7 (y := y) (by norm_num [y]) (by norm_num [y])
  have hnum : 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - y ^ 2))) <
      (226834 : ℝ) / 1000000 * ((693147 : ℝ) / 1000000) := by
    norm_num [y]
  have hln2 := ln2_gt_0693147
  linarith

lemma corner_akkn_lt_Csh3 : (2226834 : ℝ) / 1000000 < Csh3 := by
  unfold Csh3 log2
  rw [lt_div_iff₀ ln2_pos]
  have harg : (4828426 : ℝ) / 1000000 < 2 + 2 * Real.sqrt 2 := by linarith [sqrt2_gt]
  have h1 : Real.log ((4828426 : ℝ) / 1000000) < Real.log (2 + 2 * Real.sqrt 2) :=
    Real.log_lt_log (by norm_num) harg
  have h2 : Real.log ((4828426 : ℝ) / 1000000) =
      2 * Real.log 2 + Real.log ((12071065 : ℝ) / 10000000) := by
    have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; ring
    rw [h4, ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  have h3 : 1 - (10000000 : ℝ) / 12071065 ≤ Real.log ((12071065 : ℝ) / 10000000) := by
    have := Real.one_sub_inv_le_log_of_pos (x := (12071065 : ℝ) / 10000000) (by norm_num)
    simpa [inv_div] using this
  have hln2 := ln2_lt_0693148
  linarith

end InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac
