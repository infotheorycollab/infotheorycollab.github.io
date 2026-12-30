/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.BasicDefs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 5: Exact One-Way Corner Asymptotics of Shannon's Inner Bound

This file proves **Theorem 5 (`thm:corner_inner`)**:
As `d → 0+`,
`F_in(d) = h(d) / 2 + (ln 2 / 4) * d² * log₂(1/d) + O(d²)`.
-/

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BinaryMultiplierTwoWayChannel

/-! ### Elementary Analytic Estimates -/

/-- `log(1 + u) ≥ u - u² / 2` for `u ≥ 0`. -/
lemma log_one_add_ge_sub_sq {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  suffices h : 0 ≤ f u by dsimp only [f] at h; linarith
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      have hpos : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
      exact ((Real.continuousAt_log hpos.ne').comp (continuousAt_const.add continuousAt_id) |>.sub
        (continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2))).continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
      have hd : HasDerivAt f ((1 + x)⁻¹ - (1 - x)) x := by
        have h1 : HasDerivAt (fun y => Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
          (Real.hasDerivAt_log hpos.ne').comp x ((hasDerivAt_id x).const_add 1)
        have h2 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - x) x := by
          have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
            convert ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
          exact (hasDerivAt_id x).sub hsq
        convert h1.sub h2 using 1; ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have hpos : 0 < 1 + x := by linarith
      have hd : HasDerivAt f ((1 + x)⁻¹ - (1 - x)) x := by
        have h1 : HasDerivAt (fun y => Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
          (Real.hasDerivAt_log hpos.ne').comp x ((hasDerivAt_id x).const_add 1)
        have h2 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - x) x := by
          have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
            convert ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
          exact (hasDerivAt_id x).sub hsq
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]
      have h1 : (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) := by field_simp [hpos.ne']; ring
      rw [h1]; positivity
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  exact hmono (by simp) hu hu

/-- `exp u ≤ 1 + u + u²` for `u ∈ [0, 1]`. -/
lemma exp_le_one_add_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  let f : ℝ → ℝ := fun x => 1 + x + x ^ 2 - Real.exp x
  suffices h : 0 ≤ f u by dsimp only [f] at h; linarith
  -- `f'(x) = 1 + 2x - exp x` is concave and `f'(0) = 0`, `f'(1) = 3 - e > 0`, so `f'(x) ≥ 0` on `[0, 1]`.
  have hf'_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + 2 * x - Real.exp x := by
    intro x hx
    have hconc : ConcaveOn ℝ (Set.Icc 0 1) (fun y : ℝ => 1 + 2 * y - Real.exp y) := by
      refine (concaveOn_const 1 (convex_Icc 0 1)).add ?_ |>.sub (convexOn_exp.subset (Set.subset_univ _) (convex_Icc 0 1))
      exact (concaveOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 2)
    have hcomb := hconc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr hx.2) hx.1 (by ring)
    simp only [smul_eq_mul] at hcomb
    have heq : (1 - x) * (0 : ℝ) + x * 1 = x := by ring
    rw [heq] at hcomb
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h0 : (1 : ℝ) + 2 * 0 - Real.exp 0 = 0 := by simp
    have h1 : 0 ≤ (1 : ℝ) + 2 * 1 - Real.exp 1 := by linarith
    nlinarith [hx.1, hx.2]
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact ((continuous_const.add continuous_id).add (continuous_id.pow 2)).sub Real.continuous_exp |>.continuousOn
    · intro x _
      have hd : HasDerivAt f (1 + 2 * x - Real.exp x) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2) (1 + 2 * x) x := by
          have := ((hasDerivAt_id x).const_add 1).add (hasDerivAt_pow 2 x)
          convert this using 1
          · funext y; simp
          · push_cast; ring
        exact h1.sub (Real.hasDerivAt_exp x)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt f (1 + 2 * x - Real.exp x) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2) (1 + 2 * x) x := by
          have := ((hasDerivAt_id x).const_add 1).add (hasDerivAt_pow 2 x)
          convert this using 1
          · funext y; simp
          · push_cast; ring
        exact h1.sub (Real.hasDerivAt_exp x)
      rw [hd.deriv]
      exact hf'_nn x ⟨hx.1.le, hx.2.le⟩
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0

/-- Quadratic + quartic lower bound for `binaryEntropy (1/2 + x)` on `[0, 1/4]`:
`1 - (2 / ln 2) x² - (3 / ln 2) x⁴ ≤ h(1/2 + x)`. -/
lemma binaryEntropy_half_add_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    1 - (2 / Real.log 2) * x ^ 2 - (3 / Real.log 2) * x ^ 4 ≤ binaryEntropy (1 / 2 + x) := by
  -- Let `g(u) = (1 + u) log (1 + u) + (1 - u) log (1 - u)` on `[0, 1/2]`.
  -- Show `g(u) ≤ u² + (1/3) u⁴` via `g''(u) = 2 / (1 - u²) ≤ 2 + 4 u²`.
  let g : ℝ → ℝ := fun u => (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)
  let Φ : ℝ → ℝ := fun u => u ^ 2 + (1 / 3) * u ^ 4 - g u
  have hΦ_deriv : ∀ u ∈ Set.Ico (0 : ℝ) (1 / 2),
      HasDerivAt Φ (2 * u + (4 / 3) * u ^ 3 - (Real.log (1 + u) - Real.log (1 - u))) u := by
    intro u hu
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have hg : HasDerivAt g (Real.log (1 + u) - Real.log (1 - u)) u := by
      have hlin1 : HasDerivAt (fun y : ℝ => 1 + y) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      have hlin2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
      have ha : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + u) + 1) u := by
        have h := hlin1.mul ((Real.hasDerivAt_log h1p.ne').comp u hlin1)
        convert h using 1
        · funext y; simp
        · simp only [Function.comp_apply]; field_simp [h1p.ne']
      have hb : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-(Real.log (1 - u) + 1)) u := by
        have h := hlin2.mul ((Real.hasDerivAt_log h1m.ne').comp u hlin2)
        convert h using 1
        · funext y; simp
        · simp only [Function.comp_apply]; field_simp [h1m.ne']; ring
      convert ha.add hb using 1; ring
    have hp : HasDerivAt (fun y : ℝ => y ^ 2 + (1 / 3) * y ^ 4) (2 * u + (4 / 3) * u ^ 3) u := by
      have h := (hasDerivAt_pow 2 u).add ((hasDerivAt_pow 4 u).const_mul (1 / 3))
      convert h using 1; push_cast; ring
    exact hp.sub hg
  have hΦ'_nn : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ 2 * u + (4 / 3) * u ^ 3 - (Real.log (1 + u) - Real.log (1 - u)) := by
    intro u hu
    let ψ : ℝ → ℝ := fun y => 2 * y + (4 / 3) * y ^ 3 - (Real.log (1 + y) - Real.log (1 - y))
    have hmono : MonotoneOn ψ (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · intro y hy
        have h1p : 0 < 1 + y := by linarith [hy.1]
        have h1m : 0 < 1 - y := by linarith [hy.2]
        exact (((continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul (continuousAt_id.pow 3))).sub
          (((Real.continuousAt_log h1p.ne').comp (continuousAt_const.add continuousAt_id)).sub
            ((Real.continuousAt_log h1m.ne').comp (continuousAt_const.sub continuousAt_id)))).continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have h1p : 0 < 1 + y := by linarith [hy.1]
        have h1m : 0 < 1 - y := by linarith [hy.2]
        have hd : HasDerivAt ψ (2 + 4 * y ^ 2 - (1 / (1 + y) + 1 / (1 - y))) y := by
          have hlin1 : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by simpa using (hasDerivAt_id y).const_add 1
          have hlin2 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by simpa using (hasDerivAt_id y).const_sub 1
          have hp : HasDerivAt (fun z : ℝ => 2 * z + (4 / 3) * z ^ 3) (2 + 4 * y ^ 2) y := by
            have h := ((hasDerivAt_id y).const_mul 2).add ((hasDerivAt_pow 3 y).const_mul (4 / 3))
            convert h using 1
            · funext z; simp
            · push_cast; ring
          have hl1 : HasDerivAt (fun z => Real.log (1 + z)) (1 / (1 + y)) y := by
            have h := (Real.hasDerivAt_log h1p.ne').comp y hlin1
            convert h using 1
            · funext z; rfl
            · field_simp [h1p.ne']
          have hl2 : HasDerivAt (fun z => Real.log (1 - z)) (-1 / (1 - y)) y := by
            have h := (Real.hasDerivAt_log h1m.ne').comp y hlin2
            convert h using 1
            · funext z; rfl
            · field_simp [h1m.ne']
          have hsub := hp.sub (hl1.sub hl2)
          convert hsub using 1; ring
        exact hd.differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have h1p : 0 < 1 + y := by linarith [hy.1]
        have h1m : 0 < 1 - y := by linarith [hy.2]
        have hd : HasDerivAt ψ (2 + 4 * y ^ 2 - (1 / (1 + y) + 1 / (1 - y))) y := by
          have hlin1 : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by simpa using (hasDerivAt_id y).const_add 1
          have hlin2 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by simpa using (hasDerivAt_id y).const_sub 1
          have hp : HasDerivAt (fun z : ℝ => 2 * z + (4 / 3) * z ^ 3) (2 + 4 * y ^ 2) y := by
            have h := ((hasDerivAt_id y).const_mul 2).add ((hasDerivAt_pow 3 y).const_mul (4 / 3))
            convert h using 1
            · funext z; simp
            · push_cast; ring
          have hl1 : HasDerivAt (fun z => Real.log (1 + z)) (1 / (1 + y)) y := by
            have h := (Real.hasDerivAt_log h1p.ne').comp y hlin1
            convert h using 1
            · funext z; rfl
            · field_simp [h1p.ne']
          have hl2 : HasDerivAt (fun z => Real.log (1 - z)) (-1 / (1 - y)) y := by
            have h := (Real.hasDerivAt_log h1m.ne').comp y hlin2
            convert h using 1
            · funext z; rfl
            · field_simp [h1m.ne']
          have hsub := hp.sub (hl1.sub hl2)
          convert hsub using 1; ring
        rw [hd.deriv]
        have h1m2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hrew : 2 + 4 * y ^ 2 - (1 / (1 + y) + 1 / (1 - y)) =
            2 * y ^ 2 * (1 - 2 * y ^ 2) / (1 - y ^ 2) := by
          field_simp [h1p.ne', h1m.ne', h1m2.ne']; ring
        rw [hrew]
        exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hy.1, hy.2])) h1m2.le
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [← hψ0]
    exact hmono ⟨le_rfl, by norm_num⟩ hu hu.1
  have hΦ_mono : MonotoneOn Φ (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · intro y hy
      have h1p : 0 < 1 + y := by linarith [hy.1]
      have h1m : 0 < 1 - y := by linarith [hy.2]
      exact (((continuousAt_id.pow 2).add (continuousAt_const.mul (continuousAt_id.pow 4))).sub
        (((continuousAt_const.add continuousAt_id).mul ((Real.continuousAt_log h1p.ne').comp (continuousAt_const.add continuousAt_id))).add
          ((continuousAt_const.sub continuousAt_id).mul ((Real.continuousAt_log h1m.ne').comp (continuousAt_const.sub continuousAt_id))))).continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hΦ_deriv y ⟨hy.1.le, hy.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hΦ_deriv y ⟨hy.1.le, hy.2⟩).deriv]
      exact hΦ'_nn y ⟨hy.1.le, hy.2.le⟩
  have hΦ0 : Φ 0 = 0 := by simp [Φ, g]
  have hgu : g (2 * x) ≤ (2 * x) ^ 2 + (1 / 3) * (2 * x) ^ 4 := by
    have h := hΦ_mono ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith : (0 : ℝ) ≤ 2 * x)
    rw [hΦ0] at h; dsimp only [Φ] at h; linarith
  -- Express `binaryEntropy (1/2 + x)` in terms of `g (2 * x)`:
  have hp1 : 0 < 1 / 2 + x := by linarith
  have hp2 : 0 < 1 - (1 / 2 + x) := by linarith
  have h1p : 0 < 1 + 2 * x := by linarith
  have h1m : 0 < 1 - 2 * x := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbe : binaryEntropy (1 / 2 + x) = 1 - g (2 * x) / (2 * Real.log 2) := by
    unfold binaryEntropy negPLogP log2
    simp only [not_le.mpr hp1, not_le.mpr hp2, ↓reduceIte]
    have hlog1 : Real.log (1 / 2 + x) = Real.log (1 + 2 * x) - Real.log 2 := by
      rw [show (1 / 2 + x : ℝ) = (1 + 2 * x) / 2 by ring, Real.log_div h1p.ne' two_ne_zero]
    have hlog2 : Real.log (1 - (1 / 2 + x)) = Real.log (1 - 2 * x) - Real.log 2 := by
      rw [show (1 - (1 / 2 + x) : ℝ) = (1 - 2 * x) / 2 by ring, Real.log_div h1m.ne' two_ne_zero]
    rw [hlog1, hlog2]
    dsimp only [g]
    field_simp [hl2.ne']; ring
  rw [hbe]
  have hdiv : g (2 * x) / (2 * Real.log 2) ≤ (2 / Real.log 2) * x ^ 2 + (3 / Real.log 2) * x ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (2 * x) ^ 2 + (1 / 3) * (2 * x) ^ 4 ≤ 4 * x ^ 2 + 6 * x ^ 4 := by
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    have hmul : ((2 / Real.log 2) * x ^ 2 + (3 / Real.log 2) * x ^ 4) * (2 * Real.log 2) =
        4 * x ^ 2 + 6 * x ^ 4 := by field_simp [hl2.ne']; ring
    linarith
  linarith

/-- On `[0, 1/8]`, `binaryEntropy (1/2 + x) ≥ 1 - 4 x²`. -/
lemma binaryEntropy_half_add_ge_four_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 8) :
    1 - 4 * x ^ 2 ≤ binaryEntropy (1 / 2 + x) := by
  have h := binaryEntropy_half_add_ge hx0 (by linarith)
  have hl2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hcoeff : (2 / Real.log 2) * x ^ 2 + (3 / Real.log 2) * x ^ 4 ≤ 4 * x ^ 2 := by
    have hx4 : x ^ 4 ≤ (1 / 64) * x ^ 2 := by
      rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
      have hx2 : x ^ 2 ≤ 1 / 64 := by nlinarith [hx0, hx1]
      nlinarith [sq_nonneg x]
    have h1 : (2 + 3 / 64 : ℝ) / Real.log 2 ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (2 / Real.log 2) * x ^ 2 + (3 / Real.log 2) * x ^ 4 ≤
        ((2 + 3 / 64 : ℝ) / Real.log 2) * x ^ 2 := by
      have hterm : (3 / Real.log 2) * x ^ 4 ≤ (3 / Real.log 2) * ((1 / 64) * x ^ 2) :=
        mul_le_mul_of_nonneg_left hx4 (by positivity)
      linarith [show (2 / Real.log 2) * x ^ 2 + (3 / Real.log 2) * ((1 / 64) * x ^ 2) =
        ((2 + 3 / 64 : ℝ) / Real.log 2) * x ^ 2 by ring]
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg x))
  linarith

/-- `x * log₂(1/x) ≤ 1` for all `x ∈ (0, 1]`. -/
lemma mul_log2_inv_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * log2 (1 / x) ≤ 1 := by
  have hbe : x * log2 (1 / x) ≤ binaryEntropy x := by
    unfold binaryEntropy negPLogP log2
    have h1 : -x * (Real.log x / Real.log 2) = x * (Real.log (1 / x) / Real.log 2) := by
      rw [one_div, Real.log_inv]; ring
    simp only [not_le.mpr hx0, ↓reduceIte]
    rw [h1]
    have h2 : 0 ≤ (if 1 - x ≤ 0 then 0 else -(1 - x) * (Real.log (1 - x) / Real.log 2)) := by
      split_ifs with h
      · exact le_rfl
      · push Not at h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith) (by linarith)) (Real.log_pos one_lt_two).le)
    linarith
  have hle1 : binaryEntropy x ≤ 1 := by
    have h := one_sub_binaryEntropy_ge_quad hx0.le hx1
    linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_pos one_lt_two).le)
      (sq_nonneg (x - 1 / 2))]
  exact hbe.trans hle1

/-- `d * log₂(1/d) ≤ h(d)` for `d ∈ (0, 1)`. -/
lemma mul_log2_inv_le_binaryEntropy {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    d * log2 (1 / d) ≤ binaryEntropy d := by
  unfold binaryEntropy negPLogP log2
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  simp only [not_le.mpr hd0, not_le.mpr h1d, ↓reduceIte]
  have h1 : -d * (Real.log d / Real.log 2) = d * (Real.log (1 / d) / Real.log 2) := by
    rw [one_div, Real.log_inv]; ring
  have h2 : 0 ≤ -(1 - d) * (Real.log (1 - d) / Real.log 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h1d.le (by linarith)) (Real.log_pos one_lt_two).le)
  linarith

/-- `R_in` is bounded above in the first coordinate by `1`. -/
lemma R_in_fst_le_one {p : ℝ × ℝ} (hp : p ∈ R_in) : p.1 ≤ 1 := by
  have hsub : R_in ⊆ { q : ℝ × ℝ | q.1 ≤ 1 } := by
    apply convexHull_min
    · rintro q ⟨a, b, ha, hb, rfl⟩
      have hbe : binaryEntropy a ≤ 1 := by
        have h := one_sub_binaryEntropy_ge_quad ha.1 ha.2
        linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_pos one_lt_two).le)
          (sq_nonneg (a - 1 / 2))]
      have hbe_nn : 0 ≤ binaryEntropy a := by
        unfold binaryEntropy negPLogP log2
        have h1 : 0 ≤ (if a ≤ 0 then 0 else -a * (Real.log a / Real.log 2)) := by
          split_ifs with h; exact le_rfl
          push Not at h
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
            (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ha.1 ha.2) (Real.log_pos one_lt_two).le)
        have h2 : 0 ≤ (if 1 - a ≤ 0 then 0 else -(1 - a) * (Real.log (1 - a) / Real.log 2)) := by
          split_ifs with h; exact le_rfl
          push Not at h
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
            (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith [ha.2]) (by linarith [ha.1])) (Real.log_pos one_lt_two).le)
        linarith
      show b * binaryEntropy a ≤ 1
      nlinarith [hb.1, hb.2]
    · exact convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 1
  exact hsub hp

/-! ### Lower Bound for Theorem 5 -/

set_option maxHeartbeats 400000 in
lemma F_in_lower_bound {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 100) :
    binaryEntropy d / 2 + (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) - 10 * d ^ 2 ≤ F_in d := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  let x : ℝ := (Real.log 2 / 2) * d
  let b : ℝ := 1 / 2 + x
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 4 := by dsimp only [x]; nlinarith
  have hb_ge : 1 - (Real.log 2 / 2) * d ^ 2 - d ^ 3 ≤ binaryEntropy b := by
    have h := binaryEntropy_half_add_ge hx0.le hx1
    have hx2 : (2 / Real.log 2) * x ^ 2 = (Real.log 2 / 2) * d ^ 2 := by
      dsimp only [x]; field_simp [hl2.ne']
    have hx4 : (3 / Real.log 2) * x ^ 4 ≤ d ^ 3 := by
      dsimp only [x]
      have h1 : (3 / Real.log 2) * ((Real.log 2 / 2) * d) ^ 4 =
          (3 * (Real.log 2) ^ 3 / 16) * d ^ 4 := by field_simp [hl2.ne']; ring
      rw [h1]
      have h2 : 3 * (Real.log 2) ^ 3 / 16 ≤ 1 := by
        have : (Real.log 2) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (Real.log 2)]
        linarith
      have h3 : (3 * (Real.log 2) ^ 3 / 16) * d ^ 4 ≤ 1 * d ^ 4 :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hd0.le 4)
      have h4 : d ^ 4 ≤ d ^ 3 := by
        rw [show d ^ 4 = d * d ^ 3 by ring]; nlinarith [pow_nonneg hd0.le 3]
      linarith
    dsimp only [b]; linarith
  have hb_le : binaryEntropy b ≤ 1 - (Real.log 2 / 2) * d ^ 2 := by
    have hb0 : 0 ≤ b := by dsimp only [b]; linarith
    have hb1 : b ≤ 1 := by dsimp only [b]; linarith
    have h := one_sub_binaryEntropy_ge_quad hb0 hb1
    have hx2 : (2 / Real.log 2) * (b - 1 / 2) ^ 2 = (Real.log 2 / 2) * d ^ 2 := by
      dsimp only [b, x]; field_simp [hl2.ne']; ring
    linarith
  have hhb_pos : 0 < binaryEntropy b := by
    have hd3 : d ^ 3 ≤ d ^ 2 := by rw [show d ^ 3 = d * d ^ 2 by ring]; nlinarith [pow_nonneg hd0.le 2]
    nlinarith [pow_nonneg hd0.le 2]
  let a : ℝ := (1 - d) / binaryEntropy b
  have ha0 : 0 < a := div_pos (by linarith) hhb_pos
  have ha1 : a < 1 := by
    rw [div_lt_one hhb_pos]
    have hd3 : d ^ 3 ≤ d ^ 2 := by rw [show d ^ 3 = d * d ^ 2 by ring]; nlinarith [pow_nonneg hd0.le 2]
    nlinarith [pow_nonneg hd0.le 2]
  -- Witness `(b * h(a), a * h(b)) ∈ R_in` with `a * h(b) = 1 - d`:
  have hmem : b * binaryEntropy a ∈ { R₁ : ℝ | ∃ R₂ : ℝ, (R₁, R₂) ∈ R_in ∧ 1 - d ≤ R₂ } := by
    refine ⟨a * binaryEntropy b, ?_, ?_⟩
    · exact subset_convexHull ℝ _ ⟨a, b, ⟨ha0.le, ha1.le⟩,
        ⟨by dsimp only [b]; linarith, by dsimp only [b]; linarith⟩, rfl⟩
    · dsimp only [a]; rw [div_mul_cancel₀ _ hhb_pos.ne']
  have hbdd : BddAbove { R₁ : ℝ | ∃ R₂ : ℝ, (R₁, R₂) ∈ R_in ∧ 1 - d ≤ R₂ } := by
    refine ⟨1, ?_⟩; rintro R₁ ⟨R₂, hR, _⟩; exact R_in_fst_le_one hR
  have hF_ge : b * binaryEntropy a ≤ F_in d := le_csSup hbdd hmem
  -- Now bound `b * h(a) = b * h(t)` where `t = 1 - a`:
  let t : ℝ := 1 - a
  have ht0 : 0 < t := sub_pos.mpr ha1
  have ht1 : t < 1 := by linarith
  have ht_ge_half_d : d / 2 ≤ t := by
    have h1 : t = (binaryEntropy b - (1 - d)) / binaryEntropy b := by
      dsimp only [t, a]; field_simp [hhb_pos.ne']
    rw [h1, le_div_iff₀ hhb_pos]
    have hd3 : d ^ 3 ≤ d ^ 2 := by rw [show d ^ 3 = d * d ^ 2 by ring]; nlinarith [pow_nonneg hd0.le 2]
    have h2 : d / 2 * binaryEntropy b ≤ d / 2 := by
      have : binaryEntropy b ≤ 1 := by nlinarith [pow_nonneg hd0.le 2]
      nlinarith
    have h3 : (Real.log 2 / 2) * d ^ 2 + d ^ 3 ≤ d / 2 := by
      have hd2 : d ^ 2 ≤ (1 / 100) * d := by nlinarith [hd0, hd1]
      nlinarith
    linarith
  have hd_sub_t_nn : 0 ≤ d - t := by
    have h1 : d - t = (1 - d) * (1 - binaryEntropy b) / binaryEntropy b := by
      dsimp only [t, a]; field_simp [hhb_pos.ne']; ring
    rw [h1]
    exact div_nonneg (mul_nonneg (by linarith) (by nlinarith [pow_nonneg hd0.le 2])) hhb_pos.le
  have hd_sub_t_le : d - t ≤ (Real.log 2 / 2) * d ^ 2 + 2 * d ^ 3 := by
    have h1 : d - t = (1 - d) * (1 - binaryEntropy b) / binaryEntropy b := by
      dsimp only [t, a]; field_simp [hhb_pos.ne']; ring
    rw [h1, div_le_iff₀ hhb_pos]
    have hnum : (1 - d) * (1 - binaryEntropy b) ≤ (Real.log 2 / 2) * d ^ 2 + d ^ 3 := by
      have h1mb : 1 - binaryEntropy b ≤ (Real.log 2 / 2) * d ^ 2 + d ^ 3 := by linarith
      nlinarith [pow_nonneg hd0.le 2]
    have hden : (1 - d ^ 2) * ((Real.log 2 / 2) * d ^ 2 + 2 * d ^ 3) ≤
        binaryEntropy b * ((Real.log 2 / 2) * d ^ 2 + 2 * d ^ 3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hd3 : d ^ 3 ≤ (1 / 100) * d ^ 2 := by rw [show d ^ 3 = d * d ^ 2 by ring]; nlinarith [pow_nonneg hd0.le 2]
      nlinarith [pow_nonneg hd0.le 2]
    have hprod_le : (Real.log 2 / 2) * d ^ 2 + d ^ 3 ≤ (1 - d ^ 2) * ((Real.log 2 / 2) * d ^ 2 + 2 * d ^ 3) := by
      have hd4 : d ^ 4 ≤ (1 / 100) * d ^ 3 := by rw [show d ^ 4 = d * d ^ 3 by ring]; nlinarith [pow_nonneg hd0.le 3]
      have hd5 : d ^ 5 ≤ (1 / 100) * d ^ 3 := by rw [show d ^ 5 = d ^ 2 * d ^ 3 by ring]; nlinarith [pow_nonneg hd0.le 3]
      nlinarith [pow_nonneg hd0.le 2, pow_nonneg hd0.le 3]
    linarith
  -- By concavity of `h`, `h(t) ≥ h(d) - h'(t) * (d - t)`:
  have hht_ge : binaryEntropy d - binaryEntropyDeriv t * (d - t) ≤ binaryEntropy t := by
    have h := binaryEntropy_le_tangent ht0 ht1 hd0.le (by linarith)
    linarith
  have hh't_le : binaryEntropyDeriv t ≤ log2 (1 / d) + 1 := by
    unfold binaryEntropyDeriv log2
    have hdiv : (1 - t) / t ≤ 2 / d := by
      rw [div_le_div_iff₀ ht0 hd0]; nlinarith
    have hlog := Real.log_le_log (div_pos (sub_pos.mpr ht1) ht0) hdiv
    rw [Real.log_div two_ne_zero hd0.ne'] at hlog
    rw [one_div, Real.log_inv]
    rw [div_le_iff₀ hl2]
    have : Real.log 2 / Real.log 2 = 1 := div_self hl2.ne'
    linarith [show (-Real.log d / Real.log 2 + 1) * Real.log 2 = -Real.log d + Real.log 2 by
      field_simp [hl2.ne']]
  have hlogd_pos : 0 ≤ log2 (1 / d) := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by rw [one_le_div hd0]; linarith)) hl2.le
  have hht_ge2 : binaryEntropy d - (Real.log 2 / 2) * d ^ 2 * log2 (1 / d) - 4 * d ^ 2 ≤ binaryEntropy t := by
    have h1 : binaryEntropyDeriv t * (d - t) ≤
        (log2 (1 / d) + 1) * ((Real.log 2 / 2) * d ^ 2 + 2 * d ^ 3) := by
      have hderiv_pos : 0 ≤ log2 (1 / d) + 1 := by linarith
      exact mul_le_mul hh't_le hd_sub_t_le hd_sub_t_nn hderiv_pos
    have hdlog : d * log2 (1 / d) ≤ 1 := mul_log2_inv_le_one hd0 (by linarith)
    have h2 : (log2 (1 / d) + 1) * ((Real.log 2 / 2) * d ^ 2 + 2 * d ^ 3) ≤
        (Real.log 2 / 2) * d ^ 2 * log2 (1 / d) + 4 * d ^ 2 := by
      have hterm : 2 * d ^ 3 * log2 (1 / d) ≤ 2 * d ^ 2 := by
        have := mul_le_mul_of_nonneg_left hdlog (by positivity : (0 : ℝ) ≤ 2 * d ^ 2)
        linarith [show 2 * d ^ 2 * (d * log2 (1 / d)) = 2 * d ^ 3 * log2 (1 / d) by ring]
      nlinarith [pow_nonneg hd0.le 2]
    linarith
  -- Multiply by `b = 1/2 + (ln 2 / 2) * d`:
  have hha : binaryEntropy a = binaryEntropy t := by
    dsimp only [t]; exact binaryEntropy_symm a
  rw [hha] at hF_ge
  have hhd_ge : d * log2 (1 / d) ≤ binaryEntropy d := mul_log2_inv_le_binaryEntropy hd0 (by linarith)
  have hprod : binaryEntropy d / 2 + (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) - 10 * d ^ 2 ≤ b * binaryEntropy t := by
    have h1 : b * (binaryEntropy d - (Real.log 2 / 2) * d ^ 2 * log2 (1 / d) - 4 * d ^ 2) ≤ b * binaryEntropy t :=
      mul_le_mul_of_nonneg_left hht_ge2 (by dsimp only [b]; linarith)
    have hdlog : d * log2 (1 / d) ≤ 1 := mul_log2_inv_le_one hd0 (by linarith)
    have hx_hd : (Real.log 2 / 2) * d ^ 2 * log2 (1 / d) ≤ x * binaryEntropy d := by
      have := mul_le_mul_of_nonneg_left hhd_ge hx0.le
      dsimp only [x] at this ⊢; linarith [show (Real.log 2 / 2) * d * (d * log2 (1 / d)) =
        (Real.log 2 / 2) * d ^ 2 * log2 (1 / d) by ring]
    have hx_rem : x * ((Real.log 2 / 2) * d ^ 2 * log2 (1 / d)) ≤ d ^ 2 := by
      dsimp only [x]
      have h1' : (Real.log 2 / 2) * d * ((Real.log 2 / 2) * d ^ 2 * log2 (1 / d)) =
          ((Real.log 2) ^ 2 / 4) * d ^ 2 * (d * log2 (1 / d)) := by ring
      rw [h1']
      have h2' : ((Real.log 2) ^ 2 / 4) * d ^ 2 * (d * log2 (1 / d)) ≤ ((Real.log 2) ^ 2 / 4) * d ^ 2 :=
        mul_le_of_le_one_right (by positivity) hdlog
      have h3' : (Real.log 2) ^ 2 / 4 ≤ 1 := by nlinarith
      exact h2'.trans (by simpa using mul_le_mul_of_nonneg_right h3' (sq_nonneg d))
    have hx_4d2 : x * (4 * d ^ 2) ≤ 4 * d ^ 2 := by
      have hx_le1 : x ≤ 1 := by linarith
      exact mul_le_of_le_one_left (by positivity) hx_le1
    have hsplit : b * (binaryEntropy d - (Real.log 2 / 2) * d ^ 2 * log2 (1 / d) - 4 * d ^ 2) =
        binaryEntropy d / 2 - (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) - 2 * d ^ 2 +
        x * binaryEntropy d - x * ((Real.log 2 / 2) * d ^ 2 * log2 (1 / d)) - x * (4 * d ^ 2) := by
      dsimp only [b]; ring
    rw [hsplit] at h1
    linarith [sq_nonneg d]
  exact hprod.trans hF_ge

/-! ### Upper Bound for Theorem 5 -/

/-- For `b > 0`, `λ > 0`, and `t ∈ [0, 1]`, `b h(t) - λ t ≤ b log₂(1 + 2^(-λ / b))`. -/
lemma binaryEntropy_legendre_le {b lam t : ℝ} (hb : 0 < b) (hlam : 0 < lam)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b * binaryEntropy t - lam * t ≤ b * log2 (1 + (2 : ℝ) ^ (-lam / b)) := by
  let q : ℝ := (2 : ℝ) ^ (-lam / b)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  let t₀ : ℝ := q / (1 + q)
  have ht₀0 : 0 < t₀ := div_pos hq_pos (by linarith)
  have ht₀1 : t₀ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1t₀ : 1 - t₀ = 1 / (1 + q) := by dsimp only [t₀]; field_simp [(by linarith : (1 + q : ℝ) ≠ 0)]; ring
  have hderiv : binaryEntropyDeriv t₀ = lam / b := by
    unfold binaryEntropyDeriv log2
    have hratio : (1 - t₀) / t₀ = (2 : ℝ) ^ (lam / b) := by
      rw [h1t₀]; dsimp only [t₀, q]
      have h1q : (1 + (2 : ℝ) ^ (-lam / b)) ≠ 0 := by positivity
      rw [div_div_div_cancel_right₀ h1q, one_div, ← Real.rpow_neg zero_le_two, neg_div, neg_neg]
    rw [hratio, Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have htan := binaryEntropy_le_tangent ht₀0 ht₀1 ht0 ht1
  rw [binaryEntropy_tangent_eq ht₀0 ht₀1, hderiv] at htan
  have hneglog : -log2 (1 - t₀) = log2 (1 + q) := by
    rw [h1t₀]; unfold log2; rw [one_div, Real.log_inv]; ring
  rw [hneglog] at htan
  have hmul := mul_le_mul_of_nonneg_left htan hb.le
  have hcancel : b * (lam / b * t) = lam * t := by field_simp [hb.ne']
  linarith

set_option maxHeartbeats 600000 in
private lemma F_in_upper_regime2 {d r κ b : ℝ}
    (hd0 : 0 < d) (hd1_mil : d ≤ 1 / 1000000)
    (hr_eq : r = d / (1 - d)) (hr_pos : 0 < r) (hr_lt1 : r < 1) (hr_le : r ≤ 2 * d)
    (h2κ : (2 : ℝ) ^ (-2 * κ) = r) (hκ_gt : 31 < κ)
    (hκ_le_half_log : κ ≤ log2 (1 / d) / 2) (hrκ_small : r * κ ≤ 1 / 1000)
    (hrκ2_small : r * κ ^ 2 ≤ 1 / 20)
    (hGd_half : κ * d + (1 / 2) * log2 (1 + r) = binaryEntropy d / 2)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hb_pos : 0 < b)
    (hx_pos : 0 < b - 1 / 2) (hx_small : b - 1 / 2 ≤ 1 / (10 * κ)) :
    κ * (binaryEntropy b - 1 + d) + b * log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤
      binaryEntropy d / 2 + (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) + 30 * d ^ 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1d : 0 < 1 - d := by linarith
  have hκ_pos : 0 < κ := by linarith
  set x : ℝ := b - 1 / 2 with hx_def
  have hx_le_18 : x ≤ 1 / 8 := by
    have : 1 / (10 * κ) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hx_small.trans this
  have hhb_ge : 1 - 4 * x ^ 2 ≤ binaryEntropy b := by
    have h := binaryEntropy_half_add_ge_four_sq hx_pos.le hx_le_18
    rwa [show 1 / 2 + x = b by rw [hx_def]; ring] at h
  have hexp_ge : 1 - 2 * x ≤ binaryEntropy b / (2 * b) := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 - 2 * x) * (2 * b) = 1 - 4 * x ^ 2 := by rw [hx_def]; ring
    linarith
  have hrpow_le : r ^ (binaryEntropy b / (2 * b)) ≤ r * Real.exp (4 * Real.log 2 * κ * x) := by
    have h1 : r ^ (binaryEntropy b / (2 * b)) ≤ r ^ (1 - 2 * x) :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le hexp_ge
    have h2 : r ^ (1 - 2 * x) = r * Real.exp (4 * Real.log 2 * κ * x) := by
      rw [Real.rpow_sub hr_pos, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
      congr 1
      rw [← h2κ, ← Real.rpow_mul zero_le_two, Real.rpow_def_of_pos zero_lt_two]
      congr 1; ring
    linarith
  have hu0 : 0 ≤ 4 * Real.log 2 * κ * x := by positivity
  have hu1 : 4 * Real.log 2 * κ * x ≤ 1 := by
    have hκx : κ * x ≤ 1 / 10 := by
      have := mul_le_mul_of_nonneg_left hx_small hκ_pos.le
      have hcancel : κ * (1 / (10 * κ)) = 1 / 10 := by field_simp [hκ_pos.ne']
      linarith
    nlinarith
  have hexp_bd := exp_le_one_add_add_sq hu0 hu1
  have hlog_bd : log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤
      (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + (4 * Real.log 2 * κ * x) ^ 2) := by
    have hlog1 : Real.log (1 + r ^ (binaryEntropy b / (2 * b))) ≤ r ^ (binaryEntropy b / (2 * b)) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r ^ (binaryEntropy b / (2 * b)))
      linarith
    unfold log2
    rw [div_le_iff₀ hl2]
    have hrhs : (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + (4 * Real.log 2 * κ * x) ^ 2) * Real.log 2 =
        r * (1 + 4 * Real.log 2 * κ * x + (4 * Real.log 2 * κ * x) ^ 2) := by
      field_simp [hl2.ne']
    rw [hrhs]
    exact hlog1.trans (hrpow_le.trans (mul_le_mul_of_nonneg_left hexp_bd hr_pos.le))
  have hlogr_ge : (r - r ^ 2 / 2) / Real.log 2 ≤ log2 (1 + r) := by
    unfold log2; exact div_le_div_of_nonneg_right (log_one_add_ge_sub_sq hr_pos.le) hl2.le
  have hhb_quad : (2 / Real.log 2) * x ^ 2 ≤ 1 - binaryEntropy b := by
    have h := one_sub_binaryEntropy_ge_quad hb.1 hb.2
    simpa [hx_def] using h
  have hdiff_le : κ * (binaryEntropy b - 1 + d) + b * log2 (1 + r ^ (binaryEntropy b / (2 * b))) -
      binaryEntropy d / 2 ≤
      -(2 * κ / Real.log 2) * x ^ 2 +
        (1 / 2 + x) * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) -
        (r - r ^ 2 / 2) / (2 * Real.log 2) := by
    have h1 : b * log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤
        (1 / 2 + x) * ((r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + (4 * Real.log 2 * κ * x) ^ 2)) := by
      have hhalfx : (0 : ℝ) ≤ 1 / 2 + x := by linarith
      calc b * log2 (1 + r ^ (binaryEntropy b / (2 * b)))
          = (1 / 2 + x) * log2 (1 + r ^ (binaryEntropy b / (2 * b))) := by
              rw [show b = 1 / 2 + x by rw [hx_def]; ring]
        _ ≤ (1 / 2 + x) * ((r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + (4 * Real.log 2 * κ * x) ^ 2)) :=
              mul_le_mul_of_nonneg_left hlog_bd hhalfx
    have h2 : κ * (binaryEntropy b - 1) ≤ -(2 * κ / Real.log 2) * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hhb_quad hκ_pos.le
      linarith [show -(2 * κ / Real.log 2) * x ^ 2 = -(κ * (2 / Real.log 2 * x ^ 2)) by ring]
    have h3 : (1 / 2 + x) * ((r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + (4 * Real.log 2 * κ * x) ^ 2)) =
        (1 / 2 + x) * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) := by ring
    have h4 : (r - r ^ 2 / 2) / (2 * Real.log 2) ≤ (1 / 2) * log2 (1 + r) := by
      linarith [show (r - r ^ 2 / 2) / (2 * Real.log 2) = (1 / 2) * ((r - r ^ 2 / 2) / Real.log 2) by ring]
    linarith [hGd_half]
  have hquad_simp :
      -(2 * κ / Real.log 2) * x ^ 2 +
        (1 / 2 + x) * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) -
        (r - r ^ 2 / 2) / (2 * Real.log 2) ≤
      -((2 * κ / Real.log 2) * (1 - 10 * r * κ)) * x ^ 2 + (2 * r * κ + 5 * r) * x + r ^ 2 := by
    have h1 : (1 / 2) * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) -
        (r - r ^ 2 / 2) / (2 * Real.log 2) =
        2 * r * κ * x + 8 * Real.log 2 * r * κ ^ 2 * x ^ 2 + r ^ 2 / (4 * Real.log 2) := by
      have hrl : (r / Real.log 2) * Real.log 2 = r := div_mul_cancel₀ r hl2.ne'
      have hc1 : (1 / 2) * (r / Real.log 2) * (4 * Real.log 2 * κ * x) = 2 * r * κ * x := by
        calc (1 / 2) * (r / Real.log 2) * (4 * Real.log 2 * κ * x)
            = 2 * ((r / Real.log 2) * Real.log 2) * κ * x := by ring
          _ = 2 * r * κ * x := by rw [hrl]
      have hc2 : (1 / 2) * (r / Real.log 2) * (16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) =
          8 * Real.log 2 * r * κ ^ 2 * x ^ 2 := by
        calc (1 / 2) * (r / Real.log 2) * (16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2)
            = 8 * Real.log 2 * ((r / Real.log 2) * Real.log 2) * κ ^ 2 * x ^ 2 := by ring
          _ = 8 * Real.log 2 * r * κ ^ 2 * x ^ 2 := by rw [hrl]
      have hc3 : (1 / 2) * (r / Real.log 2) * 1 - (r - r ^ 2 / 2) / (2 * Real.log 2) =
          r ^ 2 / (4 * Real.log 2) := by ring
      linarith [show (1 / 2) * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) =
        (1 / 2) * (r / Real.log 2) * 1 + (1 / 2) * (r / Real.log 2) * (4 * Real.log 2 * κ * x) +
        (1 / 2) * (r / Real.log 2) * (16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) by ring]
    have h2 : x * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) ≤
        5 * r * x := by
      have hfac : 1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2 ≤ 3 := by
        have hsq : (4 * Real.log 2 * κ * x) ^ 2 ≤ 1 := by
          calc (4 * Real.log 2 * κ * x) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
            _ = 1 := one_pow 2
        linarith [show 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2 = (4 * Real.log 2 * κ * x) ^ 2 by ring]
      have h3 : (3 : ℝ) / Real.log 2 ≤ 5 := by rw [div_le_iff₀ hl2]; linarith
      calc x * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2)
          ≤ x * (r / Real.log 2) * 3 := by gcongr
        _ = (3 / Real.log 2) * (r * x) := by ring
        _ ≤ 5 * (r * x) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hr_pos.le hx_pos.le)
        _ = 5 * r * x := by ring
    have h3 : 8 * Real.log 2 * r * κ ^ 2 * x ^ 2 ≤ (2 * κ / Real.log 2) * (10 * r * κ) * x ^ 2 := by
      have hconst : 8 * (Real.log 2) ^ 2 ≤ 20 := by nlinarith only [hl2, hl2_lt]
      have hdiv : 8 * Real.log 2 ≤ (20 / Real.log 2) := by
        rw [le_div_iff₀ hl2]; linarith only [hconst]
      calc 8 * Real.log 2 * r * κ ^ 2 * x ^ 2
          = (8 * Real.log 2) * (r * κ ^ 2 * x ^ 2) := by ring
        _ ≤ (20 / Real.log 2) * (r * κ ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (2 * κ / Real.log 2) * (10 * r * κ) * x ^ 2 := by ring
    have h4 : r ^ 2 / (4 * Real.log 2) ≤ r ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (sq_nonneg r) (by linarith only [hl2_gt])
    linarith [show (1 / 2 + x) * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) =
      (1 / 2) * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) +
      x * (r / Real.log 2) * (1 + 4 * Real.log 2 * κ * x + 16 * (Real.log 2) ^ 2 * κ ^ 2 * x ^ 2) by ring]
  let A : ℝ := (2 * κ / Real.log 2) * (1 - 10 * r * κ)
  let B : ℝ := 2 * r * κ + 5 * r
  have hA_pos : 0 < A := by dsimp only [A]; exact mul_pos (by positivity) (by linarith)
  have hquad_max : -A * x ^ 2 + B * x ≤ B ^ 2 / (4 * A) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * A * x - B)]
  have hmax_le : B ^ 2 / (4 * A) + r ^ 2 ≤ (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) + 30 * d ^ 2 := by
    have hB2_le : B ^ 2 ≤ 4 * r ^ 2 * κ ^ 2 + 25 * r ^ 2 * κ := by
      dsimp only [B]; nlinarith [sq_nonneg r]
    have hA_ge : (2 * κ / Real.log 2) * (1 - 10 * r * κ) ≥ (2 * κ / Real.log 2) * (99 / 100) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hfrac1 : (4 * r ^ 2 * κ ^ 2) / (4 * A) ≤ (Real.log 2 / 2) * r ^ 2 * κ + 2 * d ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4A : 4 * A = (8 * κ / Real.log 2) * (1 - 10 * r * κ) := by dsimp only [A]; ring
      rw [h4A]
      have hcancel : (Real.log 2 / 2) * r ^ 2 * κ * ((8 * κ / Real.log 2) * (1 - 10 * r * κ)) =
          4 * r ^ 2 * κ ^ 2 - 40 * r ^ 3 * κ ^ 3 := by field_simp [hl2.ne']; ring
      have hrem : 40 * r ^ 3 * κ ^ 3 ≤ 2 * d ^ 2 * ((8 * κ / Real.log 2) * (1 - 10 * r * κ)) := by
        have h2 : 40 * (r * κ ^ 2) * r ^ 2 ≤ 8 * d ^ 2 := by
          have hr2 : r ^ 2 ≤ 4 * d ^ 2 := by nlinarith only [hr_le, hr_pos]
          nlinarith only [hrκ2_small, hr2, sq_nonneg r]
        have h3 : (8 * d ^ 2) * κ ≤ 2 * d ^ 2 * ((8 * κ / Real.log 2) * (1 - 10 * r * κ)) := by
          have h4 : (4 : ℝ) ≤ (8 / Real.log 2) * (1 - 10 * r * κ) := by
            have h4a : (4 : ℝ) ≤ (8 / Real.log 2) * (99 / 100) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; linarith only [hl2_lt]
            have h4b : (99 / 100 : ℝ) ≤ 1 - 10 * r * κ := by linarith only [hrκ_small]
            exact h4a.trans (mul_le_mul_of_nonneg_left h4b (div_nonneg (by norm_num) hl2.le))
          calc (8 * d ^ 2) * κ
              = (2 * d ^ 2 * κ) * 4 := by ring
            _ ≤ (2 * d ^ 2 * κ) * ((8 / Real.log 2) * (1 - 10 * r * κ)) :=
                  mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = 2 * d ^ 2 * ((8 * κ / Real.log 2) * (1 - 10 * r * κ)) := by ring
        have hmul_κ : (40 * (r * κ ^ 2) * r ^ 2) * κ ≤ (8 * d ^ 2) * κ :=
          mul_le_mul_of_nonneg_right h2 hκ_pos.le
        linarith only [hmul_κ, h3, show 40 * r ^ 3 * κ ^ 3 = (40 * (r * κ ^ 2) * r ^ 2) * κ by ring]
      linarith only [hcancel, hrem, show ((Real.log 2 / 2) * r ^ 2 * κ + 2 * d ^ 2) * ((8 * κ / Real.log 2) * (1 - 10 * r * κ)) =
        (Real.log 2 / 2) * r ^ 2 * κ * ((8 * κ / Real.log 2) * (1 - 10 * r * κ)) +
        2 * d ^ 2 * ((8 * κ / Real.log 2) * (1 - 10 * r * κ)) by ring]
    have hfrac2 : (25 * r ^ 2 * κ) / (4 * A) ≤ 10 * d ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4A : (8 * κ / Real.log 2) * (99 / 100) ≤ 4 * A := by
        calc (8 * κ / Real.log 2) * (99 / 100)
            = 4 * ((2 * κ / Real.log 2) * (99 / 100)) := by ring
          _ ≤ 4 * A := mul_le_mul_of_nonneg_left hA_ge (by norm_num)
      have hconst : (25 * 4 : ℝ) ≤ 10 * ((8 / Real.log 2) * (99 / 100)) := by
        rw [show (10 : ℝ) * ((8 / Real.log 2) * (99 / 100)) = (10 * 8 * 99 / 100) / Real.log 2 by ring,
          le_div_iff₀ hl2]; linarith only [hl2_lt]
      have hle_r2 : r ^ 2 ≤ 4 * d ^ 2 := by nlinarith only [hr_le, hr_pos]
      have hmul : 25 * r ^ 2 * κ ≤ (25 * 4) * d ^ 2 * κ := by
        calc 25 * r ^ 2 * κ = (25 * κ) * r ^ 2 := by ring
          _ ≤ (25 * κ) * (4 * d ^ 2) := mul_le_mul_of_nonneg_left hle_r2 (by positivity)
          _ = (25 * 4) * d ^ 2 * κ := by ring
      have hmul1 : (25 * 4) * d ^ 2 * κ ≤ (10 * ((8 / Real.log 2) * (99 / 100))) * d ^ 2 * κ := by
        calc (25 * 4) * d ^ 2 * κ = (25 * 4) * (d ^ 2 * κ) := by ring
          _ ≤ (10 * ((8 / Real.log 2) * (99 / 100))) * (d ^ 2 * κ) :=
                mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = (10 * ((8 / Real.log 2) * (99 / 100))) * d ^ 2 * κ := by ring
      have hmul2 : (10 * ((8 / Real.log 2) * (99 / 100))) * d ^ 2 * κ ≤ 10 * d ^ 2 * (4 * A) := by
        have heq : (10 * ((8 / Real.log 2) * (99 / 100))) * d ^ 2 * κ =
            10 * d ^ 2 * ((8 * κ / Real.log 2) * (99 / 100)) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left h4A (by positivity)
      exact hmul.trans (hmul1.trans hmul2)
    have hmain_term : (Real.log 2 / 2) * r ^ 2 * κ ≤
        (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) + 2 * d ^ 2 := by
      have hr2_le : r ^ 2 ≤ d ^ 2 * (1 + 4 * d) := by
        rw [hr_eq, div_pow, div_le_iff₀ (by positivity)]
        have h1 : (1 - d) ^ 2 * (1 + 4 * d) = 1 + 2 * d - 7 * d ^ 2 + 4 * d ^ 3 := by ring
        have h2 : 1 ≤ (1 - d) ^ 2 * (1 + 4 * d) := by
          have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd0.le 3
          nlinarith only [hd0, hd1_mil, h1, hd3]
        calc d ^ 2 = d ^ 2 * 1 := (mul_one _).symm
          _ ≤ d ^ 2 * ((1 - d) ^ 2 * (1 + 4 * d)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
          _ = d ^ 2 * (1 + 4 * d) * (1 - d) ^ 2 := by ring
      calc (Real.log 2 / 2) * r ^ 2 * κ
          ≤ (Real.log 2 / 2) * (d ^ 2 * (1 + 4 * d)) * (log2 (1 / d) / 2) := by
              have h1 := mul_le_mul_of_nonneg_left hr2_le (by positivity : 0 ≤ Real.log 2 / 2)
              exact mul_le_mul h1 hκ_le_half_log hκ_pos.le (by positivity)
        _ = (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) + Real.log 2 * d ^ 2 * (d * log2 (1 / d)) := by ring
        _ ≤ (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) + 2 * d ^ 2 := by
              have hdlog : d * log2 (1 / d) ≤ 1 := mul_log2_inv_le_one hd0 (by linarith only [hd1_mil])
              have hmul_l : Real.log 2 * (d * log2 (1 / d)) ≤ 2 := by
                have h1 : Real.log 2 * (d * log2 (1 / d)) ≤ Real.log 2 * 1 :=
                  mul_le_mul_of_nonneg_left hdlog hl2.le
                linarith only [h1, hl2_lt]
              have hmul_d2 : Real.log 2 * d ^ 2 * (d * log2 (1 / d)) ≤ 2 * d ^ 2 := by
                calc Real.log 2 * d ^ 2 * (d * log2 (1 / d))
                    = (Real.log 2 * (d * log2 (1 / d))) * d ^ 2 := by ring
                  _ ≤ 2 * d ^ 2 := mul_le_mul_of_nonneg_right hmul_l (sq_nonneg d)
              linarith only [hmul_d2]
    have hB_split : B ^ 2 / (4 * A) ≤ (4 * r ^ 2 * κ ^ 2) / (4 * A) + (25 * r ^ 2 * κ) / (4 * A) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hB2_le (by positivity)
    have hr2_4d2 : r ^ 2 ≤ 4 * d ^ 2 := by nlinarith only [hr_le, hr_pos]
    linarith only [hB_split, hfrac1, hfrac2, hmain_term, hr2_4d2, sq_nonneg d]
  linarith

set_option maxHeartbeats 600000 in
/-- Upper bound for Theorem 5 on `(0, (1/1000)⁷]`. -/
lemma F_in_upper_bound {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ (1 / 1000 : ℝ) ^ (7 : ℕ)) :
    F_in d ≤ binaryEntropy d / 2 + (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) + 30 * d ^ 2 := by
  have hd1_mil : d ≤ 1 / 1000000 := by
    have h1 : (1 / 1000 : ℝ) ^ (7 : ℕ) ≤ (1 / 1000 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
    have h2 : (1 / 1000 : ℝ) ^ (2 : ℕ) = 1 / 1000000 := by norm_num
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  let r : ℝ := d / (1 - d)
  let κ : ℝ := binaryEntropyDeriv d / 2
  have h1d : 0 < 1 - d := by linarith
  have hr_pos : 0 < r := div_pos hd0 h1d
  have hr_lt1 : r < 1 := by dsimp only [r]; rw [div_lt_one h1d]; linarith
  have hr_le : r ≤ 2 * d := by dsimp only [r]; rw [div_le_iff₀ h1d]; nlinarith
  have hr_ge : d ≤ r := by dsimp only [r]; rw [le_div_iff₀ h1d]; nlinarith
  have hκ_eq : κ = log2 (1 / r) / 2 := by
    dsimp only [κ, r]; unfold binaryEntropyDeriv; rw [one_div, inv_div]
  have h2κ : (2 : ℝ) ^ (-2 * κ) = r := by
    dsimp only [κ]; unfold binaryEntropyDeriv log2
    have heq : -2 * (Real.log ((1 - d) / d) / Real.log 2 / 2) = Real.log r / Real.log 2 := by
      dsimp only [r]; rw [Real.log_div h1d.ne' hd0.ne', Real.log_div hd0.ne' h1d.ne']
      field_simp [hl2.ne']; ring
    rw [heq, Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ hl2.ne', Real.exp_log hr_pos]
  -- Useful size bounds on `κ` for `d ≤ 10⁻⁶`:
  -- `(1 - d) / d ≥ 999999 > 2¹⁹`, so `κ > 9.5`:
  have hκ_gt : 31 < κ := by
    dsimp only [κ]; unfold binaryEntropyDeriv log2
    have hlog1000 : 9 * Real.log 2 < Real.log 1000 := by
      have h512 : (2 : ℝ) ^ (9 : ℕ) < 1000 := by norm_num
      have h := Real.log_lt_log (by positivity) h512
      rw [Real.log_pow] at h
      push_cast at h; exact h
    have hlog_inv_d : 63 * Real.log 2 < Real.log (1 / d) := by
      have hinv : (1000 : ℝ) ^ (7 : ℕ) ≤ 1 / d := by
        rw [le_div_iff₀ hd0]
        have h1 : (1000 : ℝ) ^ (7 : ℕ) * (1 / 1000 : ℝ) ^ (7 : ℕ) = 1 := by
          rw [← mul_pow]; norm_num
        have h2 := mul_le_mul_of_nonneg_left hd1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1000) 7)
        linarith
      have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 1000) 7) hinv
      rw [Real.log_pow] at h
      push_cast at h; linarith
    have hlog_1d : -Real.log 2 ≤ Real.log (1 - d) := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - d := by linarith
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hhalf
      rw [one_div, Real.log_inv] at h; exact h
    have hlog_ratio : 62 * Real.log 2 < Real.log ((1 - d) / d) := by
      have heq : Real.log ((1 - d) / d) = Real.log (1 - d) + Real.log (1 / d) := by
        rw [Real.log_div h1d.ne' hd0.ne', one_div, Real.log_inv]; ring
      linarith
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_div_iff₀ hl2]
    linarith
  have hκ_pos : 0 < κ := by linarith
  -- Also `r * κ ≤ 1 / 1000` since `r ≤ 2d`, `κ ≤ log₂(1/d)/2`, and `d * log₂(1/d) ≤ √d` (in fact `2 * d * log₂(1/d) ≤ 2 * 10⁻³ * ...`):
  -- Even simpler: `log₂(1/d) ≤ 1 / (10 * √d)`? Better: `log(u) ≤ u^(1/4) * 4` via `log(x) ≤ x - 1` applied to `x = u^(1/4)`!
  have hlog_inv_d_le : log2 (1 / d) ≤ 8 * d ^ (-(1 / 4 : ℝ)) := by
    unfold log2
    have h1 : Real.log (d ^ (-(1 / 4 : ℝ))) ≤ d ^ (-(1 / 4 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd0 _)
    rw [Real.log_rpow hd0] at h1
    rw [one_div, Real.log_inv, div_le_iff₀ hl2]
    have h2 : -Real.log d ≤ 4 * d ^ (-(1 / 4 : ℝ)) := by linarith
    have h3 : (4 : ℝ) ≤ 8 * Real.log 2 := by linarith
    nlinarith [Real.rpow_pos_of_pos hd0 (-(1 / 4 : ℝ))]
  have hκ_le_half_log : κ ≤ log2 (1 / d) / 2 := by
    dsimp only [κ]; unfold binaryEntropyDeriv log2
    have h1 : (1 - d) / d ≤ 1 / d := div_le_div_of_nonneg_right (by linarith) hd0.le
    have h2 := Real.log_le_log (div_pos h1d hd0) h1
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2 hl2.le) (by norm_num)
  have hd_quarter : d ^ (1 / 4 : ℝ) ≤ 1 / 10 := by
    have h1 : (d ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
    have h2 : (d ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (1 / 10 : ℝ) ^ (4 : ℕ) := by
      rw [h1]; linarith [show (1 / 1000000 : ℝ) ≤ (1 / 10 : ℝ) ^ (4 : ℕ) by norm_num]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h2
  have hd34_mul_κ : d ^ (3 / 4 : ℝ) * κ ≤ 4 / 100 := by
    have h1 : d ^ (3 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ)) = d ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hd0]; norm_num
    have hd12 : d ^ (1 / 2 : ℝ) ≤ 1 / 100 := by
      have hsq : (d ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
        (by rw [hsq]; linarith [show (1 / 1000000 : ℝ) ≤ (1 / 100 : ℝ) ^ (2 : ℕ) by norm_num])
    calc d ^ (3 / 4 : ℝ) * κ
        ≤ d ^ (3 / 4 : ℝ) * (4 * d ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hd0.le _)
      _ = 4 * (d ^ (3 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ))) := by ring
      _ = 4 * d ^ (1 / 2 : ℝ) := by rw [h1]
      _ ≤ 4 / 100 := by linarith
  have hrκ_small : r * κ ≤ 1 / 1000 := by
    have hd_rpow : d = d ^ (1 / 4 : ℝ) * d ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hd0]; norm_num
    have h1 : d * κ ≤ 4 / 1000 := by
      rw [hd_rpow, mul_assoc]
      exact (mul_le_mul hd_quarter hd34_mul_κ (by positivity) (by norm_num)).trans (by norm_num)
    -- Actually `d ≤ 10⁻⁶`, so `d^(1/2) ≤ 10⁻³`, `d^(3/4) * κ ≤ 4/1000`!
    have hd12 : d ^ (1 / 2 : ℝ) ≤ 1 / 1000 := by
      have hsq : (d ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
        (by rw [hsq]; linarith [show (1 / 1000000 : ℝ) ≤ (1 / 1000 : ℝ) ^ (2 : ℕ) by norm_num])
    have h2 : d ^ (3 / 4 : ℝ) * κ ≤ 4 / 1000 := by
      have hmul : d ^ (3 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ)) = d ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hd0]; norm_num
      calc d ^ (3 / 4 : ℝ) * κ
          ≤ 4 * (d ^ (3 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ))) := by
              nlinarith [Real.rpow_nonneg hd0.le (3 / 4 : ℝ)]
        _ = 4 * d ^ (1 / 2 : ℝ) := by rw [hmul]
        _ ≤ 4 / 1000 := by linarith
    have h3 : d * κ ≤ 4 / 10000 := by
      rw [hd_rpow, mul_assoc]
      exact (mul_le_mul hd_quarter h2 (by positivity) (by norm_num)).trans (by norm_num)
    nlinarith
  have hrκ2_small : r * κ ^ 2 ≤ 1 / 20 := by
    have hd12 : d ^ (1 / 2 : ℝ) ≤ 1 / 1000 := by
      have hsq : (d ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
        (by rw [hsq]; linarith [show (1 / 1000000 : ℝ) ≤ (1 / 1000 : ℝ) ^ (2 : ℕ) by norm_num])
    have hκ_le : κ ≤ 4 * d ^ (-(1 / 4 : ℝ)) := by linarith only [hκ_le_half_log, hlog_inv_d_le]
    have hκ2_le : κ ^ 2 ≤ 16 * d ^ (-(1 / 2 : ℝ)) := by
      have hsq : (d ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) = d ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
      have h1 : κ ^ 2 ≤ (4 * d ^ (-(1 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ hκ_pos.le hκ_le 2
      rw [mul_pow, hsq] at h1; linarith only [h1]
    have hmul_d : d * d ^ (-(1 / 2 : ℝ)) = d ^ (1 / 2 : ℝ) := by
      calc d * d ^ (-(1 / 2 : ℝ))
          = d ^ (1 : ℝ) * d ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = d ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hd0 _ _).symm
        _ = d ^ (1 / 2 : ℝ) := by norm_num
    calc r * κ ^ 2
        ≤ (2 * d) * (16 * d ^ (-(1 / 2 : ℝ))) := mul_le_mul hr_le hκ2_le (sq_nonneg κ) (by linarith only [hd0])
      _ = 32 * (d * d ^ (-(1 / 2 : ℝ))) := by ring
      _ = 32 * d ^ (1 / 2 : ℝ) := by rw [hmul_d]
      _ ≤ 1 / 20 := by linarith only [hd12]
  -- Identity: `κ * d + (1/2) * log₂(1 + r) = h(d) / 2`!
  have hGd_half : κ * d + (1 / 2) * log2 (1 + r) = binaryEntropy d / 2 := by
    have h1r : 1 + r = 1 / (1 - d) := by dsimp only [r]; field_simp [h1d.ne']; ring
    rw [h1r]; dsimp only [κ]; unfold binaryEntropyDeriv binaryEntropy negPLogP log2
    simp only [not_le.mpr hd0, not_le.mpr h1d, ↓reduceIte]
    rw [Real.log_div h1d.ne' hd0.ne', Real.log_div one_ne_zero h1d.ne', Real.log_one, zero_sub]
    field_simp [hl2.ne']; ring
  -- Main upper bound via support function at slope `κ`:
  set M : ℝ := binaryEntropy d / 2 + (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) + 30 * d ^ 2
  have hnonempty : ({ R₁ : ℝ | ∃ R₂ : ℝ, (R₁, R₂) ∈ R_in ∧ 1 - d ≤ R₂ }).Nonempty := by
    refine ⟨0, 1, subset_convexHull ℝ _ ⟨1, 1 / 2, ⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩, ?_⟩, by linarith [hd0]⟩
    apply Prod.ext
    · simp [binaryEntropy_one]
    · simp only [one_mul]; exact binaryEntropy_half.symm
  refine csSup_le hnonempty ?_
  rintro R₁ ⟨R₂, hR, hR2⟩
  have hsup : R₁ + κ * (R₂ - (1 - d)) ≤ M := by
    have hsub : R_in ⊆ { p : ℝ × ℝ | p.1 + κ * (p.2 - (1 - d)) ≤ M } := by
      apply convexHull_min
      · rintro p ⟨a, b, ha, hb, rfl⟩
        show b * binaryEntropy a + κ * (a * binaryEntropy b - (1 - d)) ≤ M
        -- Bound `b h(a) + κ a h(b) - κ(1 - d)` by `G_d(b)` and analyze 3 regimes of `b = 1/2 + x`!
        let t : ℝ := 1 - a
        have ht0 : 0 ≤ t := sub_nonneg.mpr ha.2
        have ht1 : t ≤ 1 := by linarith [ha.1]
        have hha : binaryEntropy a = binaryEntropy t := by dsimp only [t]; exact binaryEntropy_symm a
        have hrew : b * binaryEntropy a + κ * (a * binaryEntropy b - (1 - d)) =
            κ * (binaryEntropy b - 1 + d) + (b * binaryEntropy t - (κ * binaryEntropy b) * t) := by
          rw [hha]; dsimp only [t]; ring
        rw [hrew]
        -- Case `b = 0` or `b = 1` where `h(b) = 0`:
        by_cases hhb0 : binaryEntropy b = 0
        · rw [hhb0, mul_zero, zero_mul, sub_zero]
          have hbe_le1 : binaryEntropy t ≤ 1 := by
            have h := one_sub_binaryEntropy_ge_quad ht0 ht1
            linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (t - 1 / 2))]
          have h1 : κ * (0 - 1 + d) + b * binaryEntropy t ≤ κ * (d - 1) + 1 := by nlinarith [hb.1, hb.2]
          have hhd_nn : 0 ≤ binaryEntropy d := by
            have := mul_log2_inv_le_binaryEntropy hd0 (by linarith)
            have hlog_nn : 0 ≤ log2 (1 / d) := by
              unfold log2; exact div_nonneg (Real.log_nonneg (by rw [one_le_div hd0]; linarith)) hl2.le
            nlinarith
          have hlog_nn : 0 ≤ log2 (1 / d) := by
            unfold log2; exact div_nonneg (Real.log_nonneg (by rw [one_le_div hd0]; linarith)) hl2.le
          dsimp only [M]
          have hpos_m : 0 ≤ (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) + 30 * d ^ 2 := by positivity
          have hneg_k : κ * (d - 1) + 1 ≤ 0 := by nlinarith [hκ_gt, hd1_mil]
          linarith
        -- Now `0 < h(b)` and hence `0 < b < 1`:
        have hb_pos : 0 < b := by
          rcases eq_or_lt_of_le hb.1 with rfl | hlt
          · exact absurd binaryEntropy_zero hhb0
          · exact hlt
        have hb_lt1 : b < 1 := by
          rcases eq_or_lt_of_le hb.2 with rfl | hlt
          · exact absurd binaryEntropy_one hhb0
          · exact hlt
        have hhb_pos : 0 < binaryEntropy b := by
          have hnn : 0 ≤ binaryEntropy b := by
            have := mul_log2_inv_le_binaryEntropy hb_pos hb_lt1
            have hlog_nn : 0 ≤ log2 (1 / b) := by
              unfold log2; exact div_nonneg (Real.log_nonneg (by rw [one_le_div hb_pos]; linarith)) hl2.le
            nlinarith
          exact lt_of_le_of_ne hnn (Ne.symm hhb0)
        have hleg := binaryEntropy_legendre_le hb_pos (mul_pos hκ_pos hhb_pos) ht0 ht1
        have hrpow_eq : (2 : ℝ) ^ (-(κ * binaryEntropy b) / b) = r ^ (binaryEntropy b / (2 * b)) := by
          rw [← h2κ, ← Real.rpow_mul zero_le_two]
          congr 1; field_simp [hb_pos.ne']
        rw [hrpow_eq] at hleg
        -- Now it suffices to bound `G_d(b) := κ(h(b) - 1 + d) + b log₂(1 + r^(h(b)/(2b))) ≤ M`:
        suffices hGd : κ * (binaryEntropy b - 1 + d) + b * log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤ M by
          linarith
        have hlog_nn : 0 ≤ log2 (1 / d) := by
          unfold log2; exact div_nonneg (Real.log_nonneg (by rw [one_le_div hd0]; linarith)) hl2.le
        have hM_ge_half : binaryEntropy d / 2 ≤ M := by
          dsimp only [M]
          have : 0 ≤ (Real.log 2 / 4) * d ^ 2 * log2 (1 / d) + 30 * d ^ 2 := by positivity
          linarith
        -- Split into the three regimes of `x = b - 1/2`:
        let x : ℝ := b - 1 / 2
        by_cases hx_le0 : x ≤ 0
        · -- Regime 1: `b ≤ 1/2`. By concavity of `h`, `h(b) ≥ 2b`, so `h(b)/(2b) ≥ 1`, `r^(h(b)/(2b)) ≤ r`:
          have hhb_ge_2b : 2 * b ≤ binaryEntropy b := by
            have hcomb := concaveOn_binaryEntropy.2 ⟨le_rfl, zero_le_one⟩ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2), (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
              (show 0 ≤ 1 - 2 * b by dsimp only [x] at hx_le0; linarith) (by linarith : 0 ≤ 2 * b) (by ring)
            simp only [smul_eq_mul, binaryEntropy_zero, binaryEntropy_half, mul_zero, zero_add, mul_one] at hcomb
            have heq : 2 * b * (1 / 2 : ℝ) = b := by ring
            rwa [heq] at hcomb
          have hexp_ge1 : 1 ≤ binaryEntropy b / (2 * b) := (one_le_div (by positivity)).mpr hhb_ge_2b
          have hrpow_le : r ^ (binaryEntropy b / (2 * b)) ≤ r := by
            calc r ^ (binaryEntropy b / (2 * b)) ≤ r ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le hexp_ge1
              _ = r := Real.rpow_one r
          have hlog_le : log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤ log2 (1 + r) := by
            unfold log2
            exact div_le_div_of_nonneg_right
              (Real.log_le_log (by positivity) (by linarith)) hl2.le
          have hlog_nn' : 0 ≤ log2 (1 + r) := by
            unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) hl2.le
          have hhb_le1 : binaryEntropy b ≤ 1 := by
            have h := one_sub_binaryEntropy_ge_quad hb.1 hb.2
            linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le) (sq_nonneg (b - 1 / 2))]
          have h1 : b * log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤ (1 / 2) * log2 (1 + r) := by
            calc b * log2 (1 + r ^ (binaryEntropy b / (2 * b)))
                ≤ b * log2 (1 + r) := mul_le_mul_of_nonneg_left hlog_le hb.1
              _ ≤ (1 / 2) * log2 (1 + r) := mul_le_mul_of_nonneg_right (by dsimp only [x] at hx_le0; linarith) hlog_nn'
          have h2 : κ * (binaryEntropy b - 1 + d) ≤ κ * d := by nlinarith
          linarith [hGd_half, hM_ge_half]
        · push Not at hx_le0
          by_cases hx_small : x ≤ 1 / (10 * κ)
          · -- Regime 2: `0 < x ≤ 1 / (10 κ)`.
            exact F_in_upper_regime2 hd0 hd1_mil rfl hr_pos hr_lt1 hr_le h2κ hκ_gt
              hκ_le_half_log hrκ_small hrκ2_small hGd_half hb hb_pos hx_le0 hx_small
          · -- Regime 3: `x > 1 / (10 κ)`.
            push Not at hx_small
            by_cases hx_18 : x ≤ 1 / 8
            · -- Subregime 3a: `1 / (10 κ) < x ≤ 1 / 8`.
              have hhb_ge : 1 - 4 * x ^ 2 ≤ binaryEntropy b := by
                have h := binaryEntropy_half_add_ge_four_sq hx_le0.le hx_18
                rwa [show 1 / 2 + x = b by dsimp only [x]; ring] at h
              have hexp_ge : 3 / 4 ≤ binaryEntropy b / (2 * b) := by
                have h1 : 1 - 2 * x ≤ binaryEntropy b / (2 * b) := by
                  rw [le_div_iff₀ (by positivity)]
                  have : (1 - 2 * x) * (2 * b) = 1 - 4 * x ^ 2 := by dsimp only [x]; ring
                  linarith
                linarith
              have hrpow_le : r ^ (binaryEntropy b / (2 * b)) ≤ r ^ (3 / 4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le hexp_ge
              have hblog_le : b * log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤ 2 * r ^ (3 / 4 : ℝ) := by
                have hlog1 : log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤ r ^ (3 / 4 : ℝ) / Real.log 2 := by
                  unfold log2
                  refine div_le_div_of_nonneg_right ?_ hl2.le
                  have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r ^ (binaryEntropy b / (2 * b)))
                  linarith
                have h1 : (1 / Real.log 2) ≤ 2 := by rw [div_le_iff₀ hl2]; linarith
                calc b * log2 (1 + r ^ (binaryEntropy b / (2 * b)))
                    ≤ 1 * (r ^ (3 / 4 : ℝ) / Real.log 2) :=
                        mul_le_mul hb.2 hlog1
                          (by unfold log2; exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Real.rpow_nonneg hr_pos.le _))) hl2.le)
                          zero_le_one
                  _ = (1 / Real.log 2) * r ^ (3 / 4 : ℝ) := by ring
                  _ ≤ 2 * r ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr_pos.le _)
              have hpen_ge : 1 / (50 * Real.log 2 * κ) ≤ κ * (1 - binaryEntropy b) := by
                have hq := one_sub_binaryEntropy_ge_quad hb.1 hb.2
                have hx2 : 1 / (100 * κ ^ 2) ≤ (b - 1 / 2) ^ 2 := by
                  have h0 : 0 ≤ 1 / (10 * κ) := by positivity
                  have h1 : (1 / (10 * κ)) ^ 2 ≤ x ^ 2 := by nlinarith [hx_small]
                  have h2 : (1 / (10 * κ)) ^ 2 = 1 / (100 * κ ^ 2) := by field_simp [hκ_pos.ne']; ring
                  dsimp only [x] at h1; linarith
                have h3 : κ * ((2 / Real.log 2) * (1 / (100 * κ ^ 2))) = 1 / (50 * Real.log 2 * κ) := by
                  field_simp [hl2.ne', hκ_pos.ne']; ring
                calc 1 / (50 * Real.log 2 * κ)
                    = κ * ((2 / Real.log 2) * (1 / (100 * κ ^ 2))) := h3.symm
                  _ ≤ κ * ((2 / Real.log 2) * (b - 1 / 2) ^ 2) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2 (by positivity)) hκ_pos.le
                  _ ≤ κ * (1 - binaryEntropy b) := mul_le_mul_of_nonneg_left hq hκ_pos.le
              -- Show `2 * r^(3/4) ≤ 1 / (50 * ln 2 * κ)` using `r ≤ 2 d` and `d^(3/4) * κ ≤ 4/1000`!
              have hr34_le : 2 * r ^ (3 / 4 : ℝ) ≤ 1 / (50 * Real.log 2 * κ) := by
                have hr34 : r ^ (3 / 4 : ℝ) ≤ 2 * d ^ (3 / 4 : ℝ) := by
                  have h1 : r ^ (3 / 4 : ℝ) ≤ (2 * d) ^ (3 / 4 : ℝ) :=
                    Real.rpow_le_rpow hr_pos.le hr_le (by norm_num)
                  rw [Real.mul_rpow (by norm_num) hd0.le] at h1
                  have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
                    calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
                      _ = 2 := Real.rpow_one 2
                  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd0.le _))
                rw [le_div_iff₀ (by positivity)]
                have hd12 : d ^ (1 / 2 : ℝ) ≤ 1 / 1000 := by
                  have hsq : (d ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = d := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
                  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
                    (by rw [hsq]; linarith [show (1 / 1000000 : ℝ) ≤ (1 / 1000 : ℝ) ^ (2 : ℕ) by norm_num])
                have hdk : d ^ (3 / 4 : ℝ) * κ ≤ 4 / 1000 := by
                  have hmul : d ^ (3 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ)) = d ^ (1 / 2 : ℝ) := by
                    rw [← Real.rpow_add hd0]; norm_num
                  calc d ^ (3 / 4 : ℝ) * κ
                      ≤ 4 * (d ^ (3 / 4 : ℝ) * d ^ (-(1 / 4 : ℝ))) := by
                          nlinarith [Real.rpow_nonneg hd0.le (3 / 4 : ℝ)]
                    _ = 4 * d ^ (1 / 2 : ℝ) := by rw [hmul]
                    _ ≤ 4 / 1000 := by linarith
                have hprod : 2 * r ^ (3 / 4 : ℝ) * (50 * Real.log 2 * κ) ≤ 200 * Real.log 2 * (d ^ (3 / 4 : ℝ) * κ) := by
                  have := mul_le_mul_of_nonneg_left hr34 (by positivity : 0 ≤ 100 * Real.log 2 * κ)
                  linarith [show 2 * r ^ (3 / 4 : ℝ) * (50 * Real.log 2 * κ) = 100 * Real.log 2 * κ * r ^ (3 / 4 : ℝ) by ring,
                    show 100 * Real.log 2 * κ * (2 * d ^ (3 / 4 : ℝ)) = 200 * Real.log 2 * (d ^ (3 / 4 : ℝ) * κ) by ring]
                nlinarith only [hprod, hdk, hl2_lt, hl2]
              have hlog_r_nn : 0 ≤ log2 (1 + r) := by
                unfold log2; exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right hr_pos.le)) hl2.le
              linarith only [hGd_half, hM_ge_half, hblog_le, hpen_ge, hr34_le, hlog_r_nn]
            · -- Subregime 3b: `x > 1 / 8`.
              push Not at hx_18
              have hblog_le : b * log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤ 1 := by
                have hrpow_le1 : r ^ (binaryEntropy b / (2 * b)) ≤ 1 :=
                  Real.rpow_le_one hr_pos.le hr_lt1.le (by positivity)
                have hlog_le1 : log2 (1 + r ^ (binaryEntropy b / (2 * b))) ≤ 1 := by
                  unfold log2; rw [div_le_one hl2]
                  exact Real.log_le_log (by positivity) (by linarith)
                have hlog_nn' : 0 ≤ log2 (1 + r ^ (binaryEntropy b / (2 * b))) := by
                  unfold log2; exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Real.rpow_nonneg hr_pos.le _))) hl2.le
                nlinarith only [hb.1, hb.2, hlog_le1, hlog_nn']
              have hpen_ge : 1 ≤ κ * (1 - binaryEntropy b) := by
                have hq := one_sub_binaryEntropy_ge_quad hb.1 hb.2
                have hx2 : (1 / 64 : ℝ) ≤ (b - 1 / 2) ^ 2 := by dsimp only [x] at hx_18; nlinarith only [hx_18]
                have h1 : 1 ≤ κ * ((2 / Real.log 2) * (1 / 64)) := by
                  have hdiv : (32 : ℝ) * Real.log 2 < 31 := by linarith only [hl2_lt]
                  have heq : κ * ((2 / Real.log 2) * (1 / 64)) = κ / (32 * Real.log 2) := by ring
                  rw [heq, one_le_div (by positivity)]; linarith only [hdiv, hκ_gt]
                calc (1 : ℝ) ≤ κ * ((2 / Real.log 2) * (1 / 64)) := h1
                  _ ≤ κ * ((2 / Real.log 2) * (b - 1 / 2) ^ 2) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2 (by positivity)) hκ_pos.le
                  _ ≤ κ * (1 - binaryEntropy b) := mul_le_mul_of_nonneg_left hq hκ_pos.le
              have hlog_r_nn : 0 ≤ log2 (1 + r) := by
                unfold log2; exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right hr_pos.le)) hl2.le
              linarith only [hGd_half, hM_ge_half, hblog_le, hpen_ge, hlog_r_nn]
      · intro p hp q hq u v hu hv huv
        have hp' : p.1 + κ * (p.2 - (1 - d)) ≤ M := hp
        have hq' : q.1 + κ * (q.2 - (1 - d)) ≤ M := hq
        show u * p.1 + v * q.1 + κ * (u * p.2 + v * q.2 - (1 - d)) ≤ M
        have heq : u * p.1 + v * q.1 + κ * (u * p.2 + v * q.2 - (1 - d)) =
            u * (p.1 + κ * (p.2 - (1 - d))) + v * (q.1 + κ * (q.2 - (1 - d))) := by
          calc u * p.1 + v * q.1 + κ * (u * p.2 + v * q.2 - (1 - d))
              = u * p.1 + v * q.1 + κ * (u * p.2 + v * q.2 - (u + v) * (1 - d)) := by rw [huv, one_mul]
            _ = u * (p.1 + κ * (p.2 - (1 - d))) + v * (q.1 + κ * (q.2 - (1 - d))) := by ring
        rw [heq]
        calc u * (p.1 + κ * (p.2 - (1 - d))) + v * (q.1 + κ * (q.2 - (1 - d)))
            ≤ u * M + v * M := add_le_add (mul_le_mul_of_nonneg_left hp' hu) (mul_le_mul_of_nonneg_left hq' hv)
          _ = (u + v) * M := by ring
          _ = M := by rw [huv, one_mul]
    exact hsub hR
  have hnonneg : 0 ≤ κ * (R₂ - (1 - d)) := mul_nonneg hκ_pos.le (sub_nonneg.mpr hR2)
  linarith

/-! ### Theorem 5: Exact One-Way Corner Asymptotics of Shannon's Inner Bound -/

/-- **Theorem 5 (`thm:corner_inner`)**: As `d → 0+`,
`F_in(d) = h(d) / 2 + (ln 2 / 4) * d² * log₂(1/d) + O(d²)`. -/
theorem corner_inner_asymptotics :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun d => F_in d - (binaryEntropy d / 2 + (Real.log 2 / 4) * d ^ 2 * log2 (1 / d)))
      (fun d => d ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨30, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) ^ (7 : ℕ))] with d hd
  have h100 : (1 / 1000 : ℝ) ^ (7 : ℕ) ≤ 1 / 100 := by
    calc (1 / 1000 : ℝ) ^ (7 : ℕ) ≤ (1 / 1000 : ℝ) ^ (1 : ℕ) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hlow := F_in_lower_bound hd.1 (hd.2.le.trans h100)
  have hup := F_in_upper_bound hd.1 hd.2.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg d), abs_le]
  constructor <;> linarith

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
