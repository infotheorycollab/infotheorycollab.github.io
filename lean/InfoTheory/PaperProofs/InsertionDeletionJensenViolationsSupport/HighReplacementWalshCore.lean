import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SkellamEntropy

/-!
# High-Replacement Walsh Analysis Core (for Theorem 4(1) & 4(2) Converse)

This module provides the pure analytic and combinatorial core for Appendix C (Proof of Theorem 4):
1. `abs_ent_quad_err`: `|(1 + s) * Real.log (1 + s) - s - s^2 / 2| ≤ (1 / 2) * |s|^3` for all `s ≥ -1`.
2. `keptSubset`, `posOf`, `outPos`, `outSet`, `pHit`, `condDensity`, `degOne`, `degHigh`.
3. Walsh orthogonality, L² / L⁴ / L³ / χ² bounds, and overlap probability bounds
   `Pr(|S(P) ∩ S(P')| ≥ 1) ≤ k^3 / n` and `Pr(|S(P) ∩ S(P')| ≥ 2) ≤ k^6 / (n * (n - 1))`.
4. Exact asymptotic `n * ∑_t (pHit n k t)^2 → (k^2 / 2) * (1 + 1 / (2 * k - 1))` for every `k ≥ 1`.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ### 1. Elementary Log-Quadratic Remainder Bound -/

/-- For all `s ≥ -1`, `|(1 + s) * Real.log (1 + s) - s - s^2 / 2| ≤ (1 / 2) * |s|^3`
(with the convention `0 * Real.log 0 = 0` at `s = -1`). -/
lemma abs_ent_quad_err {s : ℝ} (hs : -1 ≤ s) :
    |(1 + s) * Real.log (1 + s) - s - s ^ 2 / 2| ≤ (1 / 2 : ℝ) * |s| ^ 3 := by
  -- Helper: `g(t) = (1 + t) log(1 + t) - t - t^2 / 2`
  -- Derivative on `(-1, ∞)`: `g'(t) = log(1 + t) - t`, `g''(t) = -t / (1 + t)`.
  have hderiv_g : ∀ t : ℝ, -1 < t →
      HasDerivAt (fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2) (Real.log (1 + t) - t) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun x => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have hc := (Real.hasDerivAt_log (ne_of_gt hpos)).comp t h1
      simpa [Function.comp_def, one_div] using hc
    have h3 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := h1.mul h2
    have h4 : HasDerivAt (fun x => x ^ 2 / 2) (t) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2)
      convert this using 1; ring
    have h5 := (h3.sub (hasDerivAt_id t)).sub h4
    have hne : 1 + t ≠ 0 := ne_of_gt hpos
    have hval : 1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) - 1 - t = Real.log (1 + t) - t := by
      field_simp; ring
    rw [hval] at h5; exact h5
  have hderiv_g' : ∀ t : ℝ, -1 < t →
      HasDerivAt (fun x => Real.log (1 + x) - x) (-t / (1 + t)) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun x => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have hc := (Real.hasDerivAt_log (ne_of_gt hpos)).comp t h1
      simpa [Function.comp_def, one_div] using hc
    have h3 := h2.sub (hasDerivAt_id t)
    have hne : 1 + t ≠ 0 := ne_of_gt hpos
    have hval : 1 / (1 + t) - 1 = -t / (1 + t) := by field_simp; ring
    rw [hval] at h3; exact h3
  -- Note `Real.log (1 + t) - t ≤ 0` for all `t > -1`, with equality at `t = 0`.
  -- So `g` is decreasing on `(-1, ∞)`? Wait: `g'(t) = log(1 + t) - t ≤ 0` for ALL `t > -1`!
  -- Therefore:
  --   for `t ≥ 0`: `g(t) ≤ g(0) = 0`;
  --   for `-1 < t ≤ 0`: `g(t) ≥ g(0) = 0`!
  by_cases hs0 : 0 ≤ s
  · -- Case `s ≥ 0`: `-s^3 / 2 ≤ g(s) ≤ 0`.
    -- `g'(t) = log(1 + t) - t ≤ 0` for `t ≥ 0`, so `g(s) ≤ g(0) = 0`.
    have hupper : (1 + s) * Real.log (1 + s) - s - s ^ 2 / 2 ≤ 0 := by
      have hanti : AntitoneOn (fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2) (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
        · exact ((continuousOn_const.add continuousOn_id).mul
            (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by
              change 1 + x ≠ 0; have : 0 ≤ x := hx; exact ne_of_gt (by linarith))).sub continuousOn_id |>.sub
            ((continuousOn_id.pow 2).div_const 2)
        · intro x hx
          have hx0 : 0 < x := by simpa [interior_Ici] using hx
          exact (hderiv_g x (by linarith)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx0 : 0 < x := by simpa [interior_Ici] using hx
          rw [(hderiv_g x (by linarith)).deriv]
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
          linarith
      have := hanti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hs0 hs0
      simpa using this
    -- Lower bound: `h(x) = g(x) + x^3 / 2` has `h'(x) = log(1 + x) - x + 3/2 x^2 ≥ 0` for `x ≥ 0`
    -- (since `h''(x) = -x/(1+x) + 3x = x(2 + 3x)/(1+x) ≥ 0` and `h'(0) = 0`).
    have hlower : -((1 / 2 : ℝ) * s ^ 3) ≤ (1 + s) * Real.log (1 + s) - s - s ^ 2 / 2 := by
      have hmono' : MonotoneOn (fun x => Real.log (1 + x) - x + 3 / 2 * x ^ 2) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact ((ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by
              change 1 + x ≠ 0; have : 0 ≤ x := hx; exact ne_of_gt (by linarith)).sub continuousOn_id).add
            (continuousOn_const.mul (continuousOn_id.pow 2))
        · intro x hx
          have hx0 : 0 < x := by simpa [interior_Ici] using hx
          have hd : HasDerivAt (fun y => Real.log (1 + y) - y + 3 / 2 * y ^ 2)
              (-x / (1 + x) + 3 * x) x := by
            have h1 := hderiv_g' x (by linarith)
            have h2 : HasDerivAt (fun y => 3 / 2 * y ^ 2) (3 * x) x := by
              convert (hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ) using 1; ring
            exact h1.add h2
          exact hd.differentiableAt.differentiableWithinAt
        · intro x hx
          have hx0 : 0 < x := by simpa [interior_Ici] using hx
          have hd : HasDerivAt (fun y => Real.log (1 + y) - y + 3 / 2 * y ^ 2)
              (-x / (1 + x) + 3 * x) x := by
            have h1 := hderiv_g' x (by linarith)
            have h2 : HasDerivAt (fun y => 3 / 2 * y ^ 2) (3 * x) x := by
              convert (hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ) using 1; ring
            exact h1.add h2
          rw [hd.deriv]
          have h1 : -x / (1 + x) + 3 * x = x * (2 + 3 * x) / (1 + x) := by
            have hne : 1 + x ≠ 0 := by linarith
            field_simp; ring
          rw [h1]; positivity
      have hmono : MonotoneOn (fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2 + x ^ 3 / 2) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact (((continuousOn_const.add continuousOn_id).mul
            (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by
              change 1 + x ≠ 0; have : 0 ≤ x := hx; exact ne_of_gt (by linarith))).sub continuousOn_id |>.sub
            ((continuousOn_id.pow 2).div_const 2)).add ((continuousOn_id.pow 3).div_const 2)
        · intro x hx
          have hx0 : 0 < x := by simpa [interior_Ici] using hx
          have hd : HasDerivAt (fun y => (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2 + y ^ 3 / 2)
              (Real.log (1 + x) - x + 3 / 2 * x ^ 2) x := by
            have h1 := hderiv_g x (by linarith)
            have h2 : HasDerivAt (fun y => y ^ 3 / 2) (3 / 2 * x ^ 2) x := by
              convert (hasDerivAt_pow 3 x).div_const 2 using 1; ring
            exact h1.add h2
          exact hd.differentiableAt.differentiableWithinAt
        · intro x hx
          have hx0 : 0 < x := by simpa [interior_Ici] using hx
          have hd : HasDerivAt (fun y => (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2 + y ^ 3 / 2)
              (Real.log (1 + x) - x + 3 / 2 * x ^ 2) x := by
            have h1 := hderiv_g x (by linarith)
            have h2 : HasDerivAt (fun y => y ^ 3 / 2) (3 / 2 * x ^ 2) x := by
              convert (hasDerivAt_pow 3 x).div_const 2 using 1; ring
            exact h1.add h2
          rw [hd.deriv]
          have := hmono' (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (le_of_lt hx0) (le_of_lt hx0)
          simpa using this
      have := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hs0 hs0
      simp only [add_zero, Real.log_one, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div] at this
      linarith
    rw [abs_of_nonneg hs0, abs_le]
    constructor <;> linarith [pow_nonneg hs0 3]
  · -- Case `-1 ≤ s < 0`: `0 ≤ g(s) ≤ -s^3 / 2 = (1/2) |s|^3`.
    push_neg at hs0
    rcases eq_or_lt_of_le hs with rfl | hs_gt
    · norm_num
    · -- Lower bound: `g(s) ≥ 0` since `g'(t) = log(1 + t) - t ≤ 0` on `[s, 0]`.
      have hlower : 0 ≤ (1 + s) * Real.log (1 + s) - s - s ^ 2 / 2 := by
        have hanti : AntitoneOn (fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2) (Set.Icc s 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc s 0) ?_ ?_ ?_
          · exact ((continuousOn_const.add continuousOn_id).mul
              (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by
                change 1 + x ≠ 0; exact ne_of_gt (by linarith [hx.1]))).sub continuousOn_id |>.sub ((continuousOn_id.pow 2).div_const 2)
          · intro x hx
            rw [interior_Icc] at hx
            exact (hderiv_g x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            rw [(hderiv_g x (by linarith [hx.1])).deriv]
            have := Real.log_le_sub_one_of_pos (by linarith [hx.1] : 0 < 1 + x)
            linarith
        have := hanti (Set.left_mem_Icc.mpr (le_of_lt hs0)) (Set.right_mem_Icc.mpr (le_of_lt hs0)) (le_of_lt hs0)
        simpa using this
      -- Upper bound: `h(x) = -x^3 / 2 - g(x) ≥ 0` on `(-1, 0]`.
      -- Split at `-2/3`: on `[-2/3, 0]`, `h''(x) = x(-2 - 3x)/(1+x) ≥ 0`, `h'(0) = 0`, `h(0) = 0`, so `h ≥ 0`.
      -- On `(-1, -2/3]`, `h''(x) ≤ 0`, so `h` is concave on `[-1, -2/3]` with `h(-1) = 0` and `h(-2/3) ≥ 0`!
      have hderiv_h : ∀ t : ℝ, -1 < t →
          HasDerivAt (fun x => -x ^ 3 / 2 - ((1 + x) * Real.log (1 + x) - x - x ^ 2 / 2))
            (-3 / 2 * t ^ 2 - Real.log (1 + t) + t) t := by
        intro t ht
        have h1 : HasDerivAt (fun x => -x ^ 3 / 2) (-3 / 2 * t ^ 2) t := by
          convert ((hasDerivAt_pow 3 t).neg).div_const 2 using 1; ring
        have h2 := hderiv_g t ht
        convert h1.sub h2 using 1; ring
      have hderiv_h' : ∀ t : ℝ, -1 < t →
          HasDerivAt (fun x => -3 / 2 * x ^ 2 - Real.log (1 + x) + x)
            (t * (-2 - 3 * t) / (1 + t)) t := by
        intro t ht
        have h1 : HasDerivAt (fun x => -3 / 2 * x ^ 2) (-3 * t) t := by
          convert (hasDerivAt_pow 2 t).const_mul (-3 / 2 : ℝ) using 1; ring
        have h2 := hderiv_g' t ht
        have h3 := h1.sub h2
        have hfun : ((fun x : ℝ => -3 / 2 * x ^ 2) - fun x : ℝ => Real.log (1 + x) - x) =
            (fun x : ℝ => -3 / 2 * x ^ 2 - Real.log (1 + x) + x) := by ext x; simp [Pi.sub_apply]; ring
        rw [hfun] at h3
        convert h3 using 1
        have hne : 1 + t ≠ 0 := by linarith
        field_simp; ring
      -- Step A: `h(x) ≥ 0` on `[-2/3, 0]`
      have h_right : ∀ x ∈ Set.Icc (-(2 / 3 : ℝ)) 0,
          0 ≤ -x ^ 3 / 2 - ((1 + x) * Real.log (1 + x) - x - x ^ 2 / 2) := by
        have hmono' : MonotoneOn (fun x => -3 / 2 * x ^ 2 - Real.log (1 + x) + x) (Set.Icc (-(2 / 3 : ℝ)) 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
          · exact ((continuousOn_const.mul (continuousOn_id.pow 2)).sub
              (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by
                change 1 + x ≠ 0; exact ne_of_gt (by linarith [hx.1]))).add continuousOn_id
          · intro x hx; rw [interior_Icc] at hx
            exact (hderiv_h' x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Icc] at hx
            rw [(hderiv_h' x (by linarith [hx.1])).deriv]
            have hnum : 0 ≤ x * (-2 - 3 * x) := by nlinarith [hx.1, hx.2]
            exact div_nonneg hnum (by linarith [hx.1])
        have hanti : AntitoneOn (fun x => -x ^ 3 / 2 - ((1 + x) * Real.log (1 + x) - x - x ^ 2 / 2))
            (Set.Icc (-(2 / 3 : ℝ)) 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
          · exact ((continuousOn_id.pow 3).neg.div_const 2).sub
              (((continuousOn_const.add continuousOn_id).mul
                (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by
                  change 1 + x ≠ 0; exact ne_of_gt (by linarith [hx.1]))).sub continuousOn_id |>.sub ((continuousOn_id.pow 2).div_const 2))
          · intro x hx; rw [interior_Icc] at hx
            exact (hderiv_h x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
          · intro x hx; rw [interior_Icc] at hx
            rw [(hderiv_h x (by linarith [hx.1])).deriv]
            have := hmono' ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (Set.right_mem_Icc.mpr (by norm_num)) (le_of_lt hx.2)
            simpa using this
        intro x hx
        have := hanti hx (Set.right_mem_Icc.mpr (by norm_num)) hx.2
        simpa using this
      -- Step B: `h(s) ≥ 0` on `(-1, -2/3]` by concavity of `h` on `[-1, -2/3]`
      have hupper : (1 + s) * Real.log (1 + s) - s - s ^ 2 / 2 ≤ -s ^ 3 / 2 := by
        by_cases hs_ge : -(2 / 3 : ℝ) ≤ s
        · linarith [h_right s ⟨hs_ge, le_of_lt hs0⟩]
        · push_neg at hs_ge
          -- `h` is concave on `[-1, -2/3]` (continuous on `[-1, -2/3]`, `h'` antitone on `(-1, -2/3]`).
          -- Equivalently, `h(x) / (x + 1)`? Even simpler: `ConcaveOn ℝ (Set.Icc (-1) (-2/3)) h`!
          -- Wait: `h` is continuous at `-1` because `(1 + x) * Real.log (1 + x) → 0` as `x → -1⁺`.
          -- Let's use `Real.continuous_mul_log`!
          let hf : ℝ → ℝ := fun x => -x ^ 3 / 2 - ((1 + x) * Real.log (1 + x) - x - x ^ 2 / 2)
          have hcont_hf : ContinuousOn hf (Set.Icc (-1 : ℝ) (-(2 / 3 : ℝ))) := by
            have hmul_log : Continuous (fun x : ℝ => (1 + x) * Real.log (1 + x)) :=
              Real.continuous_mul_log.comp (continuous_const.add continuous_id)
            exact ((((continuous_id.pow 3).neg.div_const 2).sub
              ((hmul_log.sub continuous_id).sub ((continuous_id.pow 2).div_const 2))).continuousOn)
          have hconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) (-(2 / 3 : ℝ))) hf := by
            refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) hcont_hf ?_ ?_ ?_
            · intro x hx; rw [interior_Icc] at hx
              exact (hderiv_h x hx.1).differentiableAt.differentiableWithinAt
            · intro x hx; rw [interior_Icc] at hx
              have hd_eq : deriv hf =ᶠ[nhds x] (fun y => -3 / 2 * y ^ 2 - Real.log (1 + y) + y) := by
                filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
                exact (hderiv_h y hy.1).deriv
              exact ((hderiv_h' x hx.1).congr_of_eventuallyEq hd_eq).differentiableAt.differentiableWithinAt
            · intro x hx; rw [interior_Icc] at hx
              have hd_eq : deriv hf =ᶠ[nhds x] (fun y => -3 / 2 * y ^ 2 - Real.log (1 + y) + y) := by
                filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
                exact (hderiv_h y hy.1).deriv
              have hd2 : HasDerivAt (deriv hf) (x * (-2 - 3 * x) / (1 + x)) x :=
                (hderiv_h' x hx.1).congr_of_eventuallyEq hd_eq
              rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
              have hnum : x * (-2 - 3 * x) ≤ 0 := by nlinarith [hx.1, hx.2]
              exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith [hx.1])
          -- Express `s = a * (-1) + b * (-2/3)` with `a, b ≥ 0, a + b = 1`
          set b : ℝ := 3 * (s + 1)
          set a : ℝ := 1 - b
          have hb_nn : 0 ≤ b := by dsimp only [b]; linarith
          have ha_nn : 0 ≤ a := by dsimp only [a, b]; linarith
          have hab : a + b = 1 := by dsimp only [a]; ring
          have hs_eq : a * (-1 : ℝ) + b * (-(2 / 3 : ℝ)) = s := by dsimp only [a, b]; ring
          have hconc_app := hconc.2 (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
            ha_nn hb_nn hab
          simp only [smul_eq_mul, hs_eq] at hconc_app
          have hf_m1 : hf (-1) = 0 := by dsimp only [hf]; norm_num
          have hf_m23 : 0 ≤ hf (-(2 / 3 : ℝ)) := h_right (-(2 / 3 : ℝ)) ⟨le_rfl, by norm_num⟩
          have h0 : 0 ≤ hf s := by nlinarith [hconc_app, hf_m1, hf_m23, hb_nn]
          dsimp only [hf] at h0; linarith
      rw [abs_of_neg hs0, abs_le]
      have hneg_pow : (-s) ^ 3 = -(s ^ 3) := by ring
      rw [hneg_pow]
      constructor <;> linarith [pow_nonneg (show 0 ≤ -s by linarith) 3]

/-! ### 2. Kept-Bit Subsets, Output Positions, and Walsh Decomposition -/

/-- Sign representation of a bit: `true ↦ +1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by cases b <;> norm_num [boolSign]

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> norm_num [boolSign]

lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> norm_num [boolSign]

lemma sum_boolSign : ∑ b : Bool, boolSign b = 0 := by simp [boolSign]

/-- The finite type of `k`-element subsets of `Fin n`. -/
abbrev KeptSubset (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

lemma card_keptSubset (n k : ℕ) : Fintype.card (KeptSubset n k) = Nat.choose n k := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The `j`-th smallest kept input index in `P : KeptSubset n k`. -/
noncomputable def posOf {n k : ℕ} (P : KeptSubset n k) (j : Fin k) : Fin n :=
  P.1.orderEmbOfFin P.2 j

lemma posOf_strictMono {n k : ℕ} (P : KeptSubset n k) : StrictMono (posOf P) :=
  (P.1.orderEmbOfFin P.2).strictMono

lemma posOf_mem {n k : ℕ} (P : KeptSubset n k) (j : Fin k) : posOf P j ∈ P.1 :=
  Finset.orderEmbOfFin_mem P.1 P.2 j

lemma posOf_ge_rank {n k : ℕ} (P : KeptSubset n k) (j : Fin k) : j.1 ≤ (posOf P j).1 := by
  induction hj : j.1 generalizing j with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm : m < k := by omega
    have hlt := posOf_strictMono P (show (⟨m, hm⟩ : Fin k) < j by exact Fin.mk_lt_mk.mpr (by omega))
    have hge := ih ⟨m, hm⟩ rfl
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hge hlt)

lemma posOf_le_sub_rank {n k : ℕ} (P : KeptSubset n k) (j : Fin k) :
    (posOf P j).1 + (k - 1 - j.1) < n := by
  -- Induction downward on `k - 1 - j.1`
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = k - 1 - j.1 := ⟨_, rfl⟩
  induction d generalizing j with
  | zero =>
    have hlt := (posOf P j).2
    omega
  | succ d ih =>
    have hjlt := j.isLt
    have hj1 : j.1 + 1 < k := by omega
    have hlt : (posOf P j).1 < (posOf P ⟨j.1 + 1, hj1⟩).1 :=
      posOf_strictMono P (show j < ⟨j.1 + 1, hj1⟩ by exact Fin.mk_lt_mk.mpr (by omega))
    have hrec := ih ⟨j.1 + 1, hj1⟩ (by dsimp; omega)
    dsimp only at hrec; omega

/-- The 0-based output position `2 * P_j - j` where the `j`-th kept bit lands in `{0, ..., 2n - k - 1}`. -/
noncomputable def outPos {n k : ℕ} (P : KeptSubset n k) (j : Fin k) : Fin (2 * n - k) :=
  ⟨2 * (posOf P j).1 - j.1, by
    have h1 := posOf_ge_rank P j
    have h2 := posOf_le_sub_rank P j
    have hj := j.isLt
    omega⟩

lemma outPos_strictMono {n k : ℕ} (P : KeptSubset n k) : StrictMono (outPos P) := by
  intro j1 j2 hlt
  have h1 := posOf_strictMono P hlt
  have hg1 := posOf_ge_rank P j1
  have hg2 := posOf_ge_rank P j2
  change 2 * (posOf P j1).1 - j1.1 < 2 * (posOf P j2).1 - j2.1
  have hpos_diff : (posOf P j1).1 + (j2.1 - j1.1) ≤ (posOf P j2).1 := by
    -- StrictMono on `Fin` implies `posOf P j2 - posOf P j1 ≥ j2 - j1`
    have : ∀ (a b : Fin k), a ≤ b → (posOf P a).1 + (b.1 - a.1) ≤ (posOf P b).1 := by
      intro a b hab
      obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + d := ⟨b.1 - a.1, by omega⟩
      induction d generalizing b with
      | zero =>
        have : a = b := Fin.ext (by omega)
        subst this; simp
      | succ d ih =>
        have hprev : a.1 + d < k := by omega
        have h1' := ih ⟨a.1 + d, hprev⟩ (Fin.mk_le_mk.mpr (by omega)) rfl
        have hlt' := posOf_strictMono P (show (⟨a.1 + d, hprev⟩ : Fin k) < b by exact Fin.mk_lt_mk.mpr (by omega))
        dsimp at h1'; omega
    exact this j1 j2 (le_of_lt hlt)
  omega

/-- The set of `k` output positions occupied by the kept bits of `P`. -/
noncomputable def outSet {n k : ℕ} (P : KeptSubset n k) : Finset (Fin (2 * n - k)) :=
  Finset.univ.image (outPos P)

lemma outSet_card {n k : ℕ} (P : KeptSubset n k) : (outSet P).card = k := by
  unfold outSet
  rw [Finset.card_image_of_injective _ (outPos_strictMono P).injective, Finset.card_univ, Fintype.card_fin]

/-- Marginal hit probability `p_t = Pr_P(t ∈ outSet P)`. -/
noncomputable def pHit (n k : ℕ) (t : Fin (2 * n - k)) : ℝ :=
  ((Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card : ℝ) / (Nat.choose n k : ℝ)

lemma pHit_nonneg (n k : ℕ) (t : Fin (2 * n - k)) : 0 ≤ pHit n k t := by
  unfold pHit; positivity

lemma sum_pHit (n k : ℕ) (hk : k ≤ n) : ∑ t : Fin (2 * n - k), pHit n k t = (k : ℝ) := by
  unfold pHit
  rw [← Finset.sum_div]
  have hsum : ∑ t : Fin (2 * n - k), ((Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card : ℝ) =
      (Nat.choose n k : ℝ) * (k : ℝ) := by
    have hnat : ∑ t : Fin (2 * n - k), (Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card =
        Nat.choose n k * k := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ P : KeptSubset n k,
          (∑ t : Fin (2 * n - k), if t ∈ outSet P then 1 else 0) = k := by
        intro P
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have : Finset.univ.filter (fun t : Fin (2 * n - k) => t ∈ outSet P) = outSet P := by
          ext t; simp
        rw [this, outSet_card]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_keptSubset, smul_eq_mul]
    exact_mod_cast hnat
  rw [hsum]
  have hpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  field_simp

/-- Number of `k`-subsets of `Fin n` containing a fixed element `s` is `C(n - 1, k - 1)`. -/
lemma card_keptSubset_mem (n k : ℕ) (hk : 1 ≤ k) (s : Fin n) :
    (Finset.univ.filter (fun P : KeptSubset n k => s ∈ P.1)).card = Nat.choose (n - 1) (k - 1) := by
  -- Bijection with `(k - 1)`-subsets of `Finset.univ.erase s`
  let f : KeptSubset n k → Finset (Fin n) := fun P => P.1.erase s
  have hcard_erase : (Finset.univ.erase s : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
  rw [← hcard_erase, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun P _ => P.1.erase s) ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase s (Finset.subset_univ _), ?_⟩
    rw [Finset.card_erase_of_mem hP.2, P.2]
  · intro P1 h1 P2 h2 heq
    rw [Finset.mem_filter] at h1 h2
    apply Subtype.ext
    rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, heq]
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hsT : s ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
    refine ⟨⟨insert s T, by rw [Finset.card_insert_of_notMem hsT, hT.2]; omega⟩, ?_, ?_⟩
    · simp
    · simp [Finset.erase_insert hsT]

/-- Number of `k`-subsets of `Fin n` containing two distinct elements `s₁ ≠ s₂` is `C(n - 2, k - 2)`. -/
lemma card_keptSubset_mem_two (n k : ℕ) (hk : 2 ≤ k) {s1 s2 : Fin n} (hne : s1 ≠ s2) :
    (Finset.univ.filter (fun P : KeptSubset n k => s1 ∈ P.1 ∧ s2 ∈ P.1)).card =
      Nat.choose (n - 2) (k - 2) := by
  let U : Finset (Fin n) := (Finset.univ.erase s1).erase s2
  have hU_card : U.card = n - 2 := by
    dsimp only [U]
    have hs2 : s2 ∈ Finset.univ.erase s1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s2⟩
    rw [Finset.card_erase_of_mem hs2, Finset.card_erase_of_mem (Finset.mem_univ s1),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hU_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun P _ => (P.1.erase s1).erase s2) ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase s2 (Finset.erase_subset_erase s1 (Finset.subset_univ _)), ?_⟩
    have hs2 : s2 ∈ P.1.erase s1 := Finset.mem_erase.mpr ⟨hne.symm, hP.2.2⟩
    rw [Finset.card_erase_of_mem hs2, Finset.card_erase_of_mem hP.2.1, P.2]
    omega
  · intro P1 h1 P2 h2 heq
    rw [Finset.mem_filter] at h1 h2
    apply Subtype.ext
    have hs2_1 : s2 ∈ P1.1.erase s1 := Finset.mem_erase.mpr ⟨hne.symm, h1.2.2⟩
    have hs2_2 : s2 ∈ P2.1.erase s1 := Finset.mem_erase.mpr ⟨hne.symm, h2.2.2⟩
    have h1' := congrArg (insert s2) heq
    rw [Finset.insert_erase hs2_1, Finset.insert_erase hs2_2] at h1'
    have h2' := congrArg (insert s1) h1'
    rwa [Finset.insert_erase h1.2.1, Finset.insert_erase h2.2.1] at h2'
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hs2T : s2 ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
    have hs1T : s1 ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
    have hs1_ins : s1 ∉ insert s2 T := by simp [hne, hs1T]
    refine ⟨⟨insert s1 (insert s2 T), by
        rw [Finset.card_insert_of_notMem hs1_ins, Finset.card_insert_of_notMem hs2T, hT.2]; omega⟩,
      ?_, ?_⟩
    · simp
    · simp [Finset.erase_insert hs1_ins, Finset.erase_insert hs2T]

/-- Uniform bound on marginal hit probability: `pHit n k t ≤ k^2 / n` for `1 ≤ k ≤ n`. -/
lemma pHit_le (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (t : Fin (2 * n - k)) :
    pHit n k t ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
  unfold pHit
  have hsub : Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P) ⊆
      Finset.univ.biUnion (fun j : Fin k =>
        if hs : (t.1 + j.1) / 2 < n
        then Finset.univ.filter (fun P : KeptSubset n k => ⟨(t.1 + j.1) / 2, hs⟩ ∈ P.1)
        else ∅) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    unfold outSet at hP
    rw [Finset.mem_image] at hP
    rcases hP.2 with ⟨j, _, hj⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    have hval : 2 * (posOf P j).1 - j.1 = t.1 := congrArg Fin.val hj
    have hge := posOf_ge_rank P j
    have hs_eq : (t.1 + j.1) / 2 = (posOf P j).1 := by omega
    have hs_lt : (t.1 + j.1) / 2 < n := hs_eq ▸ (posOf P j).2
    rw [dif_pos hs_lt, Finset.mem_filter]
    refine ⟨Finset.mem_univ P, ?_⟩
    have hfin : (⟨(t.1 + j.1) / 2, hs_lt⟩ : Fin n) = posOf P j := Fin.ext hs_eq
    rw [hfin]; exact posOf_mem P j
  have hcard : (Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card ≤
      k * Nat.choose (n - 1) (k - 1) := by
    calc (Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card
        ≤ (Finset.univ.biUnion fun j : Fin k =>
            if hs : (t.1 + j.1) / 2 < n
            then Finset.univ.filter (fun P : KeptSubset n k => ⟨(t.1 + j.1) / 2, hs⟩ ∈ P.1)
            else ∅).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin k, (if hs : (t.1 + j.1) / 2 < n
            then Finset.univ.filter (fun P : KeptSubset n k => ⟨(t.1 + j.1) / 2, hs⟩ ∈ P.1)
            else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin k, Nat.choose (n - 1) (k - 1) := Finset.sum_le_sum fun j _ => by
            split_ifs with hs
            · exact le_of_eq (card_keptSubset_mem n k hk1 ⟨(t.1 + j.1) / 2, hs⟩)
            · simp
      _ = k * Nat.choose (n - 1) (k - 1) := by simp
  have hchoose_id : (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose n k : ℝ) := by
    have h1 : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
      cases n with
      | zero => omega
      | succ n' =>
        cases k with
        | zero => omega
        | succ k' =>
          simpa [mul_comm] using Nat.add_one_mul_choose_eq n' k'
    exact_mod_cast h1
  have hpos_c : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hpos_n : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_div_iff₀ hpos_c hpos_n]
  have hcast : ((Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card : ℝ) ≤
      (k : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt hpos_n)
  have hEq : (k : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) * (n : ℝ) = (k : ℝ) ^ 2 * (Nat.choose n k : ℝ) := by
    calc (k : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) * (n : ℝ)
        = (k : ℝ) * ((n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ)) := by ring
      _ = (k : ℝ) * ((k : ℝ) * (Nat.choose n k : ℝ)) := by rw [hchoose_id]
      _ = (k : ℝ) ^ 2 * (Nat.choose n k : ℝ) := by ring
  linarith only [hmul, hEq]

/-- Overlap probability `Pr_{P, P'}(|outSet P ∩ outSet P'| ≥ 1) ≤ k^3 / n`. -/
lemma overlap_ge_one_le (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
        1 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) /
      ((Nat.choose n k : ℝ) ^ 2) ≤ (k : ℝ) ^ 3 / (n : ℝ) := by
  have hpos_c : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  -- For each `P`, the number of `P'` hitting `outSet P` is `≤ ∑_{t ∈ outSet P} #{P' : t ∈ outSet P'}`
  have hcard : (Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
      1 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card ≤
      ∑ P : KeptSubset n k, ∑ t ∈ outSet P,
        (Finset.univ.filter (fun P' : KeptSubset n k => t ∈ outSet P')).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun P _ => ?_
    calc (∑ P' : KeptSubset n k, if 1 ≤ (outSet P ∩ outSet P').card then 1 else 0)
        ≤ ∑ P' : KeptSubset n k, ∑ t ∈ outSet P, if t ∈ outSet P' then 1 else 0 := by
          refine Finset.sum_le_sum fun P' _ => ?_
          split_ifs with h
          · obtain ⟨t, ht⟩ := Finset.card_pos.mp h
            rw [Finset.mem_inter] at ht
            exact le_trans (by simp [ht.2]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht.1)
          · exact Nat.zero_le _
      _ = ∑ t ∈ outSet P, (Finset.univ.filter (fun P' : KeptSubset n k => t ∈ outSet P')).card := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_filter]
  have hcast : ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
      1 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) / ((Nat.choose n k : ℝ) ^ 2) ≤
      (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k, ∑ t ∈ outSet P, pHit n k t := by
    have h1 : ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
        1 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) ≤
        ∑ P : KeptSubset n k, ∑ t ∈ outSet P,
          ((Finset.univ.filter (fun P' : KeptSubset n k => t ∈ outSet P')).card : ℝ) := by
      exact_mod_cast hcard
    unfold pHit
    calc ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
            1 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) / ((Nat.choose n k : ℝ) ^ 2)
        ≤ (∑ P : KeptSubset n k, ∑ t ∈ outSet P,
            ((Finset.univ.filter (fun P' : KeptSubset n k => t ∈ outSet P')).card : ℝ)) / ((Nat.choose n k : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k, ∑ t ∈ outSet P,
            ((Finset.univ.filter (fun P' : KeptSubset n k => t ∈ outSet P')).card : ℝ) / (Nat.choose n k : ℝ) := by
          simp_rw [← Finset.sum_div]; field_simp
  refine le_trans hcast ?_
  have hsum_le : ∑ P : KeptSubset n k, ∑ t ∈ outSet P, pHit n k t ≤
      (Nat.choose n k : ℝ) * ((k : ℝ) * ((k : ℝ) ^ 2 / (n : ℝ))) := by
    calc ∑ P : KeptSubset n k, ∑ t ∈ outSet P, pHit n k t
        ≤ ∑ P : KeptSubset n k, ∑ _t ∈ outSet P, ((k : ℝ) ^ 2 / (n : ℝ)) :=
          Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun t _ => pHit_le n k hk1 hkn t
      _ = ∑ _P : KeptSubset n k, ((k : ℝ) * ((k : ℝ) ^ 2 / (n : ℝ))) :=
          Finset.sum_congr rfl fun P _ => by rw [Finset.sum_const, outSet_card, nsmul_eq_mul]
      _ = (Nat.choose n k : ℝ) * ((k : ℝ) * ((k : ℝ) ^ 2 / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, card_keptSubset, nsmul_eq_mul]
  calc (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k, ∑ t ∈ outSet P, pHit n k t
      ≤ (1 / (Nat.choose n k : ℝ)) * ((Nat.choose n k : ℝ) * ((k : ℝ) * ((k : ℝ) ^ 2 / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (k : ℝ) ^ 3 / (n : ℝ) := by field_simp

/-- Overlap probability `Pr_{P, P'}(|outSet P ∩ outSet P'| ≥ 2) ≤ k^6 / (n * (n - 1))` for `2 ≤ k ≤ n`. -/
lemma overlap_ge_two_le (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
        2 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) /
      ((Nat.choose n k : ℝ) ^ 2) ≤ (k : ℝ) ^ 6 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
  have hpos_c : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hn2 : 2 ≤ n := le_trans hk2 hkn
  -- For fixed `P`, if `|outSet P ∩ outSet P'| ≥ 2`, there exist distinct `j1 ≠ j2` in `Fin k`
  -- (determining distinct `t1 = outPos P j1 ≠ t2 = outPos P j2`) and distinct `j1' ≠ j2'` in `Fin k`
  -- with `outPos P' j1' = t1` and `outPos P' j2' = t2`.
  -- Note `outPos P' j1' = t1` and `outPos P' j2' = t2` forces `posOf P' j1' ≠ posOf P' j2'`
  -- (since `j1' ≠ j2'` and `posOf P'` is strictly monotone!), and both lie in `P'.1`,
  -- so there are at most `C(n - 2, k - 2)` such `P'` for each `(j1, j2, j1', j2')`!
  have hcard_P : ∀ P : KeptSubset n k,
      (Finset.univ.filter (fun P' : KeptSubset n k => 2 ≤ (outSet P ∩ outSet P').card)).card ≤
      k ^ 4 * Nat.choose (n - 2) (k - 2) := by
    intro P
    let f_set : (Fin k × Fin k) × (Fin k × Fin k) → Finset (KeptSubset n k) := fun q =>
      if h : q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
          ((outPos P q.1.1).1 + q.2.1.1) / 2 < n ∧
          ((outPos P q.1.2).1 + q.2.2.1) / 2 < n ∧
          ((outPos P q.1.1).1 + q.2.1.1) / 2 ≠ ((outPos P q.1.2).1 + q.2.2.1) / 2
      then Finset.univ.filter (fun P' : KeptSubset n k =>
        ⟨((outPos P q.1.1).1 + q.2.1.1) / 2, h.2.2.1⟩ ∈ P'.1 ∧
        ⟨((outPos P q.1.2).1 + q.2.2.1) / 2, h.2.2.2.1⟩ ∈ P'.1)
      else ∅
    have hsub : Finset.univ.filter (fun P' : KeptSubset n k => 2 ≤ (outSet P ∩ outSet P').card) ⊆
        Finset.univ.biUnion f_set := by
      intro P' hP'
      rw [Finset.mem_filter] at hP'
      obtain ⟨t1, ht1, t2, ht2, htne⟩ := Finset.one_lt_card.mp (by omega : 1 < (outSet P ∩ outSet P').card)
      rw [Finset.mem_inter] at ht1 ht2
      obtain ⟨j1, _, hj1⟩ := Finset.mem_image.mp ht1.1
      obtain ⟨j2, _, hj2⟩ := Finset.mem_image.mp ht2.1
      obtain ⟨j1', _, hj1'⟩ := Finset.mem_image.mp ht1.2
      obtain ⟨j2', _, hj2'⟩ := Finset.mem_image.mp ht2.2
      have hjne : j1 ≠ j2 := fun h => htne (by rw [← hj1, ← hj2, h])
      have hjne' : j1' ≠ j2' := fun h => htne (by rw [← hj1', ← hj2', h])
      have hs1_eq : ((outPos P j1).1 + j1'.1) / 2 = (posOf P' j1').1 := by
        have hv : (outPos P j1).1 = (outPos P' j1').1 := congrArg Fin.val (hj1.trans hj1'.symm)
        have hdef : (outPos P' j1').1 = 2 * (posOf P' j1').1 - j1'.1 := rfl
        have hg := posOf_ge_rank P' j1'
        omega
      have hs2_eq : ((outPos P j2).1 + j2'.1) / 2 = (posOf P' j2').1 := by
        have hv : (outPos P j2).1 = (outPos P' j2').1 := congrArg Fin.val (hj2.trans hj2'.symm)
        have hdef : (outPos P' j2').1 = 2 * (posOf P' j2').1 - j2'.1 := rfl
        have hg := posOf_ge_rank P' j2'
        omega
      have hs1_lt : ((outPos P j1).1 + j1'.1) / 2 < n := hs1_eq ▸ (posOf P' j1').2
      have hs2_lt : ((outPos P j2).1 + j2'.1) / 2 < n := hs2_eq ▸ (posOf P' j2').2
      have hsne : ((outPos P j1).1 + j1'.1) / 2 ≠ ((outPos P j2).1 + j2'.1) / 2 := by
        rw [hs1_eq, hs2_eq]
        intro h; exact hjne' ((posOf_strictMono P').injective (Fin.ext h))
      rw [Finset.mem_biUnion]
      refine ⟨((j1, j2), (j1', j2')), Finset.mem_univ _, ?_⟩
      dsimp only [f_set]
      rw [dif_pos ⟨hjne, hjne', hs1_lt, hs2_lt, hsne⟩, Finset.mem_filter]
      refine ⟨Finset.mem_univ P', ?_, ?_⟩
      · have : (⟨((outPos P j1).1 + j1'.1) / 2, hs1_lt⟩ : Fin n) = posOf P' j1' := Fin.ext hs1_eq
        rw [this]; exact posOf_mem P' j1'
      · have : (⟨((outPos P j2).1 + j2'.1) / 2, hs2_lt⟩ : Fin n) = posOf P' j2' := Fin.ext hs2_eq
        rw [this]; exact posOf_mem P' j2'
    calc (Finset.univ.filter (fun P' : KeptSubset n k => 2 ≤ (outSet P ∩ outSet P').card)).card
        ≤ (Finset.univ.biUnion f_set).card := Finset.card_le_card hsub
      _ ≤ ∑ q : (Fin k × Fin k) × (Fin k × Fin k), (f_set q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q : (Fin k × Fin k) × (Fin k × Fin k), Nat.choose (n - 2) (k - 2) := by
          refine Finset.sum_le_sum fun q _ => ?_
          dsimp only [f_set]
          split_ifs with h
          · exact le_of_eq (card_keptSubset_mem_two n k hk2 (fun heq => h.2.2.2.2 (congrArg Fin.val heq)))
          · simp
      _ = k ^ 4 * Nat.choose (n - 2) (k - 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, smul_eq_mul]; ring
  have hcard_tot : (Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
      2 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card ≤
      Nat.choose n k * (k ^ 4 * Nat.choose (n - 2) (k - 2)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    calc (∑ P : KeptSubset n k, ∑ P' : KeptSubset n k, if 2 ≤ (outSet P ∩ outSet P').card then (1 : ℕ) else 0)
        = ∑ P : KeptSubset n k, (Finset.univ.filter (fun P' : KeptSubset n k =>
            2 ≤ (outSet P ∩ outSet P').card)).card :=
          Finset.sum_congr rfl fun P _ => by rw [Finset.card_filter]
      _ ≤ ∑ _P : KeptSubset n k, (k ^ 4 * Nat.choose (n - 2) (k - 2)) :=
          Finset.sum_le_sum fun P _ => hcard_P P
      _ = Nat.choose n k * (k ^ 4 * Nat.choose (n - 2) (k - 2)) := by
          rw [Finset.sum_const, Finset.card_univ, card_keptSubset, smul_eq_mul]
  -- `n * (n - 1) * C(n - 2, k - 2) = k * (k - 1) * C(n, k) ≤ k^2 * C(n, k)`
  have hchoose2 : n * (n - 1) * Nat.choose (n - 2) (k - 2) = k * (k - 1) * Nat.choose n k := by
    have h1 : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
      cases n with
      | zero => omega
      | succ n' =>
        cases k with
        | zero => omega
        | succ k' =>
          simpa [mul_comm] using Nat.add_one_mul_choose_eq n' k'
    have h2 : (n - 1) * Nat.choose (n - 2) (k - 2) = (k - 1) * Nat.choose (n - 1) (k - 1) := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      simpa [mul_comm] using Nat.add_one_mul_choose_eq n' k'
    calc n * (n - 1) * Nat.choose (n - 2) (k - 2)
        = n * ((n - 1) * Nat.choose (n - 2) (k - 2)) := by ring
      _ = n * ((k - 1) * Nat.choose (n - 1) (k - 1)) := by rw [h2]
      _ = (k - 1) * (n * Nat.choose (n - 1) (k - 1)) := by ring
      _ = (k - 1) * (k * Nat.choose n k) := by rw [h1]
      _ = k * (k - 1) * Nat.choose n k := by ring
  have hpos_n : (0 : ℝ) < (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  rw [div_le_div_iff₀ (sq_pos_of_pos hpos_c) hpos_n]
  have h1 : ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
      2 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) ≤
      (Nat.choose n k : ℝ) * ((k : ℝ) ^ 4 * (Nat.choose (n - 2) (k - 2) : ℝ)) := by
    exact_mod_cast hcard_tot
  have h2 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (k - 2) : ℝ) ≤
      (k : ℝ) ^ 2 * (Nat.choose n k : ℝ) := by
    have hle : k * (k - 1) * Nat.choose n k ≤ k ^ 2 * Nat.choose n k :=
      Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul_left k (Nat.sub_le k 1))
    have h3 : n * (n - 1) * Nat.choose (n - 2) (k - 2) ≤ k ^ 2 * Nat.choose n k :=
      hchoose2 ▸ hle
    exact_mod_cast h3
  calc ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
          2 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
      ≤ (Nat.choose n k : ℝ) * ((k : ℝ) ^ 4 * (Nat.choose (n - 2) (k - 2) : ℝ)) *
          ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hpos_n)
    _ = (Nat.choose n k : ℝ) * (k : ℝ) ^ 4 *
          ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (k - 2) : ℝ)) := by ring
    _ ≤ (Nat.choose n k : ℝ) * (k : ℝ) ^ 4 * ((k : ℝ) ^ 2 * (Nat.choose n k : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (k : ℝ) ^ 6 * (Nat.choose n k : ℝ) ^ 2 := by ring

/-! ### 3. Walsh Orthogonality and Moment Bounds -/

/-- Uniform expectation of a product of distinct sign bits is `0` when `A ≠ ∅` and `1` when `A = ∅`. -/
lemma uniform_expectation_prod_boolSign {m : ℕ} (A : Finset (Fin m)) :
    (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → Bool, ∏ t ∈ A, boolSign (y t) =
      if A = ∅ then 1 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
    push_cast; field_simp
  · rw [if_neg hA]
    obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    -- Involution flipping `y t0` negates the product!
    let flip : (Fin m → Bool) → (Fin m → Bool) := fun y => Function.update y t0 (!(y t0))
    have hflip_inv : Function.Involutive flip := by
      intro y; ext t; dsimp only [flip]
      by_cases h : t = t0
      · subst h; simp
      · simp [h]
    have hflip_neg : ∀ y : Fin m → Bool,
        ∏ t ∈ A, boolSign (flip y t) = -(∏ t ∈ A, boolSign (y t)) := by
      intro y
      rw [← Finset.mul_prod_erase _ _ ht0, ← Finset.mul_prod_erase _ _ ht0]
      have hrest : ∏ t ∈ A.erase t0, boolSign (flip y t) = ∏ t ∈ A.erase t0, boolSign (y t) :=
        Finset.prod_congr rfl fun t ht => by
          dsimp only [flip]; rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
      have h0 : boolSign (flip y t0) = -boolSign (y t0) := by
        dsimp only [flip]; rw [Function.update_self]; cases y t0 <;> norm_num [boolSign]
      rw [hrest, h0]; ring
    have hsum_eq : ∑ y : Fin m → Bool, ∏ t ∈ A, boolSign (y t) =
        -(∑ y : Fin m → Bool, ∏ t ∈ A, boolSign (y t)) := by
      have hbij := Fintype.sum_equiv (Equiv.ofBijective flip hflip_inv.bijective)
        (fun y => ∏ t ∈ A, boolSign (flip y t)) (fun y => ∏ t ∈ A, boolSign (y t)) (fun _ => rfl)
      simp_rw [hflip_neg, Finset.sum_neg_distrib] at hbij
      exact hbij.symm
    have hsum0 : ∑ y : Fin m → Bool, ∏ t ∈ A, boolSign (y t) = 0 := by linarith
    rw [hsum0, mul_zero]

/-- Khintchine 4th-moment inequality on the hypercube:
for any linear function `L(y) = ∑ t, c t * boolSign (y t)`,
`E_{U_m}[L(Y)^4] ≤ 3 * (∑ t, (c t)^2)^2`. -/
lemma khintchine_fourth_moment {m : ℕ} (c : Fin m → ℝ) :
    (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → Bool, (∑ t : Fin m, c t * boolSign (y t)) ^ 4 ≤
      3 * (∑ t : Fin m, (c t) ^ 2) ^ 2 := by
  -- Expand `(∑ t, c t * y_t)^4 = ∑ t1, t2, t3, t4, c t1 c t2 c t3 c t4 * y_{t1} y_{t2} y_{t3} y_{t4}`.
  -- The uniform expectation of `y_{t1} y_{t2} y_{t3} y_{t4}` is `1` if the four indices pair up, and `0` otherwise!
  have hexp : ∀ y : Fin m → Bool,
      (∑ t : Fin m, c t * boolSign (y t)) ^ 4 =
      ∑ t1 : Fin m, ∑ t2 : Fin m, ∑ t3 : Fin m, ∑ t4 : Fin m,
        (c t1 * c t2 * c t3 * c t4) * (boolSign (y t1) * boolSign (y t2) * boolSign (y t3) * boolSign (y t4)) := by
    intro y
    set S : ℝ := ∑ t : Fin m, c t * boolSign (y t)
    have hS2 : S * S = ∑ t1 : Fin m, ∑ t2 : Fin m, (c t1 * boolSign (y t1)) * (c t2 * boolSign (y t2)) := by
      dsimp only [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t1 _ => Finset.mul_sum _ _ _
    calc S ^ 4 = (S * S) * (S * S) := by ring
      _ = (∑ t1 : Fin m, ∑ t2 : Fin m, (c t1 * boolSign (y t1)) * (c t2 * boolSign (y t2))) *
          (∑ t3 : Fin m, ∑ t4 : Fin m, (c t3 * boolSign (y t3)) * (c t4 * boolSign (y t4))) := by rw [hS2]
      _ = ∑ t1 : Fin m, ∑ t2 : Fin m, ∑ t3 : Fin m, ∑ t4 : Fin m,
            (c t1 * c t2 * c t3 * c t4) * (boolSign (y t1) * boolSign (y t2) * boolSign (y t3) * boolSign (y t4)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t3 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t4 _ => by ring
  have havg4 : ∀ t1 t2 t3 t4 : Fin m,
      (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → Bool,
        (boolSign (y t1) * boolSign (y t2) * boolSign (y t3) * boolSign (y t4)) =
      if (t1 = t2 ∧ t3 = t4) ∨ (t1 = t3 ∧ t2 = t4) ∨ (t1 = t4 ∧ t2 = t3) then 1 else 0 := by
    intro t1 t2 t3 t4
    -- Symmetric difference `A = ({t1} ∆ {t2}) ∆ ({t3} ∆ {t4})` has `∏_{t ∈ A} y_t = y_{t1} y_{t2} y_{t3} y_{t4}`!
    let sym2 : Fin m → Fin m → Finset (Fin m) := fun a b => if a = b then ∅ else {a, b}
    have hprod_eq : ∀ y : Fin m → Bool,
        boolSign (y t1) * boolSign (y t2) * boolSign (y t3) * boolSign (y t4) =
        ∏ t ∈ symmDiff (sym2 t1 t2) (sym2 t3 t4), boolSign (y t) := by
      intro y
      have hpair : ∀ a b : Fin m, boolSign (y a) * boolSign (y b) = ∏ t ∈ sym2 a b, boolSign (y t) := by
        intro a b; dsimp only [sym2]
        split_ifs with h
        · subst h; simp [boolSign_mul_self]
        · rw [Finset.prod_pair h]
      have hsd : ∀ (A B : Finset (Fin m)),
          (∏ t ∈ A, boolSign (y t)) * (∏ t ∈ B, boolSign (y t)) =
          ∏ t ∈ symmDiff A B, boolSign (y t) := by
        intro A B
        have h1 := Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := fun t => boolSign (y t))
        have h2 : (∏ t ∈ A ∩ B, boolSign (y t)) * (∏ t ∈ A ∩ B, boolSign (y t)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun t _ => boolSign_mul_self (y t)
        have hdisj : Disjoint (symmDiff A B) (A ∩ B) := by
          rw [Finset.disjoint_left]; intro t ht1 ht2
          rw [Finset.mem_symmDiff] at ht1; rw [Finset.mem_inter] at ht2
          rcases ht1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by tauto)
        have hunion : symmDiff A B ∪ (A ∩ B) = A ∪ B := by
          ext t; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
        rw [← h1, ← hunion, Finset.prod_union hdisj, mul_assoc, h2, mul_one]
      rw [mul_assoc (boolSign (y t1) * boolSign (y t2)), hpair t1 t2, hpair t3 t4, hsd]
    simp_rw [hprod_eq]
    rw [uniform_expectation_prod_boolSign]
    have hiff : symmDiff (sym2 t1 t2) (sym2 t3 t4) = ∅ ↔
        (t1 = t2 ∧ t3 = t4) ∨ (t1 = t3 ∧ t2 = t4) ∨ (t1 = t4 ∧ t2 = t3) := by
      rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
      dsimp only [sym2]
      by_cases h12 : t1 = t2 <;> by_cases h34 : t3 = t4
      · simp [h12, h34]
      · subst h12; simp only [↓reduceIte, h34, and_false, false_or]
        constructor
        · intro h; exfalso; have : t3 ∈ ({t3, t4} : Finset (Fin m)) := by simp
          rw [← h] at this; simp at this
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact absurd (h1.symm.trans h2) h34
          · exact absurd (h2.symm.trans h1) h34
      · subst h34; simp only [↓reduceIte, h12, false_and, false_or]
        constructor
        · intro h; exfalso; have : t1 ∈ ({t1, t2} : Finset (Fin m)) := by simp
          rw [h] at this; simp at this
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact absurd (h1.trans h2.symm) h12
          · exact absurd (h1.trans h2.symm) h12
      · simp only [h12, h34, ↓reduceIte, false_and, false_or]
        constructor
        · intro h
          have ht1 : t1 ∈ ({t3, t4} : Finset (Fin m)) := by rw [← h]; simp
          have ht2 : t2 ∈ ({t3, t4} : Finset (Fin m)) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
          rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
          · exact absurd rfl h12
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
          · exact absurd rfl h12
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact Finset.pair_comm t1 t2
    by_cases h1 : symmDiff (sym2 t1 t2) (sym2 t3 t4) = ∅
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
  simp_rw [hexp]
  -- Swap sums over `y` and `(t1, t2, t3, t4)`
  have hswap : (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → Bool,
      ∑ t1 : Fin m, ∑ t2 : Fin m, ∑ t3 : Fin m, ∑ t4 : Fin m,
        (c t1 * c t2 * c t3 * c t4) * (boolSign (y t1) * boolSign (y t2) * boolSign (y t3) * boolSign (y t4)) =
      ∑ t1 : Fin m, ∑ t2 : Fin m, ∑ t3 : Fin m, ∑ t4 : Fin m,
        (c t1 * c t2 * c t3 * c t4) *
          (if (t1 = t2 ∧ t3 = t4) ∨ (t1 = t3 ∧ t2 = t4) ∨ (t1 = t4 ∧ t2 = t3) then 1 else 0) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t3 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t4 _ => ?_
    rw [← havg4 t1 t2 t3 t4, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hswap]
  -- Upper bound each indicator by the sum of the 3 pairing indicators!
  have hle3 : ∀ t1 t2 t3 t4 : Fin m,
      (c t1 * c t2 * c t3 * c t4) *
        (if (t1 = t2 ∧ t3 = t4) ∨ (t1 = t3 ∧ t2 = t4) ∨ (t1 = t4 ∧ t2 = t3) then 1 else 0) ≤
      (if t1 = t2 ∧ t3 = t4 then (c t1) ^ 2 * (c t3) ^ 2 else 0) +
      (if t1 = t3 ∧ t2 = t4 then (c t1) ^ 2 * (c t2) ^ 2 else 0) +
      (if t1 = t4 ∧ t2 = t3 then (c t1) ^ 2 * (c t2) ^ 2 else 0) := by
    intro t1 t2 t3 t4
    by_cases h1 : t1 = t2 ∧ t3 = t4
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [true_and, true_or, ↓reduceIte, mul_one]
      have hsq : c t1 * c t1 * c t3 * c t3 = (c t1) ^ 2 * (c t3) ^ 2 := by ring
      split_ifs <;> nlinarith [sq_nonneg (c t1), sq_nonneg (c t3)]
    · by_cases h2 : t1 = t3 ∧ t2 = t4
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [h1, false_or, true_and, true_or, ↓reduceIte, mul_one, zero_add]
        have hsq : c t1 * c t2 * c t1 * c t2 = (c t1) ^ 2 * (c t2) ^ 2 := by ring
        split_ifs <;> nlinarith [sq_nonneg (c t1), sq_nonneg (c t2)]
      · by_cases h3 : t1 = t4 ∧ t2 = t3
        · rcases h3 with ⟨rfl, rfl⟩
          simp only [h1, h2, false_or, true_and, ↓reduceIte, mul_one, zero_add]
          have hsq : c t1 * c t2 * c t2 * c t1 = (c t1) ^ 2 * (c t2) ^ 2 := by ring
          linarith
        · simp [h1, h2, h3]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun t1 _ =>
    Finset.sum_le_sum (s := Finset.univ) fun t2 _ =>
    Finset.sum_le_sum (s := Finset.univ) fun t3 _ =>
    Finset.sum_le_sum (s := Finset.univ) fun t4 _ => hle3 t1 t2 t3 t4
  refine le_trans hsum_le ?_
  simp_rw [Finset.sum_add_distrib]
  have hS1 : (∑ t1 : Fin m, ∑ t2 : Fin m, ∑ t3 : Fin m, ∑ t4 : Fin m,
      if t1 = t2 ∧ t3 = t4 then (c t1) ^ 2 * (c t3) ^ 2 else 0) = (∑ t : Fin m, (c t) ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.sum_eq_single t1]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t3 _ => ?_
      rw [Finset.sum_eq_single t3]
      · simp
      · intro t4 _ h4; simp [Ne.symm h4]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t2 _ h2; refine Finset.sum_eq_zero fun t3 _ => Finset.sum_eq_zero fun t4 _ => by simp [Ne.symm h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS2 : (∑ t1 : Fin m, ∑ t2 : Fin m, ∑ t3 : Fin m, ∑ t4 : Fin m,
      if t1 = t3 ∧ t2 = t4 then (c t1) ^ 2 * (c t2) ^ 2 else 0) = (∑ t : Fin m, (c t) ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [Finset.sum_eq_single t1]
    · rw [Finset.sum_eq_single t2]
      · simp
      · intro t4 _ h4; simp [Ne.symm h4]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t3 _ h3; refine Finset.sum_eq_zero fun t4 _ => by simp [Ne.symm h3]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS3 : (∑ t1 : Fin m, ∑ t2 : Fin m, ∑ t3 : Fin m, ∑ t4 : Fin m,
      if t1 = t4 ∧ t2 = t3 then (c t1) ^ 2 * (c t2) ^ 2 else 0) = (∑ t : Fin m, (c t) ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [Finset.sum_eq_single t2]
    · rw [Finset.sum_eq_single t1]
      · simp
      · intro t4 _ h4; simp [Ne.symm h4]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t3 _ h3; refine Finset.sum_eq_zero fun t4 _ => by simp [Ne.symm h3]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hS1, hS2, hS3]; ring_nf; exact le_rfl

/-! ### 4. Exact Asymptotic `n * ∑_t (pHit n k t)^2 → (k^2 / 2) * (1 + 1 / (2k - 1))` -/

/-- Exact binomial parity sums: for `k ≥ 1` and any `z : ℝ`,
`∑_{j even} k C(k-1, j) z^j (1-z)^{k-1-j} = (k/2)(1 + (1 - 2z)^{k-1})`
and `∑_{j odd} k C(k-1, j) z^j (1-z)^{k-1-j} = (k/2)(1 - (1 - 2z)^{k-1})`. -/
lemma binom_parity_sums (k : ℕ) (hk : 1 ≤ k) (z : ℝ) :
    (∑ j : Fin k, if j.1 % 2 = 0 then (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1) else 0) =
      (k : ℝ) / 2 * (1 + (1 - 2 * z) ^ (k - 1)) ∧
    (∑ j : Fin k, if j.1 % 2 = 1 then (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1) else 0) =
      (k : ℝ) / 2 * (1 - (1 - 2 * z) ^ (k - 1)) := by
  have hplus : ∑ j : Fin k, (Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1) = 1 := by
    have h1 := add_pow z (1 - z) (k - 1)
    rw [show z + (1 - z) = 1 by ring, one_pow] at h1
    rw [Fin.sum_univ_eq_sum_range (fun j => (Nat.choose (k - 1) j : ℝ) * z ^ j * (1 - z) ^ (k - 1 - j)) k]
    have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
    rw [hrange]
    exact (Finset.sum_congr rfl fun j _ => by ring).trans h1.symm
  have hminus : ∑ j : Fin k, (-1 : ℝ) ^ j.1 * ((Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1)) =
      (1 - 2 * z) ^ (k - 1) := by
    have h1 := add_pow (-z) (1 - z) (k - 1)
    rw [show -z + (1 - z) = 1 - 2 * z by ring] at h1
    rw [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℝ) ^ j * ((Nat.choose (k - 1) j : ℝ) * z ^ j * (1 - z) ^ (k - 1 - j))) k]
    have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
    rw [hrange]
    exact (Finset.sum_congr rfl fun j _ => by
      rw [show (-z) ^ j = (-1 : ℝ) ^ j * z ^ j by rw [← mul_pow]; congr 1; ring]; ring).trans h1.symm
  set S_even : ℝ := ∑ j : Fin k, if j.1 % 2 = 0 then (Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1) else 0
  set S_odd : ℝ := ∑ j : Fin k, if j.1 % 2 = 1 then (Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1) else 0
  have hadd : S_even + S_odd = 1 := by
    dsimp only [S_even, S_odd]; rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun j _ => by
      rcases Nat.mod_two_eq_zero_or_one j.1 with h | h <;> simp [h]).trans hplus
  have hsub : S_even - S_odd = (1 - 2 * z) ^ (k - 1) := by
    dsimp only [S_even, S_odd]; rw [← Finset.sum_sub_distrib, ← hminus]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases Nat.mod_two_eq_zero_or_one j.1 with h | h
    · have hp : (-1 : ℝ) ^ j.1 = 1 := Even.neg_one_pow (Nat.even_iff.mpr h)
      simp [h, hp]
    · have hp : (-1 : ℝ) ^ j.1 = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr h)
      simp [h, hp]
  have hE : (∑ j : Fin k, if j.1 % 2 = 0 then (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1) else 0) =
      (k : ℝ) * S_even := by
    dsimp only [S_even]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hO : (∑ j : Fin k, if j.1 % 2 = 1 then (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1) else 0) =
      (k : ℝ) * S_odd := by
    dsimp only [S_odd]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [hE, hO]
  constructor <;> nlinarith

/-- Elementary Riemann sum limit: for any `d : ℕ`,
`(1 / n) * ∑_{m=0}^{n-1} (1 - 2 * m / n)^(2 * d) → 1 / (2 * d + 1)` as `n → ∞`. -/
lemma riemann_sum_even_pow_tendsto (d : ℕ) :
    Filter.Tendsto
      (fun n : ℕ => (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * d))
      Filter.atTop (nhds (1 / ((2 * d + 1 : ℕ) : ℝ))) := by
  -- Telescoping via `(a - h)^(2d+1) - a^(2d+1) = -(2d+1) h a^(2d) + O(h^2)`!
  -- Specifically, for `|a| ≤ 1` and `0 < h ≤ 1`:
  -- `|(a - h)^(2d+1) - a^(2d+1) + (2d+1) * h * a^(2d)| ≤ (2d+1)^2 * 2^(2d+1) * h^2`.
  let M : ℕ := 2 * d + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.succ_pos (2 * d)
  have htelesc : ∀ (n : ℕ), 2 ≤ n →
      |(1 / (n : ℝ)) * ∑ m ∈ Finset.range n, (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * d) -
        1 / (M : ℝ)| ≤ (2 : ℝ) ^ (M + 1) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    set h : ℝ := 2 / (n : ℝ)
    have hh_pos : 0 < h := by positivity
    have hh_le1 : h ≤ 1 := by dsimp only [h]; rw [div_le_one hn_pos]; exact_mod_cast hn
    -- Pointwise remainder for `a = 1 - m * h ∈ [-1, 1]`:
    -- `(a - h)^M - a^M = ∑_{r=1}^M C(M, r) (-h)^r a^(M - r)`
    -- `= -M * h * a^(M - 1) + ∑_{r=2}^M C(M, r) (-h)^r a^(M - r)`.
    have hpt : ∀ m ∈ Finset.range n,
        |((1 - ((m + 1 : ℕ) : ℝ) * h) ^ M - (1 - (m : ℝ) * h) ^ M) +
          (M : ℝ) * h * (1 - (m : ℝ) * h) ^ (2 * d)| ≤ (2 : ℝ) ^ M * h ^ 2 := by
      intro m hm
      rw [Finset.mem_range] at hm
      set a : ℝ := 1 - (m : ℝ) * h
      have ha_abs : |a| ≤ 1 := by
        dsimp only [a, h]
        have hm' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hm
        rw [abs_le]
        constructor
        · have : (m : ℝ) * (2 / (n : ℝ)) ≤ 2 := by
            rw [mul_div_assoc', div_le_iff₀ hn_pos]; linarith
          linarith
        · have : 0 ≤ (m : ℝ) * (2 / (n : ℝ)) := by positivity
          linarith
      have hstep : 1 - ((m + 1 : ℕ) : ℝ) * h = a + (-h) := by dsimp only [a]; push_cast; ring
      rw [hstep, add_pow]
      -- Split off `r = 0` (`a^M`) and `r = 1` (`M * a^(M-1) * (-h)`)
      have hsum_split : ∑ r ∈ Finset.range (M + 1), a ^ r * (-h) ^ (M - r) * (Nat.choose M r : ℝ) =
          a ^ M - (M : ℝ) * h * a ^ (2 * d) +
          ∑ r ∈ Finset.range (M - 1), a ^ r * (-h) ^ (M - r) * (Nat.choose M r : ℝ) := by
        rw [show M + 1 = M + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ]
        have hM1 : M - 1 = 2 * d := by dsimp only [M]; omega
        rw [hM1]
        have hlast : a ^ M * (-h) ^ (M - M) * (Nat.choose M M : ℝ) = a ^ M := by simp
        have hprev : a ^ (2 * d) * (-h) ^ (M - 2 * d) * (Nat.choose M (2 * d) : ℝ) =
            -(M : ℝ) * h * a ^ (2 * d) := by
          have h1 : M - 2 * d = 1 := by dsimp only [M]; omega
          have h2 : Nat.choose M (2 * d) = M := by
            rw [← Nat.choose_symm (by dsimp only [M]; omega : 2 * d ≤ M), h1, Nat.choose_one_right]
          rw [h1, h2]; ring
        rw [hlast, hprev]; ring
      rw [hsum_split]
      have hcancel : a ^ M - (M : ℝ) * h * a ^ (2 * d) +
          (∑ r ∈ Finset.range (M - 1), a ^ r * (-h) ^ (M - r) * (Nat.choose M r : ℝ)) -
          a ^ M + (M : ℝ) * h * a ^ (2 * d) =
          ∑ r ∈ Finset.range (M - 1), a ^ r * (-h) ^ (M - r) * (Nat.choose M r : ℝ) := by ring
      rw [hcancel]
      calc |∑ r ∈ Finset.range (M - 1), a ^ r * (-h) ^ (M - r) * (Nat.choose M r : ℝ)|
          ≤ ∑ r ∈ Finset.range (M - 1), |a ^ r * (-h) ^ (M - r) * (Nat.choose M r : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range (M - 1), h ^ 2 * (Nat.choose M r : ℝ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [Finset.mem_range] at hr
            rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_of_pos hh_pos,
              abs_of_nonneg (a := (Nat.choose M r : ℝ)) (Nat.cast_nonneg _)]
            have ha_r : |a| ^ r ≤ 1 := pow_le_one₀ (abs_nonneg a) ha_abs
            have hh_r : h ^ (M - r) ≤ h ^ 2 := by
              have hge : 2 ≤ M - r := by omega
              exact pow_le_pow_of_le_one (le_of_lt hh_pos) hh_le1 hge
            have h1 : |a| ^ r * h ^ (M - r) ≤ h ^ 2 := by
              calc |a| ^ r * h ^ (M - r) ≤ 1 * h ^ 2 := mul_le_mul ha_r hh_r (by positivity) (by norm_num)
                _ = h ^ 2 := one_mul _
            exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ ≤ ∑ r ∈ Finset.range (M + 1), h ^ 2 * (Nat.choose M r : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
        _ = h ^ 2 * ∑ r ∈ Finset.range (M + 1), (Nat.choose M r : ℝ) := by rw [← Finset.mul_sum]
        _ = (2 : ℝ) ^ M * h ^ 2 := by
            have hsum_c : (∑ r ∈ Finset.range (M + 1), (Nat.choose M r : ℝ)) = (2 : ℝ) ^ M := by
              exact_mod_cast Nat.sum_range_choose M
            rw [hsum_c]; ring
    -- Sum `hpt` over `m ∈ Finset.range n`!
    have htele : ∑ m ∈ Finset.range n,
        ((1 - ((m + 1 : ℕ) : ℝ) * h) ^ M - (1 - (m : ℝ) * h) ^ M) = -2 := by
      rw [Finset.sum_range_sub (fun m => (1 - (m : ℝ) * h) ^ M) n]
      have hnh : (n : ℝ) * h = 2 := by dsimp only [h]; field_simp
      rw [hnh, Nat.cast_zero, zero_mul, sub_zero, one_pow]
      have hodd : (-1 : ℝ) ^ M = -1 := Odd.neg_one_pow ⟨d, rfl⟩
      have : (1 - 2 : ℝ) ^ M = (-1 : ℝ) ^ M := by norm_num
      rw [this, hodd]; norm_num
    have hsum_abs : |-2 + (M : ℝ) * h * ∑ m ∈ Finset.range n, (1 - (m : ℝ) * h) ^ (2 * d)| ≤
        (n : ℝ) * ((2 : ℝ) ^ M * h ^ 2) := by
      have hrew : -2 + (M : ℝ) * h * ∑ m ∈ Finset.range n, (1 - (m : ℝ) * h) ^ (2 * d) =
          ∑ m ∈ Finset.range n,
            (((1 - ((m + 1 : ℕ) : ℝ) * h) ^ M - (1 - (m : ℝ) * h) ^ M) +
              (M : ℝ) * h * (1 - (m : ℝ) * h) ^ (2 * d)) := by
        rw [Finset.sum_add_distrib, htele, ← Finset.mul_sum]
      rw [hrew]
      calc |∑ m ∈ Finset.range n,
              (((1 - ((m + 1 : ℕ) : ℝ) * h) ^ M - (1 - (m : ℝ) * h) ^ M) +
                (M : ℝ) * h * (1 - (m : ℝ) * h) ^ (2 * d))|
          ≤ ∑ m ∈ Finset.range n,
              |((1 - ((m + 1 : ℕ) : ℝ) * h) ^ M - (1 - (m : ℝ) * h) ^ M) +
                (M : ℝ) * h * (1 - (m : ℝ) * h) ^ (2 * d)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.range n, ((2 : ℝ) ^ M * h ^ 2) := Finset.sum_le_sum hpt
        _ = (n : ℝ) * ((2 : ℝ) ^ M * h ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Divide by `2 * M`:
    have hdiv_eq : (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * d) - 1 / (M : ℝ) =
        (-2 + (M : ℝ) * h * ∑ m ∈ Finset.range n, (1 - (m : ℝ) * h) ^ (2 * d)) / (2 * (M : ℝ)) := by
      have harg : ∀ m : ℕ, 1 - 2 * (m : ℝ) / (n : ℝ) = 1 - (m : ℝ) * h := by
        intro m; dsimp only [h]; ring
      simp_rw [harg]
      set S := ∑ m ∈ Finset.range n, (1 - (m : ℝ) * h) ^ (2 * d)
      dsimp only [h]
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp; ring
    rw [hdiv_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * (M : ℝ))]
    calc |-2 + (M : ℝ) * h * ∑ m ∈ Finset.range n, (1 - (m : ℝ) * h) ^ (2 * d)| / (2 * (M : ℝ))
        ≤ ((n : ℝ) * ((2 : ℝ) ^ M * h ^ 2)) / (2 * (M : ℝ)) :=
          div_le_div_of_nonneg_right hsum_abs (by positivity)
      _ = (2 : ℝ) ^ (M + 1) / ((M : ℝ) * (n : ℝ)) := by
          dsimp only [h]; rw [pow_succ]; field_simp; ring
      _ ≤ (2 : ℝ) ^ (M + 1) / (n : ℝ) := by
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_pos (2 * d)
          exact div_le_div_of_nonneg_left (by positivity) hn_pos (by nlinarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 2 (Nat.ceil ((2 : ℝ) ^ (M + 1) / ε) + 1), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 := htelesc n hn2
  rw [Real.dist_eq]
  have h2 : (2 : ℝ) ^ (M + 1) / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have h3 : (2 : ℝ) ^ (M + 1) / ε < (n : ℝ) := by
      have : (Nat.ceil ((2 : ℝ) ^ (M + 1) / ε) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hn
      linarith [Nat.le_ceil ((2 : ℝ) ^ (M + 1) / ε)]
    rwa [div_lt_iff₀ hε, mul_comm] at h3
  exact lt_of_le_of_lt h1 h2

/-- Falling factorial asymptotic helper: for fixed `r : ℕ`,
`|(Nat.choose m r : ℝ) - (m : ℝ)^r / (r.factorial : ℝ)|` is bounded by `r^2 * (m + 1)^(r - 1)`?
Even simpler: for any `r ≤ m`, `((m - r : ℕ) : ℝ)^r ≤ (m.descFactorial r : ℝ) ≤ (m : ℝ)^r`,
so `|((Nat.choose m r : ℝ) * (r.factorial : ℝ)) - (m : ℝ)^r| ≤ r^2 * (m : ℝ)^(r - 1)`! -/
lemma descFactorial_sub_pow_abs_le (m r : ℕ) :
    |(m.descFactorial r : ℝ) - (m : ℝ) ^ r| ≤ (r ^ 2 : ℝ) * (m : ℝ) ^ (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec : (m.descFactorial (r + 1) : ℝ) = (m.descFactorial r : ℝ) * ((m - r : ℕ) : ℝ) := by
      rw [Nat.descFactorial_succ]; push_cast; ring
    by_cases hmr : r ≤ m
    · have hcast : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hmr
      rw [hrec, hcast, pow_succ]
      have hsplit : (m.descFactorial r : ℝ) * ((m : ℝ) - (r : ℝ)) - (m : ℝ) ^ r * (m : ℝ) =
          ((m.descFactorial r : ℝ) - (m : ℝ) ^ r) * (m : ℝ) - (r : ℝ) * (m.descFactorial r : ℝ) := by ring
      rw [hsplit]
      have hdf_le : (m.descFactorial r : ℝ) ≤ (m : ℝ) ^ r := by
        exact_mod_cast Nat.descFactorial_le_pow m r
      have h1 : |((m.descFactorial r : ℝ) - (m : ℝ) ^ r) * (m : ℝ) - (r : ℝ) * (m.descFactorial r : ℝ)| ≤
          |(m.descFactorial r : ℝ) - (m : ℝ) ^ r| * (m : ℝ) + (r : ℝ) * (m.descFactorial r : ℝ) := by
        calc |((m.descFactorial r : ℝ) - (m : ℝ) ^ r) * (m : ℝ) - (r : ℝ) * (m.descFactorial r : ℝ)|
            ≤ |((m.descFactorial r : ℝ) - (m : ℝ) ^ r) * (m : ℝ)| + |(r : ℝ) * (m.descFactorial r : ℝ)| :=
              abs_sub _ _
          _ = |(m.descFactorial r : ℝ) - (m : ℝ) ^ r| * (m : ℝ) + (r : ℝ) * (m.descFactorial r : ℝ) := by
              rw [abs_mul, abs_of_nonneg (a := (m : ℝ)) (Nat.cast_nonneg m), abs_mul,
                abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r),
                abs_of_nonneg (a := (m.descFactorial r : ℝ)) (Nat.cast_nonneg _)]
      refine le_trans h1 ?_
      cases r with
      | zero => simp
      | succ r' =>
        have hpow : (m : ℝ) ^ r' * (m : ℝ) = (m : ℝ) ^ (r' + 1) := by rw [pow_succ]
        have hih' := mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg m)
        simp only [Nat.add_sub_cancel] at hih' ⊢
        have h2 : (((r' + 1 : ℕ) : ℝ) ^ 2) * (m : ℝ) ^ r' * (m : ℝ) =
            (((r' + 1 : ℕ) : ℝ) ^ 2) * (m : ℝ) ^ (r' + 1) := by rw [mul_assoc, hpow]
        have h3 : (((r' + 1 : ℕ) : ℝ) ^ 2 + ((r' + 1 : ℕ) : ℝ)) ≤ (((r' + 2 : ℕ) : ℝ) ^ 2) := by
          push_cast; nlinarith
        have h4 : (((r' + 1 : ℕ) : ℝ) ^ 2) * (m : ℝ) ^ (r' + 1) + ((r' + 1 : ℕ) : ℝ) * (m : ℝ) ^ (r' + 1) ≤
            (((r' + 2 : ℕ) : ℝ) ^ 2) * (m : ℝ) ^ (r' + 1) := by
          have := mul_le_mul_of_nonneg_right h3 (pow_nonneg (Nat.cast_nonneg m) (r' + 1))
          linarith
        have h5 : ((r' + 1 : ℕ) : ℝ) * (m.descFactorial (r' + 1) : ℝ) ≤
            ((r' + 1 : ℕ) : ℝ) * (m : ℝ) ^ (r' + 1) :=
          mul_le_mul_of_nonneg_left hdf_le (Nat.cast_nonneg _)
        linarith
    · -- `m < r`, so `m.descFactorial (r + 1) = 0` and `m ≤ r`, hence `m^(r+1) ≤ (r+1)^2 * m^r`!
      push_neg at hmr
      have hzero : m.descFactorial (r + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hzero, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) _),
        Nat.add_sub_cancel, pow_succ]
      have hm_le : (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ r + 1)
        have h2 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        nlinarith
      have := mul_le_mul_of_nonneg_left hm_le (pow_nonneg (Nat.cast_nonneg m) r)
      linarith

/-- Exact rank-count formula: for `j : Fin k` and `s : Fin n`,
the number of `P : KeptSubset n k` with `posOf P j = s` is `C(s, j) * C(n - 1 - s, k - 1 - j)`. -/
lemma card_keptSubset_posOf_eq (n k : ℕ) (j : Fin k) (s : Fin n) :
    (Finset.univ.filter (fun P : KeptSubset n k => posOf P j = s)).card =
      Nat.choose s.1 j.1 * Nat.choose (n - 1 - s.1) (k - 1 - j.1) := by
  let L : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x < s)
  let R : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => s < x)
  have hL_card : L.card = s.1 := by
    have hbij : L.card = (Finset.range s.1).card :=
      Finset.card_bij (fun x _ => x.1)
        (fun x hx => by simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact Finset.mem_range.mpr hx)
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) s.2⟩,
          by simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.mem_range.mp hm, rfl⟩)
    rw [hbij, Finset.card_range]
  have hR_card : R.card = n - 1 - s.1 := by
    have hbij : R.card = (Finset.range (n - 1 - s.1)).card :=
      Finset.card_bij (fun x _ => x.1 - s.1 - 1)
        (fun x hx => by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxlt := x.2; have hlt : s.1 < x.1 := hx; exact Finset.mem_range.mpr (by omega))
        (fun x1 h1 x2 h2 h => by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have : s.1 < x1.1 := h1; have : s.1 < x2.1 := h2
          exact Fin.ext (by omega))
        (fun m hm => by
          rw [Finset.mem_range] at hm
          refine ⟨⟨s.1 + 1 + m, by omega⟩, ?_, by dsimp; omega⟩
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.mk_lt_mk.mpr (by omega))
    rw [hbij, Finset.card_range]
  rw [← hR_card, ← hL_card, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  refine Finset.card_bij (fun P _ => (P.1.filter (· < s), P.1.filter (s < ·))) ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    have hcard_lt : (P.1.filter (· < s)).card = j.1 := by
      have hbij : (P.1.filter (· < s)).card = (Finset.univ.filter (fun i : Fin k => i < j)).card := by
        refine Finset.card_bij (fun x hx => (P.1.orderIsoOfFin P.2).symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have h1 : (P.1.orderIsoOfFin P.2) ((P.1.orderIsoOfFin P.2).symm ⟨x, hx.1⟩) <
              (P.1.orderIsoOfFin P.2) j := by
            rw [OrderIso.apply_symm_apply]
            change x < posOf P j
            rw [hP.2]; exact hx.2
          exact (P.1.orderIsoOfFin P.2).lt_iff_lt.mp h1
        · intro x1 h1 x2 h2 heq
          have := congrArg (fun u => ((P.1.orderIsoOfFin P.2) u).1) heq
          simpa using this
        · intro i hi
          rw [Finset.mem_filter] at hi
          refine ⟨posOf P i, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨posOf_mem P i, ?_⟩
            rw [← hP.2]; exact posOf_strictMono P hi.2
          · exact (P.1.orderIsoOfFin P.2).symm_apply_apply i
      rw [hbij]
      have hrange : (Finset.univ.filter (fun i : Fin k => i < j)).card = (Finset.range j.1).card :=
        Finset.card_bij (fun i _ => i.1)
          (fun i hi => by rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.2⟩,
            by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hrange, Finset.card_range]
    have hcard_gt : (P.1.filter (s < ·)).card = k - 1 - j.1 := by
      have hsP : s ∈ P.1 := hP.2 ▸ posOf_mem P j
      have hdisj : Disjoint (P.1.filter (· < s)) (P.1.filter (s < ·)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_filter] at hx1 hx2; exact lt_asymm hx1.2 hx2.2
      have hunion : P.1.filter (· < s) ∪ P.1.filter (s < ·) = P.1.erase s := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
          · exact ⟨ne_of_lt hlt, hx⟩
          · exact ⟨ne_of_gt hgt, hx⟩
        · rintro ⟨hne, hx⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · left; exact ⟨hx, hlt⟩
          · right; exact ⟨hx, hgt⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_erase_of_mem hsP, P.2, hcard_lt] at hsum
      have := j.isLt; omega
    exact ⟨⟨fun x hx => by rw [Finset.mem_filter] at hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, hcard_lt⟩,
      ⟨fun x hx => by rw [Finset.mem_filter] at hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, hcard_gt⟩⟩
  · intro P1 h1 P2 h2 heq
    rw [Finset.mem_filter] at h1 h2
    have hL_eq : P1.1.filter (· < s) = P2.1.filter (· < s) := (Prod.mk.inj heq).1
    have hR_eq : P1.1.filter (s < ·) = P2.1.filter (s < ·) := (Prod.mk.inj heq).2
    apply Subtype.ext; ext x
    rcases lt_trichotomy x s with hlt | rfl | hgt
    · have h1' : x ∈ P1.1.filter (· < s) ↔ x ∈ P2.1.filter (· < s) := by rw [hL_eq]
      simpa [hlt] using h1'
    · exact ⟨fun _ => h2.2 ▸ posOf_mem P2 j, fun _ => h1.2 ▸ posOf_mem P1 j⟩
    · have h1' : x ∈ P1.1.filter (s < ·) ↔ x ∈ P2.1.filter (s < ·) := by rw [hR_eq]
      simpa [hgt] using h1'
  · rintro ⟨A, B⟩ hAB
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
    have hA_lt : ∀ x ∈ A, x < s := fun x hx => (Finset.mem_filter.mp (hAB.1.1 hx)).2
    have hB_gt : ∀ x ∈ B, s < x := fun x hx => (Finset.mem_filter.mp (hAB.2.1 hx)).2
    have hsA : s ∉ A := fun h => lt_irrefl s (hA_lt s h)
    have hsB : s ∉ B := fun h => lt_irrefl s (hB_gt s h)
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB; exact lt_asymm (hA_lt x hxA) (hB_gt x hxB)
    let S : Finset (Fin n) := insert s (A ∪ B)
    have hS_card : S.card = k := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem (by simp [hsA, hsB]), Finset.card_union_of_disjoint hAB_disj,
        hAB.1.2, hAB.2.2]
      have := j.isLt; omega
    let P : KeptSubset n k := ⟨S, hS_card⟩
    have hpos_P : posOf P j = s := by
      -- `s ∈ S` and there are exactly `j.1` elements of `S` strictly less than `s`!
      have hsS : s ∈ S := Finset.mem_insert_self s _
      let i0 : Fin k := (S.orderIsoOfFin hS_card).symm ⟨s, hsS⟩
      have hi0_eq : posOf P i0 = s := by
        change ((S.orderIsoOfFin hS_card) ((S.orderIsoOfFin hS_card).symm ⟨s, hsS⟩)).1 = s
        rw [OrderIso.apply_symm_apply]
      have hi0_val : i0.1 = j.1 := by
        have hlt_eq : S.filter (· < s) = A := by
          ext x; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hxA | hxB, hlt⟩
            · exact absurd hlt (lt_irrefl _)
            · exact hxA
            · exact absurd (lt_trans (hB_gt x hxB) hlt) (lt_irrefl _)
          · intro hxA; exact ⟨Or.inr (Or.inl hxA), hA_lt x hxA⟩
        have hcard_i0 : (S.filter (· < s)).card = i0.1 := by
          have hbij : (S.filter (· < s)).card = (Finset.univ.filter (fun i : Fin k => i < i0)).card := by
            refine Finset.card_bij (fun x hx => (S.orderIsoOfFin hS_card).symm ⟨x, (Finset.mem_filter.mp hx).1⟩)
              ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have h1 : (S.orderIsoOfFin hS_card) ((S.orderIsoOfFin hS_card).symm ⟨x, hx.1⟩) <
                  (S.orderIsoOfFin hS_card) i0 := by
                rw [OrderIso.apply_symm_apply]; change x < posOf P i0; rw [hi0_eq]; exact hx.2
              exact (S.orderIsoOfFin hS_card).lt_iff_lt.mp h1
            · intro x1 _ x2 _ heq
              simpa using congrArg (fun u => ((S.orderIsoOfFin hS_card) u).1) heq
            · intro i hi
              rw [Finset.mem_filter] at hi
              refine ⟨posOf P i, ?_, (S.orderIsoOfFin hS_card).symm_apply_apply i⟩
              rw [Finset.mem_filter]; exact ⟨posOf_mem P i, hi0_eq ▸ posOf_strictMono P hi.2⟩
          rw [hbij]
          have hrange : (Finset.univ.filter (fun i : Fin k => i < i0)).card = (Finset.range i0.1).card :=
            Finset.card_bij (fun i _ => i.1)
              (fun i hi => by rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i0.2⟩,
                by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          rw [hrange, Finset.card_range]
        rw [hlt_eq, hAB.1.2] at hcard_i0
        exact hcard_i0.symm
      rw [Fin.ext hi0_val] at hi0_eq
      exact hi0_eq
    refine ⟨P, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hpos_P⟩, ?_⟩
    apply Prod.ext
    · ext x; simp only [P, S, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hxA | hxB, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hxA
        · exact absurd (lt_trans (hB_gt x hxB) hlt) (lt_irrefl _)
      · intro hxA; exact ⟨Or.inr (Or.inl hxA), hA_lt x hxA⟩
    · ext x; simp only [P, S, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hxA | hxB, hgt⟩
        · exact absurd hgt (lt_irrefl _)
        · exact absurd (lt_trans (hA_lt x hxA) hgt) (lt_irrefl _)
        · exact hxB
      · intro hxB; exact ⟨Or.inr (Or.inr hxB), hB_gt x hxB⟩

/-- Exact rank-sum formula for `pHit n k t`:
`pHit n k t = ∑_{j : Fin k, (t.1 + j.1) % 2 = 0 ∧ (t.1 + j.1) / 2 < n} C((t+j)/2, j) C(n-1-(t+j)/2, k-1-j) / C(n, k)`. -/
lemma pHit_eq_rank_sum (n k : ℕ) (t : Fin (2 * n - k)) :
    pHit n k t =
      ∑ j : Fin k,
        if h : (t.1 + j.1) % 2 = 0 ∧ (t.1 + j.1) / 2 < n
        then ((Nat.choose ((t.1 + j.1) / 2) j.1 *
               Nat.choose (n - 1 - (t.1 + j.1) / 2) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ)
        else 0 := by
  unfold pHit
  have hpush : (∑ j : Fin k,
      if h : (t.1 + j.1) % 2 = 0 ∧ (t.1 + j.1) / 2 < n
      then ((Nat.choose ((t.1 + j.1) / 2) j.1 *
             Nat.choose (n - 1 - (t.1 + j.1) / 2) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ)
      else 0) =
      (∑ j : Fin k,
        if h : (t.1 + j.1) % 2 = 0 ∧ (t.1 + j.1) / 2 < n
        then ((Nat.choose ((t.1 + j.1) / 2) j.1 *
               Nat.choose (n - 1 - (t.1 + j.1) / 2) (k - 1 - j.1) : ℕ) : ℝ)
        else 0) / (Nat.choose n k : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hpush]
  congr 1
  -- Partition `{P : t ∈ outSet P}` by the unique `j : Fin k` with `outPos P j = t`!
  have hpart : (Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card =
      ∑ j : Fin k,
        if h : (t.1 + j.1) % 2 = 0 ∧ (t.1 + j.1) / 2 < n
        then Nat.choose ((t.1 + j.1) / 2) j.1 * Nat.choose (n - 1 - (t.1 + j.1) / 2) (k - 1 - j.1)
        else 0 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
        (fun j => Finset.univ.filter (fun P : KeptSubset n k => outPos P j = t)) := by
      intro j1 _ j2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]; intro P h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne ((outPos_strictMono P).injective (h1.2.trans h2.2.symm))
    have hunion : Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P) =
        Finset.univ.biUnion (fun j : Fin k => Finset.univ.filter (fun P : KeptSubset n k => outPos P j = t)) := by
      ext P; simp [outSet]
    rw [hunion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [← card_keptSubset_posOf_eq n k j ⟨(t.1 + j.1) / 2, h.2⟩]
      congr 1; ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hp
        have hv : 2 * (posOf P j).1 - j.1 = t.1 := congrArg Fin.val hp
        have hg := posOf_ge_rank P j
        exact Fin.ext (by dsimp; omega)
      · intro hp
        have hv : (posOf P j).1 = (t.1 + j.1) / 2 := congrArg Fin.val hp
        have hg := posOf_ge_rank P j
        exact Fin.ext (by dsimp [outPos]; omega)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P _ hp
      have hv : 2 * (posOf P j).1 - j.1 = t.1 := congrArg Fin.val hp
      have hg := posOf_ge_rank P j
      have hlt := (posOf P j).2
      apply h; exact ⟨by omega, by omega⟩
  rw [hpart]; push_cast
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

set_option maxHeartbeats 800000 in
/-- **Key Asymptotic of Appendix C (eq. in Proof of Theorem 4):**
For every fixed `k ≥ 1`, as `n → ∞`,
`n * ∑_{t : Fin (2n - k)} (pHit n k t)^2 → (k^2 / 2) * (1 + 1 / (2 * k - 1))`. -/
theorem mul_sum_pHit_sq_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ) * ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2)
      Filter.atTop (nhds ((k : ℝ) ^ 2 / 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))) := by
  -- Step 1: Uniform approximation of `n * C(s, j) * C(n - 1 - s, k - 1 - j) / C(n, k)`
  -- by `g_{j,k}(s / n) = k * C(k - 1, j) * (s / n)^j * (1 - s / n)^(k - 1 - j)`!
  let g : Fin k → ℝ → ℝ := fun j z =>
    (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1)
  have hg_unif : ∃ C_g > 0, ∀ (n : ℕ), 2 * k ^ 2 + 2 ≤ n → ∀ (j : Fin k) (s : ℕ), s < n →
      |(n : ℝ) * ((Nat.choose s j.1 * Nat.choose (n - 1 - s) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ) -
        g j ((s : ℝ) / (n : ℝ))| ≤ C_g / (n : ℝ) := by
    -- Express `n * C(s, j) * C(n - 1 - s, k - 1 - j) / C(n, k)` via falling factorials:
    -- `= k * C(k - 1, j) * (s.descFactorial j / n^j) * ((n - 1 - s).descFactorial (k-1-j) / n^(k-1-j)) / (n.descFactorial k / n^k)`.
    let C_g : ℝ := (k : ℝ) * (2 : ℝ) ^ k * (16 * (k : ℝ) ^ 2 + 16)
    refine ⟨C_g, by positivity, fun n hn j s hs => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkn : k ≤ n := by nlinarith
    have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    -- Rewrite LHS using `Nat.descFactorial_eq_factorial_mul_choose`:
    have hlhs : (n : ℝ) * ((Nat.choose s j.1 * Nat.choose (n - 1 - s) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ) =
        (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) *
          (((s.descFactorial j.1 : ℝ) / (n : ℝ) ^ j.1) *
           (((n - 1 - s).descFactorial (k - 1 - j.1) : ℝ) / (n : ℝ) ^ (k - 1 - j.1))) /
          ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) := by
      have hf1 : (s.descFactorial j.1 : ℝ) = (j.1.factorial : ℝ) * (Nat.choose s j.1 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose s j.1
      have hf2 : ((n - 1 - s).descFactorial (k - 1 - j.1) : ℝ) =
          ((k - 1 - j.1).factorial : ℝ) * (Nat.choose (n - 1 - s) (k - 1 - j.1) : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n - 1 - s) (k - 1 - j.1)
      have hf3 : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (Nat.choose n k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
      have hkf : (k.factorial : ℝ) =
          (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * (j.1.factorial : ℝ) * ((k - 1 - j.1).factorial : ℝ) := by
        have h1 : k.factorial = k * (k - 1).factorial := by
          cases k with | zero => omega | succ k' => exact Nat.factorial_succ k'
        have h2 : (k - 1).factorial = Nat.choose (k - 1) j.1 * j.1.factorial * (k - 1 - j.1).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show j.1 ≤ k - 1 by have := j.isLt; omega)
          exact this.symm
        rw [h1, h2]; push_cast; ring
      have hpow : (n : ℝ) ^ j.1 * (n : ℝ) ^ (k - 1 - j.1) * (n : ℝ) = (n : ℝ) ^ k := by
        rw [← pow_add, ← pow_succ]; congr 1; have := j.isLt; omega
      rw [hf1, hf2, hf3, hkf]
      have hne_jf : (j.1.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j.1
      have hne_kjf : ((k - 1 - j.1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hne_c : (Nat.choose n k : ℝ) ≠ 0 := ne_of_gt hchoose_pos
      have hne_ck : (Nat.choose (k - 1) j.1 : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show j.1 ≤ k - 1 by have := j.isLt; omega))
      have hne_k : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (show 0 < k by omega)
      have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      push_cast
      rw [← hpow]
      field_simp
    -- Bound the 3 factors:
    set A : ℝ := (s.descFactorial j.1 : ℝ) / (n : ℝ) ^ j.1
    set B : ℝ := ((n - 1 - s).descFactorial (k - 1 - j.1) : ℝ) / (n : ℝ) ^ (k - 1 - j.1)
    set D : ℝ := (n.descFactorial k : ℝ) / (n : ℝ) ^ k
    set z : ℝ := (s : ℝ) / (n : ℝ)
    have hA_bound : 0 ≤ A ∧ A ≤ 1 := by
      dsimp only [A]; constructor; · positivity
      rw [div_le_one (pow_pos hn_pos _)]
      have h1 : s.descFactorial j.1 ≤ s ^ j.1 := Nat.descFactorial_le_pow s j.1
      have h2 : s ^ j.1 ≤ n ^ j.1 := Nat.pow_le_pow_left (le_of_lt hs) j.1
      exact_mod_cast le_trans h1 h2
    have hB_bound : 0 ≤ B ∧ B ≤ 1 := by
      dsimp only [B]; constructor; · positivity
      rw [div_le_one (pow_pos hn_pos _)]
      have h1 : (n - 1 - s).descFactorial (k - 1 - j.1) ≤ (n - 1 - s) ^ (k - 1 - j.1) :=
        Nat.descFactorial_le_pow _ _
      have h2 : (n - 1 - s) ^ (k - 1 - j.1) ≤ n ^ (k - 1 - j.1) :=
        Nat.pow_le_pow_left (by omega) _
      exact_mod_cast le_trans h1 h2
    have hA_err : |A - z ^ j.1| ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
      dsimp only [A, z]; rw [div_pow, ← sub_div, abs_div, abs_of_pos (pow_pos hn_pos _)]
      have h1 := descFactorial_sub_pow_abs_le s j.1
      have h2 : (j.1 : ℝ) ^ 2 * (s : ℝ) ^ (j.1 - 1) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (j.1 - 1) := by
        refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_of_lt j.isLt) 2)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_of_lt hs) _) (by positivity) (by positivity)
      cases hj : j.1 with
      | zero => simp [hj]; positivity
      | succ j' =>
        rw [hj] at h1 h2
        simp only [Nat.add_sub_cancel] at h1 h2
        rw [div_le_div_iff₀ (pow_pos hn_pos _) hn_pos, pow_succ]
        calc |(s.descFactorial (j' + 1) : ℝ) - (s : ℝ) ^ (j' + 1)| * (n : ℝ)
            ≤ ((k : ℝ) ^ 2 * (n : ℝ) ^ j') * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt hn_pos)
          _ = (k : ℝ) ^ 2 * ((n : ℝ) ^ j' * (n : ℝ)) := by ring
    have hB_err : |B - (1 - z) ^ (k - 1 - j.1)| ≤ (2 * (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) := by
      -- Compare `B` with `((n - 1 - s) / n)^(k - 1 - j)` and then with `((n - s) / n)^(k - 1 - j) = (1 - z)^(k - 1 - j)`!
      set r : ℕ := k - 1 - j.1
      set w : ℝ := ((n - 1 - s : ℕ) : ℝ) / (n : ℝ)
      have hBw : |B - w ^ r| ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
        dsimp only [B, w, r]; rw [div_pow, ← sub_div, abs_div, abs_of_pos (pow_pos hn_pos _)]
        have h1 := descFactorial_sub_pow_abs_le (n - 1 - s) (k - 1 - j.1)
        have h2 : ((k - 1 - j.1 : ℕ) : ℝ) ^ 2 * ((n - 1 - s : ℕ) : ℝ) ^ ((k - 1 - j.1) - 1) ≤
            (k : ℝ) ^ 2 * (n : ℝ) ^ ((k - 1 - j.1) - 1) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k - 1 - j.1 ≤ k)) 2)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n - 1 - s ≤ n)) _)
            (by positivity) (by positivity)
        cases hr : k - 1 - j.1 with
        | zero => simp [hr]; positivity
        | succ r' =>
          rw [hr] at h1 h2
          simp only [Nat.add_sub_cancel] at h1 h2
          rw [div_le_div_iff₀ (pow_pos hn_pos _) hn_pos, pow_succ]
          calc |(((n - 1 - s).descFactorial (r' + 1) : ℝ) - ((n - 1 - s : ℕ) : ℝ) ^ (r' + 1))| * (n : ℝ)
              ≤ ((k : ℝ) ^ 2 * (n : ℝ) ^ r') * (n : ℝ) :=
                mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt hn_pos)
            _ = (k : ℝ) ^ 2 * ((n : ℝ) ^ r' * (n : ℝ)) := by ring
      have hwz : |w ^ r - (1 - z) ^ r| ≤ (k : ℝ) / (n : ℝ) := by
        have h1z_eq : 1 - z = w + 1 / (n : ℝ) := by
          dsimp only [z, w]
          have hsub : ((n - 1 - s : ℕ) : ℝ) = (n : ℝ) - 1 - (s : ℝ) := by
            have : s + 1 ≤ n := by omega
            have h1 : n - 1 - s = n - (s + 1) := by omega
            rw [h1, Nat.cast_sub this]; push_cast; ring
          rw [hsub]; field_simp; ring
        have hw0 : 0 ≤ w := by dsimp only [w]; positivity
        have h1z1 : 1 - z ≤ 1 := by
          have hz0 : 0 ≤ z := by dsimp only [z]; positivity
          linarith
        have hw_le : w ≤ 1 - z := by linarith [show 0 ≤ 1 / (n : ℝ) by positivity]
        -- `0 ≤ (1 - z)^r - w^r ≤ r * ((1 - z) - w) = r / n`!
        have hpow_diff : ∀ (u v : ℝ) (m : ℕ), 0 ≤ u → u ≤ v → v ≤ 1 →
            v ^ m - u ^ m ≤ (m : ℝ) * (v - u) := by
          intro u v m hu huv hv1
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, pow_succ]
            have hsplit : v ^ m * v - u ^ m * u = (v ^ m - u ^ m) * v + u ^ m * (v - u) := by ring
            rw [hsplit]
            have h1 : (v ^ m - u ^ m) * v ≤ (m : ℝ) * (v - u) * 1 :=
              mul_le_mul ihm hv1 (by linarith) (by positivity)
            have h2 : u ^ m * (v - u) ≤ 1 * (v - u) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hu (le_trans huv hv1)) (by linarith)
            push_cast; linarith
        have hge : w ^ r ≤ (1 - z) ^ r := pow_le_pow_left₀ hw0 hw_le r
        have hle := hpow_diff w (1 - z) r hw0 hw_le h1z1
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        have hr_le : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by dsimp only [r]; omega : r ≤ k)
        calc (1 - z) ^ r - w ^ r ≤ (r : ℝ) * (1 - z - w) := hle
          _ = (r : ℝ) / (n : ℝ) := by rw [h1z_eq]; ring
          _ ≤ (k : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hr_le (le_of_lt hn_pos)
      calc |B - (1 - z) ^ r| ≤ |B - w ^ r| + |w ^ r - (1 - z) ^ r| := abs_sub_le B (w ^ r) ((1 - z) ^ r)
        _ ≤ (k : ℝ) ^ 2 / (n : ℝ) + (k : ℝ) / (n : ℝ) := add_le_add hBw hwz
        _ ≤ (2 * (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (k : ℝ)]) (le_of_lt hn_pos)
    have hD_err : |D - 1| ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
      dsimp only [D]
      have h1 := descFactorial_sub_pow_abs_le n k
      have hrew : (n.descFactorial k : ℝ) / (n : ℝ) ^ k - 1 =
          ((n.descFactorial k : ℝ) - (n : ℝ) ^ k) / (n : ℝ) ^ k := by
        have hne : (n : ℝ) ^ k ≠ 0 := ne_of_gt (pow_pos hn_pos k)
        field_simp
      rw [hrew, abs_div, abs_of_pos (pow_pos hn_pos k)]
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel] at h1
        rw [div_le_div_iff₀ (pow_pos hn_pos _) hn_pos, pow_succ]
        calc |(n.descFactorial (k' + 1) : ℝ) - (n : ℝ) ^ (k' + 1)| * (n : ℝ)
            ≤ (((k' + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ k') * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
          _ = ((k' + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) ^ k' * (n : ℝ)) := by ring
    have hD_ge_half : (1 / 2 : ℝ) ≤ D := by
      have hkn2 : 2 * (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 * k ^ 2 ≤ n by omega)
      have hdiv : (k : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
      linarith [(abs_le.mp hD_err).1]
    -- Combine: `|A * B / D - z^j * (1 - z)^(k-1-j)| ≤ |A * B - z^j (1-z)^(k-1-j)| / D + |1 - D| / D`
    have hz_bound : 0 ≤ z ^ j.1 ∧ z ^ j.1 ≤ 1 :=
      ⟨by dsimp only [z]; positivity, pow_le_one₀ (by dsimp only [z]; positivity)
        (by dsimp only [z]; rw [div_le_one hn_pos]; exact_mod_cast le_of_lt hs)⟩
    have h1z_bound : 0 ≤ (1 - z) ^ (k - 1 - j.1) ∧ (1 - z) ^ (k - 1 - j.1) ≤ 1 := by
      have hz0 : 0 ≤ z := by dsimp only [z]; positivity
      have hz1 : z ≤ 1 := by dsimp only [z]; rw [div_le_one hn_pos]; exact_mod_cast le_of_lt hs
      exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
    have hAB_err : |A * B - z ^ j.1 * (1 - z) ^ (k - 1 - j.1)| ≤ (3 * (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) := by
      have hsplit : A * B - z ^ j.1 * (1 - z) ^ (k - 1 - j.1) =
          (A - z ^ j.1) * B + z ^ j.1 * (B - (1 - z) ^ (k - 1 - j.1)) := by ring
      rw [hsplit]
      calc |(A - z ^ j.1) * B + z ^ j.1 * (B - (1 - z) ^ (k - 1 - j.1))|
          ≤ |(A - z ^ j.1) * B| + |z ^ j.1 * (B - (1 - z) ^ (k - 1 - j.1))| := abs_add_le _ _
        _ = |A - z ^ j.1| * B + z ^ j.1 * |B - (1 - z) ^ (k - 1 - j.1)| := by
            simp only [abs_mul, abs_of_nonneg hB_bound.1, abs_of_nonneg hz_bound.1]
        _ ≤ |A - z ^ j.1| * 1 + 1 * |B - (1 - z) ^ (k - 1 - j.1)| := by
            have h1 := mul_le_mul_of_nonneg_left hB_bound.2 (abs_nonneg (A - z ^ j.1))
            have h2 := mul_le_mul_of_nonneg_right hz_bound.2 (abs_nonneg (B - (1 - z) ^ (k - 1 - j.1)))
            exact add_le_add h1 h2
        _ ≤ (k : ℝ) ^ 2 / (n : ℝ) + (2 * (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) := by linarith
        _ = (3 * (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) := by ring
    have hD_pos : 0 < D := by linarith
    have hfrac_err : |A * B / D - z ^ j.1 * (1 - z) ^ (k - 1 - j.1)| ≤
        (8 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) / (n : ℝ) := by
      have hsplit : A * B / D - z ^ j.1 * (1 - z) ^ (k - 1 - j.1) =
          ((A * B - z ^ j.1 * (1 - z) ^ (k - 1 - j.1)) + z ^ j.1 * (1 - z) ^ (k - 1 - j.1) * (1 - D)) / D := by
        have hDne : D ≠ 0 := ne_of_gt hD_pos
        field_simp; ring
      rw [hsplit, abs_div, abs_of_pos hD_pos]
      have hnum : |(A * B - z ^ j.1 * (1 - z) ^ (k - 1 - j.1)) + z ^ j.1 * (1 - z) ^ (k - 1 - j.1) * (1 - D)| ≤
          (4 * (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) := by
        calc |(A * B - z ^ j.1 * (1 - z) ^ (k - 1 - j.1)) + z ^ j.1 * (1 - z) ^ (k - 1 - j.1) * (1 - D)|
            ≤ |A * B - z ^ j.1 * (1 - z) ^ (k - 1 - j.1)| + |z ^ j.1 * (1 - z) ^ (k - 1 - j.1)| * |1 - D| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ (3 * (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) + 1 * ((k : ℝ) ^ 2 / (n : ℝ)) := by
              have hprod1 : |z ^ j.1 * (1 - z) ^ (k - 1 - j.1)| ≤ 1 := by
                rw [abs_of_nonneg (mul_nonneg hz_bound.1 h1z_bound.1)]
                nlinarith [hz_bound.2, h1z_bound.2, hz_bound.1, h1z_bound.1]
              have h1D : |1 - D| ≤ (k : ℝ) ^ 2 / (n : ℝ) := by rwa [abs_sub_comm]
              have := mul_le_mul hprod1 h1D (abs_nonneg _) (by norm_num)
              linarith
          _ = (4 * (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) := by ring
      calc |(A * B - z ^ j.1 * (1 - z) ^ (k - 1 - j.1)) + z ^ j.1 * (1 - z) ^ (k - 1 - j.1) * (1 - D)| / D
          ≤ ((4 * (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ)) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hD_ge_half
        _ = (8 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) / (n : ℝ) := by ring
    rw [hlhs]
    dsimp only [g]
    have hrew : (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * (A * B) / D -
        (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * z ^ j.1 * (1 - z) ^ (k - 1 - j.1) =
        ((k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ)) * (A * B / D - z ^ j.1 * (1 - z) ^ (k - 1 - j.1)) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ))]
    have hch_le : (Nat.choose (k - 1) j.1 : ℝ) ≤ (2 : ℝ) ^ k := by
      have h1 : Nat.choose (k - 1) j.1 ≤ 2 ^ (k - 1) := by
        calc Nat.choose (k - 1) j.1 ≤ ∑ r ∈ Finset.range k, Nat.choose (k - 1) r :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
          _ = 2 ^ (k - 1) := by rw [show k = (k - 1) + 1 by omega]; exact Nat.sum_range_choose (k - 1)
      have h2 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1)
      exact_mod_cast le_trans h1 h2
    calc (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * |A * B / D - z ^ j.1 * (1 - z) ^ (k - 1 - j.1)|
        ≤ ((k : ℝ) * (2 : ℝ) ^ k) * ((8 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) / (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hch_le (Nat.cast_nonneg k)) hfrac_err (abs_nonneg _) (by positivity)
      _ ≤ C_g / (n : ℝ) := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
          dsimp only [C_g]
          have h1 : 8 * (k : ℝ) ^ 2 + 2 * (k : ℝ) ≤ 16 * (k : ℝ) ^ 2 + 16 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- Step 2: Lipschitz property of `g j` on `[0, 1]` and comparison with Riemann sum!
  obtain ⟨C_g, hCg_pos, hgunif⟩ := hg_unif
  have hg_lip : ∀ (j : Fin k) (z1 z2 : ℝ), 0 ≤ z1 → z1 ≤ 1 → 0 ≤ z2 → z2 ≤ 1 →
      |g j z1 - g j z2| ≤ (k : ℝ) ^ 2 * (2 : ℝ) ^ k * |z1 - z2| := by
    intro j z1 z2 hz10 hz11 hz20 hz21
    have hpow_lip : ∀ (r : ℕ) (u v : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        |u ^ r - v ^ r| ≤ (r : ℝ) * |u - v| := by
      intro r u v hu0 hu1 hv0 hv1
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ, pow_succ, show u ^ r * u - v ^ r * v = (u ^ r - v ^ r) * u + v ^ r * (u - v) by ring]
        calc |(u ^ r - v ^ r) * u + v ^ r * (u - v)|
            ≤ |(u ^ r - v ^ r) * u| + |v ^ r * (u - v)| := abs_add_le _ _
          _ = |u ^ r - v ^ r| * u + v ^ r * |u - v| := by
              simp only [abs_mul, abs_of_nonneg hu0, abs_of_nonneg (pow_nonneg hv0 r)]
          _ ≤ ((r : ℝ) * |u - v|) * 1 + 1 * |u - v| := by
              have h1 := mul_le_mul ihr hu1 hu0 (by positivity)
              have h2 := mul_le_mul_of_nonneg_right (pow_le_one₀ hv0 hv1 (n := r)) (abs_nonneg (u - v))
              exact add_le_add h1 h2
          _ = ((r + 1 : ℕ) : ℝ) * |u - v| := by push_cast; ring
    dsimp only [g]
    have hch_le : (Nat.choose (k - 1) j.1 : ℝ) ≤ (2 : ℝ) ^ k := by
      have h1 : Nat.choose (k - 1) j.1 ≤ 2 ^ (k - 1) := by
        calc Nat.choose (k - 1) j.1 ≤ ∑ r ∈ Finset.range k, Nat.choose (k - 1) r :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
          _ = 2 ^ (k - 1) := by rw [show k = (k - 1) + 1 by omega]; exact Nat.sum_range_choose (k - 1)
      exact_mod_cast le_trans h1 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))
    have hsplit : (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * z1 ^ j.1 * (1 - z1) ^ (k - 1 - j.1) -
        (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * z2 ^ j.1 * (1 - z2) ^ (k - 1 - j.1) =
        ((k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ)) *
          ((z1 ^ j.1 - z2 ^ j.1) * (1 - z1) ^ (k - 1 - j.1) +
           z2 ^ j.1 * ((1 - z1) ^ (k - 1 - j.1) - (1 - z2) ^ (k - 1 - j.1))) := by ring
    rw [hsplit, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ))]
    have hprod_err : |(z1 ^ j.1 - z2 ^ j.1) * (1 - z1) ^ (k - 1 - j.1) +
        z2 ^ j.1 * ((1 - z1) ^ (k - 1 - j.1) - (1 - z2) ^ (k - 1 - j.1))| ≤ (k : ℝ) * |z1 - z2| := by
      have h1 := hpow_lip j.1 z1 z2 hz10 hz11 hz20 hz21
      have h2 := hpow_lip (k - 1 - j.1) (1 - z1) (1 - z2) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show (1 - z1) - (1 - z2) = -(z1 - z2) by ring, abs_neg] at h2
      have h3 : (j.1 : ℝ) + ((k - 1 - j.1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        have : j.1 + (k - 1 - j.1) ≤ k := by have := j.isLt; omega
        exact_mod_cast this
      calc |(z1 ^ j.1 - z2 ^ j.1) * (1 - z1) ^ (k - 1 - j.1) +
              z2 ^ j.1 * ((1 - z1) ^ (k - 1 - j.1) - (1 - z2) ^ (k - 1 - j.1))|
          ≤ |(z1 ^ j.1 - z2 ^ j.1) * (1 - z1) ^ (k - 1 - j.1)| +
            |z2 ^ j.1 * ((1 - z1) ^ (k - 1 - j.1) - (1 - z2) ^ (k - 1 - j.1))| := abs_add_le _ _
        _ = |z1 ^ j.1 - z2 ^ j.1| * (1 - z1) ^ (k - 1 - j.1) +
            z2 ^ j.1 * |(1 - z1) ^ (k - 1 - j.1) - (1 - z2) ^ (k - 1 - j.1)| := by
            simp only [abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hz11) _),
              abs_of_nonneg (pow_nonneg hz20 _)]
        _ ≤ ((j.1 : ℝ) * |z1 - z2|) * 1 + 1 * (((k - 1 - j.1 : ℕ) : ℝ) * |z1 - z2|) := by
            have ha := mul_le_mul h1 (pow_le_one₀ (sub_nonneg.mpr hz11) (by linarith) (n := k - 1 - j.1))
              (pow_nonneg (sub_nonneg.mpr hz11) _) (by positivity)
            have hb := mul_le_mul (pow_le_one₀ hz20 hz21 (n := j.1)) h2 (abs_nonneg _) (by norm_num)
            exact add_le_add ha hb
        _ = ((j.1 : ℝ) + ((k - 1 - j.1 : ℕ) : ℝ)) * |z1 - z2| := by ring
        _ ≤ (k : ℝ) * |z1 - z2| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    calc (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) *
          |(z1 ^ j.1 - z2 ^ j.1) * (1 - z1) ^ (k - 1 - j.1) +
           z2 ^ j.1 * ((1 - z1) ^ (k - 1 - j.1) - (1 - z2) ^ (k - 1 - j.1))|
        ≤ ((k : ℝ) * (2 : ℝ) ^ k) * ((k : ℝ) * |z1 - z2|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hch_le (Nat.cast_nonneg k)) hprod_err (abs_nonneg _) (by positivity)
      _ = (k : ℝ) ^ 2 * (2 : ℝ) ^ k * |z1 - z2| := by ring
  -- Step 3: Compare `n * ∑_t (pHit n k t)^2` with the Riemann sum
  -- `R(n) := (k^2 / 2) * (1 + (1 / n) * ∑_{m ∈ range n} (1 - 2 * m / n)^(2 * (k - 1)))`!
  let Rsum : ℕ → ℝ := fun n =>
    (k : ℝ) ^ 2 / 2 * (1 + (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))
  have hR_tendsto : Filter.Tendsto Rsum Filter.atTop
      (nhds ((k : ℝ) ^ 2 / 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))) := by
    have h1 := riemann_sum_even_pow_tendsto (k - 1)
    have h2 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    rw [h2] at h1
    exact (tendsto_const_nhds.add h1).const_mul ((k : ℝ) ^ 2 / 2)
  -- Show `|n * ∑_t (pHit n k t)^2 - Rsum n| ≤ C_tot / n` for all `n ≥ 2 * k^2 + 2 * k + 4`!
  have hdiff_bound : ∃ C_tot > 0, ∀ (n : ℕ), 2 * k ^ 2 + 2 * k + 4 ≤ n →
      |(n : ℝ) * ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2 - Rsum n| ≤ C_tot / (n : ℝ) := by
    let C_p : ℝ := (k : ℝ) * (C_g + (k : ℝ) ^ 3 * (2 : ℝ) ^ k)
    let C_tot : ℝ := 4 * (k : ℝ) ^ 2 * C_p + 4 * (k : ℝ) ^ 5 + 4 * (k : ℝ) ^ 3 + 1
    refine ⟨C_tot, by positivity, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkn : k ≤ n := by nlinarith
    have hn_g : 2 * k ^ 2 + 2 ≤ n := by omega
    -- For every interior `m` with `m + k < n`:
    -- `|(n * pHit n k (2*m)) - (k/2)*(1 + (1 - 2*m/n)^(k-1))| ≤ C_p / n`
    -- `|(n * pHit n k (2*m+1)) - (k/2)*(1 - (1 - 2*m/n)^(k-1))| ≤ C_p / n`
    have h_even_odd : ∀ (m : ℕ) (hm : m + k < n),
        |(n : ℝ) * pHit n k ⟨2 * m, by omega⟩ - (k : ℝ) / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (k - 1))| ≤
          C_p / (n : ℝ) ∧
        |(n : ℝ) * pHit n k ⟨2 * m + 1, by omega⟩ - (k : ℝ) / 2 * (1 - (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (k - 1))| ≤
          C_p / (n : ℝ) := by
      intro m hm
      have hpar := binom_parity_sums k hk ((m : ℝ) / (n : ℝ))
      have harg : 1 - 2 * ((m : ℝ) / (n : ℝ)) = 1 - 2 * (m : ℝ) / (n : ℝ) := by ring
      rw [harg] at hpar
      constructor
      · -- Even `t = 2 * m`
        rw [pHit_eq_rank_sum, Finset.mul_sum, ← hpar.1, ← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hterm : ∀ j : Fin k,
            |(n : ℝ) * (if h : (2 * m + j.1) % 2 = 0 ∧ (2 * m + j.1) / 2 < n
              then ((Nat.choose ((2 * m + j.1) / 2) j.1 *
                     Nat.choose (n - 1 - (2 * m + j.1) / 2) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ)
              else 0) -
              (if j.1 % 2 = 0 then g j ((m : ℝ) / (n : ℝ)) else 0)| ≤
            (C_g + (k : ℝ) ^ 3 * (2 : ℝ) ^ k) / (n : ℝ) := by
          intro j
          by_cases hj : j.1 % 2 = 0
          · have hcond : (2 * m + j.1) % 2 = 0 ∧ (2 * m + j.1) / 2 < n := ⟨by omega, by have := j.isLt; omega⟩
            rw [dif_pos hcond, if_pos hj, ← mul_div_assoc]
            set s : ℕ := (2 * m + j.1) / 2
            have hs_lt : s < n := hcond.2
            have h1 := hgunif n hn_g j s hs_lt
            have h2 := hg_lip j ((s : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ))
              (by positivity) (by rw [div_le_one hn_pos]; exact_mod_cast le_of_lt hs_lt)
              (by positivity) (by rw [div_le_one hn_pos]; exact_mod_cast (by omega : m ≤ n))
            have hsm : |(s : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ)| ≤ (k : ℝ) / (n : ℝ) := by
              rw [← sub_div, abs_div, abs_of_pos hn_pos]
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
              have hs_ge : m ≤ s := by dsimp only [s]; omega
              have hs_le : s ≤ m + k := by dsimp only [s]; have := j.isLt; omega
              have hms : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
              rw [abs_of_nonneg (by linarith)]
              have : (s : ℝ) ≤ (m : ℝ) + (k : ℝ) := by exact_mod_cast hs_le
              linarith
            have h3 := le_trans h2 (mul_le_mul_of_nonneg_left hsm (by positivity))
            have htri := abs_sub_le
              ((n : ℝ) * ((Nat.choose s j.1 * Nat.choose (n - 1 - s) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ))
              (g j ((s : ℝ) / (n : ℝ))) (g j ((m : ℝ) / (n : ℝ)))
            have h4 : (k : ℝ) ^ 2 * (2 : ℝ) ^ k * ((k : ℝ) / (n : ℝ)) = (k : ℝ) ^ 3 * (2 : ℝ) ^ k / (n : ℝ) := by ring
            linarith [htri, h1, h3, h4, show C_g / (n : ℝ) + (k : ℝ) ^ 3 * (2 : ℝ) ^ k / (n : ℝ) =
              (C_g + (k : ℝ) ^ 3 * (2 : ℝ) ^ k) / (n : ℝ) by ring]
          · have hcond : ¬((2 * m + j.1) % 2 = 0 ∧ (2 * m + j.1) / 2 < n) := by omega
            rw [dif_neg hcond, if_neg hj]; simp only [mul_zero, sub_self, abs_zero]; positivity
        calc ∑ j : Fin k, |(n : ℝ) * (if h : (2 * m + j.1) % 2 = 0 ∧ (2 * m + j.1) / 2 < n
                then ((Nat.choose ((2 * m + j.1) / 2) j.1 *
                       Nat.choose (n - 1 - (2 * m + j.1) / 2) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ)
                else 0) -
                (if j.1 % 2 = 0 then (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ j.1 *
                  (1 - (m : ℝ) / (n : ℝ)) ^ (k - 1 - j.1) else 0)|
            ≤ ∑ _j : Fin k, ((C_g + (k : ℝ) ^ 3 * (2 : ℝ) ^ k) / (n : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
          _ = C_p / (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [C_p]; ring
      · -- Odd `t = 2 * m + 1`
        rw [pHit_eq_rank_sum, Finset.mul_sum, ← hpar.2, ← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hterm : ∀ j : Fin k,
            |(n : ℝ) * (if h : (2 * m + 1 + j.1) % 2 = 0 ∧ (2 * m + 1 + j.1) / 2 < n
              then ((Nat.choose ((2 * m + 1 + j.1) / 2) j.1 *
                     Nat.choose (n - 1 - (2 * m + 1 + j.1) / 2) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ)
              else 0) -
              (if j.1 % 2 = 1 then g j ((m : ℝ) / (n : ℝ)) else 0)| ≤
            (C_g + (k : ℝ) ^ 3 * (2 : ℝ) ^ k) / (n : ℝ) := by
          intro j
          by_cases hj : j.1 % 2 = 1
          · have hcond : (2 * m + 1 + j.1) % 2 = 0 ∧ (2 * m + 1 + j.1) / 2 < n := ⟨by omega, by have := j.isLt; omega⟩
            rw [dif_pos hcond, if_pos hj, ← mul_div_assoc]
            set s : ℕ := (2 * m + 1 + j.1) / 2
            have hs_lt : s < n := hcond.2
            have h1 := hgunif n hn_g j s hs_lt
            have h2 := hg_lip j ((s : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ))
              (by positivity) (by rw [div_le_one hn_pos]; exact_mod_cast le_of_lt hs_lt)
              (by positivity) (by rw [div_le_one hn_pos]; exact_mod_cast (by omega : m ≤ n))
            have hsm : |(s : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ)| ≤ (k : ℝ) / (n : ℝ) := by
              rw [← sub_div, abs_div, abs_of_pos hn_pos]
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
              have hs_ge : m ≤ s := by dsimp only [s]; omega
              have hs_le : s ≤ m + k := by dsimp only [s]; have := j.isLt; omega
              rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hs_ge))]
              have : (s : ℝ) ≤ (m : ℝ) + (k : ℝ) := by exact_mod_cast hs_le
              linarith
            have h3 := le_trans h2 (mul_le_mul_of_nonneg_left hsm (by positivity))
            have htri := abs_sub_le
              ((n : ℝ) * ((Nat.choose s j.1 * Nat.choose (n - 1 - s) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ))
              (g j ((s : ℝ) / (n : ℝ))) (g j ((m : ℝ) / (n : ℝ)))
            have h4 : (k : ℝ) ^ 2 * (2 : ℝ) ^ k * ((k : ℝ) / (n : ℝ)) = (k : ℝ) ^ 3 * (2 : ℝ) ^ k / (n : ℝ) := by ring
            linarith [htri, h1, h3, h4, show C_g / (n : ℝ) + (k : ℝ) ^ 3 * (2 : ℝ) ^ k / (n : ℝ) =
              (C_g + (k : ℝ) ^ 3 * (2 : ℝ) ^ k) / (n : ℝ) by ring]
          · have hcond : ¬((2 * m + 1 + j.1) % 2 = 0 ∧ (2 * m + 1 + j.1) / 2 < n) := by omega
            rw [dif_neg hcond, if_neg hj]; simp only [mul_zero, sub_self, abs_zero]; positivity
        calc ∑ j : Fin k, |(n : ℝ) * (if h : (2 * m + 1 + j.1) % 2 = 0 ∧ (2 * m + 1 + j.1) / 2 < n
                then ((Nat.choose ((2 * m + 1 + j.1) / 2) j.1 *
                       Nat.choose (n - 1 - (2 * m + 1 + j.1) / 2) (k - 1 - j.1) : ℕ) : ℝ) / (Nat.choose n k : ℝ)
                else 0) -
                (if j.1 % 2 = 1 then (k : ℝ) * (Nat.choose (k - 1) j.1 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ j.1 *
                  (1 - (m : ℝ) / (n : ℝ)) ^ (k - 1 - j.1) else 0)|
            ≤ ∑ _j : Fin k, ((C_g + (k : ℝ) ^ 3 * (2 : ℝ) ^ k) / (n : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
          _ = C_p / (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [C_p]; ring
    -- Split `∑_{t : Fin (2n - k)} n * (pHit n k t)^2` into `t < 2*(n - k)` (paired by `m < n - k`) and tail `t ≥ 2*(n - k)`!
    let pEven : ℕ → ℝ := fun m => if hm : 2 * m < 2 * n - k then (n : ℝ) * pHit n k ⟨2 * m, hm⟩ else 0
    let pOdd : ℕ → ℝ := fun m => if hm : 2 * m + 1 < 2 * n - k then (n : ℝ) * pHit n k ⟨2 * m + 1, hm⟩ else 0
    have hsplit_t : (n : ℝ) * ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2 =
        (1 / (n : ℝ)) * (∑ m ∈ Finset.range (n - k), (pEven m ^ 2 + pOdd m ^ 2)) +
        (1 / (n : ℝ)) * (∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1),
          ((n : ℝ) * pHit n k t) ^ 2) := by
      have hrew_all : (n : ℝ) * ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2 =
          (1 / (n : ℝ)) * ∑ t : Fin (2 * n - k), ((n : ℝ) * pHit n k t) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by field_simp
      rw [hrew_all, ← mul_add]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * n - k)))
        (fun t => t.1 < 2 * (n - k))]
      congr 1
      · -- Bijection between `{t : t.1 < 2*(n - k)}` and `range (n - k) × Bool`
        have hpair : ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => t.1 < 2 * (n - k)),
            ((n : ℝ) * pHit n k t) ^ 2 =
            ∑ m ∈ Finset.range (n - k), (pEven m ^ 2 + pOdd m ^ 2) := by
          rw [Finset.sum_add_distrib]
          have hdisj : Disjoint
              (Finset.univ.filter (fun t : Fin (2 * n - k) => t.1 < 2 * (n - k) ∧ t.1 % 2 = 0))
              (Finset.univ.filter (fun t : Fin (2 * n - k) => t.1 < 2 * (n - k) ∧ t.1 % 2 = 1)) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            rw [Finset.mem_filter] at h1 h2; omega
          have hunion : Finset.univ.filter (fun t : Fin (2 * n - k) => t.1 < 2 * (n - k)) =
              Finset.univ.filter (fun t : Fin (2 * n - k) => t.1 < 2 * (n - k) ∧ t.1 % 2 = 0) ∪
              Finset.univ.filter (fun t : Fin (2 * n - k) => t.1 < 2 * (n - k) ∧ t.1 % 2 = 1) := by
            ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hunion, Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_bij (fun t _ => t.1 / 2)
              (fun t ht => by rw [Finset.mem_filter] at ht; exact Finset.mem_range.mpr (by omega))
              (fun t1 h1 t2 h2 heq => by rw [Finset.mem_filter] at h1 h2; exact Fin.ext (by omega))
              (fun m hm => ⟨⟨2 * m, by rw [Finset.mem_range] at hm; omega⟩,
                by rw [Finset.mem_filter]; rw [Finset.mem_range] at hm; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
                by dsimp; omega⟩)
              (fun t ht => by
                rw [Finset.mem_filter] at ht
                have hlt : 2 * (t.1 / 2) < 2 * n - k := by omega
                dsimp only [pEven]; rw [dif_pos hlt]
                have hteq : (⟨2 * (t.1 / 2), hlt⟩ : Fin (2 * n - k)) = t := Fin.ext (by dsimp; omega)
                rw [hteq])
          · refine Finset.sum_bij (fun t _ => t.1 / 2)
              (fun t ht => by rw [Finset.mem_filter] at ht; exact Finset.mem_range.mpr (by omega))
              (fun t1 h1 t2 h2 heq => by rw [Finset.mem_filter] at h1 h2; exact Fin.ext (by omega))
              (fun m hm => ⟨⟨2 * m + 1, by rw [Finset.mem_range] at hm; omega⟩,
                by rw [Finset.mem_filter]; rw [Finset.mem_range] at hm; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
                by dsimp; omega⟩)
              (fun t ht => by
                rw [Finset.mem_filter] at ht
                have hlt : 2 * (t.1 / 2) + 1 < 2 * n - k := by omega
                dsimp only [pOdd]; rw [dif_pos hlt]
                have hteq : (⟨2 * (t.1 / 2) + 1, hlt⟩ : Fin (2 * n - k)) = t := Fin.ext (by dsimp; omega)
                rw [hteq])
        exact hpair
      · refine Finset.sum_congr (by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]) (fun _ _ => rfl)
    -- Rewrite `Rsum n` as `(1 / n) * ∑_{m ∈ range n} (k^2 / 2) * (1 + (1 - 2m/n)^(2(k-1)))`
    have hR_rew : Rsum n =
        (1 / (n : ℝ)) * ∑ m ∈ Finset.range (n - k),
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))) +
        (1 / (n : ℝ)) * ∑ m ∈ Finset.Ico (n - k) n,
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))) := by
      have h1 : Rsum n = (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))) := by
        dsimp only [Rsum]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        field_simp
      rw [h1, ← mul_add]
      congr 1
      have hdisj : Disjoint (Finset.range (n - k)) (Finset.Ico (n - k) n) := by
        rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have hunion : Finset.range (n - k) ∪ Finset.Ico (n - k) n = Finset.range n := by
        ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← Finset.sum_union hdisj, hunion]
    -- Bound the main sum difference over `m ∈ Finset.range (n - k)`
    have hmain_diff : |(1 / (n : ℝ)) * ∑ m ∈ Finset.range (n - k),
        ((pEven m ^ 2 + pOdd m ^ 2) -
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))))| ≤
        4 * (k : ℝ) ^ 2 * C_p / (n : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
      have hterm : ∀ m ∈ Finset.range (n - k),
          |(pEven m ^ 2 + pOdd m ^ 2) -
            ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1))))| ≤
          4 * (k : ℝ) ^ 2 * C_p / (n : ℝ) := by
        intro m hm
        rw [Finset.mem_range] at hm
        have hm' : m + k < n := by omega
        have hm2e : 2 * m < 2 * n - k := by omega
        have hm2o : 2 * m + 1 < 2 * n - k := by omega
        have ⟨he, ho⟩ := h_even_odd m hm'
        set u : ℝ := (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (k - 1)
        have hu_abs : |u| ≤ 1 := by
          dsimp only [u]; rw [abs_pow]
          refine pow_le_one₀ (abs_nonneg _) ?_
          rw [abs_le]
          have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
          have hdiv : 2 * (m : ℝ) / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hn_pos]; linarith
          constructor <;> linarith [show 0 ≤ 2 * (m : ℝ) / (n : ℝ) by positivity]
        set a1 : ℝ := (n : ℝ) * pHit n k ⟨2 * m, hm2e⟩
        set b1 : ℝ := (k : ℝ) / 2 * (1 + u)
        set a2 : ℝ := (n : ℝ) * pHit n k ⟨2 * m + 1, hm2o⟩
        set b2 : ℝ := (k : ℝ) / 2 * (1 - u)
        have hpEven_eq : pEven m = a1 := by dsimp only [pEven, a1]; rw [dif_pos hm2e]
        have hpOdd_eq : pOdd m = a2 := by dsimp only [pOdd, a2]; rw [dif_pos hm2o]
        rw [hpEven_eq, hpOdd_eq]
        have ha1_le : a1 ≤ (k : ℝ) ^ 2 := by
          have := pHit_le n k hk hkn ⟨2 * m, hm2e⟩
          have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hn_pos)
          have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          dsimp only [a1]; linarith [show (n : ℝ) * ((k : ℝ) ^ 2 / (n : ℝ)) = (k : ℝ) ^ 2 by field_simp]
        have ha2_le : a2 ≤ (k : ℝ) ^ 2 := by
          have := pHit_le n k hk hkn ⟨2 * m + 1, hm2o⟩
          have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hn_pos)
          have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          dsimp only [a2]; linarith [show (n : ℝ) * ((k : ℝ) ^ 2 / (n : ℝ)) = (k : ℝ) ^ 2 by field_simp]
        have ha1_nn : 0 ≤ a1 := mul_nonneg (le_of_lt hn_pos) (pHit_nonneg _ _ _)
        have ha2_nn : 0 ≤ a2 := mul_nonneg (le_of_lt hn_pos) (pHit_nonneg _ _ _)
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hb1_bound : 0 ≤ b1 ∧ b1 ≤ (k : ℝ) ^ 2 := by
          dsimp only [b1]
          have h1u : 0 ≤ 1 + u ∧ 1 + u ≤ 2 := by have := abs_le.mp hu_abs; constructor <;> linarith
          constructor <;> nlinarith
        have hb2_bound : 0 ≤ b2 ∧ b2 ≤ (k : ℝ) ^ 2 := by
          dsimp only [b2]
          have h1u : 0 ≤ 1 - u ∧ 1 - u ≤ 2 := by have := abs_le.mp hu_abs; constructor <;> linarith
          constructor <;> nlinarith
        have hid : b1 ^ 2 + b2 ^ 2 = (k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1))) := by
          dsimp only [b1, b2, u]
          rw [show (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)) = ((1 - 2 * (m : ℝ) / (n : ℝ)) ^ (k - 1)) ^ 2 by
            rw [mul_comm 2 (k - 1), pow_mul]]
          ring
        rw [← hid, show (a1 ^ 2 + a2 ^ 2) - (b1 ^ 2 + b2 ^ 2) = (a1 - b1) * (a1 + b1) + (a2 - b2) * (a2 + b2) by ring]
        calc |(a1 - b1) * (a1 + b1) + (a2 - b2) * (a2 + b2)|
            ≤ |(a1 - b1) * (a1 + b1)| + |(a2 - b2) * (a2 + b2)| := abs_add_le _ _
          _ = |a1 - b1| * (a1 + b1) + |a2 - b2| * (a2 + b2) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg ha1_nn hb1_bound.1),
                abs_of_nonneg (add_nonneg ha2_nn hb2_bound.1)]
          _ ≤ (C_p / (n : ℝ)) * (2 * (k : ℝ) ^ 2) + (C_p / (n : ℝ)) * (2 * (k : ℝ) ^ 2) := by
              have h1 := mul_le_mul he (by linarith : a1 + b1 ≤ 2 * (k : ℝ) ^ 2) (by linarith) (by positivity)
              have h2 := mul_le_mul ho (by linarith : a2 + b2 ≤ 2 * (k : ℝ) ^ 2) (by linarith) (by positivity)
              linarith
          _ = 4 * (k : ℝ) ^ 2 * C_p / (n : ℝ) := by ring
      calc (1 / (n : ℝ)) * |∑ m ∈ Finset.range (n - k),
            ((pEven m ^ 2 + pOdd m ^ 2) -
              ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))))|
          ≤ (1 / (n : ℝ)) * ∑ m ∈ Finset.range (n - k), (4 * (k : ℝ) ^ 2 * C_p / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)) (by positivity)
        _ = ((n - k : ℕ) : ℝ) / (n : ℝ) * (4 * (k : ℝ) ^ 2 * C_p / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 1 * (4 * (k : ℝ) ^ 2 * C_p / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one hn_pos]; exact_mod_cast Nat.sub_le n k
        _ = 4 * (k : ℝ) ^ 2 * C_p / (n : ℝ) := one_mul _
    -- Bound the two boundary tails (`≤ k * k^4 / n` and `≤ k * k^2 / n`)
    have htail1 : |(1 / (n : ℝ)) * ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1),
        ((n : ℝ) * pHit n k t) ^ 2| ≤ 4 * (k : ℝ) ^ 5 / (n : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      have hcard : (Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1)).card ≤ k := by
        calc (Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1)).card
            ≤ ((Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1)).image
                (fun t => t.1 - 2 * (n - k))).card :=
              le_of_eq (Finset.card_image_of_injOn fun t1 h1 t2 h2 heq => by
                simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
                exact Fin.ext (by omega)).symm
          _ ≤ (Finset.range k).card := Finset.card_le_card fun m hm => by
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
              rcases hm with ⟨t, ht, rfl⟩; have := t.isLt; exact Finset.mem_range.mpr (by omega)
          _ = k := Finset.card_range k
      have hsum_le : ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1),
          ((n : ℝ) * pHit n k t) ^ 2 ≤ (k : ℝ) * (k : ℝ) ^ 4 := by
        calc ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1),
              ((n : ℝ) * pHit n k t) ^ 2
            ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1), (k : ℝ) ^ 4 := by
              refine Finset.sum_le_sum fun t _ => ?_
              have hle := pHit_le n k hk hkn t
              have h1 : (n : ℝ) * pHit n k t ≤ (k : ℝ) ^ 2 := by
                have := mul_le_mul_of_nonneg_left hle (le_of_lt hn_pos)
                have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
                linarith [show (n : ℝ) * ((k : ℝ) ^ 2 / (n : ℝ)) = (k : ℝ) ^ 2 by field_simp]
              have h2 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hn_pos) (pHit_nonneg _ _ _)) h1 2
              linarith [show ((k : ℝ) ^ 2) ^ 2 = (k : ℝ) ^ 4 by ring]
          _ = ((Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1)).card : ℝ) * (k : ℝ) ^ 4 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * (k : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      calc (1 / (n : ℝ)) * ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1),
            ((n : ℝ) * pHit n k t) ^ 2
          ≤ (1 / (n : ℝ)) * ((k : ℝ) * (k : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (k : ℝ) ^ 5 / (n : ℝ) := by ring
        _ ≤ 4 * (k : ℝ) ^ 5 / (n : ℝ) := div_le_div_of_nonneg_right
            (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 5]) (le_of_lt hn_pos)
    have htail2 : |(1 / (n : ℝ)) * ∑ m ∈ Finset.Ico (n - k) n,
        ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1))))| ≤ 4 * (k : ℝ) ^ 3 / (n : ℝ) := by
      have hterm_nn : ∀ m ∈ Finset.Ico (n - k) n,
          0 ≤ (k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1))) := by
        intro m _
        have heven : 0 ≤ (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)) := by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
        positivity
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg hterm_nn))]
      have hsum_le : ∑ m ∈ Finset.Ico (n - k) n,
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))) ≤ (k : ℝ) * (k : ℝ) ^ 2 := by
        calc ∑ m ∈ Finset.Ico (n - k) n,
              ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1))))
            ≤ ∑ _m ∈ Finset.Ico (n - k) n, (k : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [Finset.mem_Ico] at hm
              have h1 : |1 - 2 * (m : ℝ) / (n : ℝ)| ≤ 1 := by
                rw [abs_le]
                have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hm.2
                have hdiv : 2 * (m : ℝ) / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hn_pos]; linarith
                constructor <;> linarith [show 0 ≤ 2 * (m : ℝ) / (n : ℝ) by positivity]
              have h2 : (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)) ≤ 1 := by
                have := pow_le_one₀ (abs_nonneg _) h1 (n := 2 * (k - 1))
                rw [← abs_pow] at this
                exact le_trans (le_abs_self _) this
              nlinarith [sq_nonneg (k : ℝ)]
          _ = ((Finset.Ico (n - k) n).card : ℝ) * (k : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (k : ℝ) * (k : ℝ) ^ 2 := by
              rw [Nat.card_Ico, show n - (n - k) = k by omega]
      calc (1 / (n : ℝ)) * ∑ m ∈ Finset.Ico (n - k) n,
            ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1))))
          ≤ (1 / (n : ℝ)) * ((k : ℝ) * (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (k : ℝ) ^ 3 / (n : ℝ) := by ring
        _ ≤ 4 * (k : ℝ) ^ 3 / (n : ℝ) := div_le_div_of_nonneg_right
            (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3]) (le_of_lt hn_pos)
    -- Combine `hsplit_t`, `hR_rew`, `hmain_diff`, `htail1`, `htail2`!
    rw [hsplit_t, hR_rew]
    have hcombine :
        ((1 / (n : ℝ)) * ∑ m ∈ Finset.range (n - k), (pEven m ^ 2 + pOdd m ^ 2) +
        (1 / (n : ℝ)) * ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1),
          ((n : ℝ) * pHit n k t) ^ 2) -
        ((1 / (n : ℝ)) * ∑ m ∈ Finset.range (n - k),
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))) +
        (1 / (n : ℝ)) * ∑ m ∈ Finset.Ico (n - k) n,
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1))))) =
        ((1 / (n : ℝ)) * ∑ m ∈ Finset.range (n - k),
          ((pEven m ^ 2 + pOdd m ^ 2) -
            ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))))) +
        (1 / (n : ℝ)) * ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1),
          ((n : ℝ) * pHit n k t) ^ 2 -
        (1 / (n : ℝ)) * ∑ m ∈ Finset.Ico (n - k) n,
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hcombine]
    have htri1 := abs_sub
      (((1 / (n : ℝ)) * ∑ m ∈ Finset.range (n - k),
        ((pEven m ^ 2 + pOdd m ^ 2) -
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))))) +
      (1 / (n : ℝ)) * ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1),
        ((n : ℝ) * pHit n k t) ^ 2)
      ((1 / (n : ℝ)) * ∑ m ∈ Finset.Ico (n - k) n,
        ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1)))))
    have htri2 := abs_add_le
      ((1 / (n : ℝ)) * ∑ m ∈ Finset.range (n - k),
        ((pEven m ^ 2 + pOdd m ^ 2) -
          ((k : ℝ) ^ 2 / 2 * (1 + (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * (k - 1))))))
      ((1 / (n : ℝ)) * ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * n - k) => 2 * (n - k) ≤ t.1),
        ((n : ℝ) * pHit n k t) ^ 2)
    have hsum_rhs : 4 * (k : ℝ) ^ 2 * C_p / (n : ℝ) + 4 * (k : ℝ) ^ 5 / (n : ℝ) + 4 * (k : ℝ) ^ 3 / (n : ℝ) ≤
        C_tot / (n : ℝ) := by
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
      dsimp only [C_tot]; linarith
    linarith
  -- Step 4: Conclude from `hR_tendsto` and `hdiff_bound`!
  obtain ⟨C_tot, hCtot_pos, hdiff⟩ := hdiff_bound
  rw [Metric.tendsto_atTop] at hR_tendsto ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hR_tendsto (ε / 2) (by linarith)
  refine ⟨max N1 (max (2 * k ^ 2 + 2 * k + 4) (Nat.ceil (2 * C_tot / ε) + 1)), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 * k ^ 2 + 2 * k + 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : Nat.ceil (2 * C_tot / ε) + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 := hN1 n hn1
  have h2 := hdiff n hn2
  have h3 : C_tot / (n : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    have h4 : 2 * C_tot / ε < (n : ℝ) := by
      have : (Nat.ceil (2 * C_tot / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith [Nat.le_ceil (2 * C_tot / ε)]
    rw [div_lt_iff₀ hε] at h4
    linarith
  rw [Real.dist_eq] at h1 ⊢
  have htri := abs_sub_le ((n : ℝ) * ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) (Rsum n)
    ((k : ℝ) ^ 2 / 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))
  linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
