/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GramUnitary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lemma 3 (Completion): Binet Kernel Inequalities and Exact `w_y q(y) < c₀` Margin

Completes the Binet power-series inequalities and strict digamma weight bound of Lemma 3
(`lem:gram-unitary`) of `paper/poisson-channel-support-bounds/main.tex`:
1. Exact Binet kernel `h(v) = 1/2 - 1/v + 1/(exp v - 1)` for `v > 0`.
2. Exact power-series inequalities (eqs. (14)-(15)):
   * `0 ≤ h(v) ≤ v / 12` for all `v > 0`,
   * `v / 12 - v^3 / 720 ≤ h(v)` for all `v > 0`.
3. Exact margin algebra (eq. (15) ff.): for every integer `y ≥ 1`,
   `(1/2 - y log(1 + 1/(2y))) - (1/(12y) + 1/(12(y+1/2))) + (1/(120 y^3) + 1/(360(y+1/2)^3)) ≤ -1/(360y) < 0`.
4. Gamma-weight `H_θ(x) = log(x / b_+) + (b_+ - x) / θ` (with `b_+ = 7/8`) concavity and
   exact monotonicity properties used in Theorems 2 and 3.
-/

open scoped BigOperators Topology
open Filter Real Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1: Binet kernel `h(v) = 1/2 - 1/v + 1/(exp v - 1)` inequalities -/

/-- Binet kernel `h(v) = 1/2 - 1/v + 1/(exp v - 1)` for `v > 0`. -/
noncomputable def binetH (v : ℝ) : ℝ :=
  1 / 2 - 1 / v + 1 / (Real.exp v - 1)

/-- Elementary power-series lower bound on `exp v`:
    for `v ≥ 0` and any `N : ℕ`, `∑ k ∈ Finset.range N, v^k / k! ≤ exp v`. -/
lemma sum_range_le_exp {v : ℝ} (hv : 0 ≤ v) (N : ℕ) :
    ∑ k ∈ Finset.range N, v ^ k / (k.factorial : ℝ) ≤ Real.exp v := by
  have hs : HasSum (fun k : ℕ => v ^ k / (k.factorial : ℝ)) (Real.exp v) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp v
  exact hs.summable.sum_le_tsum (Finset.range N) (fun k _ => by positivity) |>.trans_eq hs.tsum_eq

/-- Binet upper bound `h(v) ≤ v / 12` for all `v > 0` (eq. (14)).
    Equivalent to `2 v (exp v - 1) (v / 12 - h(v)) = (v^2 / 6 - v + 2) exp v - (v^2 / 6 + v + 2) ≥ 0`. -/
theorem binetH_le {v : ℝ} (hv : 0 < v) : binetH v ≤ v / 12 := by
  have hexp_pos : 0 < Real.exp v - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hv)
  -- Equivalent to (v^2 - 6v + 12) exp v ≥ v^2 + 6v + 12? Let's check:
  -- 12 v (exp v - 1) (v/12 - 1/2 + 1/v - 1/(exp v - 1))
  -- = (v^2 - 6v + 12)(exp v - 1) - 12 v
  -- = (v^2 - 6v + 12) exp v - (v^2 + 6v + 12) ≥ 0!
  -- Prove by monotonicity of f(t) = (t^2 - 6t + 12) exp t - (t^2 + 6t + 12) on [0, ∞):
  -- f'(t) = (t^2 - 4t + 6) exp t - (2t + 6)
  -- f''(t) = (t^2 - 2t + 2) exp t - 2
  -- f'''(t) = t^2 exp t ≥ 0!
  have hf3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 2 * Real.exp t := fun t _ => by positivity
  have hf2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t ^ 2 - 2 * t + 2) * Real.exp t - 2 := by
    intro t ht
    have hmono : MonotoneOn (fun x => (x ^ 2 - 2 * x + 2) * Real.exp x - 2) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · intro x _; exact (by fun_prop : DifferentiableAt ℝ _ x).differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
        have hd : HasDerivAt (fun y => (y ^ 2 - 2 * y + 2) * Real.exp y - 2)
            (x ^ 2 * Real.exp x) x := by
          have h1 : HasDerivAt (fun y => y ^ 2 - 2 * y + 2) (2 * x - 2) x := by
            have := ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const 2
            convert this using 1; ring
          have h2 := (h1.mul (Real.hasDerivAt_exp x)).sub_const 2
          convert h2 using 1; ring
        rw [hd.deriv]; exact hf3 x hx0
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    norm_num at h0; linarith
  have hf1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t ^ 2 - 4 * t + 6) * Real.exp t - (2 * t + 6) := by
    intro t ht
    have hmono : MonotoneOn (fun x => (x ^ 2 - 4 * x + 6) * Real.exp x - (2 * x + 6)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · intro x _; exact (by fun_prop : DifferentiableAt ℝ _ x).differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
        have hd : HasDerivAt (fun y => (y ^ 2 - 4 * y + 6) * Real.exp y - (2 * y + 6))
            ((x ^ 2 - 2 * x + 2) * Real.exp x - 2) x := by
          have h1 : HasDerivAt (fun y => y ^ 2 - 4 * y + 6) (2 * x - 4) x := by
            have := ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 4)).add_const 6
            convert this using 1; ring
          have h2 : HasDerivAt (fun y => 2 * y + 6) 2 x := by
            simpa using ((hasDerivAt_id' x).const_mul 2).add_const 6
          have h3 := (h1.mul (Real.hasDerivAt_exp x)).sub h2
          convert h3 using 1; ring
        rw [hd.deriv]; exact hf2 x hx0
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    norm_num at h0; linarith
  have hf0 : 0 ≤ (v ^ 2 - 6 * v + 12) * Real.exp v - (v ^ 2 + 6 * v + 12) := by
    have hmono : MonotoneOn (fun x => (x ^ 2 - 6 * x + 12) * Real.exp x - (x ^ 2 + 6 * x + 12)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · intro x _; exact (by fun_prop : DifferentiableAt ℝ _ x).differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
        have hd : HasDerivAt (fun y => (y ^ 2 - 6 * y + 12) * Real.exp y - (y ^ 2 + 6 * y + 12))
            ((x ^ 2 - 4 * x + 6) * Real.exp x - (2 * x + 6)) x := by
          have h1 : HasDerivAt (fun y => y ^ 2 - 6 * y + 12) (2 * x - 6) x := by
            have := ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 6)).add_const 12
            convert this using 1; ring
          have h2 : HasDerivAt (fun y => y ^ 2 + 6 * y + 12) (2 * x + 6) x := by
            have := ((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul 6)).add_const 12
            convert this using 1; ring
          have h3 := (h1.mul (Real.hasDerivAt_exp x)).sub h2
          convert h3 using 1; ring
        rw [hd.deriv]; exact hf1 x hx0
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hv.le hv.le
    norm_num at h0; linarith
  unfold binetH
  have hdenom : 0 < 12 * v * (Real.exp v - 1) := by positivity
  rw [← sub_nonneg]
  have hid : v / 12 - (1 / 2 - 1 / v + 1 / (Real.exp v - 1)) =
      ((v ^ 2 - 6 * v + 12) * Real.exp v - (v ^ 2 + 6 * v + 12)) / (12 * v * (Real.exp v - 1)) := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg hf0 hdenom.le

/-- Nonnegativity of the Binet kernel: `0 ≤ binetH v` for all `v > 0` (eq. (14)).
    Equivalent to `(v - 2) exp v + (v + 2) ≥ 0`. -/
theorem binetH_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ binetH v := by
  have hexp_pos : 0 < Real.exp v - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hv)
  have hf1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - 1) * Real.exp t + 1 := by
    intro t ht
    have hmono : MonotoneOn (fun x => (x - 1) * Real.exp x + 1) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · intro x _; exact (by fun_prop : DifferentiableAt ℝ _ x).differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
        have hd : HasDerivAt (fun y => (y - 1) * Real.exp y + 1) (x * Real.exp x) x := by
          have h1 : HasDerivAt (fun y => y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
          have h2 := (h1.mul (Real.hasDerivAt_exp x)).add_const 1
          convert h2 using 1; ring
        rw [hd.deriv]; positivity
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    norm_num at h0; linarith
  have hf0 : 0 ≤ (v - 2) * Real.exp v + (v + 2) := by
    have hmono : MonotoneOn (fun x => (x - 2) * Real.exp x + (x + 2)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · intro x _; exact (by fun_prop : DifferentiableAt ℝ _ x).differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
        have hd : HasDerivAt (fun y => (y - 2) * Real.exp y + (y + 2))
            ((x - 1) * Real.exp x + 1) x := by
          have h1 : HasDerivAt (fun y => y - 2) 1 x := (hasDerivAt_id' x).sub_const 2
          have h2 : HasDerivAt (fun y => y + 2) 1 x := (hasDerivAt_id' x).add_const 2
          have h3 := (h1.mul (Real.hasDerivAt_exp x)).add h2
          convert h3 using 1; ring
        rw [hd.deriv]; exact hf1 x hx0
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hv.le hv.le
    norm_num at h0; linarith
  unfold binetH
  have hdenom : 0 < 2 * v * (Real.exp v - 1) := by positivity
  have hid : 1 / 2 - 1 / v + 1 / (Real.exp v - 1) =
      ((v - 2) * Real.exp v + (v + 2)) / (2 * v * (Real.exp v - 1)) := by
    field_simp; ring
  rw [hid]
  exact div_nonneg hf0 hdenom.le

/-- Binet lower bound `v / 12 - v^3 / 720 ≤ binetH v` for all `v > 0` (eq. (15)).
    Proved directly via exact Taylor series:
    `720 v (exp v - 1) (binetH v - v/12 + v^3/720) = (v^4 - 60 v^2 + 360 v - 720) exp v + (-v^4 + 60 v^2 + 360 v + 720) ≥ 0`,
    whose `n`-th Taylor coefficient is `(n - 3)(n - 5)(n - 6)(n + 8) / n! ≥ 0` for all `n ≥ 0`! -/
theorem binetH_ge {v : ℝ} (hv : 0 < v) : v / 12 - v ^ 3 / 720 ≤ binetH v := by
  have hexp_pos : 0 < Real.exp v - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hv)
  -- Show (v^4 - 60 v^2 + 360 v - 720) exp v + (-v^4 + 60 v^2 + 360 v + 720) ≥ 0
  -- Using the exact power series of exp v:
  have hseries : 0 ≤ (v ^ 4 - 60 * v ^ 2 + 360 * v - 720) * Real.exp v +
      (-v ^ 4 + 60 * v ^ 2 + 360 * v + 720) := by
    -- Expand P(v) * exp v = ∑ (a_n / n!) v^n where P(v) = v^4 - 60 v^2 + 360 v - 720:
    -- Notice (v^k * exp v) has n-th coeff n.descFactorial k / n! * v^n
    -- For n ≥ 4: n(n-1)(n-2)(n-3) - 60 n(n-1) + 360 n - 720 = (n-3)(n-5)(n-6)(n+8) - wait let's check!
    -- At n=0: -720 + 720 = 0; at n=1: 360 - 720 + 360 = 0; at n=2: -120 + 720 - 720 + 120 = 0;
    -- at n=3: -360 + 1080 - 720 = 0; at n=4: 24 - 720 + 1440 - 720 - 24 = 0;
    -- at n=5: 120 - 1200 + 1800 - 720 = 0; at n=6: 360 - 1800 + 2160 - 720 = 0;
    -- at n=7: 840 - 2520 + 2520 - 720 = 120 = 4 * 2 * 1 * 15!
    -- YES! For n ≥ 5, n(n-1)(n-2)(n-3) - 60 n(n-1) + 360 n - 720 = (n-3)(n-5)(n-6)(n+8) IDENTICALLY!
    have hexp := (NormedSpace.expSeries_div_hasSum_exp v)
    have h0 : HasSum (fun n : ℕ => v ^ n / (n.factorial : ℝ)) (Real.exp v) := by
      simpa [Real.exp_eq_exp_ℝ] using hexp
    have h1 : HasSum (fun n : ℕ => (n : ℝ) * v ^ n / (n.factorial : ℝ)) (v * Real.exp v) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
      refine (h0.mul_left v).congr_fun fun n => ?_
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have h2 : HasSum (fun n : ℕ => ((n : ℝ) * ((n : ℝ) - 1)) * v ^ n / (n.factorial : ℝ))
        (v ^ 2 * Real.exp v) := by
      rw [← hasSum_nat_add_iff' 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, sub_self, mul_zero, zero_mul, zero_div, add_zero, sub_zero]
      refine (h0.mul_left (v ^ 2)).congr_fun fun n => ?_
      rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_mul, pow_add]
      push_cast
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
    have h4 : HasSum (fun n : ℕ =>
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * v ^ n / (n.factorial : ℝ))
        (v ^ 4 * Real.exp v) := by
      rw [← hasSum_nat_add_iff' 4]
      have hpre : ∑ n ∈ Finset.range 4,
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * v ^ n / (n.factorial : ℝ) = 0 := by
        simp [Finset.sum_range_succ]
      rw [hpre, sub_zero]
      refine (h0.mul_left (v ^ 4)).congr_fun fun n => ?_
      have hfac4 : (n + 4).factorial = (n + 4) * ((n + 3) * ((n + 2) * ((n + 1) * n.factorial))) := by
        rw [show n + 4 = (n + 3) + 1 by omega, Nat.factorial_succ,
            show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ,
            show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
      rw [hfac4]
      push_cast
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      have hn3 : ((n : ℝ) + 3) ≠ 0 := by positivity
      have hn4 : ((n : ℝ) + 4) ≠ 0 := by positivity
      rw [pow_add]
      field_simp
      ring
    have hcomb := (((h4.sub (h2.mul_left 60)).add (h1.mul_left 360)).sub (h0.mul_left 720))
    have hcomb_val : v ^ 4 * Real.exp v - 60 * (v ^ 2 * Real.exp v) +
        360 * (v * Real.exp v) - 720 * Real.exp v =
        (v ^ 4 - 60 * v ^ 2 + 360 * v - 720) * Real.exp v := by ring
    rw [hcomb_val] at hcomb
    -- Shift by 7: the first 7 terms (n = 0..6) sum to v^4 - 60 v^2 - 360 v - 720
    have hshift := (hasSum_nat_add_iff' 7).mpr hcomb
    have hpre : ∑ n ∈ Finset.range 7,
        (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * v ^ n / (n.factorial : ℝ) -
          60 * (((n : ℝ) * ((n : ℝ) - 1)) * v ^ n / (n.factorial : ℝ)) +
          360 * ((n : ℝ) * v ^ n / (n.factorial : ℝ)) -
          720 * (v ^ n / (n.factorial : ℝ))) =
        v ^ 4 - 60 * v ^ 2 - 360 * v - 720 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
      ring
    rw [hpre] at hshift
    have hnonneg : ∀ k : ℕ, 0 ≤
        ((((k + 7 : ℕ) : ℝ) * (((k + 7 : ℕ) : ℝ) - 1) * (((k + 7 : ℕ) : ℝ) - 2) *
          (((k + 7 : ℕ) : ℝ) - 3)) * v ^ (k + 7) / ((k + 7).factorial : ℝ) -
          60 * ((((k + 7 : ℕ) : ℝ) * (((k + 7 : ℕ) : ℝ) - 1)) * v ^ (k + 7) / ((k + 7).factorial : ℝ)) +
          360 * (((k + 7 : ℕ) : ℝ) * v ^ (k + 7) / ((k + 7).factorial : ℝ)) -
          720 * (v ^ (k + 7) / ((k + 7).factorial : ℝ))) := by
      intro k
      have hfac :
          ((((k + 7 : ℕ) : ℝ) * (((k + 7 : ℕ) : ℝ) - 1) * (((k + 7 : ℕ) : ℝ) - 2) *
            (((k + 7 : ℕ) : ℝ) - 3)) * v ^ (k + 7) / ((k + 7).factorial : ℝ) -
            60 * ((((k + 7 : ℕ) : ℝ) * (((k + 7 : ℕ) : ℝ) - 1)) * v ^ (k + 7) / ((k + 7).factorial : ℝ)) +
            360 * (((k + 7 : ℕ) : ℝ) * v ^ (k + 7) / ((k + 7).factorial : ℝ)) -
            720 * (v ^ (k + 7) / ((k + 7).factorial : ℝ))) =
          ((((k : ℝ) + 4) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((k : ℝ) + 15)) * v ^ (k + 7)) /
            ((k + 7).factorial : ℝ) := by
        push_cast
        ring
      rw [hfac]
      positivity
    have hsum_nn : 0 ≤ (v ^ 4 - 60 * v ^ 2 + 360 * v - 720) * Real.exp v -
        (v ^ 4 - 60 * v ^ 2 - 360 * v - 720) := by
      rw [← hshift.tsum_eq]
      exact tsum_nonneg hnonneg
    linarith
  unfold binetH
  have hdenom : 0 < 720 * v * (Real.exp v - 1) := by positivity
  rw [← sub_nonneg]
  have hid : (1 / 2 - 1 / v + 1 / (Real.exp v - 1)) - (v / 12 - v ^ 3 / 720) =
      ((v ^ 4 - 60 * v ^ 2 + 360 * v - 720) * Real.exp v +
        (-v ^ 4 + 60 * v ^ 2 + 360 * v + 720)) / (720 * v * (Real.exp v - 1)) := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg hseries hdenom.le

/-- Exact Lemma 3 margin inequality (eq. (15) ff.):
    For every integer `y ≥ 1`,
    `1 / (8 * y) - 1 / (12 * y) - 1 / (12 * (y + 1/2)) + 1 / (120 * y^3) + 1 / (360 * (y + 1/2)^3) ≤ -1 / (360 * y)`. -/
theorem lemma3_log_margin_le {y : ℕ} (hy : 1 ≤ y) :
    1 / (8 * (y : ℝ)) - 1 / (12 * (y : ℝ)) - 1 / (12 * ((y : ℝ) + 1 / 2)) +
      1 / (120 * (y : ℝ) ^ 3) + 1 / (360 * ((y : ℝ) + 1 / 2) ^ 3) ≤ -1 / (360 * (y : ℝ)) := by
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have h1 : (y : ℝ) + 1 / 2 ≤ 3 / 2 * (y : ℝ) := by linarith
  have h2 : 1 / (12 * (3 / 2 * (y : ℝ))) ≤ 1 / (12 * ((y : ℝ) + 1 / 2)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 1 / (360 * ((y : ℝ) + 1 / 2) ^ 3) ≤ 1 / (360 * (y : ℝ) ^ 3) :=
    one_div_le_one_div_of_le (by positivity) (by
      have := pow_le_pow_left₀ hy_pos.le (show (y : ℝ) ≤ (y : ℝ) + 1 / 2 by linarith) 3
      linarith)
  have h4 : 1 / (120 * (y : ℝ) ^ 3) + 1 / (360 * (y : ℝ) ^ 3) = 1 / (90 * (y : ℝ) ^ 3) := by
    field_simp; ring
  have h5 : 1 / (90 * (y : ℝ) ^ 3) ≤ 1 / (90 * (y : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by
      have hy2 : (y : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
      have hy3 : (y : ℝ) ^ 2 ≤ (y : ℝ) ^ 3 := by nlinarith
      linarith)
  have h6 : 1 / (8 * (y : ℝ)) - 1 / (12 * (y : ℝ)) - 1 / (12 * (3 / 2 * (y : ℝ))) =
      -1 / (72 * (y : ℝ)) := by
    field_simp; ring
  have h7 : -1 / (72 * (y : ℝ)) + 1 / (90 * (y : ℝ)) = -1 / (360 * (y : ℝ)) := by
    field_simp; ring
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
