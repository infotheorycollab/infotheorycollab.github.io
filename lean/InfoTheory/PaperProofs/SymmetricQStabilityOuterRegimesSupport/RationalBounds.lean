import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact Rational Enclosures for Transcendental Constants and Functions

Provides outward-rounded rational bounds on `π`, `μ = √(2/π)`, `exp`, `cosh`, and `log`,
used to certify all finite inequalities in Theorems 2–5 and Lemma 2 with zero floating-point trust.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

noncomputable section

lemma pi_gt_lo : (3.14159265 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
lemma pi_lt_hi : Real.pi < (3.14159266 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)

lemma mu_pos : 0 < mu := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)

lemma mu_sq : mu ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)

lemma mu_gt_lo : (0.7978845 : ℝ) < mu := by
  have hpi : Real.pi < 3.14159266 := pi_lt_hi
  have hnum : (0.7978845 : ℝ) ^ 2 * 3.14159266 < 2 := by norm_num
  have hsq : (0.7978845 : ℝ) ^ 2 < 2 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    nlinarith
  rw [← mu_sq] at hsq
  nlinarith [sq_nonneg (mu - 0.7978845), mu_pos]

lemma mu_lt_hi : mu < (0.7978846 : ℝ) := by
  have hpi : 3.14159265 < Real.pi := pi_gt_lo
  have hnum : (2 : ℝ) < (0.7978846 : ℝ) ^ 2 * 3.14159265 := by norm_num
  have hsq : 2 / Real.pi < (0.7978846 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith
  rw [← mu_sq] at hsq
  nlinarith [sq_nonneg (0.7978846 - mu), mu_pos]

/-- Lower bound on `exp x` for `x ≥ 0` by its `N`-term Taylor partial sum. -/
lemma exp_lower_taylor {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx N

/-- Upper bound on `exp x` for `0 ≤ x < N + 1` via geometric-tail majoration. -/
lemma exp_upper_taylor {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : x < (N : ℝ) + 1) :
    Real.exp x ≤ (∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ)) +
      (x ^ N / (N.factorial : ℝ)) / (1 - x / ((N : ℝ) + 1)) := by
  have hsumm : Summable (fun k : ℕ => x ^ k / (k.factorial : ℝ)) := by
    simpa [div_eq_mul_inv] using NormedSpace.expSeries_div_summable x
  have hexp : Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← hsumm.sum_add_tsum_nat_add N]
  have hr_nonneg : 0 ≤ x / ((N : ℝ) + 1) := div_nonneg hx (by positivity)
  have hr_lt : x / ((N : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hN
  have hgeom : Summable (fun j : ℕ => (x ^ N / (N.factorial : ℝ)) * (x / ((N : ℝ) + 1)) ^ j) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have hterm : ∀ j : ℕ, x ^ (j + N) / ((j + N).factorial : ℝ) ≤
      (x ^ N / (N.factorial : ℝ)) * (x / ((N : ℝ) + 1)) ^ j := by
    intro j
    have hfac : ((N.factorial : ℝ)) * ((N : ℝ) + 1) ^ j ≤ ((j + N).factorial : ℝ) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_add, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hstep : (N : ℝ) + 1 ≤ ((j + N + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [ih, show (0 : ℝ) ≤ (N.factorial : ℝ) * ((N : ℝ) + 1) ^ j by positivity]
    have hpos : 0 < ((N.factorial : ℝ)) * ((N : ℝ) + 1) ^ j := by positivity
    have hpow : x ^ (j + N) = x ^ N * x ^ j := by rw [add_comm, pow_add]
    rw [hpow, div_pow]
    calc
      x ^ N * x ^ j / ((j + N).factorial : ℝ)
        ≤ x ^ N * x ^ j / ((N.factorial : ℝ) * ((N : ℝ) + 1) ^ j) :=
          div_le_div_of_nonneg_left (by positivity) hpos hfac
      _ = x ^ N / (N.factorial : ℝ) * (x ^ j / ((N : ℝ) + 1) ^ j) := by ring
  have htail := Summable.tsum_le_tsum hterm ((summable_nat_add_iff N).mpr hsumm) hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt, ← div_eq_mul_inv] at htail
  linarith

/-- Even Taylor series for `cosh x`: `HasSum (fun k => x^(2k) / (2k)!) (cosh x)`. -/
lemma hasSum_cosh_even (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh x) := by
  have h1 : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_mul_inv] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have h2 : HasSum (fun k : ℕ => (-x) ^ k / (k.factorial : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_mul_inv] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-x)
  have havg : HasSum (fun k : ℕ => (x ^ k / (k.factorial : ℝ) + (-x) ^ k / (k.factorial : ℝ)) / 2)
      (Real.cosh x) := by
    rw [Real.cosh_eq]
    simpa [div_eq_mul_inv] using (h1.add h2).mul_right (2 : ℝ)⁻¹
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range (2 * N), (x ^ k / (k.factorial : ℝ) + (-x) ^ k / (k.factorial : ℝ)) / 2 =
        ∑ k ∈ Finset.range N, x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have heven : (-x) ^ (2 * N) = x ^ (2 * N) := by rw [pow_mul, neg_sq, ← pow_mul]
      have hodd : (-x) ^ (2 * N + 1) = -(x ^ (2 * N + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      rw [heven, hodd]
      ring
  have hnn : ∀ k : ℕ, 0 ≤ x ^ (2 * k) / ((2 * k).factorial : ℝ) := fun k => by
    have : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) _
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have htend2 : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have htend := havg.tendsto_sum_nat.comp htend2
  exact htend.congr hpart

/-- Even Taylor series for `cosh x`: `cosh x = ∑' k, x^(2k) / (2k)!`. -/
lemma cosh_eq_tsum (x : ℝ) :
    Real.cosh x = ∑' k : ℕ, x ^ (2 * k) / ((2 * k).factorial : ℝ) :=
  (hasSum_cosh_even x).tsum_eq.symm

/-- Lower bound on `cosh x` by its `N`-term even Taylor partial sum (valid for all `x : ℝ`). -/
lemma cosh_lower_taylor (x : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, x ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.cosh x := by
  have hsumm := (hasSum_cosh_even x).summable
  rw [cosh_eq_tsum, ← hsumm.sum_add_tsum_nat_add N]
  have hnn : 0 ≤ ∑' j : ℕ, x ^ (2 * (j + N)) / ((2 * (j + N)).factorial : ℝ) :=
    tsum_nonneg fun j => by
      have : 0 ≤ x ^ (2 * (j + N)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) _
      positivity
  linarith

/-- Upper bound on `cosh x` for `x^2 < (2N + 1)(2N + 2)` via geometric-tail majoration. -/
lemma cosh_upper_taylor {x : ℝ} (N : ℕ) (hN : x ^ 2 < ((2 * N + 1 : ℕ) : ℝ) * ((2 * N + 2 : ℕ) : ℝ)) :
    Real.cosh x ≤ (∑ k ∈ Finset.range N, x ^ (2 * k) / ((2 * k).factorial : ℝ)) +
      (x ^ (2 * N) / ((2 * N).factorial : ℝ)) /
        (1 - x ^ 2 / (((2 * N + 1 : ℕ) : ℝ) * ((2 * N + 2 : ℕ) : ℝ))) := by
  have hsumm := (hasSum_cosh_even x).summable
  rw [cosh_eq_tsum, ← hsumm.sum_add_tsum_nat_add N]
  let D : ℝ := ((2 * N + 1 : ℕ) : ℝ) * ((2 * N + 2 : ℕ) : ℝ)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hr_nonneg : 0 ≤ x ^ 2 / D := div_nonneg (sq_nonneg x) hD_pos.le
  have hr_lt : x ^ 2 / D < 1 := (div_lt_one hD_pos).mpr hN
  have hgeom : Summable (fun j : ℕ => (x ^ (2 * N) / ((2 * N).factorial : ℝ)) * (x ^ 2 / D) ^ j) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have hterm : ∀ j : ℕ, x ^ (2 * (j + N)) / ((2 * (j + N)).factorial : ℝ) ≤
      (x ^ (2 * N) / ((2 * N).factorial : ℝ)) * (x ^ 2 / D) ^ j := by
    intro j
    have hfac : (((2 * N).factorial : ℝ)) * D ^ j ≤ ((2 * (j + N)).factorial : ℝ) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : 2 * (j + 1 + N) = (2 * (j + N) + 1) + 1 := by omega
        rw [hstep, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
        have h1' : ((2 * N + 1 : ℕ) : ℝ) ≤ ((2 * (j + N) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * N + 1 ≤ 2 * (j + N) + 1 by omega)
        have h2' : ((2 * N + 2 : ℕ) : ℝ) ≤ ((2 * (j + N) + 1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * N + 2 ≤ 2 * (j + N) + 1 + 1 by omega)
        have hDle : D ≤ ((2 * (j + N) + 1 + 1 : ℕ) : ℝ) * ((2 * (j + N) + 1 : ℕ) : ℝ) := by
          dsimp [D]; nlinarith
        have hnn : 0 ≤ ((2 * N).factorial : ℝ) * D ^ j := by positivity
        nlinarith [ih]
    have hpos : 0 < ((2 * N).factorial : ℝ) * D ^ j := by positivity
    have hpow : x ^ (2 * (j + N)) = x ^ (2 * N) * (x ^ 2) ^ j := by
      rw [mul_add, add_comm, pow_add, pow_mul]
      rw [pow_mul]
    have hpow_nn : 0 ≤ x ^ (2 * N) * (x ^ 2) ^ j := by
      have : 0 ≤ x ^ (2 * N) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) _
      positivity
    rw [hpow, div_pow]
    calc
      x ^ (2 * N) * (x ^ 2) ^ j / ((2 * (j + N)).factorial : ℝ)
        ≤ x ^ (2 * N) * (x ^ 2) ^ j / (((2 * N).factorial : ℝ) * D ^ j) :=
          div_le_div_of_nonneg_left hpow_nn hpos hfac
      _ = x ^ (2 * N) / ((2 * N).factorial : ℝ) * ((x ^ 2) ^ j / D ^ j) := by ring
  have htail := Summable.tsum_le_tsum hterm ((summable_nat_add_iff N).mpr hsumm) hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt, ← div_eq_mul_inv] at htail
  linarith

/-- Elementary lower and upper series bounds on `log ((1 + z) / (1 - z))` for `0 ≤ z < 1`:
    `2 ∑_{k < N} z^(2k+1)/(2k+1) ≤ log((1+z)/(1-z)) ≤ 2 ∑_{k < N} z^(2k+1)/(2k+1) + 2 z^(2N+1) / ((2N+1)(1 - z^2))`. -/
lemma log_one_add_div_one_sub_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    2 * ∑ k ∈ Finset.range N, z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ≤
      Real.log ((1 + z) / (1 - z)) ∧
    Real.log ((1 + z) / (1 - z)) ≤
      2 * ∑ k ∈ Finset.range N, z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) +
        2 * z ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - z ^ 2)) := by
  let S : ℝ → ℝ := fun t => 2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (2 * ∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
    intro t
    have hterm : ∀ k ∈ Finset.range N,
        HasDerivAt (fun s : ℝ => s ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (t ^ (2 * k)) t := by
      intro k _
      have hd := (hasDerivAt_pow (2 * k + 1) t).div_const ((2 * k + 1 : ℕ) : ℝ)
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      convert hd using 1
      simp only [Nat.add_sub_cancel]
      field_simp [hne]
    have hsum := HasDerivAt.fun_sum hterm
    exact hsum.const_mul 2
  have hlog_deriv : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have h1m : 1 - t ≠ 0 := by linarith [ht.2]
    have hdiv : HasDerivAt (fun s => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have hd := hnum.div hden h1m
      convert hd using 1
      field_simp [h1m]; ring
    have hpos : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1p h1m
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    convert hdiv.log hpos using 1
    field_simp [h1p, h1m, h1t2]; ring
  -- Geometric sum identity: `2/(1 - t^2) - 2 ∑_{k < N} t^(2k) = 2 t^(2N) / (1 - t^2)`
  have hdiff_deriv : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)) - S s) (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    convert (hlog_deriv t ht).sub (hS_deriv t) using 1
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hgeom : (∑ k ∈ Finset.range N, (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
      have := geom_sum_mul (t ^ 2) N
      linarith
    have hpow : ∀ k : ℕ, t ^ (2 * k) = (t ^ 2) ^ k := fun k => pow_mul t 2 k
    simp_rw [hpow]
    field_simp [h1t2]
    linarith
  constructor
  · -- Lower bound: `log((1+t)/(1-t)) - S t` is monotone on `[0, z]`
    have hmono : MonotoneOn (fun s => Real.log ((1 + s) / (1 - s)) - S s) (Set.Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      · exact fun t ht => (hdiff_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hdiff_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hdiff_deriv t ht').deriv]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        have hpow : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) _
        positivity
    have h0 := hmono (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
    have hS0 : S 0 = 0 := by simp [S]
    simp only [hS0, add_zero, sub_zero, div_one, Real.log_one] at h0
    linarith
  · -- Upper bound: `(2 t^(2N+1) / ((2N+1)(1 - z^2))) - (log((1+t)/(1-t)) - S t)` is monotone on `[0, z]`
    let R : ℝ → ℝ := fun t => 2 * t ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - z ^ 2)) -
      (Real.log ((1 + t) / (1 - t)) - S t)
    have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
    have hR_deriv : ∀ t ∈ Set.Icc (0 : ℝ) z,
        HasDerivAt R (2 * t ^ (2 * N) / (1 - z ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => 2 * s ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - z ^ 2)))
          (2 * t ^ (2 * N) / (1 - z ^ 2)) t := by
        have hd := ((hasDerivAt_pow (2 * N + 1) t).const_mul 2).div_const (((2 * N + 1 : ℕ) : ℝ) * (1 - z ^ 2))
        have hne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        convert hd using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne, h1z2.ne']
      exact h1.sub (hdiff_deriv t ht)
    have hmono : MonotoneOn R (Set.Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      · exact fun t ht => (hR_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hR_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hR_deriv t ht').deriv]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        have hle : 1 - z ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        have hpow : 0 ≤ 2 * t ^ (2 * N) := by
          have : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) _
          linarith
        have := div_le_div_of_nonneg_left hpow h1z2 hle
        linarith
    have h0 := hmono (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
    have hR0 : R 0 = 0 := by simp [R, S]
    rw [hR0] at h0
    dsimp [R] at h0
    linarith

/-- Convenient corollary for `log y` (`y ≥ 1`): substitute `z = (y - 1) / (y + 1)`. -/
lemma log_bounds_of_ge_one {y : ℝ} (hy : 1 ≤ y) (N : ℕ) :
    let z := (y - 1) / (y + 1)
    2 * ∑ k ∈ Finset.range N, z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ≤ Real.log y ∧
    Real.log y ≤
      2 * ∑ k ∈ Finset.range N, z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) +
        2 * z ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - z ^ 2)) := by
  intro z
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by dsimp [z]; rw [div_lt_one (by linarith)]; linarith
  have heq : (1 + z) / (1 - z) = y := by
    dsimp [z]
    have h1 : y + 1 ≠ 0 := by linarith
    field_simp [h1]
    ring
  have h := log_one_add_div_one_sub_bounds hz0 hz1 N
  rwa [heq] at h

/-- Polynomial upper bound `log cosh x ≤ x^2 / 2 - x^4 / 12 + x^6 / 45` for all `x ≥ 0`. -/
lemma log_cosh_le_poly6 {x : ℝ} (hx : 0 ≤ x) :
    Real.log (Real.cosh x) ≤ x ^ 2 / 2 - x ^ 4 / 12 + x ^ 6 / 45 := by
  have hd_tanh : ∀ s : ℝ, HasDerivAt Real.tanh (1 - (Real.tanh s) ^ 2) s := by
    intro s
    have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
    have heq : Real.sinh / Real.cosh = Real.tanh :=
      funext fun u => (Real.tanh_eq_sinh_div_cosh u).symm
    rw [heq] at h
    convert h using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcs := Real.cosh_sq_sub_sinh_sq s
    field_simp [(Real.cosh_pos s).ne']
  -- Step 1: `tanh t ≤ t` for `t ≥ 0`
  have htanh_le : ∀ t : ℝ, 0 ≤ t → Real.tanh t ≤ t := by
    intro t ht
    have hd1 : ∀ s : ℝ, HasDerivAt (fun u => u - Real.tanh u) ((Real.tanh s) ^ 2) s := by
      intro s
      have h : HasDerivAt (fun u => u - Real.tanh u) (1 - (1 - (Real.tanh s) ^ 2)) s :=
        (hasDerivAt_id s).fun_sub (hd_tanh s)
      convert h using 1
      ring
    have hmono : MonotoneOn (fun s => s - Real.tanh s) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun s _ => (hd1 s).continuousAt.continuousWithinAt
      · exact fun s _ => (hd1 s).differentiableAt.differentiableWithinAt
      · intro s _
        rw [(hd1 s).deriv]; exact sq_nonneg _
    have := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp only [Real.tanh_zero, sub_zero] at this
    linarith
  -- Step 2: `t - t^3 / 3 ≤ tanh t` for `t ≥ 0`
  have htanh_ge : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 3 ≤ Real.tanh t := by
    intro t ht
    have hd2 : ∀ s : ℝ, HasDerivAt (fun u => Real.tanh u - (u - u ^ 3 / 3))
        (s ^ 2 - (Real.tanh s) ^ 2) s := by
      intro s
      have h := (hd_tanh s).fun_sub ((hasDerivAt_id s).fun_sub ((hasDerivAt_pow 3 s).div_const 3))
      convert h using 1
      norm_num; ring
    have hmono : MonotoneOn (fun s => Real.tanh s - (s - s ^ 3 / 3)) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun s _ => (hd2 s).continuousAt.continuousWithinAt
      · exact fun s _ => (hd2 s).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hd2 s).deriv]
        have h1 : Real.tanh s ≤ s := htanh_le s hs'.1
        have h2 : 0 ≤ Real.tanh s := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_nonneg (Real.sinh_nonneg_iff.mpr hs'.1) (Real.cosh_pos s).le
        have hsq : (Real.tanh s) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ h2 h1 2
        linarith
    have := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp only [Real.tanh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at this
    linarith
  -- Step 3: `tanh t ≤ t - t^3 / 3 + 2 t^5 / 15` for `t ≥ 0`
  have htanh_le5 : ∀ t : ℝ, 0 ≤ t → Real.tanh t ≤ t - t ^ 3 / 3 + 2 * t ^ 5 / 15 := by
    intro t ht
    have hd3 : ∀ s : ℝ, HasDerivAt (fun u => (u - u ^ 3 / 3 + 2 * u ^ 5 / 15) - Real.tanh u)
        (Real.tanh s ^ 2 - s ^ 2 + 2 / 3 * s ^ 4) s := by
      intro s
      have h := (((hasDerivAt_id s).fun_sub ((hasDerivAt_pow 3 s).div_const 3)).fun_add
        (((hasDerivAt_pow 5 s).const_mul 2).div_const 15)).fun_sub (hd_tanh s)
      convert h using 1
      norm_num; ring
    have hmono : MonotoneOn (fun s => (s - s ^ 3 / 3 + 2 * s ^ 5 / 15) - Real.tanh s) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun s _ => (hd3 s).continuousAt.continuousWithinAt
      · exact fun s _ => (hd3 s).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hd3 s).deriv]
        by_cases hs2 : s ^ 2 ≥ 3 / 2
        · nlinarith [sq_nonneg (Real.tanh s), sq_nonneg s]
        · push Not at hs2
          have hlow : 0 ≤ s - s ^ 3 / 3 := by nlinarith [hs'.1]
          have hge := htanh_ge s hs'.1
          have hsq : (s - s ^ 3 / 3) ^ 2 ≤ (Real.tanh s) ^ 2 := pow_le_pow_left₀ hlow hge 2
          nlinarith [sq_nonneg (s ^ 3)]
    have := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp only [Real.tanh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
      mul_zero, zero_div, sub_zero, add_zero] at this
    linarith
  -- Step 4: Integrate from `0` to `x`
  have hd_lc : ∀ s : ℝ, HasDerivAt (fun u => Real.log (Real.cosh u)) (Real.tanh s) s := by
    intro s
    have h := (Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne'
    convert h using 1
    rw [Real.tanh_eq_sinh_div_cosh]
  have hd4 : ∀ s : ℝ, HasDerivAt (fun u => (u ^ 2 / 2 - u ^ 4 / 12 + u ^ 6 / 45) - Real.log (Real.cosh u))
      (s - s ^ 3 / 3 + 2 * s ^ 5 / 15 - Real.tanh s) s := by
    intro s
    have h := ((((hasDerivAt_pow 2 s).div_const 2).fun_sub ((hasDerivAt_pow 4 s).div_const 12)).fun_add
      ((hasDerivAt_pow 6 s).div_const 45)).fun_sub (hd_lc s)
    convert h using 1
    norm_num; ring
  have hmono : MonotoneOn (fun s => (s ^ 2 / 2 - s ^ 4 / 12 + s ^ 6 / 45) - Real.log (Real.cosh s)) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun s _ => (hd4 s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd4 s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hd4 s).deriv]
      have h5 := htanh_le5 s hs'.1
      linarith
  have := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [Real.cosh_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 6 ≠ 0),
    zero_div, sub_zero, add_zero] at this
  linarith

end

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
