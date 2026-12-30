import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Attain
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Gaussian bound on the entropy of a run-length row -/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

variable {p : ℝ}

/-- `Σ_s exp(-((s-m)²+1/12)/(2w)) ≤ √(2 π w)`. -/
lemma gauss_partial (m : ℝ) {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ∑ s ∈ range n, Real.exp (-(((s : ℝ) - m) ^ 2 + 1 / 12) / (2 * w)) ≤ √(2 * Real.pi * w) := by
  set c := 1 / (2 * w) with hc
  have hc0 : 0 < c := by positivity
  set f : ℝ → ℝ := fun y => Real.exp (-c * (y - m) ^ 2) with hf
  have hfc : Continuous f := by fun_prop
  have hint : Integrable f := (integrable_exp_neg_mul_sq hc0).comp_sub_right m
  have hall : ∫ y, f y = √(2 * Real.pi * w) := by
    have := integral_sub_right_eq_self (fun y : ℝ => Real.exp (-c * y ^ 2)) m (μ := volume)
    rw [integral_gaussian] at this
    rw [hf, this]; congr 1; rw [hc]; field_simp
  have hcell : ∀ s : ℕ, Real.exp (-(((s : ℝ) - m) ^ 2 + 1 / 12) / (2 * w)) ≤
      ∫ y in ((s : ℝ) - 1 / 2)..(((s + 1 : ℕ) : ℝ) - 1 / 2), f y := by
    intro s
    set M := -(((s : ℝ) - m) ^ 2 + 1 / 12) / (2 * w) with hM
    have hle : (s : ℝ) - 1 / 2 ≤ ((s + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
    have hpoly : ∫ y in ((s : ℝ) - 1 / 2)..(((s + 1 : ℕ) : ℝ) - 1 / 2),
        Real.exp M * (1 + (-c * (y - m) ^ 2) - M) = Real.exp M := by
      have h1 : ∀ y ∈ Set.uIcc ((s : ℝ) - 1 / 2) (((s + 1 : ℕ) : ℝ) - 1 / 2),
          HasDerivAt (fun y => Real.exp M * ((1 - M) * y - c * ((y - m) ^ 3 / 3)))
            (Real.exp M * (1 + (-c * (y - m) ^ 2) - M)) y := by
        intro y _
        have h2 : HasDerivAt (fun y : ℝ => (y - m) ^ 3) (3 * (y - m) ^ 2) y := by
          have h := ((hasDerivAt_id' y).sub_const m).fun_pow 3
          exact h.congr_deriv (by norm_num)
        have h3 := (((hasDerivAt_id' y).const_mul (1 - M)).fun_sub
          ((h2.div_const 3).const_mul c)).const_mul (Real.exp M)
        exact h3.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have : M = -c * (((s : ℝ) - m) ^ 2 + 1 / 12) := by rw [hM, hc]; ring
      push_cast
      have e : (1 - M) * ((s : ℝ) + 1 - 1 / 2) - c * (((s : ℝ) + 1 - 1 / 2 - m) ^ 3 / 3) -
          ((1 - M) * ((s : ℝ) - 1 / 2) - c * (((s : ℝ) - 1 / 2 - m) ^ 3 / 3)) = 1 := by
        rw [this]; ring
      rw [← mul_sub, e, mul_one]
    calc Real.exp M = _ := hpoly.symm
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hle
          (Continuous.intervalIntegrable (by fun_prop) _ _) (hfc.intervalIntegrable _ _) fun y _ => ?_
        have h1 := Real.add_one_le_exp (-c * (y - m) ^ 2 - M)
        have h2 : f y = Real.exp M * Real.exp (-c * (y - m) ^ 2 - M) := by
          rw [← Real.exp_add]; simp [hf]
        rw [h2]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos M).le
        linarith
  calc _ ≤ ∑ s ∈ range n, ∫ y in ((s : ℝ) - 1 / 2)..(((s + 1 : ℕ) : ℝ) - 1 / 2), f y :=
        sum_le_sum fun s _ => hcell s
    _ = ∫ y in (((0 : ℕ) : ℝ) - 1 / 2)..((n : ℝ) - 1 / 2), f y :=
        intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) - 1 / 2)
          fun k _ => hfc.intervalIntegrable _ _
    _ ≤ ∫ y, f y := by
        rw [intervalIntegral.integral_of_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])]
        exact setIntegral_le_integral hint (ae_of_all _ fun y => (Real.exp_pos _).le)
    _ = _ := hall

/-- Gaussian upper bound on the entropy of a law on `ℕ` in terms of its variance. -/
theorem entropy_le_gauss {U : ℕ → ℝ} {m v h : ℝ} (hU : ∀ s, 0 ≤ U s) (hU1 : HasSum U 1)
    (hv0 : 0 ≤ v) (hv : HasSum (fun s : ℕ => U s * ((s : ℝ) - m) ^ 2) v)
    (hh : HasSum (fun s => U s * Real.log (U s)) h) :
    -(1 / 2 * Real.log (2 * Real.pi * Real.exp 1 * (v + 1 / 12))) ≤ h := by
  set w := v + 1 / 12 with hw
  have hw0 : 0 < w := by positivity
  set N := √(2 * Real.pi * w) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  set ℓ : ℕ → ℝ := fun s => -(((s : ℝ) - m) ^ 2 + 1 / 12) / (2 * w) - Real.log N with hℓ
  have hexp : ∀ s, Real.exp (ℓ s) = Real.exp (-(((s : ℝ) - m) ^ 2 + 1 / 12) / (2 * w)) / N := by
    intro s; rw [hℓ, Real.exp_sub, Real.exp_log hN0]
  have hpart : ∀ n, ∑ s ∈ range n, Real.exp (ℓ s) ≤ 1 := by
    intro n
    simp_rw [hexp]
    rw [← sum_div, div_le_one hN0]
    exact gauss_partial m hw0 n
  have hs : Summable fun s => Real.exp (ℓ s) :=
    summable_of_sum_range_le (fun s => (Real.exp_pos _).le) hpart
  have ht : ∑' s, Real.exp (ℓ s) ≤ 1 :=
    Real.tsum_le_of_sum_range_le (fun s => (Real.exp_pos _).le) hpart
  have hℓs : HasSum (fun s => U s * ℓ s) (-(v + 1 / 12 * 1) / (2 * w) - 1 * Real.log N) := by
    have := (((hv.add (hU1.mul_left (1 / 12))).neg).div_const (2 * w)).sub
      (hU1.mul_right (Real.log N))
    refine this.congr_fun fun s => ?_
    simp only [hℓ]; ring
  have key := hasSum_le (fun s => ?_) (hℓs.sub hh) (hs.hasSum.sub hU1)
  · have e1 : -(v + 1 / 12 * 1) / (2 * w) = -(1 / 2) := by rw [mul_one, ← hw]; field_simp
    have e2 : Real.log N = 1 / 2 * Real.log (2 * Real.pi * w) := by
      rw [hN, Real.log_sqrt (by positivity)]; ring
    have e3 : Real.log (2 * Real.pi * Real.exp 1 * w) = Real.log (2 * Real.pi * w) + 1 := by
      rw [show 2 * Real.pi * Real.exp 1 * w = 2 * Real.pi * w * Real.exp 1 by ring,
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [e1, one_mul, e2] at key
    rw [e3]; linarith
  · rcases (hU s).eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · have h1 : 0 < Real.exp (ℓ s) / U s := by positivity
      have h2 := Real.log_le_sub_one_of_pos h1
      rw [Real.log_div (Real.exp_pos _).ne' h0.ne', Real.log_exp] at h2
      have h3 : U s * (Real.exp (ℓ s) / U s) = Real.exp (ℓ s) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]

/-- Second moment of a row. -/
lemma W_second (h0 : 0 < p) (h1 : p < 1) (r : ℕ) :
    HasSum (fun s : ℕ => W p r s * (((s + 1 : ℕ) : ℝ) * ((s + 2 : ℕ) : ℝ)))
      (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) / (1 - p) ^ 2) := by
  have hq : 0 < 1 - p := by linarith
  have h := (W_mean h0 h1 (r + 1)).mul_left (((r + 1 : ℕ) : ℝ) / (1 - p))
  have h2 := (hasSum_nat_add_iff' 1).2 h
  simp only [range_one, sum_singleton, W_zero (Nat.succ_pos r), mul_zero, sub_zero, zero_mul] at h2
  have e : ((r + 1 : ℕ) : ℝ) / (1 - p) * (((r + 1 + 1 : ℕ) : ℝ) / (1 - p)) =
      ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) / (1 - p) ^ 2 := by push_cast; field_simp; ring
  rw [e] at h2
  refine h2.congr_fun fun s => ?_
  by_cases hs : r ≤ s
  · rw [W_eq hs, W_eq (Nat.succ_le_succ hs), Nat.succ_sub_succ]
    have hch : ((s + 1 : ℕ) : ℝ) * (s.choose r : ℝ) =
        ((s + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq s r
    rw [pow_succ (1 - p) (r + 1), div_mul_eq_mul_div, eq_div_iff hq.ne']
    linear_combination (p ^ (s - r) * (1 - p) ^ (r + 1) * (1 - p) * ((s + 2 : ℕ) : ℝ)) * hch
  · rw [W_zero (by omega), W_zero (by omega)]; simp

/-- Variance of a row, in the zero-based output index. -/
lemma W_var (h0 : 0 < p) (h1 : p < 1) (r : ℕ) :
    HasSum (fun s : ℕ => W p r s * ((s : ℝ) - (((r + 1 : ℕ) : ℝ) / (1 - p) - 1)) ^ 2)
      (((r + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2) := by
  have hq : 1 - p ≠ 0 := by linarith
  set μ := ((r + 1 : ℕ) : ℝ) / (1 - p) with hμ
  have h := ((W_second h0 h1 r).sub ((W_mean h0 h1 r).mul_right (1 + 2 * μ))).add
    ((W_hasSum h0 h1 r).mul_right (μ ^ 2))
  have e : ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) / (1 - p) ^ 2 -
      ((r + 1 : ℕ) : ℝ) / (1 - p) * (1 + 2 * μ) + 1 * μ ^ 2 =
      ((r + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 := by
    rw [hμ]; push_cast; field_simp; ring
  rw [e] at h
  refine h.congr_fun fun s => ?_
  push_cast; ring

/-- The negative entropy of a row is at least `-(1/2) log (2 π e (r p / q² + 1/12))`. -/
theorem row_entropy_bound (h0 : 0 < p) (h1 : p < 1) (r : ℕ) {h : ℝ}
    (hh : HasSum (fun s => W p r s * Real.log (W p r s)) h) :
    -(1 / 2 * Real.log (2 * Real.pi * Real.exp 1 *
      (((r + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12))) ≤ h :=
  entropy_le_gauss (W_nonneg h0 h1 r) (W_hasSum h0 h1 r) (by positivity) (W_var h0 h1 r) hh

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
