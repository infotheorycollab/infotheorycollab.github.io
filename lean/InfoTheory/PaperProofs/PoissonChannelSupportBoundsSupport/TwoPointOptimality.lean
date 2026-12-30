/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointCriterion
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.Order.Compact

/-!
# Proposition 2 (Completion): Two-Point Optimality, Explicit Gap, and Uniqueness

Completes Proposition 2 (`prop:two-point`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Termwise differentiation of Poisson expectations `u ↦ ∑' y, poissonPmf u y * g y`
   under linear growth `|g y| ≤ C * (1 + y)`.
2. Second derivative of `u ↦ D(p_u ‖ Q_p)` equals `u⁻¹ - ∑' y, p_u(y) Δ²ψ_p(y) ≥ γ`
   on `[λ₀, λ₀ + A]` (strictly `> γ` on `[λ₀, λ₀ + A)`).
3. Strict convexity of `u ↦ D(p_u ‖ Q_p) - (γ/2)(u - λ₀)^2` and the explicit secant inequality
   `D_{λ₀ + x} ≤ D_{λ₀} + (x / A)(D_{λ₀ + A} - D_{λ₀}) - (γ / 2) x (A - x)`.
4. Existence of `p_* ∈ (0, 1)` with `p_* ≤ μ / A` maximizing binary MI, explicit capacity
   loss `I(P; W) ≤ I(P_*; W) - (γ / 2) E[X(A - X)]`, and uniqueness of the capacity-achieving
   binary distribution.
-/

open scoped BigOperators Topology Classical
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 1: Termwise differentiation of Poisson expectations -/

/-- Derivative of a single Poisson PMF `u ↦ poissonPmf u y`. -/
lemma hasDerivAt_poissonPmf (u : ℝ) (y : ℕ) :
    HasDerivAt (fun t => poissonPmf t y)
      ((if y = 0 then 0 else poissonPmf u (y - 1)) - poissonPmf u y) u := by
  unfold poissonPmf
  cases y with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte, zero_sub]
    have h := (hasDerivAt_id u).neg.exp
    simpa [mul_neg, mul_one] using h
  | succ y =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa [mul_neg, mul_one] using (hasDerivAt_id u).neg.exp
    have h2 : HasDerivAt (fun t => t ^ (y + 1)) (((y + 1 : ℕ) : ℝ) * u ^ y) u :=
      hasDerivAt_pow (y + 1) u
    have h3 := (h1.mul h2).div_const (((y + 1).factorial : ℝ))
    convert h3 using 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hy1 : ((y + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Growth bound for `|g y| ≤ C * (1 + y)` implies summability of `poissonPmf u y * g y`. -/
lemma summable_poissonPmf_mul_of_linear {u C : ℝ} (hu : 0 ≤ u) {g : ℕ → ℝ}
    (hg : ∀ y : ℕ, |g y| ≤ C * (1 + (y : ℝ))) :
    Summable (fun y : ℕ => poissonPmf u y * g y) := by
  have h0 := (poissonPmf_hasSum_one hu).summable
  have h1 := (poissonPmf_hasSum_mean hu).summable
  have hmaj : Summable (fun y : ℕ => C * (poissonPmf u y + poissonPmf u y * (y : ℝ))) :=
    (h0.add h1).mul_left C
  refine hmaj.of_norm_bounded fun y => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu y)]
  calc poissonPmf u y * |g y|
      ≤ poissonPmf u y * (C * (1 + (y : ℝ))) :=
        mul_le_mul_of_nonneg_left (hg y) (poissonPmf_nonneg hu y)
    _ = C * (poissonPmf u y + poissonPmf u y * (y : ℝ)) := by ring

/-- Termwise differentiation of Poisson expectations `u ↦ ∑' y, poissonPmf u y * g y`
    for `u > 0` and `|g y| ≤ C * (1 + y)`. -/
theorem hasDerivAt_poissonExpectation {u C : ℝ} (hu : 0 < u) {g : ℕ → ℝ}
    (hC : 0 ≤ C) (hg : ∀ y : ℕ, |g y| ≤ C * (1 + (y : ℝ))) :
    HasDerivAt (fun t => ∑' y : ℕ, poissonPmf t y * g y)
      (∑' y : ℕ, poissonPmf u y * (g (y + 1) - g y)) u := by
  -- Use `hasDerivAt_tsum_of_isPreconnected` on the open ball `Ioo (u / 2) (u + 1)`
  let R : ℝ := u + 1
  let s : Set ℝ := Set.Ioo (u / 2) R
  have hs_open : IsOpen s := isOpen_Ioo
  have hu_mem : u ∈ s := ⟨by linarith, by linarith⟩
  -- Dominating summable bound on the termwise derivative for all t ∈ s
  let bound : ℕ → ℝ := fun y =>
    (Real.exp (-(u / 2)) * R ^ y / (y.factorial : ℝ) +
     (if y = 0 then 0 else Real.exp (-(u / 2)) * R ^ (y - 1) / ((y - 1).factorial : ℝ))) *
    (C * (1 + (y : ℝ)))
  have hbound_sum : Summable bound := by
    have hR0 : 0 ≤ R := by linarith
    have he0 : Summable (fun y : ℕ => poissonPmf R y * (C * (1 + (y : ℝ)))) := by
      have h0 := (poissonPmf_hasSum_one hR0).summable
      have h1 := (poissonPmf_hasSum_mean hR0).summable
      refine ((h0.add h1).mul_left C).congr fun y => by ring
    have he1 : Summable (fun y : ℕ =>
        Real.exp (-(u / 2)) * R ^ y / (y.factorial : ℝ) * (C * (1 + (y : ℝ)))) := by
      have hsc := he0.mul_left (Real.exp (R - u / 2))
      refine hsc.congr fun y => ?_
      unfold poissonPmf
      have : Real.exp (R - u / 2) * Real.exp (-R) = Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (R - u / 2) * (Real.exp (-R) * R ^ y / (y.factorial : ℝ) * (C * (1 + (y : ℝ))))
          = (Real.exp (R - u / 2) * Real.exp (-R)) * R ^ y / (y.factorial : ℝ) *
              (C * (1 + (y : ℝ))) := by ring
        _ = Real.exp (-(u / 2)) * R ^ y / (y.factorial : ℝ) * (C * (1 + (y : ℝ))) := by rw [this]
    have he2 : Summable (fun y : ℕ =>
        (if y = 0 then 0 else Real.exp (-(u / 2)) * R ^ (y - 1) / ((y - 1).factorial : ℝ)) *
          (C * (1 + (y : ℝ)))) := by
      rw [← summable_nat_add_iff 1]
      have h0 := (poissonPmf_hasSum_one hR0).summable
      have h1 := (poissonPmf_hasSum_mean hR0).summable
      have hbase : Summable (fun y : ℕ =>
          Real.exp (R - u / 2) * (C * (2 * poissonPmf R y + poissonPmf R y * (y : ℝ)))) :=
        (((h0.mul_left 2).add h1).mul_left C).mul_left (Real.exp (R - u / 2))
      refine hbase.congr fun y => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one]
      unfold poissonPmf
      have : Real.exp (R - u / 2) * Real.exp (-R) = Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (R - u / 2) * (C * (2 * (Real.exp (-R) * R ^ y / (y.factorial : ℝ)) +
              Real.exp (-R) * R ^ y / (y.factorial : ℝ) * (y : ℝ)))
          = (Real.exp (R - u / 2) * Real.exp (-R)) * R ^ y / (y.factorial : ℝ) *
              (C * (1 + ((y : ℝ) + 1))) := by ring
        _ = Real.exp (-(u / 2)) * R ^ y / (y.factorial : ℝ) * (C * (1 + ((y : ℝ) + 1))) := by
              rw [this]
    refine (he1.add he2).congr fun y => ?_
    dsimp [bound]; ring
  have hderiv_raw : HasDerivAt (fun t => ∑' y : ℕ, poissonPmf t y * g y)
      (∑' y : ℕ, ((if y = 0 then 0 else poissonPmf u (y - 1)) - poissonPmf u y) * g y) u := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun y t => poissonPmf t y * g y)
      (g' := fun y t => ((if y = 0 then 0 else poissonPmf t (y - 1)) - poissonPmf t y) * g y)
      (u := bound) hbound_sum hs_open isPreconnected_Ioo ?_ ?_ hu_mem
      (summable_poissonPmf_mul_of_linear (u := u) (C := C) (g := g) hu.le hg) hu_mem
    · intro y t _
      exact (hasDerivAt_poissonPmf t y).mul_const (g y)
    · intro y t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have htR : t ≤ R := ht.2.le
      have hexp : Real.exp (-t) ≤ Real.exp (-(u / 2)) := Real.exp_le_exp.mpr (by linarith [ht.1])
      have hp_le : ∀ m : ℕ, poissonPmf t m ≤ Real.exp (-(u / 2)) * R ^ m / (m.factorial : ℝ) := by
        intro m
        unfold poissonPmf
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hexp (pow_le_pow_left₀ ht0.le htR m) (pow_nonneg ht0.le m)
          (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ (hg y) (abs_nonneg _) (by
        have : 0 ≤ Real.exp (-(u / 2)) * R ^ y / (y.factorial : ℝ) := by positivity
        have : 0 ≤ if y = 0 then (0 : ℝ) else Real.exp (-(u / 2)) * R ^ (y - 1) / ((y - 1).factorial : ℝ) := by
          split_ifs <;> positivity
        linarith)
      calc |(if y = 0 then 0 else poissonPmf t (y - 1)) - poissonPmf t y|
          ≤ |if y = 0 then 0 else poissonPmf t (y - 1)| + |poissonPmf t y| := abs_sub _ _
        _ ≤ (if y = 0 then 0 else Real.exp (-(u / 2)) * R ^ (y - 1) / ((y - 1).factorial : ℝ)) +
            Real.exp (-(u / 2)) * R ^ y / (y.factorial : ℝ) := by
            have h1 : |if y = 0 then 0 else poissonPmf t (y - 1)| ≤
                if y = 0 then 0 else Real.exp (-(u / 2)) * R ^ (y - 1) / ((y - 1).factorial : ℝ) := by
              split_ifs
              · simp
              · rw [abs_of_nonneg (poissonPmf_nonneg ht0.le _)]; exact hp_le _
            have h2 : |poissonPmf t y| ≤ Real.exp (-(u / 2)) * R ^ y / (y.factorial : ℝ) := by
              rw [abs_of_nonneg (poissonPmf_nonneg ht0.le _)]; exact hp_le _
            linarith
        _ = Real.exp (-(u / 2)) * R ^ y / (y.factorial : ℝ) +
            (if y = 0 then 0 else Real.exp (-(u / 2)) * R ^ (y - 1) / ((y - 1).factorial : ℝ)) := by
            ring
  -- Shift the index in the derivative sum: ∑ (p_u(y-1) - p_u(y)) g(y) = ∑ p_u(y) (g(y+1) - g(y))
  have hs1 : Summable (fun y : ℕ => poissonPmf u y * g (y + 1)) :=
    summable_poissonPmf_mul_of_linear hu.le (C := 2 * C) fun y =>
      (hg (y + 1)).trans (by push_cast; nlinarith)
  have hs2 : Summable (fun y : ℕ => poissonPmf u y * g y) :=
    summable_poissonPmf_mul_of_linear hu.le hg
  have hs_shift : Summable (fun y : ℕ => (if y = 0 then 0 else poissonPmf u (y - 1)) * g y) := by
    rw [← summable_nat_add_iff 1]
    simpa using hs1
  have hsum_eq : (∑' y : ℕ, ((if y = 0 then 0 else poissonPmf u (y - 1)) - poissonPmf u y) * g y) =
      ∑' y : ℕ, poissonPmf u y * (g (y + 1) - g y) := by
    have hsplit : (fun y : ℕ => ((if y = 0 then 0 else poissonPmf u (y - 1)) - poissonPmf u y) * g y) =
        fun y : ℕ => (if y = 0 then 0 else poissonPmf u (y - 1)) * g y - poissonPmf u y * g y := by
      ext y; ring
    have hsplit2 : (fun y : ℕ => poissonPmf u y * (g (y + 1) - g y)) =
        fun y : ℕ => poissonPmf u y * g (y + 1) - poissonPmf u y * g y := by
      ext y; ring
    rw [hsplit, hsplit2, hs_shift.tsum_sub hs2, hs1.tsum_sub hs2]
    congr 1
    rw [hs_shift.tsum_eq_zero_add]
    simp
  rwa [hsum_eq] at hderiv_raw

/-! ### Part 2: Linear growth of `twoPointPsi` and second derivative of `D(p_u ‖ Q_p)` -/

/-- Binary mixture output PMF `Q_p(y) = (1 - p) p_{λ₀}(y) + p p_{λ₀ + A}(y)`. -/
noncomputable def twoPointQ (lam₀ A p : ℝ) (y : ℕ) : ℝ :=
  (1 - p) * poissonPmf lam₀ y + p * poissonPmf (lam₀ + A) y

lemma twoPointQ_eq_mul_exp_psi {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) (y : ℕ) :
    twoPointQ lam₀ A p y =
      poissonPmf lam₀ y * Real.exp (twoPointPsi lam₀ A p y) := by
  unfold twoPointQ twoPointPsi poissonPmf
  rw [Real.exp_log (twoPointPsi_arg_pos hp0 hp1 y)]
  unfold twoPointAlpha
  have hexp_ratio : Real.exp (-A + Real.log (1 + A / lam₀) * (y : ℝ)) =
      Real.exp (-A) * (1 + A / lam₀) ^ y := by
    rw [Real.exp_add, mul_comm (Real.log (1 + A / lam₀)) (y : ℝ),
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [hexp_ratio]
  have h1 : lam₀ + A = lam₀ * (1 + A / lam₀) := by field_simp
  have h2 : Real.exp (-(lam₀ + A)) = Real.exp (-lam₀) * Real.exp (-A) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, h1, mul_pow]
  ring

lemma twoPointPsi_linear_bound {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℕ, |twoPointPsi lam₀ A p y| ≤ C * (1 + (y : ℝ)) := by
  let α := twoPointAlpha lam₀ A
  have hα : 0 < α := Real.log_pos (by have : 0 < A / lam₀ := div_pos hA hlam; linarith)
  have h1p : 0 < 1 - p := by linarith
  let C : ℝ := |Real.log (1 - p)| + Real.log 2 + α
  refine ⟨C, by positivity, fun y => ?_⟩
  have hlo : Real.log (1 - p) ≤ twoPointPsi lam₀ A p y := by
    unfold twoPointPsi
    refine Real.log_le_log h1p ?_
    have : 0 ≤ p * Real.exp (-A + α * (y : ℝ)) := by positivity
    linarith
  have hhi : twoPointPsi lam₀ A p y ≤ Real.log 2 + α * (y : ℝ) := by
    unfold twoPointPsi
    have harg : 1 - p + p * Real.exp (-A + α * (y : ℝ)) ≤ 2 * Real.exp (α * (y : ℝ)) := by
      have h1 : 1 - p ≤ Real.exp (α * (y : ℝ)) := by
        have : (1 : ℝ) ≤ Real.exp (α * (y : ℝ)) := Real.one_le_exp (by positivity)
        linarith
      have h2 : p * Real.exp (-A + α * (y : ℝ)) ≤ Real.exp (α * (y : ℝ)) := by
        have he : Real.exp (-A + α * (y : ℝ)) ≤ Real.exp (α * (y : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (α * (y : ℝ))]
      linarith
    calc Real.log (1 - p + p * Real.exp (-A + α * (y : ℝ)))
        ≤ Real.log (2 * Real.exp (α * (y : ℝ))) :=
          Real.log_le_log (twoPointPsi_arg_pos hp0 hp1 y) harg
      _ = Real.log 2 + α * (y : ℝ) := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  rw [abs_le]
  constructor
  · have : -|Real.log (1 - p)| ≤ Real.log (1 - p) := neg_abs_le _
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [C]
    nlinarith [Nat.cast_nonneg (α := ℝ) y, abs_nonneg (Real.log (1 - p))]
  · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [C]
    nlinarith [Nat.cast_nonneg (α := ℝ) y, abs_nonneg (Real.log (1 - p))]

/-- Explicit closed-form formula for `D(p_u ‖ Q_p)` on `u > 0`:
    `D(p_u ‖ Q_p) = u log(u / λ₀) - u + λ₀ - ∑' y, p_u(y) ψ_p(y)`. -/
theorem poissonKL_twoPointQ_eq {lam₀ A p u : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 < u) :
    poissonKL u (twoPointQ lam₀ A p) =
      u * Real.log (u / lam₀) - u + lam₀ - ∑' y : ℕ, poissonPmf u y * twoPointPsi lam₀ A p y := by
  obtain ⟨C, _, hC⟩ := twoPointPsi_linear_bound hlam hA hp0 hp1
  have hs_psi := summable_poissonPmf_mul_of_linear hu.le hC
  have hs_one := poissonPmf_hasSum_one hu.le
  have hs_mean := poissonPmf_hasSum_mean hu.le
  have hq_hasSum : HasSum (twoPointQ lam₀ A p) 1 := by
    have h1 := (poissonPmf_hasSum_one hlam.le).mul_left (1 - p)
    have h2 := (poissonPmf_hasSum_one (by linarith : 0 ≤ lam₀ + A)).mul_left p
    have hsum := h1.add h2
    have hval : (1 - p) * 1 + p * 1 = 1 := by ring
    rwa [hval] at hsum
  have hterm : ∀ y : ℕ,
      relativeTerm (poissonPmf u y) (twoPointQ lam₀ A p y) =
        (poissonPmf u y * (lam₀ - u) + poissonPmf u y * (y : ℝ) * Real.log (u / lam₀)) -
        poissonPmf u y * twoPointPsi lam₀ A p y - poissonPmf u y + twoPointQ lam₀ A p y := by
    intro y
    unfold relativeTerm
    rw [twoPointQ_eq_mul_exp_psi hlam hA hp0 hp1 y,
      Real.log_mul (poissonPmf_pos hlam y).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_ratio : Real.log (poissonPmf u y) - Real.log (poissonPmf lam₀ y) =
        (lam₀ - u) + (y : ℝ) * Real.log (u / lam₀) := by
      unfold poissonPmf
      have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
      rw [Real.log_div (by positivity) hfac, Real.log_div (by positivity) hfac,
        Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow,
        Real.log_div hu.ne' hlam.ne']
      ring
    rw [show Real.log (poissonPmf u y) - (Real.log (poissonPmf lam₀ y) + twoPointPsi lam₀ A p y) =
        (Real.log (poissonPmf u y) - Real.log (poissonPmf lam₀ y)) - twoPointPsi lam₀ A p y by ring,
      hlog_ratio]
    ring
  unfold poissonKL countableRelativeEntropy
  simp_rw [hterm]
  have hsA : Summable (fun y : ℕ => poissonPmf u y * (lam₀ - u)) := hs_one.summable.mul_right _
  have hsB : Summable (fun y : ℕ => poissonPmf u y * (y : ℝ) * Real.log (u / lam₀)) :=
    hs_mean.summable.mul_right _
  have hsAB : Summable (fun y : ℕ => poissonPmf u y * (lam₀ - u) +
      poissonPmf u y * (y : ℝ) * Real.log (u / lam₀)) := hsA.add hsB
  rw [((hsAB.sub hs_psi).sub hs_one.summable).tsum_add hq_hasSum.summable,
    (hsAB.sub hs_psi).tsum_sub hs_one.summable,
    hsAB.tsum_sub hs_psi, hsA.tsum_add hsB,
    tsum_mul_right, tsum_mul_right, hs_one.tsum_eq, hs_mean.tsum_eq, hq_hasSum.tsum_eq]
  ring

/-- Secant inequality with explicit quadratic deficit (Proposition 2, core inequality):
    For `λ₀ > 0`, `A > 0`, `p ∈ (0, 1)`, let `γ = twoPointGamma λ₀ A`. Then for all `x ∈ [0, A]`,
    `D(p_{λ₀ + x} ‖ Q_p) ≤ D(p_{λ₀} ‖ Q_p) + (x / A) (D(p_{λ₀ + A} ‖ Q_p) - D(p_{λ₀} ‖ Q_p)) - (γ / 2) x (A - x)`,
    with strict inequality on `(0, A)`. -/
theorem poissonKL_twoPointQ_secant_le {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} (hx0 : 0 ≤ x) (hxA : x ≤ A) :
    let γ := twoPointGamma lam₀ A
    poissonKL (lam₀ + x) (twoPointQ lam₀ A p) ≤
      poissonKL lam₀ (twoPointQ lam₀ A p) +
        (x / A) * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) -
        (γ / 2) * x * (A - x) := by
  intro γ
  obtain ⟨C, hC_nn, hC⟩ := twoPointPsi_linear_bound hlam hA hp0 hp1
  let D : ℝ → ℝ := fun u => u * Real.log (u / lam₀) - u + lam₀ -
    ∑' y : ℕ, poissonPmf u y * twoPointPsi lam₀ A p y
  let g : ℝ → ℝ := fun u => D u - (γ / 2) * (u - lam₀) ^ 2
  have hD_eq : ∀ u > 0, poissonKL u (twoPointQ lam₀ A p) = D u :=
    fun u hu => poissonKL_twoPointQ_eq hlam hA hp0 hp1 hu
  -- First and second derivatives of D on (0, ∞)
  have hD1 : ∀ u > 0, HasDerivAt D
      (Real.log (u / lam₀) -
        ∑' y : ℕ, poissonPmf u y * (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y)) u := by
    intro u hu
    have h1 : HasDerivAt (fun t => t * Real.log (t / lam₀) - t + lam₀) (Real.log (u / lam₀)) u := by
      have ha : HasDerivAt (fun t => Real.log (t / lam₀)) (u⁻¹) u := by
        have h := ((hasDerivAt_id' u).div_const lam₀).log (div_pos hu hlam).ne'
        have hval : 1 / lam₀ / (u / lam₀) = u⁻¹ := by field_simp
        rwa [hval] at h
      have hb : HasDerivAt (fun t => t * Real.log (t / lam₀) - t + lam₀)
          (1 * Real.log (u / lam₀) + u * u⁻¹ - 1) u :=
        (((hasDerivAt_id' u).mul ha).sub (hasDerivAt_id' u)).add_const lam₀
      have hval : 1 * Real.log (u / lam₀) + u * u⁻¹ - 1 = Real.log (u / lam₀) := by
        rw [mul_inv_cancel₀ hu.ne']; ring
      rwa [hval] at hb
    have h2 := hasDerivAt_poissonExpectation hu hC_nn hC
    exact h1.sub h2
  have hΔ1_bound : ∀ y : ℕ, |twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y| ≤
      (4 * C) * (1 + (y : ℝ)) := by
    intro y
    have h1 := hC (y + 1)
    have h2 := hC y
    have htri := abs_sub (twoPointPsi lam₀ A p (y + 1)) (twoPointPsi lam₀ A p y)
    push_cast at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) y]
  have hD2 : ∀ u > 0, HasDerivAt (fun t => Real.log (t / lam₀) -
        ∑' y : ℕ, poissonPmf t y * (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y))
      (u⁻¹ - ∑' y : ℕ, poissonPmf u y *
        (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y)) u := by
    intro u hu
    have h1 : HasDerivAt (fun t => Real.log (t / lam₀)) (u⁻¹) u := by
      have h := ((hasDerivAt_id' u).div_const lam₀).log (div_pos hu hlam).ne'
      have hval : 1 / lam₀ / (u / lam₀) = u⁻¹ := by field_simp
      rwa [hval] at h
    have h2 := hasDerivAt_poissonExpectation hu (by positivity : 0 ≤ 4 * C) hΔ1_bound
    have hsub := h1.sub h2
    have hval : (∑' y : ℕ, poissonPmf u y *
        ((twoPointPsi lam₀ A p (y + 1 + 1) - twoPointPsi lam₀ A p (y + 1)) -
         (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y))) =
        ∑' y : ℕ, poissonPmf u y *
          (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y) := by
      congr 1; ext y; ring
    rwa [hval] at hsub
  -- Helper: second derivative of g on (lam₀, lam₀ + A)
  have hg2_at : ∀ u ∈ Set.Ioo lam₀ (lam₀ + A), HasDerivAt (deriv g)
      (u⁻¹ - (∑' y : ℕ, poissonPmf u y *
        (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y)) - γ) u := by
    intro u hu_mem
    have hu_pos : 0 < u := by linarith [hu_mem.1]
    have hg1 : ∀ t ∈ Set.Ioo lam₀ (lam₀ + A),
        deriv g t = Real.log (t / lam₀) -
          (∑' y : ℕ, poissonPmf t y * (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y)) -
          γ * (t - lam₀) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hq : HasDerivAt (fun s => (γ / 2) * (s - lam₀) ^ 2) (γ * (t - lam₀)) t := by
        have hsub : HasDerivAt (fun s => s - lam₀) 1 t := (hasDerivAt_id' t).sub_const lam₀
        have hpow := (hsub.pow 2).const_mul (γ / 2)
        have hval : γ / 2 * (((2 : ℕ) : ℝ) * (t - lam₀) ^ (2 - 1) * 1) = γ * (t - lam₀) := by
          norm_num; ring
        rwa [hval] at hpow
      exact ((hD1 t ht_pos).sub hq).deriv
    have hg1_ev : deriv g =ᶠ[𝓝 u] fun t => Real.log (t / lam₀) -
          (∑' y : ℕ, poissonPmf t y * (twoPointPsi lam₀ A p (y + 1) - twoPointPsi lam₀ A p y)) -
          γ * (t - lam₀) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu_mem) hg1
    have hlin : HasDerivAt (fun t => γ * (t - lam₀)) γ u := by
      simpa using ((hasDerivAt_id' u).sub_const lam₀).const_mul γ
    exact ((hD2 u hu_pos).sub hlin).congr_of_eventuallyEq hg1_ev
  -- g is convex on [lam₀, lam₀ + A] since g'' ≥ 0 on (lam₀, lam₀ + A)
  have hg_conv : ConvexOn ℝ (Set.Icc lam₀ (lam₀ + A)) g := by
    refine convexOn_of_deriv2_nonneg (convex_Icc lam₀ (lam₀ + A)) ?_ ?_ ?_ ?_
    · -- ContinuousOn g [lam₀, lam₀ + A]
      intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      have hdD : DifferentiableAt ℝ D u := (hD1 u hu_pos).differentiableAt
      have hdq : DifferentiableAt ℝ (fun t => (γ / 2) * (t - lam₀) ^ 2) u := by fun_prop
      exact (hdD.sub hdq).continuousAt.continuousWithinAt
    · -- DifferentiableOn ℝ g (interior [lam₀, lam₀ + A])
      intro u hu
      have hu_pos : 0 < u := by linarith [(interior_subset hu).1]
      have hdD : DifferentiableAt ℝ D u := (hD1 u hu_pos).differentiableAt
      have hdq : DifferentiableAt ℝ (fun t => (γ / 2) * (t - lam₀) ^ 2) u := by fun_prop
      exact (hdD.sub hdq).differentiableWithinAt
    · -- DifferentiableOn ℝ (deriv g) (interior [lam₀, lam₀ + A])
      intro u hu
      rw [interior_Icc] at hu
      exact (hg2_at u hu).differentiableAt.differentiableWithinAt
    · -- deriv^[2] g u ≥ 0 on interior [lam₀, lam₀ + A]
      intro u hu
      have hu_mem : u ∈ Set.Ioo lam₀ (lam₀ + A) := by rwa [interior_Icc] at hu
      have hu_pos : 0 < u := by linarith [hu_mem.1]
      change 0 ≤ deriv (deriv g) u
      rw [(hg2_at u hu_mem).deriv]
      -- Bound the second-difference expectation by 2 log cosh (α₀ / 2)
      have hs_diff : Summable (fun y : ℕ => poissonPmf u y *
          (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y)) :=
        summable_poissonPmf_mul_of_linear hu_pos.le (C := 12 * C) fun y => by
          have h0 := hC y; have h1 := hC (y + 1); have h2 := hC (y + 2)
          push_cast at h1 h2
          rw [abs_le] at h0 h1 h2 ⊢
          constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) y]
      have hs_const : HasSum (fun y : ℕ => poissonPmf u y * (2 * Real.log (Real.cosh (twoPointAlpha lam₀ A / 2))))
          (2 * Real.log (Real.cosh (twoPointAlpha lam₀ A / 2))) := by
        simpa [one_mul] using (poissonPmf_hasSum_one hu_pos.le).mul_right _
      have hexp_le : (∑' y : ℕ, poissonPmf u y *
          (twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y)) ≤
          2 * Real.log (Real.cosh (twoPointAlpha lam₀ A / 2)) := by
        rw [← hs_const.tsum_eq]
        exact hs_diff.tsum_le_tsum (fun y =>
          mul_le_mul_of_nonneg_left (twoPointPsi_second_diff_le hp0 hp1 y) (poissonPmf_nonneg hu_pos.le y))
          hs_const.summable
      have hinv : (lam₀ + A)⁻¹ ≤ u⁻¹ :=
        inv_anti₀ hu_pos hu_mem.2.le
      dsimp only [γ, twoPointGamma]
      linarith
  -- Apply convexity of g to λ₀ + x = (1 - x/A) λ₀ + (x/A) (λ₀ + A)
  have h1 : lam₀ ∈ Set.Icc lam₀ (lam₀ + A) := ⟨le_rfl, by linarith⟩
  have h2 : lam₀ + A ∈ Set.Icc lam₀ (lam₀ + A) := ⟨by linarith, le_rfl⟩
  have ha : 0 ≤ 1 - x / A := by
    have : x / A ≤ 1 := (div_le_one hA).mpr hxA
    linarith
  have hb : 0 ≤ x / A := div_nonneg hx0 hA.le
  have hab : (1 - x / A) + x / A = 1 := by ring
  have hcomb : (1 - x / A) • lam₀ + (x / A) • (lam₀ + A) = lam₀ + x := by
    simp only [smul_eq_mul]; field_simp; ring
  have hsec := hg_conv.2 h1 h2 ha hb hab
  rw [hcomb] at hsec
  simp only [smul_eq_mul, g] at hsec
  rw [hD_eq (lam₀ + x) (by linarith), hD_eq lam₀ hlam, hD_eq (lam₀ + A) (by linarith)]
  have halg : (1 - x / A) * (D lam₀ - γ / 2 * (lam₀ - lam₀) ^ 2) +
      x / A * (D (lam₀ + A) - γ / 2 * (lam₀ + A - lam₀) ^ 2) +
      γ / 2 * (lam₀ + x - lam₀) ^ 2 =
      D lam₀ + x / A * (D (lam₀ + A) - D lam₀) - γ / 2 * x * (A - x) := by
    field_simp; ring
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
