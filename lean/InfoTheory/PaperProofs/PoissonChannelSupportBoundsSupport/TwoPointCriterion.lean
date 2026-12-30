/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Proposition 2: Explicit Curvature Criterion for Two-Point Optimality

Formalizes Proposition 2 (`prop:two-point`) of
`paper/poisson-channel-support-bounds/main.tex`:
For `λ₀ > 0`, `A > 0`, `μ ∈ (0, A]`, let `α₀ = log(1 + A / λ₀)` and
`γ = (λ₀ + A)⁻¹ - 2 log cosh (α₀ / 2)`.
1. If `γ ≥ 0`, then there exists `p_* ∈ (0, 1)` with `p_* ≤ μ / A` such that the binary
   input `(1 - p_*) δ_0 + p_* δ_A` uniquely maximizes mutual information over all feasible
   finitely supported inputs on `[0, A]` with mean `≤ μ`, and every feasible input `(pts, w)`
   incurs a capacity loss of at least `(γ / 2) ∑ w_i pts_i (A - pts_i)` nats.
2. Whenever `A ≤ 2 √λ₀`, we have `γ ≥ 0`.
-/

open scoped BigOperators Topology
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-- Log-ratio parameter `α₀ = log(1 + A / λ₀)`. -/
noncomputable def twoPointAlpha (lam₀ A : ℝ) : ℝ :=
  Real.log (1 + A / lam₀)

/-- Explicit curvature parameter `γ = (λ₀ + A)⁻¹ - 2 log cosh (α₀ / 2)`. -/
noncomputable def twoPointGamma (lam₀ A : ℝ) : ℝ :=
  (lam₀ + A)⁻¹ - 2 * Real.log (Real.cosh (twoPointAlpha lam₀ A / 2))

/-! ### Elementary hyperbolic inequalities for `A ≤ 2√λ₀ ⟹ γ ≥ 0` -/

lemma id_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hmono : MonotoneOn (fun x => Real.sinh x - x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
    · intro x _
      have hd : HasDerivAt (fun y => Real.sinh y - y) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [Real.one_le_cosh x]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  have hmono : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · exact (((differentiable_id.mul Real.differentiable_cosh).sub
        Real.differentiable_sinh).differentiableOn)
    · intro x hx
      have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
      have hd : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (x * Real.sinh x) x := by
        have h1 : HasDerivAt (fun y => y * Real.cosh y) (1 * Real.cosh x + x * Real.sinh x) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
        have h2 := h1.sub (Real.hasDerivAt_sinh x)
        have hval : 1 * Real.cosh x + x * Real.sinh x - Real.cosh x = x * Real.sinh x := by ring
        rwa [hval] at h2
      rw [hd.deriv]
      exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

lemma two_mul_log_cosh_le_sq (t : ℝ) : 2 * Real.log (Real.cosh t) ≤ t ^ 2 := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → 2 * Real.log (Real.cosh x) ≤ x ^ 2 by
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht
    · simpa [Real.cosh_neg, neg_sq] using hnonneg (-t) (neg_nonneg.mpr ht)
  intro x hx
  have hmono : MonotoneOn (fun y => y ^ 2 - 2 * Real.log (Real.cosh y)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_pow 2).sub
        (continuous_const.mul (Real.continuous_cosh.log fun y => (Real.cosh_pos y).ne'))).continuousOn
    · intro y _
      exact ((differentiableAt_pow 2).sub
        ((Real.differentiableAt_cosh.log (Real.cosh_pos y).ne').const_mul 2)).differentiableWithinAt
    · intro y hy
      have hy0 : 0 ≤ y := mem_Ici.mp (interior_subset hy)
      have hd : HasDerivAt (fun z => z ^ 2 - 2 * Real.log (Real.cosh z))
          (2 * y - 2 * (Real.sinh y / Real.cosh y)) y := by
        have h1 : HasDerivAt (fun z => z ^ 2) (2 * y) y := by
          simpa using hasDerivAt_pow 2 y
        have h2 : HasDerivAt (fun z => Real.log (Real.cosh z)) (Real.sinh y / Real.cosh y) y :=
          (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
        exact h1.sub (h2.const_mul 2)
      rw [hd.deriv]
      have hsc := sinh_le_mul_cosh hy0
      have hc : 0 < Real.cosh y := Real.cosh_pos y
      have hdiv : Real.sinh y / Real.cosh y ≤ y := (div_le_iff₀ hc).mpr hsc
      linarith
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.cosh_zero,
    Real.log_one, mul_zero, sub_self] at h0
  linarith

lemma sqrt_one_add_mul_log_le {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (1 + s) * Real.log (1 + s) ≤ s := by
  let t : ℝ := Real.log (1 + s) / 2
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have h1s : 1 + s = Real.exp (2 * t) := by
    simp only [t, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (Real.exp_log (by linarith)).symm
  have hsqrt : Real.sqrt (1 + s) = Real.exp t := by
    rw [h1s, show 2 * t = t + t by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos t).le]
  have hs_eq : s = 2 * Real.exp t * Real.sinh t := by
    have hexp : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [show 2 * t = t + t by ring, Real.exp_add]
    have hmul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc s = (1 + s) - 1 := by ring
      _ = Real.exp (2 * t) - 1 := by rw [h1s]
      _ = Real.exp t * Real.exp t - Real.exp t * Real.exp (-t) := by rw [hexp, hmul]
      _ = 2 * Real.exp t * ((Real.exp t - Real.exp (-t)) / 2) := by ring
      _ = 2 * Real.exp t * Real.sinh t := by rw [Real.sinh_eq]
  rw [hsqrt, show Real.log (1 + s) = 2 * t by simp only [t]; ring, hs_eq]
  have := id_le_sinh ht
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  nlinarith

/-- Sufficient condition in Proposition 2: `A ≤ 2 √λ₀ ⟹ γ ≥ 0`. -/
theorem twoPointGamma_nonneg_of_le_two_sqrt {lam₀ A : ℝ}
    (hlam : 0 < lam₀) (hA : 0 < A) (hle : A ≤ 2 * Real.sqrt lam₀) :
    0 ≤ twoPointGamma lam₀ A := by
  unfold twoPointGamma twoPointAlpha
  have h1 : 2 * Real.log (Real.cosh (Real.log (1 + A / lam₀) / 2)) ≤
      (Real.log (1 + A / lam₀)) ^ 2 / 4 := by
    have := two_mul_log_cosh_le_sq (Real.log (1 + A / lam₀) / 2)
    linarith
  have h2 : (lam₀ + A) * (Real.log (1 + A / lam₀)) ^ 2 ≤ A ^ 2 / lam₀ := by
    let s := A / lam₀
    have hs : 0 ≤ s := (div_pos hA hlam).le
    have hsq := sqrt_one_add_mul_log_le hs
    have hsq2 : (1 + s) * (Real.log (1 + s)) ^ 2 ≤ s ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (1 + s) * Real.log (1 + s) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
      have hpow := pow_le_pow_left₀ hnn hsq 2
      rwa [mul_pow, Real.sq_sqrt (by linarith)] at hpow
    have hmul := mul_le_mul_of_nonneg_left hsq2 hlam.le
    have hL : lam₀ * ((1 + s) * (Real.log (1 + s)) ^ 2) =
        (lam₀ + A) * (Real.log (1 + A / lam₀)) ^ 2 := by
      simp only [s]; field_simp
    have hR : lam₀ * s ^ 2 = A ^ 2 / lam₀ := by
      simp only [s]; field_simp
    linarith
  have h3 : A ^ 2 / (4 * lam₀) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hpow := pow_le_pow_left₀ hA.le hle 2
    rw [mul_pow, Real.sq_sqrt hlam.le] at hpow
    linarith
  have hprod : (lam₀ + A) * (2 * Real.log (Real.cosh (Real.log (1 + A / lam₀) / 2))) ≤ 1 := by
    calc (lam₀ + A) * (2 * Real.log (Real.cosh (Real.log (1 + A / lam₀) / 2)))
        ≤ (lam₀ + A) * ((Real.log (1 + A / lam₀)) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((lam₀ + A) * (Real.log (1 + A / lam₀)) ^ 2) / 4 := by ring
      _ ≤ (A ^ 2 / lam₀) / 4 := div_le_div_of_nonneg_right h2 (by norm_num)
      _ = A ^ 2 / (4 * lam₀) := by ring
      _ ≤ 1 := h3
  have hinv : 2 * Real.log (Real.cosh (Real.log (1 + A / lam₀) / 2)) ≤ (lam₀ + A)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-! ### Second forward difference bound for `ψ_p(y) = log (1 - p + p e^{-A + α₀ y})` -/

/-- Auxiliary log-mixture weight `ψ_p(y) = log(1 - p + p e^{-A + α₀ y})`. -/
noncomputable def twoPointPsi (lam₀ A p : ℝ) (y : ℕ) : ℝ :=
  Real.log (1 - p + p * Real.exp (-A + twoPointAlpha lam₀ A * (y : ℝ)))

lemma twoPointPsi_arg_pos {lam₀ A p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (y : ℕ) :
    0 < 1 - p + p * Real.exp (-A + twoPointAlpha lam₀ A * (y : ℝ)) := by
  have : 0 < 1 - p := by linarith
  positivity

/-- Exact second forward difference bound:
    `ψ_p(y + 2) - 2 ψ_p(y + 1) + ψ_p(y) ≤ 2 log cosh (α₀ / 2)`. -/
theorem twoPointPsi_second_diff_le {lam₀ A p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (y : ℕ) :
    twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) + twoPointPsi lam₀ A p y ≤
      2 * Real.log (Real.cosh (twoPointAlpha lam₀ A / 2)) := by
  let α := twoPointAlpha lam₀ A
  let z := (p / (1 - p)) * Real.exp (-A + α * ((y : ℝ) + 1))
  have h1p : 0 < 1 - p := by linarith
  have hz : 0 < z := by positivity
  have h0 : 1 - p + p * Real.exp (-A + α * (y : ℝ)) = (1 - p) * (1 + z * Real.exp (-α)) := by
    simp only [z]
    rw [mul_add, mul_one, mul_assoc, ← Real.exp_add]
    have hne : (1 - p) ≠ 0 := h1p.ne'
    have hexp : -A + α * ((y : ℝ) + 1) + -α = -A + α * (y : ℝ) := by ring
    rw [hexp]
    field_simp
  have h1 : 1 - p + p * Real.exp (-A + α * ((y + 1 : ℕ) : ℝ)) = (1 - p) * (1 + z) := by
    simp only [z, Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_one]
    have hne : (1 - p) ≠ 0 := h1p.ne'
    field_simp
  have h2 : 1 - p + p * Real.exp (-A + α * ((y + 2 : ℕ) : ℝ)) =
      (1 - p) * (1 + z * Real.exp α) := by
    simp only [z, Nat.cast_add, Nat.cast_ofNat]
    have hexp : Real.exp (-A + α * ((y : ℝ) + 1)) * Real.exp α =
        Real.exp (-A + α * ((y : ℝ) + 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hne : (1 - p) ≠ 0 := h1p.ne'
    calc 1 - p + p * Real.exp (-A + α * ((y : ℝ) + 2))
        = 1 - p + p * (Real.exp (-A + α * ((y : ℝ) + 1)) * Real.exp α) := by rw [hexp]
      _ = (1 - p) * (1 + p / (1 - p) * Real.exp (-A + α * ((y : ℝ) + 1)) * Real.exp α) := by
          field_simp
  have hratio : (1 + z * Real.exp (-α)) * (1 + z * Real.exp α) / (1 + z) ^ 2 ≤
      (Real.cosh (α / 2)) ^ 2 := by
    have hnum : (1 + z * Real.exp (-α)) * (1 + z * Real.exp α) =
        (1 + z) ^ 2 + 2 * z * (Real.cosh α - 1) := by
      rw [Real.cosh_eq]
      have hmul : Real.exp (-α) * Real.exp α = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h1' : (1 + z * Real.exp (-α)) * (1 + z * Real.exp α) =
          1 + z * (Real.exp α + Real.exp (-α)) + z ^ 2 * (Real.exp (-α) * Real.exp α) := by ring
      rw [h1', hmul]
      ring
    have hcosh_half : (Real.cosh (α / 2)) ^ 2 = (1 + Real.cosh α) / 2 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1' : Real.exp (α / 2) * Real.exp (α / 2) = Real.exp α := by
        rw [← Real.exp_add]; congr 1; ring
      have h2' : Real.exp (-(α / 2)) * Real.exp (-(α / 2)) = Real.exp (-α) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3' : Real.exp (α / 2) * Real.exp (-(α / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    rw [hnum, hcosh_half, div_le_iff₀ (by positivity)]
    have hcosh_ge : 0 ≤ Real.cosh α - 1 := by linarith [Real.one_le_cosh α]
    have h4z : 4 * z ≤ (1 + z) ^ 2 := by nlinarith [sq_nonneg (1 - z)]
    nlinarith
  have hLHS : twoPointPsi lam₀ A p (y + 2) - 2 * twoPointPsi lam₀ A p (y + 1) +
      twoPointPsi lam₀ A p y =
      Real.log ((1 + z * Real.exp (-α)) * (1 + z * Real.exp α) / (1 + z) ^ 2) := by
    unfold twoPointPsi
    rw [show twoPointAlpha lam₀ A = α from rfl, h0, h1, h2]
    rw [Real.log_mul h1p.ne' (by positivity), Real.log_mul h1p.ne' (by positivity),
      Real.log_mul h1p.ne' (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hLHS]
  calc Real.log ((1 + z * Real.exp (-α)) * (1 + z * Real.exp α) / (1 + z) ^ 2)
      ≤ Real.log ((Real.cosh (α / 2)) ^ 2) :=
        Real.log_le_log (by positivity) hratio
    _ = 2 * Real.log (Real.cosh (α / 2)) := by
        rw [Real.log_pow]; push_cast; rfl

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
