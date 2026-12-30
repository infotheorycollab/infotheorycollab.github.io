import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LocalCauchy
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SmoothSeries

import Mathlib.Analysis.Complex.RealDeriv

/-! A quantitative finite-order differentiation criterion for countable output divergences, with order-dependent interval. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Metric Set

def jet (F : ℕ → ℂ → ℂ) (j n : ℕ) (x : ℝ) := (iteratedDeriv j (F n) (x:ℂ)).re

theorem jet_deriv (F : ℕ → ℂ → ℂ) (j n : ℕ) (x : ℝ) (h : AnalyticAt ℂ (F n) x) :
    HasDerivAt (jet F j n) (jet F (j+1) n x) x := by
  have hh : AnalyticAt ℂ (iteratedDeriv j (F n)) x := by
    rw [iteratedDeriv_eq_iterate]
    exact h.iterated_deriv j
  unfold jet
  rw [iteratedDeriv_succ]
  exact hh.differentiableAt.hasDerivAt.real_of_complex

def normalizedKL (f : ℕ → ℂ → ℂ) (n : ℕ) := klTerm ((1/2:ℝ)^(n+1)) (f n)

structure KLBounds (f : ℕ → ℂ → ℂ) (s : Set ℝ) (J : ℕ) (K L r : ℝ) : Prop where
  const : 1 ≤ K
  base : 1 ≤ L
  radius : 0 < r
  ratio : L^(2*J+2) < 2
  diff : ∀ n, ∀ x ∈ s, DifferentiableOn ℂ (f n) (ball (x:ℂ) r)
  upper : ∀ n, ∀ x ∈ s, ∀ z ∈ ball (x:ℂ) r, ‖f n z‖ ≤ K*L^(n+1)
  lower : ∀ n, ∀ x ∈ s, 1 ≤ K*L^(n+1)*(f n x).re

variable {f : ℕ → ℂ → ℂ} {s : Set ℝ} {J : ℕ} {K L r : ℝ}

theorem KLBounds.estimate (h : KLBounds f s J K L r) (n : ℕ) (x : ℝ) (hx : x ∈ s) :
    AnalyticAt ℂ (normalizedKL f n) x ∧ ∀ j : ℕ, ‖iteratedDeriv j (normalizedKL f n) (x:ℂ)‖ ≤
      (j.factorial * (2+π) * (4/r)^j) * ((1/2:ℝ)^(n+1) * (K*L^(n+1))^(2*j+2)) :=
  kl_bound h.radius (one_le_mul_of_one_le_of_one_le h.const (one_le_pow₀ h.base))
    (h.diff n x hx) (h.upper n x hx) (h.lower n x hx) _ (by positivity)

theorem KLBounds.majorant (h : KLBounds f s J K L r) (j : ℕ) (hj : j ≤ J) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, x ∈ s → ‖jet (normalizedKL f) j n x‖ ≤ u n := by
  let c := (j.factorial * (2+π) * (4/r)^j) * K^(2*j+2)
  let b := L^(2*j+2)/2
  have ht := h.base
  have hb : b < 1 := by
    have hv := (pow_le_pow_right₀ ht (by omega : 2*j+2 ≤ 2*J+2)).trans_lt h.ratio
    unfold b
    linarith
  have hp : 0 ≤ b := by unfold b; positivity
  refine ⟨_,((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hp hb)).mul_left c,?_⟩
  intro n x hx
  rw [jet,Real.norm_eq_abs]
  refine ((Complex.abs_re_le_norm _).trans ((h.estimate n x hx).2 j)).trans_eq ?_
  unfold c b
  rw [mul_pow,← pow_mul, Nat.mul_comm (n+1),pow_mul]
  simp only [div_pow,one_pow]
  ring

theorem KLBounds.series (h : KLBounds f s J K L r) (hs : Convex ℝ s)
    (hv : UniqueDiffOn ℝ s) (j : ℕ) (hj : j ≤ J) (x : ℝ) (hx : x ∈ s) :
    iteratedDerivWithin j (fun y => ∑' n, jet (normalizedKL f) 0 n y) s x =
      ∑' n, jet (normalizedKL f) j n x :=
  derivative_series hs hv _ h.majorant
    (fun k _ n y hy => (jet_deriv _ k n y (h.estimate n y hy).1).hasDerivWithinAt)
    j hj x hx

open Lean in
run_cmd do
  for nm in #[``jet_deriv,``KLBounds.estimate,``KLBounds.majorant,``KLBounds.series] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
