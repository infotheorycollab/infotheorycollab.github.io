import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SmoothSeries

import Mathlib.Analysis.Calculus.Taylor

/-! Taylor expansion on the nonnegative half-line from successively smaller closed intervals. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter Set
open scoped Topology

def rightCoeff (f : ℝ → ℝ) (j : ℕ) := iteratedDerivWithin j f (Ici 0) 0 / j.factorial

theorem interval_deriv (f : ℝ → ℝ) (j : ℕ) {x r : ℝ} (hx : x < r) :
    iteratedDerivWithin j f (Icc 0 r) x = iteratedDerivWithin j f (Ici 0) x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hs : Icc 0 r =ᶠ[𝓝 x] Ici 0 := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact ⟨fun h => h.1,fun h => ⟨h,le_of_lt hy⟩⟩
    have he : iteratedDerivWithin j f (Icc 0 r) =ᶠ[𝓝 x] iteratedDerivWithin j f (Ici 0) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_succ,derivWithin_congr_set hs,
      he.derivWithin_eq_of_nhds]

theorem right_taylor (f : ℝ → ℝ) (hz : f 0 = 0) {r : ℝ} (hr : 0 < r) (n : ℕ) (d : ℝ) :
    taylorWithinEval f n (Icc 0 r) 0 d =
      ∑ j ∈ range n, rightCoeff f (j+1) * d^(j+1) := by
  induction n with
  | zero => simp [taylor_within_zero_eval,hz]
  | succ n ih =>
    rw [taylorWithinEval_succ,ih,sum_range_succ,interval_deriv f _ hr,sub_zero,smul_eq_mul,
      rightCoeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem expansion (f : ℝ → ℝ) (hz : f 0 = 0)
    (hs : ∀ J : ℕ, ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ J f (Icc 0 r)) (n : ℕ) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ d ∈ Icc 0 r,
      |f d - ∑ j ∈ range n, rightCoeff f (j+1) * d^(j+1)| ≤ C*d^(n+1) := by
  obtain ⟨r,hr,h⟩ := hs (n+1)
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n:=n) (a:=0) (b:=r) (f:=f) (by simpa using h)
  refine ⟨max 1 C,r,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hr,?_⟩
  intro d hd
  have he := hC d hd
  rw [right_taylor f hz hr,sub_zero,Real.norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hd.1 _))

open Lean in
run_cmd do
  for nm in #[``interval_deriv,``right_taylor,``expansion] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
