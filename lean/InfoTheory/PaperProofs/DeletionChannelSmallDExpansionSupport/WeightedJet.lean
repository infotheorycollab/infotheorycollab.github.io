import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.KLRegularity

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! Leibniz rule and finite summation of the dominated derivative series for a smooth real prefactor. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Set

def traceReal (F : ℂ → ℂ) (x : ℝ) := (F x).re

variable {f : ℕ → ℂ → ℂ} {s : Set ℝ} {J : ℕ} {K L r x : ℝ}

theorem trace_deriv (hv : UniqueDiffOn ℝ s) (hx : x ∈ s) (F : ℂ → ℂ)
    (ha : ∀ y ∈ s, AnalyticAt ℂ F y) (j : ℕ) :
    iteratedDerivWithin j (traceReal F) s x = (iteratedDeriv j F (x:ℂ)).re := by
  induction j generalizing x with
  | zero => simp [traceReal]
  | succ j ih =>
    rw [iteratedDerivWithin_succ,derivWithin_congr
      (f := jet (fun _ => F) j 0) (fun y hy => ih hy) (ih hx)]
    exact (jet_deriv (fun _ => F) j 0 x (ha x hx)).hasDerivWithinAt.derivWithin (hv x hx)

theorem KLBounds.weighted_series (h : KLBounds f s (J+1) K L r)
    (hs : Convex ℝ s) (hv : UniqueDiffOn ℝ s) (hx : x ∈ s)
    {g : ℝ → ℝ} (hg : ContDiffWithinAt ℝ J g s x) :
    HasSum (fun n => iteratedDerivWithin J (g * jet (normalizedKL f) 0 n) s x)
      (iteratedDerivWithin J (g * totalKL f) s x) := by
  have ht (n) : ContDiffWithinAt ℝ J (jet (normalizedKL f) 0 n) s x := by
    exact (h.estimate n x hx).1.contDiffAt.real_of_complex.contDiffWithinAt
  have he (i : ℕ) :
      HasSum (fun n => iteratedDerivWithin (J-i) (jet (normalizedKL f) 0 n) s x)
        (iteratedDerivWithin (J-i) (totalKL f) s x) := by
    obtain ⟨u,hu,hb⟩ := h.majorant (J-i) (by omega)
    have hh : Summable (fun n => jet (normalizedKL f) (J-i) n x) :=
      hu.of_norm_bounded (fun n => hb n x hx)
    unfold totalKL
    rw [h.series hs hv _ (by omega) x hx]
    have hw (n) : iteratedDerivWithin (J-i) (jet (normalizedKL f) 0 n) s x =
        jet (normalizedKL f) (J-i) n x := by
      simp only [jet]
      exact trace_deriv hv hx _ (fun y hy => (h.estimate n y hy).1) _
    simp_rw [hw]
    exact hh.hasSum
  rw [iteratedDerivWithin_mul hx hv hg (h.smooth hs hv x hx)]
  simp_rw [fun n => iteratedDerivWithin_mul hx hv hg (ht n)]
  exact hasSum_sum fun i _ => (he i).mul_left _

open Lean in
run_cmd do
  for nm in #[``trace_deriv,``KLBounds.weighted_series] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
