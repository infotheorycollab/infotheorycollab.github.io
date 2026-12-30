import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Variation
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FinitePressure

/-! Derivative of a complete transfer sweep along a complex affine family. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

def mix (v w : Word n → ℂ) (u : ℂ) (x : Word n) := (1-u)*v x + u*w x

def insertion (v g : Word n → ℂ) (x y : Word n) :=
  Complex.exp (sweep v (Fin.append x y)) * sweep g (Fin.append x y)

def tested (v g : Word n → ℂ) := sandwich (defect v) (insertion v g)

theorem mix_sweep (v w : Word n → ℂ) (u : ℂ) (x : Word (n+n)) :
    HasDerivAt (fun t => sweep (mix v w t) x) (sweep (w-v) x) u := by
  unfold sweep
  apply HasDerivAt.fun_sum
  intro i _
  have hh := (((hasDerivAt_id' u).const_sub 1).mul_const (v (window x i))).fun_add
    ((hasDerivAt_id' u).mul_const (w (window x i)))
  simpa only [mix,Pi.sub_apply,neg_mul,one_mul,neg_add_eq_sub] using hh

theorem mix_deriv (v w : Word n → ℂ) (u : ℂ) (i j : Word n) :
    HasDerivAt (fun t => defect (mix v w t) i j) (insertion (mix v w u) (w-v) i j) u :=
  (mix_sweep v w u (Fin.append i j)).cexp.sub_const 1

theorem mix_analytic (v w : Word n → ℂ) (u : ℂ) (i j : Word n) :
    AnalyticAt ℂ (fun t => defect (mix v w t) i j) u :=
  (show Differentiable ℂ (fun t => defect (mix v w t) i j) from
    fun t => (mix_deriv v w t i j).differentiableAt).analyticAt u

theorem variation_formula (v w : Word n → ℂ) {s : Set ℂ} (hs : IsOpen s)
    (h : ∀ u ∈ s, energy (defect (mix v w u)) ≤ (1/32:ℝ)^2) {u : ℂ} (hu : u ∈ s) :
    HasDerivAt (fun t => root (defect (mix v w t)))
      (tested (mix v w u) (w-v) / overlap (defect (mix v w u))) u := by
  let K := fun t => defect (mix v w t)
  have hk (t : ℂ) (_ht : t ∈ s) (i j) := mix_analytic v w t i j
  exact root_variation (K := K) (mix_deriv v w u)
    (Filter.eventually_of_mem (hs.mem_nhds hu) h)
    (fun i => (analytic_limitVector (K := K) hs hk h i u hu).differentiableAt)
    (analytic_root (K := K) hs hk h u hu).differentiableAt

open Lean in
run_cmd do
  for nm in #[``mix_sweep,``mix_deriv,``mix_analytic,``variation_formula] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
