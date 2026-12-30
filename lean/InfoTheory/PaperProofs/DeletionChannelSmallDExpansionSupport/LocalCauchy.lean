import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LocalEntropy

import Mathlib.Analysis.Complex.Liouville

/-! Extract a summable majorant for the derivatives of one run's entropy contribution. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Metric

variable {f : ℂ → ℂ} {x : ℂ} {r a : ℝ}

def klTerm (c : ℝ) (f : ℂ → ℂ) := fun z => (c:ℂ) * f z * Complex.log (f z)

theorem kl_bound (hr : 0 < r) (ha : 1 ≤ a) (hd : DifferentiableOn ℂ f (ball x r))
    (hu : ∀ z ∈ ball x r, ‖f z‖ ≤ a) (hl : 1 ≤ a * (f x).re) (c : ℝ) (hc : 0 ≤ c) :
    AnalyticAt ℂ (klTerm c f) x ∧ ∀ j : ℕ, ‖iteratedDeriv j (klTerm c f) x‖ ≤
      (j.factorial * (2+π) * (4/r)^j) * (c * a^(2*j+2)) := by
  have hp : 0 < a := by linarith
  have hz : 0 < r/(4*a^2) := by positivity
  have he : DifferentiableOn ℂ (klTerm c f) (closedBall x (r/(4*a^2))) := by
    intro z h
    obtain ⟨hm,hz'⟩ := local_control hr ha hd hu hl z h
    have hq := hd.differentiableAt (isOpen_ball.mem_nhds hm)
    have hs : f z ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (.inl ?_)
      by_contra! hh
      nlinarith
    exact ((hq.const_mul (c:ℂ)).mul ((Complex.differentiableAt_log hs).comp z hq)).differentiableWithinAt
  refine ⟨he.analyticAt (closedBall_mem_nhds _ hz),fun j => ?_⟩
  have hb (z : ℂ) (h : z ∈ sphere x (r/(4*a^2))) :
      ‖klTerm c f z‖ ≤ c * a * ((2+π)*a) := by
    obtain ⟨hm,hz'⟩ := local_control hr ha hd hu hl z (sphere_subset_closedBall h)
    rw [klTerm,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hu z hm) hc)
      (log_bound ha (hu z hm) hz') (norm_nonneg _) (by positivity)
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hz
    (he.diffContOnCl_ball Set.Subset.rfl) hb).trans_eq ?_
  rw [div_pow,div_pow,pow_add,pow_mul,mul_pow]
  field_simp

open Lean in
run_cmd do
  for nm in #[``kl_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
