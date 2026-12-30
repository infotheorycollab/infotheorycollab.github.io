import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.EntropySeries

/-! One additional order of domination supplies continuity at every requested derivative order, including order zero. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Set

def totalKL (f : ℕ → ℂ → ℂ) (x : ℝ) :=
  ∑' n, jet (normalizedKL f) 0 n x

variable {f : ℕ → ℂ → ℂ} {s : Set ℝ} {J : ℕ} {K L r : ℝ}

theorem KLBounds.smooth (h : KLBounds f s (J+1) K L r) (hs : Convex ℝ s)
    (hv : UniqueDiffOn ℝ s) : ContDiffOn ℝ J (totalKL f) s := by
  have hd (j : ℕ) (hj : j ≤ J) : DifferentiableOn ℝ (iteratedDerivWithin j (totalKL f) s) s := by
    obtain ⟨u,hu,hu'⟩ := h.majorant j (by omega)
    obtain ⟨v,hv',hv''⟩ := h.majorant (j+1) (by omega)
    have hh (y) (hy : y ∈ s) : Summable (fun n => jet (normalizedKL f) j n y) :=
      hu.of_norm_bounded (fun n => hu' n y hy)
    refine DifferentiableOn.congr (f := fun y => ∑' n, jet (normalizedKL f) j n y)
      (fun x hx => ?_) (h.series hs hv j (by omega))
    exact (termwise_right hs hx hh hv' (fun n y hy =>
      (jet_deriv _ j n y (h.estimate n y hy).1).hasDerivWithinAt) hv'').differentiableWithinAt
  exact (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hv).mpr
    ⟨fun j hj => (hd j hj).continuousOn,fun j hj => hd j hj.le⟩

open Lean in
run_cmd do
  for nm in #[``KLBounds.smooth] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
