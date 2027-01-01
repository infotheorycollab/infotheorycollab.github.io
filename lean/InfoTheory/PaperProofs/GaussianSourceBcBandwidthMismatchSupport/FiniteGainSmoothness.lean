import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.FiniteGainDifferentiation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness for a continuous family closed under every gain derivative. -/

noncomputable section

open Set
open scoped ContDiff

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A continuous family on an open finite-dimensional real domain is smooth
if every coordinate derivative remains in the family. For Gaussian moment
integrals the family consists of likelihood-weighted posterior polynomials. -/
theorem contDiffOn_infty_of_coordinate_derivative_family {d : ℕ} {ι : Type*}
    (F : ι → (Fin d → ℝ) → ℝ) {S : Set (Fin d → ℝ)} (hS : IsOpen S)
    (hC : ∀ j, ContinuousOn (F j) S)
    (hD : ∀ j i, ∃ l, ∀ x ∈ S, HasDerivAt (fun r => F j (Function.update x i r)) (F l x) (x i)) :
    ∀ j, ContDiffOn ℝ ∞ (F j) S := by
  choose next hNext using hD
  let J (j : ι) (x : Fin d → ℝ) := ∑ i : Fin d, F (next j i) x •
    (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)
  have hJ (j : ι) (x : Fin d → ℝ) (hx : x ∈ S) : HasFDerivAt (F j) (J j x) x :=
    hasFDerivAt_of_finite_coordinate_derivatives hS hx (fun y hy i => hNext j i y hy)
      (fun i => hC (next j i))
  have hFin (m : ℕ) : ∀ j, ContDiffOn ℝ m (F j) S := by
    induction m with
    | zero =>
      intro j
      exact contDiffOn_zero.mpr (hC j)
    | succ m ih =>
      intro j
      rw [Nat.cast_succ]
      refine (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr
        ⟨fun x hx => (hJ j x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hSmooth : ContDiffOn ℝ m (J j) S := by
        exact ContDiffOn.sum (s := Finset.univ) fun i _ =>
          (ih (next j i)).smul contDiffOn_const
      exact hSmooth.congr (fun x hx => (hJ j x hx).fderiv)
  intro j
  exact contDiffOn_infty.mpr fun m => hFin m j

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
