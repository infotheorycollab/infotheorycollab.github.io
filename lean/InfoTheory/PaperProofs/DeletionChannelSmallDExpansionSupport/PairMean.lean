import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MaskedBlocks
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BoundaryMoment

/-! Average a function of two independent mask windows with the input
fixed. This retains all dependence between input blocks. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
open Align

variable {m n : ℕ}

theorem pair_marginal (d : ℝ) (f : Word m → Word n → ℝ) (a N : ℕ) (h : a+(m+n) ≤ N) :
    (∑ D : Word N, weight d D * f (slice (padded D) a m) (slice (padded D) (a+m) n)) =
      ∑ D : Word m, weight d D * ∑ E : Word n, weight d E * f D E := by
  let e := joinEquiv m n
  let g := fun t : Word (m+n) => f (e.symm t).1 (e.symm t).2
  have he (z : ℕ → Bool) : f (slice z a m) (slice z (a+m) n) = g (slice z a (m+n)) := by
    rw [slice_append]
    change _ = g (e (slice z a m,slice z (a+m) n))
    simp [g]
  simp only [he]
  rw [marginal d g a N h,← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [g,Equiv.symm_apply_apply,mul_sum]
  simp [e,joinEquiv,weight_append,mul_assoc]

theorem pair_expectation (d : ℝ) (x : Word m) (z : Word n) (f : List Bool → List Bool → ℝ) :
    (∑ D : Word m, weight d D * ∑ E : Word n, weight d E * f (read x D) (read z E)) =
      traces d (List.ofFn x) (fun y => traces d (List.ofFn z) (f y)) := by
  simp_rw [expectation z d]
  exact expectation x d (fun y => traces d (List.ofFn z) (f y))

open Lean in
run_cmd do
  for nm in #[``pair_marginal,``pair_expectation] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
