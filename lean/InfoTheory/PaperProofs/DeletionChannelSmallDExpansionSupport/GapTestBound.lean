import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapTest
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TestBound
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SampleNorm

/-! A stationary sampled observable has insertion pairing bounded by its quadratic norm. Truncating the gaps preserves this estimate. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Stretch
variable {M L m : ℕ} {v : Word n → ℂ} {a : ℝ}

theorem sampled_test_bound (hv : energy (defect v) ≤ (1/32:ℝ)^2) (ha : ∀ i, ‖v i‖ ≤ a)
    (f : Word m → ℂ) (k : Fin M → ℕ) (hk : m + ∑ j, k j ≤ n) :
    ‖test v (fun x => f (subwindow k x 0 m))‖ ≤ 4*exp (n*a)*(n*rms f) := by
  have he (i : Fin m) : offset k i.val < n := by
    have := offset_upper k i.val
    omega
  let e : Fin m → Fin n := fun i => ⟨_,he i⟩
  have hi : Function.Injective e := by
    intro i j h
    exact Fin.ext ((offset_strict k).injective (congrArg (@Fin.val n) h))
  have hh (x : Word n) : subwindow k x 0 m = x ∘ e := by
    funext i
    simp [subwindow,padded,he,e]
  refine (tested_bound hv ha (fun x => f (subwindow k x 0 m))).trans_eq ?_
  simp only [hh,← two_norm,coord_norm e hi f]

theorem truncated_bound (t : ℂ) (F : (Fin M → ℕ) → ℂ) {C : ℝ}
    (hf : ∀ k, (∑ i, k i) ≤ L → ‖F k‖ ≤ C) (hc : 0 ≤ C) (ht : 2 * ‖t‖ < 1) :
    ‖truncated t M L F‖ ≤ (‖1-t‖ / (1-2*‖t‖))^M * C := by
  let G := fun k : Fin M → ℕ => if (∑ i, k i) ≤ L then F k else 0
  have hg (k) : ‖G k‖ ≤ C := by
    unfold G
    split
    · exact hf _ ‹_›
    · rwa [norm_zero]
  have he : truncateGaps t F L = truncateGaps t G L := by
    unfold truncateGaps
    apply tsum_congr
    intro k
    split
    · rename_i hk
      simp only [gapTerm,G,hk,ite_true]
    · rfl
  change ‖truncateGaps t F L‖ ≤ _
  rw [he]
  exact (truncation_bound hg ht L).1

theorem sample_bound (hv : energy (defect v) ≤ (1/32:ℝ)^2) (ha : ∀ i, ‖v i‖ ≤ a)
    {t : ℂ} (ht : 2 * ‖t‖ < 1) (hw : (‖1-t‖ / (1-2*‖t‖))^M ≤ 3)
    (f : Word m → ℂ) (hm : m+L ≤ n) :
    ‖sampleTest v t M L f 0‖ ≤ 3 * (4*exp (n*a)*(n*rms f)) := by
  have hh : 0 ≤ 4*exp (n*a)*(n*rms f) := by have := rms_nonneg f; positivity
  exact (truncated_bound (M := M) (L := L) t (fun k => test v (fun x => f (subwindow k x 0 m)))
    (fun k hk => sampled_test_bound hv ha f k (by omega)) hh ht).trans
    (mul_le_mul_of_nonneg_right hw hh)

open Lean in
run_cmd do
  for nm in #[``sampled_test_bound,``truncated_bound,``sample_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
