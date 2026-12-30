import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainConvolution
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainInverse

/-! Identify the linear and quadratic output coefficients and the difference of cubic coefficients for arbitrary polynomial perturbations. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Gevrey

def atom (a : Direction) (z : ℂ) := rawC a z z 0

theorem inverse_track (a b : Direction) :
    Tracks (normalizer (atom a*atom a)) (normalizer (atom b*atom b)) 1 0 (1/4) 0 0 := by
  apply Tracks.normalized
  apply ((atom_track a b).mul (atom_track a b)).change_values <;> ring

theorem output_track (a b : Direction) (n : ℕ) : OutputTrack a b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨r,t,hs⟩ := split_track a b n ih
    have ht := ((shortened_track a b n).add ((atom_track a b).mul hs)).mul
      (inverse_track a b)
    have he (c : Direction) : ratio c n =
        (shortened c n + atom c * splitSum c n) * normalizer (atom c*atom c) := by
      funext z
      simp only [ratio_eq c n,div_eq_mul_inv,Pi.mul_apply,Pi.add_apply,normalizer,atom,pow_two]
    unfold OutputTrack
    rw [he a,he b]
    apply ht.change_values <;> (try unfold B) <;> ring

theorem ratio_zero (a : Direction) (n : ℕ) : ratio a n 0 = 1 := by
  simpa [coefficient] using (output_track a a n).f0

theorem ratio_first (a : Direction) (n : ℕ) : coefficient (ratio a n) 1 = Z n :=
  (output_track a a n).f1

theorem ratio_second (a : Direction) (n : ℕ) : coefficient (ratio a n) 2 = H a n+B Z n :=
  (output_track a a n).f2

theorem ratio_third_difference (a b : Direction) (n : ℕ) :
    coefficient (ratio a n) 3 - coefficient (ratio b n) 3 = B (Δ a b) n :=
  (output_track a b n).diff

open Lean in
run_cmd do
  for nm in #[``inverse_track,``output_track,``ratio_zero,``ratio_first,``ratio_second,``ratio_third_difference] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
