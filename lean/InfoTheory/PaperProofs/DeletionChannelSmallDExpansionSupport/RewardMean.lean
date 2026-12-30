import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Bernoulli
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.WindowMean
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Duality

/-! The real local reward equals a difference of expected embedding costs. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {d : ℝ}

theorem mean_count (d : ℝ) {m n : ℕ} (h : m ≤ n) :
    (∑ x : Word n, X.prob (List.ofFn x) *
      ∑ D : Word n, weight d D * logCount x (places n m) (deleted D)) = X.logEmb d m := by
  simp_rw [log_prefix h]
  have ha := X.avg_window (fun x D : Word m => log (subseqCount (List.ofFn x) (read x D) : ℝ))
    d 0 n (by omega)
  unfold avg at ha
  rw [ha]
  apply sum_congr rfl
  intro x _
  rw [ambiguity,← expectation x d (fun z => log (subseqCount (List.ofFn x) z : ℝ))]

theorem reward_mean (d : ℝ) (L : ℕ) :
    X.reward L d = (X.logEmb d (6*L) - X.logEmb d (3*L)) / (3*L:ℝ) := by
  have hs : places (6*L) (6*L) = univ := by
    ext i
    simp [places]
  rw [← X.mean_count d (show 3*L ≤ 6*L by omega),← X.mean_count d (le_refl (6*L)),hs]
  unfold reward mean
  simp only [local_real,InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.reward,
    mul_div_assoc',mul_sub,sum_sub_distrib,← sum_div]

open Lean in
run_cmd do
  for nm in #[``mean_count,``reward_mean] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
