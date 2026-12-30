import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RightSmooth
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FairAnalytic
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceProb

/-! No deletions give a fully observed string. In particular the stationary fair excess vanishes at the expansion point. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open scoped Topology

theorem full_count (x : List Bool) : subseqCount x x = 1 := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [subseqCount,longer_zero (show x.length < (a::x).length by simp),ih]

theorem no_loss (x : List Bool) (f : List Bool → ℝ) : traces 0 x f = f x := by
  induction x generalizing f with
  | nil => rfl
  | cons a x ih => simp [traces,ih]

theorem zero_rate (X : StationaryLaw) : X.A 0 = 0 := by
  have he (n : ℕ) : X.logEmb 0 n = 0 := by
    simp [StationaryLaw.logEmb,ambiguity,no_loss,full_count]
  refine tendsto_nhds_unique (X.embedding_limit le_rfl zero_le_one) ?_
  simp [he]

theorem fair_zero {I : ℝ}
    (hI : Tendsto (fun n => deletionChannelMI 0 n (fair.dist n) / n) atTop (𝓝 I)) :
    I - (1-binaryEntropy 0) = 0 := by
  obtain ⟨J,hJ,h⟩ := fair_information (d:=0) le_rfl zero_lt_one
  rw [tendsto_nhds_unique hI hJ,h,zero_rate]
  simp

open Lean in
run_cmd do
  for nm in #[``full_count,``no_loss,``zero_rate,``fair_zero] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
