import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PairMean

/-! The hidden-boundary estimate on an arbitrary translated pair of
adjacent intervals. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Align Mask

theorem gap_expanded (x y : Blocks) (a m n : ℕ) :
    gap x y a m n = surplus (segment x a m) (segment x (a+m) n)
      (segment y a m) (segment y (a+m) n) := by
  unfold gap F surplus
  rw [segment_join,segment_join]

namespace StationaryLaw
variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem avg_gap (N L a m n : ℕ) (h : (a+m+n)*L ≤ N) :
    X.avg d N (fun x D => exp (gap (source L x) (observed L x D) a m n)) ≤
      (m*L:ℕ) + (1:ℝ) := by
  have hs : a*L+(m*L+n*L) ≤ N := by simpa only [Nat.add_mul,Nat.add_assoc] using h
  let c := ((m*L:ℕ):ℝ) + 1
  refine le_trans (b := ∑ x : Word N, X.prob (List.ofFn x) * c) ?_
    (by rw [← sum_mul,X.total,one_mul])
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (X.nonneg _)
  let u := slice (padded x) (a*L) (m*L)
  let v := slice (padded x) (a*L+m*L) (n*L)
  let f := fun y w => exp (surplus (List.ofFn u) (List.ofFn v) y w)
  simp only [gap_expanded,input_segment,trace_segment,Nat.add_mul]
  refine le_trans (pair_marginal d (fun D E => f (Mask.read u D) (Mask.read v E)) _ _ hs).le ?_
  rw [pair_expectation]
  simpa [c,f] using surplus_moment hd hu (List.ofFn u) (List.ofFn v)

end StationaryLaw
open Lean in
run_cmd do
  for nm in #[``gap_expanded,``StationaryLaw.avg_gap] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
