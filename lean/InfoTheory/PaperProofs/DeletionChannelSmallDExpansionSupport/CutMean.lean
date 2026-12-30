import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AllCuts

/-! Uniform expectation estimate on a finite stretch. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Align

variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)

theorem avg_abs_le (N : ℕ) (f : Statistic) (hd : 0 ≤ d) (hu : d < 1) :
    |X.avg d N f| ≤ X.avg d N (fun x D => |f x D|) := by
  apply abs_le.mpr
  have hh := X.avg_le (f := fun x D => 0 - f x D) (g := fun x D => |f x D|)
    hd hu N (fun x D => by simpa using neg_le_abs (f x D))
  rw [X.avg_sub d N (fun _ _ => 0) f,X.avg_const,zero_sub] at hh
  exact ⟨by linarith,X.avg_le hd hu N (fun _ _ => le_abs_self _)⟩

include hd hu

theorem avg_cuts (N L q : ℕ) (h : (3*q)*L ≤ N) :
    X.avg d N (fun x D => potentialCuts (source L x) (observed L x D) q) ≤
      (q+1:ℝ)^3 * (q*L+1:ℝ) := by
  let s := range (q+1)
  let f (i j k : ℕ) (x D : Stream) := exp (gap (source L x) (observed L x D) i j k)
  have hh : (∑ _i ∈ s, ∑ _j ∈ s, ∑ _k ∈ s, (q*L+1:ℝ)) = (q+1:ℝ)^3 * (q*L+1:ℝ) := by
    simp [s]; ring
  refine le_trans ?_ hh.le
  unfold potentialCuts
  rw [X.avg_sum d N s (fun i x D => ∑ j ∈ s, ∑ k ∈ s, f i j k x D)]
  apply sum_le_sum
  intro i hi
  rw [X.avg_sum d N s (fun j x D => ∑ k ∈ s, f i j k x D)]
  apply sum_le_sum
  intro j hj
  rw [X.avg_sum d N s (f i j)]
  apply sum_le_sum
  intro k hk
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hk' := mem_range.mp hk
  refine (X.avg_gap hd hu N L i j k ((Nat.mul_le_mul_right _ (by omega)).trans h)).trans ?_
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right L (by omega : j ≤ q)) 1

open Lean in
run_cmd do
  for nm in #[``avg_abs_le,``avg_cuts] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
