import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.MaskMean
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Envelope

/-! Expectation with independent stationary input and deletion mask. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

abbrev Statistic := Stream → Stream → ℝ
variable (X : StationaryLaw) {d : ℝ} {m N : ℕ}

def avg (d : ℝ) (N : ℕ) (f : Statistic) :=
  ∑ x : Word N, X.prob (List.ofFn x) * ∑ D : Word N, weight d D * f (padded x) (padded D)

theorem avg_add (d : ℝ) (N : ℕ) (f g : Statistic) :
    X.avg d N (fun x D => f x D + g x D) = X.avg d N f + X.avg d N g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (d : ℝ) (N : ℕ) (f g : Statistic) :
    X.avg d N (fun x D => f x D - g x D) = X.avg d N f - X.avg d N g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (d : ℝ) (N : ℕ) (c : ℝ) (f : Statistic) :
    X.avg d N (fun x D => c * f x D) = c * X.avg d N f := by
  simp only [avg,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro D _
  ring

theorem avg_const (d : ℝ) (N : ℕ) (c : ℝ) : X.avg d N (fun _ _ => c) = c := by
  simp only [avg,← sum_mul,Mask.total,X.total,one_mul]

theorem avg_sum {ι : Type*} (d : ℝ) (N : ℕ) (s : Finset ι) (f : ι → Statistic) :
    X.avg d N (fun x D => ∑ i ∈ s, f i x D) = ∑ i ∈ s, X.avg d N (f i) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem avg_le (hd : 0 ≤ d) (hu : d < 1) (N : ℕ) {f g : Statistic}
    (h : ∀ x D, f x D ≤ g x D) : X.avg d N f ≤ X.avg d N g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _ _) (weight_nonneg hd hu _)) (X.nonneg _)

open Lean in
run_cmd do
  for nm in #[``avg_add,``avg_sub,``avg_mul,``avg_const,``avg_sum,``avg_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
