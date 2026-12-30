import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PositiveGap

/-! Normalized stationary geometric thinning throughout the nondegenerate
retention regime. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem gap_right (w u : List Bool) :
    future X.prob d (w ++ [false]) u + future X.prob d (w ++ [true]) u = future X.prob d w u := by
  induction w generalizing u with
  | nil =>
    have hh (k : ℕ) (z) : skip k X.prob z = X.prob z := by
      induction k generalizing z with
      | zero => rfl
      | succ k ih => rw [skip,ih,ih,(X.consistent.2 z).2]
    rw [List.nil_append,List.nil_append,future,future,future,
      ← (X.gap_summable hd hu [] false u).tsum_add (X.gap_summable hd hu [] true u)]
    simp only [future,← mul_add,← skip_add,fun z => (X.consistent.2 z).2,hh]
    rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hd hu,
      mul_inv_cancel₀ (sub_pos.mpr hu).ne',one_mul]
  | cons a w ih =>
    simp only [List.cons_append,future]
    rw [← (X.gap_summable hd hu (w ++ [false]) a u).tsum_add
      (X.gap_summable hd hu (w ++ [true]) a u)]
    simp only [← mul_add,← skip_add,ih]

theorem thin_initial (w : List Bool) : thin X.prob d w = future X.prob d w [] := by
  cases w with
  | nil => rfl
  | cons a w =>
    have he := X.gap_step hd hu w [] a
    simp only [List.nil_append,X.gap_stationary hd hu (a::w) []] at he
    rw [thin]
    apply mul_left_cancel₀ (sub_pos.mpr hu).ne'
    linarith [X.gap_stationary hd hu (a::w) []]

theorem output_consistent : Consistent (thin X.prob d) := by
  refine ⟨X.consistent.1,fun w => ⟨?_,?_⟩⟩
  · rw [thin,thin,X.thin_initial hd hu w]
    exact X.gap_stationary hd hu w []
  · simp_rw [X.thin_initial hd hu]
    exact X.gap_right hd hu w []

def thinned (hd : 0 ≤ d) (hu : d < 1) : StationaryLaw where
  prob := thin X.prob d
  consistent := X.output_consistent hd hu
  nonneg w := (mul_nonneg (pow_nonneg (sub_pos.mpr hu).le _) (X.nonneg _)).trans
    (zero_skip X.consistent X.nonneg hd hu w)

open Lean in
run_cmd do
  for nm in #[``gap_right,``thin_initial,``output_consistent,``thinned] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
