import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawUniform

/-! A weighted total variation estimate uniform over every finite truncation. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

theorem raw_partial (a : ℝ) {t z : ℂ} (ht : ‖t‖ ≤ 1) {R b : ℝ}
    (hr : 0 ≤ R) (hz : ‖1-z‖*R + ‖z‖ ≤ 2*b) (n N : ℕ) :
    (∑ k ∈ range N, ‖rawCTerm a t z n k‖ * R^k) ≤ rowMajor a b n := by
  refine le_trans ?_ (raw_major a ht hr hz n)
  rcases le_total N (n+2) with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)
  refine le_of_eq (sum_subset (range_mono h) ?_).symm
  intro k _ hk
  simp only [mem_range] at hk
  rw [raw_zeroC n k (by omega),norm_zero,zero_mul]

variable (a : ℝ) {T : ℂ → ℂ} {δ R b : ℝ}

theorem DiskPath.weighted (h : DiskPath T δ R b) (z : ℂ) (hz : z ∈ region δ) (N : ℕ) :
    (∑ k ∈ range N, ‖rawC a (T z) z k‖ * R^k) ≤ ∑' n, rowMajor a b n := by
  have hr : 0 ≤ R := zero_le_one.trans h.lower.le
  let f := fun k n => ‖rawCTerm a (T z) z n k‖ * R^k
  have hs (k : ℕ) (_ : k ∈ range N) : Summable (f k) := (h.summable a z hz k).mul_right _
  calc
    _ ≤ ∑ k ∈ range N, ∑' n, f k n := by
      apply sum_le_sum
      intro k _
      unfold f rawC
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (h.summable a z hz k))
        (by positivity)
    _ = ∑' n, ∑ k ∈ range N, f k n := (Summable.tsum_finsetSum hs).symm
    _ ≤ _ := (summable_sum hs).tsum_le_tsum
      (fun n => raw_partial a (h.small z hz) hr (h.target z hz) n N)
      (major_sum a h.pos h.upper)

open Lean in
run_cmd do
  for nm in #[``raw_partial,``DiskPath.weighted] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
