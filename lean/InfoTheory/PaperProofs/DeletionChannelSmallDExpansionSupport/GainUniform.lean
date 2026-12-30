import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainRaw

/-! Control all lengths simultaneously in a weighted norm, uniformly in the complex parameter. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

structure DiskPath (T : ℂ → ℂ) (δ R b : ℝ) : Prop where
  rad : 0 < δ
  lower : 1 < R
  pos : 0 ≤ b
  upper : b < 1
  analytic : DifferentiableOn ℂ T (region δ)
  small : ∀ z ∈ region δ, ‖T z‖ ≤ 1
  target : ∀ z ∈ region δ, ‖1-z‖*R + ‖z‖ ≤ 2*b

variable (a : Direction) {T : ℂ → ℂ} {δ R b : ℝ}

theorem DiskPath.local_bound (h : DiskPath T δ R b) (z : ℂ) (hz : z ∈ region δ)
    (n k : ℕ) : ‖rawCTerm a (T z) z n k‖ ≤ rowMajor a b n := by
  have hr := h.lower
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr.le)).trans
    (coeff_major a (h.small z hz) (by linarith : 0 ≤ R) (h.target z hz) n k)

theorem DiskPath.summable (h : DiskPath T δ R b) (z : ℂ) (hz : z ∈ region δ) (k : ℕ) :
    Summable (fun n => ‖rawCTerm a (T z) z n k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => h.local_bound a z hz n k)
    (major_sum a h.pos h.upper)

theorem DiskPath.raw_diff (h : DiskPath T δ R b) (k : ℕ) :
    DifferentiableOn ℂ (fun z => rawC a (T z) z k) (region δ) := by
  refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => rawCTerm a (T z) z n k)
    (major_sum a h.pos h.upper) (fun n => ?_) (isOpen_lt continuous_norm continuous_const)
    (fun n z hz => h.local_bound a z hz n k)
  have := h.analytic
  unfold rawCTerm tiltScore
  fun_prop

theorem DiskPath.coeff (h : DiskPath T δ R b) (z : ℂ) (hz : z ∈ region δ) (k : ℕ) :
    ‖rawC a (T z) z k‖ * R^k ≤ ∑' n, rowMajor a b n := by
  have hr := h.lower
  have hs := h.summable a z hz k
  refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs) (by positivity :
    (0:ℝ) ≤ R^k)).trans ?_
  rw [← tsum_mul_right]
  exact (hs.mul_right _).tsum_le_tsum
    (fun n => coeff_major a (h.small z hz) (by linarith : 0 ≤ R) (h.target z hz) n k)
    (major_sum a h.pos h.upper)


theorem raw_partial (a : Direction) {t z : ℂ} (ht : ‖t‖ ≤ 1) {R b : ℝ}
    (hr : 0 ≤ R) (hz : ‖1-z‖*R + ‖z‖ ≤ 2*b) (n N : ℕ) :
    (∑ k ∈ range N, ‖rawCTerm a t z n k‖ * R^k) ≤ rowMajor a b n := by
  refine le_trans ?_ (raw_major a ht hr hz n)
  rcases le_total N (n+2) with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)
  refine le_of_eq (sum_subset (range_mono h) ?_).symm
  intro k _ hk
  simp only [mem_range] at hk
  rw [raw_zeroC n k (by omega),norm_zero,zero_mul]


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
  for nm in #[``DiskPath.local_bound,``DiskPath.summable,``DiskPath.raw_diff,``DiskPath.coeff,``raw_partial,``DiskPath.weighted] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
