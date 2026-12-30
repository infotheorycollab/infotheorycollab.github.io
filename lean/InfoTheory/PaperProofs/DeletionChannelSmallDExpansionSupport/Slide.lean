import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.InfoSplit
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Empirical

/-! Sum the information inequality over all offsets. The two boundary
sums have bounded cost for each fixed block length m. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

def boundary (m : ℕ) := ∑ i ∈ range (m+1), (Fintype.card (Out i) : ℝ)

theorem slide_sum (f g : ℕ → ℝ) (m k : ℕ) (a b : ℝ)
    (h : ∀ i < k, f i ≤ g i + f (m+i))
    (hl : ∀ i < m, a-b ≤ f i) (hr : ∀ i < m, f (k+i) ≤ b) :
    m * a - 2 * m * b ≤ ∑ i ∈ range k, g i := by
  have hx := sum_le_sum (s := range k) fun i hi => h i (mem_range.mp hi)
  have hy := sum_le_sum (s := range m) fun i hi => hl i (mem_range.mp hi)
  have hz := sum_le_sum (s := range m) fun i hi => hr i (mem_range.mp hi)
  rw [sum_add_distrib] at hx
  simp only [sum_const,card_range,nsmul_eq_mul] at hy hz
  have he := (sum_range_add f m k).symm.trans
    ((congrArg (fun n => ∑ i ∈ range n, f i) (Nat.add_comm m k)).trans (sum_range_add f k m))
  linarith

variable {d : ℝ} {p : Law} {m N : ℕ} (hd : 0 ≤ d) (hu : d < 1) (hp : Process p)
include hd hu hp

theorem boundary_bound (hm : N ≤ m) : info p d N ≤ boundary m :=
  (info_le hd hu (hp.good N)).trans (single_le_sum (f := fun i =>
    (Fintype.card (Out i) : ℝ)) (fun _ _ => by positivity) (mem_range.mpr (by omega)))

theorem sliding (hm : m ≤ N) :
    m * info p d N - 2 * m * boundary m ≤ ∑ i ∈ range N, info (advance p i) d m := by
  let f := fun i => info (advance p i) d (N-i)
  refine le_trans (slide_sum f (fun i => info (advance p i) d m) m (N-m)
    (info p d N) (boundary m) ?_ ?_ ?_) ?_
  · intro i hi
    have hh := info_split hd hu (hp.move i) m (N-(m+i))
    rw [show m + (N-(m+i)) = N-i by omega,← advance_add,Nat.add_comm i m] at hh
    exact hh
  · intro i hi
    have hh := info_split hd hu hp i (N-i)
    rw [Nat.add_sub_of_le (by omega : i ≤ N)] at hh
    exact sub_le_iff_le_add'.mpr (hh.trans (add_le_add (boundary_bound hd hu hp (by omega)) le_rfl))
  · intro i _
    exact boundary_bound hd hu (hp.move _) (by omega)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      (fun i _ _ => info_nonneg hd hu ((hp.move i).good m))

theorem sliding_max (hm : m ≤ N) (hn : 0 < N)
    (h : info p d N = binaryDeletionMaxMI d N * log 2) :
    m * (binaryDeletionCapacity d * log 2) - 2 * m * boundary m / N ≤
      info (empirical p N) d m := by
  refine le_trans ?_ (empirical_info hd hu hp hn m)
  rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  refine le_trans ?_ (sliding hd hu hp hm)
  rw [h,mul_assoc]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (capacity_block hd hu N hn) (by positivity)) le_rfl

open Lean in
run_cmd do
  for nm in #[``slide_sum,``boundary_bound,``sliding,``sliding_max] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
