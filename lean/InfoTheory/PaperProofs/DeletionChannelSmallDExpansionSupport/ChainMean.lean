import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FlagMean

/-! Average the single-block and overlapping two-block contributions. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {d : ℝ}

theorem avg_flags (hd : 0 ≤ d) (hu : d ≤ 1/4000) (L q N : ℕ) (h : (3*q)*L ≤ N) :
    X.avg d N (fun x D => flags (source L x) (observed L x D) L 0 q) ≤
      q * (exp (-(L:ℝ)/2000) + 3 * X.badMass L * (L*d)) := by
  simp only [flags,zero_add]
  rw [X.avg_sum d N (range q) (fun i x D =>
    if Unsafe (source L x) (observed L x D) L i then 1 else 0)]
  apply le_trans (sum_le_sum (g := fun _ => exp (-(L:ℝ)/2000) + 3 * X.badMass L * (L*d)) ?_)
  · simp [mul_add]
  intro i hi
  have := mem_range.mp hi
  exact X.avg_flag hd hu L i N ((Nat.mul_le_mul_right _ (by omega)).trans h)

theorem avg_gain (d : ℝ) (L i N : ℕ) (h : (i+2)*L ≤ N) :
    X.avg d N (fun x D => gain (source L x) (observed L x D) i) =
      X.logEmb d (2*L) - X.logEmb d L - X.logEmb d L := by
  let f (a q : ℕ) (x D : Stream) := F (source L x) (observed L x D) a q
  unfold gain
  rw [X.avg_sub d N (fun x D => f i 2 x D - f i 1 x D) (f (i+1) 1),
    X.avg_sub d N (f i 2) (f i 1)]
  unfold f
  rw [Nat.add_mul] at h
  rw [X.avg_F d N L i 2 h,X.avg_F d N L i 1 (by omega),
    X.avg_F d N L (i+1) 1 (by rw [Nat.add_mul]; omega),one_mul]

theorem avg_chain (d : ℝ) (L q N : ℕ) (hq : 1 ≤ q) (h : (3*q)*L ≤ N) :
    X.avg d N (fun x D => chain (source L x) (observed L x D) 0 q) =
      q * X.logEmb d L + ((q:ℝ)-1) * (X.logEmb d (2*L) - X.logEmb d L - X.logEmb d L) := by
  let f (i : ℕ) (x D : Stream) := F (source L x) (observed L x D) i 1
  let g (i : ℕ) (x D : Stream) := gain (source L x) (observed L x D) i
  simp only [chain,zero_add]
  rw [X.avg_add d N (fun x D => ∑ i ∈ range q, f i x D)
    (fun x D => ∑ i ∈ range (q-1), g i x D),
    X.avg_sum d N (range q) f,X.avg_sum d N (range (q-1)) g]
  congr 1
  · trans ∑ _i ∈ range q, X.logEmb d L
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold f
      rw [X.avg_F d N L i 1 (by rw [← Nat.add_mul]; exact
        (Nat.mul_le_mul_right _ (by omega)).trans h),one_mul]
    simp
  · trans ∑ _i ∈ range (q-1), (X.logEmb d (2*L) - X.logEmb d L - X.logEmb d L)
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      exact X.avg_gain d L i N ((Nat.mul_le_mul_right _ (by omega)).trans h)
    simp [Nat.cast_sub hq,mul_sub]

open Lean in
run_cmd do
  for nm in #[``avg_flags,``avg_gain,``avg_chain] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
