import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.WindowMean
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Cut

/-! Construct adjacent blocks and their traces from the unrepaired mask. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
open Mask

def source (L : ℕ) (x : Stream) (i : ℕ) := List.ofFn (slice x (i*L) L)
def observed (L : ℕ) (x D : Stream) (i : ℕ) := read (slice x (i*L) L) (slice D (i*L) L)

theorem valid_blocks (x D : Stream) (L a q : ℕ) :
    Valid (source L x) (observed L x D) L a q :=
  ⟨fun _ _ => List.length_ofFn,fun _ _ => count_pos _ _⟩

theorem input_segment (x : Stream) (L a q : ℕ) :
    segment (source L x) a q = List.ofFn (slice x (a*L) (q*L)) := by
  induction q with
  | zero => simp [segment]
  | succ q ih =>
    rw [segment,ih,source,Nat.succ_mul]
    rw [slice_append,List.ofFn_fin_append,Nat.add_mul]

theorem trace_segment (x D : Stream) (L a q : ℕ) :
    segment (observed L x D) a q = read (slice x (a*L) (q*L)) (slice D (a*L) (q*L)) := by
  induction q with
  | zero => rw [segment,Nat.zero_mul]; simp [Mask.read]
  | succ q ih =>
    rw [segment,ih,observed,Nat.succ_mul,slice_append,slice_append,read_append,Nat.add_mul]

theorem local_count (x D : Stream) (L a q : ℕ) :
    F (source L x) (observed L x D) a q =
      log (subseqCount (List.ofFn (slice x (a*L) (q*L)))
        (read (slice x (a*L) (q*L)) (slice D (a*L) (q*L))) : ℝ) := by
  rw [F,input_segment,trace_segment]

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

theorem avg_F (X : StationaryLaw) (d : ℝ) (N L a q : ℕ) (h : a*L+q*L ≤ N) :
    X.avg d N (fun x D => F (source L x) (observed L x D) a q) = X.logEmb d (q*L) := by
  simp only [local_count]
  rw [X.avg_window (fun x D => log (subseqCount (List.ofFn x) (read x D) : ℝ)) d _ _ h]
  apply sum_congr rfl
  intro x _
  rw [ambiguity,← expectation x d (fun z => log (subseqCount (List.ofFn x) z : ℝ))]

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Lean InfoTheory.PaperProofs.DeletionChannelSmallDExpansion in
run_cmd do
  for nm in #[``Align.valid_blocks,``Align.input_segment,``Align.trace_segment,``Align.local_count,
      ``StationaryLaw.avg_F] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end
