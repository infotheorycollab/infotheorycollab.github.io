import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceProb
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Inherit
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Anchor

/-! Concatenate consecutive input blocks and their observed traces. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

abbrev Blocks := ℕ → List Bool

def segment (x : Blocks) (a : ℕ) : ℕ → List Bool
  | 0 => []
  | m+1 => segment x a m ++ x (a+m)

theorem segment_join (x : Blocks) (a m n : ℕ) :
    segment x a (m+n) = segment x a m ++ segment x (a+m) n := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [← Nat.add_assoc,segment,ih,segment,List.append_assoc,Nat.add_assoc a]

theorem segment_one (x : Blocks) (a : ℕ) : segment x a 1 = x a := by simp [segment]
theorem segment_two (x : Blocks) (a : ℕ) : segment x a 2 = x a ++ x (a+1) := by
  rw [segment,segment_one]

structure Valid (x y : Blocks) (L a q : ℕ) : Prop where
  len : ∀ i < q, (x (a+i)).length = L
  pos : ∀ i < q, 0 < subseqCount (x (a+i)) (y (a+i))

variable {x y : Blocks} {L a q m n : ℕ}

theorem Valid.slice (h : Valid x y L a q) (hm : m+n ≤ q) : Valid x y L (a+m) n := by
  constructor <;> intro i hi <;> rw [Nat.add_assoc]
  · exact h.len _ (by omega)
  · exact h.pos _ (by omega)

theorem Valid.prefix (h : Valid x y L a q) (hm : m ≤ q) : Valid x y L a m :=
  ⟨fun _ hi => h.len _ (hi.trans_le hm),fun _ hi => h.pos _ (hi.trans_le hm)⟩

theorem Valid.length (h : Valid x y L a q) : (segment x a q).length = q*L := by
  induction q with
  | zero => simp [segment]
  | succ q ih =>
    rw [segment,List.length_append,ih (h.prefix (by omega)),h.len q (by omega),Nat.succ_mul]

theorem Valid.count (h : Valid x y L a q) :
    0 < subseqCount (segment x a q) (segment y a q) := by
  induction q with
  | zero => simp [segment,count_empty]
  | succ q ih =>
    rw [segment,segment]
    exact (Nat.mul_pos (ih (h.prefix (by omega))) (h.pos q (by omega))).trans_le
      (count_join _ _ _ _)

theorem Valid.rank_le (h : Valid x y L a q) (i : ℕ) (hi : i < q) :
    (y (a+i)).length ≤ L := by
  rw [← h.len i hi]
  by_contra! hlen
  exact (h.pos i hi).ne' (longer_zero hlen)

open Lean in
run_cmd do
  for nm in #[``segment_join,``segment_one,``segment_two,``Valid.slice,``Valid.prefix,
      ``Valid.length,``Valid.count,``Valid.rank_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
