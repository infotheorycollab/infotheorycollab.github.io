import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SegmentPath

/-! Mark any block with too many deletions, or with a deletion in the
neighborhood of a bad block. A clean stretch has the required budgets. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

def Bad (x : Blocks) (L i : ℕ) := IsBad (fun j : Fin L => bits (x i) j.val)

def Unsafe (x y : Blocks) (L i : ℕ) :=
  (y i).length + L/1000 < L ∨
  ((y i).length < L ∧ (Bad x L (i-1) ∨ Bad x L i ∨ Bad x L (i+1)))

variable {x y : Blocks} {L a q : ℕ}

theorem Valid.block_at (h : Valid x y L a q) (i : ℕ) (hi : i < q) :
    block (bits (segment x a q)) L i = (fun j : Fin L => bits (x (a+i)) j.val) := by
  have hh : segment x a q = segment x a i ++ x (a+i) ++ segment x (a+(i+1)) (q-(i+1)) := by
    change segment x a q = segment x a (i+1) ++ _
    rw [← segment_join,Nat.add_sub_of_le hi]
  funext j
  have hx := (h.prefix hi.le).length
  have hz := h.len i hi
  rw [block,hh,bits,bits,List.getElem?_append_left (by rw [List.length_append,hx,hz]; omega),
    List.getElem?_append_right (by omega),hx,Nat.add_sub_cancel_left]

theorem Valid.regular (h : Valid x y L a q) (hl : 1000 ≤ L)
    (hs : ∀ i < q, ¬ Unsafe x y L (a+i)) :
    ∃ b, Regular (bits (segment x a q)) (bits (segment y a q)) L q
      (segment y a q).length b (ranks y a) := by
  obtain ⟨b,hb,hpos⟩ := h.path
  unfold Embeds at hb
  rw [h.length] at hb
  refine ⟨b,hl,hb,rfl,rfl,?_,hpos,?_⟩
  · intro i hi
    have hf := (not_or.mp (hs i hi)).1
    have hu := h.rank_le i hi
    refine ⟨?_,?_,ranks_mono y a hi⟩ <;> rw [ranks_succ] <;> omega
  · intro i hi hg
    rw [h.block_at i hi] at hg
    change Bad x L (a+i) at hg
    have hz (j : ℕ) (hj : j < q)
        (hc : Bad x L (a+j-1) ∨ Bad x L (a+j) ∨ Bad x L (a+j+1)) :
        holes (ranks y a) L j = 0 := by
      have ht : ¬ (y (a+j)).length < L := fun he => hs j hj (Or.inr ⟨he,hc⟩)
      rw [holes,ranks_succ]
      omega
    refine ⟨?_,hz i hi (Or.inr (Or.inl hg)),?_⟩
    · rw [before]
      split
      · rfl
      · apply hz _ (by omega)
        exact Or.inr (Or.inr (by rwa [show a+(i-1)+1 = a+i by omega]))
    · rw [after]
      split
      · apply hz _ (by omega)
        exact Or.inl (by rwa [show a+(i+1)-1 = a+i by omega])
      · rfl

open Lean in
run_cmd do
  for nm in #[``Valid.block_at,``Valid.regular] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
