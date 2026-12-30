import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CountSplit

/-! A forced rank remains forced after removing either end when the
removed trace has an actual embedding. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

variable {x z u v : List Bool} {i j : ℕ}

theorem Forced.drop_left (h : Forced (x ++ z) (u ++ v) (x.length+j) (u.length+i))
    (hx : 0 < subseqCount x u) : Forced z v j i := by
  obtain ⟨a,ha⟩ := count_path hx
  refine ⟨by simpa using h.1,fun b hb => ?_⟩
  have := h.2 _ (splice_embeds ha hb)
  simpa [splice] using this

theorem Forced.drop_right (h : Forced (x ++ z) (u ++ v) j i)
    (hz : 0 < subseqCount z v) (hi : i < u.length) : Forced x u j i := by
  obtain ⟨b,hb⟩ := count_path hz
  refine ⟨hi,fun a ha => ?_⟩
  simpa [splice,hi] using h.2 _ (splice_embeds ha hb)

theorem Forced.factor (h : Forced x u j i) (hj : j ≤ x.length) :
    subseqCount x u =
      subseqCount (x.take j) (u.take i) * subseqCount (x.drop j) (u.drop i) := by
  have hh : Forced (x.take j ++ x.drop j) u (x.take j).length i := by
    simpa [hj] using h
  simpa using forced_split _ _ _ _ hh

theorem middle_factor (x y z u v w : List Bool) (j i : ℕ)
    (h : Forced (x ++ y ++ z) (u ++ v ++ w) (x.length+j) (u.length+i))
    (hj : j < y.length) (hi : i < v.length)
    (hx : 0 < subseqCount x u) (hz : 0 < subseqCount z w) :
    subseqCount (x ++ y ++ z) (u ++ v ++ w) * subseqCount y v =
      subseqCount (x ++ y) (u ++ v) * subseqCount (y ++ z) (v ++ w) := by
  have hl := h.drop_right hz (by simp [hi])
  have hr := (show Forced (x ++ (y ++ z)) (u ++ (v ++ w)) (x.length+j) (u.length+i)
    by simpa using h).drop_left hx
  have hm := hl.drop_left hx
  rw [h.factor (by simp; omega),hm.factor hj.le,hl.factor (by simp [hj.le]),
    hr.factor (by simp; omega)]
  simp [List.take_append,List.drop_append,Nat.sub_eq_zero_of_le hj.le,
    Nat.sub_eq_zero_of_le hi.le,List.drop_of_length_le (Nat.le_add_right x.length j),
    List.drop_of_length_le (Nat.le_add_right u.length i)]
  ring

open Lean in
run_cmd do
  for nm in #[``Forced.drop_left,``Forced.drop_right,``Forced.factor,``middle_factor] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
