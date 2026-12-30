import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FitList

/-! Gluing paths on two adjacent intervals preserves the trace. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

def splice (m k : ℕ) (a b : Path) (i : ℕ) := if i < k then a i else m + b (i-k)

variable {x y z w : List Bool} {a b : Path}

theorem splice_embeds (ha : Embeds x y a) (hb : Embeds z w b) :
    Embeds (x ++ z) (y ++ w) (splice x.length y.length a b) := by
  unfold Embeds at *
  constructor
  · intro i hi
    rw [List.length_append] at hi ⊢
    unfold splice
    split
    · rename_i hx
      have := ha.bound i hx
      omega
    · have := hb.bound (i-y.length) (by omega)
      omega
  · intro i j hij hj
    rw [List.length_append] at hj
    unfold splice
    split
    · rename_i hi
      split
      · exact ha.step i j hij (by omega)
      · have hl := ha.step i (y.length-1) (by omega) (by omega)
        have hx := ha.bound (y.length-1) (by omega)
        have hr := hb.step 0 (j-y.length) (by omega) (by omega)
        omega
    · split
      · omega
      · have := hb.step (i-y.length) (j-y.length) (by omega) (by omega)
        omega
  · intro i hi
    rw [List.length_append] at hi
    unfold splice
    split
    · rename_i hx
      rw [bits,bits,List.getElem?_append_left hx,List.getElem?_append_left (ha.bound _ hx)]
      exact ha.same i hx
    · rw [bits,bits,List.getElem?_append_right (show y.length ≤ i by omega),
        List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact hb.same _ (by omega)

open Lean in
run_cmd do
  for ax in ← collectAxioms ``splice_embeds do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
