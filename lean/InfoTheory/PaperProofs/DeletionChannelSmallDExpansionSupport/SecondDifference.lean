import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Match
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Inherit

/-! A short second-difference argument. If the entire word is good and the middle trace is long enough, all embeddings agree at one rank inside the middle trace. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

variable {n : ℕ}

theorem good_middle_factor (x y z u v w : List Bool)
    (hg : ¬ IsBad (block (bits (x ++ y ++ z)) (x ++ y ++ z).length 0))
    (hl : (x ++ y ++ z).length - 5*((x ++ y ++ z).length/1000) ≤ v.length)
    (hx : 0 < subseqCount x u) (hy : 0 < subseqCount y v) (hz : 0 < subseqCount z w) :
    subseqCount (x ++ y ++ z) (u ++ v ++ w) * subseqCount y v =
      subseqCount (x ++ y) (u ++ v) * subseqCount (y ++ z) (v ++ w) := by
  obtain ⟨a,ha⟩ := count_path hx
  obtain ⟨b,hb⟩ := count_path hy
  obtain ⟨c,hc⟩ := count_path hz
  have hp := splice_embeds (splice_embeds ha hb) hc
  obtain ⟨l,r,hs,ht,he⟩ := extremes hp
  have hm : u.length + v.length ≤ (u ++ v ++ w).length := by simp
  obtain ⟨i,hi,hj,hk⟩ := coincidence hs ht hg hm hl (by
    intro j hj
    have hu : u.length+j < (u ++ v ++ w).length := by omega
    exact ⟨by simpa [Inside] using hs.bound _ hu,by simpa [Inside] using ht.bound _ hu⟩)
  have hv : i - u.length < v.length := by omega
  refine middle_factor _ _ _ _ _ _ (b (i-u.length)) (i-u.length) ?_ (hb.bound _ hv) hv hx hz
  rw [Nat.add_sub_of_le hi]
  have hu : i < (u ++ v ++ w).length := by omega
  refine ⟨hu,?_⟩
  intro p h
  have hh := he _ hp i hu
  have h' := he p h i hu
  simp only [splice,List.length_append,ite_eq_left hj,ite_eq_right (not_lt.mpr hi)] at hh
  omega

open Lean in
run_cmd do
  for nm in #[``good_middle_factor] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
end
