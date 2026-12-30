import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertLPCap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
open Finset
open scoped Classical
variable {Z W : Type} [DecidableEq Z] [DecidableEq W]

variable {r u : Finset Z → ℝ} {w : Z → ℝ} {S T U : Finset Z}

/-- Adding one capped symbol to a set with unaltered singleton ranks. -/
lemma cap_insert (hr : Poly r) (S : Finset Z) (z : Z)
    (h : ∀ a ∈ S, r {a} ≤ w a) (hz : z ∉ S) :
    cap r w (insert z S) = min (r (insert z S)) (r S + w z) := by
  have he : insert z S \ S = {z} := by ext; simp; grind
  apply le_antisymm
  · refine le_min ?_ ?_
    · simpa [mass] using cap_le r w (Subset.refl (insert z S))
    simpa [he,mass] using cap_le r w (show S ⊆ insert z S from subset_insert ..)
  obtain ⟨B,hb,e⟩ := cap_choice r w (insert z S)
  rw [e]
  by_cases hz' : z ∈ B
  · refine (min_le_left _ _).trans (deficit hr hb ?_)
    intro a ha
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    exact h a ((mem_insert.mp ha).resolve_left (fun he => hn (he.symm ▸ hz')))
  have hs : B ⊆ S := fun a ha => (mem_insert.mp (hb ha)).resolve_left
    (fun he => hz' (he ▸ ha))
  have hm : mass w (insert z S) = w z + mass w S := sum_insert hz
  refine (min_le_right _ _).trans ?_
  linarith only [hm,diff w hs,diff w hb,deficit hr hs (fun a ha => h a (mem_sdiff.mp ha).1)]

lemma cap_single (hr : Poly r) (z : Z) (hz : w z ≤ r {z}) :
    cap r w {z} = w z := by
  simpa [hr.empty_eq_zero,min_eq_right hz] using
    cap_insert (w:=w) hr ∅ z (by simp) (by simp)

/-- Recover all labels in U from the observations S. -/
def Gets (u : Finset Z → ℝ) (S U : Finset Z) := u (S ∪ U) = u S

lemma gets_of_le (hu : Poly u) (h : u (S ∪ U) ≤ u S) : Gets u S U :=
  le_antisymm h (hu.mono subset_union_left)

lemma gets_of_sub (u : Finset Z → ℝ) (h : U ⊆ S) : Gets u S U :=
  congrArg u (union_eq_left.mpr h)

lemma Gets.more (h : Gets u S U) (hu : Poly u) (hst : S ⊆ T) : Gets u T U := by
  have e : T ∪ (S ∪ U) = T ∪ U := by rw [← union_assoc,union_eq_left.mpr hst]
  have hs := hu.submod T (S ∪ U)
  rw [e,h] at hs
  apply gets_of_le hu
  linarith only [hs,hu.mono (show S ⊆ T ∩ (S ∪ U) from subset_inter hst subset_union_left)]

lemma Gets.less (h : Gets u S U) (hu : Poly u) (ht : T ⊆ U) : Gets u S T :=
  gets_of_le hu ((hu.mono (union_subset_union (Subset.refl S) ht)).trans_eq h)

lemma Gets.join (h : Gets u S U) (hu : Poly u) (k : Gets u S T) : Gets u S (U ∪ T) := by
  unfold Gets
  rw [← union_assoc,k.more hu subset_union_left,h]

lemma Gets.then_get (h : Gets u S U) (hu : Poly u) (k : Gets u U T) : Gets u S T := by
  have e := k.more hu (show U ⊆ S ∪ U from subset_union_right)
  exact gets_of_le hu ((hu.mono (union_subset_union (show S ⊆ S ∪ U from subset_union_left)
    (Subset.refl T))).trans_eq (Eq.trans e h))

lemma gets_single {z : Z} : Gets u S {z} ↔ u (insert z S) = u S := by
  simp [Gets]

lemma gets_insert {z : Z} (hu : Poly u) (h : Gets u S {z}) (k : Gets u S T) :
    Gets u S (insert z T) := by
  simpa using h.join hu k

open Lean in
run_cmd do
  for n in #[``cap_insert, ``cap_single, ``Gets, ``gets_of_le, ``gets_of_sub, ``Gets.more, ``Gets.less, ``Gets.join, ``Gets.then_get, ``gets_single, ``gets_insert] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
end
