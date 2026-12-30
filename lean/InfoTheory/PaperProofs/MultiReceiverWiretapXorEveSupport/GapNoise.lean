import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapUpper
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Padding
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Continuity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Continuity
variable {q : ℕ}

def noisy [Nonempty Y] (W : DMC X Y) (t : Weight) := blend W (flat X Y) t

theorem reveal_tv [Nonempty Y] (j : X → Y) (t : Weight) :
    Close (reveal j) (noisy (reveal j) t) (t.t*(1-1/(Fintype.card Y:ℝ))) := by
  intro x
  let P := Continuity.row (reveal j) x
  let Q := Continuity.row (noisy (reveal j) t) x
  have h : P.pmf (j x) = 1 := by simp [P,Continuity.row,reveal]
  have e : Q.pmf (j x) = 1 - t.t*(1-1/(Fintype.card Y:ℝ)) := by
    simp [Q,Continuity.row,noisy,blend,reveal,flat,ProbDist.uniform]
    <;> ring
  have s : min (P.pmf (j x)) (Q.pmf (j x)) ≤ ∑ y, min (P.pmf y) (Q.pmf y) :=
    Finset.single_le_sum (f := fun y => min (P.pmf y) (Q.pmf y))
      (fun y _ => le_min (P.nonneg _) (Q.nonneg _)) (Finset.mem_univ _)
  have le : Q.pmf (j x) ≤ 1 :=
    (Finset.single_le_sum (f := Q.pmf) (fun y _ => Q.nonneg y) (Finset.mem_univ _)).trans_eq Q.sum_one
  rw [h,min_eq_right le] at s
  rw [tvDistance_eq_one_sub_sum_min]
  exact (sub_le_sub_left s 1).trans_eq (by rw [e];ring)

theorem reveal_rat (j : X → Y) : RationalRows (reveal j) := by
  intro x y
  by_cases h : j x = y
  · exact ⟨1,by simp [reveal,h]⟩
  · exact ⟨0,by simp [reveal,h]⟩

theorem tags_rat (r : ℚ) (hr : (r:ℝ) ∈ Set.Icc (0:ℝ) 1)
    {W : DMC X Y} {V : DMC X Z} (h : RationalRows W) (k : RationalRows V) :
    RationalRows (tags r hr W V) := by
  rintro x (y|z)
  · obtain ⟨u,hu⟩ := h x y
    exact ⟨(1-r)*u,by simp [tags,hu]⟩
  · obtain ⟨u,hu⟩ := k x z
    exact ⟨r*u,by simp [tags,hu]⟩

theorem eve_rat (hq : 2 ≤ q) (r : ℚ) (hr : (r:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    RationalRows (eve hq r hr) := by
  apply tags_rat
  · convert tags_rat (1/2) (by constructor <;> norm_num) (reveal_rat (@Prod.fst (Fin q) (Fin q)))
      (reveal_rat Prod.snd) using 1 <;> norm_num
  · have hh : RationalRows (pairChan (size hq)) := by
      intro x z
      by_cases h : x ∈ z.val
      · exact ⟨1/((Fintype.card (Letter q):ℚ)-1),by simp [pairChan,h]⟩
      · exact ⟨0,by simp [pairChan,h]⟩
    convert tags_rat (1/6) (by constructor <;> norm_num) (reveal_rat id) hh using 1 <;> norm_num

open Lean in
run_cmd do
  for n in #[``reveal_tv, ``reveal_rat, ``tags_rat, ``eve_rat] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
