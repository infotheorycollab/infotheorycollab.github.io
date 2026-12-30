import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityPrefix
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


variable {n : ℕ}

lemma push_power (W : DMC X Y) (V : DMC X Z) (f : Y → Z)
    (h : ∀ x, (row W x).map f = row V x) (x : Fin n → X) :
    (row (W.power n) x).map (fun y => f ∘ y) = row (V.power n) x := by
  classical
  apply law_ext
  intro z
  have e : ∀ i, V.trans (x i) (z i) =
      ∑ y, if f y = z i then W.trans (x i) y else 0 := by
    intro i
    exact congrArg (fun P => P.pmf (z i)) (h (x i)).symm
  simp only [row,ProbDist.map,DMC.power]
  simp_rw [e]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases he : f ∘ y = z
  · rw [if_pos he]
    exact Finset.prod_congr rfl fun i _ => (if_pos (congrFun he i)).symm
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

lemma coordinate_power (W : DMC X Y) (x : Fin n → X) (i : Fin n) :
    (row (W.power n) x).map (fun y => y i) = row W (x i) := by
  classical
  apply law_ext
  intro b
  let k : Fin n → Y → ℝ := fun j y =>
    if j = i then (if y = b then W.trans (x j) y else 0) else W.trans (x j) y
  calc
    _ = ∑ y : Fin n → Y, ∏ j, k j (y j) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y i = b
      · rw [if_pos hy]
        change (∏ j, W.trans (x j) (y j)) = _
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases e : j = i
        · subst j; simp [k,hy]
        · simp [k,e]
      · rw [if_neg hy]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [k,hy])).symm
    _ = _ := by
      rw [← Fintype.prod_sum,Finset.prod_eq_single i]
      · simp [k,row]
      · intro j _ hj; simp [k,hj,W.sum_one]
      · simp

lemma transmitted_push (W : DMC X Y) (V : DMC X Z) (f : Y → Z)
    (h : ∀ x, (row W x).map f = row V x) (P : ProbDist (A × X)) :
    (transmitted W P).map (fun t => (t.1,f t.2)) = transmitted V P := by
  classical
  rw [transmitted,map_comp_eq,transmitted]
  apply law_ext
  rintro ⟨a,z⟩
  unfold ProbDist.map
  dsimp only [Function.comp_apply,DMC.joint,lift]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e := congrArg (fun Q => Q.pmf z) (h t.2)
  by_cases ht : t.1 = a
  · simp only [Prod.mk.injEq,ht,true_and,← mul_ite_zero,← Finset.mul_sum]
    rw [Finset.sum_ite_eq' _ z,if_pos (Finset.mem_univ _)]
    exact congrArg (P.pmf t * ·) e
  · simp [ht]

open Lean in
run_cmd do
  for n in #[``push_power, ``coordinate_power, ``transmitted_push] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
