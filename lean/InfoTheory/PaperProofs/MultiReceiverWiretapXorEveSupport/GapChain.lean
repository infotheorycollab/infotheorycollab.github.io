import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapTag
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Shearer
open scoped Classical
variable {Ω : Type} [Fintype Ω]

lemma obs_eq (P : ProbDist Ω) (x : Ω → X) (W : DMC X Y)
    {f : Ω → A} {g : Ω → B} (h : ∀ i j, f i = f j ↔ g i = g j) :
    obs P x W f = obs P x W g := by
  apply H_eq ((Continuity.lift W x).joint P) (x := fun t => (t.2,f t.1))
    (y := fun t => (t.2,g t.1))
  intro i j
  simp only [Prod.mk.injEq,h]

theorem score_split (P : ProbDist Ω) (x : Ω → X) (W : DMC X Y)
    (u : Ω → A) (a : Ω → B) (g : Ω → C) :
    score P x W (pair u a) g = score P x W u g + score P x W a (pair g u) := by
  have e : H P (pair (pair u a) g) = H P (pair a (pair g u)) := by
    apply H_eq;intro i j;simp [pair];tauto
  have e' : H P (pair u g) = H P (pair g u) := by
    apply H_eq;intro i j;simp [pair,and_comm]
  have o : obs P x W (pair (pair u a) g) = obs P x W (pair a (pair g u)) := by
    apply obs_eq;intro i j;simp [pair];tauto
  have o' : obs P x W (pair u g) = obs P x W (pair g u) := by
    apply obs_eq;intro i j;simp [pair,and_comm]
  simp only [score_eq,given,e,e',o,o']
  ring

lemma obs_reveal (P : ProbDist Ω) (x : Ω → X) (j : X → Y) (f : Ω → A) :
    obs P x (reveal j) f = H P (pair (j ∘ x) f) := by
  unfold obs H
  congr 1
  apply Continuity.law_ext
  rintro ⟨y,a⟩
  rw [output_mass]
  simp only [ProbDist.map,pair,Function.comp_def,reveal,Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = a <;> simp [h]

theorem score_reveal (P : ProbDist Ω) (x : Ω → X) (j : X → Y)
    (f : Ω → A) (g : Ω → B) :
    score P x (reveal j) f g = given P f g - given P f (pair (j ∘ x) g) := by
  have e : H P (pair (j ∘ x) (pair f g)) = H P (pair f (pair (j ∘ x) g)) := by
    apply H_eq; intro i k; simp [pair];tauto
  rw [score_eq,obs_reveal,obs_reveal,e]
  unfold given
  ring

theorem score_data (P : ProbDist Ω) (x : Ω → X) (j : X → Y)
    (f : Ω → A) (g : Ω → B) :
    score P x (reveal j) f g ≤ score P x (reveal id) f g := by
  rw [score_reveal,score_reveal]
  apply sub_le_sub_left
  apply given_le
  intro a b e
  have h : x a = x b ∧ g a = g b := Prod.mk.inj e
  exact Prod.ext (congrArg j h.1) h.2

open Lean in
run_cmd do
  for n in #[``score_split, ``score_reveal, ``score_data] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
