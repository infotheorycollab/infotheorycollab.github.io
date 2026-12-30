import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapChain
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerCondition
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Shearer
open scoped Classical
variable {Ω : Type} [Fintype Ω]

lemma slice_zero (P : ProbDist Ω) (f : Ω → A) (x : Ω → X) (g : Ω → B)
    (b : B) (hb : (P.map g).pmf b ≠ 0) (r : A → ℝ)
    (h : ∀ a i, (P.map (pair (pair f x) g)).pmf ((a,i),b) =
      r a * (P.map (pair x g)).pmf (i,b)) (j : X → Y) :
    H (Shearer.slice P g b) f - given (Shearer.slice P g b) f (j ∘ x) ≤ 0 := by
  let S := Shearer.slice P g b
  let D := S.map (pair f x)
  have hd (a : A) (i : X) : D.pmf (a,i) = r a * (S.map x).pmf i := by
    apply mul_left_cancel₀ hb
    rw [mul_left_comm _ (r a)]
    exact (slice_map P _ g (a,i) b).symm.trans ((h a i).trans
      (congrArg (r a * ·) (slice_map P x g i b)))
  have hl : D.fst = S.map f := by
    rw [← Continuity.map_left];unfold D;rw [map_comp_eq];rfl
  have hr : D.snd = S.map x := by
    rw [← Continuity.map_right];unfold D;rw [map_comp_eq];rfl
  have hi : mutualInfo D = 0 := by
    apply (mutualInfo_eq_zero_iff_indep D).mpr
    rw [hr]
    apply Continuity.law_ext
    rintro ⟨a,i⟩
    simp only [ProbDist.prod,ProbDist.fst,hd,← Finset.mul_sum,ProbDist.sum_one,mul_one]
  rw [mutualInfo,hl,hr] at hi
  have he : H S f = given S f x := by
    unfold given H
    unfold D at hi
    linarith
  exact sub_nonpos.mpr (he.le.trans (given_le S f (fun _ _ e => congrArg j e)))

lemma slice_upper [Nonempty Y] (S : ProbDist Ω) (f : Ω → A) (y : Ω → Y) :
    H S f - given S f y ≤ log2 (Fintype.card Y) := by
  have h : H S f ≤ H S (pair f y) := H_le S (fun _ _ e => congrArg Prod.fst e)
  have t : H S y ≤ log2 (Fintype.card Y) := shannonEntropy_le_log2_card _
  unfold given
  linarith

open Lean in
run_cmd do
  for n in #[``slice_zero, ``slice_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
