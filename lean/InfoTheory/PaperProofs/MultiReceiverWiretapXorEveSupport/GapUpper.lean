import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapPrivate
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapLeak
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapSpan
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Shearer
variable {q : ℕ}

theorem one_upper (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (p : Aux (Letter q)) (h : FeasibleOne p) :
    CEGScore (reveal Prod.fst) (reveal Prod.snd) (eve hq r hr) p ≤ log2 q / 4 := by
  haveI : NeZero q := ⟨by omega⟩
  have t := private_sum p h Prod.fst Prod.snd
  rw [Fintype.card_fin] at t
  have ht := mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ 1/2-r/3 by linarith [hr.2])
  have a := (private_le hq r hr p.law (inp p) (aa p) (side p)).1
  have b := (private_le hq r hr p.law (inp p) (bb p) (side p)).2
  have c := common_le hq r hr p.law (inp p) (common p) (base p)
  change min (score p.law (inp p) (reveal Prod.fst) (pair (common p) (aa p)) (base p) -
    score p.law (inp p) (eve hq r hr) (pair (common p) (aa p)) (base p))
    (score p.law (inp p) (reveal Prod.snd) (pair (common p) (bb p)) (base p) -
    score p.law (inp p) (eve hq r hr) (pair (common p) (bb p)) (base p)) ≤ _
  simp only [score_split]
  unfold side at ht a b
  rw [min_le_iff]
  by_contra! hn
  linarith only [hn.1,hn.2,a,b,c,ht]

theorem collapsed_bound [Nonempty X] (W V : DMC X Y) (E : DMC X Z)
    (hw : QuadraticSpan (columns E)) (t : ℝ)
    (h : ∀ p, FeasibleOne p → CEGScore W V E p ≤ t) : CEG W V E ≤ t := by
  rw [ceg_collapse W V E hw]
  apply csSup_le
  · let p : Aux X := { Q := Unit, U := Unit, A := Unit, B := Unit, law := ProbDist.uniform }
    refine ⟨_,p,?_,rfl⟩
    intro q u
    left
    refine ⟨fun _ => 1,?_⟩
    change ∀ x (a b : Unit), cloud p q u x a b = 1 * ∑ i : Unit, cloud p q u x i b
    simp
  · rintro _ ⟨p,hp,rfl⟩
    exact h p hp

theorem ceg_upper (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hp : 0 < r) :
    CEG (reveal Prod.fst) (reveal Prod.snd) (eve hq r hr) ≤ log2 q / 4 := by
  haveI : NeZero q := ⟨by omega⟩
  exact collapsed_bound _ _ _ (eve_span hq r hr hp) _ (one_upper hq r hr)

open Lean in
run_cmd do
  for n in #[``one_upper, ``collapsed_bound, ``ceg_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
