import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructurePrivate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

variable {U V K D E : Type} [Fintype U] [Fintype V] [Fintype K] [Fintype D] [Fintype E]

/-- Conditional functional representation applied to a single common-letter slice.
Independence and the Markov condition are written as entropy equalities. -/
structure Noise (t : Slice X A B C) where
  s : Sample t
  W : Type
  [fw : Fintype W]
  w : s.Ω → W
  indepEq : InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer.given s.p w (pair s.a s.b) = H s.p w
  recovers : determines (pair w (pair s.a s.b)) s.c
  markov : InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer.given s.p s.x (pair w s.y) = InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer.given s.p s.x s.y

attribute [instance] Noise.fw

lemma given_bounded (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) :
    given P a b ≤ H P a := by
  let u := fun _ : Ω => ()
  have h := given_le P a (y := b) (z := u) (by intros;rfl)
  have hu : H P (pair a u) = H P a := by apply H_eq;intro i j;simp [pair,u]
  have h0 : 0 ≤ H P u := InfoTheory.Bridge.shannonEntropy_nonneg _
  unfold given at *
  linarith

lemma noise_mi (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (w : Ω → U)
    (h : given P w (pair a b) = H P w) :
    mi P a (pair w b) = mi P a b := by
  have he : given P w b = given P w (pair a b) := le_antisymm
    ((given_bounded _ _ _).trans_eq h.symm) (given_le P w fun _ _ e => congrArg Prod.snd e)
  exact congrArg (H P a - ·) (insert_irrelevant P a w b he)

namespace Noise
variable {t : Slice X A B C} (n : Noise t)

def first : Decoder t where
  s := n.s
  U := A
  V := n.W × B
  K := Unit
  u := n.s.a
  v := pair n.w n.s.b
  k := fun _ => ()

def second : Decoder t where
  s := n.s
  U := n.W × A
  V := B
  K := Unit
  u := pair n.w n.s.a
  v := n.s.b
  k := fun _ => ()

theorem first_det : n.first.deterministic := by
  refine ⟨fun _ _ e => e,fun _ _ e => congrArg Prod.snd e,?_,fun _ _ _ => rfl⟩
  intro i j h
  apply n.recovers
  exact congrArg (fun z => (z.2.1,z.1,z.2.2)) h

theorem second_det : n.second.deterministic := by
  refine ⟨fun _ _ e => congrArg Prod.snd e,fun _ _ e => e,?_,fun _ _ _ => rfl⟩
  intro i j h
  apply n.recovers
  exact congrArg (fun z => (z.1.1,z.1.2,z.2)) h

theorem first_total : n.first.total ≤ mi (law t) fst snd - given (law t) src Prod.snd := by
  have he := noise_mi _ _ _ _ n.indepEq
  have hu : given n.s.p n.s.x (pair n.w n.s.y) ≤ given n.s.p n.s.x n.first.joint :=
    given_le _ _ (by intro i j;simp [Decoder.joint,first,pair,fst,snd,Prod.ext_iff];tauto)
  rw [n.markov,n.s.conditional Prod.snd] at hu
  exact sub_le_sub (he.trans n.s.paired).le hu

theorem second_total : n.second.total ≤ mi (law t) fst snd - given (law t) src Prod.snd := by
  have h : given n.s.p n.w (pair n.s.b n.s.a) = H n.s.p n.w := by
    rw [← n.indepEq]
    exact le_antisymm (given_le _ _ fun _ _ e => congrArg Prod.swap e)
      (given_le _ _ fun _ _ e => congrArg Prod.swap e)
  have he := noise_mi _ _ _ _ h
  have hu : given n.s.p n.s.x (pair n.w n.s.y) ≤ given n.s.p n.s.x n.second.joint :=
    given_le _ _ (by intro i j;simp [Decoder.joint,second,pair,fst,snd,Prod.ext_iff];tauto)
  rw [n.markov,n.s.conditional Prod.snd] at hu
  exact sub_le_sub ((mi_symm _ _ _).trans (he.trans ((mi_symm _ _ _).trans n.s.paired))).le hu

end Noise

open Lean in
run_cmd do
  for n in #[``Noise.first_det, ``Noise.second_det, ``Noise.first_total, ``Noise.second_total] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
