import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityJoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


lemma cond_reindex (P : ProbDist (A × B)) (e : B → C) (he : Function.Injective e) :
    condEntropy (P.map fun t => (t.1,e t.2)) = condEntropy P := by
  have hi : Function.Injective (fun t : A × B => (t.1,e t.2)) := by
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (he (Prod.mk.inj h).2)
  rw [condEntropy,condEntropy,shannonEntropy_map_injective P hi,← map_right,← map_right P,
    map_comp_eq,← shannonEntropy_map_injective (P.map Prod.snd) he,map_comp_eq]
  rfl

variable {W W' : DMC X Y} {δ : ℝ}
theorem cond_close [Nonempty Y] (h : Close W W' δ) (P : ProbDist X)
    (f : X → A) (g : X → B) (e : Y × B → C) (he : Function.Injective e) :
    |condEntropy ((W.joint P).map fun t => (f t.1,e (t.2,g t.1))) -
      condEntropy ((W'.joint P).map fun t => (f t.1,e (t.2,g t.1)))| ≤ modulus (Fintype.card Y) δ := by
  have H := info_close h P f g
  rw [cmi_eq_condEntropy_sub,cmi_eq_condEntropy_sub,map_comp_eq,map_comp_eq] at H
  simp only [Function.comp_def] at H
  rw [joint_input W P (fun x => (f x,g x)),joint_input W' P (fun x => (f x,g x)),
    sub_sub_sub_cancel_left,abs_sub_comm] at H
  rw [← cond_reindex _ e he,← cond_reindex _ e he,map_comp_eq,map_comp_eq] at H
  exact H

theorem penalty_close [Nonempty Y] (h : Close W W' δ) (p : Aux X) :
    |penalty W p - penalty W' p| ≤ 2*modulus (Fintype.card Y) δ := by
  let T := p.Q × p.U × p.A × p.B × X
  have ht := h.lift (fun t : T => t.2.2.2.2)
  have h₁ := cond_close ht p.law (fun t => t.2.2.1) (fun t => (t.1,t.2.1))
    (fun t => (t.2.1,t.2.2,t.1)) (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp; tauto)
  have h₂ := cond_close ht p.law (fun t => t.2.2.1) (fun t => (t.2.2.2.1,t.1,t.2.1))
    (fun t => (t.2.1,t.2.2.1,t.2.2.2,t.1)) (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp; tauto)
  unfold penalty privateLaw
  rw [cmi_eq_condEntropy_sub,cmi_eq_condEntropy_sub,map_comp_eq,map_comp_eq]
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

open Lean in
run_cmd do
  for n in #[``cond_reindex, ``cond_close, ``penalty_close] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
