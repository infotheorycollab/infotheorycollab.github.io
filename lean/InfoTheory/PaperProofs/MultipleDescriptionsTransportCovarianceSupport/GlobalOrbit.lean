import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalBase
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology

open Structure InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

open InfoTheory.Bridge
def flip (i : Bits) : Bits := (!src i,!fst i,!snd i,!ctr i)
def swap (i : Bits) : Bits := (src i,snd i,fst i,ctr i)
def push (f : Bits → Bits) (t : Atom) : Atom :=
  let P := (law t).map f
  ⟨P.pmf,P.nonneg,P.sum_one⟩

lemma law_push (f : Bits → Bits) (t : Atom) : law (push f t) = (law t).map f := rfl

lemma H_push (f : Bits → Bits) (t : Atom) {A B : Type} [Fintype A] [Fintype B]
    (x : Bits → A) (y : Bits → B)
    (h : ∀ i j, x (f i) = x (f j) ↔ y i = y j) :
    H (law (push f t)) x = H (law t) y := by
  unfold H
  rw [law_push,map_comp_eq]
  exact H_eq _ (x := x ∘ f) h

lemma exp_push (f : Bits → Bits) (t : Atom) (x y : Bits → ℝ)
    (h : ∀ i, x (f i) = y i) : expCost (law (push f t)) x = expCost (law t) y := by
  unfold expCost
  rw [law_push]
  simp only [ProbDist.map,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul,h]

lemma not_ham (x y : Bool) : ham (!x) (!y) = ham x y := by simp [ham]

set_option maxHeartbeats 500000 in
lemma flip_cost (t : Atom) : costs dHam fair (push flip t) = costs dHam fair t := by
  dsimp [costs,given]
  have he : H (law (push flip t)) (pair fst snd) = H (law t) (pair fst snd) := by
    apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [pair,flip,fst,snd,and_comm]
  have hx : H (law (push flip t)) src = H (law t) src := by apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [pair,flip,src,fst,snd,ctr]
  have ha : H (law (push flip t)) fst = H (law t) fst := by apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [pair,flip,src,fst,snd,ctr]
  have hb : H (law (push flip t)) snd = H (law t) snd := by apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [pair,flip,src,fst,snd,ctr]
  have hc : H (law (push flip t)) Prod.snd = H (law t) Prod.snd := by
    apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [flip,fst,snd,ctr] <;> tauto
  have hd : H (law (push flip t)) (pair src Prod.snd) = H (law t) (pair src Prod.snd) := by
    apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [pair,flip,src,fst,snd,ctr] <;> tauto
  have hf : H (law (push flip t)) (pair src fst) = H (law t) (pair src fst) := by
    apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [pair,flip,src,fst,snd,ctr]
  have hg : H (law (push flip t)) (pair src snd) = H (law t) (pair src snd) := by
    apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [pair,flip,src,fst,snd,ctr]
  rw [he,hx,ha,hb,hc,hd,hf,hg]
  have hh (x y : Bits → ℝ) (e : ∀ i, x (flip i) = y i) := exp_push flip t x y e
  rw [hh (fun i => dHam.center (src i) (ctr i)) (fun i => dHam.center (src i) (ctr i)) (fun i => not_ham _ _)]
  rw [hh (fun i => dHam.left (src i) (fst i)) (fun i => dHam.left (src i) (fst i)) (fun i => not_ham _ _)]
  rw [hh (fun i => dHam.right (src i) (snd i)) (fun i => dHam.right (src i) (snd i)) (fun i => not_ham _ _)]


set_option maxHeartbeats 500000 in
lemma swap_cost (t : Atom) :
    let v := costs dHam fair t
    costs dHam fair (push swap t) = ![v 1,v 0,v 2,v 4,v 3,v 5] := by
  dsimp [costs,given]
  have he : H (law (push swap t)) (pair fst snd) = H (law t) (pair fst snd) := by
    apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [pair,swap,fst,snd,and_comm]
  have hx : H (law (push swap t)) src = H (law t) src := by apply H_push;intros;rfl
  have ha : H (law (push swap t)) fst = H (law t) snd := by apply H_push;intros;rfl
  have hb : H (law (push swap t)) snd = H (law t) fst := by apply H_push;intros;rfl
  have hc : H (law (push swap t)) Prod.snd = H (law t) Prod.snd := by
    apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [swap,fst,snd,ctr] <;> tauto
  have hd : H (law (push swap t)) (pair src Prod.snd) = H (law t) (pair src Prod.snd) := by
    apply H_push;rintro ⟨i,u,v,w⟩ ⟨j,a,b,c⟩;simp [pair,swap,src,fst,snd,ctr] <;> tauto
  have hf : H (law (push swap t)) (pair src fst) = H (law t) (pair src snd) := by
    apply H_push;intros;rfl
  have hg : H (law (push swap t)) (pair src snd) = H (law t) (pair src fst) := by
    apply H_push;intros;rfl
  rw [he,hx,ha,hb,hc,hd,hf,hg,add_comm (H (law t) snd) (H (law t) fst)]
  have hh (x y : Bits → ℝ) (e : ∀ i, x (swap i) = y i) := exp_push swap t x y e
  rw [hh (fun i => dHam.center (src i) (ctr i)) (fun i => dHam.center (src i) (ctr i)) (fun i => rfl)]
  rw [hh (fun i => dHam.left (src i) (fst i)) (fun i => dHam.right (src i) (snd i)) (fun i => rfl)]
  rw [hh (fun i => dHam.right (src i) (snd i)) (fun i => dHam.left (src i) (fst i)) (fun i => rfl)]


open Lean in
run_cmd do
  for n in #[``H_push, ``exp_push, ``flip_cost, ``swap_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
