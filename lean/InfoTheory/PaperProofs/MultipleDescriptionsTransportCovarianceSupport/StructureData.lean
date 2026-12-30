import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

variable {U V K D E : Type} [Fintype U] [Fintype V] [Fintype K] [Fintype D] [Fintype E]

def determines (a : Ω → A) (b : Ω → B) := ∀ i j, a i = a j → b i = b j

lemma insert_irrelevant (P : ProbDist Ω) (x : Ω → X) (a : Ω → A) (u : Ω → U)
    (h : given P a u = given P a (pair x u)) :
    given P x (pair a u) = given P x u := by
  have he : H P (pair x (pair a u)) = H P (pair a (pair x u)) := by
    apply H_eq;intro i j;simp [pair] <;> tauto
  unfold given at *
  linarith

lemma decoder (P : ProbDist Ω) (x : Ω → X) (a : Ω → A) (u : Ω → U)
    (b : Ω → B) (c : Ω → C) (v : Ω → V)
    (h : given P a u = given P a b)
    (hb : determines b (pair x c)) (hu : determines c u) (hv : determines (pair a c) v) :
    given P x c ≤ given P x v := by
  have ha : given P a c = given P a (pair x c) :=
    le_antisymm ((given_le P a hu).trans (h.le.trans (given_le P a hb)))
      (given_le P a fun _ _ e => congrArg Prod.snd e)
  exact (insert_irrelevant P x a c ha).symm.le.trans (given_le P x hv)

def mi (P : ProbDist Ω) (x : Ω → X) (a : Ω → A) := H P x - given P x a

lemma mi_symm (P : ProbDist Ω) (x : Ω → X) (a : Ω → A) :
    mi P x a = mi P a x := by
  have h : H P (pair x a) = H P (pair a x) := by
    apply H_eq;intro i j;simp [pair,and_comm]
  unfold mi given
  rw [h];ring

def Outputs (x : Ω → X) (u : Ω → U) (v : Ω → V) (k : Ω → K)
    (a : Ω → A) (b : Ω → B) (c : Ω → C) (P : ProbDist Ω) :=
  given P a u = given P a (fun i => (x i,u i,v i,k i,b i,c i)) ∧
  given P b v = given P b (fun i => (x i,u i,v i,k i,a i,c i)) ∧
  given P c (fun i => (u i,v i,k i)) = given P c (fun i => (x i,u i,v i,k i,a i,b i))

theorem data_processing (P : ProbDist Ω) (x : Ω → X) (u : Ω → U) (v : Ω → V) (k : Ω → K)
    (a : Ω → A) (b : Ω → B) (c : Ω → C) (h : Outputs x u v k a b c P) :
    given P x u ≤ given P x a ∧ given P x v ≤ given P x b ∧
    mi P a b ≤ mi P u v ∧
    given P x (fun i => (u i,v i,k i)) ≤ given P x (fun i => (a i,b i,c i)) := by
  obtain ⟨ha,hb,hc⟩ := h
  refine ⟨decoder P x a u _ u a ha ?_ ?_ ?_,decoder P x b v _ v b hb ?_ ?_ ?_,?_,?_⟩
  all_goals try solve | unfold determines;intro i j;simp [pair] <;> tauto
  · rw [mi_symm P a b]
    have hv := decoder P b a u _ u a ha (by intro i j;simp [pair] <;> tauto)
      (by intro i j;exact id) (by intro i j;simp [pair] <;> tauto)
    have hu := decoder P u b v _ v b hb (by intro i j;simp [pair] <;> tauto)
      (by intro i j;exact id) (by intro i j;simp [pair] <;> tauto)
    exact (sub_le_sub_left hv (H P b)).trans ((mi_symm P b u).le.trans
      (sub_le_sub_left hu (H P u)))
  · let z := fun i => (u i,v i,k i)
    refine (decoder P x a u _ z (pair a z) ha ?_ ?_ ?_).trans
      ((decoder P x b v _ (pair a z) (pair b (pair a z)) hb ?_ ?_ ?_).trans
      (decoder P x c _ _ (pair b (pair a z)) _ hc ?_ ?_ ?_))
    all_goals intro i j;simp [pair,z] <;> tauto

open Lean in
run_cmd do
  for n in #[``decoder, ``data_processing] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
