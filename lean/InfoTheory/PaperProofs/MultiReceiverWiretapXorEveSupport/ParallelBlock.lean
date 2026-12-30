import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ParallelState
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityPrefix
import InfoTheory.Bridge.WiretapCoding
import InfoTheory.Bridge.WynerZiv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Parallel
open InfoTheory.Bridge Continuity
variable {X Y Z M S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype M] [Fintype S]

variable {K n : ℕ} {A B C : Fin K → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
  [∀ j, Fintype (C j)]

def stream (A : Fin K → Type) (n : ℕ) : (∀ j, Fin n → A j) ≃ (Fin n → ∀ j, A j) :=
  ⟨fun x i j => x j i, fun y j i => y i j, fun _ => rfl, fun _ => rfl⟩

def parallel (V : ∀ j, DMC (A j) (B j)) :=
  bundle (fun j => lift (V j) (fun x : ∀ j, A j => x j))

def encode (T : ∀ j, DMC M (Fin n → A j)) := dmcComp (bundle T) (det (stream A n))

lemma pass_receiver (T : ∀ j, DMC M (Fin n → A j)) (j : Fin K) (W : DMC (A j) Y) :
    dmcComp (encode T) ((lift W (fun x : ∀ j, A j => x j)).power n) =
    dmcComp (T j) (W.power n) := by
  unfold encode
  rw [assoc, det_comp]
  change dmcComp (bundle T) (lift (W.power n) (fun x => x j)) = _
  rw [← det_comp, ← assoc, bundle_proj]

def freeze (V : S → DMC X Y) (s : Fin n → S) : DMC (Fin n → X) (Fin n → Y) :=
  bundle fun i => lift (V (s i)) fun x : Fin n → X => x i

def splitState (n : ℕ) (S Y : Type) : (Fin n → S × Y) ≃ ((Fin n → S) × (Fin n → Y)) :=
  ⟨fun x => (fun i => (x i).1,fun i => (x i).2), fun p i => (p.1 i,p.2 i),
   fun _ => rfl, fun _ => rfl⟩

lemma tag_power (P : ProbDist M) (T : DMC M (Fin n → X)) (q : ProbDist S) (V : S → DMC X Y) :
    mutualInfo ((dmcComp T ((tag q V).power n)).joint P) =
    ∑ s, (iidDist q n).pmf s * mutualInfo ((dmcComp T (freeze V s)).joint P) := by
  rw [← info_tag, ← comp_tag]
  apply iso_info _ _ (splitState n S Y)
  intro m y
  simp only [dmcComp,tag,DMC.power,iidDist,freeze,bundle,lift,splitState,Equiv.coe_fn_mk,
    Finset.prod_mul_distrib]

lemma pass_eve (P : ProbDist M) (T : ∀ j, DMC M (Fin n → A j))
    (V : S → ∀ j, DMC (A j) (B j)) (s : Fin n → S) :
    mutualInfo ((dmcComp (encode T) (freeze (fun t => parallel (V t)) s)).joint P) =
    mutualInfo ((bundle (fun j => dmcComp (T j) (freeze (fun t => V t j) s))).joint P) := by
  unfold encode
  rw [assoc,det_comp]
  apply iso_info _ _ (stream B n).symm
  intro m y
  change (∑ a : ∀ j, Fin n → A j,
    (∏ j, (T j).trans m (a j)) * ∏ i, ∏ j, (V (s i) j).trans (a j i) (y i j)) =
    ∏ j, ∑ x, (T j).trans m x * ∏ i, (V (s i) j).trans (x i) (y i j)
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_comm (f := fun i j => (V (s i) j).trans (a j i) (y i j))]

open Lean in
run_cmd do
  for n in #[``pass_receiver, ``tag_power, ``pass_eve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Parallel
end
