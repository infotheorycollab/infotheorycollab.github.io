import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColNodes
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.DagSystem
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical

inductive Link : Node w → Node w → Prop
  | send (a : Wire w) (ha : live w a) : Link (start w a) (relay w a)
  | recv (a : Wire w) (ha : live w a) : Link (relay w a) (finish w a)

inductive Ask : Node w → Fragment w → Prop
  | source (A : Part n) (k : Fin (w (src A))) : Ask (store w (src A)) ⟨A,k⟩
  | sink (p : Sink n) (k : Fin (w (src (target p)))) :
      Ask (gate w (.inr p)) ⟨target p,k⟩

def dag : MultiSourceDAG (V w) (K w) where
  adj u v := decide (Link w ((number w).symm u) ((number w).symm v))
  src _ := number w (home w)
  dem v i := decide (Ask w ((number w).symm v) ((frag w).symm i))

lemma adj (u v) :
    (dag w).adj (number w u) (number w v) = true ↔ Link w u v := by simp [dag]

lemma dem (v i) :
    (dag w).dem (number w v) (frag w i) = true ↔ Ask w v i := by simp [dag]

lemma forward {u v} (h : Link w u v) : number w u < number w v := by
  cases h with
  | send a ha => exact earlier w (steps w a ha).1
  | recv a ha => exact earlier w (steps w a ha).2

lemma nonlocal (hw : ∀ z, 0 < w z) :
    ∃ v i, (dag w).dem v i = true ∧ (dag w).src i ≠ v := by
  let A := full n
  let k : Fin (w (src A)) := ⟨0,hw _⟩
  refine ⟨number w (store w (src A)),frag w ⟨A,k⟩,(dem w _ _).mpr (.source A k),?_⟩
  intro h
  cases (number w).injective (show number w (home w) = number w (store w (src A)) from h)

def arc {u v} (h : Link w u v) : Dag.Arc (dag w) :=
  ⟨toLex (number w u,number w v),mem_filter.mpr ⟨mem_univ _,forward w h,(adj w u v).mpr h⟩⟩

lemma start_ne (a b : Wire w) : start w a ≠ relay w b := by
  rcases a with ⟨l,(_|p),k⟩
  · cases l <;> simp [start,producer,home,gate,relay]
  · simp [start,store,relay]

lemma end_ne (a b : Wire w) : finish w a ≠ relay w b := by
  rcases a with ⟨l,(_|p),k⟩ <;> simp [finish,gate,store,relay]

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.adj, ``Gadget.Col.dem, ``Gadget.Col.forward, ``Gadget.Col.nonlocal, ``Gadget.Col.arc, ``Gadget.Col.start_ne, ``Gadget.Col.end_ne] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
