import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayDerive
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Lifted
namespace Relay
variable {n : ℕ} [NeZero n]

open Chain Fragment
variable (w : Label n → ℕ)

abbrev received (p : Sink n) := bunch w (hear p)
abbrev original (A : Part n) := unit w (kept (old (src A)))
abbrev key (A : Part n) (i : Fin (steps A)) := unit w (kept (fresh A i))
abbrev middle (A : Part n) (i : Fin (steps A)) := unit w (kept (bottleneck A i))

def ready (A : Part n) : Fin (steps A + 1) → Block (count w) :=
  Fin.cases (received w (visit A 0)) (fun i => middle w A i ∪ key w A i)

theorem enter (A : Part n) (j : Fin (steps A + 1)) :
    Derive (expanded w) (ready w A j) (bunch w (feed A j)) := by
  cases j using Fin.cases with
  | zero => exact .subset (Subset.refl _)
  | succ i =>
    have hu := carryRead w A i.succ (Subset.refl _)
    rw [← pointImage] at hu
    change Derive _ (liftSet w (state w A i.succ)) _ at hu
    rw [nextState,liftSet,image_union] at hu
    change Derive _ (liftSet w (W w A i) ∪ liftSet w (R w A i)) _ at hu
    rw [liftBlock w (bottleneck A i),liftBlock w (fresh A i)] at hu
    exact hu

theorem encodeStage (A : Part n) (i : Fin (steps A)) :
    Derive (expanded w) (ready w A i.castSucc ∪ key w A i) (middle w A i) := by
  apply transfer
  intro y hy
  simp only [kept,bottleneck,adj,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl
  · refine .trans (.subset subset_union_right) ?_
    exact .trans (.subset (by simp [bunch,many,adj,extra,portInputs,key,unit]))
      (rule w (extra A i .localR))
  exact .trans (.subset subset_union_left) (.trans (enter w A i.castSucc) (rule w (extra A i .prev)))

theorem unmask (A : Part n) (i : Fin (steps A)) :
    Derive (expanded w) (middle w A i ∪ received w (visit A i.succ)) (key w A i) := by
  apply transfer
  intro y hy
  simp only [kept,fresh,adj,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl
  · refine .trans (.subset subset_union_left) ?_
    exact .trans (.subset (by simp [bunch,many,adj,extra,portInputs,middle,unit]))
      (rule w (extra A i .outL))
  exact .trans (.subset subset_union_right) (rule w (extra A i .nextInput))

theorem stages_for (A : Part n) :
    ∃ us, Network (expanded w) (original w A) (received w (visit A 0)) us
       (univ.biUnion (key w A)) (∑ j, (key w A j).card) ∧
       ∀ Y, Y ∈ us ↔ ∃ j : Fin (steps A), received w (visit A j.succ) = Y := by
  apply Chain.walk (ready w A) (fun i => received w (visit A i)) (middle w A) (key w A)
  · rfl
  · intro j; simp only [ready,Fin.cases_succ]
  · intro j; rw [one_size,one_size]; rfl
  · exact encodeStage w A
  · exact unmask w A
  exact .trans (enter w A (Fin.last _)) (rule w (kept (old (src A))))

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.enter, ``Relay.encodeStage, ``Relay.unmask, ``Relay.stages_for] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
