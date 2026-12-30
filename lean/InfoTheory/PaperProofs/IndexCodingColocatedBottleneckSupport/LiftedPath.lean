import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainWalk
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Wiring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget
namespace Lifted
variable {n : ℕ} [NeZero n]

open Fragment Chain
variable (w : Label n → ℕ)


abbrev nodes := Fragment.size (width w)
abbrev graph := Fragment.graph (width w) (rules n)
abbrev block := one (width w)
abbrev bundle := many (width w)
abbrev heard (p : Sink n) := bundle w (observed p)
abbrev state (A : Part n) (i : Fin (steps A+1)) := bundle w (carry A i)
abbrev R (A : Part n) (j : Fin (steps A)) := block w (fresh A j)
abbrev W (A : Part n) (j : Fin (steps A)) := block w (bottleneck A j)
abbrev S (A : Part n) := block w (old (src A))

theorem single (x : Wire n) : bundle w {x} = block w x := by
  simp [bundle,many,block]

theorem add (x : Wire n) (T : Finset (Wire n)) :
    bundle w (insert x T) = block w x ∪ bundle w T := by
  simp only [bundle,many,biUnion_insert,block]

theorem readout (x : Wire n) : Derive (graph w) (bundle w (see x)) (block w x) :=
  dependency _ (rules n) x

theorem nextState (A : Part n) (i : Fin (steps A)) :
    state w A i.succ = W w A i ∪ R w A i := by
  simp only [state,carry,Fin.cases_succ,add,single,W,R]

theorem encode (A : Part n) (i : Fin (steps A)) :
    Derive (graph w) (state w A i.castSucc ∪ R w A i) (W w A i) := by
  rw [union_comm,← add]
  exact readout w (bottleneck A i)

theorem decode (A : Part n) (i : Fin (steps A)) :
    Derive (graph w) (W w A i ∪ heard w (visit A i.succ)) (R w A i) := by
  rw [← add]
  exact readout w (fresh A i)

theorem paths (A : Part n) :
    ∃ us, Network (graph w) (S w A) (heard w (visit A 0)) us
       (univ.biUnion (R w A)) (∑ j, (R w A j).card) ∧
       ∀ Y, Y ∈ us ↔ ∃ j : Fin (steps A), heard w (visit A j.succ) = Y := by
  apply Chain.walk (state w A) (fun i => heard w (visit A i)) (W w A) (R w A)
  · rfl
  · exact nextState w A
  · intro j
    rw [one_size,one_size]
    rfl
  · exact encode w A
  · exact decode w A
  exact readout w (old (src A))

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.single, ``Lifted.add, ``Lifted.readout, ``Lifted.nextState, ``Lifted.encode, ``Lifted.decode, ``Lifted.paths] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
