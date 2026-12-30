import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedSignals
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


theorem known_state (A : Part n) (j : Fin (steps A+1)) :
    Derive (graph w) (sources w) (state w A j) := by
  induction j using Fin.induction with
  | zero =>
    exact Derive.trans (Derive.subset subset_union_left) (know_sink w (visit A 0))
  | succ i ih =>
    rw [nextState]
    have hr : Derive (graph w) (sources w) (R w A i) := .subset (know_aux w A i)
    exact .pair (.trans (.pair ih hr) (encode w A i)) hr

theorem known_wire (x : Wire n) : Derive (graph w) (sources w) (block w x) := by
  rcases x with l|(⟨A,i⟩|⟨A,i⟩)
  · exact Derive.trans (Derive.subset subset_union_left) (know_old w l)
  · exact Derive.subset (know_aux w A i)
  have h := known_state w A i.succ
  rw [nextState] at h
  exact Derive.trans h (.subset subset_union_left)

theorem joint : Derive (graph w) (sources w) univ := by
  have e : bundle w univ = univ := by ext; simp [bundle]
  rw [← e]
  exact join_all w _ _ _ (fun i _ => known_wire w i)

theorem stage_disjoint (A : Part n) :
    (↑(univ : Finset (Fin (steps A))) : Set _).PairwiseDisjoint (R w A) := by
  intro i _ j _ hij
  apply Fragment.sep
  simpa [fresh] using hij

theorem stage_sources (A : Part n) : univ.biUnion (R w A) ⊆ sources w := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact know_aux w A i hi

theorem independent_sources (A : Part n) :
    Disjoint (originals w) (univ.biUnion (R w A)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨B,_,hb⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (Fragment.sep (width w) (i:=old (src B))
    (j:=fresh A j) (by simp [old,fresh])) hb hj

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.known_state, ``Lifted.known_wire, ``Lifted.joint, ``Lifted.stage_disjoint, ``Lifted.stage_sources, ``Lifted.independent_sources] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
