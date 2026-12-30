import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

/-! The topological step of the connected version of Carathéodory.
For continuous coordinate ratios on a connected set containing all
vertices, two ratios must attain their maximum together somewhere. -/

open Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem connected_simplex_tie {E ι : Type*} [TopologicalSpace E] [Fintype ι] [Nontrivial ι]
    {S : Set E} (hs : IsPreconnected S) (z : ι → E) (hz : ∀ i, z i ∈ S)
    (r : ι → E → ℝ) (hr : ∀ i, Continuous (r i))
    (hpos : ∀ i, 0 < r i (z i)) (hzero : ∀ i j, i ≠ j → r i (z j) = 0) :
    ∃ x ∈ S, ∃ i j, i ≠ j ∧ r i x = r j x ∧ ∀ k, r k x ≤ r i x := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let T := Finset.univ.erase i
  have hj : j ∈ T := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hT : T.Nonempty := ⟨j,hj⟩
  let M := fun x => T.sup' hT (fun k => r k x)
  have hm : Continuous M := Continuous.finset_sup'_apply hT fun k _ => hr k
  have ha : r i (z j) ≤ M (z j) := by
    rw [hzero i j hij]
    exact (hpos j).le.trans (Finset.le_sup' (fun k => r k (z j)) hj)
  have hb : M (z i) ≤ r i (z i) := by
    apply Finset.sup'_le
    intro k hk
    rw [hzero k i (Finset.mem_erase.mp hk).1]
    exact (hpos i).le
  obtain ⟨x,hx,h⟩ := hs.intermediate_value₂ (hz j) (hz i)
    (hr i).continuousOn hm.continuousOn ha hb
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup' hT (fun k => r k x)
  refine ⟨x,hx,i,k,(Finset.mem_erase.mp hk).1.symm,h.trans he,?_⟩
  intro l
  by_cases hl : l = i
  · rw [hl]
  · rw [h]
    exact Finset.le_sup' (fun k => r k x) (Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩)

open Lean in
run_cmd do
  let decl := ``connected_simplex_tie
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
