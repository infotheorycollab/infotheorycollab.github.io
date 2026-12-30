import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Maps.Proper.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology


variable {J T : Type} [Fintype J]

def mixtures (f : T → J → ℝ) (n : ℕ) :=
  {x : J → ℝ | ∃ (w : Fin n → ℝ) (z : Fin n → T), w ∈ stdSimplex ℝ (Fin n) ∧
    ∑ i, w i • f (z i) = x}

theorem sparse {f : T → J → ℝ} {x : J → ℝ} (h : x ∈ convexHull ℝ (range f)) :
    ∃ n ≤ Fintype.card J + 1, x ∈ mixtures f n := by
  classical
  obtain ⟨I,hI,z,w,hz,hi,hw,hs,e⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hc := hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let a := (Fintype.equivFin I).symm
  choose v hv using fun i => hz (mem_range_self i)
  refine ⟨Fintype.card I,by simpa using hc,w ∘ a,v ∘ a,⟨fun i => (hw _).le,?_⟩,?_⟩
  · exact (a.sum_comp w).trans hs
  · simp only [Function.comp_apply,hv]
    exact (a.sum_comp (fun i => w i • z i)).trans e

theorem combinations {f : T → J → ℝ} :
    convexHull ℝ (range f) = ⋃ n ∈ Finset.range (Fintype.card J + 2), mixtures f n := by
  ext x
  simp only [mem_iUnion,Finset.mem_range]
  constructor
  · intro h
    obtain ⟨n,hn,hx⟩ := sparse h
    exact ⟨n,by omega,hx⟩
  · rintro ⟨n,_,w,z,hw,rfl⟩
    exact (convex_convexHull ℝ (range f)).sum_mem (fun i _ => hw.1 i) hw.2
      (fun i _ => subset_convexHull ℝ _ (mem_range_self (z i)))

theorem compact_hull [TopologicalSpace T] [CompactSpace T] {f : T → J → ℝ}
    (hf : Continuous f) : IsCompact (convexHull ℝ (range f)) := by
  rw [combinations]
  apply Finset.isCompact_biUnion
  intro n _
  let g := fun p : (Fin n → ℝ) × (Fin n → T) => ∑ i, p.1 i • f (p.2 i)
  have hc : Continuous g := by unfold g;fun_prop
  have he : mixtures f n = g '' (stdSimplex ℝ (Fin n) ×ˢ (univ : Set (Fin n → T))) := by
    ext x
    constructor
    · rintro ⟨w,z,hw,rfl⟩
      exact ⟨(w,z),⟨hw,mem_univ _⟩,rfl⟩
    · rintro ⟨⟨w,z⟩,⟨hw,_⟩,rfl⟩
      exact ⟨w,z,hw,rfl⟩
  rw [he]
  exact ((isCompact_stdSimplex ℝ _).prod isCompact_univ).image hc

open Lean in
run_cmd do
  for n in #[``sparse, ``combinations, ``compact_hull] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
