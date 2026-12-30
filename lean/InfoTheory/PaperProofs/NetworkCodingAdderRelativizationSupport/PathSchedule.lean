import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Schedule
import Mathlib.Data.Finset.Max
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

/-- A directed path given by its vertices in the DAG's topological order,
truncated at the last source vertex. -/
structure SourcePath (N : MultiSourceDAG V K) where
  nodes : Finset (Fin V)
  last : Fin V
  endpoint : last ∈ Set.range N.src
  upper : ∀ v ∈ nodes, v ≤ last
  hosts : ∀ i, N.src i ∈ nodes
  consecutive : ∀ u ∈ nodes, ∀ v ∈ nodes, u < v →
    (∀ z ∈ nodes, z < v → z ≤ u) → active N u v

namespace SourcePath

variable (P : SourcePath N)

def earlier := univ.filter fun i => N.src i < P.last

def pathLoad (u v : Fin V) : Finset (Fin K) :=
  univ.filter fun i => u ∈ P.nodes ∧ v ∈ P.nodes ∧ active N u v ∧ N.src i ≤ u

def schedule : Schedule N P.earlier.card where
  station := fun v => v ∈ P.nodes
  hosts := P.hosts
  load := P.pathLoad
  valid _ _ _ hi := (mem_filter.mp hi).2
  covers v hv i hi := by
    let B := P.nodes.filter fun z => z < v
    have hB : N.src i ∈ B := mem_filter.mpr ⟨P.hosts i,hi⟩
    have hn : B.Nonempty := ⟨_,hB⟩
    obtain ⟨hu,hl⟩ := mem_filter.mp (B.max'_mem hn)
    have ha := P.consecutive _ hu v hv hl (fun z hz h =>
      B.le_max' z (mem_filter.mpr ⟨hz,h⟩))
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,hu,hv,ha,B.le_max' _ hB⟩⟩
  bound u v := by
    apply card_le_card
    intro i hi
    obtain ⟨_,hv,ha,hle⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt hle
      (lt_of_lt_of_le ha.1 (P.upper v hv))⟩

theorem width :
    P.earlier.card = K - (univ.filter fun i => N.src i = P.last).card := by
  have h : P.earlier = (univ.filter fun i => N.src i = P.last)ᶜ := by
    ext i
    simp only [earlier,mem_filter,mem_univ,true_and,mem_compl]
    exact (P.upper _ (P.hosts i)).lt_iff_ne
  rw [h,card_compl,Fintype.card_fin]

end SourcePath

open Lean in
run_cmd do
  for n in #[``SourcePath.consecutive, ``SourcePath.earlier, ``SourcePath.pathLoad, ``SourcePath.schedule, ``SourcePath.width] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
