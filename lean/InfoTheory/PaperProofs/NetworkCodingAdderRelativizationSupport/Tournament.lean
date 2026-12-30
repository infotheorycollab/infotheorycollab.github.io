import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Schedule
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

def SourceTournament (N : MultiSourceDAG V K) : Prop :=
  (∀ i j, N.src i < N.src j → active N (N.src i) (N.src j)) ∧
  (∀ i j k, N.src i = N.src j → N.src i < N.src k → i = j)

def tournamentLoad (N : MultiSourceDAG V K) (u v : Fin V) : Finset (Fin K) :=
  univ.filter fun i => N.src i = u ∧ u < v ∧ v ∈ Set.range N.src

def tournamentSchedule (h : SourceTournament N) : Schedule N 1 where
  station := fun v => v ∈ Set.range N.src
  hosts i := ⟨i,rfl⟩
  load := tournamentLoad N
  valid u v i hi := by
    obtain ⟨hu,hl,j,hv⟩ := (mem_filter.mp hi).2
    subst u v
    exact ⟨⟨i,rfl⟩,⟨j,rfl⟩,h.1 i j hl,le_rfl⟩
  covers v hv i hi := ⟨N.src i,mem_filter.mpr ⟨mem_univ _,rfl,hi,hv⟩⟩
  bound u v := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hu,hl,k,hv⟩ := (mem_filter.mp hi).2
    exact h.2 i j k (hu.trans (mem_filter.mp hj).2.1.symm) (by rwa [hu,hv])

open Lean in
run_cmd do
  for n in #[``SourceTournament, ``tournamentLoad, ``tournamentSchedule] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
