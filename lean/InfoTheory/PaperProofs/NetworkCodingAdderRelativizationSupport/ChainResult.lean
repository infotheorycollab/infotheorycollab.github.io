import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.ScheduledBound
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Tournament
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.PathSchedule
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

open scoped ENNReal

def ChainBounds (N : MultiSourceDAG V K) (δ : ℝ) (B : ℝ≥0∞) :=
  min B (capacity (fixedSuccess N δ)) ≤ capacity (Exact (Free (N := N))) ∧
  capacity (Exact (Free (N := N))) ≤ capacity (Vanishing (Free (N := N))) ∧
  capacity (Vanishing (Free (N := N))) ≤ capacity (fixedSuccess N δ)

theorem source_chain (P : SourcePath N) (hk : 0 < K) {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1) :
    ChainBounds N δ (ceilingRate (K - (univ.filter fun i => N.src i = P.last).card)) := by
  rw [← P.width]
  exact P.schedule.bounds hk hd hu

theorem source_tournament (h : SourceTournament N) (hk : 0 < K) {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1) : ChainBounds N δ 1 := by
  rw [← show ceilingRate 1 = 1 by simp [ceilingRate]]
  exact (tournamentSchedule h).bounds hk hd hu

theorem ChainBounds.equality {δ : ℝ} {B : ℝ≥0∞} (h : ChainBounds N δ B)
    (he : capacity (Vanishing (Free (N := N))) ≤ B) :
    capacity (Exact (Free (N := N))) = capacity (Vanishing (Free (N := N))) :=
  le_antisymm h.2.1 ((le_min he h.2.2).trans h.1)

theorem ChainBounds.all_equal {δ : ℝ} {B : ℝ≥0∞} (h : ChainBounds N δ B)
    (he : capacity (fixedSuccess N δ) ≤ B ∨ capacity (Vanishing (Free (N := N))) < B) :
    capacity (Exact (Free (N := N))) = capacity (Vanishing (Free (N := N))) ∧
    capacity (Vanishing (Free (N := N))) = capacity (fixedSuccess N δ) := by
  have hd : capacity (fixedSuccess N δ) ≤ B := by
    rcases he with he|he
    · exact he
    by_contra! hlt
    exact he.not_ge ((min_eq_left hlt.le).symm.le.trans (h.1.trans h.2.1))
  exact ⟨h.equality (h.2.2.trans hd),le_antisymm h.2.2
    ((min_eq_right hd).symm.le.trans (h.1.trans h.2.1))⟩

open Lean in
run_cmd do
  for n in #[``ChainBounds, ``source_chain, ``source_tournament, ``ChainBounds.equality, ``ChainBounds.all_equal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
