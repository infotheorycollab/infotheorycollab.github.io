import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.PathSchedule
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

/-- Structural conclusion for any completion of the gadget.
The old network and the auxiliary sinks may have arbitrary vertex labels. -/
theorem two_sites {D : MultiSourceDAG V (K+1)} (i : Fin K)
    (a b : Fin V) (hab : active D a b) (ha : D.src 0 = a)
    (hb : ∀ j : Fin K, D.src j.succ = b) :
    D.src 0 ≠ D.src i.succ ∧ ¬active D b a ∧
    ∃ P : SourcePath D, P.earlier.card = 1 := by
  have hh (j : Fin (K+1)) : D.src j = a ∨ D.src j = b := by
    cases j using Fin.cases with
    | zero => exact Or.inl ha
    | succ j => exact Or.inr (hb j)
  have hl := hab.1
  refine ⟨by rw [ha,hb]; exact hl.ne,fun h => (not_lt_of_ge hl.le) h.1,?_⟩
  let P : SourcePath D := {
    nodes := {a,b}
    last := b
    endpoint := ⟨i.succ,hb i⟩
    upper := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact hl.le
      exact le_rfl
    hosts := by intro j; simpa using hh j
    consecutive := by
      intro u hu v hv h _
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | exact hab | omega
  }
  have he : P.earlier = {0} := by
    ext j
    simp only [SourcePath.earlier,mem_filter,mem_univ,true_and,mem_singleton]
    change D.src j < b ↔ j = 0
    cases j using Fin.cases with
    | zero => simp [ha,hl]
    | succ j => simp [hb]
  exact ⟨P,by rw [he,card_singleton]⟩

open Lean in
run_cmd do
  for n in #[``two_sites] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
