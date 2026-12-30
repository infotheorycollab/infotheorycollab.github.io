import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Forest
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite embedding multiplicity and bounds for an arbitrary window. -/
noncomputable section
open Finset Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {n : ℕ}

/-- Enumerating masks of the correct weight is equivalent to choosing
all ordered embeddings: every increasing embedding retains exactly the
complement of its deleted set. -/
def embeddings (x : Word n) (s D : Finset (Fin n)) :=
  (s.powersetCard (s ∩ D).card).filter fun E =>
    ((s \ E).sort (· ≤ ·)).map x = ((s \ D).sort (· ≤ ·)).map x

def logCount (x : Word n) (s D : Finset (Fin n)) :=
  log ((embeddings x s D).card : ℝ)

theorem embedding_bounds (x : Word n) (s D : Finset (Fin n)) :
    1 ≤ (embeddings x s D).card ∧ (embeddings x s D).card ≤ n ^ D.card := by
  constructor
  · apply card_pos.mpr
    refine ⟨s ∩ D, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, rfl⟩, ?_⟩⟩
    rw [show s \ (s ∩ D) = s \ D by ext; simp]
  · by_cases hn : n = 0
    · subst n
      have h (s : Finset (Fin 0)) : s = ∅ := by ext i; exact Fin.elim0 i
      simp [h D, h s, embeddings]
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard]
    have hs : s.card ≤ n := by simpa using s.card_le_univ
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hs _).trans
      (Nat.pow_le_pow_right (by omega) (card_le_card inter_subset_right)))

theorem log_bounds (x : Word n) (s D : Finset (Fin n)) :
    0 ≤ logCount x s D ∧ logCount x s D ≤ D.card * log n := by
  obtain ⟨hl,hu⟩ := embedding_bounds x s D
  have h : (1:ℝ) ≤ (embeddings x s D).card := by exact_mod_cast hl
  refine ⟨log_nonneg h, ?_⟩
  rw [← log_pow]
  apply log_le_log (by linarith : (0:ℝ) < (embeddings x s D).card)
  exact_mod_cast hu

def reward (x : Word n) (s D : Finset (Fin n)) :=
  logCount x univ D - logCount x s D

theorem reward_bound (x : Word n) (s D : Finset (Fin n)) :
    |reward x s D| ≤ D.card * log n := by
  unfold reward
  obtain ⟨ha,hb⟩ := log_bounds x univ D
  obtain ⟨hc,hd⟩ := log_bounds x s D
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open Lean in
run_cmd do
  for nm in #[``embedding_bounds, ``log_bounds, ``reward_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
