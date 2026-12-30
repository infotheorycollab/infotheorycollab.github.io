import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.DeletionCount
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BadFin
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CutMean
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Conditional

/-! An unsafe block either has too many deletions or has at least one
deletion and an adjacent bad input event. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Mask Align

def badBit {L : ℕ} (x : Word L) : ℝ := if x ∈ badWords L then 1 else 0

theorem bad_bit (x : Stream) (L i : ℕ) :
    Bad (source L x) L i ↔ slice x (i*L) L ∈ badWords L := by
  rw [mem_badWords,Bad]
  have hh : (fun j : Fin L => bits (source L x i) j.val) = slice x (i*L) L := by
    funext j
    simp [bits,source]
  rw [hh]

def excessMark {L : ℕ} (D : Word L) :=
  exp (-(L:ℝ)/1000) * exp (deletions D : ℝ)

theorem flag_point (x D : Stream) (L i : ℕ) :
    let f (j : ℕ) := badBit (slice x (j*L) L) * (deletions (slice D (i*L) L):ℝ)
    (if Unsafe (source L x) (observed L x D) L i then (1:ℝ) else 0) ≤
      excessMark (slice D (i*L) L) + f (i-1) + f i + f (i+1) := by
  intro f
  have hp (j) : 0 ≤ f j := by unfold f badBit; split <;> positivity
  have ht (j) (hj : Bad (source L x) L j)
      (hy : (observed L x D i).length < L) : 1 ≤ f j := by
    unfold f badBit
    rw [ite_eq_left ((bad_bit x L j).mp hj),one_mul]
    have hh := length_read (slice x (i*L) L) (slice D (i*L) L)
    unfold observed at hy
    exact_mod_cast (show 1 ≤ deletions (slice D (i*L) L) by omega)
  have hm : 0 ≤ excessMark (slice D (i*L) L) := by unfold excessMark; positivity
  have := hp (i-1)
  have := hp i
  have := hp (i+1)
  split
  · rename_i h
    rcases h with h | ⟨hy,h|h|h⟩
    · have hh := length_read (slice x (i*L) L) (slice D (i*L) L)
      unfold observed at h
      have hd : (L:ℝ) ≤ 1000 * (deletions (slice D (i*L) L):ℝ) := by
        exact_mod_cast (show L ≤ 1000 * deletions (slice D (i*L) L) by omega)
      have he : 1 ≤ excessMark (slice D (i*L) L) := by
        rw [excessMark,← exp_add,one_le_exp_iff]; linarith
      linarith
    · linarith [ht _ h hy]
    · linarith [ht _ h hy]
    · linarith [ht _ h hy]
  · linarith

open Lean in
run_cmd do
  for nm in #[``bad_bit,``flag_point] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
