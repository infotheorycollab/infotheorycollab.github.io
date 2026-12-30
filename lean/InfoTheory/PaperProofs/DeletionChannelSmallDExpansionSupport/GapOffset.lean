import Mathlib.Logic.Equiv.Fin.Rotate
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapTruncation

/-! Rotating the skips corresponds to starting at the second sampled site. The cutoff and the complex gap weights are permutation invariant. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {M : ℕ}

def offset (k : Fin M → ℕ) (i : ℕ) := i + ∑ j, if j.val < i then k j else 0

theorem offset_strict (k : Fin M → ℕ) : StrictMono (offset k) := by
  intro i j hij
  apply Nat.add_lt_add_of_lt_of_le hij
  exact sum_le_sum fun _ _ => by split_ifs <;> omega

theorem offset_upper (k : Fin M → ℕ) (i : ℕ) :
    offset k i ≤ i + ∑ j, k j := by
  exact Nat.add_le_add le_rfl (sum_le_sum fun _ _ => by split <;> omega)

theorem offset_next (k : Fin M → ℕ) (i : ℕ) (hi : i < M) :
    offset k (1+i) = offset k 1 + offset (k ∘ finRotate M) i := by
  cases M with
  | zero => omega
  | succ M =>
    have hh (j : Fin M) : finRotate (M+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    have ht (a b : ℕ) : a+1 < 1+b ↔ a < b := by omega
    have ht' (a : ℕ) : ¬ a+1 < 1 := by omega
    unfold offset
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun j => if j.val < 1 then k j else 0),
      Fin.sum_univ_castSucc (fun j => if j.val < i then (k ∘ finRotate (M+1)) j else 0)]
    simp [ht,ht',hh,show ¬ M < i by omega]
    omega

theorem truncate_perm (t : ℂ) (F : (Fin M → ℕ) → ℂ) (L : ℕ) (σ : Equiv.Perm (Fin M)) :
    truncateGaps t (fun k => F (k ∘ σ)) L = truncateGaps t F L := by
  let e : Equiv.Perm (Fin M → ℕ) :=
    ⟨fun k => k ∘ σ,fun k => k ∘ σ.symm,fun k => by ext; simp,fun k => by ext; simp⟩
  have ht (k : Fin M → ℕ) : ∑ i, (e k) i = ∑ i, k i := Equiv.sum_comp σ k
  unfold truncateGaps
  rw [← e.tsum_eq (fun k => if (∑ i, k i) ≤ L then gapTerm t F k else 0)]
  apply tsum_congr
  intro k
  simp only [gapTerm,ht]
  rfl

open Lean in
run_cmd do
  for nm in #[``offset_strict,``offset_upper,``offset_next,``truncate_perm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
