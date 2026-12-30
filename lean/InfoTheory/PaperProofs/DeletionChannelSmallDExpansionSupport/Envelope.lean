import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Forest
import Mathlib.Order.Lattice.Nat

/-! Extremal alignments, in zero-based coordinates. Only the first M
ranks matter. The gap inequality records strict increase on that interval. -/
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
namespace Align

abbrev Stream := ℕ → Bool
abbrev Path := ℕ → ℕ

structure Fits (x y : Stream) (n M : ℕ) (a : Path) : Prop where
  bound : ∀ i, i < M → a i < n
  step : ∀ i j, i ≤ j → j < M → a i + j ≤ a j + i
  same : ∀ i, i < M → x (a i) = y i

variable {x y : Stream} {n M : ℕ} {a : Path}

theorem extremes (ha : Fits x y n M a) :
    ∃ l r : Path, Fits x y n M l ∧ Fits x y n M r ∧
      ∀ b, Fits x y n M b → ∀ i, i < M → l i ≤ b i ∧ b i ≤ r i := by
  let S (i : ℕ) := {k | ∃ b : Path, Fits x y n M b ∧ b i = k}
  let l (i : ℕ) := sInf (S i)
  let r (i : ℕ) := sSup (S i)
  have hs (i) : (S i).Nonempty := ⟨a i,a,ha,rfl⟩
  have hb (i) (hi : i < M) : BddAbove (S i) := by
    refine ⟨n,?_⟩
    rintro _ ⟨b,h,rfl⟩
    exact (h.bound i hi).le
  have hl (i) : l i ∈ S i := Nat.sInf_mem (hs i)
  have hr (i) (hi : i < M) : r i ∈ S i := Nat.sSup_mem (hs i) (hb i hi)
  have h (b) (hfit : Fits x y n M b) (i) (hi : i < M) : l i ≤ b i ∧ b i ≤ r i :=
    ⟨Nat.sInf_le (s := S i) ⟨b,hfit,rfl⟩,le_csSup (hb i hi) ⟨b,hfit,rfl⟩⟩
  refine ⟨l,r,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,h⟩
  · intro i hi
    exact (h a ha i hi).1.trans_lt (ha.bound i hi)
  · intro i j hij hj
    obtain ⟨b,hb,he⟩ := hl j
    rw [← he]
    exact (Nat.add_le_add_right (h b hb i (by omega)).1 _).trans (hb.step i j hij hj)
  · intro i hi
    obtain ⟨b,hb,he⟩ := hl i
    rw [← he,hb.same i hi]
  · intro i hi
    obtain ⟨b,hb,he⟩ := hr i hi
    rw [← he]
    exact hb.bound i hi
  · intro i j hij hj
    obtain ⟨b,hb,he⟩ := hr i (by omega)
    rw [← he]
    exact (hb.step i j hij hj).trans (Nat.add_le_add_right (h b hb j hj).2 _)
  · intro i hi
    obtain ⟨b,hb,he⟩ := hr i hi
    rw [← he,hb.same i hi]

open Lean in
run_cmd do
  for ax in ← collectAxioms ``extremes do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end Align
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
