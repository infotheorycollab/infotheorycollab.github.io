import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FixedGaps

/-! Reading each retained symbol from an ordinary finite block. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

def readGaps : {n : ℕ} → (Fin n → ℕ) → List Bool → Word n
  | 0, _, _ => Fin.elim0
  | _+1, k, z => Fin.cons (z[k 0]?.getD false) (readGaps (Fin.tail k) (z.drop (k 0+1)))

theorem read_cons {n : ℕ} (k : Fin (n+1) → ℕ) (a : Bool) (u : Word (k 0)) (v : List Bool) :
    readGaps k (List.ofFn u ++ a::v) = Fin.cons a (readGaps (Fin.tail k) v) := by
  rw [readGaps,List.getElem?_append_right (by simp),List.drop_append,List.drop_of_length_le (by simp)]
  simp

theorem read_coord {n : ℕ} (k : Fin n → ℕ) (z : List Bool) (i : Fin n) :
    readGaps k z i =
      z[i.val + ∑ j : Fin n, if j.val ≤ i.val then k j else 0]?.getD false := by
  induction n generalizing z with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [readGaps]
    | succ i =>
      rw [readGaps,Fin.cons_succ,ih,List.getElem?_drop]
      simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.zero_le,ite_true,
        Nat.add_le_add_iff_right,Fin.tail]
      congr 2
      omega

theorem skip_as_sum (m : ℕ) (f : Law) (u : List Bool) :
    skip m f u = ∑ x : Word m, f (u ++ List.ofFn x) := by
  induction m generalizing u with
  | zero => simp [Word,skip]
  | succ m ih =>
    rw [skip,ih,ih,sum_cons m (fun z => f (u ++ z)),sum_add_distrib]
    simp

open Lean in
run_cmd do
  for nm in #[``read_cons, ``read_coord, ``skip_as_sum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
