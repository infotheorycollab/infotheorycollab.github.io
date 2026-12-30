import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalLP
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Flat iteration order of an encoded rational LP -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.EncodedRationalLP

def rowEntry (lp : EncodedRationalLP) (row : Fin lp.numConstraints) (column : Fin (lp.numVariables + 1)) : ℚ :=
  if h : column.val < lp.numVariables then lp.coef row ⟨column.val, h⟩ else lp.rhs row

/-- Objective entries come first. The remaining ordinal splits into a row
quotient and a column remainder, with the last column holding the right-hand side. -/
def flatEntry (lp : EncodedRationalLP) (rank : Fin (lp.numVariables + lp.numConstraints * (lp.numVariables + 1))) : ℚ :=
  match finSumFinEquiv.symm rank with
  | .inl c => lp.objective c
  | .inr j => let pos := finProdFinEquiv.symm j; lp.rowEntry pos.1 pos.2

theorem flatEntry_objective (lp : EncodedRationalLP) (column : Fin lp.numVariables) :
    lp.flatEntry (column.castAdd (lp.numConstraints * (lp.numVariables + 1))) = lp.objective column := by
  simp [flatEntry, finSumFinEquiv_symm_apply_castAdd]

theorem flatEntry_row (lp : EncodedRationalLP) (row : Fin lp.numConstraints) (column : Fin (lp.numVariables + 1)) :
    lp.flatEntry ((finProdFinEquiv (row, column)).natAdd lp.numVariables) = lp.rowEntry row column := by
  simp [flatEntry, finSumFinEquiv_symm_apply_natAdd]

theorem flatEntry_ordinal (lp : EncodedRationalLP)
    (rank : Fin (lp.numVariables + lp.numConstraints * (lp.numVariables + 1))) :
    lp.flatEntry rank = if h : rank.val < lp.numVariables then lp.objective ⟨rank.val, h⟩ else
      let offset := rank.val - lp.numVariables
      let row : Fin lp.numConstraints := ⟨offset / (lp.numVariables + 1), by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm (lp.numVariables + 1) lp.numConstraints]
        have := rank.isLt
        omega⟩
      let col : Fin (lp.numVariables + 1) := ⟨offset % (lp.numVariables + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      lp.rowEntry row col := by
  split
  · rename_i h
    exact flatEntry_objective lp ⟨rank.val, h⟩
  · rename_i h
    let offset := rank.val - lp.numVariables
    have bound : offset < lp.numConstraints * (lp.numVariables + 1) := by
      have := rank.isLt
      omega
    let row : Fin lp.numConstraints := ⟨offset / (lp.numVariables + 1), Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm (lp.numVariables + 1) lp.numConstraints]
      exact bound)⟩
    let col : Fin (lp.numVariables + 1) := ⟨offset % (lp.numVariables + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    change lp.flatEntry rank = lp.rowEntry row col
    have rank_eq : ((finProdFinEquiv (row, col)).natAdd lp.numVariables) = rank := by
      apply Fin.ext
      change lp.numVariables + (offset % (lp.numVariables + 1) +
        (lp.numVariables + 1) * (offset / (lp.numVariables + 1))) = rank.val
      rw [Nat.mod_add_div]
      omega
    rw [← rank_eq]
    exact flatEntry_row lp row col

theorem rowEntry_list (lp : EncodedRationalLP) (row : Fin lp.numConstraints) :
    List.ofFn (lp.rowEntry row) = List.ofFn (lp.coef row) ++ [lp.rhs row] := by
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext c
    simp [rowEntry, c.isLt]
  · simp [rowEntry, List.ofFn_succ]

theorem flatEntry_list (lp : EncodedRationalLP) : List.ofFn lp.flatEntry = lp.entries := by
  rw [List.ofFn_add, EncodedRationalLP.entries]
  congr 1
  · congr 1
    funext c
    exact flatEntry_objective lp c
  · rw [List.ofFn_mul]
    congr 1
    congr 1
    funext r
    rw [← rowEntry_list lp r]
    congr 1
    funext c
    have rank : (⟨r.val * (lp.numVariables + 1) + c.val, by
        calc
          r.val * (lp.numVariables + 1) + c.val < (r.val + 1) * (lp.numVariables + 1) := by
            rw [Nat.succ_mul]
            exact Nat.add_lt_add_left c.isLt _
          _ ≤ lp.numConstraints * (lp.numVariables + 1) := Nat.mul_le_mul_right _ r.isLt⟩ :
        Fin (lp.numConstraints * (lp.numVariables + 1))) = finProdFinEquiv (r, c) := by
      apply Fin.ext
      change _ = c.val + (lp.numVariables + 1) * r.val
      ac_rfl
    rw [rank]
    exact flatEntry_row lp r c

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.EncodedRationalLP
