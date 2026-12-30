import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapBlock
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapMean
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealDisk

/-! The gap series and the explicit coordinate formula agree on every
block long enough to contain all the retained symbols. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
variable {n R : ℕ}

def pick (n : ℕ) (k : Fin (n-1) → ℕ) (y : Word R) : Word n :=
  fun i => padded y (i.val + ∑ j : Fin (n-1), if j.val < i.val then k j else 0)

theorem read_pick (k : Fin n → ℕ) (y : Word R) :
    readGaps (Fin.cons 0 k) (List.ofFn y) = pick (n+1) k y := by
  funext i
  rw [read_coord]
  have he (j : Fin n) : j.succ.val ≤ i.val ↔ j.val < i.val := Iff.rfl
  simp only [pick, Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,ite_self,zero_add,he,
    List.getElem?_ofFn,padded]
  split <;> split <;> first | rfl | contradiction

namespace StationaryLaw
variable (X : StationaryLaw)

theorem pick_mean (hn : 0 < n) (k : Fin (n-1) → ℕ) (h : n + ∑ i, k i ≤ R)
    (F : Word n → ℂ) :
    X.selectedMean F k = ∑ y : Word R, (X.prob (List.ofFn y) : ℂ) * F (pick n k y) := by
  cases n with
  | zero => omega
  | succ n =>
    have hh : n+1 + ∑ i : Fin (n+1), Fin.cons 0 k i ≤ R := by
      simpa [Fin.sum_univ_succ] using h
    have hx (x : Word (n+1)) :
        X.selected k x = ∑ y : Word R, if pick (n+1) k y = x then X.prob (List.ofFn y) else 0 := by
      simpa [read_pick, fixed, skip, selected] using X.fixed_block (Fin.cons 0 k) x [] hh
    rw [selectedMean]
    simp only [hx,Complex.ofReal_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp [apply_ite Complex.ofReal,ite_mul]

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``read_pick,``StationaryLaw.pick_mean] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
