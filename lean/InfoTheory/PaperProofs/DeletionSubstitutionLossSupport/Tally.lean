import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Smoothing
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
variable {m n : ℕ}
noncomputable section

def tally (x : Word n) (j : ℕ) := ∑ i ∈ Finset.range j, if bit x i then (1:ℝ) else 0

theorem tally_add (x : Word n) (j L : ℕ) :
    tally x (j+L) - tally x j = ∑ i ∈ Finset.range L, if bit x (j+i) then (1:ℝ) else 0 := by
  rw [tally,tally,Finset.sum_range_add,add_sub_cancel_left]

theorem gap_sum (x y : Word n) :
    (∑ i ∈ Finset.range n, gap (bit x i) (bit y i)) = hammingDistVec x y := by
  rw [← Fin.sum_univ_eq_sum_range,hammingDistVec,Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp [gap,bit,ite_not]

theorem gap_shift (x y : Word n) (N i : ℕ) :
    ∑ j ∈ Finset.range N, gap (bit x (j+i)) (bit y (j+i)) ≤ hammingDistVec x y := by
  let f j := gap (bit x j) (bit y j)
  have he : ∑ j ∈ Finset.range (n+(i+N)), f j = hammingDistVec x y := by
    rw [Finset.sum_range_add,← gap_sum]
    have hz : (∑ j ∈ Finset.range (i+N), f (n+j)) = 0 := by simp [f,bit,gap]
    rw [hz,add_zero]
  have hm : (∑ j ∈ Finset.range (i+N), f j) ≤ hammingDistVec x y :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : i+N ≤ n+(i+N)))
      (fun j _ _ => (gap_bound _ _).1)).trans_eq he
  rw [Finset.sum_range_add] at hm
  simp_rw [Nat.add_comm _ i]
  exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => (gap_bound _ _).1)) hm

def increments (x : Word n) (L j : ℕ) := tally x (j+L) - tally x j

theorem increments_bound (x y : Word n) (L N : ℕ) :
    ∑ j ∈ Finset.range N, |increments x L j - increments y L j| ≤
      (L:ℝ)*hammingDistVec x y := by
  have he (j) : |increments x L j - increments y L j| ≤
      ∑ i ∈ Finset.range L, gap (bit x (j+i)) (bit y (j+i)) := by
    rw [increments,increments,tally_add,tally_add,← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i _
    cases hx : bit x (j+i) <;> cases hy : bit y (j+i) <;> norm_num [gap]
  refine le_trans (Finset.sum_le_sum (fun j _ => he j)) ?_
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.range L) (fun i _ => gap_shift x y N i)

end

run_cmd do
  for result in #[``tally_add, ``gap_sum, ``gap_shift, ``increments_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
