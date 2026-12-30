import Mathlib.Tactic

/-!
# The signed SPEX update and its deterministic perturbation bound

Only the ordinary (non-seed) rows belong to the pool array below. A row's
contribution is 0 if another estimated infected item is present and otherwise
+1 or −1 according to its displayed bit. In particular the algorithm has a
specified result even when all rows through the current item are tainted.
-/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped BigOperators

variable {n T : ℕ}

def errors (S E : Finset (Fin n)) : Finset (Fin n) :=
  (S \ E) ∪ (E \ S)

/-- Rows containing i and no other member of the proposed infected set. -/
def clean (pool : Fin T → Finset (Fin n)) (E : Finset (Fin n)) (i : Fin n) : Finset (Fin T) :=
  univ.filter fun j => i ∈ pool j ∧ Disjoint ((pool j).erase i) E

/-- Rows through i containing a distinct item from M. -/
def affected (pool : Fin T → Finset (Fin n)) (M : Finset (Fin n)) (i : Fin n) : Finset (Fin T) :=
  univ.filter fun j => i ∈ pool j ∧ ¬ Disjoint ((pool j).erase i) M

def signedCount (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (E : Finset (Fin n)) (i : Fin n) : ℤ :=
  ∑ j ∈ clean pool E i, if b j then (1 : ℤ) else -1

/-- One simultaneous cleanup step, keeping seed labels fixed. -/
def update (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (active : Finset (Fin n)) (D : ℕ) (c : ℚ) (E : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => if i ∈ active then c*D < (signedCount pool b E i : ℚ) else i ∈ E

theorem signedCount_eq (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (E : Finset (Fin n)) (i : Fin n) :
    signedCount pool b E i =
      2*((clean pool E i).filter fun j => b j).card - ((clean pool E i).card : ℤ) := by
  unfold signedCount
  have h (j : Fin T) : (if b j then (1:ℤ) else -1) = 2*(if b j then 1 else 0)-1 := by
    cases b j <;> norm_num
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp

private theorem local_disjoint {S E B : Finset (Fin n)} (h : Disjoint B (errors S E)) :
    Disjoint B S ↔ Disjoint B E := by
  simp only [disjoint_left, errors, mem_union, mem_sdiff] at h ⊢
  grind

/-- Each row affected by another error can change only between zero and one
fixed sign. The displayed bit is not resampled in successive steps. -/
theorem score_perturbation (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (S E : Finset (Fin n)) (i : Fin n) :
    |signedCount pool b S i - signedCount pool b E i| ≤
      ((affected pool (errors S E) i).card : ℤ) := by
  let v (j : Fin T) := if b j then (1:ℤ) else -1
  let f (U : Finset (Fin n)) (j : Fin T) :=
    if i ∈ pool j ∧ Disjoint ((pool j).erase i) U then v j else 0
  have code (U : Finset (Fin n)) : signedCount pool b U i = ∑ j, f U j := by
    simp only [signedCount, clean, sum_filter, f, v]
  rw [code, code, ← sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hc : ((affected pool (errors S E) i).card : ℤ) =
      ∑ j, if i ∈ pool j ∧ ¬ Disjoint ((pool j).erase i) (errors S E) then (1:ℤ) else 0 := by
    rw [← sum_filter]
    simp [affected]
  rw [hc]
  apply sum_le_sum
  intro j _
  by_cases hi : i ∈ pool j
  · by_cases hd : Disjoint ((pool j).erase i) (errors S E)
    · simp [f, hi, hd, local_disjoint hd]
    · simp only [f, hi, hd, not_false_eq_true, true_and, ite_true]
      unfold v
      split_ifs <;> norm_num
  · simp [f, hi]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``signedCount_eq, ``score_perturbation] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
