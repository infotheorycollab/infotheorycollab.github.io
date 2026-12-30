import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Short returns through one state already generate the directed
cycle-cost subgroup. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Every directed cycle cost belongs to any additive subgroup containing
the root loop and the two- and three-edge first returns through the root.
Repeated interior states in a three-edge walk are allowed. -/
theorem cycleCostGroup_le_of_short_returns {s : ℕ} (M : PosMarkov s) (r : Fin s)
    (H : AddSubgroup ℝ) (hOne : M.cost r r ∈ H)
    (hTwo : ∀ i ≠ r, M.cost r i + M.cost i r ∈ H)
    (hThree : ∀ i ≠ r, ∀ j ≠ r, M.cost r i + M.cost i j + M.cost j r ∈ H) :
    M.cycleCostGroup ≤ H := by
  let p (i : Fin s) := if i = r then (0 : ℝ) else M.cost r i
  have hEdge (i j : Fin s) : M.cost i j - p j + p i ∈ H := by
    by_cases hi : i = r
    · subst i
      by_cases hj : j = r
      · subst j
        simpa [p] using hOne
      · simp [p, hj]
    · by_cases hj : j = r
      · subst j
        simpa [p, hi, add_comm] using hTwo i hi
      · have hSub := H.sub_mem (hThree i hi j hj) (hTwo j hj)
        convert hSub using 1
        simp only [p, hi, hj, ite_false]
        ring
  apply (AddSubgroup.closure_le H).mpr
  rintro c ⟨m, hm, v, rfl⟩
  have hRot (k : Fin m) :
      finRotate m k = ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ := by
    cases m with
    | zero => exact k.elim0
    | succ m =>
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add_one]
      by_cases hk : k = Fin.last m
      · subst k
        simp
      · rw [ite_eq_right hk]
        change k.val + 1 = (k.val + 1) % (m + 1)
        have hne : k.val ≠ m := fun h => hk (Fin.ext h)
        have hlt := k.isLt
        exact (Nat.mod_eq_of_lt (by omega)).symm
  simp_rw [← hRot]
  have hSum : (∑ k : Fin m, (M.cost (v k) (v (finRotate m k)) -
      p (v (finRotate m k)) + p (v k))) ∈ H :=
    H.sum_mem fun k _ => hEdge (v k) (v (finRotate m k))
  have hCancel : ∑ k : Fin m, (M.cost (v k) (v (finRotate m k)) -
      p (v (finRotate m k)) + p (v k)) = ∑ k : Fin m, M.cost (v k) (v (finRotate m k)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp (finRotate m) (fun k => p (v k)), sub_add_cancel]
  rwa [hCancel] at hSum

end InfoTheory.PaperProofs.MarkovLz78Oscillations
