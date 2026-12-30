import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.WeightedLift

/-! Dependence on a digit is detected by the squarefree expansion. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset

private theorem eval_zeroed_digit {b : ℕ} (F : Finset (Finset (Fin b)))
    (i : Fin b) (v : Fin b → ZMod 2) :
    xorMonomialSum F (Function.update v i 0) = xorMonomialSum (F.filter (fun S => i ∉ S)) v := by
  classical
  unfold xorMonomialSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : i ∈ S
  · rw [if_neg (not_not_intro hS)]
    exact Finset.prod_eq_zero hS (Function.update_self i 0 v)
  · rw [if_pos hS]
    exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (by rintro rfl; exact hS hj) _ _

/-- A digit appears in the squarefree expansion exactly when setting
that digit to zero can change the template value. -/
theorem active_digit_iff {b : ℕ} (F : Finset (Finset (Fin b))) (i : Fin b) :
    (∃ S ∈ F, i ∈ S) ↔
      ∃ v : Fin b → ZMod 2, xorMonomialSum F (Function.update v i 0) ≠ xorMonomialSum F v := by
  classical
  constructor
  · rintro ⟨S,hS,hi⟩
    by_contra! h
    have he : xorMonomialSum (F.filter (fun S => i ∉ S)) = xorMonomialSum F := by
      funext v
      rw [← eval_zeroed_digit F i v, h v]
    have hm := (xorMonomialSum_injective b he).symm ▸ hS
    exact (Finset.mem_filter.1 hm).2 hi
  · rintro ⟨v,hv⟩
    by_contra! h
    have he : F.filter (fun S => i ∉ S) = F := Finset.filter_true_of_mem (fun S hS => h S hS)
    exact hv ((eval_zeroed_digit F i v).trans (congrArg (fun G => xorMonomialSum G v) he))

/-- Lowering the cost of every other digit to one preserves the degree
budget when isolating an active costly digit. -/
theorem isolated_digit_cost_le {b d : ℕ} {w : Fin b → ℕ} {F : Finset (Finset (Fin b))}
    (hw : ∀ i, 1 ≤ w i) (hF : weightedDegreeAtMost w F d) (i : Fin b) :
    weightedDegreeAtMost (fun j => if j=i then w i else 1) F d := by
  intro S hS
  exact (Finset.sum_le_sum fun j _ => by
    by_cases h : j=i
    · simp [h]
    · simpa [h] using hw j).trans (hF S hS)

open Lean in
run_cmd do
  for name in #[``active_digit_iff, ``isolated_digit_cost_le] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
