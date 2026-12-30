import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import Lean.Util.CollectAxioms

/-!
# The extra finite equality in the scope audit of Theorem 5
-/

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-- Equality of the finite logged products would require both capacities to attain their
length-one values. The common asymptotic constant does not supply these equalities. -/
theorem log_capacity_product_eq_log_indep_product_iff {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    Real.log (shannonCapacity G * shannonCapacity Gᶜ) =
        Real.log ((indepNumber G : ℝ) * (indepNumber Gᶜ : ℝ)) ↔
      shannonCapacity G = (indepNumber G : ℝ) ∧ shannonCapacity Gᶜ = (indepNumber Gᶜ : ℝ) := by
  have hPos (H : SimpleGraph V) : 0 < (indepNumber H : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le (one_le_indepNumber H))
  have hOne := le_shannonCapacity G
  have hTwo := le_shannonCapacity Gᶜ
  constructor
  · intro h
    have hEq := congrArg Real.exp h
    rw [Real.exp_log (mul_pos ((hPos G).trans_le hOne) ((hPos Gᶜ).trans_le hTwo)),
      Real.exp_log (mul_pos (hPos G) (hPos Gᶜ))] at hEq
    refine ⟨le_antisymm ?_ hOne, le_antisymm ?_ hTwo⟩
    · by_contra! hgt
      have hStrict := (mul_lt_mul_of_pos_right hgt (hPos Gᶜ)).trans_le
        (mul_le_mul_of_nonneg_left hTwo ((hPos G).trans_le hOne).le)
      exact hStrict.ne hEq.symm
    · by_contra! hgt
      have hStrict := (mul_lt_mul_of_pos_left hgt (hPos G)).trans_le
        (mul_le_mul_of_nonneg_right hOne ((hPos Gᶜ).trans_le hTwo).le)
      exact hStrict.ne hEq.symm
  · rintro ⟨hG, hC⟩
    rw [hG, hC]

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  let decl := ``log_capacity_product_eq_log_indep_product_iff
  let axioms ← collectAxioms decl
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for {decl}: {axioms}"
