import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPEncoding

/-! # Scalar evaluation of a unit-column Hessian -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinHessianFactors

open scoped BigOperators

def coefficient {d : ℕ} {deg : Fin d → ℕ} (factor : Fin d → ℕ → ℚ)
    (index : (i : Fin d) → Fin (deg i + 1)) : ℚ :=
  ∏ i, factor i (index i).val

def difference {d : ℕ} (r : Fin d) (m : ℕ) (factor : Fin d → ℕ → ℚ) (i : Fin d) (j : ℕ) : ℚ :=
  if i = r then (m + 1 : ℚ) * (factor i (j + 1) - factor i j) else factor i j

private theorem val_transport {a b : ℕ} (equal : a = b) (j : Fin a) : ((equal ▸ j : Fin b)).val = j.val := by
  cases equal
  rfl

theorem diff_coefficient {d m : ℕ} {deg : Fin d → ℕ} (r : Fin d) (hr : deg r = m + 1)
    (factor : Fin d → ℕ → ℚ) :
    bernsteinDiffMap deg r hr (coefficient factor) = coefficient (difference r m factor) := by
  funext index
  let others := ∏ i ∈ Finset.univ.erase r, factor i (index i).val
  have lifted (k : Fin (deg r + 1)) :
      coefficient factor (liftIndex deg r m index k) = factor r k.val * others := by
    rw [coefficient, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    · simp [liftIndex]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [liftIndex, (Finset.mem_erase.mp hi).1, val_transport]
  have updated : coefficient (difference r m factor) index =
      difference r m factor r (index r).val * others := by
    rw [coefficient, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [difference, (Finset.mem_erase.mp hi).1]
  simp only [bernsteinDiffMap, LinearMap.coe_mk, AddHom.coe_mk, lifted, updated, difference,
    Nat.cast_add, Nat.cast_one, val_transport, eq_self, if_true]
  ring

theorem tensor_coefficient {d : ℕ} (deg : Fin d → ℕ) (x : Fin d → ℚ) (factor : Fin d → ℕ → ℚ) :
    bernsteinTensorMap deg x (coefficient factor) =
      ∏ i, ∑ q : Fin (deg i + 1), factor i q.val * bernsteinScalarWeight (deg i) q.val (x i) := by
  rw [Fintype.prod_sum]
  simp [bernsteinTensorMap, coefficient, Finset.prod_mul_distrib]

def unitFactors {d n : ℕ} (column : BernsteinLPColumn d n) (i : Fin d) (j : ℕ) : ℚ :=
  if j = (column i).val then 1 else 0

theorem unit_coefficient {d n : ℕ} (column : BernsteinLPColumn d n) :
    coefficient (deg := fun _ => n) (unitFactors column) = bernsteinUnitColumn column := by
  funext index
  by_cases same : index = column
  · subst index
    simp [coefficient, unitFactors, bernsteinUnitColumn]
  · have different : ∃ i, (index i).val ≠ (column i).val := by
      by_contra! h
      exact same (funext fun i => Fin.ext (h i))
    obtain ⟨i, hi⟩ := different
    simp only [bernsteinUnitColumn, ite_eq_right same, coefficient]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [unitFactors, hi])

def secondDegrees {d : ℕ} (n : ℕ) (r s : Fin d) : Fin d → ℕ :=
  Function.update (Function.update (fun _ => n) r (n - 1)) s (if s = r then n - 2 else n - 1)

theorem hessian_unit {d n : ℕ} (hn : 2 ≤ n) (r s : Fin d) (x : Fin d → ℚ)
    (column : BernsteinLPColumn d n) :
    bernsteinHessianMap n hn r s x (bernsteinUnitColumn column) =
      ∏ i, ∑ q : Fin (secondDegrees n r s i + 1),
        difference s (if s = r then n - 2 else n - 1) (difference r (n - 1) (unitFactors column)) i q.val *
          bernsteinScalarWeight (secondDegrees n r s i) q.val (x i) := by
  rw [← unit_coefficient column]
  simp only [bernsteinHessianMap, LinearMap.comp_apply, diff_coefficient, tensor_coefficient]
  rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinHessianFactors
