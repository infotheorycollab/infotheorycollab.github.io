import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.Canonical
import Mathlib.Algebra.CharP.Two

/-! The generator-column identities for translations and upper transvections. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Translation of one codeword coordinate bit, indexed in MSB-first order. -/
def translatePolarBit {m : ℕ} (i : Fin m) (x : Word m) : Word m :=
  Function.update x i (!x i)

/-- Add the later coordinate to the earlier coordinate over the binary field. -/
def transvectPolarBit {m : ℕ} (i j : Fin m) (x : Word m) : Word m :=
  if x j then translatePolarBit i x else x

private def polarBitEntry (x v : Bool) : ZMod 2 := if x ≤ v then 1 else 0

private theorem upper_eq_prod {m : ℕ} (x v : Word m) :
    upper m x v = ∏ k, polarBitEntry (x k) (v k) := by
  classical
  rw [upper_entry]
  simp only [polarBitEntry, Fintype.prod_boole]
  rfl

private theorem upper_factor_at {m : ℕ} (x v : Word m) (i : Fin m) :
    upper m x v = (∏ k ∈ Finset.univ.erase i, polarBitEntry (x k) (v k)) *
      polarBitEntry (x i) (v i) := by
  rw [upper_eq_prod]
  exact (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

/-- In the monomial basis, translating a bit adds the column with that
factor removed, unless the factor was absent already. -/
theorem upper_translatePolarBit {m : ℕ} (x v : Word m) (i : Fin m) :
    upper m (translatePolarBit i x) v =
      if v i then upper m x v else upper m x v + upper m x (Function.update v i true) := by
  let q := ∏ k ∈ Finset.univ.erase i, polarBitEntry (x k) (v k)
  have hx : (∏ k ∈ Finset.univ.erase i, polarBitEntry (translatePolarBit i x k) (v k)) = q := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [translatePolarBit, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hv : (∏ k ∈ Finset.univ.erase i, polarBitEntry (x k) (Function.update v i true k)) = q := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [upper_factor_at _ _ i, hx]
  simp only [upper_factor_at x v i, upper_factor_at x (Function.update v i true) i, hv]
  have hbool : ¬ (true ≤ false) := by decide
  cases hi : x i <;> cases hk : v i <;>
    simp [q, translatePolarBit, hi, polarBitEntry, hbool, CharTwo.add_self_eq_zero]

private theorem upper_zero_at_one_zero {m : ℕ} (x v : Word m) (i : Fin m)
    (hx : x i = true) (hv : v i = false) : upper m x v = 0 := by
  have hbool : ¬ (true ≤ false) := by decide
  rw [upper_factor_at x v i]
  simp [polarBitEntry, hx, hv, hbool]

private theorem upper_clear_at_zero {m : ℕ} (x v : Word m) (i : Fin m)
    (hx : x i = false) : upper m x (Function.update v i false) = upper m x v := by
  have hq : (∏ k ∈ Finset.univ.erase i, polarBitEntry (x k) (Function.update v i false k)) =
      (∏ k ∈ Finset.univ.erase i, polarBitEntry (x k) (v k)) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [upper_factor_at x _ i, upper_factor_at x v i, hq]
  simp [polarBitEntry, hx]

/-- A transvection adds only the deleted-factor and right-shifted-factor
columns, precisely in the case where the factor can move right. -/
theorem upper_transvectPolarBit {m : ℕ} (x v : Word m) (i j : Fin m) (hij : i ≠ j) :
    upper m (transvectPolarBit i j x) v =
      if v i = false ∧ v j = true then
        upper m x v + upper m x (Function.update v i true) +
          upper m x (Function.update (Function.update v i true) j false)
      else upper m x v := by
  by_cases hi : v i = false
  · by_cases hj : v j = true
    · rw [ite_eq_left ⟨hi, hj⟩]
      cases hx : x j
      · have htx : transvectPolarBit i j x = x := by simp [transvectPolarBit, hx]
        rw [htx, upper_clear_at_zero _ _ _ hx]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · have htx : transvectPolarBit i j x = translatePolarBit i x := by simp [transvectPolarBit, hx]
        have hvi : ¬ (v i = true) := by simp [hi]
        rw [htx, upper_translatePolarBit, ite_eq_right hvi,
          upper_zero_at_one_zero x (Function.update (Function.update v i true) j false) j hx
            (by simp), add_zero]
    · rw [ite_eq_right (fun h => hj h.2)]
      cases hx : x j
      · simp [transvectPolarBit, hx]
      · have hj' : v j = false := Bool.eq_false_of_not_eq_true hj
        have hx' : translatePolarBit i x j = true := by
          simpa [translatePolarBit, Function.update_of_ne hij.symm] using hx
        have htx : transvectPolarBit i j x = translatePolarBit i x := by simp [transvectPolarBit, hx]
        rw [htx, upper_zero_at_one_zero _ _ j hx' hj', upper_zero_at_one_zero _ _ j hx hj']
  · have hi' : v i = true := Bool.eq_true_of_not_eq_false hi
    rw [ite_eq_right (fun h => hi h.1)]
    cases hx : x j <;> simp [transvectPolarBit, hx, upper_translatePolarBit, hi']

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
