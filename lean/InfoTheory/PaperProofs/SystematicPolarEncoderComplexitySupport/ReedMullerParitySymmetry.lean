import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerParityGram
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Symmetry of the self-dual Reed--Muller parity matrix after row complementation. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Bitwise complement reverses the Boolean coordinate order. -/
def wordComplement {m : ℕ} (w : Word m) : Word m := fun i => !w i

@[simp] theorem wordComplement_involutive {m : ℕ} (w : Word m) :
    wordComplement (wordComplement w) = w := by
  funext i
  simp [wordComplement]

def wordComplementEquiv (m : ℕ) : Word m ≃ Word m where
  toFun := wordComplement
  invFun := wordComplement
  left_inv := wordComplement_involutive
  right_inv := wordComplement_involutive

theorem wordComplement_order {m : ℕ} (x y : Word m) :
    wordComplement x ≤ wordComplement y ↔ y ≤ x := by
  have hf : ¬ (true ≤ false) := by decide
  constructor <;> intro h i <;> specialize h i
  all_goals cases hx : x i <;> cases hy : y i <;> simp_all [wordComplement]

/-- A word and its bitwise complement partition the coordinates. -/
theorem wordWeight_complement_add {m : ℕ} (w : Word m) :
    wordWeight (wordComplement w) + wordWeight w = m := by
  unfold wordWeight
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin m, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      cases hi : w i <;> simp [wordComplement, hi]
    _ = m := by simp

abbrev SelfDualRMInfo (r : ℕ) := {w : Word (2 * r + 1) // wordWeight w ≤ r}

def complementaryRow {r : ℕ} (u : SelfDualRMInfo r) :
    {w : Word (2 * r + 1) // ¬ wordWeight w ≤ r} :=
  ⟨wordComplement u.val, by
    have h := wordWeight_complement_add u.val
    have hu := u.property
    omega⟩

/-- The parity matrix with its rows indexed by complementing the information
coordinates, in the self-dual Reed--Muller case. -/
noncomputable def complementedParity (r : ℕ) : Matrix (SelfDualRMInfo r) (SelfDualRMInfo r) (ZMod 2) :=
  fun u v => parityMap (zeta (2 * r + 1)) (fun w => wordWeight w ≤ r) (complementaryRow u) v

/-- Retained monomial columns in the Boolean interval determine each systematic parity entry. -/
theorem reedMullerParity_sum {r m : ℕ} (x : {w : Word m // ¬wordWeight w ≤ r})
    (y : {w : Word m // wordWeight w ≤ r}) :
    parityMap (zeta m) (fun w => wordWeight w ≤ r) x y =
      ∑ w : Word m, if wordWeight w ≤ r ∧ y.val ≤ w ∧ w ≤ x.val then (1 : ZMod 2) else 0 := by
  classical
  rw [lower_parityMap_entry _ (fun _ _ h hy => (wordWeight_mono h).trans hy), Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter]
  have hsum := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Word m)))
    (p := fun w => wordWeight w ≤ r) (fun w => if y.val ≤ w ∧ w ≤ x.val then (1 : ZMod 2) else 0)
  simp only [Finset.subtype_univ, Nat.cast_one] at hsum ⊢
  rw [hsum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : wordWeight w ≤ r <;> simp [hw]

/-- Count the low-weight words in the Boolean interval indexing a parity entry. -/
theorem complementedParity_entry_sum (r : ℕ) (u v : SelfDualRMInfo r) :
    complementedParity r u v =
      ∑ w : Word (2 * r + 1), if wordWeight w ≤ r ∧ v.val ≤ w ∧ w ≤ wordComplement u.val
        then (1 : ZMod 2) else 0 :=
  reedMullerParity_sum (complementaryRow u) v

/-- The complemented parity map of a self-dual Reed--Muller code is symmetric. -/
theorem complementedParity_symmetric (r : ℕ) : (complementedParity r)ᵀ = complementedParity r := by
  classical
  ext u v
  change complementedParity r v u = complementedParity r u v
  let p (w : Word (2 * r + 1)) := wordWeight w ≤ r
  let L (w : Word (2 * r + 1)) : ZMod 2 := if p w ∧ u.val ≤ w ∧ w ≤ wordComplement v.val then 1 else 0
  let H (w : Word (2 * r + 1)) : ZMod 2 := if ¬p w ∧ u.val ≤ w ∧ w ≤ wordComplement v.val then 1 else 0
  have hL : complementedParity r v u = ∑ w, L w := reedMullerParity_sum (complementaryRow v) u
  have hH : complementedParity r u v = ∑ w, H w := by
    change parityMap (zeta (2 * r + 1)) (fun w => wordWeight w ≤ r) (complementaryRow u) v = _
    rw [reedMullerParity_sum]
    rw [← (wordComplementEquiv (2 * r + 1)).sum_comp]
    apply Finset.sum_congr rfl
    intro w _
    change (if p (wordComplement w) ∧ v.val ≤ wordComplement w ∧
      wordComplement w ≤ wordComplement u.val then (1 : ZMod 2) else 0) = H w
    have hp : p (wordComplement w) ↔ ¬ p w := by
      have h := wordWeight_complement_add w
      unfold p
      omega
    have hv : v.val ≤ wordComplement w ↔ w ≤ wordComplement v.val := by
      simpa only [wordComplement_involutive] using wordComplement_order (wordComplement v.val) w
    simp only [hp, hv, wordComplement_order, H, and_left_comm, and_comm, and_assoc]
  rw [hL, hH]
  apply CharTwo.add_eq_zero.mp
  rw [← Finset.sum_add_distrib]
  have huv : wordComplement v.val ≠ u.val := fun h => (complementaryRow v).property
    (by simpa [complementaryRow, h] using u.property)
  have hI := congrFun (congrFun (zeta_involutive (2 * r + 1)) (wordComplement v.val)) u.val
  rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right huv] at hI
  rw [← hI]
  apply Finset.sum_congr rfl
  intro w _
  rw [zeta_entry, zeta_entry]
  by_cases hp : p w <;> by_cases h₁ : u.val ≤ w <;> by_cases h₂ : w ≤ wordComplement v.val <;>
    simp [L, H, hp, h₁, h₂]


def complementaryRowEquiv (r : ℕ) : SelfDualRMInfo r ≃
    {w : Word (2 * r + 1) // ¬wordWeight w ≤ r} where
  toFun := complementaryRow
  invFun x := ⟨wordComplement x.val, by
    have h := wordWeight_complement_add x.val
    have hx := x.property
    omega⟩
  left_inv u := Subtype.ext (wordComplement_involutive u.val)
  right_inv x := Subtype.ext (wordComplement_involutive x.val)

theorem complementedParity_involutive (r : ℕ) :
    complementedParity r * complementedParity r = 1 := by
  classical
  let p (w : Word (2 * r + 1)) := wordWeight w ≤ r
  let P := parityMap (zeta (2 * r + 1)) p
  let e := complementaryRowEquiv r
  calc
    _ = (complementedParity r)ᵀ * complementedParity r := by rw [complementedParity_symmetric]
    _ = 1 := by
      change (P.submatrix e id)ᵀ * P.submatrix e id = 1
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
      change Pᵀ * P = 1
      exact rm_parity_gram_eq_one (Nat.lt_succ_self (2 * r))

theorem complementedParity_full_rank (r : ℕ) :
    (complementedParity r).rank = Fintype.card (SelfDualRMInfo r) := by
  classical
  let Q := complementedParity r
  have hQ : Q * Q = 1 := complementedParity_involutive r
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 (IsUnit.of_mul_eq_one Q hQ)
  have h := Matrix.rank_mul_eq_right_of_isUnit_det Q Q hu
  rw [hQ, Matrix.rank_one] at h
  exact h.symm

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
