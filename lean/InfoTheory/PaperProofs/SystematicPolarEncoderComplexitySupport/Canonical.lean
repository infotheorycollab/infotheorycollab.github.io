import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The lower and upper Boolean transforms and their canonical systematic projections. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- An index of the transform is a bit word in coordinate order. -/
abbrev Word (m : ℕ) := Fin m → Bool

/-- Lower transform, with entry one when the column word lies below the row word. -/
noncomputable def zeta (m : ℕ) : Matrix (Word m) (Word m) (ZMod 2) := by
  classical
  exact fun x y => if y ≤ x then 1 else 0

/-- Upper transform, in the column-vector encoding convention. -/
noncomputable def upper (m : ℕ) : Matrix (Word m) (Word m) (ZMod 2) := (zeta m)ᵀ

theorem zeta_entry {m : ℕ} (x y : Word m) :
    zeta m x y = (if y ≤ x then 1 else 0) := by
  classical
  rfl

theorem upper_entry {m : ℕ} (x y : Word m) :
    upper m x y = (if x ≤ y then 1 else 0) := by
  classical
  rfl

theorem zeta_entry_prod {m : ℕ} (x y : Word m) :
    zeta m x y = ∏ i, (if y i ≤ x i then 1 else 0 : ZMod 2) := by
  classical
  rw [zeta_entry, Fintype.prod_boole]
  rfl

theorem zeta_involutive (m : ℕ) : zeta m * zeta m = 1 := by
  classical
  ext x y
  simp only [Matrix.mul_apply, zeta_entry_prod, ← Finset.prod_mul_distrib]
  have split := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun i : Fin m => fun b => (if b ≤ x i then 1 else 0 : ZMod 2) *
      (if y i ≤ b then 1 else 0))
  rw [Fintype.piFinset_univ] at split
  rw [split]
  have bit (a b : Bool) :
      (∑ c : Bool, (if c ≤ a then 1 else 0 : ZMod 2) * (if b ≤ c then 1 else 0)) =
        if a = b then 1 else 0 := by
    cases a <;> cases b <;> decide
  simp_rw [bit, Fintype.prod_boole, Matrix.one_apply, ← funext_iff]

theorem upper_involutive (m : ℕ) : upper m * upper m = 1 := by
  simpa [upper, Matrix.transpose_mul] using congrArg Matrix.transpose (zeta_involutive m)

theorem zeta_zero_outside {m : ℕ} {p : Word m → Prop}
    (closed : ∀ x y : Word m, y ≤ x → p x → p y) :
    (zeta m).toBlock p (fun j => ¬p j) = 0 := by
  classical
  ext i j
  rw [Matrix.toBlock_apply, Matrix.zero_apply, zeta_entry]
  exact ite_eq_right (fun h => j.property (closed i.val j.val h i.property))

theorem upper_zero_outside {m : ℕ} {p : Word m → Prop}
    (closed : ∀ x y : Word m, x ≤ y → p x → p y) :
    (upper m).toBlock p (fun j => ¬p j) = 0 := by
  classical
  ext i j
  rw [Matrix.toBlock_apply, Matrix.zero_apply, upper_entry]
  exact ite_eq_right (fun h => j.property (closed i.val j.val h i.property))

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (M : Matrix ι ι (ZMod 2)) (p : ι → Prop) [DecidablePred p]

/-- The diagonal projection keeping exactly the selected coordinates. -/
def indicatorDiagonal : Matrix ι ι (ZMod 2) :=
  Matrix.diagonal (fun j => if p j then 1 else 0)

/-- The systematic generator multiplies the selected columns by the inverse of the
square generator submatrix on the information coordinates. -/
noncomputable def systematicGenerator : Matrix ι {j : ι // p j} (ZMod 2) :=
  M.submatrix id Subtype.val * (M.toBlock p p)⁻¹

/-- The systematic parity map is the restriction of the systematic generator to the
complement of the information coordinates. -/
noncomputable def parityMap : Matrix {j : ι // ¬p j} {j : ι // p j} (ZMod 2) :=
  (M.toBlock (fun j => ¬p j) p) * (M.toBlock p p)⁻¹

/-- Read the information coordinates, apply the systematic generator, and ignore
input values on the complementary coordinates. -/
noncomputable def canonicalProjection : Matrix ι ι (ZMod 2) :=
  fun i j => if h : p j then systematicGenerator M p i ⟨j, h⟩ else 0

theorem selectedBlock_involutive (hMM : M * M = 1)
    (hzero : M.toBlock p (fun j => ¬p j) = 0) :
    M.toBlock p p * M.toBlock p p = 1 := by
  have h := Matrix.toBlock_mul_eq_add p p p M M
  rw [hMM, hzero, Matrix.zero_mul, add_zero] at h
  rw [← h]
  ext i j
  simp [Matrix.toBlock_apply, Matrix.one_apply, Subtype.ext_iff]

theorem selectedBlock_isUnit (hMM : M * M = 1)
    (hzero : M.toBlock p (fun j => ¬p j) = 0) :
    IsUnit (M.toBlock p p) :=
  IsUnit.of_mul_eq_one _ (selectedBlock_involutive M p hMM hzero)

theorem parityMap_eq_products (hMM : M * M = 1)
    (hzero : M.toBlock p (fun j => ¬p j) = 0) :
    parityMap M p = M.toBlock (fun j => ¬p j) p * M.toBlock p p ∧
    parityMap M p =
      M.toBlock (fun j => ¬p j) (fun j => ¬p j) * M.toBlock (fun j => ¬p j) p := by
  have hA := selectedBlock_involutive M p hMM hzero
  have hp : parityMap M p = M.toBlock (fun j => ¬p j) p * M.toBlock p p := by
    rw [parityMap, Matrix.inv_eq_right_inv hA]
  refine ⟨hp, ?_⟩
  have h := Matrix.toBlock_mul_eq_add (fun j => ¬p j) p p M M
  rw [hMM] at h
  rw [hp]
  ext i j
  have hij : i.val ≠ j.val := fun e => i.property (e ▸ j.property)
  have hentry := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.toBlock_apply, Matrix.one_apply_ne hij] at hentry
  exact (eq_neg_of_add_eq_zero_left hentry.symm).trans (ZMod.neg_eq_self_mod_two _)

theorem canonicalProjection_eq (hMM : M * M = 1)
    (hzero : M.toBlock p (fun j => ¬p j) = 0) :
    canonicalProjection M p = M * indicatorDiagonal p * M := by
  classical
  have ha := Matrix.inv_eq_right_inv (selectedBlock_involutive M p hMM hzero)
  ext i j
  have hsum : (M * indicatorDiagonal p * M) i j =
      ∑ k : {k : ι // p k}, M i k * M k j := by
    rw [Matrix.mul_apply]
    simp_rw [indicatorDiagonal, Matrix.mul_diagonal, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rw [hsum]
  by_cases hj : p j
  · simp [canonicalProjection, systematicGenerator, hj, ha, Matrix.mul_apply,
      Matrix.toBlock_apply, Matrix.submatrix_apply]
  · simp only [canonicalProjection, dite_eq_right hj]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hk := congrFun (congrFun hzero k) ⟨j, hj⟩
    simp only [Matrix.toBlock_apply, Matrix.zero_apply] at hk
    rw [hk, mul_zero]

end Blocks

theorem lower_parityMap_entry {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (closed : ∀ x y : Word m, y ≤ x → p x → p y)
    (x : {x : Word m // ¬p x}) (y : {y : Word m // p y}) :
    parityMap (zeta m) p x y =
      ((Finset.univ.filter
        (fun v : {v : Word m // p v} => y.val ≤ v.val ∧ v.val ≤ x.val)).card : ZMod 2) := by
  classical
  rw [(parityMap_eq_products (zeta m) p (zeta_involutive m) (zeta_zero_outside closed)).1,
    Matrix.mul_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Matrix.toBlock_apply, zeta_entry, Finset.sum_filter, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h₁ : v.val ≤ x.val <;> by_cases h₂ : y.val ≤ v.val <;> simp [h₁, h₂]

/-- The lower systematic projection of Proposition 1(a). -/
theorem lower_canonicalProjection {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (closed : ∀ x y : Word m, y ≤ x → p x → p y) :
    canonicalProjection (zeta m) p = zeta m * indicatorDiagonal p * zeta m :=
  canonicalProjection_eq _ _ (zeta_involutive m) (zeta_zero_outside closed)

/-- The upper systematic projection of Proposition 1(a). -/
theorem upper_canonicalProjection {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (closed : ∀ x y : Word m, x ≤ y → p x → p y) :
    canonicalProjection (upper m) p = upper m * indicatorDiagonal p * upper m :=
  canonicalProjection_eq _ _ (upper_involutive m) (upper_zero_outside closed)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
