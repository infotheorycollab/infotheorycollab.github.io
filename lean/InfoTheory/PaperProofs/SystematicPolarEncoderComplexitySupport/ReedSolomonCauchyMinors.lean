import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonCauchyDisplacement
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! Full-rank square minors of the systematic Reed–Solomon Cauchy matrix. -/

open Matrix Polynomial
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A Cauchy form with distinct row and column nodes, disjoint node sets,
and nonzero column weights is invertible. Clear denominators and count roots. -/
theorem scaledCauchy_isUnit {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (x y c : I → F) (hx : Function.Injective x) (hy : Function.Injective y)
    (hd : ∀ i j, x i ≠ y j) (hc : ∀ j, c j ≠ 0) :
    IsUnit (Matrix.of fun i j => c j / (x i - y j)) := by
  classical
  let A : Matrix I I F := Matrix.of fun i j => c j / (x i - y j)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let w := u - v
  have hZero : A *ᵥ w = 0 := by
    change A *ᵥ (u - v) = 0
    rw [Matrix.mulVec_sub, huv, sub_self]
  let P : Polynomial F :=
    ∑ i : I, Polynomial.C (c i * w i) *
      ∏ j ∈ (Finset.univ : Finset I).erase i, (Polynomial.X - Polynomial.C (y j))
  have hEval (z : F) : P.eval z =
      ∑ i : I, (c i * w i) * ∏ j ∈ (Finset.univ : Finset I).erase i, (z - y j) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  have hVan (i : I) : P.eval (x i) = 0 := by
    have hVal := congrFun hZero i
    change (∑ j, c j / (x i - y j) * w j) = 0 at hVal
    rw [hEval]
    calc
      _ = (∑ j, c j / (x i - y j) * w j) * ∏ l : I, (x i - y l) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
        field_simp [sub_ne_zero.mpr (hd i j)] <;> ring
      _ = 0 := by rw [hVal, zero_mul]
  funext j
  have hI : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
  have hDeg : P.natDegree < Fintype.card I := by
    apply (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_).trans_lt
      (Nat.sub_lt hI (by decide : 0 < 1))
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_id, le_refl]
  have hP : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx hVan hDeg
  have hRecover : P.eval (y j) = (c j * w j) * ∏ i ∈ (Finset.univ : Finset I).erase j, (y j - y i) := by
    rw [hEval]
    apply Finset.sum_eq_single j
    · intro i _ hi
      have hp : (∏ l ∈ (Finset.univ : Finset I).erase i, (y j - y l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ j⟩) (sub_self _)
      rw [hp, mul_zero]
    · simp
  rw [hP, Polynomial.eval_zero] at hRecover
  have hProd : (∏ i ∈ (Finset.univ : Finset I).erase j, (y j - y i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hi).1 (hy h).symm)
  have hw : w j = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hRecover.symm).resolve_right hProd)).resolve_left (hc j)
  exact sub_eq_zero.mp hw

/-- Every square submatrix of the actual parity map has nonzero determinant. -/
theorem reedSolomon_cyclic_square_minor_ne_zero {F : Type*} [Field F] {k l : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hChar : ((2 * k : ℕ) : F) ≠ 0)
    (a b : Fin l ↪ Fin k) :
    ((reedSolomonCyclicMap k ξ).submatrix a b).det ≠ 0 := by
  classical
  let ω := ξ ^ 2
  let x (i : Fin l) := ξ * ω ^ (a i).val
  let y (j : Fin l) := ω ^ (b j).val
  let c (j : Fin l) := (-2 : F) * y j / (k : F)
  have hω := reedSolomon_primitive_square hk hξ
  have hξ₀ := hξ.ne_zero (Nat.mul_pos (by decide : 0 < 2) hk).ne'
  have hω₀ := hω.ne_zero hk.ne'
  have hC : (2 : F) * (k : F) ≠ 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hChar
  have hx : Function.Injective x := by
    intro i j he
    apply a.injective
    exact Fin.ext (hω.pow_inj (a i).isLt (a j).isLt (mul_left_cancel₀ hξ₀ he))
  have hy : Function.Injective y := by
    intro i j he
    apply b.injective
    exact Fin.ext (hω.pow_inj (b i).isLt (b j).isLt he)
  have hd (i j : Fin l) : x i ≠ y j :=
    reedSolomon_cyclic_points_disjoint hk hξ hChar (a i) (b j)
  have hc (j : Fin l) : c j ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero_iff.mp hC).1)
      (pow_ne_zero _ hω₀)) (mul_ne_zero_iff.mp hC).2
  have he : (reedSolomonCyclicMap k ξ).submatrix a b =
      Matrix.of (fun i j => c j / (x i - y j)) := by
    ext i j
    change reedSolomonCyclicMap k ξ (a i) (b j) = c j / (x i - y j)
    rw [reedSolomon_cyclic_cauchy_entry hk hξ hChar]
    simp only [c, div_div, x, y, ω]
  rw [he]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (scaledCauchy_isUnit x y c hx hy hd hc))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
