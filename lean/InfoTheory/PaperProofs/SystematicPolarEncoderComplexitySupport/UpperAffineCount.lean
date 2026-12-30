import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-! The number of distinct upper-triangular affine bijections in binary coordinates. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

abbrev UpperAffineEntries (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}

abbrev UpperAffineParameters (m : ℕ) :=
  (UpperAffineEntries m → ZMod 2) × (Fin m → ZMod 2)

/-- The diagonal coefficients are all one, as required for an invertible
upper-triangular matrix over the binary field. -/
def upperAffineEvaluation {m : ℕ} (A : UpperAffineParameters m) (x : Fin m → ZMod 2)
    (i : Fin m) : ZMod 2 :=
  x i + A.2 i + ∑ j, if h : i < j then A.1 ⟨(i, j), h⟩ * x j else 0

theorem upperAffineEvaluation_bijective {m : ℕ} (A : UpperAffineParameters m) :
    Function.Bijective (upperAffineEvaluation A) := by
  classical
  have hinj : Function.Injective (upperAffineEvaluation A) := by
    intro x y h
    funext i
    let descent := measure fun j : Fin m => m - j.val
    refine descent.wf.induction (C := fun j => x j = y j) i ?_
    intro a ih
    have ha := congrFun h a
    unfold upperAffineEvaluation at ha
    have hs : (∑ j, if hj : a < j then A.1 ⟨(a, j), hj⟩ * x j else 0) =
        ∑ j, if hj : a < j then A.1 ⟨(a, j), hj⟩ * y j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : a < j
      · have hd : descent.rel j a := by
          change m - j.val < m - a.val
          have : a.val < j.val := hj
          have := j.isLt
          omega
        simp only [dite_eq_left hj, ih j hd]
      · simp only [dite_eq_right hj]
    rw [hs] at ha
    exact add_right_cancel (add_right_cancel ha)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private theorem upperAffineEvaluation_single {m : ℕ} (A : UpperAffineParameters m)
    (i j : Fin m) (hij : i < j) :
    upperAffineEvaluation A (Pi.single j 1) i = A.2 i + A.1 ⟨(i,j), hij⟩ := by
  unfold upperAffineEvaluation
  simp only [Pi.single_eq_of_ne hij.ne, zero_add]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [hij]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem upperAffine_parameters_injective (m : ℕ) :
    Function.Injective (@upperAffineEvaluation m) := by
  intro A B h
  have hshift (i : Fin m) : A.2 i = B.2 i := by
    simpa [upperAffineEvaluation, apply_dite] using congrFun (congrFun h (fun _ => 0)) i
  apply Prod.ext
  · funext ij
    obtain ⟨⟨i,j⟩, hij⟩ := ij
    have hcol := congrFun (congrFun h (Pi.single j 1)) i
    rw [upperAffineEvaluation_single A i j hij, upperAffineEvaluation_single B i j hij, hshift i] at hcol
    exact add_left_cancel hcol
  · exact funext hshift

/-- The printed group order counts distinct maps, since the coefficients are
recovered by evaluation at zero and the coordinate vectors. -/
theorem upperAffine_card (m : ℕ) :
    Fintype.card (UpperAffineParameters m) = 2 ^ (m * (m + 1) / 2) := by
  classical
  have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin m)))
  have hcoeff : Fintype.card (UpperAffineEntries m) = m.choose 2 := by
    rw [Fintype.card_subtype]
    simpa using h
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, hcoeff, Fintype.card_fin, ← pow_add]
  congr 1
  have hc := Nat.choose_succ_succ' m 1
  simp only [Nat.choose_one_right] at hc
  rw [add_comm, ← hc, Nat.choose_two_right]
  simp [Nat.mul_comm]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
