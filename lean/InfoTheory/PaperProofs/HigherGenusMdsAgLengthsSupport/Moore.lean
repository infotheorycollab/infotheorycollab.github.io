module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open Polynomial Matrix

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}

/-- Lemma 7. The assertion holds over any field extension of a finite field.
A row relation would give a linearized polynomial vanishing on a space
with more elements than its degree. -/
theorem moore_det_ne_zero (g : Fin d → K) (hg : LinearIndependent F g) :
    (Matrix.of fun i j : Fin d => g j ^ (Fintype.card F ^ i.val)).det ≠ 0 := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  intro hdet
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hvj (j : Fin d) : ∑ i : Fin d, v i * g j ^ (q ^ i.val) = 0 :=
    congrFun hv0 j
  let p : K[X] := ∑ i : Fin d, C (v i) * X ^ (q ^ i.val)
  let f (u : Fin d → F) := ∑ j, u j • g j
  have hf : Function.Injective f := fun u w h => funext (Fintype.linearIndependent_iffₛ.mp hg u w h)
  have frob (u : Fin d → F) (r : ℕ) : f u ^ (q^r) = ∑ j, u j • g j ^ (q^r) := by
    induction r with
    | zero => simp [f]
    | succ r ih =>
      rw [pow_succ, pow_mul, ih]
      change FiniteField.frobeniusAlgHom F K _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, pow_mul]
      rfl
  have heval (u : Fin d → F) : p.eval (f u) = 0 := by
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, frob,
      Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hvj, smul_zero, Finset.sum_const_zero]
  have hd : p.natDegree < Fintype.card (Fin d → F) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    apply Nat.lt_of_le_pred (by positivity)
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_pred_of_lt (pow_lt_pow_right₀ hq i.isLt))
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf heval hd
  apply hv
  funext i
  have hi := congrArg (fun a : K[X] => a.coeff (q^i.val)) hp
  simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hi
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hji
    have hne : q^j.val ≠ q^i.val := fun h => hji (Fin.ext ((pow_right_strictMono₀ hq).injective h))
    simp [Ne.symm hne])] at hi
  simpa using hi

end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
