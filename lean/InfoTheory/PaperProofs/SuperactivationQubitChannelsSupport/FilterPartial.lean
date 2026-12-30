import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterMargin

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

variable {I : Type} [Fintype I] [DecidableEq I]

def sandwich (A : Op I) (X : Op I) := A * X * Aᴴ

lemma sandwich_mul (A B X : Op I) :
    sandwich (A*B) X = sandwich A (sandwich B X) := by
  simp only [sandwich,conjTranspose_mul,Matrix.mul_assoc]

lemma sandwich_unit (X : Op I) : sandwich 1 X = X := by simp [sandwich]

def loc (A V : Single) := sandwich (A ⊗ₖ V)

lemma loc_mul (A V B W : Single) (X : Joint) :
    loc A V (loc B W X) = loc (A*B) (V*W) X := by
  rw [loc,loc,loc,Matrix.mul_kronecker_mul,sandwich_mul]

lemma loc_unit (X : Joint) : loc 1 1 X = X := by
  rw [loc,one_kronecker_one,sandwich_unit]

lemma trace_sandwich {A : Op I} (ha : Aᴴ*A = 1) (X : Op I) :
    (sandwich A X).trace = X.trace := by
  rw [sandwich,trace_mul_cycle,ha,Matrix.one_mul]

lemma trR_left (A : Op I) (X : Op (I × Qb)) :
    trR ((A ⊗ₖ (1:Single))*X) = A * trR X := by
  ext i j
  rw [Matrix.mul_apply]
  simp [trR, Matrix.mul_apply, Fintype.sum_prod_type,Matrix.one_apply,mul_add,Finset.sum_add_distrib]

lemma trR_right (A : Op I) (X : Op (I × Qb)) :
    trR (X*(A ⊗ₖ (1:Single))) = trR X * A := by
  ext i j
  rw [Matrix.mul_apply]
  simp [trR, Matrix.mul_apply, Fintype.sum_prod_type,Matrix.one_apply,add_mul,Finset.sum_add_distrib]

def sl (X : Op (I × Qb)) (i j : I) : Single :=
  X.submatrix (Prod.mk i) (Prod.mk j)

lemma trR_inner {V : Single} (hv : Vᴴ * V = 1) (X : Op (I × Qb)) :
    trR (sandwich ((1:Op I) ⊗ₖ V) X) = trR X := by
  ext i j
  have hs : sl (sandwich ((1:Op I) ⊗ₖ V) X) i j = sandwich V (sl X i j) := by
    ext b c
    simp [sl,sandwich,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
      conjTranspose_kronecker]
  change (sl (sandwich ((1:Op I) ⊗ₖ V) X) i j).trace = (sl X i j).trace
  rw [hs,trace_sandwich hv]

lemma trR_local (A : Op I) {V : Single} (hv : Vᴴ * V = 1) (X : Op (I × Qb)) :
    trR (sandwich (A ⊗ₖ V) X) = sandwich A (trR X) := by
  have ha : A ⊗ₖ V = (A ⊗ₖ (1:Single)) * ((1:Op I) ⊗ₖ V) := by
    rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [ha,sandwich_mul]
  rw [sandwich,conjTranspose_kronecker A,conjTranspose_one,
    trR_right,trR_left,trR_inner hv,sandwich]

lemma trL_move (A : Single) (Y : Joint) :
    trL (Y * (A ⊗ₖ (1:Single))) = trL ((A ⊗ₖ (1:Single)) * Y) := by
  ext i j
  rw [block_trace,trace_mul_comm]
  simp [block,trL,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

lemma trL_filter (A : Single) (X : Joint) :
    trL (loc A 1 X) = trL (((Aᴴ*A) ⊗ₖ (1:Single))*X) := by
  rw [loc,sandwich,conjTranspose_kronecker,conjTranspose_one,trL_move,← Matrix.mul_assoc,
    ← mul_kronecker_mul,Matrix.one_mul]

lemma loc_trace (A : Single) {V : Single} (hv : Vᴴ*V=1) (X : Joint) :
    (loc A V X).trace = ((Aᴴ*A)*trR X).trace := by
  have he : (trR (loc A V X)).trace = (loc A V X).trace := by
    simp only [Matrix.trace,Matrix.diag,trR,Matrix.of_apply,Fintype.sum_prod_type]
  rw [← he,loc,trR_local A hv,sandwich,trace_mul_cycle]

open Lean in
run_cmd do
  for n in #[``loc_mul, ``trR_left, ``trR_right, ``trR_inner, ``trR_local, ``trL_move, ``trL_filter, ``loc_trace] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
