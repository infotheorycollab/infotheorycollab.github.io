import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Model
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def basisMap (f : A → B) : Matrix B A ℂ := Matrix.of fun i j => if f j = i then 1 else 0

lemma basisMap_iso {f : A → B} (h : Function.Injective f) :
    (basisMap f)ᴴ * basisMap f = 1 := by
  ext i j
  simp [basisMap,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite,h.eq_iff,eq_comm]

lemma basisMap_right (f : A → B) (M : Matrix C B ℂ) (x : C) (y : A) :
    (M * basisMap f) x y = M x (f y) := by
  simp [basisMap, Matrix.mul_apply,mul_ite]

lemma trR_left (P : Matrix C A ℂ) (T : Matrix (A × B) (D × B) ℂ) (i : C) (j : D) :
    (∑ k, ((P ⊗ₖ (1 : Op B)) * T) (i,k) (j,k)) =
    ∑ a, P i a * ∑ k, T (a,k) (j,k) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,Finset.mul_sum]
  exact Finset.sum_comm

lemma trR_map (P : Matrix C A ℂ) (ρ : Op (A × B)) :
    trR ((P ⊗ₖ (1 : Op B)) * ρ * (P ⊗ₖ (1 : Op B))ᴴ) = P * trR ρ * Pᴴ := by
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [trR,Matrix.of_apply]
  rw [trR_left]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,Matrix.of_apply,
    apply_ite star,star_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

lemma trR_other (Q : Matrix D B ℂ) (h : Qᴴ * Q = 1) (ρ : Op (A × B)) :
    trR (((1 : Op A) ⊗ₖ Q) * ρ * ((1 : Op A) ⊗ₖ Q)ᴴ) = trR ρ := by
  ext i j
  let T : Op B := Matrix.of fun a b => ρ (i,a) (j,b)
  have hh : (Q * T * Qᴴ).trace = T.trace := by
    rw [trace_mul_cycle,h,Matrix.one_mul]
  simpa only [T,trR,Matrix.of_apply, Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.conjTranspose_apply,kronecker_apply,
    Matrix.one_apply,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,
    apply_ite star,star_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.ite_sum_zero] using hh

lemma trR_iso (P : Matrix C A ℂ) (Q : Matrix D B ℂ) (h : Qᴴ * Q = 1)
    (ρ : Op (A × B)) : trR ((P ⊗ₖ Q) * ρ * (P ⊗ₖ Q)ᴴ) = P * trR ρ * Pᴴ := by
  have he : P ⊗ₖ Q = ((1 : Op C) ⊗ₖ Q) * (P ⊗ₖ (1 : Op B)) := by
    rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [he,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using
    (trR_other Q h ((P ⊗ₖ (1 : Op B)) * ρ * (P ⊗ₖ (1 : Op B))ᴴ)).trans (trR_map P ρ)


open Lean in
run_cmd do
  for n in #[``basisMap, ``basisMap_iso, ``basisMap_right, ``trR_left, ``trR_map, ``trR_other, ``trR_iso] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
