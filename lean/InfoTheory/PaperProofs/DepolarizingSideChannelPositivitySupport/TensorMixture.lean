import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Tactic.Ring
import Lean

/-! Multilinear tensor expansion over all receiver mixture branches in Theorem 5. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped BigOperators Matrix

variable {A B : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Tensor product of finite matrix maps, indexed by the input and output words.
The definition applies the product map to each input matrix unit. -/
def tensorLinear (channels : Fin n → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) :
    Matrix (Fin n → A) (Fin n → A) ℂ →ₗ[ℂ] Matrix (Fin n → B) (Fin n → B) ℂ where
  toFun X := Matrix.of fun r s =>
    ∑ a : (Fin n → A) × (Fin n → A),
      X a.1 a.2 * ∏ i, channels i (Matrix.single (a.1 i) (a.2 i) 1) (r i) (s i)
  map_add' X Y := by
    ext r s
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' z X := by
    ext r s
    simp [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp]
lemma tensorLinear_apply (channels : Fin n → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ))
    (X : Matrix (Fin n → A) (Fin n → A) ℂ) (r s : Fin n → B) :
    tensorLinear channels X r s = ∑ a : (Fin n → A) × (Fin n → A),
      X a.1 a.2 * ∏ i, channels i (Matrix.single (a.1 i) (a.2 i) 1) (r i) (s i) :=
  rfl

/-- The actual `n`-copy action of a mixture is the mixture of all branch words, including on
entangled input matrices. Choosing two labels gives the `2^n` branches of Theorem 5. -/
theorem tensorLinear_weighted_sum {L : Type*} [Fintype L]
    (channels : L → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) (weight : L → ℂ) :
    tensorLinear (n := n) (fun _ => ∑ j, weight j • channels j) =
      ∑ f : Fin n → L, (∏ i, weight (f i)) • tensorLinear (fun i => channels (f i)) := by
  apply LinearMap.ext
  intro X
  ext r s
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, tensorLinear_apply]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Equality of the branch probabilities and total mass for the two-receiver-channel mixture. -/
theorem binaryTensorBranchMass (n : ℕ) (t : ℝ) :
    let w : Bool → ℝ := fun b => if b then 1 - t else t
    (∏ i : Fin n, w ((fun _ => true) i)) = (1 - t) ^ n ∧
      (∑ f : Fin n → Bool, ∏ i, w (f i)) = 1 := by
  dsimp only
  constructor
  · simp
  · calc
      (∑ f : Fin n → Bool, ∏ i, if f i then 1 - t else t) =
          ∏ _ : Fin n, ∑ b : Bool, if b then 1 - t else t :=
        (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then 1 - t else t)).symm
      _ = 1 := by simp [Fintype.sum_bool]

run_cmd do
  for result in #[``tensorLinear_weighted_sum, ``binaryTensorBranchMass] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
