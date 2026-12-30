import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorKraus

/-! Composition of product channels on the full word-indexed matrix space. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix BigOperators

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {n : ℕ}

private theorem linearMap_apply_expansion (L : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ)
    (X : Matrix B B ℂ) (r s : C) :
    L X r s = ∑ b : B × B, X b.1 b.2 * L (Matrix.single b.1 b.2 1) r s := by
  have hexpand : X = ∑ i : B, ∑ j : B, X i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hexpand]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]

/-- Tensoring the coordinatewise compositions equals composing the two product maps. -/
theorem tensorLinear_comp (D : Fin n → Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ)
    (E : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (tensorLinear D).comp (tensorLinear E) = tensorLinear (fun i => (D i).comp (E i)) := by
  apply LinearMap.ext
  intro X
  ext r s
  let e : (Fin n → B × B) ≃ (Fin n → B) × (Fin n → B) :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun z i => (z.1 i, z.2 i)
      left_inv := fun z => funext fun i => Prod.eta _
      right_inv := fun z => Prod.eta _ }
  simp only [LinearMap.comp_apply, tensorLinear_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hEntry (i : Fin n) :=
    linearMap_apply_expansion (D i) (E i (Matrix.single (a.1 i) (a.2 i) 1)) (r i) (s i)
  simp_rw [hEntry]
  congr 1
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e.symm
  intro b
  simp only [← Finset.prod_mul_distrib]
  rfl

run_cmd do
  let result := ``tensorLinear_comp
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
