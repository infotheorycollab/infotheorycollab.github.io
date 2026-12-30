import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorReplacement
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Core

/-! Mixed identity/replacement branches of the depolarizing tensor channel. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators Kronecker

variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

private lemma prod_constant_when_all {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p]
    (c : ℂ) : (∏ i, if p i then c else 0) = if ∀ i, p i then c ^ Fintype.card I else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [hi]

/-- Keeping the identity coordinates and replacing the other coordinates yields
the kept marginal tensored with the maximally mixed replaced space. -/
theorem tensorLinear_identity_replacement_marginal (mask : Fin n → Bool)
    (X : Matrix (Fin n → A) (Fin n → A) ℂ) :
    let e := Equiv.piEquivPiSubtypeProd (fun i => mask i = true) (fun _ => A)
    let c := ((Fintype.card A : ℂ)⁻¹) ^ Fintype.card {i : Fin n // ¬mask i = true}
    let Φ : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
      fun i => if mask i then LinearMap.id else krausLinear replacementKraus
    (tensorLinear Φ X).submatrix e.symm e.symm =
      partialTraceRight (X.submatrix e.symm e.symm) ⊗ₖ (c • 1) := by
  classical
  let keep : Fin n → Prop := fun i => mask i = true
  let e := Equiv.piEquivPiSubtypeProd keep (fun _ => A)
  let c := ((Fintype.card A : ℂ)⁻¹) ^ Fintype.card {i : Fin n // ¬ keep i}
  let Φ : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
    fun i => if mask i then LinearMap.id else krausLinear replacementKraus
  change (tensorLinear Φ X).submatrix e.symm e.symm =
    partialTraceRight (X.submatrix e.symm e.symm) ⊗ₖ (c • 1)
  ext r s
  rw [Matrix.submatrix_apply, tensorLinear_apply]
  let W := ({i // keep i} → A) × ({i // ¬ keep i} → A)
  let f (u v : W) (i : Fin n) :=
    Φ i (Matrix.single (e.symm u i) (e.symm v i) 1) (e.symm r i) (e.symm s i)
  have hprod (u v : W) :
      (∏ i, f u v i) =
        if u.1 = r.1 ∧ v.1 = s.1 ∧ u.2 = v.2 ∧ r.2 = s.2 then c else 0 := by
    have hKeep : (∀ i : {i // keep i}, u.1 i = r.1 i ∧ v.1 i = s.1 i) ↔
        u.1 = r.1 ∧ v.1 = s.1 := by simp [forall_and, funext_iff]
    have hDrop : (∀ i : {i // ¬keep i}, u.2 i = v.2 i ∧ r.2 i = s.2 i) ↔
        u.2 = v.2 ∧ r.2 = s.2 := by simp [forall_and, funext_iff]
    rw [← Fintype.prod_subtype_mul_prod_subtype keep]
    have hk (i : {i // keep i}) : f u v i =
        if u.1 i = r.1 i ∧ v.1 i = s.1 i then 1 else 0 := by
      have hi : mask i = true := i.2
      simp [f, Φ, e, keep, hi, Equiv.piEquivPiSubtypeProd_symm_apply, Matrix.single_apply]
    have hd (i : {i // ¬keep i}) : f u v i =
        if u.2 i = v.2 i ∧ r.2 i = s.2 i then (Fintype.card A : ℂ)⁻¹ else 0 := by
      have hi : mask i ≠ true := i.2
      simp [f, Φ, e, keep, hi, Equiv.piEquivPiSubtypeProd_symm_apply, replacement_matrixUnit]
    simp_rw [hk, hd, prod_constant_when_all, hKeep, hDrop, one_pow]
    by_cases hk' : u.1 = r.1 ∧ v.1 = s.1 <;> by_cases hd' : u.2 = v.2 ∧ r.2 = s.2 <;>
      simp [hk', hd', c]
  calc
    _ = ∑ uv : W × W, X (e.symm uv.1) (e.symm uv.2) * ∏ i, f uv.1 uv.2 i := by
      exact Fintype.sum_equiv (e.prodCongr e) _ _ fun uv => by simp [f]
    _ = _ := by
      simp only [hprod, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, partialTraceRight,
        Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hrs : r.2 = s.2
      · simp only [hrs, and_true, ↓reduceIte, mul_one, ite_and, mul_ite, mul_zero,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_mul]
        simp only [W, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [hrs, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]

run_cmd do
  let axioms ← Lean.collectAxioms ``tensorLinear_identity_replacement_marginal
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "tensorLinear_identity_replacement_marginal depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
