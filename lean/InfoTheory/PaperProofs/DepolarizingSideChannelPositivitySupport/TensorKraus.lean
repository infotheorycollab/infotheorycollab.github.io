import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ChoiPerturbation
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorMixture
import Mathlib.Algebra.Star.BigOperators

/-! Identification of the tensor branches with finite Kraus maps on the full input space. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped BigOperators Matrix

variable {A B K : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype K]
variable {n : ℕ}

private lemma krausLinear_entries (operators : K → Matrix B A ℂ)
    (X : Matrix A A ℂ) (r s : B) :
    krausLinear operators X r s =
      ∑ a : A × A, X a.1 a.2 * ∑ k, operators k r a.1 * star (operators k s a.2) := by
  simp only [krausLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ k, ∑ j, ∑ i, operators k r i * X i j * star (operators k s j)) =
        ∑ k, ∑ a : A × A, operators k r a.1 * X a.1 a.2 * star (operators k s a.2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ a : A × A, ∑ k, X a.1 a.2 * (operators k r a.1 * star (operators k s a.2)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      ring

private lemma krausLinear_matrix_unit (operators : K → Matrix B A ℂ)
    (i j : A) (r s : B) :
    krausLinear operators (Matrix.single i j (1 : ℂ)) r s =
      ∑ k, operators k r i * star (operators k s j) := by
  rw [krausLinear_entries, Finset.sum_eq_single (i, j)]
  · simp
  · intro a _ ha
    have hne : ¬(i = a.1 ∧ j = a.2) := by
      rintro ⟨hi, hj⟩
      exact ha (Prod.ext hi.symm hj.symm)
    rw [Matrix.single_apply_of_ne (h := hne), zero_mul]
  · exact fun h => (h (Finset.mem_univ (i, j))).elim

/-- A product Kraus operator, acting on the word-indexed tensor powers. -/
def tensorKraus (operators : Fin n → K → Matrix B A ℂ) (label : Fin n → K) :
    Matrix (Fin n → B) (Fin n → A) ℂ :=
  Matrix.of fun r a => ∏ j, operators j (label j) (r j) (a j)

/-- The matrix-unit tensor product agrees with the product Kraus representation. -/
theorem tensorLinear_eq_tensorKraus (operators : Fin n → K → Matrix B A ℂ) :
    tensorLinear (fun i => krausLinear (operators i)) = krausLinear (tensorKraus operators) := by
  apply LinearMap.ext
  intro X
  ext r s
  rw [tensorLinear_apply, krausLinear_entries]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [krausLinear_matrix_unit]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun label _ => ?_
  simp only [tensorKraus, Matrix.of_apply, star_prod, Finset.prod_mul_distrib]

/-- A tensor product of completely positive finite branches has a Kraus form. -/
theorem tensorLinear_hasKrausForm
    (Φ : Fin n → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ))
    (hΦ : ∀ i, HasKrausForm (Φ i)) :
    HasKrausForm (tensorLinear Φ) := by
  choose operators hoperators using hΦ
  have hfun : Φ = fun i => krausLinear (operators i) := funext hoperators
  rw [hfun, tensorLinear_eq_tensorKraus]
  let e : (Fin n → A × B) ≃ (Fin n → A) × (Fin n → B) :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun z i => (z.1 i, z.2 i)
      left_inv := fun z => funext fun i => by
        change ((z i).1, (z i).2) = z i
        exact Prod.eta _
      right_inv := fun z => by cases z; rfl }
  refine ⟨fun z => tensorKraus operators (e.symm z), ?_⟩
  apply LinearMap.ext
  intro X
  change (∑ f, tensorKraus operators f * X * (tensorKraus operators f)ᴴ) =
    ∑ z, tensorKraus operators (e.symm z) * X * (tensorKraus operators (e.symm z))ᴴ
  exact Fintype.sum_equiv e _ _ fun f => by rw [e.symm_apply_apply]

private lemma trace_matrix_unit (i j : A) :
    (Matrix.single i j (1 : ℂ)).trace = (if i = j then 1 else 0) := by
  by_cases hij : i = j
  · subst j
    rw [Matrix.trace, Matrix.diag_single_same]
    simp
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    change Matrix.single i j (1 : ℂ) k k = 0
    apply Matrix.single_apply_of_ne
    rintro ⟨hi, hj⟩
    exact hij (hi.trans hj.symm)

/-- Trace preservation of the tensor product on all input matrices. -/
theorem tensorLinear_trace_preserving
    (Φ : Fin n → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ))
    (hΦ : ∀ i X, (Φ i X).trace = X.trace) (X : Matrix (Fin n → A) (Fin n → A) ℂ) :
    (tensorLinear Φ X).trace = X.trace := by
  have hprod (a a' : Fin n → A) :
      (∏ i, (Φ i (Matrix.single (a i) (a' i) (1 : ℂ))).trace) =
        (if a = a' then 1 else 0) := by
    simp_rw [hΦ, trace_matrix_unit]
    by_cases heq : a = a'
    · subst a'
      simp
    · have he : ∃ i, a i ≠ a' i := by
        by_contra! h
        exact heq (funext h)
      obtain ⟨i, hi⟩ := he
      rw [if_neg heq]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  calc
    (tensorLinear Φ X).trace =
        ∑ a : (Fin n → A) × (Fin n → A),
          X a.1 a.2 * ∏ i, (Φ i (Matrix.single (a.1 i) (a.2 i) (1 : ℂ))).trace := by
      simp only [Matrix.trace, Matrix.diag, tensorLinear_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, Fintype.prod_sum]
    _ = X.trace := by
      simp_rw [hprod]
      rw [Fintype.sum_prod_type, Matrix.trace]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [Matrix.diag]
      · intro b _ hb
        simp [Ne.symm hb]
      · exact fun h => (h (Finset.mem_univ a)).elim

run_cmd do
  for result in #[``tensorLinear_eq_tensorKraus, ``tensorLinear_hasKrausForm,
      ``tensorLinear_trace_preserving] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
