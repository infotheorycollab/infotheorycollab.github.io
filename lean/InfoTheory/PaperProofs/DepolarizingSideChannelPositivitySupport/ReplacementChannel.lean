import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ComplementIsometry
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Explicit Kraus operators for a maximally mixed replacement channel. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- One replacement Kraus operator, indexed by the input and output basis labels. -/
noncomputable def replacementKraus (a : A × B) : Matrix B A ℂ :=
  ((Real.sqrt ((Fintype.card B : ℝ)⁻¹) : ℝ) : ℂ) • Matrix.single a.2 a.1 1

private lemma replacementKraus_cross (X : Matrix A A ℂ) (i j : A × B) (r s : B) :
    (replacementKraus i * X * (replacementKraus j)ᴴ) r s =
      if r = i.2 ∧ s = j.2 then (((Fintype.card B : ℝ)⁻¹ : ℝ) : ℂ) * X i.1 j.1
      else 0 := by
  have hSqrt : ((Real.sqrt ((Fintype.card B : ℝ)⁻¹) : ℝ) : ℂ) *
      ((Real.sqrt ((Fintype.card B : ℝ)⁻¹) : ℝ) : ℂ) =
      (((Fintype.card B : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp only [replacementKraus, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_single, star_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hr : r = i.2 <;> by_cases hs : s = j.2
  · subst r
    subst s
    simp
    simpa only [Real.sqrt_inv, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc] using
      congrArg (fun z : ℂ => z * X i.1 j.1) hSqrt
  · subst r
    simp [hs]
  · subst s
    simp [hr]
  · simp [hr, hs]

/-- The receiver output of the replacement channel is the maximally mixed matrix times
the trace of the input. -/
theorem replacementKraus_receiver (X : Matrix A A ℂ) :
    krausLinear replacementKraus X =
      ((Fintype.card B : ℂ)⁻¹ * X.trace) • (1 : Matrix B B ℂ) := by
  ext r s
  simp only [krausLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    replacementKraus_cross, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  by_cases hrs : r = s
  · subst s
    simp [Matrix.trace, Matrix.diag, Finset.mul_sum, eq_comm]
  · rw [Matrix.one_apply_ne hrs, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have hne : ¬(r = b ∧ s = b) := fun h => hrs (h.1.trans h.2.symm)
    simp [hne]

/-- The environment of a replacement branch receives the exact input tensored with the
maximally mixed state of the replacement-output space. -/
theorem replacementKraus_environment (X : Matrix A A ℂ) :
    krausComplement (replacementKraus (A := A) (B := B)) X =
      X ⊗ₖ ((Fintype.card B : ℂ)⁻¹ • (1 : Matrix B B ℂ)) := by
  ext ⟨a, r⟩ ⟨a', s⟩
  simp only [krausComplement, Matrix.of_apply, Matrix.trace, Matrix.diag, replacementKraus_cross,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hrs : r = s
  · subst s
    simp [eq_comm, mul_comm]
  · simp only [hrs, if_false, mul_zero]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : ¬(u = r ∧ u = s) := fun h => hrs (h.1.symm.trans h.2)
    simp [hne]

/-- Measuring an input-space effect on the replacement environment gives exactly
the corresponding measurement on the original input. -/
theorem replacementKraus_environment_measure [Nonempty B] (X P : Matrix A A ℂ) :
    ((P ⊗ₖ (1 : Matrix B B ℂ)) * krausComplement replacementKraus X).trace =
      (P * X).trace := by
  have hcard : (Fintype.card B : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [replacementKraus_environment, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    inv_mul_cancel₀ hcard, mul_one]

/-- The normalized Choi matrix of the maximally mixed replacement is a scalar
identity on input times output. -/
theorem normalizedChoi_replacementKraus :
    normalizedChoi (krausLinear (replacementKraus (A := A) (B := B))) =
      ((Fintype.card A : ℝ)⁻¹ * (Fintype.card B : ℝ)⁻¹) •
        (1 : Matrix (A × B) (A × B) ℂ) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  change (Fintype.card A : ℝ)⁻¹ •
      krausLinear replacementKraus (Matrix.single i j 1) r s = _
  rw [replacementKraus_receiver]
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, smul_eq_mul]
  by_cases hi : i = j <;> by_cases hr : r = s <;>
    simp [Matrix.trace_single_eq_of_ne, Matrix.trace_single_eq_same, Matrix.one_apply,
      Prod.mk.injEq, hi, hr]

/-- A strictly positive completely positive replacement floor gives a
positive-definite reference Choi matrix. -/
theorem normalizedChoi_posDef_of_replacement_floor [Nonempty A] [Nonempty B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) {β : ℝ} (hβ : 0 < β)
    (hN : HasKrausForm (N - (β : ℂ) • krausLinear replacementKraus)) :
    (normalizedChoi N).PosDef := by
  have hComp := (normalizedChoi_posSemidef_iff _).2 hN
  rw [normalizedChoi_sub_smul] at hComp
  have hFloor : (β • normalizedChoi (krausLinear
      (replacementKraus (A := A) (B := B)))).PosDef := by
    rw [normalizedChoi_replacementKraus, smul_smul]
    have hA : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    have hB : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
    exact Matrix.PosDef.one.smul (by positivity)
  simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add hComp hFloor

run_cmd do
  for result in #[``replacementKraus_receiver, ``replacementKraus_environment,
      ``replacementKraus_environment_measure, ``normalizedChoi_replacementKraus,
      ``normalizedChoi_posDef_of_replacement_floor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
