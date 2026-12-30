import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ComplementIsometry

/-! Coherent Kraus mixtures and their reference blocks in the environment. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix BigOperators ComplexOrder

variable {A B I L : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [Fintype L]

/-- The complementary output of a finite Kraus family is itself a Kraus action,
with one operator for each receiver coordinate. -/
theorem krausComplement_eq_krausLinear (K : I → Matrix B A ℂ) (X : Matrix A A ℂ) :
    krausComplement K X = krausLinear (fun b : B => Matrix.of fun i a => K i b a) X := by
  ext i j
  simp only [krausComplement, Matrix.trace, Matrix.diag, Matrix.of_apply, krausLinear,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- The two outputs have the same trace for every input matrix. -/
theorem krausComplement_trace (K : I → Matrix B A ℂ) (X : Matrix A A ℂ) :
    (krausComplement K X).trace = (krausLinear K X).trace := by
  calc
    _ = ∑ i, (K i * X * (K i)ᴴ).trace := by
      simp only [krausComplement, Matrix.trace, Matrix.diag, Matrix.of_apply]
    _ = _ := by simp only [krausLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum]

/-- Kraus outputs preserve positivity, including for entangled inputs when the
family acts on a full tensor-product input space. -/
theorem krausLinear_posSemidef (K : I → Matrix B A ℂ) {X : Matrix A A ℂ}
    (hX : X.PosSemidef) : (krausLinear K X).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same (K i)

private lemma scale_kraus_cross {c : ℝ} (hc : 0 ≤ c) (K₀ K₁ : Matrix B A ℂ)
    (X : Matrix A A ℂ) :
    ((Real.sqrt c : ℂ) • K₀) * X * (((Real.sqrt c : ℂ) • K₁)ᴴ) =
      (c : ℂ) • (K₀ * X * K₁ᴴ) := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Complex.star_def, Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

/-- The disjoint union of branch Kraus families retains their common input space
and labels the branch coherently in the environment. -/
noncomputable def flaggedKraus (w : L → ℝ) (K : L → I → Matrix B A ℂ) :
    L × I → Matrix B A ℂ :=
  fun z => (Real.sqrt (w z.1) : ℂ) • K z.1 z.2

/-- Tracing out the flag gives the actual weighted receiver mixture. -/
theorem flaggedKraus_receiver (w : L → ℝ) (hw : ∀ j, 0 ≤ w j)
    (K : L → I → Matrix B A ℂ) :
    krausLinear (flaggedKraus w K) = ∑ j, ((w j : ℝ) : ℂ) • krausLinear (K j) := by
  apply LinearMap.ext
  intro X
  simp only [krausLinear, LinearMap.coe_mk, AddHom.coe_mk, flaggedKraus,
    scale_kraus_cross (hw _), Fintype.sum_prod_type, ← Finset.smul_sum, LinearMap.sum_apply,
    LinearMap.smul_apply]

/-- The j-th diagonal flag block carries the complementary output of the j-th
channel with exactly that branch's input-independent weight. -/
theorem flaggedKraus_environment_block (w : L → ℝ) (hw : ∀ j, 0 ≤ w j)
    (K : L → I → Matrix B A ℂ) (X : Matrix A A ℂ) (j : L) :
    (krausComplement (flaggedKraus w K) X).submatrix (fun i => (j, i)) (fun i => (j, i)) =
      ((w j : ℝ) : ℂ) • krausComplement (K j) X := by
  ext i k
  simp only [Matrix.submatrix_apply, krausComplement, Matrix.of_apply, flaggedKraus,
    scale_kraus_cross (hw _), Matrix.trace_smul, Matrix.smul_apply]

run_cmd do
  for result in #[``krausComplement_eq_krausLinear, ``krausComplement_trace,
      ``krausLinear_posSemidef, ``flaggedKraus_receiver, ``flaggedKraus_environment_block] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
