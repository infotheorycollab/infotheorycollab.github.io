import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.DepolChoiShift
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.KrausFlag
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorKraus

/-! The canonical Pauli Kraus representation and its literal product complement. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix BigOperators ComplexOrder

private theorem depolKraus_eq_weighted_pauli (p : ℝ) (j : Fin 4) :
    depolKraus p j = (Real.sqrt (depolWeight p j) : ℂ) • pauliMat j := by
  fin_cases j <;> rfl

private theorem depolWeight_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (j : Fin 4) :
    0 ≤ depolWeight p j := by
  fin_cases j <;> simp [depolWeight, depolA, depolB] <;> linarith

/-- The chosen Pauli Kraus operators implement the manuscript's receiver. -/
theorem krausLinear_depolKraus {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    krausLinear (depolKraus p) = depolLinear p := by
  apply LinearMap.ext
  intro X
  have hTerm (j : Fin 4) :
      depolKraus p j * X * (depolKraus p j)ᴴ =
        (depolWeight p j : ℂ) • (pauliMat j * X * pauliMat j) := by
    rw [depolKraus_eq_weighted_pauli, Matrix.conjTranspose_smul,
      (pauliMat_isHermitian j).eq]
    simp only [Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (depolWeight_nonneg hp₀ hp₁ j)]
  have hI : pauliI = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliI]
  change (∑ j, depolKraus p j * X * (depolKraus p j)ᴴ) = depolApply p X
  simp only [Fin.sum_univ_four, hTerm, depolWeight, pauliMat, hI, Matrix.one_mul, Matrix.mul_one,
    depolApply, smul_add]
  abel

/-- The receiver is completely positive for every physical Pauli error probability. -/
theorem depolLinear_hasKrausForm {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    HasKrausForm (depolLinear p) := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  refine ⟨fun j => depolKraus p (e j), ?_⟩
  rw [← krausLinear_depolKraus hp₀ hp₁]
  apply LinearMap.ext
  intro X
  change (∑ j, depolKraus p j * X * (depolKraus p j)ᴴ) =
    ∑ j, depolKraus p (e j) * X * (depolKraus p (e j))ᴴ
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

/-- The same Kraus operators implement the displayed Pauli environment. -/
theorem krausComplement_depolKraus {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    krausComplement (depolKraus p) X = depolCompApply p X := by
  ext i j
  change (depolKraus p i * X * (depolKraus p j)ᴴ).trace = _
  rw [depolKraus_eq_weighted_pauli, depolKraus_eq_weighted_pauli, Matrix.conjTranspose_smul,
    (pauliMat_isHermitian j).eq]
  simp only [depolCompApply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    Real.sqrt_mul (depolWeight_nonneg hp₀ hp₁ i), Complex.ofReal_mul]
  ring

/-- The physical n-use Kraus family acts on the full n-qubit matrix space. -/
theorem krausLinear_depol_product {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    krausLinear (tensorKraus (n := n) (fun _ => depolKraus p)) =
      tensorLinear (fun _ => depolLinear p) := by
  rw [← tensorLinear_eq_tensorKraus]
  simp only [krausLinear_depolKraus hp₀ hp₁]

/-- The complement of the physical n-use dilation is the product of the
displayed single-use complements, on arbitrary n-qubit inputs. -/
theorem krausComplement_depol_product {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    krausComplement (tensorKraus (fun _ => depolKraus p)) X =
      tensorLinear (fun _ => krausLinear (fun b : Fin 2 =>
        Matrix.of fun j a => depolKraus p j b a)) X ∧
      ∀ Y, krausLinear (fun b : Fin 2 => Matrix.of fun j a => depolKraus p j b a) Y =
        depolCompApply p Y := by
  constructor
  · rw [krausComplement_eq_krausLinear, tensorLinear_eq_tensorKraus] <;> rfl
  · intro Y
    rw [← krausComplement_eq_krausLinear]
    exact krausComplement_depolKraus hp₀ hp₁ Y

run_cmd do
  for result in #[``krausLinear_depolKraus, ``depolLinear_hasKrausForm, ``krausComplement_depolKraus,
      ``krausLinear_depol_product, ``krausComplement_depol_product] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
