import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ChoiPerturbation
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Environment isometries for two Kraus representations of the same channel. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix BigOperators ComplexOrder MatrixOrder

variable {A B I J : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I] [Fintype J]

/-- Complementary output in the environment basis corresponding to a Kraus family. -/
def krausComplement (K : I → Matrix B A ℂ) (X : Matrix A A ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => (K i * X * (K j)ᴴ).trace

/-- Matrix of vectorized Kraus operators, using the input-output ordering of the Choi matrix. -/
def krausColumns (K : I → Matrix B A ℂ) : Matrix (A × B) I ℂ :=
  Matrix.of fun u i => K i u.2 u.1

omit [Fintype B] [DecidableEq B] in
private lemma krausColumns_gram_apply (K : I → Matrix B A ℂ) (u v : A × B) :
    (krausColumns K * (krausColumns K)ᴴ) u v =
      krausLinear K (Matrix.single u.1 v.1 1) u.2 v.2 := by
  have hsingle (L : Matrix B A ℂ) :
      (L * Matrix.single u.1 v.1 (1 : ℂ) * Lᴴ) u.2 v.2 =
        L u.2 u.1 * star (L v.2 v.1) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single v.1]
    · simp
    · intro a _ ha
      simp [ha]
    · exact fun h => (h (Finset.mem_univ v.1)).elim
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, krausColumns, Matrix.of_apply,
    krausLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, hsingle]

private lemma krausLinear_eq_of_gram_eq (K : I → Matrix B A ℂ) (L : J → Matrix B A ℂ)
    (h : krausColumns K * (krausColumns K)ᴴ = krausColumns L * (krausColumns L)ᴴ) :
    krausLinear K = krausLinear L := by
  apply LinearMap.ext
  intro X
  have hunit (a b : A) : krausLinear K (Matrix.single a b 1) =
      krausLinear L (Matrix.single a b 1) := by
    ext i j
    simpa only [krausColumns_gram_apply] using
      congrArg (fun M : Matrix (A × B) (A × B) ℂ => M (a, i) (b, j)) h
  have hX : X = ∑ a : A, ∑ b : A, X a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, hunit]

/-- For a positive-definite normalized Choi matrix, its positive square root supplies a
Kraus representation with an invertible vectorized column matrix. -/
theorem exists_krausColumns_isUnit [Nonempty A] (K : I → Matrix B A ℂ)
    (hCho : (normalizedChoi (krausLinear K)).PosDef) :
    ∃ L : A × B → Matrix B A ℂ,
      krausLinear K = krausLinear L ∧ IsUnit (krausColumns L) := by
  let D := krausColumns K
  let G := D * Dᴴ
  have hdim : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hNorm : normalizedChoi (krausLinear K) = (Fintype.card A : ℝ)⁻¹ • G := by
    ext u v
    change (Fintype.card A : ℝ)⁻¹ • krausLinear K (Matrix.single u.1 v.1 1) u.2 v.2 =
      (Fintype.card A : ℝ)⁻¹ • G u v
    rw [show G u v = (D * Dᴴ) u v by rfl, show D = krausColumns K by rfl,
      krausColumns_gram_apply]
  have hPos : G.PosDef := by
    rw [hNorm] at hCho
    simpa [smul_smul, mul_inv_cancel₀ hdim.ne'] using hCho.smul hdim
  let C := CFC.sqrt G
  let L : A × B → Matrix B A ℂ := fun k => Matrix.of fun b a => C (a, b) k
  have hL : krausColumns L = C := by ext ⟨a, b⟩ k; rfl
  refine ⟨L, krausLinear_eq_of_gram_eq K L ?_, ?_⟩
  · have hHerm : C.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
    rw [hL, hHerm.eq]
    exact (CFC.sqrt_mul_sqrt_self G hPos.posSemidef.nonneg).symm
  · rw [hL]
    exact (CFC.isUnit_sqrt_iff G hPos.posSemidef.nonneg).2 hPos.isUnit

omit [DecidableEq A] [DecidableEq B] [Fintype J] in
private lemma krausComplement_mix
    (K : I → Matrix B A ℂ) (V : Matrix J I ℂ) (X : Matrix A A ℂ) :
    krausComplement (fun j => ∑ i, V j i • K i) X =
      V * krausComplement K X * Vᴴ := by
  ext j k
  change ((∑ i, V j i • K i) * X * (∑ l, V k l • K l)ᴴ).trace = _
  calc
    _ = ∑ i, ∑ l, V j i * (K i * X * (K l)ᴴ).trace * star (V k l) := by
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
      ring
    _ = _ := by
      simp only [Matrix.mul_apply, krausComplement, Matrix.of_apply, Matrix.conjTranspose_apply,
        Finset.sum_mul]
      exact Finset.sum_comm

/-- If one Kraus representation has an invertible vectorized column matrix, every other
Kraus representation of that channel carries its environment as an isometric embedding. -/
theorem krausComplement_isometric_embedding
    (K : I → Matrix B A ℂ) (L : A × B → Matrix B A ℂ)
    (hSame : krausLinear K = krausLinear L) (hInvertible : IsUnit (krausColumns L)) :
    ∃ V : Matrix I (A × B) ℂ, Vᴴ * V = 1 ∧
      ∀ X, krausComplement K X = V * krausComplement L X * Vᴴ := by
  let C := krausColumns L
  let D := krausColumns K
  let W : Matrix (A × B) (A × B) ℂ := ↑(hInvertible.unit⁻¹)
  have hWC : W * C = 1 := hInvertible.val_inv_mul
  have hCW : C * W = 1 := hInvertible.mul_val_inv
  have hGram : D * Dᴴ = C * Cᴴ := by
    ext u v
    change (krausColumns K * (krausColumns K)ᴴ) u v =
      (krausColumns L * (krausColumns L)ᴴ) u v
    rw [krausColumns_gram_apply, krausColumns_gram_apply, hSame]
  let U := W * D
  have hU : U * Uᴴ = 1 := by
    calc
      U * Uᴴ = W * (D * Dᴴ) * Wᴴ := by simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (W * C) * (W * C)ᴴ := by simp [hGram, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp [hWC]
  refine ⟨Uᵀ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      hU, Matrix.transpose_one]
  · intro X
    have hCU : C * U = D := by
      rw [show U = W * D by rfl, ← Matrix.mul_assoc, hCW, Matrix.one_mul]
    have hK : K = fun j => ∑ i, Uᵀ j i • L i := by
      funext j
      ext b a
      have hab := congrArg (fun M : Matrix (A × B) I ℂ => M (a, b) j) hCU
      simpa [C, D, Matrix.mul_apply, krausColumns, Matrix.transpose_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using hab.symm
    conv_lhs => rw [hK]
    exact krausComplement_mix L Uᵀ X

run_cmd do
  for result in #[``exists_krausColumns_isUnit, ``krausComplement_isometric_embedding] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
