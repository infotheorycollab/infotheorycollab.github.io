import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.FactorizationSDPBase
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Compactness.Compact

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise

namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

section FactorizationSDP

local instance instFirstCountableMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] :
    FirstCountableTopology (Matrix ι κ ℂ) :=
  inferInstanceAs (FirstCountableTopology (ι → κ → ℂ))

lemma isHermitian_quad_im {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x : ι → ℂ) : (star x ⬝ᵥ A.mulVec x).im = 0 := by
  have h : star (star x ⬝ᵥ A.mulVec x) = star x ⬝ᵥ A.mulVec x := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji := congr_fun (congr_fun hA.eq i) j
    simp only [Matrix.conjTranspose_apply] at hji
    rw [hji]; ring
  exact Complex.conj_eq_iff_im.mp h

lemma unitary_diag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (d1 d2 : ι → ℂ) :
    ((U : Matrix ι ι ℂ) * Matrix.diagonal d1 * (star (U : Matrix ι ι ℂ))) *
    ((U : Matrix ι ι ℂ) * Matrix.diagonal d2 * (star (U : Matrix ι ι ℂ))) =
    (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => d1 i * d2 i) * (star (U : Matrix ι ι ℂ)) := by
  have hU' : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
  simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ), hU', Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal d1), Matrix.diagonal_mul_diagonal]

noncomputable def posSemidefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : Matrix ι ι ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => (((Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
    (star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ))

lemma posSemidefInvSqrt_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (posSemidefInvSqrt hA).IsHermitian := by
  unfold posSemidefInvSqrt
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hd : Matrix.diagonal (star fun i => (((Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (((Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hd]

lemma posSemidefInvSqrt_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hpos : ∀ i, 0 < hA.isHermitian.eigenvalues i) :
    posSemidefInvSqrt hA * posSemidefSqrt hA = 1 := by
  unfold posSemidefInvSqrt posSemidefSqrt
  have hU' : (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.prop
  have hU : (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.prop
  simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  rw [← Matrix.mul_assoc (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ, hU', Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hdiag1 : Matrix.diagonal (fun i => (((Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
      rw [inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hpos i))), Complex.ofReal_one]
    · simp [h]
  rw [hdiag1, Matrix.one_mul, hU]

lemma posSemidefSqrt_mul_invSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hpos : ∀ i, 0 < hA.isHermitian.eigenvalues i) :
    posSemidefSqrt hA * posSemidefInvSqrt hA = 1 := by
  have h := congr_arg Matrix.conjTranspose (posSemidefInvSqrt_mul_sqrt hA hpos)
  rw [Matrix.conjTranspose_mul, (posSemidefSqrt_isHermitian hA).eq,
    (posSemidefInvSqrt_isHermitian hA).eq, Matrix.conjTranspose_one] at h
  exact h

lemma traceNorm_eq_of_conjTranspose_mul_eq {ι₁ ι₂ κ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    (M₁ : Matrix ι₁ κ ℂ) (M₂ : Matrix ι₂ κ ℂ) (hEq : M₁ᴴ * M₁ = M₂ᴴ * M₂) :
    traceNorm M₁ = traceNorm M₂ := by
  have h : ∀ (A B : Matrix κ κ ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef), A = B →
      ∑ j, Real.sqrt (hA.isHermitian.eigenvalues j) = ∑ j, Real.sqrt (hB.isHermitian.eigenvalues j) := by
    rintro A _ hA hB rfl; rfl
  exact h (M₁ᴴ * M₁) (M₂ᴴ * M₂) (Matrix.posSemidef_conjTranspose_mul_self M₁)
    (Matrix.posSemidef_conjTranspose_mul_self M₂) hEq

lemma traceNorm_conjTranspose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ) : traceNorm Mᴴ = traceNorm M := by
  apply le_antisymm
  · obtain ⟨W0, _, hW0', htr0⟩ := exists_contraction_trace_eq_traceNorm Mᴴ
    have htr0_re : (W0ᴴ * Mᴴ).trace.re = traceNorm Mᴴ := by
      simpa using congr_arg Complex.re htr0
    rw [← htr0_re]
    have h1 : (W0ᴴ * Mᴴ).trace.re = ((W0ᴴ)ᴴ * M).trace.re := by
      have h := congr_arg Complex.re (Matrix.trace_conjTranspose (W0ᴴ * Mᴴ))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm] at h
      simpa [Complex.star_def, Matrix.conjTranspose_conjTranspose] using h.symm
    rw [h1]
    exact trace_mul_le_traceNorm_of_contraction (by simpa [Matrix.conjTranspose_conjTranspose] using hW0')
  · obtain ⟨W0, _, hW0', htr0⟩ := exists_contraction_trace_eq_traceNorm M
    have htr0_re : (W0ᴴ * M).trace.re = traceNorm M := by
      simpa using congr_arg Complex.re htr0
    rw [← htr0_re]
    have h1 : (W0ᴴ * M).trace.re = ((W0ᴴ)ᴴ * Mᴴ).trace.re := by
      have h := congr_arg Complex.re (Matrix.trace_conjTranspose (W0ᴴ * M))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.trace_mul_comm] at h
      simpa [Complex.star_def, Matrix.conjTranspose_conjTranspose] using h.symm
    rw [h1]
    exact trace_mul_le_traceNorm_of_contraction (by simpa [Matrix.conjTranspose_conjTranspose] using hW0')

lemma fromBlocks_mulVec_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ) (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ)
    (x : ι₁ → ℂ) (y : ι₂ → ℂ) :
    (Matrix.fromBlocks A B C D).mulVec (Sum.elim x y) =
      Sum.elim (A.mulVec x + B.mulVec y) (C.mulVec x + D.mulVec y) := by
  rw [Matrix.fromBlocks_mulVec]; ext p; cases p <;> simp

lemma fromBlocks_conj_diag {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D1 : Matrix ι₁ ι₁ ℂ) (D2 : Matrix ι₂ ι₂ ℂ)
    (A : Matrix ι₁ ι₁ ℂ) (M : Matrix ι₁ ι₂ ℂ) (N : Matrix ι₂ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    Matrix.fromBlocks D1 0 0 D2 * Matrix.fromBlocks A M N B * Matrix.fromBlocks D1 0 0 D2 =
      Matrix.fromBlocks (D1 * A * D1) (D1 * M * D2) (D2 * N * D1) (D2 * B * D2) := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

lemma fromBlocks_posSemidef_conj_diag {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (D1 : Matrix ι₁ ι₁ ℂ) (D2 : Matrix ι₂ ι₂ ℂ)
    (hD1 : D1.IsHermitian) (hD2 : D2.IsHermitian)
    (A : Matrix ι₁ ι₁ ℂ) (M : Matrix ι₁ ι₂ ℂ) (B : Matrix ι₂ ι₂ ℂ)
    (hblk : (Matrix.fromBlocks A M Mᴴ B).PosSemidef) :
    (Matrix.fromBlocks (D1 * A * D1) (D1 * M * D2) (D1 * M * D2)ᴴ (D2 * B * D2)).PosSemidef := by
  let D : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks D1 0 0 D2
  have hconj : Matrix.fromBlocks (D1 * A * D1) (D1 * M * D2) (D1 * M * D2)ᴴ (D2 * B * D2) =
      Dᴴ * Matrix.fromBlocks A M Mᴴ B * D := by
    dsimp only [D]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero,
      hD1.eq, hD2.eq, fromBlocks_conj_diag]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD1.eq, hD2.eq, Matrix.mul_assoc]
  rw [hconj]
  exact posSemidef_conj_mul hblk D

lemma contraction_ketbra_partialTransposeB_ge_neg_one {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {K0 : Matrix α β ℂ} (hK0 : (1 - K0 * K0ᴴ).PosSemidef) :
    (1 + partialTransposeB (ketbra (fun p : α × β => K0 p.1 p.2))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (partialTransposeB (ketbra (fun p : α × β => K0 p.1 p.2))).IsHermitian := by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [partialTransposeB, ketbra, vecOuter, Matrix.conjTranspose_apply, mul_comm]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH.eq], fun x => ?_⟩
  let X : Matrix α β ℂ := Matrix.of fun a b => x (a, b)
  let A : Matrix β β ℂ := Xᴴ * K0
  have hquad : star x ⬝ᵥ (partialTransposeB (ketbra (fun p : α × β => K0 p.1 p.2))).mulVec x =
      ∑ b : β, ∑ b' : β, A b b' * star (A b' b) := by
    simp only [dotProduct, Matrix.mulVec, partialTransposeB, ketbra, vecOuter, Matrix.of_apply,
      Fintype.sum_prod_type, Pi.star_apply, A, X, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul, star_star]
    calc ∑ a, ∑ b, star (x (a, b)) * ∑ a', ∑ b', K0 a b' * star (K0 a' b) * x (a', b')
        = ∑ a, ∑ b, ∑ a', ∑ b', star (x (a, b)) * K0 a b' * (x (a', b') * star (K0 a' b)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => by ring
      _ = ∑ b, ∑ b', ∑ a, ∑ a', star (x (a, b)) * K0 a b' * (x (a', b') * star (K0 a' b)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            trans (∑ a, ∑ b', ∑ a', star (x (a, b)) * K0 a b' * (x (a', b') * star (K0 a' b)))
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
      _ = ∑ b, ∑ b', (∑ a, star (x (a, b)) * K0 a b') * (∑ a', x (a', b') * star (K0 a' b)) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      _ = _ := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
            congr 1; refine Finset.sum_congr rfl fun a' _ => by ring
  have hnormA : frobNormSq A ≤ ∑ p : α × β, ‖x p‖ ^ 2 := by
    have h0 := trace_mul_posSemidef_nonneg (by
      have h := Matrix.posSemidef_conjTranspose_mul_self Xᴴ
      simpa [Matrix.conjTranspose_conjTranspose] using h) hK0
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at h0
    have hA_tr : frobNormSq A = (X * Xᴴ * (K0 * K0ᴴ)).trace.re := by
      rw [frobNormSq_eq_trace_mul_conjTranspose_re]
      dsimp only [A]
      congr 1
      calc (Xᴴ * K0 * (Xᴴ * K0)ᴴ).trace
          = (Xᴴ * (K0 * K0ᴴ * X)).trace := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              simp only [Matrix.mul_assoc]
        _ = (K0 * K0ᴴ * X * Xᴴ).trace := Matrix.trace_mul_comm Xᴴ _
        _ = (X * Xᴴ * (K0 * K0ᴴ)).trace := by
              rw [Matrix.mul_assoc (K0 * K0ᴴ), Matrix.trace_mul_comm (K0 * K0ᴴ)]
    have hX_tr : (X * Xᴴ).trace.re = ∑ p : α × β, ‖x p‖ ^ 2 := by
      rw [← frobNormSq_eq_trace_mul_conjTranspose_re]; simp [frobNormSq, X, Fintype.sum_prod_type]
    linarith
  have hcs : -(frobNormSq A) ≤ (∑ b : β, ∑ b' : β, A b b' * star (A b' b)).re := by
    have habs : |(∑ b : β, ∑ b' : β, A b b' * star (A b' b)).re| ≤ frobNormSq A := by
      calc |(∑ b, ∑ b', A b b' * star (A b' b)).re|
          ≤ ‖∑ b, ∑ b', A b b' * star (A b' b)‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ b, ∑ b', ‖A b b' * star (A b' b)‖ :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ = ∑ p : β × β, ‖A p.1 p.2‖ * ‖A p.2 p.1‖ := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by
              rw [norm_mul, norm_star]
        _ ≤ Real.sqrt (∑ p : β × β, ‖A p.1 p.2‖ ^ 2) *
            Real.sqrt (∑ p : β × β, ‖A p.2 p.1‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = frobNormSq A := by
            have h1 : ∑ p : β × β, ‖A p.1 p.2‖ ^ 2 = frobNormSq A := by
              rw [Fintype.sum_prod_type]; rfl
            have h2 : ∑ p : β × β, ‖A p.2 p.1‖ ^ 2 = frobNormSq A := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
            rw [h1, h2, Real.mul_self_sqrt (frobNormSq_nonneg A)]
    linarith [neg_abs_le (∑ b : β, ∑ b' : β, A b b' * star (A b' b)).re]
  have hxx : star x ⬝ᵥ x = ((∑ p : α × β, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun _ _ => complex_star_mul_self _
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hxx, Complex.le_def]
  exact ⟨by simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, hquad]; linarith,
    by simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, zero_add,
      isHermitian_quad_im hH x]⟩

lemma traceNorm_submatrix {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (A : Matrix ι₂ κ₂ ℂ) :
    traceNorm (A.submatrix e₁ e₂) = traceNorm A := by
  apply le_antisymm
  · obtain ⟨W, hW, _, htr⟩ := exists_contraction_trace_eq_traceNorm (A.submatrix e₁ e₂)
    have htr_re : (Wᴴ * A.submatrix e₁ e₂).trace.re = traceNorm (A.submatrix e₁ e₂) := by
      simpa using congr_arg Complex.re htr
    rw [← htr_re]
    let W' : Matrix ι₂ κ₂ ℂ := W.submatrix e₁.symm e₂.symm
    have hW' : (1 - W'ᴴ * W').PosSemidef := by
      have heq : 1 - W'ᴴ * W' = (1 - Wᴴ * W).submatrix e₂.symm e₂.symm := by
        ext j j'
        simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
          Matrix.mul_apply, Matrix.conjTranspose_apply, W']
        congr 1
        · by_cases h : j = j' <;> simp [h]
        · exact Equiv.sum_comp e₁.symm (fun i => star (W i (e₂.symm j)) * W i (e₂.symm j'))
      rw [heq]; exact hW.submatrix e₂.symm
    have htr' : (Wᴴ * A.submatrix e₁ e₂).trace = (W'ᴴ * A).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, W']
      rw [← Equiv.sum_comp e₂ (fun j => ∑ i : ι₂, star (W (e₁.symm i) (e₂.symm j)) * A i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp e₁ (fun i => star (W (e₁.symm i) (e₂.symm (e₂ j))) * A i (e₂ j))]
      simp
    rw [htr']; exact trace_mul_le_traceNorm_of_contraction hW'
  · obtain ⟨W, hW, _, htr⟩ := exists_contraction_trace_eq_traceNorm A
    have htr_re : (Wᴴ * A).trace.re = traceNorm A := by
      simpa using congr_arg Complex.re htr
    rw [← htr_re]
    let W' : Matrix ι₁ κ₁ ℂ := W.submatrix e₁ e₂
    have hW' : (1 - W'ᴴ * W').PosSemidef := by
      have heq : 1 - W'ᴴ * W' = (1 - Wᴴ * W).submatrix e₂ e₂ := by
        ext j j'
        simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
          Matrix.mul_apply, Matrix.conjTranspose_apply, W']
        congr 1
        · by_cases h : j = j' <;> simp [h]
        · exact Equiv.sum_comp e₁ (fun i => star (W i (e₂ j)) * W i (e₂ j'))
      rw [heq]; exact hW.submatrix e₂
    have htr' : (Wᴴ * A).trace = (W'ᴴ * A.submatrix e₁ e₂).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, W']
      rw [← Equiv.sum_comp e₂ (fun j => ∑ i : ι₂, star (W i j) * A i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp e₁ (fun i => star (W i (e₂ j)) * A i (e₂ j))]
    rw [htr']; exact trace_mul_le_traceNorm_of_contraction hW'

lemma trace_kron_sandwich_comm {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W M : Matrix (α × α) (β × β) ℂ) (iA sA : Matrix α α ℂ) (iB sB : Matrix β β ℂ)
    (hiA : iA * sA = 1) (hiB : sB * iB = 1) :
    (Wᴴ * M).trace =
      ((kron iB (1 : Matrix β β ℂ) * Wᴴ * kron iA (1 : Matrix α α ℂ)) *
        (kron sA (1 : Matrix α α ℂ) * M * kron sB (1 : Matrix β β ℂ))).trace := by
  have hA : kron iA (1 : Matrix α α ℂ) * kron sA (1 : Matrix α α ℂ) = 1 := by
    rw [kron_mul, hiA, Matrix.one_mul, kron_one]
  have hB : kron sB (1 : Matrix β β ℂ) * kron iB (1 : Matrix β β ℂ) = 1 := by
    rw [kron_mul, hiB, Matrix.one_mul, kron_one]
  calc (Wᴴ * M).trace
      = (Wᴴ * ((1 : Matrix (α × α) (α × α) ℂ) * M * (1 : Matrix (β × β) (β × β) ℂ))).trace := by
          rw [Matrix.one_mul, Matrix.mul_one]
    _ = (Wᴴ * ((kron iA (1 : Matrix α α ℂ) * kron sA (1 : Matrix α α ℂ)) * M *
          (kron sB (1 : Matrix β β ℂ) * kron iB (1 : Matrix β β ℂ)))).trace := by
          rw [hA, hB]
    _ = (kron iB (1 : Matrix β β ℂ) * (Wᴴ * (kron iA (1 : Matrix α α ℂ) *
          (kron sA (1 : Matrix α α ℂ) * (M * kron sB (1 : Matrix β β ℂ)))))).trace := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.trace_mul_comm (kron iB (1 : Matrix β β ℂ))]
          simp only [Matrix.mul_assoc]
    _ = ((kron iB (1 : Matrix β β ℂ) * Wᴴ * kron iA (1 : Matrix α α ℂ)) *
          (kron sA (1 : Matrix α α ℂ) * M * kron sB (1 : Matrix β β ℂ))).trace := by
          simp only [Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
/-- **Proposition 1 (Strong duality and primal attainment):**
    `S_sdp(U) = S(U)`, and there exist `(X_A, X_B)` attaining the primal SDP minimum at `t = S(U)`. -/
theorem prop_sdp_strong_duality_and_attainment {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (U : Matrix (α × β) (α × β) ℂ) :
    S_sdp U = S_param U ∧
    ∃ (XA : Matrix (α × α) (α × α) ℂ) (XB : Matrix (β × β) (β × β) ℂ),
      (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).PosSemidef ∧
      ((S_param U : ℂ) • (1 : Matrix α α ℂ) - partialTraceOut XA).PosSemidef ∧
      ((S_param U : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut XB).PosSemidef := by
  -- Define the SDP cone K in E = Matrix α α ℂ × Matrix β β ℂ × Matrix (α × α) (β × β) ℂ
  let E := Matrix α α ℂ × Matrix β β ℂ × Matrix (α × α) (β × β) ℂ
  let K : Set E :=
    { p | p.1.IsHermitian ∧ p.2.1.IsHermitian ∧
      ∃ (XA : Matrix (α × α) (α × α) ℂ) (XB : Matrix (β × β) (β × β) ℂ),
        (Matrix.fromBlocks XA p.2.2 p.2.2ᴴ XB).PosSemidef ∧
        (p.1 - partialTraceOut XA).PosSemidef ∧
        (p.2.1 - partialTraceOut XB).PosSemidef }
  have hK_zero : (0 : E) ∈ K := by
    refine ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero, 0, 0, ?_, ?_, ?_⟩
    · simp only [Prod.snd_zero]
      have : Matrix.fromBlocks (0 : Matrix (α × α) (α × α) ℂ) (0 : Matrix (α × α) (β × β) ℂ)
          (0 : Matrix (α × α) (β × β) ℂ)ᴴ (0 : Matrix (β × β) (β × β) ℂ) = 0 := by
        ext p q; cases p <;> cases q <;> simp [Matrix.fromBlocks]
      rw [this]; exact Matrix.PosSemidef.zero
    · simp only [Prod.fst_zero]
      have : (0 : Matrix α α ℂ) - partialTraceOut 0 = 0 := by
        ext i j; simp [partialTraceOut]
      rw [this]; exact Matrix.PosSemidef.zero
    · simp only [Prod.snd_zero, Prod.fst_zero]
      have : (0 : Matrix β β ℂ) - partialTraceOut 0 = 0 := by
        ext i j; simp [partialTraceOut]
      rw [this]; exact Matrix.PosSemidef.zero
  have hK_smul : ∀ (r : ℝ), 0 ≤ r → ∀ p ∈ K, r • p ∈ K := by
    intro r hr ⟨YA, YB, M⟩ ⟨hYA, hYB, XA, XB, hblk, hA, hB⟩
    refine ⟨?_, ?_, r • XA, r • XB, ?_, ?_, ?_⟩
    · change (r • YA).IsHermitian
      rw [Matrix.IsHermitian, show r • YA = (r : ℂ) • YA from rfl, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hYA.eq]
    · change (r • YB).IsHermitian
      rw [Matrix.IsHermitian, show r • YB = (r : ℂ) • YB from rfl, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hYB.eq]
    · change (Matrix.fromBlocks (r • XA) (r • M) (r • M)ᴴ (r • XB)).PosSemidef
      have heq : Matrix.fromBlocks (r • XA) (r • M) (r • M)ᴴ (r • XB) =
          (r : ℂ) • Matrix.fromBlocks XA M Mᴴ XB := by
        ext p q; cases p <;> cases q <;>
          simp [Matrix.fromBlocks, Matrix.conjTranspose_apply] <;> rfl
      rw [heq]; exact hblk.smul (Complex.zero_le_real.mpr hr)
    · change (r • YA - partialTraceOut (r • XA)).PosSemidef
      have heq : r • YA - partialTraceOut (r • XA) = (r : ℂ) • (YA - partialTraceOut XA) := by
        ext i j; simp [partialTraceOut, Finset.mul_sum, mul_sub]
      rw [heq]; exact hA.smul (Complex.zero_le_real.mpr hr)
    · change (r • YB - partialTraceOut (r • XB)).PosSemidef
      have heq : r • YB - partialTraceOut (r • XB) = (r : ℂ) • (YB - partialTraceOut XB) := by
        ext i j; simp [partialTraceOut, Finset.mul_sum, mul_sub]
      rw [heq]; exact hB.smul (Complex.zero_le_real.mpr hr)
  have hK_add : ∀ p ∈ K, ∀ q ∈ K, p + q ∈ K := by
    rintro ⟨YA1, YB1, M1⟩ ⟨hYA1, hYB1, XA1, XB1, hblk1, hA1, hB1⟩
      ⟨YA2, YB2, M2⟩ ⟨hYA2, hYB2, XA2, XB2, hblk2, hA2, hB2⟩
    refine ⟨hYA1.add hYA2, hYB1.add hYB2, XA1 + XA2, XB1 + XB2, ?_, ?_, ?_⟩
    · change (Matrix.fromBlocks (XA1 + XA2) (M1 + M2) (M1 + M2)ᴴ (XB1 + XB2)).PosSemidef
      have heq : Matrix.fromBlocks (XA1 + XA2) (M1 + M2) (M1 + M2)ᴴ (XB1 + XB2) =
          Matrix.fromBlocks XA1 M1 M1ᴴ XB1 + Matrix.fromBlocks XA2 M2 M2ᴴ XB2 := by
        ext p q; cases p <;> cases q <;> simp [Matrix.fromBlocks]
      rw [heq]; exact hblk1.add hblk2
    · change ((YA1 + YA2) - partialTraceOut (XA1 + XA2)).PosSemidef
      have heq : (YA1 + YA2) - partialTraceOut (XA1 + XA2) =
          (YA1 - partialTraceOut XA1) + (YA2 - partialTraceOut XA2) := by
        ext i j; simp [partialTraceOut, Finset.sum_add_distrib]; ring
      rw [heq]; exact hA1.add hA2
    · change ((YB1 + YB2) - partialTraceOut (XB1 + XB2)).PosSemidef
      have heq : (YB1 + YB2) - partialTraceOut (XB1 + XB2) =
          (YB1 - partialTraceOut XB1) + (YB2 - partialTraceOut XB2) := by
        ext i j; simp [partialTraceOut, Finset.sum_add_distrib]; ring
      rw [heq]; exact hB1.add hB2
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb _
    exact hK_add _ (hK_smul a ha x hx) _ (hK_smul b hb y hy)
  have hK_closed : IsClosed K := by
    haveI : FirstCountableTopology E := by dsimp only [E]; infer_instance
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu_mem hu_tend
    choose XA XB hblk hA hB using fun n => (hu_mem n).2.2
    -- Bound Tr(XA n) ≤ Tr(u n .1) and Tr(XB n) ≤ Tr(u n .2.1)
    have htr_tendA : Filter.Tendsto (fun n => (u n).1.trace.re) Filter.atTop (nhds p.1.trace.re) :=
      (Continuous.tendsto (f := fun X : Matrix α α ℂ => X.trace.re) (by fun_prop) p.1).comp
        (continuous_fst.tendsto p |>.comp hu_tend)
    have htr_tendB : Filter.Tendsto (fun n => (u n).2.1.trace.re) Filter.atTop (nhds p.2.1.trace.re) :=
      (Continuous.tendsto (f := fun X : Matrix β β ℂ => X.trace.re) (by fun_prop) p.2.1).comp
        (continuous_fst.tendsto p.2 |>.comp (continuous_snd.tendsto p |>.comp hu_tend))
    have hbddA := htr_tendA.isBoundedUnder_le
    have hbddB := htr_tendB.isBoundedUnder_le
    rcases hbddA with ⟨RA, hRA⟩
    rcases hbddB with ⟨RB, hRB⟩
    simp only [Filter.eventually_map, Filter.eventually_atTop] at hRA hRB
    rcases hRA with ⟨NA, hNA⟩
    rcases hRB with ⟨NB, hNB⟩
    let N := max NA NB
    let R := max 0 (max RA RB)
    have hXA_bdd : ∀ n ≥ N, ‖XA n‖ ≤ R := by
      intro n hn
      have hXAp := fromBlocks_posSemidef_left (hblk n)
      have htr_le : (XA n).trace.re ≤ (u n).1.trace.re := by
        have h0 := trace_posSemidef_nonneg (hA n)
        have hpt : (partialTraceOut (XA n)).trace = (XA n).trace := by
          simp [Matrix.trace, Matrix.diag, partialTraceOut, Fintype.sum_prod_type]
        rw [Matrix.trace_sub, hpt, Complex.sub_re] at h0; linarith
      have hleR : (XA n).trace.re ≤ R :=
        le_trans htr_le (le_trans (hNA n (le_trans (le_max_left _ _) hn))
          (le_trans (le_max_left _ _) (le_max_right _ _)))
      dsimp only [R]
      rw [Matrix.norm_le_iff (le_max_left _ _)]
      intro i j
      exact le_trans (posSemidef_entry_norm_le_trace hXAp i j) hleR
    have hXB_bdd : ∀ n ≥ N, ‖XB n‖ ≤ R := by
      intro n hn
      have hXBp := fromBlocks_posSemidef_right (hblk n)
      have htr_le : (XB n).trace.re ≤ (u n).2.1.trace.re := by
        have h0 := trace_posSemidef_nonneg (hB n)
        have hpt : (partialTraceOut (XB n)).trace = (XB n).trace := by
          simp [Matrix.trace, Matrix.diag, partialTraceOut, Fintype.sum_prod_type]
        rw [Matrix.trace_sub, hpt, Complex.sub_re] at h0; linarith
      have hleR : (XB n).trace.re ≤ R :=
        le_trans htr_le (le_trans (hNB n (le_trans (le_max_right _ _) hn))
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      dsimp only [R]
      rw [Matrix.norm_le_iff (le_max_left _ _)]
      intro i j
      exact le_trans (posSemidef_entry_norm_le_trace hXBp i j) hleR
    -- Extract convergent subsequence of (XA (n + N), XB (n + N)) in closedBall 0 R
    have hcomp : IsCompact (Metric.closedBall (0 : Matrix (α × α) (α × α) ℂ × Matrix (β × β) (β × β) ℂ) R) :=
      isCompact_closedBall 0 R
    have hmem_ball : ∀ n, (XA (n + N), XB (n + N)) ∈
        Metric.closedBall (0 : Matrix (α × α) (α × α) ℂ × Matrix (β × β) (β × β) ℂ) R := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hXA_bdd (n + N) (Nat.le_add_left N n)) (hXB_bdd (n + N) (Nat.le_add_left N n))
    obtain ⟨⟨XA0, XB0⟩, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem_ball
    have hu_sub : Filter.Tendsto (fun n => u (φ n + N)) Filter.atTop (nhds p) :=
      hu_tend.comp (Filter.tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) N) hφ_mono.tendsto_atTop)
    have hXA_sub : Filter.Tendsto (fun n => XA (φ n + N)) Filter.atTop (nhds XA0) :=
      continuous_fst.tendsto _ |>.comp hφ_tend
    have hXB_sub : Filter.Tendsto (fun n => XB (φ n + N)) Filter.atTop (nhds XB0) :=
      continuous_snd.tendsto _ |>.comp hφ_tend
    have hH_closedA : IsClosed { A : Matrix α α ℂ | A.IsHermitian } := by
      have heq : { A : Matrix α α ℂ | A.IsHermitian } =
          ⋂ i : α, ⋂ j : α, { A : Matrix α α ℂ | star (A j i) = A i j } := by
        ext A; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun h i j => congr_fun (congr_fun h.eq i) j, fun h => by ext i j; exact h i j⟩
      rw [heq]; exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) (by fun_prop)
    have hH_closedB : IsClosed { A : Matrix β β ℂ | A.IsHermitian } := by
      have heq : { A : Matrix β β ℂ | A.IsHermitian } =
          ⋂ i : β, ⋂ j : β, { A : Matrix β β ℂ | star (A j i) = A i j } := by
        ext A; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun h i j => congr_fun (congr_fun h.eq i) j, fun h => by ext i j; exact h i j⟩
      rw [heq]; exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) (by fun_prop)
    have hp1H : p.1.IsHermitian :=
      hH_closedA.mem_of_tendsto (continuous_fst.tendsto p |>.comp hu_sub)
        (Filter.Eventually.of_forall fun n => (hu_mem (φ n + N)).1)
    have hp2H : p.2.1.IsHermitian :=
      hH_closedB.mem_of_tendsto (continuous_fst.tendsto p.2 |>.comp (continuous_snd.tendsto p |>.comp hu_sub))
        (Filter.Eventually.of_forall fun n => (hu_mem (φ n + N)).2.1)
    have hblk0 : (Matrix.fromBlocks XA0 p.2.2 p.2.2ᴴ XB0).PosSemidef := by
      have htend_blk : Filter.Tendsto
          (fun n => Matrix.fromBlocks (XA (φ n + N)) (u (φ n + N)).2.2
            (u (φ n + N)).2.2ᴴ (XB (φ n + N)))
          Filter.atTop (nhds (Matrix.fromBlocks XA0 p.2.2 p.2.2ᴴ XB0)) := by
        refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
        cases i with
        | inl a =>
          cases j with
          | inl a' =>
            simpa [Matrix.fromBlocks] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hXA_sub a) a')
          | inr b' =>
            have hM := continuous_snd.tendsto p.2 |>.comp (continuous_snd.tendsto p |>.comp hu_sub)
            simpa [Matrix.fromBlocks] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM a) b')
        | inr b =>
          cases j with
          | inl a' =>
            have hM := continuous_snd.tendsto p.2 |>.comp (continuous_snd.tendsto p |>.comp hu_sub)
            have hconj := Complex.continuous_conj.continuousAt.tendsto.comp
              (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM a') b)
            simpa [Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, Complex.star_def,
              Function.comp_def] using hconj
          | inr b' =>
            simpa [Matrix.fromBlocks] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hXB_sub b) b')
      exact isClosed_posSemidef.mem_of_tendsto htend_blk
        (Filter.Eventually.of_forall fun n => hblk (φ n + N))
    have hA0 : (p.1 - partialTraceOut XA0).PosSemidef := by
      have h1 : Filter.Tendsto (fun n => (u (φ n + N)).1) Filter.atTop (nhds p.1) :=
        continuous_fst.tendsto p |>.comp hu_sub
      have h2 : Filter.Tendsto (fun n => partialTraceOut (XA (φ n + N))) Filter.atTop
          (nhds (partialTraceOut XA0)) := by
        have hcont : Continuous (partialTraceOut (ι := α)) := by
          unfold partialTraceOut
          exact continuous_pi fun i => continuous_pi fun j => by fun_prop
        exact (hcont.tendsto XA0).comp hXA_sub
      exact isClosed_posSemidef.mem_of_tendsto (h1.sub h2)
        (Filter.Eventually.of_forall fun n => hA (φ n + N))
    have hB0 : (p.2.1 - partialTraceOut XB0).PosSemidef := by
      have h1 : Filter.Tendsto (fun n => (u (φ n + N)).2.1) Filter.atTop (nhds p.2.1) :=
        continuous_fst.tendsto p.2 |>.comp (continuous_snd.tendsto p |>.comp hu_sub)
      have h2 : Filter.Tendsto (fun n => partialTraceOut (XB (φ n + N))) Filter.atTop
          (nhds (partialTraceOut XB0)) := by
        have hcont : Continuous (partialTraceOut (ι := β)) := by
          unfold partialTraceOut
          exact continuous_pi fun i => continuous_pi fun j => by fun_prop
        exact (hcont.tendsto XB0).comp hXB_sub
      exact isClosed_posSemidef.mem_of_tendsto (h1.sub h2)
        (Filter.Eventually.of_forall fun n => hB (φ n + N))
    exact ⟨hp1H, hp2H, XA0, XB0, hblk0, hA0, hB0⟩
  -- Strong duality: S_sdp U = S_param U via Hahn-Banach separation on K
  have hstrong : S_sdp U = S_param U := by
    apply le_antisymm _ (prop_sdp_weak_duality U)
    by_contra hlt
    push_neg at hlt
    let t0 : ℝ := (S_param U + S_sdp U) / 2
    have ht0_gt : S_param U < t0 := by dsimp only [t0]; linarith
    have ht0_lt : t0 < S_sdp U := by dsimp only [t0]; linarith
    have ht0_nn : 0 ≤ t0 := le_trans (S_param_nonneg U) (le_of_lt ht0_gt)
    let p0 : E := ((t0 : ℂ) • (1 : Matrix α α ℂ), (t0 : ℂ) • (1 : Matrix β β ℂ), realign U)
    have hp0_not : p0 ∉ K := by
      rintro ⟨_, _, XA, XB, hblk, hA, hB⟩
      have hbdd : BddBelow { t : ℝ | 0 ≤ t ∧ ∃ (XA : Matrix (α × α) (α × α) ℂ) (XB : Matrix (β × β) (β × β) ℂ),
          (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).PosSemidef ∧
          ((t : ℂ) • (1 : Matrix α α ℂ) - partialTraceOut XA).PosSemidef ∧
          ((t : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut XB).PosSemidef } := ⟨0, fun _ ht => ht.1⟩
      have hle : S_sdp U ≤ t0 := csInf_le hbdd ⟨ht0_nn, XA, XB, hblk, hA, hB⟩
      linarith
    haveI : LocallyConvexSpace ℝ E := by dsimp only [E]; exact NormedSpace.toLocallyConvexSpace
    obtain ⟨f, u_sep, hf_lt, hf_gt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hp0_not
    have hf_le0 : ∀ p ∈ K, f p ≤ 0 := by
      intro p hp
      by_contra hpos
      push_neg at hpos
      have hscale := hf_lt ((max 0 (u_sep / f p) + 1) • p) (hK_smul _ (by positivity) p hp)
      rw [map_smul, smul_eq_mul] at hscale
      have : u_sep < (max 0 (u_sep / f p) + 1) * f p := by
        have h1 : u_sep / f p ≤ max 0 (u_sep / f p) := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h2
        linarith
      linarith
    have hf_p0_pos : 0 < f p0 := by
      have h0 := hf_lt 0 hK_zero
      rw [map_zero] at h0; linarith
    -- Extract Riesz representation (RA, RB, W) of f on Herm(α) × Herm(β) × Matrix (α×α) (β×β)
    let EreA : α → α → Matrix α α ℂ := fun i j => Matrix.single i j 1 + Matrix.single j i 1
    let EimA : α → α → Matrix α α ℂ := fun i j => Matrix.single i j Complex.I - Matrix.single j i Complex.I
    let RA : Matrix α α ℂ := Matrix.of fun i j =>
      ((-(f (EreA j i, 0, 0) / 2) : ℝ) : ℂ) + Complex.I * (((f (EimA j i, 0, 0) / 2 : ℝ)) : ℂ)
    let EreB : β → β → Matrix β β ℂ := fun i j => Matrix.single i j 1 + Matrix.single j i 1
    let EimB : β → β → Matrix β β ℂ := fun i j => Matrix.single i j Complex.I - Matrix.single j i Complex.I
    let RB : Matrix β β ℂ := Matrix.of fun i j =>
      ((-(f (0, EreB j i, 0) / 2) : ℝ) : ℂ) + Complex.I * (((f (0, EimB j i, 0) / 2 : ℝ)) : ℂ)
    let W : Matrix (α × α) (β × β) ℂ := Matrix.of fun a b =>
      (((f (0, 0, Matrix.single a b 1) / 2 : ℝ)) : ℂ) +
      Complex.I * (((f (0, 0, Matrix.single a b Complex.I) / 2 : ℝ)) : ℂ)
    have hRA_herm : RA.IsHermitian := by
      ext i j
      have hre : EreA i j = EreA j i := add_comm _ _
      have him : EimA i j = -EimA j i := by dsimp only [EimA]; abel
      simp only [RA, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_add,
        map_mul, Complex.conj_I, Complex.conj_ofReal, hre, him]
      have hneg : f (-EimA j i, 0, 0) = -f (EimA j i, 0, 0) := by
        have : (-EimA j i, (0 : Matrix β β ℂ), (0 : Matrix (α × α) (β × β) ℂ)) = -(EimA j i, 0, 0) := by
          apply Prod.ext; · rfl
          · apply Prod.ext <;> simp
        rw [this, map_neg]
      rw [hneg]; push_cast; ring
    have hRB_herm : RB.IsHermitian := by
      ext i j
      have hre : EreB i j = EreB j i := add_comm _ _
      have him : EimB i j = -EimB j i := by dsimp only [EimB]; abel
      simp only [RB, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_add,
        map_mul, Complex.conj_I, Complex.conj_ofReal, hre, him]
      have hneg : f (0, -EimB j i, 0) = -f (0, EimB j i, 0) := by
        have : ((0 : Matrix α α ℂ), -EimB j i, (0 : Matrix (α × α) (β × β) ℂ)) = -(0, EimB j i, 0) := by
          apply Prod.ext; · simp
          · apply Prod.ext <;> simp
        rw [this, map_neg]
      rw [hneg]; push_cast; ring
    have hfA : ∀ (H : Matrix α α ℂ), H.IsHermitian → f (H, 0, 0) = -(RA * H).trace.re := by
      intro H hH
      have hH_exp : H = ∑ i : α, ∑ j : α,
          (((H i j).re / 2 : ℝ) • EreA i j + ((H i j).im / 2 : ℝ) • EimA i j) := by
        ext a b
        have hba := congr_fun (congr_fun hH.eq a) b
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hba
        have hba_re : (H b a).re = (H a b).re := by
          have := congr_arg Complex.re hba; simpa using this
        have hba_im : (H b a).im = -(H a b).im := by
          have := congr_arg Complex.im hba; simp at this; linarith
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, EreA, EimA,
          Matrix.single_apply, Matrix.sub_apply, Complex.real_smul]
        have hsum1 : ∑ i : α, ∑ j : α,
            (((H i j).re / 2 : ℝ) : ℂ) * ((if i = a ∧ j = b then (1 : ℂ) else 0) +
              (if j = a ∧ i = b then 1 else 0)) = ((H a b).re : ℂ) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hs1 : ∑ i : α, ∑ j : α, (((H i j).re / 2 : ℝ) : ℂ) *
              (if i = a ∧ j = b then (1 : ℂ) else 0) = (((H a b).re / 2 : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ b) h
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ a) h
          have hs2 : ∑ i : α, ∑ j : α, (((H i j).re / 2 : ℝ) : ℂ) *
              (if j = a ∧ i = b then (1 : ℂ) else 0) = (((H b a).re / 2 : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ a) h
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ b) h
          rw [hs1, hs2, hba_re]; push_cast; ring
        have hsum2 : ∑ i : α, ∑ j : α,
            (((H i j).im / 2 : ℝ) : ℂ) * ((if i = a ∧ j = b then Complex.I else 0) -
              (if j = a ∧ i = b then Complex.I else 0)) = ((H a b).im : ℂ) * Complex.I := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hs1 : ∑ i : α, ∑ j : α, (((H i j).im / 2 : ℝ) : ℂ) *
              (if i = a ∧ j = b then Complex.I else 0) = (((H a b).im / 2 : ℝ) : ℂ) * Complex.I := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ b) h
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ a) h
          have hs2 : ∑ i : α, ∑ j : α, (((H i j).im / 2 : ℝ) : ℂ) *
              (if j = a ∧ i = b then Complex.I else 0) = (((H b a).im / 2 : ℝ) : ℂ) * Complex.I := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ a) h
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ b) h
          rw [hs1, hs2, hba_im]; push_cast; ring
        have hrew : (∑ i : α, ∑ j : α, ((((H i j).re / 2 : ℝ) : ℂ) *
              ((if i = a ∧ j = b then (1 : ℂ) else 0) + (if j = a ∧ i = b then 1 else 0)) +
              (((H i j).im / 2 : ℝ) : ℂ) *
              ((if i = a ∧ j = b then Complex.I else 0) - (if j = a ∧ i = b then Complex.I else 0)))) =
            ((H a b).re : ℂ) + ((H a b).im : ℂ) * Complex.I := by
          simp_rw [Finset.sum_add_distrib]; rw [hsum1, hsum2]
        simpa [Complex.re_add_im] using hrew.symm
      conv_lhs => rw [hH_exp]
      have hpair : (∑ i : α, ∑ j : α,
            (((H i j).re / 2 : ℝ) • EreA i j + ((H i j).im / 2 : ℝ) • EimA i j),
            (0 : Matrix β β ℂ), (0 : Matrix (α × α) (β × β) ℂ)) =
          ∑ i : α, ∑ j : α,
            (((H i j).re / 2 : ℝ) • (EreA i j, 0, 0) + ((H i j).im / 2 : ℝ) • (EimA i j, 0, 0)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · apply Prod.ext <;> simp [Prod.snd_sum, Prod.fst_sum]
      rw [hpair, map_sum]
      simp_rw [map_sum, map_add, map_smul, smul_eq_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, RA, Matrix.of_apply, Complex.re_sum,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero,
        zero_add, sub_zero]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hfB : ∀ (H : Matrix β β ℂ), H.IsHermitian → f (0, H, 0) = -(RB * H).trace.re := by
      intro H hH
      have hH_exp : H = ∑ i : β, ∑ j : β,
          (((H i j).re / 2 : ℝ) • EreB i j + ((H i j).im / 2 : ℝ) • EimB i j) := by
        ext a b
        have hba := congr_fun (congr_fun hH.eq a) b
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hba
        have hba_re : (H b a).re = (H a b).re := by
          have := congr_arg Complex.re hba; simpa using this
        have hba_im : (H b a).im = -(H a b).im := by
          have := congr_arg Complex.im hba; simp at this; linarith
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, EreB, EimB,
          Matrix.single_apply, Matrix.sub_apply, Complex.real_smul]
        have hsum1 : ∑ i : β, ∑ j : β,
            (((H i j).re / 2 : ℝ) : ℂ) * ((if i = a ∧ j = b then (1 : ℂ) else 0) +
              (if j = a ∧ i = b then 1 else 0)) = ((H a b).re : ℂ) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hs1 : ∑ i : β, ∑ j : β, (((H i j).re / 2 : ℝ) : ℂ) *
              (if i = a ∧ j = b then (1 : ℂ) else 0) = (((H a b).re / 2 : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ b) h
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ a) h
          have hs2 : ∑ i : β, ∑ j : β, (((H i j).re / 2 : ℝ) : ℂ) *
              (if j = a ∧ i = b then (1 : ℂ) else 0) = (((H b a).re / 2 : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ a) h
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ b) h
          rw [hs1, hs2, hba_re]; push_cast; ring
        have hsum2 : ∑ i : β, ∑ j : β,
            (((H i j).im / 2 : ℝ) : ℂ) * ((if i = a ∧ j = b then Complex.I else 0) -
              (if j = a ∧ i = b then Complex.I else 0)) = ((H a b).im : ℂ) * Complex.I := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hs1 : ∑ i : β, ∑ j : β, (((H i j).im / 2 : ℝ) : ℂ) *
              (if i = a ∧ j = b then Complex.I else 0) = (((H a b).im / 2 : ℝ) : ℂ) * Complex.I := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ b) h
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ a) h
          have hs2 : ∑ i : β, ∑ j : β, (((H i j).im / 2 : ℝ) : ℂ) *
              (if j = a ∧ i = b then Complex.I else 0) = (((H b a).im / 2 : ℝ) : ℂ) * Complex.I := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ a) h
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact absurd (Finset.mem_univ b) h
          rw [hs1, hs2, hba_im]; push_cast; ring
        have hrew : (∑ i : β, ∑ j : β, ((((H i j).re / 2 : ℝ) : ℂ) *
              ((if i = a ∧ j = b then (1 : ℂ) else 0) + (if j = a ∧ i = b then 1 else 0)) +
              (((H i j).im / 2 : ℝ) : ℂ) *
              ((if i = a ∧ j = b then Complex.I else 0) - (if j = a ∧ i = b then Complex.I else 0)))) =
            ((H a b).re : ℂ) + ((H a b).im : ℂ) * Complex.I := by
          simp_rw [Finset.sum_add_distrib]; rw [hsum1, hsum2]
        simpa [Complex.re_add_im] using hrew.symm
      conv_lhs => rw [hH_exp]
      have hpair : ((0 : Matrix α α ℂ), ∑ i : β, ∑ j : β,
            (((H i j).re / 2 : ℝ) • EreB i j + ((H i j).im / 2 : ℝ) • EimB i j),
            (0 : Matrix (α × α) (β × β) ℂ)) =
          ∑ i : β, ∑ j : β,
            (((H i j).re / 2 : ℝ) • (0, EreB i j, 0) + ((H i j).im / 2 : ℝ) • (0, EimB i j, 0)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · apply Prod.ext
          · simp [Prod.snd_sum, Prod.fst_sum]
          · simp [Prod.snd_sum]
      rw [hpair, map_sum]
      simp_rw [map_sum, map_add, map_smul, smul_eq_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, RB, Matrix.of_apply, Complex.re_sum,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero,
        zero_add, sub_zero]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hfM : ∀ (M : Matrix (α × α) (β × β) ℂ), f (0, 0, M) = 2 * (Wᴴ * M).trace.re := by
      intro M
      have hM_exp : M = ∑ a : α × α, ∑ b : β × β,
          ((M a b).re • Matrix.single a b 1 + (M a b).im • Matrix.single a b Complex.I) := by
        ext x y
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
          Complex.real_smul]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp [Complex.re_add_im]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ y) h
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
        · intro h; exact absurd (Finset.mem_univ x) h
      conv_lhs => rw [hM_exp]
      have hpair : ((0 : Matrix α α ℂ), (0 : Matrix β β ℂ), ∑ a : α × α, ∑ b : β × β,
            ((M a b).re • Matrix.single a b 1 + (M a b).im • Matrix.single a b Complex.I)) =
          ∑ a : α × α, ∑ b : β × β,
            ((M a b).re • (0, 0, Matrix.single a b 1) + (M a b).im • (0, 0, Matrix.single a b Complex.I)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · apply Prod.ext
          · simp [Prod.snd_sum, Prod.fst_sum]
          · simp [Prod.snd_sum]
      rw [hpair, map_sum]
      simp_rw [map_sum, map_add, map_smul, smul_eq_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, W,
        Matrix.of_apply, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.star_def, map_add,
        map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im, zero_mul, one_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hf_all : ∀ (YA : Matrix α α ℂ) (YB : Matrix β β ℂ) (M : Matrix (α × α) (β × β) ℂ),
        YA.IsHermitian → YB.IsHermitian →
        f (YA, YB, M) = -(RA * YA).trace.re - (RB * YB).trace.re + 2 * (Wᴴ * M).trace.re := by
      intro YA YB M hYA hYB
      have hsplit : (YA, YB, M) = (YA, 0, 0) + (0, YB, 0) + (0, 0, M) := by
        apply Prod.ext; · simp
        · apply Prod.ext <;> simp
      rw [hsplit, map_add, map_add, hfA YA hYA, hfB YB hYB, hfM M]; ring
    -- Deduce RA ⪰ 0 and RB ⪰ 0
    have hRA_psd : RA.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hRA_herm, fun x => ?_⟩
      have hmem : (ketbra x, (0 : Matrix β β ℂ), (0 : Matrix (α × α) (β × β) ℂ)) ∈ K := by
        refine ⟨ketbra_isHermitian x, Matrix.isHermitian_zero, 0, 0, ?_, ?_, ?_⟩
        · have : Matrix.fromBlocks (0 : Matrix (α × α) (α × α) ℂ) (0 : Matrix (α × α) (β × β) ℂ)
              (0 : Matrix (α × α) (β × β) ℂ)ᴴ (0 : Matrix (β × β) (β × β) ℂ) = 0 := by
            ext p q; cases p <;> cases q <;> simp [Matrix.fromBlocks]
          rw [this]; exact Matrix.PosSemidef.zero
        · have : ketbra x - partialTraceOut 0 = ketbra x := by ext i j; simp [partialTraceOut]
          rw [this]; exact ketbra_posSemidef x
        · have : (0 : Matrix β β ℂ) - partialTraceOut 0 = 0 := by ext i j; simp [partialTraceOut]
          rw [this]; exact Matrix.PosSemidef.zero
      have hle := hf_le0 _ hmem
      rw [hf_all _ _ _ (ketbra_isHermitian x) Matrix.isHermitian_zero] at hle
      simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, sub_zero, add_zero,
        mul_zero, trace_mul_ketbra] at hle
      rw [Complex.le_def]
      exact ⟨by simp only [Complex.zero_re]; linarith, (isHermitian_quad_im hRA_herm x).symm⟩
    have hRB_psd : RB.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hRB_herm, fun y => ?_⟩
      have hmem : ((0 : Matrix α α ℂ), ketbra y, (0 : Matrix (α × α) (β × β) ℂ)) ∈ K := by
        refine ⟨Matrix.isHermitian_zero, ketbra_isHermitian y, 0, 0, ?_, ?_, ?_⟩
        · have : Matrix.fromBlocks (0 : Matrix (α × α) (α × α) ℂ) (0 : Matrix (α × α) (β × β) ℂ)
              (0 : Matrix (α × α) (β × β) ℂ)ᴴ (0 : Matrix (β × β) (β × β) ℂ) = 0 := by
            ext p q; cases p <;> cases q <;> simp [Matrix.fromBlocks]
          rw [this]; exact Matrix.PosSemidef.zero
        · have : (0 : Matrix α α ℂ) - partialTraceOut 0 = 0 := by ext i j; simp [partialTraceOut]
          rw [this]; exact Matrix.PosSemidef.zero
        · have : ketbra y - partialTraceOut 0 = ketbra y := by ext i j; simp [partialTraceOut]
          rw [this]; exact ketbra_posSemidef y
      have hle := hf_le0 _ hmem
      rw [hf_all _ _ _ Matrix.isHermitian_zero (ketbra_isHermitian y)] at hle
      simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, zero_sub, add_zero,
        mul_zero, trace_mul_ketbra] at hle
      rw [Complex.le_def]
      exact ⟨by simp only [Complex.zero_re]; linarith, (isHermitian_quad_im hRB_herm y).symm⟩
    -- Evaluate f p0 > 0: t0 * (Tr RA + Tr RB) < 2 Re Tr(Wᴴ U^Γ)
    have hp0_ineq : t0 * (RA.trace.re + RB.trace.re) < 2 * (Wᴴ * realign U).trace.re := by
      have h1 : ((t0 : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal]
      have h2 : ((t0 : ℂ) • (1 : Matrix β β ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal]
      have hv := hf_all _ _ (realign U) h1 h2
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_mul, sub_zero] at hv
      dsimp only [p0] at hf_p0_pos
      linarith
    -- Also Tr RA + Tr RB > 0 (since (t I, t I, realign U) ∈ K for large t)
    have htr_pos : 0 < RA.trace.re + RB.trace.re := by
      have htrA : 0 ≤ RA.trace.re := trace_posSemidef_nonneg hRA_psd
      have htrB : 0 ≤ RB.trace.re := trace_posSemidef_nonneg hRB_psd
      by_contra hle0
      have h0 : RA.trace.re + RB.trace.re = 0 := by linarith
      have hA0 : RA.trace.re = 0 := by linarith
      have hB0 : RB.trace.re = 0 := by linarith
      -- Construct large t with (t I, t I, realign U) ∈ K
      let e : (β × β) ≃ Fin (Fintype.card (β × β)) := Fintype.equivFin (β × β)
      let L : Matrix (α × α) (Fin (Fintype.card (β × β))) ℂ := Matrix.of fun a j => realign U a (e.symm j)
      let R : Matrix (Fin (Fintype.card (β × β))) (β × β) ℂ := Matrix.of fun j b => if e.symm j = b then 1 else 0
      have hLR : realign U = L * R := by
        ext a b; simp only [Matrix.mul_apply, L, R, Matrix.of_apply]
        rw [Finset.sum_eq_single (e b)]
        · simp
        · intro j _ hj; have : e.symm j ≠ b := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ (e b)) h
      have hblk := fromBlocks_posSemidef_of_factorization L R
      rw [← hLR] at hblk
      let t := max (spectralNorm (partialTraceOut (L * Lᴴ))) (spectralNorm (partialTraceOut (Rᴴ * R)))
      have ht0' : 0 ≤ t := le_trans (spectralNorm_nonneg _) (le_max_left _ _)
      have hLL : (L * Lᴴ).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self Lᴴ
        simpa [Matrix.conjTranspose_conjTranspose] using h
      have hRR : (Rᴴ * R).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self R
      have hmemK : ((t : ℂ) • (1 : Matrix α α ℂ), (t : ℂ) • (1 : Matrix β β ℂ), realign U) ∈ K :=
        ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
            Complex.star_def, Complex.conj_ofReal],
         by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
            Complex.star_def, Complex.conj_ofReal],
         L * Lᴴ, Rᴴ * R, hblk,
         (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hLL) ht0').mpr (le_max_left _ _),
         (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hRR) ht0').mpr (le_max_right _ _)⟩
      have hle := hf_le0 _ hmemK
      rw [hf_all _ _ _ hmemK.1 hmemK.2.1, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        zero_mul, sub_zero, hA0, hB0] at hle
      rw [h0] at hp0_ineq; linarith
    -- Block PSD inequality for (RA ⊗ I, -W, RB ⊗ I) via rank-1 points of K
    have hquad_W : ∀ (x : α × α → ℂ) (y : β × β → ℂ),
        2 * (star x ⬝ᵥ W.mulVec y).re ≤
        (star x ⬝ᵥ (kron RA (1 : Matrix α α ℂ)).mulVec x).re +
        (star y ⬝ᵥ (kron RB (1 : Matrix β β ℂ)).mulVec y).re := by
      intro x y
      let L1 : Matrix (α × α) (Fin 1) ℂ := Matrix.of fun a _ => x a
      let R1 : Matrix (Fin 1) (β × β) ℂ := Matrix.of fun _ b => star (y b)
      have hLL : L1 * L1ᴴ = ketbra x := by ext a a'; simp [L1, ketbra, vecOuter, Matrix.mul_apply]
      have hRR : R1ᴴ * R1 = ketbra y := by ext b b'; simp [R1, ketbra, vecOuter, Matrix.mul_apply, mul_comm]
      have hLR : L1 * R1 = vecOuter x y := by ext a b; simp [L1, R1, vecOuter, Matrix.mul_apply]
      have hblk := fromBlocks_posSemidef_of_factorization L1 R1
      rw [hLL, hRR, hLR] at hblk
      have hmem : (partialTraceOut (ketbra x), partialTraceOut (ketbra y), vecOuter x y) ∈ K :=
        ⟨(partialTraceOut_posSemidef (ketbra_posSemidef x)).isHermitian,
         (partialTraceOut_posSemidef (ketbra_posSemidef y)).isHermitian,
         ketbra x, ketbra y, hblk, by rw [sub_self]; exact Matrix.PosSemidef.zero,
         by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
      have hle := hf_le0 _ hmem
      rw [hf_all _ _ _ hmem.1 hmem.2.1] at hle
      have htrA : (RA * partialTraceOut (ketbra x)).trace = star x ⬝ᵥ (kron RA 1).mulVec x := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceOut, ketbra, vecOuter,
          Matrix.of_apply, dotProduct, Matrix.mulVec, kron, Matrix.one_apply, Fintype.sum_prod_type,
          Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o _ => ?_
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single o]
        · simp; ring
        · intro o' _ ho'; simp [Ne.symm ho']
        · intro h; exact absurd (Finset.mem_univ o) h
      have htrB : (RB * partialTraceOut (ketbra y)).trace = star y ⬝ᵥ (kron RB 1).mulVec y := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceOut, ketbra, vecOuter,
          Matrix.of_apply, dotProduct, Matrix.mulVec, kron, Matrix.one_apply, Fintype.sum_prod_type,
          Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o _ => ?_
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single o]
        · simp; ring
        · intro o' _ ho'; simp [Ne.symm ho']
        · intro h; exact absurd (Finset.mem_univ o) h
      have htrW : (Wᴴ * vecOuter x y).trace = star (star x ⬝ᵥ W.mulVec y) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          vecOuter, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
          star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [htrA, htrB, htrW, Complex.star_def, Complex.conj_re] at hle
      linarith
    -- Regularize RA_ε = RA + ε I, RB_ε = RB + ε I for any ε > 0 to bound 2 Re Tr(Wᴴ U^Γ)
    have heps : ∀ ε : ℝ, 0 < ε →
        2 * (Wᴴ * realign U).trace.re ≤
        (RA.trace.re + RB.trace.re + ε * ((Fintype.card α : ℝ) + (Fintype.card β : ℝ))) * S_param U := by
      intro ε hε
      let RAe := RA + (ε : ℂ) • (1 : Matrix α α ℂ)
      let RBe := RB + (ε : ℂ) • (1 : Matrix β β ℂ)
      have hRAe_psd : RAe.PosSemidef := hRA_psd.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (le_of_lt hε)))
      have hRBe_psd : RBe.PosSemidef := hRB_psd.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (le_of_lt hε)))
      have hRAe_pos : ∀ i : α, 0 < hRAe_psd.isHermitian.eigenvalues i := by
        intro i
        let v : α → ℂ := fun k => (hRAe_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ) k i
        have hv1 : star v ⬝ᵥ v = 1 := by
          have hU : (hRAe_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ *
              (hRAe_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff'.mp hRAe_psd.isHermitian.eigenvectorUnitary.prop
          simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using
            congr_fun (congr_fun hU i) i
        have heig : star v ⬝ᵥ RAe.mulVec v = (hRAe_psd.isHermitian.eigenvalues i : ℂ) := by
          have hspec := hRAe_psd.isHermitian.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          have hU : (hRAe_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ)ᴴ *
              (hRAe_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff'.mp hRAe_psd.isHermitian.eigenvectorUnitary.prop
          have hmv : RAe.mulVec v = (hRAe_psd.isHermitian.eigenvalues i : ℂ) • v := by
            have hmul : RAe * (hRAe_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ) =
                (hRAe_psd.isHermitian.eigenvectorUnitary : Matrix α α ℂ) *
                  Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hRAe_psd.isHermitian.eigenvalues) := by
              nth_rw 1 [hspec]
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, hU, Matrix.mul_one]
            ext k
            have h1 := congr_fun (congr_fun hmul k) i
            rw [Matrix.mul_diagonal] at h1
            simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply,
              Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Pi.smul_apply, smul_eq_mul,
              mul_comm] using h1
          rw [hmv, dotProduct_smul, hv1, smul_eq_mul, mul_one]
        have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hRA_psd).2 v
        have hre : 0 ≤ (star v ⬝ᵥ RA.mulVec v).re := (Complex.le_def.mp h0).1
        have hval : (star v ⬝ᵥ RAe.mulVec v).re = (star v ⬝ᵥ RA.mulVec v).re + ε := by
          dsimp only [RAe]
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, hv1, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
        rw [heig, Complex.ofReal_re] at hval; linarith
      have hRBe_pos : ∀ i : β, 0 < hRBe_psd.isHermitian.eigenvalues i := by
        intro i
        let v : β → ℂ := fun k => (hRBe_psd.isHermitian.eigenvectorUnitary : Matrix β β ℂ) k i
        have hv1 : star v ⬝ᵥ v = 1 := by
          have hU : (hRBe_psd.isHermitian.eigenvectorUnitary : Matrix β β ℂ)ᴴ *
              (hRBe_psd.isHermitian.eigenvectorUnitary : Matrix β β ℂ) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff'.mp hRBe_psd.isHermitian.eigenvectorUnitary.prop
          simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using
            congr_fun (congr_fun hU i) i
        have heig : star v ⬝ᵥ RBe.mulVec v = (hRBe_psd.isHermitian.eigenvalues i : ℂ) := by
          have hspec := hRBe_psd.isHermitian.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          have hU : (hRBe_psd.isHermitian.eigenvectorUnitary : Matrix β β ℂ)ᴴ *
              (hRBe_psd.isHermitian.eigenvectorUnitary : Matrix β β ℂ) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff'.mp hRBe_psd.isHermitian.eigenvectorUnitary.prop
          have hmv : RBe.mulVec v = (hRBe_psd.isHermitian.eigenvalues i : ℂ) • v := by
            have hmul : RBe * (hRBe_psd.isHermitian.eigenvectorUnitary : Matrix β β ℂ) =
                (hRBe_psd.isHermitian.eigenvectorUnitary : Matrix β β ℂ) *
                  Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hRBe_psd.isHermitian.eigenvalues) := by
              nth_rw 1 [hspec]
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, hU, Matrix.mul_one]
            ext k
            have h1 := congr_fun (congr_fun hmul k) i
            rw [Matrix.mul_diagonal] at h1
            simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply,
              Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Pi.smul_apply, smul_eq_mul,
              mul_comm] using h1
          rw [hmv, dotProduct_smul, hv1, smul_eq_mul, mul_one]
        have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hRB_psd).2 v
        have hre : 0 ≤ (star v ⬝ᵥ RB.mulVec v).re := (Complex.le_def.mp h0).1
        have hval : (star v ⬝ᵥ RBe.mulVec v).re = (star v ⬝ᵥ RB.mulVec v).re + ε := by
          dsimp only [RBe]
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, hv1, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
        rw [heig, Complex.ofReal_re] at hval; linarith
      let sA := posSemidefSqrt hRAe_psd
      let iA := posSemidefInvSqrt hRAe_psd
      let sB := posSemidefSqrt hRBe_psd
      let iB := posSemidefInvSqrt hRBe_psd
      let Ke : Matrix (α × α) (β × β) ℂ :=
        kron iA (1 : Matrix α α ℂ) * W * kron iB (1 : Matrix β β ℂ)
      -- Ke is a contraction: (1 - Keᴴ * Ke).PosSemidef
      have hKe_contr : (1 - Keᴴ * Ke).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        · let u := Ke.mulVec v
          let x := (kron iA (1 : Matrix α α ℂ)).mulVec u
          let y := (kron iB (1 : Matrix β β ℂ)).mulVec v
          have hq := hquad_W x y
          have hx_ge : (star x ⬝ᵥ (kron RA 1).mulVec x).re ≤ (star u ⬝ᵥ u).re := by
            have h1 : (star x ⬝ᵥ (kron RAe 1).mulVec x) = star u ⬝ᵥ u := by
              have hstar : star x = star u ᵥ* kron iA 1 := by
                ext p
                simp only [x, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
                  star_mul]
                refine Finset.sum_congr rfl fun q _ => ?_
                have hH := congr_fun (congr_fun (show (kron iA (1 : Matrix α α ℂ)).IsHermitian by
                  rw [Matrix.IsHermitian, kron_conjTranspose, Matrix.conjTranspose_one,
                    (posSemidefInvSqrt_isHermitian hRAe_psd).eq]).eq q) p
                simp only [Matrix.conjTranspose_apply] at hH
                rw [hH, mul_comm]
              rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                kron_mul, kron_mul, Matrix.one_mul, Matrix.one_mul]
              have hinv : iA * RAe * iA = 1 := by
                rw [← posSemidefSqrt_mul_self hRAe_psd, ← Matrix.mul_assoc,
                  posSemidefInvSqrt_mul_sqrt hRAe_psd hRAe_pos, Matrix.one_mul,
                  posSemidefSqrt_mul_invSqrt hRAe_psd hRAe_pos]
              rw [hinv, kron_one, Matrix.one_mulVec]
            have hdiff : ((kron RAe (1 : Matrix α α ℂ)) - kron RA 1).PosSemidef := by
              have heq : kron RAe (1 : Matrix α α ℂ) - kron RA 1 = (ε : ℂ) • 1 := by
                dsimp only [RAe]; ext ⟨a1, o1⟩ ⟨a2, o2⟩
                by_cases ha : a1 = a2 <;> by_cases ho : o1 = o2 <;>
                  simp [kron, Matrix.one_apply, ha, ho]
              rw [heq]; exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (le_of_lt hε))
            have h0 := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff).2 x)).1
            simp only [Complex.zero_re] at h0
            rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, congr_arg Complex.re h1] at h0; linarith
          have hy_ge : (star y ⬝ᵥ (kron RB 1).mulVec y).re ≤ (star v ⬝ᵥ v).re := by
            have h1 : (star y ⬝ᵥ (kron RBe 1).mulVec y) = star v ⬝ᵥ v := by
              have hstar : star y = star v ᵥ* kron iB 1 := by
                ext p
                simp only [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
                  star_mul]
                refine Finset.sum_congr rfl fun q _ => ?_
                have hH := congr_fun (congr_fun (show (kron iB (1 : Matrix β β ℂ)).IsHermitian by
                  rw [Matrix.IsHermitian, kron_conjTranspose, Matrix.conjTranspose_one,
                    (posSemidefInvSqrt_isHermitian hRBe_psd).eq]).eq q) p
                simp only [Matrix.conjTranspose_apply] at hH
                rw [hH, mul_comm]
              rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                kron_mul, kron_mul, Matrix.one_mul, Matrix.one_mul]
              have hinv : iB * RBe * iB = 1 := by
                rw [← posSemidefSqrt_mul_self hRBe_psd, ← Matrix.mul_assoc,
                  posSemidefInvSqrt_mul_sqrt hRBe_psd hRBe_pos, Matrix.one_mul,
                  posSemidefSqrt_mul_invSqrt hRBe_psd hRBe_pos]
              rw [hinv, kron_one, Matrix.one_mulVec]
            have hdiff : ((kron RBe (1 : Matrix β β ℂ)) - kron RB 1).PosSemidef := by
              have heq : kron RBe (1 : Matrix β β ℂ) - kron RB 1 = (ε : ℂ) • 1 := by
                dsimp only [RBe]; ext ⟨b1, o1⟩ ⟨b2, o2⟩
                by_cases hb : b1 = b2 <;> by_cases ho : o1 = o2 <;>
                  simp [kron, Matrix.one_apply, hb, ho]
              rw [heq]; exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (le_of_lt hε))
            have h0 := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff).2 y)).1
            simp only [Complex.zero_re] at h0
            rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, congr_arg Complex.re h1] at h0; linarith
          have hxy : star x ⬝ᵥ W.mulVec y = star u ⬝ᵥ u := by
            have hstar : star x = star u ᵥ* kron iA 1 := by
              ext p
              simp only [x, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
                star_mul]
              refine Finset.sum_congr rfl fun q _ => ?_
              have hH := congr_fun (congr_fun (show (kron iA (1 : Matrix α α ℂ)).IsHermitian by
                rw [Matrix.IsHermitian, kron_conjTranspose, Matrix.conjTranspose_one,
                  (posSemidefInvSqrt_isHermitian hRAe_psd).eq]).eq q) p
              simp only [Matrix.conjTranspose_apply] at hH
              rw [hH, mul_comm]
            rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hKev : star v ⬝ᵥ (Keᴴ * Ke).mulVec v = star u ⬝ᵥ u := by
            have hstar : star u = star v ᵥ* Keᴴ := by
              ext p
              simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                Pi.star_apply, star_sum, star_mul, mul_comm]
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar]
          have hH1 : (1 - Keᴴ * Ke).IsHermitian := by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          rw [Complex.le_def]
          refine ⟨?_, (isHermitian_quad_im hH1 v).symm⟩
          simp only [Complex.zero_re]
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
            congr_arg Complex.re hKev]
          rw [congr_arg Complex.re hxy] at hq
          linarith
      -- Rewrite Tr(Wᴴ U^Γ) = Tr(Keᴴ (√RAe ⊗ I) U^Γ (√RBe ⊗ I)) ≤ traceNorm(...)
      have htrW_eq : (Wᴴ * realign U).trace =
          (Keᴴ * (kron sA (1 : Matrix α α ℂ) * realign U * kron sB (1 : Matrix β β ℂ))).trace := by
        have hKeH : Keᴴ = kron iB (1 : Matrix β β ℂ) * Wᴴ * kron iA (1 : Matrix α α ℂ) := by
          dsimp only [Ke]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, kron_conjTranspose, kron_conjTranspose,
            Matrix.conjTranspose_one, Matrix.conjTranspose_one,
            (posSemidefInvSqrt_isHermitian hRAe_psd).eq,
            (posSemidefInvSqrt_isHermitian hRBe_psd).eq, ← Matrix.mul_assoc]
        rw [hKeH]
        exact trace_kron_sandwich_comm W (realign U) iA sA iB sB
          (posSemidefInvSqrt_mul_sqrt hRAe_psd hRAe_pos)
          (posSemidefSqrt_mul_invSqrt hRBe_psd hRBe_pos)
      have hle_tn := trace_mul_le_traceNorm_of_contraction
        (M := kron sA (1 : Matrix α α ℂ) * realign U * kron sB (1 : Matrix β β ℂ)) hKe_contr
      rw [← htrW_eq] at hle_tn
      -- Normalize RAe and RBe to density matrices!
      have htrA_pos : 0 < RAe.trace.re := by
        dsimp only [RAe]
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
          mul_zero, sub_zero]
        have := trace_posSemidef_nonneg hRA_psd
        have : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        nlinarith
      have htrB_pos : 0 < RBe.trace.re := by
        dsimp only [RBe]
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
          mul_zero, sub_zero]
        have := trace_posSemidef_nonneg hRB_psd
        have : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        nlinarith
      have htrA_im : RAe.trace.im = 0 := by
        have h := hRAe_psd.isHermitian.trace_eq_sum_eigenvalues
        have := congr_arg Complex.im h; simpa [Complex.im_sum] using this
      have htrB_im : RBe.trace.im = 0 := by
        have h := hRBe_psd.isHermitian.trace_eq_sum_eigenvalues
        have := congr_arg Complex.im h; simpa [Complex.im_sum] using this
      let tA := RAe.trace.re
      let tB := RBe.trace.re
      let ρA := ((tA⁻¹ : ℝ) : ℂ) • RAe
      let ρB := ((tB⁻¹ : ℝ) : ℂ) • RBe
      have hρA : IsDensityMatrix ρA := by
        refine ⟨hRAe_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt htrA_pos))), ?_⟩
        dsimp only [ρA]; rw [Matrix.trace_smul, smul_eq_mul]
        have htrC : RAe.trace = (tA : ℂ) := Complex.ext rfl htrA_im
        rw [htrC, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt htrA_pos), Complex.ofReal_one]
      have hρB : IsDensityMatrix ρB := by
        refine ⟨hRBe_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt htrB_pos))), ?_⟩
        dsimp only [ρB]; rw [Matrix.trace_smul, smul_eq_mul]
        have htrC : RBe.trace = (tB : ℂ) := Complex.ext rfl htrB_im
        rw [htrC, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt htrB_pos), Complex.ofReal_one]
      -- Scaling of traceNorm: traceNorm (√RAe⊗I * U^Γ * √RBe⊗I) = √(tA * tB) * traceNorm (√ρA⊗I * U^Γ * √ρB⊗I)
      have htn_scale : traceNorm (kron sA (1 : Matrix α α ℂ) * realign U * kron sB (1 : Matrix β β ℂ)) ≤
          Real.sqrt (tA * tB) * S_param U := by
        -- Compare via variational contraction: let W0 attain traceNorm of M_e, then
        -- (kron sA 1) = √tA • (kron √ρA 1) (since both square to RAe⊗I! Actually use uniqueness or direct scaling!)
        -- Even simpler: (√tA • posSemidefSqrt hρA.1)² = tA • ρA = RAe = sA², so for any contraction W0:
        -- Actually use trace_mul_le_traceNorm_of_contraction on M_ρ directly!
        -- Wait: sA and √tA • posSemidefSqrt hρA.1 are BOTH PSD square roots of RAe, hence equal!
        -- Let's prove √tA • posSemidefSqrt hρA.1 = sA? Even easier: they have the SAME singular values
        -- because M_eᴴ M_e = (tA * tB) • M_ρᴴ M_ρ? NO! M_e uses sA, sB, which satisfy sA² = RAe = tA ρA,
        -- so (M_eᴴ M_e) = (kron sB 1) (U^Γ)ᴴ (kron RAe 1) U^Γ (kron sB 1) has the same trace?
        -- Better: prove uniqueness of PSD square root or simply use `tA • ρA = RAe` to bound directly!
        -- Wait: for ANY PSD A and c > 0, `c • A` has `sA = √c • √A`? Not definitionally via eigenvectorUnitary!
        -- Instead, prove `posSemidefSqrt_smul`: for `c > 0`, `traceNorm (c • M) = c * traceNorm M` and
        -- for any two PSD matrices `P, Q` with `P * P = Q * Q`, `P = Q`!
        -- Even simpler (3 lines!): for ANY `X` with `Xᴴ X = A`, `traceNorm (X * Y) = traceNorm (√A * Y)`
        -- because `(X * Y)ᴴ (X * Y) = Yᴴ Xᴴ X Y = Yᴴ A Y = (√A * Y)ᴴ (√A * Y)`!!
        -- OH!! `traceNorm` ONLY DEPENDS ON `Mᴴ * M`!!
        let M1 := kron sA (1 : Matrix α α ℂ) * realign U * kron sB (1 : Matrix β β ℂ)
        let M2 := ((Real.sqrt tA : ℂ) • kron (posSemidefSqrt hρA.1) (1 : Matrix α α ℂ)) * realign U *
            kron sB (1 : Matrix β β ℂ)
        let M3 := ((Real.sqrt (tA * tB) : ℂ)) •
            (kron (posSemidefSqrt hρA.1) (1 : Matrix α α ℂ) * realign U *
              kron (posSemidefSqrt hρB.1) (1 : Matrix β β ℂ))
        have h12 : traceNorm M1 = traceNorm M2 := by
          apply traceNorm_eq_of_conjTranspose_mul_eq
          dsimp only [M1, M2]
          have hA_sq : (kron sA (1 : Matrix α α ℂ))ᴴ * kron sA 1 =
              ((Real.sqrt tA : ℂ) • kron (posSemidefSqrt hρA.1) 1)ᴴ *
              ((Real.sqrt tA : ℂ) • kron (posSemidefSqrt hρA.1) 1) := by
            rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
              Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt htrA_pos),
              kron_conjTranspose, kron_conjTranspose, Matrix.conjTranspose_one,
              (posSemidefSqrt_isHermitian hRAe_psd).eq, (posSemidefSqrt_isHermitian hρA.1).eq,
              kron_mul, kron_mul, posSemidefSqrt_mul_self hRAe_psd, posSemidefSqrt_mul_self hρA.1,
              Matrix.one_mul]
            ext ⟨a1, o1⟩ ⟨a2, o2⟩
            simp only [kron, ρA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
            rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt htrA_pos),
              Complex.ofReal_one, one_mul]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (kron sA 1)ᴴ, hA_sq]
          simp only [Matrix.mul_assoc]
        have h23 : traceNorm M2 = traceNorm M3 := by
          rw [← traceNorm_conjTranspose M2, ← traceNorm_conjTranspose M3]
          apply traceNorm_eq_of_conjTranspose_mul_eq
          dsimp only [M2]
          have hB_sq : kron sB (1 : Matrix β β ℂ) * (kron sB 1)ᴴ =
              ((Real.sqrt tB : ℂ) • kron (posSemidefSqrt hρB.1) 1) *
              ((Real.sqrt tB : ℂ) • kron (posSemidefSqrt hρB.1) 1)ᴴ := by
            rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
              Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt htrB_pos),
              kron_conjTranspose, kron_conjTranspose, Matrix.conjTranspose_one,
              (posSemidefSqrt_isHermitian hRBe_psd).eq, (posSemidefSqrt_isHermitian hρB.1).eq,
              kron_mul, kron_mul, posSemidefSqrt_mul_self hRBe_psd, posSemidefSqrt_mul_self hρB.1,
              Matrix.one_mul]
            ext ⟨b1, o1⟩ ⟨b2, o2⟩
            simp only [kron, ρB, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
            rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt htrB_pos),
              Complex.ofReal_one, one_mul]
          have hM3_eq : M3 = ((Real.sqrt tA : ℂ) • kron (posSemidefSqrt hρA.1) 1) * realign U *
              ((Real.sqrt tB : ℂ) • kron (posSemidefSqrt hρB.1) 1) := by
            dsimp only [M3]
            rw [Real.sqrt_mul (le_of_lt htrA_pos), Complex.ofReal_mul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            congr 1; ring
          rw [hM3_eq]
          simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (kron sB 1), hB_sq]
          simp only [Matrix.mul_assoc]
        have h3_le : traceNorm M3 ≤ Real.sqrt (tA * tB) * S_param U := by
          obtain ⟨W0, hW0, _, htr0⟩ := exists_contraction_trace_eq_traceNorm M3
          have htr0_re : (W0ᴴ * M3).trace.re = traceNorm M3 := by
            simpa using congr_arg Complex.re htr0
          rw [← htr0_re]
          dsimp only [M3]
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have hle1 := trace_mul_le_traceNorm_of_contraction
            (M := kron (posSemidefSqrt hρA.1) (1 : Matrix α α ℂ) * realign U *
              kron (posSemidefSqrt hρB.1) (1 : Matrix β β ℂ)) hW0
          have hle2 : traceNorm (kron (posSemidefSqrt hρA.1) (1 : Matrix α α ℂ) * realign U *
              kron (posSemidefSqrt hρB.1) (1 : Matrix β β ℂ)) ≤ S_param U :=
            le_csSup (S_param_bddAbove U) ⟨ρA, ρB, hρA, hρB, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_trans hle1 hle2) (Real.sqrt_nonneg _)
        rw [h12, h23]; exact h3_le
      have hamgm : 2 * Real.sqrt (tA * tB) ≤ tA + tB := by
        have hsq : (Real.sqrt tA - Real.sqrt tB) ^ 2 ≥ 0 := sq_nonneg _
        rw [Real.sqrt_mul (le_of_lt htrA_pos)]
        nlinarith [Real.sq_sqrt (le_of_lt htrA_pos), Real.sq_sqrt (le_of_lt htrB_pos)]
      have htAB_eq : tA + tB = RA.trace.re + RB.trace.re + ε * ((Fintype.card α : ℝ) + (Fintype.card β : ℝ)) := by
        dsimp only [tA, tB, RAe, RBe]
        simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero]
        ring
      have hS0 := S_param_nonneg U
      calc 2 * (Wᴴ * realign U).trace.re
          ≤ 2 * (Real.sqrt (tA * tB) * S_param U) := by linarith
        _ = (2 * Real.sqrt (tA * tB)) * S_param U := by ring
        _ ≤ (tA + tB) * S_param U := mul_le_mul_of_nonneg_right hamgm hS0
        _ = _ := by rw [htAB_eq]
    -- Let ε → 0 to get 2 Re Tr(Wᴴ U^Γ) ≤ (Tr RA + Tr RB) * S_param U, contradicting hp0_ineq!
    have hlim : 2 * (Wᴴ * realign U).trace.re ≤ (RA.trace.re + RB.trace.re) * S_param U := by
      by_contra hgt
      push_neg at hgt
      let D : ℝ := ((Fintype.card α : ℝ) + (Fintype.card β : ℝ)) * S_param U + 1
      have hD_pos : 0 < D := by
        have : 0 ≤ ((Fintype.card α : ℝ) + (Fintype.card β : ℝ)) * S_param U :=
          mul_nonneg (by positivity) (S_param_nonneg U)
        linarith
      let ε : ℝ := (2 * (Wᴴ * realign U).trace.re - (RA.trace.re + RB.trace.re) * S_param U) / (2 * D)
      have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
      have hbound := heps ε hε_pos
      have hsmall : ε * ((Fintype.card α : ℝ) + (Fintype.card β : ℝ)) * S_param U <
          2 * (Wᴴ * realign U).trace.re - (RA.trace.re + RB.trace.re) * S_param U := by
        have hle1 : ((Fintype.card α : ℝ) + (Fintype.card β : ℝ)) * S_param U < D := by dsimp only [D]; linarith
        have h1 : ε * (((Fintype.card α : ℝ) + (Fintype.card β : ℝ)) * S_param U) < ε * D :=
          mul_lt_mul_of_pos_left hle1 hε_pos
        have h2 : ε * D = (2 * (Wᴴ * realign U).trace.re - (RA.trace.re + RB.trace.re) * S_param U) / 2 := by
          dsimp only [ε]; field_simp [ne_of_gt hD_pos]
        linarith
      nlinarith
    have : t0 * (RA.trace.re + RB.trace.re) < (RA.trace.re + RB.trace.re) * S_param U :=
      lt_of_lt_of_le hp0_ineq hlim
    nlinarith
  refine ⟨hstrong, ?_⟩
  -- Primal attainment from closedness of K!
  have hne_sdp : { t : ℝ | 0 ≤ t ∧ ∃ (XA : Matrix (α × α) (α × α) ℂ) (XB : Matrix (β × β) (β × β) ℂ),
      (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).PosSemidef ∧
      ((t : ℂ) • (1 : Matrix α α ℂ) - partialTraceOut XA).PosSemidef ∧
      ((t : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut XB).PosSemidef }.Nonempty := by
    let e : (β × β) ≃ Fin (Fintype.card (β × β)) := Fintype.equivFin (β × β)
    let L : Matrix (α × α) (Fin (Fintype.card (β × β))) ℂ := Matrix.of fun a j => realign U a (e.symm j)
    let R : Matrix (Fin (Fintype.card (β × β))) (β × β) ℂ := Matrix.of fun j b => if e.symm j = b then 1 else 0
    have hLR : realign U = L * R := by
      ext a b; simp only [Matrix.mul_apply, L, R, Matrix.of_apply]
      rw [Finset.sum_eq_single (e b)]
      · simp
      · intro j _ hj; have : e.symm j ≠ b := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ (e b)) h
    have hblk := fromBlocks_posSemidef_of_factorization L R
    rw [← hLR] at hblk
    let t := max (spectralNorm (partialTraceOut (L * Lᴴ))) (spectralNorm (partialTraceOut (Rᴴ * R)))
    have ht0 : 0 ≤ t := le_trans (spectralNorm_nonneg _) (le_max_left _ _)
    have hLL : (L * Lᴴ).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self Lᴴ
      simpa [Matrix.conjTranspose_conjTranspose] using h
    have hRR : (Rᴴ * R).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self R
    exact ⟨t, ht0, L * Lᴴ, Rᴴ * R, hblk,
      (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hLL) ht0).mpr (le_max_left _ _),
      (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hRR) ht0).mpr (le_max_right _ _)⟩
  have hseq : ∀ n : ℕ, ∃ t : ℝ, t < S_sdp U + ((n : ℝ) + 1)⁻¹ ∧
      ((t : ℂ) • (1 : Matrix α α ℂ), (t : ℂ) • (1 : Matrix β β ℂ), realign U) ∈ K := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hne_sdp (by linarith : S_sdp U < S_sdp U + ((n : ℝ) + 1)⁻¹)
    rcases ht_mem with ⟨_, XA, XB, hblk, hA, hB⟩
    refine ⟨t, ht_lt, ?_, ?_, XA, XB, hblk, hA, hB⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal]
  choose t ht_lt ht_K using hseq
  have ht_ge : ∀ n : ℕ, S_sdp U ≤ t n := by
    intro n
    rcases ht_K n with ⟨_, _, XA, XB, hblk, hA, hB⟩
    have ht_nn : 0 ≤ t n := by
      have h0 := trace_posSemidef_nonneg hA
      have h1 := trace_posSemidef_nonneg (partialTraceOut_posSemidef (fromBlocks_posSemidef_left hblk))
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero] at h0
      have hdA : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      nlinarith
    exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht_nn, XA, XB, hblk, hA, hB⟩
  have ht_tend : Filter.Tendsto t Filter.atTop (nhds (S_sdp U)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Filter.Tendsto (fun n : ℕ => S_sdp U + ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (S_sdp U)) by
        have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h1)
      ht_ge (fun n => le_of_lt (ht_lt n))
  have hp_mem : ((S_sdp U : ℂ) • (1 : Matrix α α ℂ), (S_sdp U : ℂ) • (1 : Matrix β β ℂ), realign U) ∈ K := by
    have htC : Filter.Tendsto (fun n => (t n : ℂ)) Filter.atTop (nhds (S_sdp U : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp ht_tend
    have ht1 : Filter.Tendsto (fun n => (t n : ℂ) • (1 : Matrix α α ℂ)) Filter.atTop
        (nhds ((S_sdp U : ℂ) • (1 : Matrix α α ℂ))) := htC.smul tendsto_const_nhds
    have ht2 : Filter.Tendsto (fun n => (t n : ℂ) • (1 : Matrix β β ℂ)) Filter.atTop
        (nhds ((S_sdp U : ℂ) • (1 : Matrix β β ℂ))) := htC.smul tendsto_const_nhds
    have ht3 : Filter.Tendsto (fun _ : ℕ => realign U) Filter.atTop (nhds (realign U)) :=
      tendsto_const_nhds
    exact hK_closed.mem_of_tendsto (ht1.prodMk_nhds (ht2.prodMk_nhds ht3))
      (Filter.Eventually.of_forall ht_K)
  rw [hstrong] at hp_mem
  exact hp_mem.2.2

private lemma choiMat_partialTransposeB_factor {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ)
    (sA : Matrix (α × α) (α × α) ℂ) (sB : Matrix (β × β) (β × β) ℂ)
    (K0 : Matrix (α × α) (β × β) ℂ)
    (hsA : sA.IsHermitian) (hsB : sB.IsHermitian)
    (hfact : realign U = sA * K0 * sB) :
    partialTransposeB (choiMat U) =
      kron sA sB * partialTransposeB (ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2)) *
      (kron sA sB)ᴴ := by
  rw [kron_conjTranspose, hsA.eq, hsB.eq]
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hU1 : choiVec U (a, b') = (sA * K0 * sB) a b' := congr_fun (congr_fun hfact a) b'
  have hU2 : choiVec U (a', b) = (sA * K0 * sB) a' b := congr_fun (congr_fun hfact a') b
  simp only [partialTransposeB, choiMat, ketbra, vecOuter, Matrix.of_apply, hU1, hU2,
    Matrix.mul_apply, kron]
  have hsplit : ∀ f : (α × α) × (β × β) → ℂ, ∑ x : (α × α) × (β × β), f x =
      ∑ p : α × α, ∑ q : β × β, f (p, q) := fun f => Fintype.sum_prod_type f
  rw [hsplit]; simp_rw [hsplit]
  have hsA_h : ∀ p q, sA p q = star (sA q p) := fun p q => by
    have h := congr_fun (congr_fun hsA.eq p) q
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hsB_h : ∀ p q, sB p q = star (sB q p) := fun p q => by
    have h := congr_fun (congr_fun hsB.eq p) q
    simpa [Matrix.conjTranspose_apply] using h.symm
  simp only [star_sum, star_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  let g : ((α × α) × (β × β)) → ((α × α) × (β × β)) → ℂ :=
    fun ⟨p, q⟩ ⟨p', q'⟩ =>
      sA a p * K0 p q' * sB q' b' * (star (sB q b) * (star (K0 p' q) * star (sA a' p')))
  calc ∑ q' : β × β, ∑ p : α × α, ∑ q : β × β, ∑ p' : α × α, g (p, q) (p', q')
      = ∑ q', ∑ p, ∑ p', ∑ q, g (p, q) (p', q') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q', ∑ p', ∑ p, ∑ q, g (p, q) (p', q') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p', ∑ q', ∑ p, ∑ q, g (p, q) (p', q') := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ =>
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          dsimp only [g]; rw [hsA_h p' a', hsB_h b q]; ring

private lemma choiMat_factor {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ)
    (sA : Matrix (α × α) (α × α) ℂ) (sB : Matrix (β × β) (β × β) ℂ)
    (K0 : Matrix (α × α) (β × β) ℂ)
    (hfact : realign U = sA * K0 * sB) :
    choiMat U =
      kron sA sBᵀ * ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2) * (kron sA sBᵀ)ᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hU1 : choiVec U (a, b) = (sA * K0 * sB) a b := congr_fun (congr_fun hfact a) b
  have hU2 : choiVec U (a', b') = (sA * K0 * sB) a' b' := congr_fun (congr_fun hfact a') b'
  simp only [choiMat, ketbra, vecOuter, Matrix.of_apply, hU1, hU2, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, kron, star_sum, star_mul]
  have hsplit : ∀ f : (α × α) × (β × β) → ℂ, ∑ x : (α × α) × (β × β), f x =
      ∑ p : α × α, ∑ q : β × β, f (p, q) := fun f => Fintype.sum_prod_type f
  rw [hsplit]; simp_rw [hsplit]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  let g : ((α × α) × (β × β)) → ((α × α) × (β × β)) → ℂ :=
    fun ⟨p, q⟩ ⟨p', q'⟩ =>
      sA a p * K0 p q * sB q b * (star (sB q' b') * (star (K0 p' q') * star (sA a' p')))
  calc ∑ q : β × β, ∑ p : α × α, ∑ q' : β × β, ∑ p' : α × α, g (p, q) (p', q')
      = ∑ q, ∑ p, ∑ p', ∑ q', g (p, q) (p', q') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q, ∑ p', ∑ p, ∑ q', g (p, q) (p', q') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p', ∑ q, ∑ p, ∑ q', g (p, q) (p', q') := Finset.sum_comm
    _ = ∑ p', ∑ q', ∑ p, ∑ q, g (p, q) (p', q') := by
          refine Finset.sum_congr rfl fun p' _ => ?_
          trans (∑ q, ∑ q', ∑ p, g (p, q) (p', q'))
          · refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q' _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ =>
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          dsimp only [g]; ring

set_option maxHeartbeats 800000 in
/-- **Optimal factorization extraction & partial-transpose sandwich (eqs. (7)–(8)):**
    From an optimal SDP point `(X_A, X_B)` attaining `S(U)`, there exists a contraction `K_0`
    (`K_0ᴴ K_0 ⪯ 1` and `K_0 K_0ᴴ ⪯ 1`) supported on `ran(X_A) × ran(X_B)` such that
    `U^Γ = X_A^{1/2} K_0 X_B^{1/2}`, `-(X_A ⊗ X_B) ⪯ J_U^{T_B} ⪯ X_A ⊗ X_B`, and
    `J_U ⪯ ‖K_0‖₂² (X_A ⊗ X_Bᵀ)`. -/
theorem exists_optimal_factorization {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (U : Matrix (α × β) (α × β) ℂ) :
    ∃ (XA : Matrix (α × α) (α × α) ℂ) (XB : Matrix (β × β) (β × β) ℂ)
      (hXA : XA.PosSemidef) (hXB : XB.PosSemidef)
      (K0 : Matrix (α × α) (β × β) ℂ),
      realign U = posSemidefSqrt hXA * K0 * posSemidefSqrt hXB ∧
      (1 - K0ᴴ * K0).PosSemidef ∧
      (1 - K0 * K0ᴴ).PosSemidef ∧
      ((S_param U : ℂ) • (1 : Matrix α α ℂ) - partialTraceOut XA).PosSemidef ∧
      ((S_param U : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut XB).PosSemidef ∧
      (kron XA XB - partialTransposeB (choiMat U)).PosSemidef ∧
      (kron XA XB + partialTransposeB (choiMat U)).PosSemidef ∧
      (((frobNormSq K0 : ℝ) : ℂ) • kron XA XBᵀ - choiMat U).PosSemidef ∧
      K0.rank ≤ (realign U).rank := by
  obtain ⟨_, XA, XB, hblk, hAtp, hBtp⟩ := prop_sdp_strong_duality_and_attainment U
  have hXA : XA.PosSemidef := fromBlocks_posSemidef_left hblk
  have hXB : XB.PosSemidef := fromBlocks_posSemidef_right hblk
  -- Define Moore-Penrose pseudoinverse square roots XA^+^{1/2}, XB^+^{1/2} via spectral theorem
  let pInvSqrtA : Matrix (α × α) (α × α) ℂ :=
    (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
      Matrix.diagonal (fun i =>
        if hXA.isHermitian.eigenvalues i = 0 then 0
        else (((Real.sqrt (hXA.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
      (star (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ))
  let pInvSqrtB : Matrix (β × β) (β × β) ℂ :=
    (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
      Matrix.diagonal (fun i =>
        if hXB.isHermitian.eigenvalues i = 0 then 0
        else (((Real.sqrt (hXB.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
      (star (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ))
  let K0 : Matrix (α × α) (β × β) ℂ := pInvSqrtA * realign U * pInvSqrtB
  have hpInvA_herm : pInvSqrtA.IsHermitian := by
    dsimp only [pInvSqrtA]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
      by_cases he : hXA.isHermitian.eigenvalues i = 0 <;>
        simp [he, Complex.star_def, Complex.conj_ofReal]
    · simp [h]
  have hpInvB_herm : pInvSqrtB.IsHermitian := by
    dsimp only [pInvSqrtB]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
      by_cases he : hXB.isHermitian.eigenvalues i = 0 <;>
        simp [he, Complex.star_def, Complex.conj_ofReal]
    · simp [h]
  -- Support projections PA = √XA * XA^+^{1/2} and PB = √XB * XB^+^{1/2}
  let PA : Matrix (α × α) (α × α) ℂ := posSemidefSqrt hXA * pInvSqrtA
  let PB : Matrix (β × β) (β × β) ℂ := pInvSqrtB * posSemidefSqrt hXB
  have hPA_diag : PA = (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
      Matrix.diagonal (fun i => if hXA.isHermitian.eigenvalues i = 0 then (0 : ℂ) else 1) *
      (star (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)) := by
    dsimp only [PA, posSemidefSqrt, pInvSqrtA]
    rw [unitary_diag_mul]
    congr 1; congr 1; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]
      by_cases he : hXA.isHermitian.eigenvalues i = 0
      · simp [he]
      · simp only [he, ↓reduceIte, ← Complex.ofReal_mul]
        have hpos : 0 < hXA.isHermitian.eigenvalues i := lt_of_le_of_ne (hXA.eigenvalues_nonneg i) (Ne.symm he)
        rw [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos)), Complex.ofReal_one]
    · simp [h]
  have hPB_diag : PB = (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
      Matrix.diagonal (fun i => if hXB.isHermitian.eigenvalues i = 0 then (0 : ℂ) else 1) *
      (star (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)) := by
    dsimp only [PB, posSemidefSqrt, pInvSqrtB]
    rw [unitary_diag_mul]
    congr 1; congr 1; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]
      by_cases he : hXB.isHermitian.eigenvalues i = 0
      · simp [he]
      · simp only [he, ↓reduceIte, ← Complex.ofReal_mul]
        have hpos : 0 < hXB.isHermitian.eigenvalues i := lt_of_le_of_ne (hXB.eigenvalues_nonneg i) (Ne.symm he)
        rw [inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos)), Complex.ofReal_one]
    · simp [h]
  -- Kernel property from block PSD: if XA *ᵥ x = 0 then (U^Γ)ᴴ *ᵥ x = 0, and if XB *ᵥ y = 0 then U^Γ *ᵥ y = 0
  have hkerA : ∀ x : α × α → ℂ, XA.mulVec x = 0 → (realign U)ᴴ.mulVec x = 0 := by
    intro x hx
    ext b
    by_contra hne
    let y : β × β → ℂ := fun b' => if b' = b then -(((realign U)ᴴ.mulVec x) b) else 0
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * 0 + 2 * t * (star x ⬝ᵥ (realign U).mulVec y).re +
        (star y ⬝ᵥ XB.mulVec y).re := by
      intro t
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 (Sum.elim ((t : ℂ) • x) y)
      have hre := (Complex.le_def.mp h0).1
      have hval : star (Sum.elim ((t : ℂ) • x) y) ⬝ᵥ
          (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).mulVec (Sum.elim ((t : ℂ) • x) y) =
          (t : ℂ) * (star x ⬝ᵥ (realign U).mulVec y + star (star x ⬝ᵥ (realign U).mulVec y)) +
          star y ⬝ᵥ XB.mulVec y := by
        have hmv : (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).mulVec (Sum.elim ((t : ℂ) • x) y) =
            Sum.elim ((realign U).mulVec y) ((t : ℂ) • (realign U)ᴴ.mulVec x + XB.mulVec y) := by
          rw [fromBlocks_mulVec_elim, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, smul_zero, zero_add]
        rw [hmv]
        simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, map_mul,
          Complex.conj_ofReal, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ a : α × α, (t : ℂ) * (starRingEnd ℂ) (x a) * (realign U).mulVec y a =
            (t : ℂ) * (star x ⬝ᵥ (realign U).mulVec y) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        have h2 : ∑ b' : β × β, (starRingEnd ℂ) (y b') * ((t : ℂ) * (realign U)ᴴ.mulVec x b') =
            (t : ℂ) * star (star x ⬝ᵥ (realign U).mulVec y) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
            Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
            RingHom.id_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by
            simp [mul_comm, mul_left_comm, mul_assoc]
        rw [h1, h2]; simp only [dotProduct, Pi.star_apply, Complex.star_def]; ring
      rw [hval] at hre
      have hsum_re : ((t : ℂ) * (star x ⬝ᵥ (realign U).mulVec y + star (star x ⬝ᵥ (realign U).mulVec y))).re =
          2 * t * (star x ⬝ᵥ (realign U).mulVec y).re := by
        simp [Complex.star_def, Complex.mul_re]; ring
      simp only [Complex.zero_re] at hre
      rw [Complex.add_re, hsum_re] at hre; linarith
    have hxy : (star x ⬝ᵥ (realign U).mulVec y).re = -‖((realign U)ᴴ.mulVec x) b‖ ^ 2 := by
      have h1 : star x ⬝ᵥ (realign U).mulVec y = star ((realign U)ᴴ.mulVec x) ⬝ᵥ y := by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ => by ring
      rw [h1]
      have hdot : star ((realign U)ᴴ.mulVec x) ⬝ᵥ y =
          -((‖((realign U)ᴴ.mulVec x) b‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, y, Pi.star_apply]
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, mul_neg, complex_star_mul_self, Complex.ofReal_pow]
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hdot, Complex.neg_re, Complex.ofReal_re]
    have hpos : 0 < ‖((realign U)ᴴ.mulVec x) b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hq := hquad (((star y ⬝ᵥ XB.mulVec y).re + 1) / (2 * ‖((realign U)ᴴ.mulVec x) b‖ ^ 2))
    rw [hxy] at hq
    have hne1 : ‖((realign U)ᴴ.mulVec x) b‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have : 2 * (((star y ⬝ᵥ XB.mulVec y).re + 1) / (2 * ‖((realign U)ᴴ.mulVec x) b‖ ^ 2)) *
        -‖((realign U)ᴴ.mulVec x) b‖ ^ 2 = -((star y ⬝ᵥ XB.mulVec y).re + 1) := by
      field_simp [hne1]
    linarith
  have hkerB : ∀ y : β × β → ℂ, XB.mulVec y = 0 → (realign U).mulVec y = 0 := by
    intro y hy
    ext a
    by_contra hne
    let x : α × α → ℂ := fun a' => if a' = a then -(((realign U).mulVec y) a) else 0
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (star x ⬝ᵥ (realign U).mulVec y).re +
        (star x ⬝ᵥ XA.mulVec x).re := by
      intro t
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 (Sum.elim x ((t : ℂ) • y))
      have hre := (Complex.le_def.mp h0).1
      have hval : star (Sum.elim x ((t : ℂ) • y)) ⬝ᵥ
          (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).mulVec (Sum.elim x ((t : ℂ) • y)) =
          star x ⬝ᵥ XA.mulVec x +
          (t : ℂ) * (star x ⬝ᵥ (realign U).mulVec y + star (star x ⬝ᵥ (realign U).mulVec y)) := by
        have hmv : (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).mulVec (Sum.elim x ((t : ℂ) • y)) =
            Sum.elim (XA.mulVec x + (t : ℂ) • (realign U).mulVec y) ((realign U)ᴴ.mulVec x) := by
          rw [fromBlocks_mulVec_elim, Matrix.mulVec_smul, Matrix.mulVec_smul, hy, smul_zero, add_zero]
        rw [hmv]
        simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, map_mul,
          Complex.conj_ofReal, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ a' : α × α, (starRingEnd ℂ) (x a') * ((t : ℂ) * (realign U).mulVec y a') =
            (t : ℂ) * (star x ⬝ᵥ (realign U).mulVec y) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => by ring
        have h2 : ∑ b' : β × β, (t : ℂ) * (starRingEnd ℂ) (y b') * (realign U)ᴴ.mulVec x b' =
            (t : ℂ) * star (star x ⬝ᵥ (realign U).mulVec y) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
            Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
            RingHom.id_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by
            simp [mul_comm, mul_left_comm, mul_assoc]
        rw [h1, h2]; simp only [dotProduct, Pi.star_apply, Complex.star_def]; ring
      rw [hval] at hre
      have hsum_re : ((t : ℂ) * (star x ⬝ᵥ (realign U).mulVec y + star (star x ⬝ᵥ (realign U).mulVec y))).re =
          2 * t * (star x ⬝ᵥ (realign U).mulVec y).re := by
        simp [Complex.star_def, Complex.mul_re]; ring
      simp only [Complex.zero_re] at hre
      rw [Complex.add_re, hsum_re] at hre; linarith
    have hxy : (star x ⬝ᵥ (realign U).mulVec y).re = -‖((realign U).mulVec y) a‖ ^ 2 := by
      have hdot : star x ⬝ᵥ (realign U).mulVec y = -((‖((realign U).mulVec y) a‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, x, Pi.star_apply]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, star_neg, neg_mul, complex_star_mul_self, Complex.ofReal_pow]
        · intro a' _ ha'; simp [ha']
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hdot, Complex.neg_re, Complex.ofReal_re]
    have hpos : 0 < ‖((realign U).mulVec y) a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hq := hquad (((star x ⬝ᵥ XA.mulVec x).re + 1) / (2 * ‖((realign U).mulVec y) a‖ ^ 2))
    rw [hxy] at hq
    have hne1 : ‖((realign U).mulVec y) a‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have : 2 * (((star x ⬝ᵥ XA.mulVec x).re + 1) / (2 * ‖((realign U).mulVec y) a‖ ^ 2)) *
        -‖((realign U).mulVec y) a‖ ^ 2 = -((star x ⬝ᵥ XA.mulVec x).re + 1) := by
      field_simp [hne1]
    linarith
  -- Deduce PA * realign U = realign U and realign U * PB = realign U
  have hPA_herm : PA.IsHermitian := by
    rw [hPA_diag, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.mul_assoc]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
      by_cases he : hXA.isHermitian.eigenvalues i = 0 <;> simp [he]
    · simp [h]
  have hPA_U : PA * realign U = realign U := by
    have hXA_1m : XA * (1 - PA) = 0 := by
      have hspec := hXA.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hU := Matrix.mem_unitaryGroup_iff.mp hXA.isHermitian.eigenvectorUnitary.prop
      have h1m : 1 - PA = (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun i => if hXA.isHermitian.eigenvalues i = 0 then (1 : ℂ) else 0) *
          (star (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)) := by
        rw [hPA_diag]
        have h1 : (1 : Matrix (α × α) (α × α) ℂ) = (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
            Matrix.diagonal (fun _ => (1 : ℂ)) * (star (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)) := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hU]
        conv_lhs => rw [h1]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
        by_cases h : i = j
        · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
          by_cases he : hXA.isHermitian.eigenvalues i = 0 <;> simp [he]
        · simp [h]
      rw [h1m]
      nth_rw 1 [hspec]
      rw [unitary_diag_mul]
      have hzero : Matrix.diagonal (fun i => (RCLike.ofReal (K := ℂ) ∘ hXA.isHermitian.eigenvalues) i *
          (if hXA.isHermitian.eigenvalues i = 0 then (1 : ℂ) else 0)) = 0 := by
        ext i j; by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Function.comp_apply,
            RCLike.ofReal_eq_complex_ofReal, Matrix.zero_apply]
          by_cases he : hXA.isHermitian.eigenvalues i = 0 <;> simp [he]
        · simp [h]
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    have hUh_1m : (realign U)ᴴ * (1 - PA) = 0 := by
      ext b a
      have hx : XA.mulVec (fun r => (1 - PA) r a) = 0 := by
        ext r; have h := congr_fun (congr_fun hXA_1m r) a
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
      have h0 := congr_fun (hkerA _ hx) b
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h0
    have h1m_U : (1 - PA) * realign U = 0 := by
      have h := congr_arg Matrix.conjTranspose hUh_1m
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hPA_herm.eq, Matrix.conjTranspose_zero] at h
      exact h
    rw [Matrix.sub_mul, Matrix.one_mul] at h1m_U
    exact (sub_eq_zero.mp h1m_U).symm
  have hU_PB : realign U * PB = realign U := by
    have hXB_1m : XB * (1 - PB) = 0 := by
      have hspec := hXB.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hU := Matrix.mem_unitaryGroup_iff.mp hXB.isHermitian.eigenvectorUnitary.prop
      have h1m : 1 - PB = (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun i => if hXB.isHermitian.eigenvalues i = 0 then (1 : ℂ) else 0) *
          (star (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)) := by
        rw [hPB_diag]
        have h1 : (1 : Matrix (β × β) (β × β) ℂ) = (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
            Matrix.diagonal (fun _ => (1 : ℂ)) * (star (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)) := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hU]
        conv_lhs => rw [h1]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
        by_cases h : i = j
        · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
          by_cases he : hXB.isHermitian.eigenvalues i = 0 <;> simp [he]
        · simp [h]
      rw [h1m]
      nth_rw 1 [hspec]
      rw [unitary_diag_mul]
      have hzero : Matrix.diagonal (fun i => (RCLike.ofReal (K := ℂ) ∘ hXB.isHermitian.eigenvalues) i *
          (if hXB.isHermitian.eigenvalues i = 0 then (1 : ℂ) else 0)) = 0 := by
        ext i j; by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Function.comp_apply,
            RCLike.ofReal_eq_complex_ofReal, Matrix.zero_apply]
          by_cases he : hXB.isHermitian.eigenvalues i = 0 <;> simp [he]
        · simp [h]
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    have hU_1m : realign U * (1 - PB) = 0 := by
      ext a b
      have hy : XB.mulVec (fun r => (1 - PB) r b) = 0 := by
        ext r; have h := congr_fun (congr_fun hXB_1m r) b
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
      have h0 := congr_fun (hkerB _ hy) a
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h0
    rw [Matrix.mul_sub, Matrix.mul_one] at hU_1m
    exact (sub_eq_zero.mp hU_1m).symm
  have hfact_eq : realign U = posSemidefSqrt hXA * K0 * posSemidefSqrt hXB := by
    dsimp only [K0]
    calc realign U = PA * realign U * PB := by rw [hPA_U, hU_PB]
      _ = posSemidefSqrt hXA * (pInvSqrtA * realign U * pInvSqrtB) * posSemidefSqrt hXB := by
          dsimp only [PA, PB]; simp only [Matrix.mul_assoc]
  -- Contraction identities: pInvSqrtA * XA * pInvSqrtA = PA ⪯ 1 and pInvSqrtB * XB * pInvSqrtB = PB ⪯ 1
  have hPXA : pInvSqrtA * XA * pInvSqrtA = PA := by
    rw [← posSemidefSqrt_mul_self hXA]
    have hcomm : pInvSqrtA * posSemidefSqrt hXA = PA := by
      dsimp only [pInvSqrtA, posSemidefSqrt]; rw [hPA_diag, unitary_diag_mul]
      congr 1; congr 1; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]
        by_cases he : hXA.isHermitian.eigenvalues i = 0
        · simp [he]
        · simp only [he, ↓reduceIte, ← Complex.ofReal_mul]
          have hpos : 0 < hXA.isHermitian.eigenvalues i := lt_of_le_of_ne (hXA.eigenvalues_nonneg i) (Ne.symm he)
          rw [inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos)), Complex.ofReal_one]
      · simp [h]
    have hPA_sq : PA * PA = PA := by
      rw [hPA_diag, unitary_diag_mul]
      congr 1; congr 1; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [h]
    calc pInvSqrtA * (posSemidefSqrt hXA * posSemidefSqrt hXA) * pInvSqrtA
        = (pInvSqrtA * posSemidefSqrt hXA) * (posSemidefSqrt hXA * pInvSqrtA) := by simp only [Matrix.mul_assoc]
      _ = PA * PA := by rw [hcomm]
      _ = PA := hPA_sq
  have hPXB : pInvSqrtB * XB * pInvSqrtB = PB := by
    rw [← posSemidefSqrt_mul_self hXB]
    have hcomm : posSemidefSqrt hXB * pInvSqrtB = PB := by
      dsimp only [pInvSqrtB, posSemidefSqrt]; rw [hPB_diag, unitary_diag_mul]
      congr 1; congr 1; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]
        by_cases he : hXB.isHermitian.eigenvalues i = 0
        · simp [he]
        · simp only [he, ↓reduceIte, ← Complex.ofReal_mul]
          have hpos : 0 < hXB.isHermitian.eigenvalues i := lt_of_le_of_ne (hXB.eigenvalues_nonneg i) (Ne.symm he)
          rw [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos)), Complex.ofReal_one]
      · simp [h]
    have hPB_sq : PB * PB = PB := by
      rw [hPB_diag, unitary_diag_mul]
      congr 1; congr 1; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [h]
    calc pInvSqrtB * (posSemidefSqrt hXB * posSemidefSqrt hXB) * pInvSqrtB
        = (pInvSqrtB * posSemidefSqrt hXB) * (posSemidefSqrt hXB * pInvSqrtB) := by simp only [Matrix.mul_assoc]
      _ = PB * PB := by rw [hcomm]
      _ = PB := hPB_sq
  have hPA_K0 : PA * K0 = K0 := by
    have hPA_p : PA * pInvSqrtA = pInvSqrtA := by
      rw [hPA_diag]; dsimp only [pInvSqrtA]; rw [unitary_diag_mul]
      congr 1; congr 1; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [h]
    dsimp only [K0]
    calc PA * (pInvSqrtA * realign U * pInvSqrtB)
        = (PA * pInvSqrtA) * realign U * pInvSqrtB := by simp only [Matrix.mul_assoc]
      _ = pInvSqrtA * realign U * pInvSqrtB := by rw [hPA_p]
  have hK0_PB : K0 * PB = K0 := by
    have hp_PB : pInvSqrtB * PB = pInvSqrtB := by
      rw [hPB_diag]; dsimp only [pInvSqrtB]; rw [unitary_diag_mul]
      congr 1; congr 1; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [h]
    dsimp only [K0]; rw [Matrix.mul_assoc, hp_PB]
  have h1_PA : (1 - PA).PosSemidef := by
    have h1m : 1 - PA = (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
        Matrix.diagonal (fun i => if hXA.isHermitian.eigenvalues i = 0 then (1 : ℂ) else 0) *
        (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
      have hU := Matrix.mem_unitaryGroup_iff.mp hXA.isHermitian.eigenvectorUnitary.prop
      rw [hPA_diag, Matrix.star_eq_conjTranspose]
      have h1 : (1 : Matrix (α × α) (α × α) ℂ) = (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun _ => (1 : ℂ)) * (hXA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hU]
      conv_lhs => rw [h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
        by_cases he : hXA.isHermitian.eigenvalues i = 0 <;> simp [he]
      · simp [h]
    rw [h1m]; apply posSemidef_mul_conj; rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs <;> simp
  have h1_PB : (1 - PB).PosSemidef := by
    have h1m : 1 - PB = (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
        Matrix.diagonal (fun i => if hXB.isHermitian.eigenvalues i = 0 then (1 : ℂ) else 0) *
        (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
      have hU := Matrix.mem_unitaryGroup_iff.mp hXB.isHermitian.eigenvectorUnitary.prop
      rw [hPB_diag, Matrix.star_eq_conjTranspose]
      have h1 : (1 : Matrix (β × β) (β × β) ℂ) = (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun _ => (1 : ℂ)) * (hXB.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hU]
      conv_lhs => rw [h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
        by_cases he : hXB.isHermitian.eigenvalues i = 0 <;> simp [he]
      · simp [h]
    rw [h1m]; apply posSemidef_mul_conj; rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs <;> simp
  -- Block PSD conjugated by diag(pInvSqrtA, pInvSqrtB) gives [[PA, K0], [K0ᴴ, PB]] ⪰ 0!
  have hblk_K0 : (Matrix.fromBlocks PA K0 K0ᴴ PB).PosSemidef := by
    have h := fromBlocks_posSemidef_conj_diag pInvSqrtA pInvSqrtB hpInvA_herm hpInvB_herm
      XA (realign U) XB hblk
    rwa [hPXA, hPXB] at h
  have hK0_contr1 : (1 - K0ᴴ * K0).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], fun y => ?_⟩
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk_K0).2 (Sum.elim (-(K0.mulVec y)) y)
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1_PB).2 y
    have hval : star (Sum.elim (-(K0.mulVec y)) y) ⬝ᵥ
        (Matrix.fromBlocks PA K0 K0ᴴ PB).mulVec (Sum.elim (-(K0.mulVec y)) y) =
        star y ⬝ᵥ (PB - K0ᴴ * K0).mulVec y := by
      have hmv : (Matrix.fromBlocks PA K0 K0ᴴ PB).mulVec (Sum.elim (-(K0.mulVec y)) y) =
          Sum.elim (0 : α × α → ℂ) (PB.mulVec y - (K0ᴴ * K0).mulVec y) := by
        rw [fromBlocks_mulVec_elim, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hPA_K0,
          neg_add_cancel, Matrix.mulVec_neg, Matrix.mulVec_mulVec, neg_add_eq_sub]
      rw [hmv, Matrix.sub_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hval] at h0
    have hsum : star y ⬝ᵥ (1 - K0ᴴ * K0).mulVec y =
        star y ⬝ᵥ (1 - PB).mulVec y + star y ⬝ᵥ (PB - K0ᴴ * K0).mulVec y := by
      simp [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsum]; exact add_nonneg h1 h0
  have hK0_contr2 : (1 - K0 * K0ᴴ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], fun x => ?_⟩
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk_K0).2 (Sum.elim x (-(K0ᴴ.mulVec x)))
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1_PA).2 x
    have hPB_K0h : PB * K0ᴴ = K0ᴴ := by
      have h := congr_arg Matrix.conjTranspose hK0_PB
      have hPB_herm : PB.IsHermitian := by
        rw [hPB_diag, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
          Matrix.mul_assoc]
        congr 2; ext i j
        by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
          by_cases he : hXB.isHermitian.eigenvalues i = 0 <;> simp [he]
        · simp [h]
      rwa [Matrix.conjTranspose_mul, hPB_herm.eq] at h
    have hval : star (Sum.elim x (-(K0ᴴ.mulVec x))) ⬝ᵥ
        (Matrix.fromBlocks PA K0 K0ᴴ PB).mulVec (Sum.elim x (-(K0ᴴ.mulVec x))) =
        star x ⬝ᵥ (PA - K0 * K0ᴴ).mulVec x := by
      have hmv : (Matrix.fromBlocks PA K0 K0ᴴ PB).mulVec (Sum.elim x (-(K0ᴴ.mulVec x))) =
          Sum.elim (PA.mulVec x - (K0 * K0ᴴ).mulVec x) (0 : β × β → ℂ) := by
        rw [fromBlocks_mulVec_elim, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_neg,
          Matrix.mulVec_mulVec, hPB_K0h, add_neg_cancel, ← sub_eq_add_neg]
      rw [hmv, Matrix.sub_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hval] at h0
    have hsum : star x ⬝ᵥ (1 - K0 * K0ᴴ).mulVec x =
        star x ⬝ᵥ (1 - PA).mulVec x + star x ⬝ᵥ (PA - K0 * K0ᴴ).mulVec x := by
      simp [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsum]; exact add_nonneg h1 h0
  -- Exact partial-transpose factorization: J_U^{T_B} = (√XA ⊗ √XB) (|vec K0⟩⟨vec K0|)^{T_B} (√XA ⊗ √XB)
  let sA := posSemidefSqrt hXA
  let sB := posSemidefSqrt hXB
  have hJtb_eq : partialTransposeB (choiMat U) =
      kron sA sB * partialTransposeB (ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2)) *
      (kron sA sB)ᴴ :=
    choiMat_partialTransposeB_factor U sA sB K0 (posSemidefSqrt_isHermitian hXA)
      (posSemidefSqrt_isHermitian hXB) hfact_eq
  -- Both (1 - K^{T_B}) and (1 + K^{T_B}) are PSD
  have h1_sub_K : (1 - partialTransposeB (ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2))).PosSemidef :=
    contraction_ketbra_partialTransposeB_le_one hK0_contr2
  have h1_add_K : (1 + partialTransposeB (ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2))).PosSemidef :=
    contraction_ketbra_partialTransposeB_ge_neg_one hK0_contr2
  have hsand_sub : (kron XA XB - partialTransposeB (choiMat U)).PosSemidef := by
    have heq : kron XA XB - partialTransposeB (choiMat U) =
        kron sA sB * (1 - partialTransposeB (ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2))) *
        (kron sA sB)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hJtb_eq, kron_conjTranspose,
        (posSemidefSqrt_isHermitian hXA).eq, (posSemidefSqrt_isHermitian hXB).eq,
        kron_mul, posSemidefSqrt_mul_self hXA, posSemidefSqrt_mul_self hXB]
    rw [heq]; exact posSemidef_mul_conj h1_sub_K _
  have hsand_add : (kron XA XB + partialTransposeB (choiMat U)).PosSemidef := by
    have heq : kron XA XB + partialTransposeB (choiMat U) =
        kron sA sB * (1 + partialTransposeB (ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2))) *
        (kron sA sB)ᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← hJtb_eq, kron_conjTranspose,
        (posSemidefSqrt_isHermitian hXA).eq, (posSemidefSqrt_isHermitian hXB).eq,
        kron_mul, posSemidefSqrt_mul_self hXA, posSemidefSqrt_mul_self hXB]
    rw [heq]; exact posSemidef_mul_conj h1_add_K _
  have hJ_le_beta : (((frobNormSq K0 : ℝ) : ℂ) • kron XA XBᵀ - choiMat U).PosSemidef := by
    -- choiMat U = (kron sA sBᵀ) * ketbra (vec K0) * (kron sA sBᵀ)ᴴ and ketbra (vec K0) ⪯ ‖K0‖₂² • 1
    have hJU_eq : choiMat U =
        kron sA sBᵀ * ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2) * (kron sA sBᵀ)ᴴ :=
      choiMat_factor U sA sB K0 hfact_eq
    have hket_le : (((frobNormSq K0 : ℝ) : ℂ) • (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) -
        ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, (ketbra_isHermitian _).eq, Complex.star_def, Complex.conj_ofReal],
        fun x => ?_⟩
      let v : (α × α) × (β × β) → ℂ := fun p => K0 p.1 p.2
      have hq : star x ⬝ᵥ (ketbra v).mulVec x = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : star x ⬝ᵥ (ketbra v).mulVec x = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, ketbra, vecOuter, Matrix.of_apply, Pi.star_apply,
            star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        rw [h1, complex_star_mul_self, Complex.ofReal_pow]
      have hcs : ‖star v ⬝ᵥ x‖ ^ 2 ≤ frobNormSq K0 * ∑ p : (α × α) × (β × β), ‖x p‖ ^ 2 := by
        have h1 : ‖star v ⬝ᵥ x‖ ≤ ∑ p : (α × α) × (β × β), ‖v p‖ * ‖x p‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p _ => by
            simp only [Pi.star_apply]; rw [norm_mul, norm_star])
        have h2 := le_trans h1 (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => ‖v p‖) (fun p => ‖x p‖))
        have hv2 : ∑ p : (α × α) × (β × β), ‖v p‖ ^ 2 = frobNormSq K0 := by
          simp [frobNormSq, v, Fintype.sum_prod_type]
        rw [hv2] at h2
        calc ‖star v ⬝ᵥ x‖ ^ 2
            ≤ (Real.sqrt (frobNormSq K0) * Real.sqrt (∑ p, ‖x p‖ ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h2 2
          _ = frobNormSq K0 * ∑ p, ‖x p‖ ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg K0),
                  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hxx : star x ⬝ᵥ x = ((∑ p : (α × α) × (β × β), ‖x p‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
        exact Finset.sum_congr rfl fun _ _ => complex_star_mul_self _
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        hxx, hq, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact Complex.zero_le_real.mpr (sub_nonneg.mpr hcs)
    have hconj : (((frobNormSq K0 : ℝ) : ℂ) • kron XA XBᵀ - choiMat U) =
        kron sA sBᵀ * (((frobNormSq K0 : ℝ) : ℂ) • 1 -
          ketbra (fun p : (α × α) × (β × β) => K0 p.1 p.2)) * (kron sA sBᵀ)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← hJU_eq]
      congr 2
      rw [kron_conjTranspose, (posSemidefSqrt_isHermitian hXA).eq]
      have hsBt : (sBᵀ)ᴴ = sBᵀ := by
        ext p q; have h := congr_fun (congr_fun (posSemidefSqrt_isHermitian hXB).eq q) p
        simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
      rw [hsBt, kron_mul, posSemidefSqrt_mul_self hXA]
      congr 1
      have : sBᵀ * sBᵀ = (sB * sB)ᵀ := (Matrix.transpose_mul sB sB).symm
      rw [this, posSemidefSqrt_mul_self hXB]
    rw [hconj]; exact posSemidef_mul_conj hket_le _
  have hK0_rank : K0.rank ≤ (realign U).rank :=
    le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  exact ⟨XA, XB, hXA, hXB, K0, hfact_eq, hK0_contr1, hK0_contr2, hAtp, hBtp, hsand_sub, hsand_add,
    hJ_le_beta, hK0_rank⟩

/-- Tensor product of two bipartite unitaries `U` on `α₁ × β₁` and `V` on `α₂ × β₂`,
    grouped as `(α₁ × α₂) × (β₁ × β₂)`. -/
def tensorBipUnitary {α₁ β₁ α₂ β₂ : Type*}
    (U : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (V : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    Matrix ((α₁ × α₂) × (β₁ × β₂)) ((α₁ × α₂) × (β₁ × β₂)) ℂ :=
  Matrix.of fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ =>
    U (a₁, b₁) (a₁', b₁') * V (a₂, b₂) (a₂', b₂')

/-- **Proposition 1(a) (Exact multiplicativity):**
    `S(U ⊗ V) = S(U) · S(V)` for any bipartite unitaries `U, V`. -/
theorem prop_sdp_multiplicativity {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Nonempty α₁] [Fintype β₁] [DecidableEq β₁] [Nonempty β₁]
    [Fintype α₂] [DecidableEq α₂] [Nonempty α₂] [Fintype β₂] [DecidableEq β₂] [Nonempty β₂]
    (U : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (V : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    S_param (tensorBipUnitary U V) = S_param U * S_param V := by
  let eA : ((α₁ × α₂) × (α₁ × α₂)) ≃ ((α₁ × α₁) × (α₂ × α₂)) :=
    { toFun := fun ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩ => ((a₁, a₁'), (a₂, a₂'))
      invFun := fun ⟨⟨a₁, a₁'⟩, ⟨a₂, a₂'⟩⟩ => ((a₁, a₂), (a₁', a₂'))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let eB : ((β₁ × β₂) × (β₁ × β₂)) ≃ ((β₁ × β₁) × (β₂ × β₂)) :=
    { toFun := fun ⟨⟨b₁, b₂⟩, ⟨b₁', b₂'⟩⟩ => ((b₁, b₁'), (b₂, b₂'))
      invFun := fun ⟨⟨b₁, b₁'⟩, ⟨b₂, b₂'⟩⟩ => ((b₁, b₂), (b₁', b₂'))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hrealign_eq : realign (tensorBipUnitary U V) =
      (kron (realign U) (realign V)).submatrix eA eB := by
    ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩ ⟨⟨b₁, b₂⟩, ⟨b₁', b₂'⟩⟩
    rfl
  apply le_antisymm
  · -- Upper bound: S(U ⊗ V) ≤ S(U) * S(V) by tensoring optimal SDP factorizations!
    rw [← (prop_sdp_strong_duality_and_attainment (tensorBipUnitary U V)).1]
    obtain ⟨_, XA1, XB1, hblk1, hA1, hB1⟩ := prop_sdp_strong_duality_and_attainment U
    obtain ⟨_, XA2, XB2, hblk2, hA2, hB2⟩ := prop_sdp_strong_duality_and_attainment V
    obtain ⟨m1, L1, R1, hLR1, hXA1, hXB1⟩ := fromBlocks_gram_factorization hblk1
    obtain ⟨m2, L2, R2, hLR2, hXA2, hXB2⟩ := fromBlocks_gram_factorization hblk2
    let eM : (Fin m1 × Fin m2) ≃ Fin (m1 * m2) := finProdFinEquiv
    let L : Matrix ((α₁ × α₂) × (α₁ × α₂)) (Fin (m1 * m2)) ℂ :=
      Matrix.of fun a j => kron L1 L2 (eA a) (eM.symm j)
    let R : Matrix (Fin (m1 * m2)) ((β₁ × β₂) × (β₁ × β₂)) ℂ :=
      Matrix.of fun j b => kron R1 R2 (eM.symm j) (eB b)
    have hLR : realign (tensorBipUnitary U V) = L * R := by
      rw [hrealign_eq, hLR1, hLR2, ← kron_mul]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, L, R, Matrix.of_apply]
      exact (Equiv.sum_comp eM.symm (fun p => kron L1 L2 (eA a) p * kron R1 R2 p (eB b))).symm
    have hXA_eq : L * Lᴴ = (kron XA1 XA2).submatrix eA eA := by
      rw [hXA1, hXA2, ← kron_mul, ← kron_conjTranspose]
      ext a a'
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply]
      exact Equiv.sum_comp eM.symm (fun p => kron L1 L2 (eA a) p * star (kron L1 L2 (eA a') p))
    have hXB_eq : Rᴴ * R = (kron XB1 XB2).submatrix eB eB := by
      rw [hXB1, hXB2, ← kron_mul, ← kron_conjTranspose]
      ext b b'
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, R, Matrix.of_apply]
      exact Equiv.sum_comp eM.symm (fun p => star (kron R1 R2 p (eB b)) * kron R1 R2 p (eB b'))
    have hblk := fromBlocks_posSemidef_of_factorization L R
    rw [← hLR, hXA_eq, hXB_eq] at hblk
    have hptA : partialTraceOut ((kron XA1 XA2).submatrix eA eA) =
        kron (partialTraceOut XA1) (partialTraceOut XA2) := by
      ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
      simp only [partialTraceOut, Matrix.submatrix_apply, eA, Equiv.coe_fn_mk, kron, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun o₁ _ => (Finset.mul_sum _ _ _).symm
    have hptB : partialTraceOut ((kron XB1 XB2).submatrix eB eB) =
        kron (partialTraceOut XB1) (partialTraceOut XB2) := by
      ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
      simp only [partialTraceOut, Matrix.submatrix_apply, eB, Equiv.coe_fn_mk, kron, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun o₁ _ => (Finset.mul_sum _ _ _).symm
    have hAtp : (((S_param U * S_param V : ℝ) : ℂ) • (1 : Matrix (α₁ × α₂) (α₁ × α₂) ℂ) -
        partialTraceOut ((kron XA1 XA2).submatrix eA eA)).PosSemidef := by
      rw [hptA]
      have hsplit : ((S_param U * S_param V : ℝ) : ℂ) • (1 : Matrix (α₁ × α₂) (α₁ × α₂) ℂ) -
          kron (partialTraceOut XA1) (partialTraceOut XA2) =
          kron ((S_param U : ℂ) • 1 - partialTraceOut XA1) ((S_param V : ℂ) • 1) +
          kron (partialTraceOut XA1) ((S_param V : ℂ) • 1 - partialTraceOut XA2) := by
        ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
        by_cases h1 : a₁ = a₁' <;> by_cases h2 : a₂ = a₂' <;>
          simp [kron, Matrix.one_apply, h1, h2] <;> ring
      rw [hsplit]
      exact (kron_posSemidef hA1 (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (S_param_nonneg V)))).add
        (kron_posSemidef (partialTraceOut_posSemidef (fromBlocks_posSemidef_left hblk1)) hA2)
    have hBtp : (((S_param U * S_param V : ℝ) : ℂ) • (1 : Matrix (β₁ × β₂) (β₁ × β₂) ℂ) -
        partialTraceOut ((kron XB1 XB2).submatrix eB eB)).PosSemidef := by
      rw [hptB]
      have hsplit : ((S_param U * S_param V : ℝ) : ℂ) • (1 : Matrix (β₁ × β₂) (β₁ × β₂) ℂ) -
          kron (partialTraceOut XB1) (partialTraceOut XB2) =
          kron ((S_param U : ℂ) • 1 - partialTraceOut XB1) ((S_param V : ℂ) • 1) +
          kron (partialTraceOut XB1) ((S_param V : ℂ) • 1 - partialTraceOut XB2) := by
        ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
        by_cases h1 : b₁ = b₁' <;> by_cases h2 : b₂ = b₂' <;>
          simp [kron, Matrix.one_apply, h1, h2] <;> ring
      rw [hsplit]
      exact (kron_posSemidef hB1 (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (S_param_nonneg V)))).add
        (kron_posSemidef (partialTraceOut_posSemidef (fromBlocks_posSemidef_right hblk1)) hB2)
    exact csInf_le ⟨0, fun _ h => h.1⟩
      ⟨mul_nonneg (S_param_nonneg U) (S_param_nonneg V),
        (kron XA1 XA2).submatrix eA eA, (kron XB1 XB2).submatrix eB eB, hblk, hAtp, hBtp⟩
  · -- Lower bound: S(U) * S(V) ≤ S(U ⊗ V) via product density matrices ρA₁ ⊗ ρA₂ and ρB₁ ⊗ ρB₂!
    have hprod : ∀ (ρA1 : Matrix α₁ α₁ ℂ) (ρB1 : Matrix β₁ β₁ ℂ)
        (hA1 : IsDensityMatrix ρA1) (hB1 : IsDensityMatrix ρB1)
        (ρA2 : Matrix α₂ α₂ ℂ) (ρB2 : Matrix β₂ β₂ ℂ)
        (hA2 : IsDensityMatrix ρA2) (hB2 : IsDensityMatrix ρB2),
        traceNorm (kron (posSemidefSqrt hA1.1) (1 : Matrix α₁ α₁ ℂ) * realign U * kron (posSemidefSqrt hB1.1) (1 : Matrix β₁ β₁ ℂ)) *
        traceNorm (kron (posSemidefSqrt hA2.1) (1 : Matrix α₂ α₂ ℂ) * realign V * kron (posSemidefSqrt hB2.1) (1 : Matrix β₂ β₂ ℂ)) ≤
        S_param (tensorBipUnitary U V) := by
      intro ρA1 ρB1 hA1 hB1 ρA2 ρB2 hA2 hB2
      let ρA := kron ρA1 ρA2
      let ρB := kron ρB1 ρB2
      have hρA : IsDensityMatrix ρA :=
        ⟨kron_posSemidef hA1.1 hA2.1, by rw [kron_trace, hA1.2, hA2.2, mul_one]⟩
      have hρB : IsDensityMatrix ρB :=
        ⟨kron_posSemidef hB1.1 hB2.1, by rw [kron_trace, hB1.2, hB2.2, mul_one]⟩
      have hmem := le_csSup (S_param_bddAbove (tensorBipUnitary U V)) ⟨ρA, ρB, hρA, hρB, rfl⟩
      -- Compare traceNorm via contraction: take W1, W2 attaining traceNorm of M1, M2!
      let M1 := kron (posSemidefSqrt hA1.1) (1 : Matrix α₁ α₁ ℂ) * realign U *
          kron (posSemidefSqrt hB1.1) (1 : Matrix β₁ β₁ ℂ)
      let M2 := kron (posSemidefSqrt hA2.1) (1 : Matrix α₂ α₂ ℂ) * realign V *
          kron (posSemidefSqrt hB2.1) (1 : Matrix β₂ β₂ ℂ)
      let M := kron (posSemidefSqrt hρA.1) (1 : Matrix (α₁ × α₂) (α₁ × α₂) ℂ) *
          realign (tensorBipUnitary U V) * kron (posSemidefSqrt hρB.1) (1 : Matrix (β₁ × β₂) (β₁ × β₂) ℂ)
      have htn_eq : traceNorm M = traceNorm (kron M1 M2) := by
        let M' := kron (kron (posSemidefSqrt hA1.1) (posSemidefSqrt hA2.1)) (1 : Matrix (α₁ × α₂) (α₁ × α₂) ℂ) *
            realign (tensorBipUnitary U V) * kron (posSemidefSqrt hρB.1) (1 : Matrix (β₁ × β₂) (β₁ × β₂) ℂ)
        let M'' := kron (kron (posSemidefSqrt hA1.1) (posSemidefSqrt hA2.1)) (1 : Matrix (α₁ × α₂) (α₁ × α₂) ℂ) *
            realign (tensorBipUnitary U V) *
            kron (kron (posSemidefSqrt hB1.1) (posSemidefSqrt hB2.1)) (1 : Matrix (β₁ × β₂) (β₁ × β₂) ℂ)
        have h1 : traceNorm M = traceNorm M' := by
          apply traceNorm_eq_of_conjTranspose_mul_eq
          dsimp only [M, M']
          have hAsq : (kron (posSemidefSqrt hρA.1) (1 : Matrix (α₁ × α₂) (α₁ × α₂) ℂ))ᴴ *
              kron (posSemidefSqrt hρA.1) 1 =
              (kron (kron (posSemidefSqrt hA1.1) (posSemidefSqrt hA2.1)) 1)ᴴ *
              kron (kron (posSemidefSqrt hA1.1) (posSemidefSqrt hA2.1)) 1 := by
            rw [kron_conjTranspose, kron_conjTranspose, kron_conjTranspose, Matrix.conjTranspose_one,
              (posSemidefSqrt_isHermitian hρA.1).eq, (posSemidefSqrt_isHermitian hA1.1).eq,
              (posSemidefSqrt_isHermitian hA2.1).eq, kron_mul, kron_mul, kron_mul,
              posSemidefSqrt_mul_self hρA.1, posSemidefSqrt_mul_self hA1.1,
              posSemidefSqrt_mul_self hA2.1, Matrix.one_mul]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (kron (posSemidefSqrt hρA.1) 1)ᴴ, hAsq]
          simp only [Matrix.mul_assoc]
        have h2 : traceNorm M' = traceNorm M'' := by
          rw [← traceNorm_conjTranspose M', ← traceNorm_conjTranspose M'']
          apply traceNorm_eq_of_conjTranspose_mul_eq
          dsimp only [M', M'']
          have hBsq : kron (posSemidefSqrt hρB.1) (1 : Matrix (β₁ × β₂) (β₁ × β₂) ℂ) *
              (kron (posSemidefSqrt hρB.1) 1)ᴴ =
              kron (kron (posSemidefSqrt hB1.1) (posSemidefSqrt hB2.1)) 1 *
              (kron (kron (posSemidefSqrt hB1.1) (posSemidefSqrt hB2.1)) 1)ᴴ := by
            rw [kron_conjTranspose, kron_conjTranspose, kron_conjTranspose, Matrix.conjTranspose_one,
              (posSemidefSqrt_isHermitian hρB.1).eq, (posSemidefSqrt_isHermitian hB1.1).eq,
              (posSemidefSqrt_isHermitian hB2.1).eq, kron_mul, kron_mul, kron_mul,
              posSemidefSqrt_mul_self hρB.1, posSemidefSqrt_mul_self hB1.1,
              posSemidefSqrt_mul_self hB2.1, Matrix.one_mul]
          simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (kron (posSemidefSqrt hρB.1) 1), hBsq]
          simp only [Matrix.mul_assoc]
        have h3 : M'' = (kron M1 M2).submatrix eA eB := by
          dsimp only [M'', M1, M2]
          rw [hrealign_eq]
          ext ⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩ ⟨⟨b₁, b₂⟩, ⟨b₁', b₂'⟩⟩
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, kron, Matrix.of_apply,
            Matrix.one_apply, eA, eB, Equiv.coe_fn_mk, Fintype.sum_prod_type, Prod.mk.injEq]
          -- Both sides expand to ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, √ρA1 a₁ x₁ * √ρA2 a₂ x₂ * U (a₁', b₁') (x₁, y₁) * V (a₂', b₂') (x₂, y₂) * √ρB1 y₁ b₁ * √ρB2 y₂ b₂
          have hL1 : ∀ y₁ y₂ y₁' y₂',
              ∑ x₁ : α₁, ∑ x₂ : α₂, ∑ x₁' : α₁, ∑ x₂' : α₂,
                posSemidefSqrt hA1.1 a₁ x₁ * posSemidefSqrt hA2.1 a₂ x₂ *
                (if a₁' = x₁' ∧ a₂' = x₂' then (1 : ℂ) else 0) *
                (realign U (x₁, x₁') (y₁, y₁') * realign V (x₂, x₂') (y₂, y₂')) =
              (∑ x₁ : α₁, posSemidefSqrt hA1.1 a₁ x₁ * realign U (x₁, a₁') (y₁, y₁')) *
              (∑ x₂ : α₂, posSemidefSqrt hA2.1 a₂ x₂ * realign V (x₂, a₂') (y₂, y₂')) := by
            intro y₁ y₂ y₁' y₂'
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_eq_single a₁']
            · rw [Finset.sum_eq_single a₂']
              · simp; ring
              · intro x₂' _ h; simp [Ne.symm h]
              · intro h; exact absurd (Finset.mem_univ a₂') h
            · intro x₁' _ h; exact Finset.sum_eq_zero fun x₂' _ => by simp [Ne.symm h]
            · intro h; exact absurd (Finset.mem_univ a₁') h
          simp_rw [hL1]
          have hL2 : ∑ y₁ : β₁, ∑ y₂ : β₂, ∑ y₁' : β₁, ∑ y₂' : β₂,
              ((∑ x₁ : α₁, posSemidefSqrt hA1.1 a₁ x₁ * realign U (x₁, a₁') (y₁, y₁')) *
               (∑ x₂ : α₂, posSemidefSqrt hA2.1 a₂ x₂ * realign V (x₂, a₂') (y₂, y₂'))) *
              (posSemidefSqrt hB1.1 y₁ b₁ * posSemidefSqrt hB2.1 y₂ b₂ *
               (if y₁' = b₁' ∧ y₂' = b₂' then (1 : ℂ) else 0)) =
              (∑ y₁ : β₁, (∑ x₁ : α₁, posSemidefSqrt hA1.1 a₁ x₁ * realign U (x₁, a₁') (y₁, b₁')) *
                posSemidefSqrt hB1.1 y₁ b₁) *
              (∑ y₂ : β₂, (∑ x₂ : α₂, posSemidefSqrt hA2.1 a₂ x₂ * realign V (x₂, a₂') (y₂, b₂')) *
                posSemidefSqrt hB2.1 y₂ b₂) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [Finset.sum_eq_single b₁']
            · rw [Finset.sum_eq_single b₂']
              · simp; ring
              · intro y₂' _ h; simp [h]
              · intro h; exact absurd (Finset.mem_univ b₂') h
            · intro y₁' _ h; exact Finset.sum_eq_zero fun y₂' _ => by simp [h]
            · intro h; exact absurd (Finset.mem_univ b₁') h
          rw [hL2]
          congr 1
          · refine (Finset.sum_congr rfl fun y₁ _ => ?_).symm
            rw [Finset.sum_eq_single b₁']
            · simp only [↓reduceIte, mul_one]; congr 1
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.sum_eq_single a₁']
              · simp
              · intro x₁' _ h; simp [Ne.symm h]
              · intro h; exact absurd (Finset.mem_univ a₁') h
            · intro y₁' _ h; simp [h]
            · intro h; exact absurd (Finset.mem_univ b₁') h
          · refine (Finset.sum_congr rfl fun y₂ _ => ?_).symm
            rw [Finset.sum_eq_single b₂']
            · simp only [↓reduceIte, mul_one]; congr 1
              refine Finset.sum_congr rfl fun x₂ _ => ?_
              rw [Finset.sum_eq_single a₂']
              · simp
              · intro x₂' _ h; simp [Ne.symm h]
              · intro h; exact absurd (Finset.mem_univ a₂') h
            · intro y₂' _ h; simp [h]
            · intro h; exact absurd (Finset.mem_univ b₂') h
        rw [h1, h2, h3, traceNorm_submatrix eA eB (kron M1 M2)]
      exact le_trans (traceNorm_kron_ge M1 M2) (htn_eq ▸ hmem)
    -- Take sSup over ρA1, ρB1 then ρA2, ρB2
    have hneU : { v : ℝ | ∃ (ρA : Matrix α₁ α₁ ℂ) (ρB : Matrix β₁ β₁ ℂ)
        (hA : IsDensityMatrix ρA) (hB : IsDensityMatrix ρB),
        v = traceNorm (kron (posSemidefSqrt hA.1) (1 : Matrix α₁ α₁ ℂ) * realign U *
          kron (posSemidefSqrt hB.1) (1 : Matrix β₁ β₁ ℂ)) }.Nonempty := by
      let a0 := Classical.arbitrary α₁; let b0 := Classical.arbitrary β₁
      let eA : α₁ → ℂ := fun a => if a = a0 then 1 else 0
      let eB : β₁ → ℂ := fun b => if b = b0 then 1 else 0
      exact ⟨_, ketbra eA, ketbra eB,
        ⟨ketbra_posSemidef eA, by rw [trace_ketbra, Finset.sum_eq_single a0] <;> simp [eA]⟩,
        ⟨ketbra_posSemidef eB, by rw [trace_ketbra, Finset.sum_eq_single b0] <;> simp [eB]⟩, rfl⟩
    have hneV : { v : ℝ | ∃ (ρA : Matrix α₂ α₂ ℂ) (ρB : Matrix β₂ β₂ ℂ)
        (hA : IsDensityMatrix ρA) (hB : IsDensityMatrix ρB),
        v = traceNorm (kron (posSemidefSqrt hA.1) (1 : Matrix α₂ α₂ ℂ) * realign V *
          kron (posSemidefSqrt hB.1) (1 : Matrix β₂ β₂ ℂ)) }.Nonempty := by
      let a0 := Classical.arbitrary α₂; let b0 := Classical.arbitrary β₂
      let eA : α₂ → ℂ := fun a => if a = a0 then 1 else 0
      let eB : β₂ → ℂ := fun b => if b = b0 then 1 else 0
      exact ⟨_, ketbra eA, ketbra eB,
        ⟨ketbra_posSemidef eA, by rw [trace_ketbra, Finset.sum_eq_single a0] <;> simp [eA]⟩,
        ⟨ketbra_posSemidef eB, by rw [trace_ketbra, Finset.sum_eq_single b0] <;> simp [eB]⟩, rfl⟩
    by_cases hV0 : S_param V = 0
    · rw [hV0, mul_zero]; exact S_param_nonneg _
    · have hVpos : 0 < S_param V := lt_of_le_of_ne (S_param_nonneg V) (Ne.symm hV0)
      rw [← le_div_iff₀ hVpos]
      apply csSup_le hneU
      rintro vU ⟨ρA1, ρB1, hA1, hB1, rfl⟩
      rw [le_div_iff₀ hVpos]
      by_cases hvU0 : traceNorm (kron (posSemidefSqrt hA1.1) (1 : Matrix α₁ α₁ ℂ) * realign U *
          kron (posSemidefSqrt hB1.1) (1 : Matrix β₁ β₁ ℂ)) = 0
      · rw [hvU0, zero_mul]; exact S_param_nonneg _
      · have hvUpos : 0 < traceNorm (kron (posSemidefSqrt hA1.1) (1 : Matrix α₁ α₁ ℂ) * realign U *
            kron (posSemidefSqrt hB1.1) (1 : Matrix β₁ β₁ ℂ)) :=
          lt_of_le_of_ne (traceNorm_nonneg _) (Ne.symm hvU0)
        rw [mul_comm, ← le_div_iff₀ hvUpos]
        apply csSup_le hneV
        rintro vV ⟨ρA2, ρB2, hA2, hB2, rfl⟩
        rw [le_div_iff₀ hvUpos, mul_comm]
        exact hprod ρA1 ρB1 hA1 hB1 ρA2 ρB2 hA2 hB2

set_option maxHeartbeats 800000 in
/-- **Proposition 1(b) (Diamond-norm / Campbell logarithmic-negativity identity):**
    `‖T_B ∘ U ∘ T_B‖_◇ = S(U)² = (L_e(U) + 1) / 2`. -/
theorem prop_sdp_diamond_norm {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) :
    diamondNormChoi (partialTransposeB (choiMat U)) = (S_param U) ^ 2 ∧
    (S_param U) ^ 2 = (L_e U + 1) / 2 := by
  refine ⟨le_antisymm ?_ ?_, by unfold L_e; ring⟩
  · -- Upper bound: diamondNormChoi (J_U^{T_B}) ≤ S(U)² via Watrous's SDP & eq. (8)
    obtain ⟨XA, XB, hXA, hXB, K0, _, _, _, hAtp, hBtp, hsand_sub, hsand_add, _, _⟩ :=
      exists_optimal_factorization U
    let Yp := (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (kron XA XB + partialTransposeB (choiMat U))
    let Ym := (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (kron XA XB - partialTransposeB (choiMat U))
    have hYp : Yp.PosSemidef := hsand_add.smul (Complex.zero_le_real.mpr (by norm_num))
    have hYm : Ym.PosSemidef := hsand_sub.smul (Complex.zero_le_real.mpr (by norm_num))
    have hdiff : partialTransposeB (choiMat U) = Yp - Ym := by
      dsimp only [Yp, Ym]; ext p q; simp only [Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]; ring
    have hadd : Yp + Ym = kron XA XB := by
      dsimp only [Yp, Ym]; ext p q; simp only [Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]; ring
    have htp : (((S_param U) ^ 2 : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) -
        partialTraceOutBip (Yp + Ym)).PosSemidef := by
      rw [hadd, partialTraceOutBip_kron]
      have hsplit : (((S_param U) ^ 2 : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) -
          kron (partialTraceOut XA) (partialTraceOut XB) =
          kron ((S_param U : ℂ) • 1 - partialTraceOut XA) ((S_param U : ℂ) • 1) +
          kron (partialTraceOut XA) ((S_param U : ℂ) • 1 - partialTraceOut XB) := by
        ext ⟨a, b⟩ ⟨a', b'⟩
        by_cases ha : a = a' <;> by_cases hb : b = b' <;>
          simp [kron, Matrix.one_apply, ha, hb, sq] <;> ring
      rw [show ((S_param U : ℂ) ^ 2) = (((S_param U) ^ 2 : ℝ) : ℂ) by push_cast; rfl, hsplit]
      exact (kron_posSemidef hAtp (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (S_param_nonneg U)))).add
        (kron_posSemidef (partialTraceOut_posSemidef hXA) hBtp)
    exact diamondNormChoi_le_of_decomp hYp hYm hdiff (by simpa [Complex.ofReal_pow] using htp)
  · -- Lower bound: S(U)² ≤ diamondNormChoi (J_U^{T_B}) via conjugated product inputs
    have hbdd_dn : BddAbove { v : ℝ | ∃ (ρ : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℂ),
        IsDensityMatrix ρ ∧ v = traceNorm (applyChoiExt (partialTransposeB (choiMat U)) ρ) } := by
      obtain ⟨XA, XB, hXA, hXB, _, _, _, _, hAtp, hBtp, hsand_sub, hsand_add, _, _⟩ :=
        exists_optimal_factorization U
      refine ⟨(S_param U) ^ 2, ?_⟩
      rintro _ ⟨ρ, hρ, rfl⟩
      let Yp := (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (kron XA XB + partialTransposeB (choiMat U))
      let Ym := (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (kron XA XB - partialTransposeB (choiMat U))
      have hYp : Yp.PosSemidef := hsand_add.smul (Complex.zero_le_real.mpr (by norm_num))
      have hYm : Ym.PosSemidef := hsand_sub.smul (Complex.zero_le_real.mpr (by norm_num))
      have hdiff : partialTransposeB (choiMat U) = Yp - Ym := by
        dsimp only [Yp, Ym]; ext p q; simp only [Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]; ring
      rw [hdiff, applyChoiExt_sub]
      have hle := traceNorm_le_trace_sum_of_diff_psd
        (applyChoiExt_posSemidef hYp hρ.1)
        (applyChoiExt_posSemidef hYm hρ.1)
      rw [← applyChoiExt_add, trace_applyChoiExt] at hle
      have hadd : Yp + Ym = kron XA XB := by
        dsimp only [Yp, Ym]; ext p q; simp only [Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]; ring
      rw [hadd, partialTraceOutBip_kron] at hle
      have htp : ((((S_param U) ^ 2 : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) -
          kron (partialTraceOut XA) (partialTraceOut XB)).PosSemidef := by
        have hsplit : (((S_param U) ^ 2 : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) -
            kron (partialTraceOut XA) (partialTraceOut XB) =
            kron ((S_param U : ℂ) • 1 - partialTraceOut XA) ((S_param U : ℂ) • 1) +
            kron (partialTraceOut XA) ((S_param U : ℂ) • 1 - partialTraceOut XB) := by
          ext ⟨a, b⟩ ⟨a', b'⟩
          by_cases ha : a = a' <;> by_cases hb : b = b' <;>
            simp [kron, Matrix.one_apply, ha, hb, sq] <;> ring
        rw [hsplit]
        exact (kron_posSemidef hAtp (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (S_param_nonneg U)))).add
          (kron_posSemidef (partialTraceOut_posSemidef hXA) hBtp)
      have hdiff_psd : ((((S_param U) ^ 2 : ℝ) : ℂ) • (1 : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℂ) -
          kron (1 : Matrix (α × β) (α × β) ℂ) (kron (partialTraceOut XA) (partialTraceOut XB))ᵀ).PosSemidef := by
        have heq : (((S_param U) ^ 2 : ℝ) : ℂ) • (1 : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℂ) -
            kron (1 : Matrix (α × β) (α × β) ℂ) (kron (partialTraceOut XA) (partialTraceOut XB))ᵀ =
            kron (1 : Matrix (α × β) (α × β) ℂ)
              (((((S_param U) ^ 2 : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) -
                kron (partialTraceOut XA) (partialTraceOut XB))ᵀ) := by
          ext ⟨r, p⟩ ⟨r', p'⟩
          by_cases hr : r = r' <;> by_cases hp : p = p' <;>
            simp [kron, Matrix.one_apply, hr, hp, Ne.symm]
        rw [heq]; exact kron_posSemidef Matrix.PosSemidef.one (transpose_posSemidef htp)
      have h0 := trace_mul_posSemidef_nonneg hdiff_psd hρ.1
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        hρ.2, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h0
      linarith
    have hS_le : S_param U ≤ Real.sqrt (diamondNormChoi (partialTransposeB (choiMat U))) := by
      have hne_S : { v : ℝ | ∃ (ρA : Matrix α α ℂ) (ρB : Matrix β β ℂ)
          (hA : IsDensityMatrix ρA) (hB : IsDensityMatrix ρB),
          v = traceNorm (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U *
            kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)) }.Nonempty := by
        let a0 := Classical.arbitrary α; let b0 := Classical.arbitrary β
        let eA : α → ℂ := fun a => if a = a0 then 1 else 0
        let eB : β → ℂ := fun b => if b = b0 then 1 else 0
        exact ⟨_, ketbra eA, ketbra eB,
          ⟨ketbra_posSemidef eA, by rw [trace_ketbra, Finset.sum_eq_single a0] <;> simp [eA]⟩,
          ⟨ketbra_posSemidef eB, by rw [trace_ketbra, Finset.sum_eq_single b0] <;> simp [eB]⟩, rfl⟩
      apply csSup_le hne_S
      rintro _ ⟨ρA, ρB, hA, hB, rfl⟩
      let M := kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U *
          kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)
      obtain ⟨W, _, hWWh, htrWC⟩ := exists_contraction_trace_eq_traceNorm M
      have htrW : (Wᴴ * M).trace.re = traceNorm M := by rw [htrWC, Complex.ofReal_re]
      let ψ' : (α × β) × (α × β) → ℂ :=
        fun ⟨⟨a', b'⟩, ⟨a_i, b_i⟩⟩ => posSemidefSqrt hA.1 a' a_i * star (posSemidefSqrt hB.1 b_i b')
      have hψ'_norm : (ketbra ψ').trace = 1 := by
        rw [trace_ketbra, Fintype.sum_prod_type]
        have h1 : ∀ a' b', ∑ p : α × β, (‖ψ' ((a', b'), p)‖ ^ 2 : ℂ) =
            (∑ a_i : α, (‖posSemidefSqrt hA.1 a' a_i‖ ^ 2 : ℂ)) *
            (∑ b_i : β, (‖posSemidefSqrt hB.1 b_i b'‖ ^ 2 : ℂ)) := by
          intro a' b'
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a_i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b_i _ => by
            simp only [ψ', norm_mul, norm_star, mul_pow, Complex.ofReal_mul]
        simp_rw [h1]
        have hA_sq : ∑ a' : α, ∑ a_i : α, (‖posSemidefSqrt hA.1 a' a_i‖ ^ 2 : ℂ) = 1 := by
          have : ∑ a' : α, ∑ a_i : α, (‖posSemidefSqrt hA.1 a' a_i‖ ^ 2 : ℂ) =
              (frobNormSq (posSemidefSqrt hA.1) : ℂ) := by simp [frobNormSq, Complex.ofReal_sum]
          rw [this, frobNormSq_eq_trace_mul_conjTranspose, (posSemidefSqrt_isHermitian hA.1).eq,
            posSemidefSqrt_mul_self hA.1, hA.2]
        have hB_sq : ∑ b' : β, ∑ b_i : β, (‖posSemidefSqrt hB.1 b_i b'‖ ^ 2 : ℂ) = 1 := by
          have : ∑ b' : β, ∑ b_i : β, (‖posSemidefSqrt hB.1 b_i b'‖ ^ 2 : ℂ) =
              (frobNormSq (posSemidefSqrt hB.1) : ℂ) := by
            rw [Finset.sum_comm]; simp [frobNormSq, Complex.ofReal_sum]
          rw [this, frobNormSq_eq_trace_mul_conjTranspose, (posSemidefSqrt_isHermitian hB.1).eq,
            posSemidefSqrt_mul_self hB.1, hB.2]
        rw [Fintype.sum_prod_type]
        calc ∑ a' : α, ∑ b' : β, (∑ a_i : α, (‖posSemidefSqrt hA.1 a' a_i‖ ^ 2 : ℂ)) *
              (∑ b_i : β, (‖posSemidefSqrt hB.1 b_i b'‖ ^ 2 : ℂ))
            = (∑ a' : α, ∑ a_i : α, (‖posSemidefSqrt hA.1 a' a_i‖ ^ 2 : ℂ)) *
              (∑ b' : β, ∑ b_i : β, (‖posSemidefSqrt hB.1 b_i b'‖ ^ 2 : ℂ)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => (Finset.mul_sum _ _ _).symm
          _ = 1 := by rw [hA_sq, hB_sq, mul_one]
      have hmem := le_csSup hbdd_dn ⟨ketbra ψ', ⟨ketbra_posSemidef ψ', hψ'_norm⟩, rfl⟩
      -- Test with contraction KW = (partialTransposeB (ketbra (vec W))).submatrix e.symm e.symm!
      let e : ((α × α) × (β × β)) ≃ ((α × β) × (α × β)) :=
        { toFun := fun ⟨⟨a', a_o⟩, ⟨b', b_o⟩⟩ => ((a', b'), (a_o, b_o))
          invFun := fun ⟨⟨a', b'⟩, ⟨a_o, b_o⟩⟩ => ((a', a_o), (b', b_o))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      let χ : (α × α) × (β × β) → ℂ := fun p => M p.1 p.2
      let w : (α × α) × (β × β) → ℂ := fun p => W p.1 p.2
      have hout : (applyChoiExt (partialTransposeB (choiMat U)) (ketbra ψ')).submatrix e e =
          partialTransposeB (ketbra χ) := by
        ext ⟨⟨a', a_o⟩, ⟨b', b_o⟩⟩ ⟨⟨a'', a_o'⟩, ⟨b'', b_o'⟩⟩
        simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, applyChoiExt, partialTransposeB,
          choiMat, ketbra, vecOuter, choiVec, Matrix.of_apply, χ, M, Matrix.mul_apply, kron,
          Matrix.one_apply, realign, Fintype.sum_prod_type, ψ', star_mul, star_star]
        have hM_entry : ∀ (x' x_o : α) (y' y_o : β),
            (∑ b_i : β, ∑ b_o1 : β,
              (∑ a_i : α, ∑ a_o1 : α, posSemidefSqrt hA.1 x' a_i * (if x_o = a_o1 then 1 else 0) *
                U (a_o1, b_o1) (a_i, b_i)) *
              (posSemidefSqrt hB.1 b_i y' * (if b_o1 = y_o then 1 else 0))) =
            ∑ a_i : α, ∑ b_i : β, U (x_o, y_o) (a_i, b_i) *
              (posSemidefSqrt hA.1 x' a_i * posSemidefSqrt hB.1 b_i y') := by
          intro x' x_o y' y_o
          trans (∑ b_i : β, (∑ a_i : α, posSemidefSqrt hA.1 x' a_i * U (x_o, y_o) (a_i, b_i)) *
              posSemidefSqrt hB.1 b_i y')
          · refine Finset.sum_congr rfl fun b_i _ => ?_
            rw [Finset.sum_eq_single y_o]
            · simp only [↓reduceIte, mul_one]; congr 1
              refine Finset.sum_congr rfl fun a_i _ => ?_
              rw [Finset.sum_eq_single x_o]
              · simp
              · intro a_o1 _ h; simp [Ne.symm h]
              · intro h; exact absurd (Finset.mem_univ x_o) h
            · intro b_o1 _ h; simp [h]
            · intro h; exact absurd (Finset.mem_univ y_o) h
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a_i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b_i _ => by ring
        rw [hM_entry a' a_o b'' b_o', hM_entry a'' a_o' b' b_o, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a_i _ => ?_
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, star_sum, Finset.mul_sum, star_mul]
        rw [Finset.sum_comm]
        trans (∑ a_i' : α, ∑ b_i' : β, ∑ b_i : β,
            U (a_o, b_o') (a_i, b_i') * star (U (a_o', b_o) (a_i', b_i)) *
            (posSemidefSqrt hA.1 a' a_i * star (posSemidefSqrt hB.1 b_i b') *
             (posSemidefSqrt hB.1 b_i' b'' * star (posSemidefSqrt hA.1 a'' a_i'))))
        · refine Finset.sum_congr rfl fun a_i' _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b_i' _ => Finset.sum_congr rfl fun a_i' _ =>
            Finset.sum_congr rfl fun b_i _ => by ring
      let KW := (partialTransposeB (ketbra w)).submatrix e.symm e.symm
      have hKW_contr : (1 - KWᴴ * KW).PosSemidef := by
        -- Show (1 - (partialTransposeB (ketbra w))ᴴ * partialTransposeB (ketbra w)).PosSemidef
        have hH : (partialTransposeB (ketbra w)).IsHermitian := by
          ext ⟨a, b⟩ ⟨a', b'⟩; simp [partialTransposeB, ketbra, vecOuter, Matrix.conjTranspose_apply, mul_comm]
        have hle1 := contraction_ketbra_partialTransposeB_le_one hWWh
        have hge_neg1 : (1 + partialTransposeB (ketbra w)).PosSemidef :=
          contraction_ketbra_partialTransposeB_ge_neg_one hWWh
        have hsq_le : (1 - (partialTransposeB (ketbra w))ᴴ * partialTransposeB (ketbra w)).PosSemidef := by
          have heig : ∀ i, |hH.eigenvalues i| ≤ 1 := by
            intro i
            let v : (α × α) × (β × β) → ℂ := fun k => (hH.eigenvectorUnitary : Matrix _ _ ℂ) k i
            have hv1 : star v ⬝ᵥ v = 1 := by
              have hU := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
              simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using
                congr_fun (congr_fun hU i) i
            have hmv : (partialTransposeB (ketbra w)).mulVec v = (hH.eigenvalues i : ℂ) • v := by
              have hspec := hH.spectral_theorem
              rw [Unitary.conjStarAlgAut_apply] at hspec
              have hU : (hH.eigenvectorUnitary : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)ᴴ *
                  (hH.eigenvectorUnitary : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) = 1 := by
                simpa [Matrix.star_eq_conjTranspose] using
                  Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
              have hmul : partialTransposeB (ketbra w) *
                  (hH.eigenvectorUnitary : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) =
                  (hH.eigenvectorUnitary : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) *
                    Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues) := by
                nth_rw 1 [hspec]
                rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, hU, Matrix.mul_one]
              ext k
              have h1 := congr_fun (congr_fun hmul k) i
              rw [Matrix.mul_diagonal] at h1
              simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply,
                Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Pi.smul_apply, smul_eq_mul,
                mul_comm] using h1
            have h1 := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hle1).2 v)).1
            have h2 := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hge_neg1).2 v)).1
            simp only [Complex.zero_re] at h1 h2
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, hmv, dotProduct_sub, dotProduct_smul, hv1,
              smul_eq_mul, mul_one, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h1
            rw [Matrix.add_mulVec, Matrix.one_mulVec, hmv, dotProduct_add, dotProduct_smul, hv1,
              smul_eq_mul, mul_one, Complex.add_re, Complex.one_re, Complex.ofReal_re] at h2
            rw [abs_le]; constructor <;> linarith
          have hdiag : 1 - (partialTransposeB (ketbra w))ᴴ * partialTransposeB (ketbra w) =
              (hH.eigenvectorUnitary : Matrix _ _ ℂ) *
              Matrix.diagonal (fun i => ((1 - (hH.eigenvalues i) ^ 2 : ℝ) : ℂ)) *
              (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
            rw [hH.eq]
            have hspec := hH.spectral_theorem
            rw [Unitary.conjStarAlgAut_apply] at hspec
            have hU := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
            have hK2 : partialTransposeB (ketbra w) * partialTransposeB (ketbra w) =
                (hH.eigenvectorUnitary : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) *
                Matrix.diagonal (fun i => (((hH.eigenvalues i) ^ 2 : ℝ) : ℂ)) *
                (hH.eigenvectorUnitary : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)ᴴ := by
              calc partialTransposeB (ketbra w) * partialTransposeB (ketbra w)
                  = ((hH.eigenvectorUnitary : Matrix _ _ ℂ) *
                      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues) *
                      star (hH.eigenvectorUnitary : Matrix _ _ ℂ)) *
                    ((hH.eigenvectorUnitary : Matrix _ _ ℂ) *
                      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues) *
                      star (hH.eigenvectorUnitary : Matrix _ _ ℂ)) := by
                    rw [← hspec]
                _ = _ := by
                    rw [unitary_diag_mul, Matrix.star_eq_conjTranspose]
                    congr 1; congr 1; ext i j
                    by_cases h : i = j
                    · subst h; simp [sq, Complex.ofReal_mul]
                    · simp [h]
            rw [hK2]
            have h1 : (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) =
                (hH.eigenvectorUnitary : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) *
                Matrix.diagonal (fun _ => (1 : ℂ)) *
                (hH.eigenvectorUnitary : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)ᴴ := by
              rw [Matrix.diagonal_one, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hU]
            conv_lhs => rw [h1]
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
            by_cases h : i = j
            · subst h; simp [Complex.ofReal_sub, Complex.ofReal_pow]
            · simp [h]
          rw [hdiag]; apply posSemidef_mul_conj; rw [Matrix.posSemidef_diagonal_iff]
          intro i
          exact Complex.zero_le_real.mpr (by
            have := heig i
            nlinarith [sq_abs (hH.eigenvalues i), abs_nonneg (hH.eigenvalues i)])
        have heq : 1 - KWᴴ * KW = (1 - (partialTransposeB (ketbra w))ᴴ * partialTransposeB (ketbra w)).submatrix e.symm e.symm := by
          ext j j'
          simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, KW]
          congr 1
          · by_cases h : j = j' <;> simp [h]
          · exact Equiv.sum_comp e.symm (fun i =>
              star (partialTransposeB (ketbra w) i (e.symm j)) * partialTransposeB (ketbra w) i (e.symm j'))
        rw [heq]; exact hsq_le.submatrix e.symm
      have htr_le := trace_mul_le_traceNorm_of_contraction
        (M := applyChoiExt (partialTransposeB (choiMat U)) (ketbra ψ')) hKW_contr
      have htr_eq : (KWᴴ * applyChoiExt (partialTransposeB (choiMat U)) (ketbra ψ')).trace =
          (ketbra w * ketbra χ).trace := by
        have hH : (partialTransposeB (ketbra w)).IsHermitian := by
          ext ⟨a, b⟩ ⟨a', b'⟩; simp [partialTransposeB, ketbra, vecOuter, Matrix.conjTranspose_apply, mul_comm]
        have h1 : (KWᴴ * applyChoiExt (partialTransposeB (choiMat U)) (ketbra ψ')).trace =
            (partialTransposeB (ketbra w) * partialTransposeB (ketbra χ)).trace := by
          rw [← hout]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.submatrix_apply, KW]
          rw [← Equiv.sum_comp e (fun p => ∑ q, star (partialTransposeB (ketbra w) (e.symm q) (e.symm p)) *
            applyChoiExt (partialTransposeB (choiMat U)) (ketbra ψ') q p)]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Equiv.sum_comp e (fun q => star (partialTransposeB (ketbra w) (e.symm q) (e.symm (e p))) *
            applyChoiExt (partialTransposeB (choiMat U)) (ketbra ψ') q (e p))]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [Equiv.symm_apply_apply]
          have h := congr_fun (congr_fun hH.eq p) q
          simpa [Matrix.conjTranspose_apply] using congr_arg (· * applyChoiExt (partialTransposeB (choiMat U)) (ketbra ψ') (e q) (e p)) h
        rw [h1, trace_mul_partialTransposeB, partialTransposeB_involutive]
      have hsq_M : (traceNorm M) ^ 2 ≤ (ketbra w * ketbra χ).trace.re := by
        have hinner : star w ⬝ᵥ χ = (Wᴴ * M).trace := by
          simp only [dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
            Matrix.conjTranspose_apply, w, χ, Pi.star_apply]
          rw [Fintype.sum_prod_type]
          exact Finset.sum_comm
        have htr : (ketbra w * ketbra χ).trace = ((‖star w ⬝ᵥ χ‖ ^ 2 : ℝ) : ℂ) := by
          rw [trace_mul_ketbra]
          have h1 : star χ ⬝ᵥ (ketbra w).mulVec χ = star (star w ⬝ᵥ χ) * (star w ⬝ᵥ χ) := by
            simp only [dotProduct, Matrix.mulVec, ketbra, vecOuter, Matrix.of_apply, Pi.star_apply,
              star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          rw [h1, complex_star_mul_self, Complex.ofReal_pow]
        rw [htr, Complex.ofReal_re, hinner, ← htrW]
        have := Complex.abs_re_le_norm (Wᴴ * M).trace
        nlinarith [abs_nonneg (Wᴴ * M).trace.re, norm_nonneg (Wᴴ * M).trace, sq_abs (Wᴴ * M).trace.re]
      rw [htr_eq] at htr_le
      exact Real.le_sqrt_of_sq_le (le_trans hsq_M (le_trans htr_le hmem))
    have hdn_nn : 0 ≤ diamondNormChoi (partialTransposeB (choiMat U)) := by
      have h0 := S_param_nonneg U
      have hsq := pow_le_pow_left₀ h0 hS_le 2
      have h1 : 0 ≤ Real.sqrt (diamondNormChoi (partialTransposeB (choiMat U))) := Real.sqrt_nonneg _
      by_contra hneg
      push_neg at hneg
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hneg)] at hS_le
      have hS1 := S_param_ge_one hU
      linarith
    have hsq := pow_le_pow_left₀ (S_param_nonneg U) hS_le 2
    rwa [Real.sq_sqrt hdn_nn] at hsq

end FactorizationSDP

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
