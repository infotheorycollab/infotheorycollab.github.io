import InfoTheory.PaperProofs.PauliHashingGapSupport.GrowingBlocks
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Operator Resolvent Hessian Bound and Matrix-Level Theorem 3

Formalizes the operator resolvent Hessian bound from Section V (`thm:block`) of
*"The Hashing Gap of Low-Noise Qubit Pauli Channels"*:
- Operator monotonicity of matrix inversion (`posDef_inv_anti`) and trace monotonicity
  `Tr(J A J A) ≤ Tr(J B J B)` for `0 ≤ A ≤ B` and Hermitian `J` (`trace_J_mul_mono`).
- Full operator resolvent Hessian bound `relEntropyNat V W ≤ bkmForm hW.eigenvalues (Uᴴ (V - W) U)`
  for arbitrary finite-dimensional density matrices `V, W` with `W > 0` (`relEntropyNat_le_bkmForm`).
-/

open scoped BigOperators Matrix ComplexOrder Topology
open Filter MeasureTheory intervalIntegral InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Helper lemmas for sums, unitary diagonalizations, and PosDef matrices -/

private theorem cont_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contOn_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (S : Set α) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contAt_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (x : α) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      ext y; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem cont_prod {ι α β : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; rw [Finset.prod_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_sum {ι α β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {l : Filter α} (f : ι → α → β) (a : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert k s hk ih =>
    have h1 : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert hk]
    rw [h1, Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem int_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have h1 : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert hk]
    have hs_int : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
      have hsub : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ih hk h1 hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j t hj iht =>
        have h2 : (fun x => ∑ i ∈ insert j t, f i x) = fun x => f j x + ∑ i ∈ t, f i x := by
          ext x; rw [Finset.sum_insert hj]
        rw [h2]
        exact (hsub j (Finset.mem_insert_self j t)).add
          (iht fun i hi => hsub i (Finset.mem_insert_of_mem hi))
    rw [h1, intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hs_int,
      Finset.sum_insert hk, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem spectral_eq_conj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal] using h

private theorem unitary_diag_mul {d : ℕ} {U D₁ D₂ : Matrix (Fin d) (Fin d) ℂ}
    (hU'U : Uᴴ * U = 1) :
    (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ) = U * (D₁ * D₂) * Uᴴ := by
  calc (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ)
      = U * D₁ * (Uᴴ * U) * D₂ * Uᴴ := by simp [Matrix.mul_assoc]
    _ = U * (D₁ * D₂) * Uᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]

private theorem unitary_diag_inv {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hUU : U * Uᴴ = 1) (hU'U : Uᴴ * U = 1)
    (a : Fin d → ℂ) (ha : ∀ i, a i ≠ 0) :
    (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal (fun i => (a i)⁻¹) * Uᴴ) = 1 := by
  rw [unitary_diag_mul hU'U, Matrix.diagonal_mul_diagonal]
  have h1 : Matrix.diagonal (fun i => a i * (a i)⁻¹) = (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (ha i)]
    · simp [hij]
  rw [h1, Matrix.mul_one, hUU]

private theorem trace_unitary_conj {d : ℕ} {U A : Matrix (Fin d) (Fin d) ℂ}
    (hU'U : Uᴴ * U = 1) :
    (U * A * Uᴴ).trace = A.trace := by
  calc (U * A * Uᴴ).trace
      = (Uᴴ * (U * A)).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᴴ * U) * A).trace := by rw [Matrix.mul_assoc]
    _ = A.trace := by rw [hU'U, Matrix.one_mul]

/-- If `A` is positive definite, then `A` is invertible (`IsUnit A.det`). -/
theorem posDef_isUnit_det {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  have hker := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rcases hker with ⟨v, hv_ne, hv_eq⟩
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv_ne
  rw [hv_eq, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For `A.PosDef`, `A * A⁻¹ = 1`. -/
theorem posDef_mul_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (posDef_isUnit_det hA)

/-- For `A.PosDef`, `A⁻¹ * A = 1`. -/
theorem posDef_inv_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (posDef_isUnit_det hA)

/-- If `A` is positive definite, then `A⁻¹` is positive definite. -/
theorem posDef_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    A⁻¹.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hH : A⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hA.isHermitian.eq]
  refine ⟨hH, fun x hx => ?_⟩
  let y := A⁻¹.mulVec x
  have hy_ne : y ≠ 0 := by
    intro hy
    have : x = 0 := by
      calc x = (1 : Matrix (Fin d) (Fin d) ℂ).mulVec x := by simp
        _ = (A * A⁻¹).mulVec x := by rw [posDef_mul_inv hA]
        _ = A.mulVec y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy, Matrix.mulVec_zero]
    exact hx this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy_ne
  have hAy : A.mulVec y = x := by
    calc A.mulVec y = (A * A⁻¹).mulVec x := by rw [Matrix.mulVec_mulVec]
      _ = x := by rw [posDef_mul_inv hA, Matrix.one_mulVec]
  have heq : star x ⬝ᵥ A⁻¹.mulVec x = star (star y ⬝ᵥ A.mulVec y) := by
    rw [hAy]
    simp only [y, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hreal : star (star y ⬝ᵥ A.mulVec y) = star y ⬝ᵥ A.mulVec y := by
    have hre := Complex.le_def.mp hpos.le
    apply Complex.ext
    · simp
    · simp [hre.2.symm]
  rw [heq, hreal]
  exact hpos

/-- For Hermitian `M` and PSD `P`, `M * P * M` is PSD. -/
theorem posSemidef_conj_hermitian {d : ℕ} {M P : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (hP : P.PosSemidef) :
    (M * P * M).PosSemidef := by
  have h := hP.mul_mul_conjTranspose_same M
  simpa [hM.eq] using h

/-- For PSD `P` and `Q`, `0 ≤ ((P * Q).trace).re`. -/
theorem trace_posSemidef_mul_nonneg {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ ((P * Q).trace).re := by
  let U : Matrix (Fin d) (Fin d) ℂ := hP.isHermitian.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ))
  have hPspec : P = U * D * Uᴴ := spectral_eq_conj hP.isHermitian
  have htr : (P * Q).trace = (D * (Uᴴ * Q * U)).trace := by
    calc (P * Q).trace
        = ((U * D * Uᴴ) * Q).trace := by rw [hPspec]
      _ = (U * (D * Uᴴ * Q)).trace := by simp [Matrix.mul_assoc]
      _ = ((D * Uᴴ * Q) * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * (Uᴴ * Q * U)).trace := by simp [Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [D, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  have hlam : 0 ≤ hP.isHermitian.eigenvalues i := hP.eigenvalues_nonneg i
  have hQ' : (Uᴴ * Q * U).PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hdiag : 0 ≤ ((Uᴴ * Q * U) i i).re := by
    have hvec := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ').2 (Pi.single i 1)
    have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ * Q * U).mulVec (Pi.single i 1) = (Uᴴ * Q * U) i i := by
      simp [Matrix.mulVec_single, dotProduct_single]
    rw [hdot] at hvec
    exact (Complex.le_def.mp hvec).1
  exact mul_nonneg hlam hdiag

/-- Quadratic trace monotonicity: if `J` is Hermitian and `0 ≤ A ≤ B`, then
`((J * A * J * A).trace).re ≤ ((J * B * J * B).trace).re`. -/
theorem trace_J_mul_mono {d : ℕ} {J A B : Matrix (Fin d) (Fin d) ℂ}
    (hJ : J.IsHermitian) (hA : A.PosSemidef) (hB : B.PosSemidef) (hBA : (B - A).PosSemidef) :
    ((J * A * J * A).trace).re ≤ ((J * B * J * B).trace).re := by
  have hdiff : J * B * J * B - J * A * J * A =
      (J * (B - A) * J) * B + (J * A * J) * (B - A) := by
    noncomm_ring
  have h1 : 0 ≤ (((J * (B - A) * J) * B).trace).re :=
    trace_posSemidef_mul_nonneg (posSemidef_conj_hermitian hJ hBA) hB
  have h2 : 0 ≤ (((J * A * J) * (B - A)).trace).re :=
    trace_posSemidef_mul_nonneg (posSemidef_conj_hermitian hJ hA) hBA
  have hre : ((J * B * J * B).trace).re - ((J * A * J * A).trace).re =
      (((J * (B - A) * J) * B).trace).re + (((J * A * J) * (B - A)).trace).re := by
    have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) hdiff
    simpa [Matrix.trace_sub, Matrix.trace_add] using this
  linarith

/-- For `A.PosDef`, `B.PosDef`, and `(B - A).PosSemidef`, we have `(A⁻¹ - B⁻¹).PosSemidef`. -/
theorem posDef_inv_anti {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hA_eig_pos : ∀ i, 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos
  let dS : Fin d → ℂ := fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)
  let dSinv : Fin d → ℂ := fun i => (dS i)⁻¹
  let S : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal dS * Uᴴ
  let Sinv : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal dSinv * Uᴴ
  have hS_H : S.IsHermitian := by
    have hdiag : (Matrix.diagonal dS)ᴴ = Matrix.diagonal dS := by
      ext i j; by_cases h : i = j
      · subst h; simp [dS]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    rw [Matrix.IsHermitian]
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiag, Matrix.mul_assoc]
  have hSinv_H : Sinv.IsHermitian := by
    have hdiag : (Matrix.diagonal dSinv)ᴴ = Matrix.diagonal dSinv := by
      ext i j; by_cases h : i = j
      · subst h; simp [dSinv, dS]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    rw [Matrix.IsHermitian]
    simp only [Sinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiag, Matrix.mul_assoc]
  have hSSinv : S * Sinv = 1 :=
    unitary_diag_inv hUU hU'U dS (fun i => by
      dsimp [dS]; exact_mod_cast (Real.sqrt_pos.mpr (hA_eig_pos i)).ne')
  have hSinvS : Sinv * S = 1 := by
    have := congrArg Matrix.conjTranspose hSSinv
    simpa [Matrix.conjTranspose_mul, hS_H.eq, hSinv_H.eq] using this
  have hS_sq : S * S = A := by
    have hdiag_sq : Matrix.diagonal dS * Matrix.diagonal dS =
        Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      dsimp [dS]
      exact_mod_cast Real.mul_self_sqrt (hA_eig_pos i).le
    rw [spectral_eq_conj hA.isHermitian]
    change (U * Matrix.diagonal dS * Uᴴ) * (U * Matrix.diagonal dS * Uᴴ) = _
    rw [unitary_diag_mul hU'U, hdiag_sq]
  have hSinv_sq : Sinv * Sinv = A⁻¹ := by
    have hmul : A * (Sinv * Sinv) = 1 := by
      calc A * (Sinv * Sinv) = (S * S) * (Sinv * Sinv) := by rw [hS_sq]
        _ = (S * (S * Sinv)) * Sinv := by simp only [Matrix.mul_assoc]
        _ = (S * 1) * Sinv := by rw [hSSinv]
        _ = 1 := by rw [Matrix.mul_one, hSSinv]
    calc Sinv * Sinv = 1 * (Sinv * Sinv) := by rw [Matrix.one_mul]
      _ = (A⁻¹ * A) * (Sinv * Sinv) := by rw [posDef_inv_mul hA]
      _ = A⁻¹ * (A * (Sinv * Sinv)) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hmul, Matrix.mul_one]
  let C : Matrix (Fin d) (Fin d) ℂ := Sinv * B * Sinv
  have hC_ge1 : (C - 1).PosSemidef := by
    have heq : Sinv * (B - A) * Sinv = C - 1 := by
      calc Sinv * (B - A) * Sinv = Sinv * B * Sinv - Sinv * A * Sinv := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = C - Sinv * (S * S) * Sinv := by rw [hS_sq]
        _ = C - (Sinv * S) * (S * Sinv) := by simp [Matrix.mul_assoc]
        _ = C - 1 := by rw [hSinvS, hSSinv, Matrix.one_mul]
    rw [← heq]
    exact posSemidef_conj_hermitian hSinv_H hBA
  have hC_pos : C.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_conj_hermitian hSinv_H hB.posSemidef).isHermitian, fun x hx => ?_⟩
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_ge1).2 x
    have h2 : (0 : ℂ) < star x ⬝ᵥ x := by
      have hpos : 0 < ∑ i : Fin d, ‖x i‖ ^ 2 := by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
        exact Finset.sum_pos' (fun j _ => sq_nonneg _)
          ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
      have hdot : star x ⬝ᵥ x = ((∑ i : Fin d, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        simp [dotProduct, Complex.normSq_eq_norm_sq, Complex.conj_mul']
      rw [hdot, Complex.lt_def]
      exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact hpos,
             by rw [Complex.zero_im, Complex.ofReal_im]⟩
    have hsub : star x ⬝ᵥ (C - 1).mulVec x = star x ⬝ᵥ C.mulVec x - star x ⬝ᵥ x := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    rw [hsub] at h1
    exact lt_of_lt_of_le h2 (sub_nonneg.mp h1)
  have h1_sub_Cinv : (1 - C⁻¹).PosSemidef := by
    let V : Matrix (Fin d) (Fin d) ℂ := hC_pos.isHermitian.eigenvectorUnitary
    have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hC_pos.isHermitian.eigenvectorUnitary.2
    have hV'V : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hC_pos.isHermitian.eigenvectorUnitary.2
    have hC_spec : C = V * Matrix.diagonal (fun i => (hC_pos.isHermitian.eigenvalues i : ℂ)) * Vᴴ :=
      spectral_eq_conj hC_pos.isHermitian
    have hC_eig_ge1 : ∀ i, 1 ≤ hC_pos.isHermitian.eigenvalues i := by
      intro i
      let v : Fin d → ℂ := fun j => V j i
      have hv_norm : star v ⬝ᵥ v = 1 := by
        have := congrFun (congrFun hV'V i) i
        simpa [v, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply] using this
      have hCv : C.mulVec v = (hC_pos.isHermitian.eigenvalues i : ℂ) • v := by
        have h := hC_pos.isHermitian.mulVec_eigenvectorBasis i
        simpa [v, V, Matrix.IsHermitian.eigenvectorUnitary_apply] using h
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_ge1).2 v
      have hsub : star v ⬝ᵥ (C - 1).mulVec v = ((hC_pos.isHermitian.eigenvalues i - 1 : ℝ) : ℂ) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hCv, dotProduct_smul, hv_norm]
        simp
      rw [hsub] at h1
      have hre := (Complex.le_def.mp h1).1
      simp at hre
      linarith
    have hCinv_spec : C⁻¹ = V * Matrix.diagonal (fun i => ((hC_pos.isHermitian.eigenvalues i : ℂ))⁻¹) * Vᴴ := by
      let Dinv := V * Matrix.diagonal (fun i => ((hC_pos.isHermitian.eigenvalues i : ℂ))⁻¹) * Vᴴ
      have hmul : C * Dinv = 1 := by
        rw [hC_spec]
        exact unitary_diag_inv hVV hV'V (fun i => (hC_pos.isHermitian.eigenvalues i : ℂ))
          (fun i => by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hC_eig_ge1 i)).ne')
      calc C⁻¹ = C⁻¹ * 1 := by rw [Matrix.mul_one]
        _ = C⁻¹ * (C * Dinv) := by rw [hmul]
        _ = (C⁻¹ * C) * Dinv := (Matrix.mul_assoc _ _ _).symm
        _ = Dinv := by rw [posDef_inv_mul hC_pos, Matrix.one_mul]
    have h1_sub : 1 - C⁻¹ =
        V * Matrix.diagonal (fun i => ((1 - (hC_pos.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Vᴴ := by
      rw [hCinv_spec]
      let Dc := Matrix.diagonal (fun i => ((hC_pos.isHermitian.eigenvalues i : ℂ))⁻¹)
      have h1Dc : (1 : Matrix (Fin d) (Fin d) ℂ) - Dc =
          Matrix.diagonal (fun i => ((1 - (hC_pos.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j
        · subst h; simp [Dc]
        · simp [Dc, h]
      calc 1 - V * Dc * Vᴴ
          = V * 1 * Vᴴ - V * Dc * Vᴴ := by rw [Matrix.mul_one, hVV]
        _ = V * (1 - Dc) * Vᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = V * Matrix.diagonal (fun i => ((1 - (hC_pos.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Vᴴ := by
            rw [h1Dc]
    rw [h1_sub]
    have hdiag_psd : (Matrix.diagonal (fun i => ((1 - (hC_pos.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Complex.le_def]
      refine ⟨?_, by simp⟩
      simp only [Complex.zero_re, Complex.ofReal_re, sub_nonneg]
      exact inv_le_one_of_one_le₀ (hC_eig_ge1 i)
    exact hdiag_psd.mul_mul_conjTranspose_same V
  have hBinv : B⁻¹ = Sinv * C⁻¹ * Sinv := by
    have hmul : B * (Sinv * C⁻¹ * Sinv) = 1 := by
      have hBS : B * Sinv = S * C := by
        calc B * Sinv = 1 * B * Sinv := by rw [Matrix.one_mul]
          _ = (S * Sinv) * B * Sinv := by rw [hSSinv]
          _ = S * (Sinv * B * Sinv) := by simp [Matrix.mul_assoc]
      calc B * (Sinv * C⁻¹ * Sinv) = (B * Sinv) * C⁻¹ * Sinv := by simp [Matrix.mul_assoc]
        _ = (S * C) * C⁻¹ * Sinv := by rw [hBS]
        _ = S * (C * C⁻¹) * Sinv := by simp [Matrix.mul_assoc]
        _ = S * Sinv := by rw [posDef_mul_inv hC_pos, Matrix.mul_one]
        _ = 1 := hSSinv
    calc B⁻¹ = B⁻¹ * 1 := by rw [Matrix.mul_one]
      _ = B⁻¹ * (B * (Sinv * C⁻¹ * Sinv)) := by rw [hmul]
      _ = (B⁻¹ * B) * (Sinv * C⁻¹ * Sinv) := (Matrix.mul_assoc _ _ _).symm
      _ = Sinv * C⁻¹ * Sinv := by rw [posDef_inv_mul hB, Matrix.one_mul]
  have hfinal : A⁻¹ - B⁻¹ = Sinv * (1 - C⁻¹) * Sinv := by
    rw [← hSinv_sq, hBinv]; noncomm_ring
  rw [hfinal]
  exact posSemidef_conj_hermitian hSinv_H h1_sub_Cinv

/-! ### Scalar resolvent integrals -/

/-- For `x ≥ 0` and `M > 0`, `∫_0^M (x / (1 + s) - x / (x + s)) ds = x ln x + x ln((1+M)/(x+M))`. -/
theorem integral_scalar_log_cutoff {x M : ℝ} (hx : 0 ≤ x) (hM : 0 < M) :
    ∫ s in (0 : ℝ)..M, (x / (1 + s) - x / (x + s)) =
      x * Real.log x + x * Real.log ((1 + M) / (x + M)) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt (fun t => x * Real.log (1 + t) - x * Real.log (x + t))
        (x / (1 + s) - x / (x + s)) s := by
    intro s hs
    rw [Set.uIcc_of_le hM.le] at hs
    have h1 : 1 + s ≠ 0 := by linarith [hs.1]
    have h2 : x + s ≠ 0 := by linarith [hs.1]
    have d1 : HasDerivAt (fun t => x * Real.log (1 + t)) (x * (1 / (1 + s))) s := by
      have := ((hasDerivAt_id s).const_add (1 : ℝ)).log h1
      simpa using this.const_mul x
    have d2 : HasDerivAt (fun t => x * Real.log (x + t)) (x * (1 / (x + s))) s := by
      have := ((hasDerivAt_id s).const_add x).log h2
      simpa using this.const_mul x
    convert d1.sub d2 using 1
    ring
  have hint : IntervalIntegrable (fun s => x / (1 + s) - x / (x + s)) volume 0 M := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hM.le]
    refine (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
      (fun s hs => by change 1 + s ≠ 0; linarith [hs.1])).sub
      (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
      (fun s hs => by change x + s ≠ 0; linarith [hs.1]))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [add_zero, Real.log_one, mul_zero, zero_sub]
  rw [Real.log_div (by linarith) (by linarith)]
  ring

/-- For `a, b > 0` and `M > 0`, `∫_0^M 1 / ((a + s)(b + s)) ds ≤ logDivDiff a b`. -/
theorem integral_inv_mul_le_logDivDiff {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    ∫ s in (0 : ℝ)..M, 1 / ((a + s) * (b + s)) ≤ logDivDiff a b := by
  by_cases hab : a = b
  · subst hab
    unfold logDivDiff; simp only [↓reduceIte]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) M,
        HasDerivAt (fun t => -(1 / (a + t))) (1 / ((a + s) * (a + s))) s := by
      intro s hs
      rw [Set.uIcc_of_le hM.le] at hs
      have hne : a + s ≠ 0 := by linarith [hs.1]
      have h1 : HasDerivAt (fun t : ℝ => (a + t)⁻¹) (-(1 : ℝ) / (a + s) ^ 2) s := by
        have hlin : HasDerivAt (fun t : ℝ => a + t) 1 s := by
          simpa using (hasDerivAt_id s).const_add a
        have hinv := hlin.inv hne
        convert hinv using 1
      have h2 := h1.neg
      convert h2 using 1
      · ext t; simp [one_div]
      · field_simp [hne]
    have hint : IntervalIntegrable (fun s => 1 / ((a + s) * (a + s))) volume 0 M := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hM.le]
      refine ContinuousOn.div continuousOn_const
        ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id))
        (fun s hs => by change (a + s) * (a + s) ≠ 0; exact mul_ne_zero (by linarith [hs.1]) (by linarith [hs.1]))
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpos : 0 < 1 / (a + M) := by positivity
    simp only [add_zero]
    linarith
  · unfold logDivDiff; simp only [hab, ↓reduceIte]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) M,
        HasDerivAt (fun t => (Real.log (a + t) - Real.log (b + t)) / (b - a))
          (1 / ((a + s) * (b + s))) s := by
      intro s hs
      rw [Set.uIcc_of_le hM.le] at hs
      have ha' : a + s ≠ 0 := by linarith [hs.1]
      have hb' : b + s ≠ 0 := by linarith [hs.1]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have d1 : HasDerivAt (fun t : ℝ => Real.log (a + t)) (1 / (a + s)) s := by
        have hlin : HasDerivAt (fun t : ℝ => a + t) 1 s := by simpa using (hasDerivAt_id s).const_add a
        simpa using hlin.log ha'
      have d2 : HasDerivAt (fun t : ℝ => Real.log (b + t)) (1 / (b + s)) s := by
        have hlin : HasDerivAt (fun t : ℝ => b + t) 1 s := by simpa using (hasDerivAt_id s).const_add b
        simpa using hlin.log hb'
      have d3 := (d1.fun_sub d2).div_const (b - a)
      convert d3 using 1
      field_simp [ha', hb', hba]; ring
    have hint : IntervalIntegrable (fun s => 1 / ((a + s) * (b + s))) volume 0 M := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hM.le]
      refine ContinuousOn.div continuousOn_const
        ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id))
        (fun s hs => by change (a + s) * (b + s) ≠ 0; exact mul_ne_zero (by linarith [hs.1]) (by linarith [hs.1]))
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [add_zero]
    have hterm : 0 ≤ (Real.log (b + M) - Real.log (a + M)) / (b - a) := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have h1 : 0 ≤ Real.log (b + M) - Real.log (a + M) :=
          sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
        exact div_nonneg h1 (by linarith)
      · have h1 : Real.log (b + M) - Real.log (a + M) ≤ 0 :=
          sub_nonpos.mpr (Real.log_le_log (by linarith) (by linarith))
        exact div_nonneg_of_nonpos h1 (by linarith)
    have hrew : (Real.log (a + M) - Real.log (b + M)) / (b - a) - (Real.log a - Real.log b) / (b - a) =
        (Real.log a - Real.log b) / (a - b) - (Real.log (b + M) - Real.log (a + M)) / (b - a) := by
      have hba : b - a = -(a - b) := by ring
      rw [hba, div_neg, div_neg, div_neg]; ring
    linarith

/-- For `w > 0` and `M > 0`, `∫_0^M s / (w + s)^2 ds = ln(w + M) - ln w - M / (w + M)`. -/
theorem integral_s_div_sq {w M : ℝ} (hw : 0 < w) (hM : 0 < M) :
    ∫ s in (0 : ℝ)..M, s / (w + s) ^ 2 = Real.log (w + M) - Real.log w - M / (w + M) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt (fun t => Real.log (w + t) + w / (w + t)) (s / (w + s) ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le hM.le] at hs
    have hne : w + s ≠ 0 := by linarith [hs.1]
    have hlin : HasDerivAt (fun t : ℝ => w + t) 1 s := by simpa using (hasDerivAt_id s).const_add w
    have d1 : HasDerivAt (fun t : ℝ => Real.log (w + t)) (1 / (w + s)) s := by
      simpa using hlin.log hne
    have d2 : HasDerivAt (fun t : ℝ => w * (w + t)⁻¹) (w * (-(1 : ℝ) / (w + s) ^ 2)) s := by
      simpa using (hlin.inv hne).const_mul w
    convert d1.add d2 using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp [hne]; ring
  have hint : IntervalIntegrable (fun s => s / (w + s) ^ 2) volume 0 M := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hM.le]
    refine ContinuousOn.div continuousOn_id ((continuousOn_const.add continuousOn_id).pow 2)
      (fun s hs => by change (w + s) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hs.1]))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [add_zero]
  have hwne : w ≠ 0 := hw.ne'
  have hwM : w + M ≠ 0 := by linarith
  field_simp [hwne, hwM]; ring

/-! ### Entrywise continuity and differentiability of matrix resolvents -/

private theorem continuous_det_of_continuous_entries {α : Type*} [TopologicalSpace α] {d : ℕ}
    (M : α → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ i j, Continuous (fun x => M x i j)) :
    Continuous (fun x => (M x).det) := by
  simp only [Matrix.det_apply]
  refine cont_sum Finset.univ (fun σ x => Equiv.Perm.sign σ • ∏ i : Fin d, M x (σ i) i) fun σ _ => ?_
  have hprod : Continuous (fun x => ∏ i : Fin d, M x (σ i) i) :=
    cont_prod Finset.univ (fun i x => M x (σ i) i) fun i _ => hM (σ i) i
  have hrew : (fun x => Equiv.Perm.sign σ • ∏ i : Fin d, M x (σ i) i) =
      fun x => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin d, M x (σ i) i := by
    ext x; rw [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  exact continuous_const.mul hprod

private theorem continuous_adjugate_entry {α : Type*} [TopologicalSpace α] {d : ℕ}
    (M : α → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ i j, Continuous (fun x => M x i j))
    (i j : Fin d) :
    Continuous (fun x => (M x).adjugate i j) := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine cont_sum Finset.univ _ fun σ _ => ?_
  have hprod : Continuous (fun x => ∏ k : Fin d, Matrix.updateRow (M x) j (Pi.single i 1) (σ k) k) := by
    refine cont_prod Finset.univ (fun k x => Matrix.updateRow (M x) j (Pi.single i 1) (σ k) k) fun k _ => ?_
    by_cases hk : σ k = j
    · simp [hk, Matrix.updateRow_self]; exact continuous_const
    · simp [Matrix.updateRow_ne hk]; exact hM (σ k) k
  have hrew : (fun x => Equiv.Perm.sign σ • ∏ k : Fin d, Matrix.updateRow (M x) j (Pi.single i 1) (σ k) k) =
      fun x => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin d, Matrix.updateRow (M x) j (Pi.single i 1) (σ k) k := by
    ext x; rw [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  exact continuous_const.mul hprod

/-- Entrywise continuity of `u ↦ ((A + u • B)⁻¹) i j` at any `t` where `A + t • B` is invertible. -/
theorem continuousAt_matrix_inv_entry {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {t : ℝ} (hunit : IsUnit (A + (t : ℂ) • B).det) (i j : Fin d) :
    ContinuousAt (fun u : ℝ => ((A + (u : ℂ) • B)⁻¹) i j) t := by
  have hM : ∀ a b, Continuous (fun u : ℝ => (A + (u : ℂ) • B) a b) := fun a b => by
    have : (fun u : ℝ => (A + (u : ℂ) • B) a b) = fun u : ℝ => A a b + (u : ℂ) * B a b := by
      ext u; simp
    rw [this]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hdet : Continuous (fun u : ℝ => (A + (u : ℂ) • B).det) :=
    continuous_det_of_continuous_entries _ hM
  have hadj : Continuous (fun u : ℝ => (A + (u : ℂ) • B).adjugate i j) :=
    continuous_adjugate_entry _ hM i j
  have hdet_ne : (A + (t : ℂ) • B).det ≠ 0 := isUnit_iff_ne_zero.mp hunit
  have heq : (fun u : ℝ => ((A + (u : ℂ) • B)⁻¹) i j) =
      fun u : ℝ => ((A + (u : ℂ) • B).det)⁻¹ * (A + (u : ℂ) • B).adjugate i j := by
    ext u; simp [Matrix.inv_def]
  rw [heq]
  exact (hdet.continuousAt.inv₀ hdet_ne).mul hadj.continuousAt

/-- Entrywise derivative of `u ↦ ((A + u • B)⁻¹) i j` at `t` where `A + t • B` is invertible. -/
theorem hasDerivAt_matrix_inv_entry {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {t : ℝ} (hunit : IsUnit (A + (t : ℂ) • B).det) (i j : Fin d) :
    let R := (A + (t : ℂ) • B)⁻¹
    HasDerivAt (fun u : ℝ => ((A + (u : ℂ) • B)⁻¹) i j) ((-(R * B * R)) i j) t := by
  intro R
  rw [hasDerivAt_iff_tendsto_slope]
  have hM : ∀ a b, Continuous (fun u : ℝ => (A + (u : ℂ) • B) a b) := fun a b => by
    have : (fun u : ℝ => (A + (u : ℂ) • B) a b) = fun u : ℝ => A a b + (u : ℂ) * B a b := by
      ext u; simp
    rw [this]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hdet : Continuous (fun u : ℝ => (A + (u : ℂ) • B).det) :=
    continuous_det_of_continuous_entries _ hM
  have hdet_ne : (A + (t : ℂ) • B).det ≠ 0 := isUnit_iff_ne_zero.mp hunit
  have hev_unit : ∀ᶠ u : ℝ in nhdsWithin t {t}ᶜ, IsUnit (A + (u : ℂ) • B).det := by
    have hopen : IsOpen {u : ℝ | (A + (u : ℂ) • B).det ≠ 0} := isOpen_ne.preimage hdet
    exact Filter.mem_of_superset (nhdsWithin_le_nhds (hopen.mem_nhds hdet_ne))
      fun u hu => isUnit_iff_ne_zero.mpr hu
  have htend : Tendsto (fun u : ℝ => -(((A + (u : ℂ) • B)⁻¹ * B * R) i j))
      (nhdsWithin t {t}ᶜ) (nhds ((-(R * B * R)) i j)) := by
    have hcont : ContinuousAt (fun u : ℝ => -(((A + (u : ℂ) • B)⁻¹ * B * R) i j)) t := by
      have hexp : (fun u : ℝ => -(((A + (u : ℂ) • B)⁻¹ * B * R) i j)) =
          fun u : ℝ => -(∑ k : Fin d, (∑ l : Fin d, ((A + (u : ℂ) • B)⁻¹) i l * B l k) * R k j) := by
        ext u; simp [Matrix.mul_apply]
      rw [hexp]
      refine (contAt_sum Finset.univ _ t fun k _ => ?_).neg
      exact (contAt_sum Finset.univ _ t fun l _ =>
        (continuousAt_matrix_inv_entry A B hunit i l).mul continuousAt_const).mul continuousAt_const
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_unit] with u hu hunit_u
  have hne : u - t ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hu)
  have hneC : ((u - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  have hmul_t : (A + (t : ℂ) • B) * R = 1 := Matrix.mul_nonsing_inv _ hunit
  have hmul_u : (A + (u : ℂ) • B)⁻¹ * (A + (u : ℂ) • B) = 1 := Matrix.nonsing_inv_mul _ hunit_u
  have hdiff : (A + (u : ℂ) • B)⁻¹ - R =
      -((u - t : ℝ) : ℂ) • ((A + (u : ℂ) • B)⁻¹ * B * R) := by
    have hstep : (A + (u : ℂ) • B)⁻¹ * ((A + (t : ℂ) • B) - (A + (u : ℂ) • B)) * R =
        (A + (u : ℂ) • B)⁻¹ - R := by
      calc (A + (u : ℂ) • B)⁻¹ * ((A + (t : ℂ) • B) - (A + (u : ℂ) • B)) * R
          = (A + (u : ℂ) • B)⁻¹ * ((A + (t : ℂ) • B) * R) -
              ((A + (u : ℂ) • B)⁻¹ * (A + (u : ℂ) • B)) * R := by noncomm_ring
        _ = (A + (u : ℂ) • B)⁻¹ - R := by rw [hmul_t, hmul_u, Matrix.mul_one, Matrix.one_mul]
    rw [← hstep]
    have hsub : (A + (t : ℂ) • B) - (A + (u : ℂ) • B) = -((u - t : ℝ) : ℂ) • B := by
      ext a b; simp; ring
    rw [hsub, Matrix.mul_smul, Matrix.smul_mul]
  have hent := congrFun (congrFun hdiff i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hent
  rw [slope_def_module]
  change -((A + (u : ℂ) • B)⁻¹ * B * R) i j = (u - t)⁻¹ • (((A + (u : ℂ) • B)⁻¹) i j - R i j)
  have hneC' : (u : ℂ) - (t : ℂ) ≠ 0 := by exact_mod_cast hne
  rw [hent, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub]
  field_simp [hneC']

/-- Scalar trace derivative for a linear resolvent path:
`d/dt Tr(R(t)) = - Tr(R(t) B R(t))` (real parts). -/
theorem hasDerivAt_trace_re_inv {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {t : ℝ} (hunit : IsUnit (A + (t : ℂ) • B).det) :
    let R := (A + (t : ℂ) • B)⁻¹
    HasDerivAt (fun u : ℝ => ((A + (u : ℂ) • B)⁻¹.trace).re) (-((R * B * R).trace).re) t := by
  intro R
  have htr : HasDerivAt (fun u : ℝ => ∑ i : Fin d, (((A + (u : ℂ) • B)⁻¹) i i).re)
      (∑ i : Fin d, ((-(R * B * R)) i i).re) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrix_inv_entry A B hunit i i)
  have hrew1 : (fun u : ℝ => ((A + (u : ℂ) • B)⁻¹.trace).re) =
      fun u : ℝ => ∑ i : Fin d, (((A + (u : ℂ) • B)⁻¹) i i).re := by
    ext u; simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  have hrew2 : -((R * B * R).trace).re = ∑ i : Fin d, ((-(R * B * R)) i i).re := by
    simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [hrew1, hrew2]
  exact htr

/-- Second derivative of `u ↦ Tr((A + u • B)⁻¹)` (real part):
`d/dt (- Tr(R(t) B R(t))) = 2 Tr(R(t) B R(t) B R(t))`. -/
theorem hasDerivAt_neg_trace_re_RBR {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {t : ℝ} (hunit : IsUnit (A + (t : ℂ) • B).det) :
    let R := (A + (t : ℂ) • B)⁻¹
    HasDerivAt (fun u : ℝ => -((((A + (u : ℂ) • B)⁻¹ * B * (A + (u : ℂ) • B)⁻¹).trace).re))
      (2 * ((R * B * R * B * R).trace).re) t := by
  intro R
  have hEntry : ∀ i j,
      HasDerivAt (fun u : ℝ => (((A + (u : ℂ) • B)⁻¹ * B * (A + (u : ℂ) • B)⁻¹) i j))
        (((-(R * B * R) * B * R) + (R * B * (-(R * B * R)))) i j) t := by
    intro i j
    have hexp : (fun u : ℝ => (((A + (u : ℂ) • B)⁻¹ * B * (A + (u : ℂ) • B)⁻¹) i j)) =
        fun u : ℝ => ∑ k : Fin d, ∑ l : Fin d,
          ((A + (u : ℂ) • B)⁻¹) i l * B l k * ((A + (u : ℂ) • B)⁻¹) k j := by
      ext u; simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hexp]
    have hsum : HasDerivAt
        (fun u : ℝ => ∑ k : Fin d, ∑ l : Fin d,
          ((A + (u : ℂ) • B)⁻¹) i l * B l k * ((A + (u : ℂ) • B)⁻¹) k j)
        (∑ k : Fin d, ∑ l : Fin d,
          (((-(R * B * R)) i l * B l k) * R k j + (R i l * B l k) * ((-(R * B * R)) k j))) t := by
      refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
      exact ((hasDerivAt_matrix_inv_entry A B hunit i l).mul_const (B l k)).mul
        (hasDerivAt_matrix_inv_entry A B hunit k j)
    convert hsum using 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_add_distrib]
  have htr : HasDerivAt
      (fun u : ℝ => ∑ i : Fin d, (((A + (u : ℂ) • B)⁻¹ * B * (A + (u : ℂ) • B)⁻¹) i i).re)
      (∑ i : Fin d, (((-(R * B * R) * B * R) + (R * B * (-(R * B * R)))) i i).re) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hEntry i i)
  have hneg := htr.fun_neg
  have hrew1 : (fun u : ℝ => -((((A + (u : ℂ) • B)⁻¹ * B * (A + (u : ℂ) • B)⁻¹).trace).re)) =
      fun u : ℝ => -(∑ i : Fin d, (((A + (u : ℂ) • B)⁻¹ * B * (A + (u : ℂ) • B)⁻¹) i i).re) := by
    ext u; simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  have hrew2 : 2 * ((R * B * R * B * R).trace).re =
      -(∑ i : Fin d, (((-(R * B * R) * B * R) + (R * B * (-(R * B * R)))) i i).re) := by
    have hsum : -(∑ i : Fin d, (((-(R * B * R) * B * R) + (R * B * (-(R * B * R)))) i i).re) =
        ((-((-(R * B * R) * B * R) + (R * B * (-(R * B * R))))).trace).re := by
      rw [Matrix.trace_neg, Complex.neg_re]; simp [Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [hsum]
    have halg : -((-(R * B * R) * B * R) + (R * B * (-(R * B * R)))) =
        R * B * R * B * R + R * B * R * B * R := by noncomm_ring
    rw [halg, Matrix.trace_add, Complex.add_re]
    ring
  rw [hrew1, hrew2]
  exact hneg

/-- `s`-derivative identity for integration by parts in `s`:
`d/ds (- s Tr(J R(s) J R(s))) = - Tr(J R(s) J R(s)) + 2 s Tr(R(s) J R(s) J R(s))`. -/
theorem hasDerivAt_s_mul_trace_JRJR {d : ℕ} (A J : Matrix (Fin d) (Fin d) ℂ)
    {s : ℝ} (hunit : IsUnit (A + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det) :
    let R := (A + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹
    HasDerivAt (fun u : ℝ => -(u * (((J * (A + (u : ℂ) • 1)⁻¹ * J * (A + (u : ℂ) • 1)⁻¹).trace).re)))
      (-((J * R * J * R).trace).re + 2 * s * ((R * J * R * J * R).trace).re) s := by
  intro R
  have hM' : ∀ a b, HasDerivAt (fun u : ℝ => ((A + (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹) a b)
      ((-(R * R)) a b) s := fun a b => by
    simpa [R, Matrix.mul_one] using
      hasDerivAt_matrix_inv_entry A (1 : Matrix (Fin d) (Fin d) ℂ) hunit a b
  have hEntry : ∀ i j,
      HasDerivAt (fun u : ℝ => ((J * (A + (u : ℂ) • 1)⁻¹ * J * (A + (u : ℂ) • 1)⁻¹) i j))
        (((J * (-(R * R)) * J * R) + (J * R * J * (-(R * R)))) i j) s := by
    intro i j
    have hexp : (fun u : ℝ => ((J * (A + (u : ℂ) • 1)⁻¹ * J * (A + (u : ℂ) • 1)⁻¹) i j)) =
        fun u : ℝ => ∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
          (J i m * ((A + (u : ℂ) • 1)⁻¹) m l * J l k) * ((A + (u : ℂ) • 1)⁻¹) k j := by
      ext u
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hexp]
    have hsum : HasDerivAt
        (fun u : ℝ => ∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
          (J i m * ((A + (u : ℂ) • 1)⁻¹) m l * J l k) * ((A + (u : ℂ) • 1)⁻¹) k j)
        (∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
          ((J i m * (-(R * R)) m l * J l k) * R k j +
            (J i m * R m l * J l k) * (-(R * R)) k j)) s := by
      refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun m _ => ?_
      exact (((hM' m l).const_mul (J i m)).mul_const (J l k)).mul (hM' k j)
    convert hsum using 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_add_distrib]
  have htr : HasDerivAt
      (fun u : ℝ => ((J * (A + (u : ℂ) • 1)⁻¹ * J * (A + (u : ℂ) • 1)⁻¹).trace).re)
      ((((J * (-(R * R)) * J * R) + (J * R * J * (-(R * R)))).trace).re) s := by
    have hsum : HasDerivAt
        (fun u : ℝ => ∑ i : Fin d, ((J * (A + (u : ℂ) • 1)⁻¹ * J * (A + (u : ℂ) • 1)⁻¹) i i).re)
        (∑ i : Fin d, (((J * (-(R * R)) * J * R) + (J * R * J * (-(R * R)))) i i).re) s := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hEntry i i)
    have hrew1 : (fun u : ℝ => ((J * (A + (u : ℂ) • 1)⁻¹ * J * (A + (u : ℂ) • 1)⁻¹).trace).re) =
        fun u : ℝ => ∑ i : Fin d, ((J * (A + (u : ℂ) • 1)⁻¹ * J * (A + (u : ℂ) • 1)⁻¹) i i).re := by
      ext u; simp [Matrix.trace, Matrix.diag, Complex.re_sum]
    have hrew2 : ((((J * (-(R * R)) * J * R) + (J * R * J * (-(R * R)))).trace).re) =
        ∑ i : Fin d, (((J * (-(R * R)) * J * R) + (J * R * J * (-(R * R)))) i i).re := by
      simp [Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [hrew1, hrew2]; exact hsum
  have hprod := ((hasDerivAt_id s).fun_mul htr).fun_neg
  have hcyc1 : (J * R * R * J * R).trace = (R * J * R * J * R).trace := by
    calc (J * R * R * J * R).trace
        = (J * (R * R * J * R)).trace := by simp [Matrix.mul_assoc]
      _ = ((R * R * J * R) * J).trace := Matrix.trace_mul_comm _ _
      _ = (R * (R * J * R * J)).trace := by simp [Matrix.mul_assoc]
      _ = ((R * J * R * J) * R).trace := Matrix.trace_mul_comm _ _
      _ = (R * J * R * J * R).trace := by simp [Matrix.mul_assoc]
  have hcyc2 : (J * R * J * R * R).trace = (R * J * R * J * R).trace := by
    calc (J * R * J * R * R).trace
        = ((J * R * J * R) * R).trace := rfl
      _ = (R * (J * R * J * R)).trace := Matrix.trace_mul_comm _ _
      _ = (R * J * R * J * R).trace := by simp [Matrix.mul_assoc]
  have halg : (((J * (-(R * R))) * J) * R + (J * R * J) * (-(R * R))).trace =
      -((J * R * R * J * R).trace + (J * R * J * R * R).trace) := by
    have h1 : ((J * (-(R * R))) * J) * R + (J * R * J) * (-(R * R)) =
        -(J * R * R * J * R + J * R * J * R * R) := by noncomm_ring
    rw [h1, Matrix.trace_neg, Matrix.trace_add]
  convert hprod using 1
  · ext u; rfl
  · rw [halg, hcyc1, hcyc2]
    simp only [id_eq, one_mul, Complex.neg_re, Complex.add_re]
    ring

/-- 1D second-order Taylor identity with integral remainder on `[0, r]`:
if `f' = g` and `g' = h` on `[0, r]` with `h` continuous on `[0, r]`, then
`f r - f 0 - r * g 0 = ∫ t in 0..r, (r - t) * h t`. -/
theorem taylor_second_order_integral {f g h : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt g (h t) t)
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) r)) :
    f r - f 0 - r * g 0 = ∫ t in (0 : ℝ)..r, (r - t) * h t := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun u => f u + (r - u) * g u) ((r - t) * h t) t := by
    intro t ht
    rw [Set.uIcc_of_le hr] at ht
    have d1 := hf t ht
    have d2 : HasDerivAt (fun u => r - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub r
    have d3 := d2.mul (hg t ht)
    convert d1.add d3 using 1
    ring
  have hint : IntervalIntegrable (fun t => (r - t) * h t) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr]
    exact (continuousOn_const.sub continuousOn_id).mul hh
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-! ### Helper: PosSemidef / PosDef scalar multiplication by real scalars -/

private theorem posSemidef_real_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := hA.2 x
    have hcC : (0 : ℂ) ≤ (c : ℂ) := by rw [Complex.le_def]; exact ⟨by simpa using hc, by simp⟩
    exact mul_nonneg hcC h1

private theorem posDef_real_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := hA.2 hx
    have hcC : (0 : ℂ) < (c : ℂ) := by rw [Complex.lt_def]; exact ⟨by simpa using hc, by simp⟩
    exact mul_pos hcC h1

private theorem posDef_add_posSemidef' {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hB
  refine ⟨hA.1.add hB.1, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg (hA.2 hx) (hB.2 x)

private theorem trace_inv_shift_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {s : ℝ} (hs : 0 < s) :
    (((A + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹).trace).re =
      ∑ i : Fin d, (hA.isHermitian.eigenvalues i + s)⁻¹ := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  let lam := hA.isHermitian.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hA.eigenvalues_nonneg
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => ((lam i + s : ℝ) : ℂ))
  let Dinv : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (((lam i + s : ℝ) : ℂ))⁻¹)
  have hAspec : A + (s : ℂ) • 1 = U * D * Uᴴ := by
    have hspec : A = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ :=
      spectral_eq_conj hA.isHermitian
    rw [hspec]
    calc U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ + (s : ℂ) • 1
        = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ + U * ((s : ℂ) • 1) * Uᴴ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      _ = U * (Matrix.diagonal (fun i => (lam i : ℂ)) + (s : ℂ) • 1) * Uᴴ := by noncomm_ring
      _ = U * D * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [D, h]
  have hA_pos : (A + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
    rw [add_comm]
    exact posDef_add_posSemidef' (posDef_real_smul Matrix.PosDef.one hs) hA
  have hinv : (A + (s : ℂ) • 1)⁻¹ = U * Dinv * Uᴴ := by
    have hmul : (A + (s : ℂ) • 1) * (U * Dinv * Uᴴ) = 1 := by
      rw [hAspec]
      exact unitary_diag_inv hUU hU'U (fun i => ((lam i + s : ℝ) : ℂ))
        (fun i => by exact_mod_cast (by linarith [hlam_nn i] : lam i + s ≠ 0))
    calc (A + (s : ℂ) • 1)⁻¹ = (A + (s : ℂ) • 1)⁻¹ * 1 := by rw [Matrix.mul_one]
      _ = (A + (s : ℂ) • 1)⁻¹ * ((A + (s : ℂ) • 1) * (U * Dinv * Uᴴ)) := by rw [hmul]
      _ = ((A + (s : ℂ) • 1)⁻¹ * (A + (s : ℂ) • 1)) * (U * Dinv * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = U * Dinv * Uᴴ := by rw [posDef_inv_mul hA_pos, Matrix.one_mul]
  rw [hinv, trace_unitary_conj hU'U, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Dinv, Matrix.diag_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
  rfl

/-! ### Main Operator Resolvent Hessian Bound `D(V ‖ W) ≤ H_W(V - W)` -/

set_option maxHeartbeats 1200000 in
/-- Diagonal case of the operator resolvent Hessian bound:
for any density matrix `V` (`V.PosSemidef`, `V.trace = 1`) and positive diagonal density matrix
`W = diag(w)` (`w i > 0`, `∑ w i = 1`), `relEntropyNat V W ≤ bkmForm w (V - W)`. -/
theorem relEntropyNat_le_bkmForm_diag {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (hV_psd : V.PosSemidef) (hV_tr : V.trace = 1)
    (w : Fin d → ℝ) (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : Fin d, w i = 1) :
    let W : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (w i : ℂ))
    relEntropyNat V W ≤ bkmForm w (V - W) := by
  intro W
  let J : Matrix (Fin d) (Fin d) ℂ := V - W
  have hW_pos : W.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    rw [Complex.lt_def]
    exact ⟨by simpa using hw_pos i, by simp⟩
  have hW_tr : W.trace = 1 := by
    simp [W, Matrix.trace, Matrix.diag, ← Complex.ofReal_sum, hw_sum]
  have hJ_H : J.IsHermitian := hV_psd.isHermitian.sub hW_pos.isHermitian
  have hJ_tr_re : (J.trace).re = 0 := by
    simp [J, Matrix.trace_sub, hV_tr, hW_tr]
  let Wt : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => W + (t : ℂ) • J
  have hWt_eq : ∀ t : ℝ, Wt t = ((1 - t : ℝ) : ℂ) • W + (t : ℂ) • V := by
    intro t; ext i j; simp [Wt, J]; ring
  have hWt_psd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Wt t).PosSemidef := fun t ht => by
    rw [hWt_eq t]
    exact (posSemidef_real_smul hW_pos.posSemidef (by linarith [ht.2])).add
      (posSemidef_real_smul hV_psd ht.1)
  have hWt_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, (Wt t).PosDef := fun t ht => by
    rw [hWt_eq t]
    exact posDef_add_posSemidef' (posDef_real_smul hW_pos (by linarith [ht.2]))
      (posSemidef_real_smul hV_psd ht.1)
  have hWt_s_pos : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (s : ℝ), 0 ≤ s →
      (t < 1 ∨ 0 < s) → (Wt t + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
    intro t ht s hs hts
    rcases hts with ht1 | hs0
    · exact posDef_add_posSemidef' (hWt_pos t ⟨ht.1, ht1⟩) (posSemidef_real_smul Matrix.PosSemidef.one hs)
    · rw [add_comm]
      exact posDef_add_posSemidef' (posDef_real_smul Matrix.PosDef.one hs0) (hWt_psd t ht)
  -- Spectral evaluation of ∫_0^M (1/(1+s) - d + s Tr((A + sI)⁻¹)) ds for PSD A with Tr A = 1
  have hspec_int : ∀ (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) (hAtr : A.trace = 1)
      (M : ℝ) (hM : 0 < M),
      ∫ s in (0 : ℝ)..M,
        (1 / (1 + s) - (d : ℝ) + s * (((A + (s : ℂ) • 1)⁻¹).trace).re) =
      ∑ i : Fin d, (hA.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues i) +
        hA.isHermitian.eigenvalues i *
          Real.log ((1 + M) / (hA.isHermitian.eigenvalues i + M))) := by
    intro A hA hAtr M hM
    let lam := hA.isHermitian.eigenvalues
    have hlam_nn : ∀ i, 0 ≤ lam i := hA.eigenvalues_nonneg
    have hlam_sum : ∑ i : Fin d, lam i = 1 := by
      have h1 := hA.isHermitian.trace_eq_sum_eigenvalues
      have h2 := congrArg Complex.re h1
      simp only [hAtr, Complex.one_re, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_re] at h2
      exact h2.symm
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) M,
        1 / (1 + s) - (d : ℝ) + s * (((A + (s : ℂ) • 1)⁻¹).trace).re =
        ∑ i : Fin d, (lam i / (1 + s) - lam i / (lam i + s)) := by
      intro s hs
      rw [trace_inv_shift_re hA hs.1, Finset.mul_sum]
      have h1 : 1 / (1 + s) = ∑ i : Fin d, lam i / (1 + s) := by
        rw [← Finset.sum_div, hlam_sum]
      have h2 : (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
      rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : lam i + s ≠ 0 := by linarith [hlam_nn i, hs.1]
      change lam i / (1 + s) - 1 + s * (lam i + s)⁻¹ = lam i / (1 + s) - lam i / (lam i + s)
      field_simp [hne]; ring
    have hcongr : ∫ s in (0 : ℝ)..M,
        (1 / (1 + s) - (d : ℝ) + s * (((A + (s : ℂ) • 1)⁻¹).trace).re) =
        ∫ s in (0 : ℝ)..M, ∑ i : Fin d, (lam i / (1 + s) - lam i / (lam i + s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hae] with s _ hs_mem
      rw [Set.uIoc_of_le hM.le] at hs_mem
      exact hpt s hs_mem
    rw [hcongr, int_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => integral_scalar_log_cutoff (hlam_nn i) hM
    · intro i _
      by_cases hi : lam i = 0
      · simp [hi]
      · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hi)
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hM.le]
        exact (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
          (fun s hs => by change 1 + s ≠ 0; linarith [hs.1])).sub
          (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
          (fun s hs => by change lam i + s ≠ 0; linarith [hs.1]))
  let FM : ℝ → ℝ → ℝ := fun M t =>
    (∫ s in (0 : ℝ)..M, (1 / (1 + s) - (d : ℝ) + s * (((Wt t + (s : ℂ) • 1)⁻¹).trace).re)) -
      ∑ i : Fin d, (Wt t i i).re * Real.log (w i)
  let GM0 : ℝ → ℝ := fun M =>
    -(∫ s in (0 : ℝ)..M, s * (((((W + (s : ℂ) • 1)⁻¹) * J * ((W + (s : ℂ) • 1)⁻¹)).trace).re)) -
      ∑ i : Fin d, (J i i).re * Real.log (w i)
  -- Main inequality for fixed M > 0 and r ∈ (0, 1)
  have hFM_bound_r : ∀ (M : ℝ), 0 < M → ∀ (r : ℝ), 0 < r → r < 1 →
      FM M r - FM M 0 - r * GM0 M ≤ bkmForm w J := by
    intro M hM r hr0 hr1
    have hunit_ts : ∀ t ∈ Set.Icc (0 : ℝ) r, ∀ s ∈ Set.Icc (0 : ℝ) M,
        IsUnit (Wt t + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det := fun t ht s hs =>
      posDef_isUnit_det (hWt_s_pos t ⟨ht.1, ht.2.trans hr1.le⟩ s hs.1 (Or.inl (lt_of_le_of_lt ht.2 hr1)))
    let R : ℝ → ℝ → Matrix (Fin d) (Fin d) ℂ := fun t s => (Wt t + (s : ℂ) • 1)⁻¹
    let hfun : ℝ → ℝ → ℝ := fun t s =>
      2 * s * (((R t s * J * R t s * J * R t s).trace).re)
    have hR_entry_cont : ∀ i j,
        ContinuousOn (fun p : ℝ × ℝ => (R p.1 p.2) i j) (Set.Icc 0 r ×ˢ Set.Icc 0 M) := by
      intro i j
      have hM : ∀ a b, Continuous (fun p : ℝ × ℝ => (Wt p.1 + (p.2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) a b) :=
        fun a b => by
          have : (fun p : ℝ × ℝ => (Wt p.1 + (p.2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) a b) =
              fun p => W a b + (p.1 : ℂ) * J a b + (p.2 : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) a b := by
            ext p; simp [Wt]
          rw [this]
          exact (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
      have hdet := continuous_det_of_continuous_entries _ hM
      have hadj := continuous_adjugate_entry _ hM i j
      have heq : (fun p : ℝ × ℝ => (R p.1 p.2) i j) =
          fun p => ((Wt p.1 + (p.2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det)⁻¹ *
            (Wt p.1 + (p.2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).adjugate i j := by
        ext p; simp [R, Matrix.inv_def]
      rw [heq]
      refine (ContinuousOn.inv₀ hdet.continuousOn ?_).mul hadj.continuousOn
      intro p hp
      exact isUnit_iff_ne_zero.mp (hunit_ts p.1 hp.1 p.2 hp.2)
    have hh_cont : ContinuousOn (fun p : ℝ × ℝ => (r - p.1) * hfun p.1 p.2)
        (Set.Icc 0 r ×ˢ Set.Icc 0 M) := by
      have htr_cont : ContinuousOn (fun p : ℝ × ℝ => ((R p.1 p.2 * J * R p.1 p.2 * J * R p.1 p.2).trace).re)
          (Set.Icc 0 r ×ˢ Set.Icc 0 M) := by
        have hexp : (fun p : ℝ × ℝ => ((R p.1 p.2 * J * R p.1 p.2 * J * R p.1 p.2).trace).re) =
            fun p => ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              ((R p.1 p.2) i e * J e c * (R p.1 p.2) c b * J b a * (R p.1 p.2) a i).re := by
          ext p; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
            Complex.re_sum]
        rw [hexp]
        refine contOn_sum Finset.univ _ _ fun i _ => contOn_sum Finset.univ _ _ fun a _ =>
          contOn_sum Finset.univ _ _ fun b _ => contOn_sum Finset.univ _ _ fun c _ =>
            contOn_sum Finset.univ _ _ fun e _ => ?_
        exact Complex.continuous_re.comp_continuousOn
          (((((hR_entry_cont i e).mul continuousOn_const).mul (hR_entry_cont c b)).mul
            continuousOn_const).mul (hR_entry_cont a i))
      exact (continuousOn_const.sub continuousOn_fst).mul
        ((continuousOn_const.mul continuousOn_snd).mul htr_cont)
    -- Pointwise Taylor in t for each s ∈ [0, M]
    have hpt_taylor : ∀ s ∈ Set.Icc (0 : ℝ) M,
        s * ((R r s).trace).re - s * ((R 0 s).trace).re -
          r * (-(s * (((R 0 s * J * R 0 s).trace).re))) =
        ∫ t in (0 : ℝ)..r, (r - t) * hfun t s := by
      intro s hs
      have hR_eq : ∀ u : ℝ, R u s = ((W + (s : ℂ) • 1) + (u : ℂ) • J)⁻¹ := fun u => by
        have hA : Wt u + (s : ℂ) • 1 = (W + (s : ℂ) • 1) + (u : ℂ) • J := by
          simp only [Wt]; abel
        simp only [R, hA]
      refine taylor_second_order_integral hr0.le
        (f := fun u => s * ((R u s).trace).re)
        (g := fun u => -(s * (((R u s * J * R u s).trace).re)))
        (h := fun u => hfun u s) ?_ ?_ ?_
      · intro t ht
        have hu : IsUnit ((W + (s : ℂ) • 1) + (t : ℂ) • J).det := by
          have hA : Wt t + (s : ℂ) • 1 = (W + (s : ℂ) • 1) + (t : ℂ) • J := by simp only [Wt]; abel
          rw [← hA]; exact hunit_ts t ht s hs
        have hd1 := (hasDerivAt_trace_re_inv (W + (s : ℂ) • 1) J hu).const_mul s
        have h1 : (fun u : ℝ => s * ((R u s).trace).re) =
            fun u : ℝ => s * (((W + (s : ℂ) • 1) + (u : ℂ) • J)⁻¹.trace).re := by
          ext u; rw [hR_eq u]
        have h2 : -(s * (((R t s * J * R t s).trace).re)) =
            s * -((((W + (s : ℂ) • 1) + (t : ℂ) • J)⁻¹ * J * ((W + (s : ℂ) • 1) + (t : ℂ) • J)⁻¹).trace).re := by
          rw [hR_eq t]; ring
        rw [h1, h2]; exact hd1
      · intro t ht
        have hu : IsUnit ((W + (s : ℂ) • 1) + (t : ℂ) • J).det := by
          have hA : Wt t + (s : ℂ) • 1 = (W + (s : ℂ) • 1) + (t : ℂ) • J := by simp only [Wt]; abel
          rw [← hA]; exact hunit_ts t ht s hs
        have hd2 := (hasDerivAt_neg_trace_re_RBR (W + (s : ℂ) • 1) J hu).const_mul s
        have h1 : (fun u : ℝ => -(s * (((R u s * J * R u s).trace).re))) =
            fun u : ℝ => s * -((((W + (s : ℂ) • 1) + (u : ℂ) • J)⁻¹ * J *
              ((W + (s : ℂ) • 1) + (u : ℂ) • J)⁻¹).trace).re := by
          ext u; rw [hR_eq u]; ring
        have h2 : hfun t s = s * (2 * ((((W + (s : ℂ) • 1) + (t : ℂ) • J)⁻¹ * J *
            ((W + (s : ℂ) • 1) + (t : ℂ) • J)⁻¹ * J *
            ((W + (s : ℂ) • 1) + (t : ℂ) • J)⁻¹).trace).re) := by
          simp only [hfun, hR_eq t]; ring
        rw [h1, h2]; exact hd2
      · have hR_t : ∀ i j, ContinuousOn (fun t => (R t s) i j) (Set.Icc 0 r) := fun i j t ht => by
          have hu : IsUnit ((W + (s : ℂ) • 1) + (t : ℂ) • J).det := by
            have hA : Wt t + (s : ℂ) • 1 = (W + (s : ℂ) • 1) + (t : ℂ) • J := by simp only [Wt]; abel
            rw [← hA]; exact hunit_ts t ht s hs
          have hc := (continuousAt_matrix_inv_entry (W + (s : ℂ) • 1) J hu i j).continuousWithinAt (s := Set.Icc 0 r)
          have hfun_eq : (fun u : ℝ => (R u s) i j) =
              fun u : ℝ => (((W + (s : ℂ) • 1) + (u : ℂ) • J)⁻¹) i j := funext fun u => by rw [hR_eq u]
          rwa [hfun_eq]
        have hexp : (fun t => hfun t s) = fun t => 2 * s *
            ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              ((R t s) i e * J e c * (R t s) c b * J b a * (R t s) a i).re := by
          ext t; simp only [hfun, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
            Complex.re_sum]
        rw [hexp]
        have hsum_c : ContinuousOn (fun t =>
            ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              ((R t s) i e * J e c * (R t s) c b * J b a * (R t s) a i).re) (Set.Icc 0 r) := by
          refine contOn_sum Finset.univ _ _ fun i _ =>
            contOn_sum Finset.univ _ _ fun a _ => contOn_sum Finset.univ _ _ fun b _ =>
              contOn_sum Finset.univ _ _ fun c _ => contOn_sum Finset.univ _ _ fun e _ => ?_
          exact Complex.continuous_re.comp_continuousOn
            (((((hR_t i e).mul continuousOn_const).mul (hR_t c b)).mul
              continuousOn_const).mul (hR_t a i))
        exact continuousOn_const.mul hsum_c
    have hFM_diff : FM M r - FM M 0 - r * GM0 M =
        ∫ s in (0 : ℝ)..M, (∫ t in (0 : ℝ)..r, (r - t) * hfun t s) := by
      have hlin_cancel :
          (∑ i : Fin d, (Wt r i i).re * Real.log (w i)) -
          (∑ i : Fin d, (Wt 0 i i).re * Real.log (w i)) -
          r * (∑ i : Fin d, (J i i).re * Real.log (w i)) = 0 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : (Wt r i i).re = (W i i).re + r * (J i i).re := by simp [Wt]
        have h0 : (Wt 0 i i).re = (W i i).re := by simp [Wt]
        rw [h1, h0]; ring
      have hR_s_cont : ∀ t ∈ Set.Icc (0 : ℝ) r, ∀ i j,
          ContinuousOn (fun s => (R t s) i j) (Set.Icc 0 M) := fun t ht i j s hs =>
        (continuousAt_matrix_inv_entry (Wt t) (1 : Matrix (Fin d) (Fin d) ℂ)
          (hunit_ts t ht s hs) i j).continuousWithinAt
      have hint_tr : ∀ t ∈ Set.Icc (0 : ℝ) r, IntervalIntegrable
          (fun s => 1 / (1 + s) - (d : ℝ) + s * ((R t s).trace).re) volume 0 M := fun t ht => by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hM.le]
        have htr : ContinuousOn (fun s => ((R t s).trace).re) (Set.Icc 0 M) := by
          have : (fun s => ((R t s).trace).re) = fun s => ∑ i : Fin d, ((R t s) i i).re := by
            ext s; simp [Matrix.trace, Matrix.diag, Complex.re_sum]
          rw [this]
          exact contOn_sum Finset.univ _ _ fun i _ =>
            Complex.continuous_re.comp_continuousOn (hR_s_cont t ht i i)
        exact ((ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
          (fun s hs => by change 1 + s ≠ 0; linarith [hs.1])).sub continuousOn_const).add
            (continuousOn_id.mul htr)
      have hint_g : IntervalIntegrable
          (fun s => s * (((R 0 s * J * R 0 s).trace).re)) volume 0 M := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hM.le]
        have hexp : (fun s => ((R 0 s * J * R 0 s).trace).re) =
            fun s => ∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin d,
              ((R 0 s) i l * J l k * (R 0 s) k i).re := by
          ext s; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
            Complex.re_sum]
        have htr : ContinuousOn (fun s => ((R 0 s * J * R 0 s).trace).re) (Set.Icc 0 M) := by
          rw [hexp]
          refine contOn_sum Finset.univ _ _ fun i _ => contOn_sum Finset.univ _ _ fun k _ =>
            contOn_sum Finset.univ _ _ fun l _ => ?_
          exact Complex.continuous_re.comp_continuousOn
            (((hR_s_cont 0 ⟨le_rfl, hr0.le⟩ i l).mul continuousOn_const).mul
              (hR_s_cont 0 ⟨le_rfl, hr0.le⟩ k i))
        exact continuousOn_id.mul htr
      have hint_r := hint_tr r ⟨hr0.le, le_rfl⟩
      have hint_0 := hint_tr 0 ⟨le_rfl, hr0.le⟩
      have hFM_eq : FM M r - FM M 0 - r * GM0 M =
          ∫ s in (0 : ℝ)..M,
            (s * ((R r s).trace).re - s * ((R 0 s).trace).re -
              r * (-(s * (((R 0 s * J * R 0 s).trace).re)))) := by
        have hR0 : ∀ s, R 0 s = (W + (s : ℂ) • 1)⁻¹ := fun s => by simp [R, Wt]
        have hsub1 : (∫ s in (0 : ℝ)..M, (1 / (1 + s) - (d : ℝ) + s * ((R r s).trace).re)) -
            (∫ s in (0 : ℝ)..M, (1 / (1 + s) - (d : ℝ) + s * ((R 0 s).trace).re)) +
            r * (∫ s in (0 : ℝ)..M, s * (((R 0 s * J * R 0 s).trace).re)) =
            ∫ s in (0 : ℝ)..M,
              (s * ((R r s).trace).re - s * ((R 0 s).trace).re -
                r * (-(s * (((R 0 s * J * R 0 s).trace).re)))) := by
          rw [← intervalIntegral.integral_sub hint_r hint_0,
            ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hint_r.sub hint_0) (hint_g.const_mul r)]
          refine intervalIntegral.integral_congr fun s _ => by ring
        have hrew : (∫ s in (0 : ℝ)..M, s * ((((W + (s : ℂ) • 1)⁻¹ * J * (W + (s : ℂ) • 1)⁻¹).trace).re)) =
            ∫ s in (0 : ℝ)..M, s * (((R 0 s * J * R 0 s).trace).re) :=
          intervalIntegral.integral_congr fun s _ => by rw [hR0 s]
        simp only [FM, GM0, hrew]
        change ((∫ s in (0 : ℝ)..M, (1 / (1 + s) - (d : ℝ) + s * ((R r s).trace).re)) -
            ∑ i : Fin d, (Wt r i i).re * Real.log (w i)) -
          ((∫ s in (0 : ℝ)..M, (1 / (1 + s) - (d : ℝ) + s * ((R 0 s).trace).re)) -
            ∑ i : Fin d, (Wt 0 i i).re * Real.log (w i)) -
          r * (-(∫ s in (0 : ℝ)..M, s * (((R 0 s * J * R 0 s).trace).re)) -
            ∑ i : Fin d, (J i i).re * Real.log (w i)) = _
        linarith [hsub1, hlin_cancel]
      rw [hFM_eq]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hM.le] at hs
      exact hpt_taylor s hs
    have hswap : (∫ s in (0 : ℝ)..M, (∫ t in (0 : ℝ)..r, (r - t) * hfun t s)) =
        ∫ t in (0 : ℝ)..r, (r - t) * (∫ s in (0 : ℝ)..M, hfun t s) := by
      have hint_prod : Integrable (fun p : ℝ × ℝ => (r - p.1) * hfun p.1 p.2)
          ((volume.restrict (Set.Ioc 0 r)).prod (volume.restrict (Set.Ioc 0 M))) := by
        rw [Measure.prod_restrict]
        have hcomp : IsCompact (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) M) :=
          isCompact_Icc.prod isCompact_Icc
        exact (hh_cont.integrableOn_compact hcomp).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      simp_rw [intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_of_le hM.le]
      rw [← MeasureTheory.integral_integral_swap hint_prod]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      rw [MeasureTheory.integral_const_mul]
    -- Bound ∫_0^M hfun t s ds ≤ bkmForm w J / (1 - t)
    have hH_le : ∀ t ∈ Set.Icc (0 : ℝ) r,
        (∫ s in (0 : ℝ)..M, hfun t s) ≤ bkmForm w J / (1 - t) := by
      intro t ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr1
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have hR_s : ∀ i j, ContinuousOn (fun s => (R t s) i j) (Set.Icc 0 M) := fun i j s hs =>
        (continuousAt_matrix_inv_entry (Wt t) (1 : Matrix (Fin d) (Fin d) ℂ)
          (hunit_ts t ht s hs) i j).continuousWithinAt
      have hint_JRJR : IntervalIntegrable
          (fun s => ((J * R t s * J * R t s).trace).re) volume 0 M := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hM.le]
        have hexp : (fun s => ((J * R t s * J * R t s).trace).re) =
            fun s => ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
              (J i c * (R t s) c b * J b a * (R t s) a i).re := by
          ext s; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
            Complex.re_sum]
        rw [hexp]
        refine contOn_sum Finset.univ _ _ fun i _ => contOn_sum Finset.univ _ _ fun a _ =>
          contOn_sum Finset.univ _ _ fun b _ => contOn_sum Finset.univ _ _ fun c _ => ?_
        exact Complex.continuous_re.comp_continuousOn
          (((continuousOn_const.mul (hR_s c b)).mul continuousOn_const).mul (hR_s a i))
      have hint_h : IntervalIntegrable (fun s => hfun t s) volume 0 M := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hM.le]
        have hexp : (fun s => hfun t s) = fun s => 2 * s *
            ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              ((R t s) i e * J e c * (R t s) c b * J b a * (R t s) a i).re := by
          ext s; simp only [hfun, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
            Complex.re_sum]
        rw [hexp]
        have hsum_c : ContinuousOn (fun s =>
            ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              ((R t s) i e * J e c * (R t s) c b * J b a * (R t s) a i).re) (Set.Icc 0 M) := by
          refine contOn_sum Finset.univ _ _ fun i _ =>
            contOn_sum Finset.univ _ _ fun a _ => contOn_sum Finset.univ _ _ fun b _ =>
              contOn_sum Finset.univ _ _ fun c _ => contOn_sum Finset.univ _ _ fun e _ => ?_
          exact Complex.continuous_re.comp_continuousOn
            (((((hR_s i e).mul continuousOn_const).mul (hR_s c b)).mul
              continuousOn_const).mul (hR_s a i))
        exact (continuousOn_const.mul continuousOn_id).mul hsum_c
      have hderiv_s : ∀ s ∈ Set.uIcc (0 : ℝ) M,
          HasDerivAt (fun u => -(u * ((J * R t u * J * R t u).trace).re))
            (-((J * R t s * J * R t s).trace).re + hfun t s) s := by
        intro s hs
        rw [Set.uIcc_of_le hM.le] at hs
        exact hasDerivAt_s_mul_trace_JRJR (Wt t) J (hunit_ts t ht s hs)
      have hneg_int : IntervalIntegrable (fun y => -((J * R t y * J * R t y).trace).re) volume 0 M :=
        hint_JRJR.neg
      have hibp := integral_eq_sub_of_hasDerivAt hderiv_s (hneg_int.add hint_h)
      rw [intervalIntegral.integral_add hneg_int hint_h, intervalIntegral.integral_neg] at hibp
      have hM_nonneg : 0 ≤ M * ((J * R t M * J * R t M).trace).re := by
        have hR_psd : (R t M).PosSemidef :=
          (posDef_inv (hWt_s_pos t ⟨ht.1, ht1.le⟩ M hM.le (Or.inl ht1))).posSemidef
        have htr_nn : 0 ≤ ((J * R t M * J * R t M).trace).re :=
          trace_posSemidef_mul_nonneg (posSemidef_conj_hermitian hJ_H hR_psd) hR_psd
        exact mul_nonneg hM.le htr_nn
      have hibp_le : (∫ s in (0 : ℝ)..M, hfun t s) ≤
          ∫ s in (0 : ℝ)..M, ((J * R t s * J * R t s).trace).re := by
        simp only [zero_mul, neg_zero, sub_zero] at hibp
        linarith
      let Rtilde : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s =>
        Matrix.diagonal (fun i => ((((1 - t) * w i + s)⁻¹ : ℝ) : ℂ))
      have hRtilde_eq : ∀ s ∈ Set.Icc (0 : ℝ) M,
          (((1 - t : ℝ) : ℂ) • W + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ = Rtilde s := by
        intro s hs
        have hA_pos : (((1 - t : ℝ) : ℂ) • W + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
          posDef_add_posSemidef' (posDef_real_smul hW_pos h1t_pos)
            (posSemidef_real_smul Matrix.PosSemidef.one hs.1)
        have hmul : (((1 - t : ℝ) : ℂ) • W + (s : ℂ) • 1) * Rtilde s = 1 := by
          ext i j
          simp only [Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, W, Rtilde,
            Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            have hne : (((1 - t) * w i + s : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (by nlinarith [hw_pos i, hs.1] : (1 - t) * w i + s ≠ 0)
            simp only [↓reduceIte, mul_one]
            have hrew : ((1 - t : ℝ) : ℂ) * (w i : ℂ) + (s : ℂ) = (((1 - t) * w i + s : ℝ) : ℂ) := by
              push_cast; ring
            rw [hrew, Complex.ofReal_inv, mul_inv_cancel₀ hne]
          · simp [hij]
        calc (((1 - t : ℝ) : ℂ) • W + (s : ℂ) • 1)⁻¹
            = (((1 - t : ℝ) : ℂ) • W + (s : ℂ) • 1)⁻¹ * 1 := by rw [Matrix.mul_one]
          _ = (((1 - t : ℝ) : ℂ) • W + (s : ℂ) • 1)⁻¹ *
                ((((1 - t : ℝ) : ℂ) • W + (s : ℂ) • 1) * Rtilde s) := by rw [hmul]
          _ = Rtilde s := by rw [← Matrix.mul_assoc, posDef_inv_mul hA_pos, Matrix.one_mul]
      have hpt_mono : ∀ s ∈ Set.Icc (0 : ℝ) M,
          ((J * R t s * J * R t s).trace).re ≤
          ∑ i : Fin d, ∑ j : Fin d,
            Complex.normSq (J i j) / (((1 - t) * w i + s) * ((1 - t) * w j + s)) := by
        intro s hs
        have hA_pos : (((1 - t : ℝ) : ℂ) • W + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
          posDef_add_posSemidef' (posDef_real_smul hW_pos h1t_pos)
            (posSemidef_real_smul Matrix.PosSemidef.one hs.1)
        have hB_pos : (Wt t + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
          hWt_s_pos t ⟨ht.1, ht1.le⟩ s hs.1 (Or.inl ht1)
        have hBA : ((Wt t + (s : ℂ) • 1) - (((1 - t : ℝ) : ℂ) • W + (s : ℂ) • 1)).PosSemidef := by
          have heq : (Wt t + (s : ℂ) • 1) - (((1 - t : ℝ) : ℂ) • W + (s : ℂ) • 1) = (t : ℂ) • V := by
            rw [hWt_eq t]; abel
          rw [heq]
          exact posSemidef_real_smul hV_psd ht.1
        have hinv_le := posDef_inv_anti hA_pos hB_pos hBA
        rw [hRtilde_eq s hs] at hinv_le
        have htr_le := trace_J_mul_mono hJ_H (posDef_inv hB_pos).posSemidef
          (by rw [← hRtilde_eq s hs]; exact (posDef_inv hA_pos).posSemidef) hinv_le
        refine htr_le.trans (le_of_eq ?_)
        have hdiag_mul : (J * Rtilde s * J * Rtilde s).trace =
            ∑ i : Fin d, ∑ j : Fin d,
              J i j * ((((1 - t) * w j + s)⁻¹ : ℝ) : ℂ) * J j i *
                ((((1 - t) * w i + s)⁻¹ : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag_apply, Rtilde, Matrix.mul_diagonal]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_diagonal]
        rw [hdiag_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji : J j i = star (J i j) := by
          have := congrFun (congrFun hJ_H j) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hji, Complex.star_def]
        have hmul : J i j * ((((1 - t) * w j + s)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (J i j) *
            ((((1 - t) * w i + s)⁻¹ : ℝ) : ℂ) =
            ((Complex.normSq (J i j) / (((1 - t) * w i + s) * ((1 - t) * w j + s)) : ℝ) : ℂ) := by
          have hns : J i j * (starRingEnd ℂ) (J i j) = (Complex.normSq (J i j) : ℂ) :=
            Complex.mul_conj (J i j)
          calc J i j * ((((1 - t) * w j + s)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (J i j) *
                ((((1 - t) * w i + s)⁻¹ : ℝ) : ℂ)
              = (J i j * (starRingEnd ℂ) (J i j)) *
                  (((((1 - t) * w i + s)⁻¹ * ((1 - t) * w j + s)⁻¹ : ℝ) : ℂ)) := by
                push_cast; ring
            _ = ((Complex.normSq (J i j) / (((1 - t) * w i + s) * ((1 - t) * w j + s)) : ℝ) : ℂ) := by
                rw [hns, ← Complex.ofReal_mul]; congr 1; rw [div_eq_mul_inv, mul_inv]
        rw [hmul, Complex.ofReal_re]
      have hint_rhs : IntervalIntegrable
          (fun s => ∑ i : Fin d, ∑ j : Fin d,
            Complex.normSq (J i j) / (((1 - t) * w i + s) * ((1 - t) * w j + s))) volume 0 M := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hM.le]
        refine contOn_sum Finset.univ _ _ fun i _ => contOn_sum Finset.univ _ _ fun j _ => ?_
        exact ContinuousOn.div continuousOn_const
          ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id))
          (fun s hs => by change ((1 - t) * w i + s) * ((1 - t) * w j + s) ≠ 0; exact mul_ne_zero (by nlinarith [hw_pos i, hs.1]) (by nlinarith [hw_pos j, hs.1]))
      have hmono := intervalIntegral.integral_mono_on hM.le hint_JRJR hint_rhs hpt_mono
      have hsum_int :
          (∫ s in (0 : ℝ)..M, ∑ i : Fin d, ∑ j : Fin d,
            Complex.normSq (J i j) / (((1 - t) * w i + s) * ((1 - t) * w j + s))) ≤
          bkmForm w J / (1 - t) := by
        rw [int_finset_sum]
        · unfold bkmForm
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [int_finset_sum]
          · rw [Finset.sum_div]
            refine Finset.sum_le_sum fun j _ => ?_
            have hrew : (fun s => Complex.normSq (J i j) / (((1 - t) * w i + s) * ((1 - t) * w j + s))) =
                fun s => Complex.normSq (J i j) * (1 / (((1 - t) * w i + s) * ((1 - t) * w j + s))) := by
              ext s; ring
            rw [hrew, intervalIntegral.integral_const_mul]
            have hle := integral_inv_mul_le_logDivDiff
              (mul_pos h1t_pos (hw_pos i)) (mul_pos h1t_pos (hw_pos j)) hM
            have hscale : logDivDiff ((1 - t) * w i) ((1 - t) * w j) = logDivDiff (w i) (w j) / (1 - t) := by
              unfold logDivDiff
              by_cases hij : w i = w j
              · rw [hij]; simp only [↓reduceIte]; field_simp [h1t_pos.ne']
              · have hij' : (1 - t) * w i ≠ (1 - t) * w j := fun h =>
                  hij (mul_left_cancel₀ h1t_pos.ne' h)
                simp only [hij, hij', ↓reduceIte]
                rw [Real.log_mul h1t_pos.ne' (hw_pos i).ne', Real.log_mul h1t_pos.ne' (hw_pos j).ne']
                have hsub : w i - w j ≠ 0 := sub_ne_zero.mpr hij
                field_simp [h1t_pos.ne', hsub]; ring
            rw [hscale] at hle
            calc Complex.normSq (J i j) * _
                ≤ Complex.normSq (J i j) * (logDivDiff (w i) (w j) / (1 - t)) :=
                  mul_le_mul_of_nonneg_left hle (Complex.normSq_nonneg _)
              _ = Complex.normSq (J i j) * logDivDiff (w i) (w j) / (1 - t) := by ring
          · intro j _
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le hM.le]
            exact ContinuousOn.div continuousOn_const
              ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id))
              (fun s hs => by change ((1 - t) * w i + s) * ((1 - t) * w j + s) ≠ 0; exact mul_ne_zero (by nlinarith [hw_pos i, hs.1]) (by nlinarith [hw_pos j, hs.1]))
        · intro i _
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hM.le]
          exact contOn_sum Finset.univ _ _ fun j _ =>
            ContinuousOn.div continuousOn_const
              ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id))
              (fun s hs => by change ((1 - t) * w i + s) * ((1 - t) * w j + s) ≠ 0; exact mul_ne_zero (by nlinarith [hw_pos i, hs.1]) (by nlinarith [hw_pos j, hs.1]))
      exact hibp_le.trans (hmono.trans hsum_int)
    have hbkm_nn : 0 ≤ bkmForm w J := by
      unfold bkmForm
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (Complex.normSq_nonneg _) ?_
      rw [logDivDiff_eq_gFn (hw_pos i) (hw_pos j)]
      exact div_nonneg (gFn_pos _).le (hw_pos j).le
    rw [hFM_diff, hswap]
    have hint_t : IntervalIntegrable
        (fun t => (r - t) * (∫ s in (0 : ℝ)..M, hfun t s)) volume 0 r := by
      have hcont_t : ContinuousOn (fun t => ∫ s in (0 : ℝ)..M, (r - t) * hfun t s) (Set.Icc 0 r) := by
        have hcomp : IsCompact (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) M) :=
          isCompact_Icc.prod isCompact_Icc
        have huc := hcomp.uniformContinuousOn_of_continuous hh_cont
        rw [Metric.continuousOn_iff]
        intro t₀ ht₀ ε hε
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (M + 1)) (by positivity)
        refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
        rw [Real.dist_eq]
        have hi1 : IntervalIntegrable (fun s => (r - t) * hfun t s) volume 0 M := by
          have hR_s : ∀ i j, ContinuousOn (fun s => (R t s) i j) (Set.Icc 0 M) := fun i j s hs =>
            (continuousAt_matrix_inv_entry (Wt t) (1 : Matrix (Fin d) (Fin d) ℂ)
              (hunit_ts t ht s hs) i j).continuousWithinAt
          have hexp : (fun s => hfun t s) = fun s => 2 * s *
              ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
                ((R t s) i e * J e c * (R t s) c b * J b a * (R t s) a i).re := by
            ext s; simp only [hfun, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
              Complex.re_sum]
          have hcont_h : ContinuousOn (fun s => hfun t s) (Set.Icc 0 M) := by
            rw [hexp]
            have hsum_c : ContinuousOn (fun s =>
                ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
                  ((R t s) i e * J e c * (R t s) c b * J b a * (R t s) a i).re) (Set.Icc 0 M) := by
              refine contOn_sum Finset.univ _ _ fun i _ =>
                contOn_sum Finset.univ _ _ fun a _ => contOn_sum Finset.univ _ _ fun b _ =>
                  contOn_sum Finset.univ _ _ fun c _ => contOn_sum Finset.univ _ _ fun e _ => ?_
              exact Complex.continuous_re.comp_continuousOn
                (((((hR_s i e).mul continuousOn_const).mul (hR_s c b)).mul
                  continuousOn_const).mul (hR_s a i))
            exact (continuousOn_const.mul continuousOn_id).mul hsum_c
          exact (continuousOn_const.mul hcont_h).intervalIntegrable_of_Icc hM.le
        have hi2 : IntervalIntegrable (fun s => (r - t₀) * hfun t₀ s) volume 0 M := by
          have hR_s : ∀ i j, ContinuousOn (fun s => (R t₀ s) i j) (Set.Icc 0 M) := fun i j s hs =>
            (continuousAt_matrix_inv_entry (Wt t₀) (1 : Matrix (Fin d) (Fin d) ℂ)
              (hunit_ts t₀ ht₀ s hs) i j).continuousWithinAt
          have hexp : (fun s => hfun t₀ s) = fun s => 2 * s *
              ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
                ((R t₀ s) i e * J e c * (R t₀ s) c b * J b a * (R t₀ s) a i).re := by
            ext s; simp only [hfun, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
              Complex.re_sum]
          have hcont_h : ContinuousOn (fun s => hfun t₀ s) (Set.Icc 0 M) := by
            rw [hexp]
            have hsum_c : ContinuousOn (fun s =>
                ∑ i : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
                  ((R t₀ s) i e * J e c * (R t₀ s) c b * J b a * (R t₀ s) a i).re) (Set.Icc 0 M) := by
              refine contOn_sum Finset.univ _ _ fun i _ =>
                contOn_sum Finset.univ _ _ fun a _ => contOn_sum Finset.univ _ _ fun b _ =>
                  contOn_sum Finset.univ _ _ fun c _ => contOn_sum Finset.univ _ _ fun e _ => ?_
              exact Complex.continuous_re.comp_continuousOn
                (((((hR_s i e).mul continuousOn_const).mul (hR_s c b)).mul
                  continuousOn_const).mul (hR_s a i))
            exact (continuousOn_const.mul continuousOn_id).mul hsum_c
          exact (continuousOn_const.mul hcont_h).intervalIntegrable_of_Icc hM.le
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hbound : ‖∫ s in (0 : ℝ)..M, ((r - t) * hfun t s - (r - t₀) * hfun t₀ s)‖ ≤
            (ε / (M + 1)) * |M - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
          rw [Set.uIoc_of_le hM.le] at hs
          have hps : dist (t, s) (t₀, s) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
          exact (hδ (t, s) ⟨ht, Set.Ioc_subset_Icc_self hs⟩ (t₀, s) ⟨ht₀, Set.Ioc_subset_Icc_self hs⟩ hps).le
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hM] at hbound
        have hlt : ε / (M + 1) * M < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
        exact lt_of_le_of_lt hbound hlt
      have hcont_t' : ContinuousOn (fun t => (r - t) * (∫ s in (0 : ℝ)..M, hfun t s)) (Set.Icc 0 r) :=
        hcont_t.congr fun t _ => (intervalIntegral.integral_const_mul (r - t) (hfun t)).symm
      exact hcont_t'.intervalIntegrable_of_Icc hr0.le
    have hle_const := intervalIntegral.integral_mono_on hr0.le hint_t
      (continuous_const.intervalIntegrable 0 r) (fun t ht => by
        have hrt : 0 ≤ r - t := by linarith [ht.2]
        have h1t : 0 < 1 - t := by linarith [ht.2]
        have hle1 : r - t ≤ 1 - t := by linarith
        calc (r - t) * (∫ s in (0 : ℝ)..M, hfun t s)
            ≤ (r - t) * (bkmForm w J / (1 - t)) := mul_le_mul_of_nonneg_left (hH_le t ht) hrt
          _ = ((r - t) / (1 - t)) * bkmForm w J := by ring
          _ ≤ 1 * bkmForm w J :=
              mul_le_mul_of_nonneg_right ((div_le_one h1t).mpr hle1) hbkm_nn
          _ = bkmForm w J := one_mul _)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle_const
    nlinarith
  -- Let r → 1⁻ for fixed M > 0 using Dominated Convergence on (0, M]
  have hFM_bound_1 : ∀ (M : ℝ), 0 < M → FM M 1 - FM M 0 - GM0 M ≤ bkmForm w J := by
    intro M hM
    have hlim_FM : Tendsto (fun r : ℝ => FM M r) (nhdsWithin 1 (Set.Iio 1)) (nhds (FM M 1)) := by
      have hlim_int : Tendsto
          (fun r : ℝ => ∫ s in (0 : ℝ)..M,
            (1 / (1 + s) - (d : ℝ) + s * (((Wt r + (s : ℂ) • 1)⁻¹).trace).re))
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (∫ s in (0 : ℝ)..M,
            (1 / (1 + s) - (d : ℝ) + s * (((Wt 1 + (s : ℂ) • 1)⁻¹).trace).re))) := by
        simp_rw [intervalIntegral.integral_of_le hM.le]
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun _ => (1 + 2 * (d : ℝ))) ?_ ?_ ?_ ?_
        · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
          have hmeas : ContinuousOn
              (fun s : ℝ => 1 / (1 + s) - (d : ℝ) + s * (((Wt r + (s : ℂ) • 1)⁻¹).trace).re)
              (Set.Ioc 0 M) := by
            have htr : ContinuousOn (fun s : ℝ => (((Wt r + (s : ℂ) • 1)⁻¹).trace).re) (Set.Ioc 0 M) := by
              have : (fun s : ℝ => (((Wt r + (s : ℂ) • 1)⁻¹).trace).re) =
                  fun s : ℝ => ∑ i : Fin d, (((Wt r + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹) i i).re := by
                ext s; simp [Matrix.trace, Matrix.diag, Complex.re_sum]
              rw [this]
              refine contOn_sum Finset.univ _ _ fun i _ => ?_
              intro s hs
              have hpos_rs : (Wt r + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
                hWt_s_pos r ⟨hr.1.le, hr.2.le⟩ s hs.1.le (Or.inr hs.1)
              have hunit := posDef_isUnit_det hpos_rs
              exact (Complex.continuous_re.continuousAt.comp
                (continuousAt_matrix_inv_entry (Wt r) (1 : Matrix (Fin d) (Fin d) ℂ) hunit i i)).continuousWithinAt
            have h1s : ContinuousOn (fun s : ℝ => 1 / (1 + s) - (d : ℝ)) (Set.Ioc 0 M) :=
              (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
                (fun s hs => by change 1 + s ≠ 0; linarith [hs.1])).sub continuousOn_const
            exact h1s.add (continuousOn_id.mul htr)
          exact hmeas.aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hA : (Wt r).PosSemidef := hWt_psd r ⟨hr.1.le, hr.2.le⟩
          have htr := trace_inv_shift_re hA hs.1
          have hlam_nn := hA.eigenvalues_nonneg
          have htr_bound : 0 ≤ s * (((Wt r + (s : ℂ) • 1)⁻¹).trace).re ∧
              s * (((Wt r + (s : ℂ) • 1)⁻¹).trace).re ≤ (d : ℝ) := by
            rw [htr, Finset.mul_sum]
            constructor
            · exact Finset.sum_nonneg fun i _ =>
                mul_nonneg hs.1.le (inv_nonneg.mpr (by linarith [hlam_nn i, hs.1]))
            · calc ∑ i : Fin d, s * (hA.isHermitian.eigenvalues i + s)⁻¹
                  ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                    rw [← div_eq_mul_inv, div_le_one (by linarith [hlam_nn i, hs.1])]; linarith [hlam_nn i]
                _ = (d : ℝ) := by simp
          rw [Real.norm_eq_abs, abs_le]
          have h1s : 0 ≤ 1 / (1 + s) ∧ 1 / (1 + s) ≤ 1 :=
            ⟨div_nonneg zero_le_one (by linarith [hs.1]), (div_le_one (by linarith [hs.1])).mpr (by linarith [hs.1])⟩
          constructor <;> linarith [htr_bound.1, htr_bound.2, h1s.1, h1s.2]
        · exact integrableOn_const (by simp [measure_Ioc_lt_top])
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hunit1 : IsUnit ((W + (s : ℂ) • 1) + ((1 : ℝ) : ℂ) • J).det := by
            have heq : (W + (s : ℂ) • 1) + ((1 : ℝ) : ℂ) • J = Wt 1 + (s : ℂ) • 1 := by
              simp [Wt]; abel
            rw [heq]
            exact posDef_isUnit_det (hWt_s_pos 1 ⟨by norm_num, le_rfl⟩ s hs.1.le (Or.inr hs.1))
          have htr_c : ContinuousAt (fun r : ℝ => (((Wt r + (s : ℂ) • 1)⁻¹).trace).re) 1 := by
            have hrew : (fun r : ℝ => (((Wt r + (s : ℂ) • 1)⁻¹).trace).re) =
                fun r : ℝ => ∑ i : Fin d, ((((W + (s : ℂ) • 1) + (r : ℂ) • J)⁻¹) i i).re := by
              ext r
              have heq : Wt r + (s : ℂ) • 1 = (W + (s : ℂ) • 1) + (r : ℂ) • J := by
                simp [Wt]; abel
              rw [heq]; simp [Matrix.trace, Matrix.diag, Complex.re_sum]
            rw [hrew]
            exact contAt_sum Finset.univ _ 1 fun i _ =>
              Complex.continuous_re.continuousAt.comp
                (continuousAt_matrix_inv_entry (W + (s : ℂ) • 1) J hunit1 i i)
          exact ((continuousAt_const.sub continuousAt_const).add
            (continuousAt_const.mul htr_c)).tendsto.mono_left nhdsWithin_le_nhds
      have hlim_lin : Tendsto (fun r : ℝ => ∑ i : Fin d, (Wt r i i).re * Real.log (w i))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (∑ i : Fin d, (Wt 1 i i).re * Real.log (w i))) := by
        have hcont : Continuous (fun r : ℝ => ∑ i : Fin d, (Wt r i i).re * Real.log (w i)) := by
          refine cont_sum Finset.univ _ fun i _ => ?_
          have h1 : (fun r : ℝ => (Wt r i i).re * Real.log (w i)) =
              fun r : ℝ => ((W i i).re + r * (J i i).re) * Real.log (w i) := by
            ext r; simp [Wt]
          rw [h1]
          exact (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact hlim_int.sub hlim_lin
    have hlim_all : Tendsto (fun r : ℝ => FM M r - FM M 0 - r * GM0 M)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (FM M 1 - FM M 0 - 1 * GM0 M)) :=
      (hlim_FM.sub tendsto_const_nhds).sub
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds)
    rw [one_mul] at hlim_all
    exact le_of_tendsto hlim_all (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      exact hFM_bound_r M hM r hr.1 hr.2)
  -- Let M → ∞: FM M 1 → relEntropyNat V W, FM M 0 → 0, GM0 M → 0
  have hlog_ratio_tendsto : ∀ c : ℝ, Tendsto (fun M : ℝ => Real.log ((1 + M) / (c + M))) atTop (nhds 0) := by
    intro c
    have hdiv : Tendsto (fun M : ℝ => (1 + M) / (c + M)) atTop (nhds 1) := by
      have h1 : Tendsto (fun M : ℝ => (1 / M + 1) / (c / M + 1)) atTop (nhds ((0 + 1) / (0 + 1))) :=
        ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).div
          ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds) (by norm_num)
      simp only [zero_add, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 (-c))] with M hM
      have hM0 : M ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hM).ne'
      have hcM : c + M ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 (-c)) hM]
      field_simp [hM0, hcM]
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    simpa [Function.comp_def, Real.log_one] using hlog
  have hFM1_tendsto : Tendsto (fun M : ℝ => FM M 1) atTop (nhds (relEntropyNat V W)) := by
    have hrel_eq : relEntropyNat V W =
        (∑ i : Fin d, hV_psd.isHermitian.eigenvalues i * Real.log (hV_psd.isHermitian.eigenvalues i)) -
        ∑ i : Fin d, (V i i).re * Real.log (w i) := by
      unfold relEntropyNat
      rw [dite_eq_left hW_pos.isHermitian]
      rw [vnEntropyNat_eq_sum_eigenvalues hV_psd.isHermitian hV_psd.eigenvalues_nonneg]
      simp only [Finset.sum_neg_distrib, neg_neg]
      apply congrArg (fun x => (∑ i : Fin d, hV_psd.isHermitian.eigenvalues i * Real.log (hV_psd.isHermitian.eigenvalues i)) - x)
      let U : Matrix (Fin d) (Fin d) ℂ := hW_pos.isHermitian.eigenvectorUnitary
      have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_pos.isHermitian.eigenvectorUnitary.2
      have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_pos.isHermitian.eigenvectorUnitary.2
      have hWspec : W = U * Matrix.diagonal (fun i => (hW_pos.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
        spectral_eq_conj hW_pos.isHermitian
      have hUW : ∀ i j, U i j ≠ 0 → w i = hW_pos.isHermitian.eigenvalues j := by
        intro i j hij
        have hWU : W * U = U * Matrix.diagonal (fun k => (hW_pos.isHermitian.eigenvalues k : ℂ)) := by
          calc W * U = (U * Matrix.diagonal (fun k => (hW_pos.isHermitian.eigenvalues k : ℂ)) * Uᴴ) * U :=
                congrArg (· * U) hWspec
            _ = U * Matrix.diagonal (fun k => (hW_pos.isHermitian.eigenvalues k : ℂ)) * (Uᴴ * U) := by
                rw [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun k => (hW_pos.isHermitian.eigenvalues k : ℂ)) := by
                rw [hU'U, Matrix.mul_one]
        have hent := congrFun (congrFun hWU i) j
        simp only [W, Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
        have hC : (w i : ℂ) = (hW_pos.isHermitian.eigenvalues j : ℂ) :=
          mul_right_cancel₀ hij (by linear_combination hent)
        exact_mod_cast hC
      let Dlog : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.diagonal (fun j => (Real.log (hW_pos.isHermitian.eigenvalues j) : ℂ))
      have hlogW : U * Dlog * Uᴴ = Matrix.diagonal (fun i => (Real.log (w i) : ℂ)) := by
        ext i k
        rw [Matrix.mul_apply]
        have hsum : ∑ j : Fin d, (U * Dlog) i j * Uᴴ j k =
            (Real.log (w i) : ℂ) * ∑ j : Fin d, U i j * Uᴴ j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Dlog, Matrix.mul_diagonal]
          by_cases hij : U i j = 0
          · simp [hij]
          · rw [hUW i j hij]; ring
        rw [hsum]
        have hUU_ik : ∑ j : Fin d, U i j * Uᴴ j k = (1 : Matrix (Fin d) (Fin d) ℂ) i k := by
          simpa [Matrix.mul_apply] using congrFun (congrFun hUU i) k
        rw [hUU_ik]; by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      have htr_eq :
          (∑ j : Fin d, ((Uᴴ * V * U) j j) * (Real.log (hW_pos.isHermitian.eigenvalues j) : ℂ)) =
          ∑ i : Fin d, V i i * (Real.log (w i) : ℂ) := by
        have h1 : (∑ j : Fin d, ((Uᴴ * V * U) j j) * (Real.log (hW_pos.isHermitian.eigenvalues j) : ℂ)) =
            ((Uᴴ * V * U) * Dlog).trace := by
          simp [Dlog, Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
        have h2 : ((Uᴴ * V * U) * Dlog).trace = (V * (U * Dlog * Uᴴ)).trace := by
          calc ((Uᴴ * V * U) * Dlog).trace
              = (Uᴴ * (V * U * Dlog)).trace := by simp [Matrix.mul_assoc]
            _ = ((V * U * Dlog) * Uᴴ).trace := Matrix.trace_mul_comm _ _
            _ = (V * (U * Dlog * Uᴴ)).trace := by simp [Matrix.mul_assoc]
        rw [h1, h2, hlogW]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
      have hre := congrArg Complex.re htr_eq
      simpa [Complex.re_sum, Complex.mul_re] using hre
    rw [hrel_eq]
    have hlim_sum : Tendsto
        (fun M : ℝ => ∑ i : Fin d,
          (hV_psd.isHermitian.eigenvalues i * Real.log (hV_psd.isHermitian.eigenvalues i) +
            hV_psd.isHermitian.eigenvalues i *
              Real.log ((1 + M) / (hV_psd.isHermitian.eigenvalues i + M))))
        atTop
        (nhds (∑ i : Fin d, hV_psd.isHermitian.eigenvalues i * Real.log (hV_psd.isHermitian.eigenvalues i))) := by
      refine tendsto_sum Finset.univ _ _ fun i _ => ?_
      have h := (tendsto_const_nhds (x := hV_psd.isHermitian.eigenvalues i * Real.log (hV_psd.isHermitian.eigenvalues i))).add
        ((tendsto_const_nhds (x := hV_psd.isHermitian.eigenvalues i)).mul
          (hlog_ratio_tendsto (hV_psd.isHermitian.eigenvalues i)))
      simpa using h
    refine (hlim_sum.sub tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have hWt1 : Wt 1 = V := by rw [hWt_eq 1]; simp
    simp only [FM, hWt1]
    rw [hspec_int V hV_psd hV_tr M hM]
  have hFM0_tendsto : Tendsto (fun M : ℝ => FM M 0) atTop (nhds 0) := by
    have heig_sum : ∑ i : Fin d, hW_pos.isHermitian.eigenvalues i * Real.log (hW_pos.isHermitian.eigenvalues i) =
        ∑ i : Fin d, (W i i).re * Real.log (w i) := by
      have h1 := vnEntropyNat_eq_sum_eigenvalues hW_pos.isHermitian hW_pos.posSemidef.eigenvalues_nonneg
      have h2 := vnEntropyNat_diag w (fun i => (hw_pos i).le) hw_sum
      change vnEntropyNat W = _ at h2
      rw [h1] at h2
      simp only [shannonEntNat, Finset.sum_neg_distrib] at h2
      have h3 : ∑ i : Fin d, hW_pos.isHermitian.eigenvalues i * Real.log (hW_pos.isHermitian.eigenvalues i) =
          ∑ i : Fin d, w i * Real.log (w i) := by linarith
      rw [h3]
      refine Finset.sum_congr rfl fun i _ => by simp [W]
    have hlim1 : Tendsto
        (fun M : ℝ => ∑ i : Fin d,
          (hW_pos.isHermitian.eigenvalues i * Real.log (hW_pos.isHermitian.eigenvalues i) +
            hW_pos.isHermitian.eigenvalues i *
              Real.log ((1 + M) / (hW_pos.isHermitian.eigenvalues i + M))))
        atTop
        (nhds (∑ i : Fin d, hW_pos.isHermitian.eigenvalues i * Real.log (hW_pos.isHermitian.eigenvalues i))) := by
      refine tendsto_sum Finset.univ _ _ fun i _ => ?_
      have h := (tendsto_const_nhds (x := hW_pos.isHermitian.eigenvalues i * Real.log (hW_pos.isHermitian.eigenvalues i))).add
        ((tendsto_const_nhds (x := hW_pos.isHermitian.eigenvalues i)).mul
          (hlog_ratio_tendsto (hW_pos.isHermitian.eigenvalues i)))
      simpa using h
    have hsub := hlim1.sub (tendsto_const_nhds (x := ∑ i : Fin d, (W i i).re * Real.log (w i)))
    rw [heig_sum, sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have hWt0 : Wt 0 = W := by rw [hWt_eq 0]; simp
    simp only [FM, hWt0]
    rw [hspec_int W hW_pos.posSemidef hW_tr M hM]
  have hGM0_tendsto : Tendsto GM0 atTop (nhds 0) := by
    have hGM0_eq : ∀ M > 0, GM0 M =
        ∑ i : Fin d, (J i i).re * (Real.log ((1 + M) / (w i + M)) + M / (w i + M) - 1) := by
      intro M hM
      have hinv : ∀ s ∈ Set.Icc (0 : ℝ) M,
          (W + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ =
          Matrix.diagonal (fun i => (((w i + s)⁻¹ : ℝ) : ℂ)) := by
        intro s hs
        have hpos : (W + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
          posDef_add_posSemidef' hW_pos (posSemidef_real_smul Matrix.PosSemidef.one hs.1)
        have hmul : (W + (s : ℂ) • 1) * Matrix.diagonal (fun i => (((w i + s)⁻¹ : ℝ) : ℂ)) = 1 := by
          ext i j
          simp only [Matrix.mul_diagonal, Matrix.add_apply, W, Matrix.diagonal_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            have hne : ((w i + s : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (by linarith [hw_pos i, hs.1] : w i + s ≠ 0)
            simp only [↓reduceIte, mul_one]
            rw [← Complex.ofReal_add, Complex.ofReal_inv, mul_inv_cancel₀ hne]
          · simp [hij]
        calc (W + (s : ℂ) • 1)⁻¹ = (W + (s : ℂ) • 1)⁻¹ * 1 := by rw [Matrix.mul_one]
          _ = (W + (s : ℂ) • 1)⁻¹ * ((W + (s : ℂ) • 1) * Matrix.diagonal _) := by rw [hmul]
          _ = Matrix.diagonal _ := by rw [← Matrix.mul_assoc, posDef_inv_mul hpos, Matrix.one_mul]
      have htr : ∀ s ∈ Set.Icc (0 : ℝ) M,
          s * ((((W + (s : ℂ) • 1)⁻¹ * J * (W + (s : ℂ) • 1)⁻¹).trace).re) =
          ∑ i : Fin d, (J i i).re * (s / (w i + s) ^ 2) := by
        intro s hs
        rw [hinv s hs]
        simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : ((((w i + s)⁻¹ : ℝ) : ℂ) * J i i * (((w i + s)⁻¹ : ℝ) : ℂ)).re =
            (J i i).re / (w i + s) ^ 2 := by
          have : (((w i + s)⁻¹ : ℝ) : ℂ) * J i i * (((w i + s)⁻¹ : ℝ) : ℂ) =
              ((((w i + s) ^ 2)⁻¹ : ℝ) : ℂ) * J i i := by
            rw [mul_comm ((((w i + s)⁻¹ : ℝ) : ℂ) * J i i), ← mul_assoc, ← Complex.ofReal_mul]
            congr 1; rw [← mul_inv, sq]
          rw [this, Complex.re_ofReal_mul]; ring
        rw [hmul]; ring
      have hint_eq : (∫ s in (0 : ℝ)..M,
          s * ((((W + (s : ℂ) • 1)⁻¹ * J * (W + (s : ℂ) • 1)⁻¹).trace).re)) =
          ∑ i : Fin d, (J i i).re * (Real.log (w i + M) - Real.log (w i) - M / (w i + M)) := by
        have hcongr : (∫ s in (0 : ℝ)..M,
            s * ((((W + (s : ℂ) • 1)⁻¹ * J * (W + (s : ℂ) • 1)⁻¹).trace).re)) =
            ∫ s in (0 : ℝ)..M, ∑ i : Fin d, (J i i).re * (s / (w i + s) ^ 2) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [Set.uIcc_of_le hM.le] at hs; exact htr s hs
        rw [hcongr, int_finset_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [intervalIntegral.integral_const_mul, integral_s_div_sq (hw_pos i) hM]
        · intro i _
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hM.le]
          exact continuousOn_const.mul (ContinuousOn.div continuousOn_id
            ((continuousOn_const.add continuousOn_id).pow 2)
            (fun s hs => by change (w i + s) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hw_pos i, hs.1])))
      simp only [GM0, hint_eq]
      have hJsum : ∑ i : Fin d, (J i i).re = 0 := by
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hJ_tr_re
      have hzero1 : (∑ i : Fin d, (J i i).re) * Real.log (1 + M) = 0 := by rw [hJsum, zero_mul]
      have hzero2 : (∑ i : Fin d, (J i i).re) * 1 = 0 := by rw [hJsum, zero_mul]
      rw [Finset.sum_mul] at hzero1 hzero2
      have hcomb :
          -(∑ i : Fin d, (J i i).re * (Real.log (w i + M) - Real.log (w i) - M / (w i + M))) -
            ∑ i : Fin d, (J i i).re * Real.log (w i) =
          -(∑ i : Fin d, (J i i).re * (Real.log (w i + M) - Real.log (w i) - M / (w i + M))) -
            (∑ i : Fin d, (J i i).re * Real.log (w i)) +
            (∑ i : Fin d, (J i i).re * Real.log (1 + M)) -
            (∑ i : Fin d, (J i i).re * 1) := by linarith
      rw [hcomb]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_div (by linarith) (by linarith [hw_pos i])]
      ring
    have hlim : Tendsto
        (fun M : ℝ => ∑ i : Fin d, (J i i).re * (Real.log ((1 + M) / (w i + M)) + M / (w i + M) - 1))
        atTop (nhds 0) := by
      have hsum_lim : Tendsto
          (fun M : ℝ => ∑ i : Fin d, (J i i).re * (Real.log ((1 + M) / (w i + M)) + M / (w i + M) - 1))
          atTop (nhds (∑ i : Fin d, (J i i).re * (0 + 1 - 1))) := by
        refine tendsto_sum Finset.univ _ _ fun i _ => ?_
        have hMdiv : Tendsto (fun M : ℝ => M / (w i + M)) atTop (nhds 1) := by
          have h1 : Tendsto (fun M : ℝ => 1 / (w i / M + 1)) atTop (nhds (1 / (0 + 1))) :=
            tendsto_const_nhds.div ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds) (by norm_num)
          simp only [zero_add, div_one] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
          have hne : w i + M ≠ 0 := by linarith [hw_pos i]
          field_simp [hM.ne', hne]
        exact tendsto_const_nhds.mul (((hlog_ratio_tendsto (w i)).add hMdiv).sub tendsto_const_nhds)
      simpa using hsum_lim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact (hGM0_eq M hM).symm
  have hlim_final : Tendsto (fun M : ℝ => FM M 1 - FM M 0 - GM0 M) atTop
      (nhds (relEntropyNat V W - 0 - 0)) :=
    (hFM1_tendsto.sub hFM0_tendsto).sub hGM0_tendsto
  simp only [sub_zero] at hlim_final
  exact le_of_tendsto hlim_final (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact hFM_bound_1 M hM)

set_option maxHeartbeats 600000 in
/-- **Operator resolvent Hessian bound** (Section V, lines 312–315):
for arbitrary finite-dimensional density matrices `V, W` with `W > 0`,
`D(V ‖ W) ≤ H_W(V - W)` in the eigenbasis of `W`. -/
theorem relEntropyNat_le_bkmForm {d : ℕ} (V W : Matrix (Fin d) (Fin d) ℂ)
    (hV_psd : V.PosSemidef) (hV_tr : V.trace = 1)
    (hW_pos : W.PosDef) (hW_tr : W.trace = 1) :
    let U : Matrix (Fin d) (Fin d) ℂ := hW_pos.isHermitian.eigenvectorUnitary
    relEntropyNat V W ≤ bkmForm hW_pos.isHermitian.eigenvalues (Uᴴ * (V - W) * U) := by
  intro U
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_pos.isHermitian.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_pos.isHermitian.eigenvectorUnitary.2
  let w := hW_pos.isHermitian.eigenvalues
  let V' : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V * U
  let W' : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (w i : ℂ))
  have hV'_psd : V'.PosSemidef := hV_psd.conjTranspose_mul_mul_same U
  have hV'_tr : V'.trace = 1 := by
    calc (Uᴴ * V * U).trace = (U * (Uᴴ * V)).trace := Matrix.trace_mul_comm _ _
      _ = ((U * Uᴴ) * V).trace := by rw [Matrix.mul_assoc]
      _ = V.trace := by rw [hUU, Matrix.one_mul]
      _ = 1 := hV_tr
  have hw_pos : ∀ i, 0 < w i := hW_pos.eigenvalues_pos
  have hw_sum : ∑ i : Fin d, w i = 1 := by
    have h1 := hW_pos.isHermitian.trace_eq_sum_eigenvalues
    have h2 := congrArg Complex.re h1
    simp only [hW_tr, Complex.one_re, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re] at h2
    exact h2.symm
  have hW'_eq : Uᴴ * W * U = W' := by
    have hWspec : W = U * W' * Uᴴ := spectral_eq_conj hW_pos.isHermitian
    calc Uᴴ * W * U = Uᴴ * (U * W' * Uᴴ) * U := by rw [hWspec]
      _ = (Uᴴ * U) * W' * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = W' := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
  have hJ_eq : Uᴴ * (V - W) * U = V' - W' := by
    rw [← hW'_eq, Matrix.mul_sub, Matrix.sub_mul]
  have hrel_eq : relEntropyNat V W = relEntropyNat V' W' := by
    have hW'_H : W'.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      ext i j; by_cases h : i = j <;> simp [W', h]
    have hS_eq : vnEntropyNat V = vnEntropyNat V' := by
      unfold vnEntropyNat
      congr 1
      have hUconj : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa [Matrix.conjTranspose_conjTranspose] using hUU
      have hV'_eq : Uᴴ * V * (Uᴴ)ᴴ = V' := by simp [V', Matrix.conjTranspose_conjTranspose]
      rw [← hV'_eq]
      exact (matEntropy_unitary_conj Uᴴ hUconj V).symm
    unfold relEntropyNat
    rw [dite_eq_left hW_pos.isHermitian, dite_eq_left hW'_H, hS_eq]
    apply congrArg (fun x => -vnEntropyNat V' - x)
    let Q : Matrix (Fin d) (Fin d) ℂ := hW'_H.eigenvectorUnitary
    have hQQ : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW'_H.eigenvectorUnitary.2
    have hQ'Q : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hW'_H.eigenvectorUnitary.2
    have hQW : ∀ i j, Q i j ≠ 0 → w i = hW'_H.eigenvalues j := by
      intro i j hij
      have hWspec : W' = Q * Matrix.diagonal (fun k => (hW'_H.eigenvalues k : ℂ)) * Qᴴ :=
        spectral_eq_conj hW'_H
      have hWQ : W' * Q = Q * Matrix.diagonal (fun k => (hW'_H.eigenvalues k : ℂ)) := by
        calc W' * Q = (Q * Matrix.diagonal (fun k => (hW'_H.eigenvalues k : ℂ)) * Qᴴ) * Q :=
              congrArg (· * Q) hWspec
          _ = Q * Matrix.diagonal (fun k => (hW'_H.eigenvalues k : ℂ)) * (Qᴴ * Q) := by
              rw [Matrix.mul_assoc]
          _ = Q * Matrix.diagonal (fun k => (hW'_H.eigenvalues k : ℂ)) := by rw [hQ'Q, Matrix.mul_one]
      have hent := congrFun (congrFun hWQ i) j
      simp only [W', Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
      have hC : (w i : ℂ) = (hW'_H.eigenvalues j : ℂ) :=
        mul_right_cancel₀ hij (by linear_combination hent)
      exact_mod_cast hC
    let Dlog : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal (fun j => (Real.log (hW'_H.eigenvalues j) : ℂ))
    have hlogW' : Q * Dlog * Qᴴ = Matrix.diagonal (fun i => (Real.log (w i) : ℂ)) := by
      ext i k
      rw [Matrix.mul_apply]
      have hsum : ∑ j : Fin d, (Q * Dlog) i j * Qᴴ j k =
          (Real.log (w i) : ℂ) * ∑ j : Fin d, Q i j * Qᴴ j k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Dlog, Matrix.mul_diagonal]
        by_cases hij : Q i j = 0
        · simp [hij]
        · rw [hQW i j hij]; ring
      rw [hsum]
      have hQQ_ik : ∑ j : Fin d, Q i j * Qᴴ j k = (1 : Matrix (Fin d) (Fin d) ℂ) i k := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hQQ i) k
      rw [hQQ_ik]; by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    have htr_eq :
        (∑ j : Fin d, ((Qᴴ * V' * Q) j j) * (Real.log (hW'_H.eigenvalues j) : ℂ)) =
        ∑ i : Fin d, V' i i * (Real.log (w i) : ℂ) := by
      have h1 : (∑ j : Fin d, ((Qᴴ * V' * Q) j j) * (Real.log (hW'_H.eigenvalues j) : ℂ)) =
          ((Qᴴ * V' * Q) * Dlog).trace := by
        simp [Dlog, Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
      have h2 : ((Qᴴ * V' * Q) * Dlog).trace = (V' * (Q * Dlog * Qᴴ)).trace := by
        calc ((Qᴴ * V' * Q) * Dlog).trace
            = (Qᴴ * (V' * Q * Dlog)).trace := by simp [Matrix.mul_assoc]
          _ = ((V' * Q * Dlog) * Qᴴ).trace := Matrix.trace_mul_comm _ _
          _ = (V' * (Q * Dlog * Qᴴ)).trace := by simp [Matrix.mul_assoc]
      rw [h1, h2, hlogW']
      simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    have hre := congrArg Complex.re htr_eq
    simpa [V', U, w, Complex.re_sum, Complex.mul_re] using hre.symm
  rw [hrel_eq, hJ_eq]
  exact relEntropyNat_le_bkmForm_diag V' hV'_psd hV'_tr w hw_pos hw_sum

end

end InfoTheory.PaperProofs.PauliHashingGap
