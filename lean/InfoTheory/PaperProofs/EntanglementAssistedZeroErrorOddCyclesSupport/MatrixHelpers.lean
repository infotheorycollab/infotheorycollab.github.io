import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Matrix Helpers for Entanglement-Assisted Zero-Error Capacity

Complex finite-dimensional matrix utilities: PSD sums and scaling, spectral decomposition,
PSD square roots, Hermitian absolute values and sign unitaries, support projections,
Hilbert-Schmidt norm, and Schatten-1 trace norm via unitary duality.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

section BasicMatrix

lemma posSemidef_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isHermitian_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.IsHermitian]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma posSemidef_smul_real {d : ℕ} {r : ℝ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (hr : 0 ≤ r) : ((r : ℂ) • M).PosSemidef :=
  hM.smul (Complex.zero_le_real.mpr hr)

lemma spectral_decomp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using h

lemma spectral_unitary_mul_left {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)

lemma spectral_unitary_mul_right {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)

lemma diagonal_real_isHermitian {d : ℕ} (f : Fin d → ℝ) :
    (Matrix.diagonal (fun i => (f i : ℂ))).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma diagonal_real_posSemidef {d : ℕ} (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (Matrix.diagonal (fun i => (f i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (hf i)

lemma trace_conj_unitary {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (U * A * Uᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

lemma trace_conj_unitary' {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : U * Uᴴ = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (Uᴴ * A * U).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

lemma trace_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A.trace = ∑ i : Fin d, (hA.eigenvalues i : ℂ) := by
  conv_lhs => rw [spectral_decomp hA]
  rw [trace_conj_unitary _ (spectral_unitary_mul_left hA), Matrix.trace_diagonal]

lemma trace_re_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i : Fin d, hA.eigenvalues i := by
  rw [trace_eq_sum_eigenvalues hA]
  simp

lemma trace_im_eq_zero_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A.trace.im = 0 := by
  rw [trace_eq_sum_eigenvalues hA]
  simp

lemma trace_eq_ofReal_re_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A.trace = (A.trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [trace_im_eq_zero_of_isHermitian hA]

lemma trace_re_nonneg_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re := by
  rw [trace_re_eq_sum_eigenvalues hA.isHermitian]
  exact Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i

lemma diag_re_nonneg_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    (i : Fin d) : 0 ≤ (A i i).re :=
  (Complex.le_def.mp (hA.diag_nonneg (i := i))).1

lemma diag_im_eq_zero_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (i : Fin d) : (A i i).im = 0 := by
  have h : star (A i i) = A i i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) i
  have := congrArg Complex.im h
  simp at this
  linarith

end BasicMatrix

/-! ## PSD Square Root, Absolute Value, Sign Unitary, Support Projection -/

section FunctionalCalculus

noncomputable def psdSqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) *
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma psdSqrt_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).PosSemidef := by
  unfold psdSqrt
  have hD := diagonal_real_posSemidef (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))
    (fun i => Real.sqrt_nonneg _)
  exact hD.mul_mul_conjTranspose_same _

lemma psdSqrt_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).IsHermitian := (psdSqrt_posSemidef hA).isHermitian

lemma conj_diag_mul_conj_diag {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1)
    (f g : Fin d → ℂ) :
    (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ) =
      U * Matrix.diagonal (fun i => f i * g i) * Uᴴ := by
  calc (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ)
      = U * Matrix.diagonal f * (Uᴴ * U) * Matrix.diagonal g * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal f * Matrix.diagonal g) * Uᴴ := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f i * g i) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]

lemma psdSqrt_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    psdSqrt hA * psdSqrt hA = A := by
  unfold psdSqrt
  rw [conj_diag_mul_conj_diag (spectral_unitary_mul_left hA.isHermitian)]
  have hfn : (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) *
      (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) =
      (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  rw [hfn, ← spectral_decomp hA.isHermitian]

noncomputable def absMat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma absMat_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (absMat hA).PosSemidef := by
  unfold absMat
  have hD := diagonal_real_posSemidef (fun i => |hA.eigenvalues i|) (fun i => abs_nonneg _)
  exact hD.mul_mul_conjTranspose_same _

lemma absMat_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    absMat hA * absMat hA = A * A := by
  unfold absMat
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))
  let E := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hU := spectral_unitary_mul_left hA
  have hDD : D * D = E * E := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
  calc U * D * Uᴴ * (U * D * Uᴴ)
      = U * (D * D) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    _ = U * (E * E) * Uᴴ := by rw [hDD]
    _ = (U * E * Uᴴ) * (U * E * Uᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    _ = A * A := by rw [← spectral_decomp hA]

noncomputable def sgnUnitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else (-1 : ℂ)) *
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma sgnUnitary_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (sgnUnitary hA).IsHermitian := by
  unfold sgnUnitary
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let S := Matrix.diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else (-1 : ℂ))
  have hS : S.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp [S]; split_ifs <;> simp
    · simp [S, h, Ne.symm h]
  change (U * S * Uᴴ)ᴴ = U * S * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hS.eq, Matrix.mul_assoc]

lemma sgnUnitary_mem_unitaryGroup {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    sgnUnitary hA ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.star_eq_conjTranspose, (sgnUnitary_isHermitian hA).eq]
  unfold sgnUnitary
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let S := Matrix.diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else (-1 : ℂ))
  have hU1 := spectral_unitary_mul_left hA
  have hU2 := spectral_unitary_mul_right hA
  have hSS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext i
    split_ifs <;> norm_num
  calc U * S * Uᴴ * (U * S * Uᴴ)
      = U * (S * S) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    _ = U * Uᴴ := by rw [hSS, Matrix.mul_one]
    _ = 1 := hU2

lemma sgnUnitary_mul_self_eq_absMat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    sgnUnitary hA * A = absMat hA := by
  unfold sgnUnitary absMat
  conv_lhs => arg 2; rw [spectral_decomp hA]
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hU := spectral_unitary_mul_left hA
  calc U * Matrix.diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1) * Uᴴ *
        (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1) *
          Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    _ = U * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), Complex.ofReal_neg]

lemma self_mul_sgnUnitary_eq_absMat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A * sgnUnitary hA = absMat hA := by
  have h := congrArg Matrix.conjTranspose (sgnUnitary_mul_self_eq_absMat hA)
  rw [Matrix.conjTranspose_mul, hA.eq, (sgnUnitary_isHermitian hA).eq,
    (absMat_posSemidef hA).isHermitian.eq] at h
  exact h

noncomputable def suppProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => if 0 < hA.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma suppProj_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (suppProj hA).PosSemidef := by
  unfold suppProj
  have hD : (Matrix.diagonal (fun i => if 0 < hA.isHermitian.eigenvalues i then (1 : ℂ) else 0)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs <;> norm_num
  exact hD.mul_mul_conjTranspose_same _

lemma suppProj_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (suppProj hA).IsHermitian := (suppProj_posSemidef hA).isHermitian

lemma suppProj_idemp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    suppProj hA * suppProj hA = suppProj hA := by
  unfold suppProj
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hU := spectral_unitary_mul_left hA.isHermitian
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 2; congr 1; funext i; split_ifs <;> simp

lemma suppProj_le_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (1 - suppProj hA).PosSemidef := by
  unfold suppProj
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  have hU := spectral_unitary_mul_right hA.isHermitian
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) -
      U * Matrix.diagonal (fun i => if 0 < hA.isHermitian.eigenvalues i then (1 : ℂ) else 0) * Uᴴ =
      U * Matrix.diagonal (fun i => if 0 < hA.isHermitian.eigenvalues i then (0 : ℂ) else 1) * Uᴴ := by
    calc (1 : Matrix (Fin d) (Fin d) ℂ) -
          U * Matrix.diagonal (fun i => if 0 < hA.isHermitian.eigenvalues i then (1 : ℂ) else 0) * Uᴴ
        = U * (1 - Matrix.diagonal (fun i => if 0 < hA.isHermitian.eigenvalues i then (1 : ℂ) else 0)) * Uᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
      _ = U * Matrix.diagonal (fun i => if 0 < hA.isHermitian.eigenvalues i then (0 : ℂ) else 1) * Uᴴ := by
          congr 2
          ext i j
          by_cases h : i = j
          · subst h; simp; split_ifs <;> norm_num
          · simp [h]
  rw [h1]
  have hD : (Matrix.diagonal (fun i => if 0 < hA.isHermitian.eigenvalues i then (0 : ℂ) else 1)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs <;> norm_num
  exact hD.mul_mul_conjTranspose_same _

lemma suppProj_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    suppProj hA * A = A := by
  have hspec := spectral_decomp hA.isHermitian
  unfold suppProj
  conv_lhs => rhs; rw [hspec]
  rw [conj_diag_mul_conj_diag (spectral_unitary_mul_left hA.isHermitian)]
  have hfn : (fun i => (if 0 < hA.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
      (hA.isHermitian.eigenvalues i : ℂ)) =
      (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    funext i
    split_ifs with h
    · rw [one_mul]
    · have h0 : hA.isHermitian.eigenvalues i = 0 :=
        le_antisymm (le_of_not_gt h) (hA.eigenvalues_nonneg i)
      simp [h0]
  rw [hfn, ← hspec]

lemma self_mul_suppProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    A * suppProj hA = A := by
  have h := congrArg Matrix.conjTranspose (suppProj_mul_self hA)
  rw [Matrix.conjTranspose_mul, hA.isHermitian.eq, (suppProj_isHermitian hA).eq] at h
  exact h

/-- For PSD `A`, `suppProj hA` can be written as `A * B` for some matrix `B` (its pseudoinverse). -/
lemma suppProj_eq_mul_pinv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    ∃ B : Matrix (Fin d) (Fin d) ℂ, suppProj hA = B * A ∧ suppProj hA = A * B := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
  let B := U * Matrix.diagonal (fun i =>
    if 0 < hA.isHermitian.eigenvalues i then ((hA.isHermitian.eigenvalues i)⁻¹ : ℂ) else 0) * Uᴴ
  have hU := spectral_unitary_mul_left hA.isHermitian
  have hspec := spectral_decomp hA.isHermitian
  refine ⟨B, ?_, ?_⟩
  · unfold suppProj
    conv_rhs => rhs; rw [hspec]
    dsimp only [B, U]
    rw [conj_diag_mul_conj_diag hU]
    congr 2; congr 1; funext i
    split_ifs with h
    · rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt h))]
    · simp
  · unfold suppProj
    conv_rhs => lhs; rw [hspec]
    dsimp only [B, U]
    rw [conj_diag_mul_conj_diag hU]
    congr 2; congr 1; funext i
    split_ifs with h
    · rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt h))]
    · simp

lemma suppProj_mul_eq_zero_of_mul_eq_zero {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hAB : A * B = 0) : suppProj hA * B = 0 := by
  obtain ⟨C, hC, _⟩ := suppProj_eq_mul_pinv hA
  rw [hC, Matrix.mul_assoc, hAB, Matrix.mul_zero]

lemma mul_suppProj_eq_zero_of_mul_eq_zero {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hB : B.PosSemidef) (hAB : A * B = 0) : A * suppProj hB = 0 := by
  obtain ⟨C, _, hC⟩ := suppProj_eq_mul_pinv hB
  rw [hC, ← Matrix.mul_assoc, hAB, Matrix.zero_mul]

lemma suppProj_mul_suppProj_eq_zero {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A * B = 0) :
    suppProj hA * suppProj hB = 0 :=
  suppProj_mul_eq_zero_of_mul_eq_zero hA (mul_suppProj_eq_zero_of_mul_eq_zero hB hAB)

end FunctionalCalculus

/-! ## Trace Inequalities for PSD Matrices -/

section TraceInequalities

lemma trace_mul_re_nonneg_of_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have h1 : (A * B).trace = (psdSqrt hA * B * (psdSqrt hA)ᴴ).trace := by
    rw [(psdSqrt_isHermitian hA).eq, Matrix.trace_mul_cycle, psdSqrt_mul_self]
  rw [h1]
  exact trace_re_nonneg_of_posSemidef (hB.mul_mul_conjTranspose_same (psdSqrt hA))

lemma trace_mul_im_eq_zero_of_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace.im = 0 := by
  have h1 : (A * B).trace = (psdSqrt hA * B * (psdSqrt hA)ᴴ).trace := by
    rw [(psdSqrt_isHermitian hA).eq, Matrix.trace_mul_cycle, psdSqrt_mul_self]
  rw [h1]
  exact trace_im_eq_zero_of_isHermitian (hB.mul_mul_conjTranspose_same (psdSqrt hA)).isHermitian

lemma trace_mul_le_of_le {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hBC : (C - B).PosSemidef) :
    (A * B).trace.re ≤ (A * C).trace.re := by
  have h := trace_mul_re_nonneg_of_posSemidef hA hBC
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

lemma trace_mul_le_of_le_left {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hAB : (B - A).PosSemidef) (hC : C.PosSemidef) :
    (A * C).trace.re ≤ (B * C).trace.re := by
  rw [Matrix.trace_mul_comm A C, Matrix.trace_mul_comm B C]
  exact trace_mul_le_of_le hC hAB

lemma posSemidef_eq_zero_of_trace_re_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  rw [trace_re_eq_sum_eigenvalues hA.isHermitian] at htr
  have heig : ∀ i, hA.isHermitian.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hA.eigenvalues_nonneg j)).mp htr i
      (Finset.mem_univ i)
  rw [spectral_decomp hA.isHermitian]
  simp [heig]

end TraceInequalities

/-! ## Hilbert-Schmidt Norm -/

section HilbertSchmidt

noncomputable def hsNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (Aᴴ * A).trace.re

lemma trace_conjTranspose_mul_self_re {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (Aᴴ * A).trace.re = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  congr 1; funext i; congr 1; funext j
  have h : (star (A i j) * A i j).re = ‖A i j‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact h

lemma trace_conjTranspose_mul_self_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ (Aᴴ * A).trace.re := by
  rw [trace_conjTranspose_mul_self_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

lemma hsNorm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm A ^ 2 = (Aᴴ * A).trace.re :=
  Real.sq_sqrt (trace_conjTranspose_mul_self_nonneg A)

lemma hsNorm_sq_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hsNorm A ^ 2 = (A * A).trace.re := by
  rw [hsNorm_sq, hA.eq]

lemma hsNorm_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm Aᴴ = hsNorm A := by
  unfold hsNorm
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

lemma hsNorm_unitary_conj {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNorm (U * A * Uᴴ) = hsNorm A := by
  unfold hsNorm
  have h1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have h3 : (U * A * Uᴴ)ᴴ * (U * A * Uᴴ) = U * (Aᴴ * A) * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, h1, Matrix.one_mul]
  rw [h3, trace_conj_unitary U h1]

lemma norm_trace_conjTranspose_mul_le_hsNorm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ hsNorm A * hsNorm B := by
  unfold hsNorm
  rw [← Real.sqrt_mul (trace_conjTranspose_mul_self_nonneg A)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [trace_conjTranspose_mul_self_re, trace_conjTranspose_mul_self_re]
  have htr : (Aᴴ * B).trace = ∑ p : Fin d × Fin d, star (A p.1 p.2) * B p.1 p.2 := by
    rw [Fintype.sum_prod_type, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [htr]
  calc ‖∑ p : Fin d × Fin d, star (A p.1 p.2) * B p.1 p.2‖ ^ 2
      ≤ (∑ p : Fin d × Fin d, ‖star (A p.1 p.2) * B p.1 p.2‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ = (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
        congr 1; apply Finset.sum_congr rfl; intro p _
        rw [norm_mul, norm_star]
    _ ≤ (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2) * (∑ p : Fin d × Fin d, ‖B p.1 p.2‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) * (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

lemma norm_trace_mul_le_hsNorm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ‖(A * B).trace‖ ≤ hsNorm A * hsNorm B := by
  have h := norm_trace_conjTranspose_mul_le_hsNorm Aᴴ B
  rwa [Matrix.conjTranspose_conjTranspose, hsNorm_conjTranspose] at h

/-- Summed Hilbert-Schmidt Cauchy-Schwarz over a finite index set. -/
lemma norm_sum_trace_conjTranspose_mul_le {ι : Type*} {d : ℕ} (s : Finset ι)
    (A B : ι → Matrix (Fin d) (Fin d) ℂ) :
    ‖∑ i ∈ s, ((A i)ᴴ * B i).trace‖ ≤
      Real.sqrt (∑ i ∈ s, ((A i)ᴴ * A i).trace.re) *
      Real.sqrt (∑ i ∈ s, ((B i)ᴴ * B i).trace.re) := by
  have hA_nn : 0 ≤ ∑ i ∈ s, ((A i)ᴴ * A i).trace.re :=
    Finset.sum_nonneg fun i _ => trace_conjTranspose_mul_self_nonneg (A i)
  rw [← Real.sqrt_mul hA_nn]
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖∑ i ∈ s, ((A i)ᴴ * B i).trace‖ ^ 2
      ≤ (∑ i ∈ s, ‖((A i)ᴴ * B i).trace‖) ^ 2 := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (∑ i ∈ s, hsNorm (A i) * hsNorm (B i)) ^ 2 := by
        gcongr with i
        exact norm_trace_conjTranspose_mul_le_hsNorm (A i) (B i)
    _ ≤ (∑ i ∈ s, hsNorm (A i) ^ 2) * (∑ i ∈ s, hsNorm (B i) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ = (∑ i ∈ s, ((A i)ᴴ * A i).trace.re) * (∑ i ∈ s, ((B i)ᴴ * B i).trace.re) := by
        congr 1 <;> (apply Finset.sum_congr rfl; intro i _; exact hsNorm_sq _)

end HilbertSchmidt

/-! ## Schatten-1 Trace Norm via Unitary Duality -/

section TraceNorm

noncomputable def traceNorm {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ U : Matrix (Fin d) (Fin d) ℂ,
    U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ r = ‖(U * X).trace‖ }

lemma traceNorm_set_nonempty {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    { r : ℝ | ∃ U : Matrix (Fin d) (Fin d) ℂ,
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ r = ‖(U * X).trace‖ }.Nonempty :=
  ⟨‖(1 * X).trace‖, 1, OneMemClass.one_mem _, rfl⟩

lemma traceNorm_set_bddAbove {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    BddAbove { r : ℝ | ∃ U : Matrix (Fin d) (Fin d) ℂ,
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ r = ‖(U * X).trace‖ } := by
  refine ⟨Real.sqrt d * hsNorm X, ?_⟩
  rintro r ⟨U, hU, rfl⟩
  have h1 : hsNorm U = Real.sqrt d := by
    unfold hsNorm
    have hU' : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [hU', Matrix.trace_one, Fintype.card_fin]
    simp
  rw [← h1]
  exact norm_trace_mul_le_hsNorm U X

lemma norm_trace_unitary_mul_le_traceNorm {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    ‖(U * X).trace‖ ≤ traceNorm X :=
  le_csSup (traceNorm_set_bddAbove X) ⟨U, hU, rfl⟩

lemma re_trace_unitary_mul_le_traceNorm {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (U * X).trace.re ≤ traceNorm X :=
  (Complex.re_le_norm _).trans (norm_trace_unitary_mul_le_traceNorm hU X)

lemma traceNorm_nonneg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ traceNorm X :=
  (norm_nonneg _).trans (norm_trace_unitary_mul_le_traceNorm (OneMemClass.one_mem _) X)

lemma traceNorm_le_of_unitary_bound {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} {c : ℝ}
    (hc : ∀ U ∈ Matrix.unitaryGroup (Fin d) ℂ, ‖(U * X).trace‖ ≤ c) :
    traceNorm X ≤ c :=
  csSup_le (traceNorm_set_nonempty X) (by rintro r ⟨U, hU, rfl⟩; exact hc U hU)

lemma traceNorm_add_le {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  apply traceNorm_le_of_unitary_bound
  intro U hU
  rw [Matrix.mul_add, Matrix.trace_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_trace_unitary_mul_le_traceNorm hU X)
                (norm_trace_unitary_mul_le_traceNorm hU Y))

lemma traceNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply traceNorm_le_of_unitary_bound
    intro U _; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [traceNorm_add_le (f a) (∑ i ∈ s, f i)]

lemma traceNorm_neg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm (-X) = traceNorm X := by
  apply le_antisymm
  · apply traceNorm_le_of_unitary_bound
    intro U hU
    rw [Matrix.mul_neg, Matrix.trace_neg, norm_neg]
    exact norm_trace_unitary_mul_le_traceNorm hU X
  · apply traceNorm_le_of_unitary_bound
    intro U hU
    have h := norm_trace_unitary_mul_le_traceNorm hU (-X)
    rwa [Matrix.mul_neg, Matrix.trace_neg, norm_neg] at h

lemma traceNorm_smul_real {d : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm ((c : ℂ) • X) = |c| * traceNorm X := by
  apply le_antisymm
  · apply traceNorm_le_of_unitary_bound
    intro U hU
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_trace_unitary_mul_le_traceNorm hU X) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [traceNorm_nonneg]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos]
      apply traceNorm_le_of_unitary_bound
      intro U hU
      rw [le_div_iff₀' hpos]
      have h := norm_trace_unitary_mul_le_traceNorm hU ((c : ℂ) • X)
      rwa [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real] at h

lemma traceNorm_conjTranspose {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    traceNorm Xᴴ = traceNorm X := by
  have key : ∀ A : Matrix (Fin d) (Fin d) ℂ, traceNorm Aᴴ ≤ traceNorm A := by
    intro A
    apply traceNorm_le_of_unitary_bound
    intro U hU
    have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    have htr : ‖(U * Aᴴ).trace‖ = ‖(Uᴴ * A).trace‖ := by
      have h1 : ((U * Aᴴ).trace) = star ((A * Uᴴ).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      rw [h1, norm_star, Matrix.trace_mul_comm]
    rw [htr]
    exact norm_trace_unitary_mul_le_traceNorm hUstar A
  exact le_antisymm (key X) (by simpa using key Xᴴ)

lemma unitary_diag_norm_le_one {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d) :
    ‖U i i‖ ≤ 1 := by
  have h1 : (Uᴴ * U) i i = 1 := by
    have hU' : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [hU', Matrix.one_apply_eq]
  have h2 : ∑ j : Fin d, ‖U j i‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at hre
    convert hre using 2 with j
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h3 : ‖U i i‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖U j i‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i i)]

lemma traceNorm_eq_trace_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : traceNorm A = A.trace.re := by
  apply le_antisymm
  · apply traceNorm_le_of_unitary_bound
    intro U hU
    let V : Matrix (Fin d) (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary
    have hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ := hA.isHermitian.eigenvectorUnitary.2
    have hW : Vᴴ * U * V ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      have hVstar : Vᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hVstar hU) hV
    have htr : (U * A).trace =
        ∑ i : Fin d, (Vᴴ * U * V) i i * (hA.isHermitian.eigenvalues i : ℂ) := by
      have hspec := spectral_decomp hA.isHermitian
      have h1 : U * A = (U * V * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ))) * Vᴴ := by
        conv_lhs => rw [hspec]
        simp only [V, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace]
      simp [Matrix.mul_diagonal]
    rw [htr, trace_re_eq_sum_eigenvalues hA.isHermitian]
    calc ‖∑ i : Fin d, (Vᴴ * U * V) i i * (hA.isHermitian.eigenvalues i : ℂ)‖
        ≤ ∑ i : Fin d, ‖(Vᴴ * U * V) i i * (hA.isHermitian.eigenvalues i : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin d, ‖(Vᴴ * U * V) i i‖ * hA.isHermitian.eigenvalues i := by
          apply Finset.sum_congr rfl; intro i _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
      _ ≤ ∑ i : Fin d, 1 * hA.isHermitian.eigenvalues i := by
          gcongr with i
          · exact hA.eigenvalues_nonneg i
          · exact unitary_diag_norm_le_one hW i
      _ = ∑ i : Fin d, hA.isHermitian.eigenvalues i := by simp
  · have h := re_trace_unitary_mul_le_traceNorm (OneMemClass.one_mem (Matrix.unitaryGroup (Fin d) ℂ)) A
    simpa using h

end TraceNorm

end InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles
