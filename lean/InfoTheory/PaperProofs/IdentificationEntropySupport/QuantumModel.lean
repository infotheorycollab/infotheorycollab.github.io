import InfoTheory.Core.Quantum
import InfoTheory.PaperProofs.IdentificationEntropySupport.Packing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Quantum Channel Model, Hellinger Distance, and Identification Codes

Defines the square-root Hilbert–Schmidt Hellinger affinity `A(ρ, σ) = Tr(√ρ √σ)`,
distance `h(ρ, σ) = ‖√ρ - √σ‖₂`, `n`-fold tensor product states on `Fin n → Fin d`,
and deterministic identification codes (unconstrained and cost-constrained) for
fixed finite-dimensional quantum outputs.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.IdentificationEntropy

section MatrixHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma spectral_decomp_gen {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
    A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
  intro U
  have h := hA.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using h

lemma unitary_conjTranspose_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)

lemma unitary_mul_conjTranspose_gen {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℂ) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)

/-- Positive semidefinite square root `√A` of a positive semidefinite matrix `A`. -/
noncomputable def posSemidefSqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : Matrix ι ι ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

lemma posSemidefSqrt_isHermitian {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (posSemidefSqrt hA).IsHermitian := by
  unfold posSemidefSqrt
  set U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))
  have hD : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]

lemma posSemidefSqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    posSemidefSqrt hA * posSemidefSqrt hA = A := by
  unfold posSemidefSqrt
  set U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))
  have hUU : Uᴴ * U = 1 := unitary_conjTranspose_mul hA.isHermitian
  have hDD : D * D = Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  calc
    U * D * Uᴴ * (U * D * Uᴴ)
      = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by rw [hDD]
    _ = A := (spectral_decomp_gen hA.isHermitian).symm

lemma posSemidefSqrt_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (posSemidefSqrt hA).PosSemidef := by
  unfold posSemidefSqrt
  set U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hdiag : (Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast Real.sqrt_nonneg _
  have h := hdiag.mul_mul_conjTranspose_same U
  simpa [Matrix.mul_assoc] using h

/-- Trace of `Aᴴ * A` equals `∑ i, ∑ j, ‖A j i‖^2` (real, nonnegative). -/
lemma trace_conjTranspose_mul_self_eq (A : Matrix ι ι ℂ) :
    (Aᴴ * A).trace = ∑ i : ι, ∑ j : ι, ((‖A j i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma trace_conjTranspose_mul_self_re_nonneg (A : Matrix ι ι ℂ) :
    0 ≤ (Aᴴ * A).trace.re := by
  rw [trace_conjTranspose_mul_self_eq]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma trace_conjTranspose_mul_self_im (A : Matrix ι ι ℂ) :
    (Aᴴ * A).trace.im = 0 := by
  rw [trace_conjTranspose_mul_self_eq]
  simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]

/-- Hilbert–Schmidt norm `‖A‖₂ = √(Re Tr(Aᴴ A))`. -/
noncomputable def hsNorm (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (Aᴴ * A).trace.re

lemma hsNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

lemma hsNorm_sq (A : Matrix ι ι ℂ) : hsNorm A ^ 2 = (Aᴴ * A).trace.re :=
  Real.sq_sqrt (trace_conjTranspose_mul_self_re_nonneg A)

/-- Hilbert–Schmidt Cauchy–Schwarz inequality:
`|(Aᴴ * B).trace.re| ≤ hsNorm A * hsNorm B` (in fact `‖(Aᴴ * B).trace‖ ≤ hsNorm A * hsNorm B`). -/
lemma hs_cauchy_schwarz_re (A B : Matrix ι ι ℂ) :
    |(Aᴴ * B).trace.re| ≤ hsNorm A * hsNorm B := by
  let S : Finset (ι × ι) := Finset.univ ×ˢ Finset.univ
  have hcs :
      (∑ p ∈ S, ‖A p.2 p.1‖ * ‖B p.2 p.1‖) ^ 2 ≤
      (∑ p ∈ S, ‖A p.2 p.1‖ ^ 2) * (∑ p ∈ S, ‖B p.2 p.1‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun p => ‖A p.2 p.1‖) (fun p => ‖B p.2 p.1‖)
  have hnorm_le : |(Aᴴ * B).trace.re| ≤ ∑ p ∈ S, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := by
    calc
      |(Aᴴ * B).trace.re| ≤ ‖(Aᴴ * B).trace‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : ι, ∑ j : ι, star (A j i) * B j i‖ := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ ≤ ∑ i : ι, ‖∑ j : ι, star (A j i) * B j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, ∑ j : ι, ‖star (A j i) * B j i‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : ι, ∑ j : ι, ‖A j i‖ * ‖B j i‖ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_star]
      _ = ∑ p ∈ S, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := by
          rw [Finset.sum_product]
  have hA : (Aᴴ * A).trace.re = ∑ p ∈ S, ‖A p.2 p.1‖ ^ 2 := by
    rw [trace_conjTranspose_mul_self_eq, Finset.sum_product]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have hB : (Bᴴ * B).trace.re = ∑ p ∈ S, ‖B p.2 p.1‖ ^ 2 := by
    rw [trace_conjTranspose_mul_self_eq, Finset.sum_product]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have hsqrt : ∑ p ∈ S, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ ≤ hsNorm A * hsNorm B := by
    rw [hsNorm, hsNorm, ← Real.sqrt_mul (trace_conjTranspose_mul_self_re_nonneg A), hA, hB]
    exact Real.le_sqrt_of_sq_le hcs
  exact le_trans hnorm_le hsqrt

/-- Triangle inequality for the Hilbert–Schmidt norm. -/
lemma hsNorm_add_le (A B : Matrix ι ι ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have hsq : hsNorm (A + B) ^ 2 ≤ (hsNorm A + hsNorm B) ^ 2 := by
    rw [hsNorm_sq]
    have hexp : ((A + B)ᴴ * (A + B)).trace.re =
        (Aᴴ * A).trace.re + (Bᴴ * B).trace.re + 2 * (Aᴴ * B).trace.re := by
      have h1 : (A + B)ᴴ * (A + B) = Aᴴ * A + Aᴴ * B + Bᴴ * A + Bᴴ * B := by
        rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        abel
      have h2 : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
        have hconj : (Bᴴ * A)ᴴ = Aᴴ * B := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have htr : ((Bᴴ * A)ᴴ).trace = star ((Bᴴ * A).trace) := Matrix.trace_conjTranspose _
        rw [hconj] at htr
        have := congrArg Complex.re htr
        simpa using this.symm
      rw [h1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
      simp only [Complex.add_re, h2]
      ring
    rw [hexp, add_sq, hsNorm_sq, hsNorm_sq]
    have hcs := le_trans (le_abs_self _) (hs_cauchy_schwarz_re A B)
    linarith
  nlinarith [hsNorm_nonneg (A + B), hsNorm_nonneg A, hsNorm_nonneg B]

/-- Trace of a product of two PSD matrices is real and nonnegative. -/
lemma trace_mul_posSemidef_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re ∧ (A * B).trace.im = 0 := by
  set S := posSemidefSqrt hA
  set T := posSemidefSqrt hB
  have hS : Sᴴ = S := (posSemidefSqrt_isHermitian hA).eq
  have hT : Tᴴ = T := (posSemidefSqrt_isHermitian hB).eq
  have hST : (A * B).trace = ((T * S)ᴴ * (T * S)).trace := by
    calc
      (A * B).trace = (S * S * (T * T)).trace := by
        rw [posSemidefSqrt_mul_self hA, posSemidefSqrt_mul_self hB]
      _ = (S * (S * T * T)).trace := by simp only [Matrix.mul_assoc]
      _ = (S * T * T * S).trace := Matrix.trace_mul_comm S (S * T * T)
      _ = (Sᴴ * Tᴴ * (T * S)).trace := by rw [hS, hT]; simp only [Matrix.mul_assoc]
      _ = ((T * S)ᴴ * (T * S)).trace := by rw [Matrix.conjTranspose_mul]
  rw [hST]
  exact ⟨trace_conjTranspose_mul_self_re_nonneg _, trace_conjTranspose_mul_self_im _⟩

/-- Monotonicity of trace against a PSD matrix under Loewner order. -/
lemma trace_mul_le_of_posSemidef_sub {A B C : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hBC : (C - B).PosSemidef) :
    (A * B).trace.re ≤ (A * C).trace.re := by
  have h := (trace_mul_posSemidef_nonneg hA hBC).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

end MatrixHelpers

section QuantumAffinity

/-- Quantum Hellinger affinity `A(ρ, σ) = Re Tr(√ρ √σ)` for finite-dimensional density matrices. -/
noncomputable def quantumAffinity {d : ℕ} (ρ σ : DensityMatrix d) : ℝ :=
  (posSemidefSqrt ρ.posSemidef * posSemidefSqrt σ.posSemidef).trace.re

/-- Squared quantum Hellinger distance `h(ρ, σ)² = 2 - 2 A(ρ, σ)`. -/
noncomputable def quantumHellingerSq {d : ℕ} (ρ σ : DensityMatrix d) : ℝ :=
  2 - 2 * quantumAffinity ρ σ

/-- Quantum Hellinger distance `h(ρ, σ) = ‖√ρ - √σ‖₂ = √(2 - 2 A(ρ, σ))`. -/
noncomputable def quantumHellinger {d : ℕ} (ρ σ : DensityMatrix d) : ℝ :=
  Real.sqrt (quantumHellingerSq ρ σ)

lemma quantumAffinity_nonneg {d : ℕ} (ρ σ : DensityMatrix d) :
    0 ≤ quantumAffinity ρ σ :=
  (trace_mul_posSemidef_nonneg (posSemidefSqrt_posSemidef ρ.posSemidef)
    (posSemidefSqrt_posSemidef σ.posSemidef)).1

lemma quantumAffinity_im {d : ℕ} (ρ σ : DensityMatrix d) :
    (posSemidefSqrt ρ.posSemidef * posSemidefSqrt σ.posSemidef).trace.im = 0 :=
  (trace_mul_posSemidef_nonneg (posSemidefSqrt_posSemidef ρ.posSemidef)
    (posSemidefSqrt_posSemidef σ.posSemidef)).2

lemma quantumAffinity_self {d : ℕ} (ρ : DensityMatrix d) :
    quantumAffinity ρ ρ = 1 := by
  unfold quantumAffinity
  rw [posSemidefSqrt_mul_self ρ.posSemidef, ρ.trace_one]
  simp

lemma quantumAffinity_symm {d : ℕ} (ρ σ : DensityMatrix d) :
    quantumAffinity ρ σ = quantumAffinity σ ρ := by
  unfold quantumAffinity
  rw [Matrix.trace_mul_comm]

lemma quantumHellingerSq_eq_hsNorm_sq {d : ℕ} (ρ σ : DensityMatrix d) :
    quantumHellingerSq ρ σ = hsNorm (posSemidefSqrt ρ.posSemidef - posSemidefSqrt σ.posSemidef) ^ 2 := by
  set S := posSemidefSqrt ρ.posSemidef
  set T := posSemidefSqrt σ.posSemidef
  rw [hsNorm_sq]
  have hS : Sᴴ = S := (posSemidefSqrt_isHermitian ρ.posSemidef).eq
  have hT : Tᴴ = T := (posSemidefSqrt_isHermitian σ.posSemidef).eq
  have hexp : (S - T)ᴴ * (S - T) = S * S - S * T - T * S + T * T := by
    rw [Matrix.conjTranspose_sub, hS, hT, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    posSemidefSqrt_mul_self ρ.posSemidef, posSemidefSqrt_mul_self σ.posSemidef,
    ρ.trace_one, σ.trace_one, Matrix.trace_mul_comm T S]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
  unfold quantumHellingerSq quantumAffinity
  ring

lemma quantumHellinger_eq_hsNorm {d : ℕ} (ρ σ : DensityMatrix d) :
    quantumHellinger ρ σ = hsNorm (posSemidefSqrt ρ.posSemidef - posSemidefSqrt σ.posSemidef) := by
  unfold quantumHellinger
  rw [quantumHellingerSq_eq_hsNorm_sq, Real.sqrt_sq (hsNorm_nonneg _)]

lemma quantumAffinity_le_one {d : ℕ} (ρ σ : DensityMatrix d) :
    quantumAffinity ρ σ ≤ 1 := by
  have h := quantumHellingerSq_eq_hsNorm_sq ρ σ
  have hnn : 0 ≤ quantumHellingerSq ρ σ := by rw [h]; exact sq_nonneg _
  unfold quantumHellingerSq at hnn
  linarith

lemma quantumHellinger_nonneg {d : ℕ} (ρ σ : DensityMatrix d) :
    0 ≤ quantumHellinger ρ σ := Real.sqrt_nonneg _

lemma quantumHellinger_self {d : ℕ} (ρ : DensityMatrix d) :
    quantumHellinger ρ ρ = 0 := by
  unfold quantumHellinger quantumHellingerSq
  rw [quantumAffinity_self]; norm_num

lemma quantumHellinger_symm {d : ℕ} (ρ σ : DensityMatrix d) :
    quantumHellinger ρ σ = quantumHellinger σ ρ := by
  unfold quantumHellinger quantumHellingerSq
  rw [quantumAffinity_symm]

lemma quantumHellinger_triangle {d : ℕ} (ρ τ σ : DensityMatrix d) :
    quantumHellinger ρ σ ≤ quantumHellinger ρ τ + quantumHellinger τ σ := by
  rw [quantumHellinger_eq_hsNorm, quantumHellinger_eq_hsNorm, quantumHellinger_eq_hsNorm]
  have hsub : posSemidefSqrt ρ.posSemidef - posSemidefSqrt σ.posSemidef =
      (posSemidefSqrt ρ.posSemidef - posSemidefSqrt τ.posSemidef) +
      (posSemidefSqrt τ.posSemidef - posSemidefSqrt σ.posSemidef) := by abel
  rw [hsub]
  exact hsNorm_add_le _ _

end QuantumAffinity

section TensorProduct

/-- `n`-fold tensor product of `d × d` complex matrices on `Fin n → Fin d`. -/
def tensorProdMat {n d : ℕ} (M : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun a b => ∏ i : Fin n, M i (a i) (b i)

lemma tensorProdMat_mul {n d : ℕ} (M N : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    tensorProdMat M * tensorProdMat N = tensorProdMat (fun i => M i * N i) := by
  ext a b
  simp only [Matrix.mul_apply, tensorProdMat, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k => M i (a i) k * N i k (b i)).symm

lemma tensorProdMat_conjTranspose {n d : ℕ} (M : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (tensorProdMat M)ᴴ = tensorProdMat (fun i => (M i)ᴴ) := by
  ext a b
  simp [tensorProdMat, Matrix.conjTranspose_apply, star_prod]

lemma tensorProdMat_trace {n d : ℕ} (M : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (tensorProdMat M).trace = ∏ i : Fin n, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorProdMat, Matrix.of_apply]
  exact (Fintype.prod_sum fun i k => M i k k).symm

lemma tensorProdMat_posSemidef {n d : ℕ} {M : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i, (M i).PosSemidef) :
    (tensorProdMat M).PosSemidef := by
  let S : Fin n → Matrix (Fin d) (Fin d) ℂ := fun i => posSemidefSqrt (hM i)
  have hprod : tensorProdMat M = tensorProdMat S * (tensorProdMat S)ᴴ := by
    rw [tensorProdMat_conjTranspose, tensorProdMat_mul]
    congr 1; funext i
    rw [(posSemidefSqrt_isHermitian (hM i)).eq, posSemidefSqrt_mul_self (hM i)]
  rw [hprod]
  simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same (tensorProdMat S)

lemma tensorProdMat_trace_one {n d : ℕ} (ρ : Fin n → DensityMatrix d) :
    (tensorProdMat (fun i => (ρ i).mat)).trace = 1 := by
  rw [tensorProdMat_trace]
  exact Finset.prod_eq_one fun i _ => (ρ i).trace_one

/-- Product affinity of `n`-fold tensor product density matrices equals the product of affinities. -/
lemma tensorProdMat_affinity_eq {n d : ℕ} (ρ σ : Fin n → DensityMatrix d) :
    (tensorProdMat (fun i => posSemidefSqrt (ρ i).posSemidef) *
      tensorProdMat (fun i => posSemidefSqrt (σ i).posSemidef)).trace.re =
    ∏ i : Fin n, quantumAffinity (ρ i) (σ i) := by
  rw [tensorProdMat_mul, tensorProdMat_trace]
  have hreal : ∀ i : Fin n,
      (posSemidefSqrt (ρ i).posSemidef * posSemidefSqrt (σ i).posSemidef).trace =
      ((quantumAffinity (ρ i) (σ i) : ℝ) : ℂ) := by
    intro i
    apply Complex.ext
    · rfl
    · simp [quantumAffinity_im]
  simp_rw [hreal, ← Complex.ofReal_prod, Complex.ofReal_re]

end TensorProduct

section QuantumCodes

variable {X : Type*} {d : ℕ}

/-- A deterministic quantum identification code of blocklength `n`, size `M`, and error tolerances
`(eps₁, eps₂)` using question-dependent collective binary measurements `0 ≤ Q_i ≤ I`. -/
structure QuantumIdCode (ρ : X → DensityMatrix d) (n M : ℕ) (eps₁ eps₂ : ℝ) where
  code : Fin M → (Fin n → X)
  test : Fin M → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ
  test_pos : ∀ i, (test i).PosSemidef
  test_le_one : ∀ i, (1 - test i).PosSemidef
  err1 : ∀ i, (tensorProdMat (fun k => (ρ (code i k)).mat) * (1 - test i)).trace.re ≤ eps₁
  err2 : ∀ i j, j ≠ i → (tensorProdMat (fun k => (ρ (code j k)).mat) * test i).trace.re ≤ eps₂

/-- A cost-constrained deterministic quantum identification code with average cost budget `Γ`. -/
structure QuantumCostIdCode (ρ : X → DensityMatrix d) (c : X → ℝ) (Γ : ℝ)
    (n M : ℕ) (eps₁ eps₂ : ℝ) extends QuantumIdCode ρ n M eps₁ eps₂ where
  cost_le : ∀ i : Fin M, ∑ k : Fin n, c (code i k) ≤ (n : ℝ) * Γ

/-- Supremal message count `N` for unconstrained quantum deterministic identification. -/
noncomputable def quantumSupCodeSize (ρ : X → DensityMatrix d) (n : ℕ) (eps₁ eps₂ : ℝ) : ENat :=
  ⨆ (M : ℕ) (_ : Nonempty (QuantumIdCode ρ n M eps₁ eps₂)), (M : ENat)

/-- Supremal message count `N` for cost-constrained quantum deterministic identification. -/
noncomputable def quantumCostSupCodeSize (ρ : X → DensityMatrix d) (c : X → ℝ) (Γ : ℝ)
    (n : ℕ) (eps₁ eps₂ : ℝ) : ENat :=
  ⨆ (M : ℕ) (_ : Nonempty (QuantumCostIdCode ρ c Γ n M eps₁ eps₂)), (M : ENat)

end QuantumCodes

end InfoTheory.PaperProofs.IdentificationEntropy
