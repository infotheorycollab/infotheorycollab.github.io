import InfoTheory.Core.Quantum
import InfoTheory.PaperProofs.QubitOutputEntanglementBreaking
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Foundations for Qubit-Output Classical Capacity Additivity Bounds

Shared definitions, Pauli/Bloch-sphere calculus, natural-log entropy helpers,
Choi matrices, output partial transpose (promoted from `QubitPartialTranspose.lean`),
depolarizing maps, and block-positivity predicates for
`paper/classical-capacity-additivity-bounds/main.tex`.
-/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Natural-log entropy functions matching the paper's Section II -/

/-- Natural-log binary entropy `h(p) = -p ln p - (1-p) ln(1-p)` (with `0 ln 0 = 0`). -/
def hNat (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Bloch-radius entropy `b(r) = h((1+r)/2)` in nats. -/
def bNat (r : ℝ) : ℝ := hNat ((1 + r) / 2)

/-- Squared-radius entropy `s(x) = b(√x)` in nats. -/
def sNat (x : ℝ) : ℝ := bNat (Real.sqrt x)

/-- Base-2 Bloch-radius entropy `b_2(r) = b(r) / ln 2` in bits. -/
def bBits (r : ℝ) : ℝ := bNat r / Real.log 2

/-- Elementary entropy summand `f(z) = -z ln z` (with `0 ln 0 = 0`, matching `Real.log 0 = 0`). -/
def fNat (z : ℝ) : ℝ := -z * Real.log z

/-- Natural-log von Neumann entropy of a matrix (0 if not Hermitian). -/
def natEntropy {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then ∑ i : Fin d, fNat (h.eigenvalues i) else 0

/-- Relation between `negPLogP` (bits) and `fNat` (nats) for nonnegative `p`. -/
theorem negPLogP_eq_fNat_div_log2 {p : ℝ} (hp : 0 ≤ p) :
    negPLogP p = fNat p / Real.log 2 := by
  unfold negPLogP fNat log2
  by_cases h0 : p ≤ 0
  · have hp0 : p = 0 := le_antisymm h0 hp
    simp [hp0]
  · simp only [h0, ↓reduceIte]
    ring

/-- For a positive semidefinite matrix `M`, `matEntropy M = natEntropy M / Real.log 2`. -/
theorem matEntropy_eq_natEntropy_div_log2 {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) :
    matEntropy M = natEntropy M / Real.log 2 := by
  unfold matEntropy natEntropy
  have hH : M.IsHermitian := hM.isHermitian
  simp only [dif_pos hH, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact negPLogP_eq_fNat_div_log2 (hM.eigenvalues_nonneg i)

/-- Minimum output entropy in nats: `S_min(N) = inf_ρ H(N(ρ))`. -/
def minOutNat {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) : ℝ :=
  sInf { r : ℝ | ∃ ρ : DensityMatrix d₁, r = natEntropy (N.applyMat ρ.mat) }

/-- Minimum output entropy of tensor product in nats. -/
def minOutNatTensor {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂) : ℝ :=
  sInf { r : ℝ | ∃ ρ : DensityMatrix (d₁ * e₁), r = natEntropy (tensorChannelApply N₁ N₂ ρ.mat) }

/-- Additivity gap `δ(N, M) = S_min(N) + S_min(M) - S_min(N ⊗ M)` in nats. -/
def additivityGap {d₁ d₂ e₁ e₂ : ℕ}
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂) : ℝ :=
  minOutNat N + minOutNat M - minOutNatTensor N M

/-! ### Pauli matrices, Bloch vectors, and depolarizing map -/

abbrev pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := QubitOutputEntanglementBreaking.pauli
abbrev adjPauli {d : ℕ} (N : QuantumChannel d 2) (j : Fin 3) : Matrix (Fin d) (Fin d) ℂ :=
  QubitOutputEntanglementBreaking.adjPauli N j

@[simp] theorem pauli_0 : pauli 0 = !![0, 1; 1, 0] := rfl
@[simp] theorem pauli_1 : pauli 1 = !![0, -Complex.I; Complex.I, 0] := rfl
@[simp] theorem pauli_2 : pauli 2 = !![1, 0; 0, -1] := rfl

/-- Real Euclidean dot product on `ℝ³` (`Fin 3 → ℝ`). -/
def dot3 (u v : Fin 3 → ℝ) : ℝ := ∑ j : Fin 3, u j * v j

/-- Squared Euclidean norm on `ℝ³`. -/
def normSq3 (v : Fin 3 → ℝ) : ℝ := dot3 v v

/-- Euclidean norm on `ℝ³`. -/
def norm3 (v : Fin 3 → ℝ) : ℝ := Real.sqrt (normSq3 v)

theorem normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)

theorem norm3_nonneg (v : Fin 3 → ℝ) : 0 ≤ norm3 v := Real.sqrt_nonneg _

theorem norm3_sq (v : Fin 3 → ℝ) : (norm3 v) ^ 2 = normSq3 v :=
  Real.sq_sqrt (normSq3_nonneg v)

/-- Bloch vector of a qubit matrix `σ`: `a_j = Re(Tr(σ σ_j))`. -/
def blochVec (σ : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  fun j => (σ * pauli j).trace.re

/-- Qubit matrix reconstructed from a Bloch vector `v ∈ ℝ³`: `(I + v · σ) / 2`. -/
def qubitFromBloch (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ j : Fin 3, (v j : ℂ) • pauli j)

/-- Trace-preserving Bloch scaling (depolarizing map) `D_t(X) = t X + (1 - t) Tr(X) I₂ / 2`. -/
def depolMap (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (t : ℂ) • X + ((1 - t : ℝ) : ℂ) • (X.trace • ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))

/-- Maximum output Bloch radius `R_N = sup_ρ ‖a_N(ρ)‖` of a qubit-output channel `N`. -/
def maxBlochRadius {d : ℕ} (N : QuantumChannel d 2) : ℝ :=
  sSup { r : ℝ | ∃ ρ : DensityMatrix d, r = norm3 (blochVec (N.applyMat ρ.mat)) }

/-- Normalized (trace-one) Choi matrix `J_N = (1/d) ∑_{i,j} |i⟩⟨j| ⊗ N(|i⟩⟨j|)`
    indexed on `Fin d × Fin 2`. -/
def choiMat {d : ℕ} (N : QuantumChannel d 2) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
  Matrix.of fun p q =>
    (1 / (d : ℂ)) * (N.applyMat (Matrix.single p.1 q.1 (1 : ℂ))) p.2 q.2

/-- Unnormalized Choi matrix `d · J_N = ∑_{i,j} |i⟩⟨j| ⊗ N(|i⟩⟨j|)`. -/
def unnormChoiMat {d : ℕ} (N : QuantumChannel d 2) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
  Matrix.of fun p q =>
    (N.applyMat (Matrix.single p.1 q.1 (1 : ℂ))) p.2 q.2

theorem choiMat_eq_smul_unnormChoiMat {d : ℕ} (N : QuantumChannel d 2) :
    choiMat N = (1 / (d : ℂ)) • unnormChoiMat N := by
  ext p q
  simp [choiMat, unnormChoiMat]

/-- Output partial transpose on `Fin d × Fin 2` (promoted from `QubitPartialTranspose.lean`). -/
def transposeOutput {d : ℕ} (A : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
  Matrix.of fun p q => A (p.1, q.2) (q.1, p.2)

/-- Spin-flip unitary `F = [[0, -1], [1, 0]]`. -/
def flipMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- Conjugating the output partial transpose by `I_d ⊗ F` gives `(Tr_out A) ⊗ I_2 - A`. -/
theorem qubit_partial_transpose_reduction {d : ℕ}
    (A : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flipMat) * transposeOutput A *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flipMat)ᴴ =
      Matrix.of (fun p q =>
        (if p.2 = q.2 then ∑ j : Fin 2, A (p.1, j) (q.1, j) else 0) - A p q) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, transposeOutput, Matrix.of_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, apply_ite, star_zero, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  fin_cases b <;> fin_cases e <;> simp [flipMat, Fin.sum_univ_two]

private theorem flipMat_adjoint_mul : flipMatᴴ * flipMat = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [flipMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem lifted_flipMat_adjoint_mul (d : ℕ) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flipMat)ᴴ *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flipMat) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, flipMat_adjoint_mul, Matrix.one_kronecker_one]

/-- For a scaled trace-preserving Choi matrix with input marginal `t I`, the output has
    positive partial transpose iff `t I - A` is positive semidefinite. -/
theorem qubit_ppt_iff_choi_upper {d : ℕ}
    (A : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) (t : ℂ)
    (htr : ∀ a c, ∑ j : Fin 2, A (a, j) (c, j) = if a = c then t else 0) :
    (transposeOutput A).PosSemidef ↔ (t • (1 : Matrix _ _ ℂ) - A).PosSemidef := by
  let U := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flipMat
  have hred : U * transposeOutput A * Uᴴ = t • (1 : Matrix _ _ ℂ) - A := by
    dsimp only [U]
    rw [qubit_partial_transpose_reduction]
    ext ⟨a, b⟩ ⟨c, e⟩
    by_cases hb : b = e <;> by_cases ha : a = c <;>
      simp [htr, ha, hb, Prod.mk.injEq]
  constructor
  · intro h
    rw [← hred]
    exact h.mul_mul_conjTranspose_same U
  · intro h
    have hU : Uᴴ * U = 1 := lifted_flipMat_adjoint_mul d
    rw [← hred] at h
    have hh := h.conjTranspose_mul_mul_same U
    have he : Uᴴ * (U * transposeOutput A * Uᴴ) * U =
        (Uᴴ * U) * transposeOutput A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    rwa [he, hU, Matrix.one_mul, Matrix.mul_one] at hh

/-- A channel `N : M_d → M_2` is entanglement breaking (measure-and-prepare with `k` outcomes). -/
def IsMeasureAndPrepare {d : ℕ} (N : QuantumChannel d 2) : Prop :=
  ∃ (k : ℕ) (E : Fin k → Matrix (Fin d) (Fin d) ℂ) (σ : Fin k → DensityMatrix 2),
    (∀ i, (E i).PosSemidef) ∧
    (∑ i : Fin k, E i = 1) ∧
    (∀ ρ : Matrix (Fin d) (Fin d) ℂ, N.applyMat ρ = ∑ i : Fin k, (ρ * E i).trace • (σ i).mat)

/-- A two-qubit Hermitian matrix `W` on `Fin 2 × Fin 2` is block-positive if
    `⟨u ⊗ v | W | u ⊗ v⟩ ≥ 0` for all vectors `u, v ∈ ℂ²`. -/
def IsBlockPositive (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  W.IsHermitian ∧
  ∀ (u v : Fin 2 → ℂ),
    0 ≤ (star (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) ⬝ᵥ
      (W *ᵥ (fun p : Fin 2 × Fin 2 => u p.1 * v p.2))).re

/-- Pauli trace orthogonality and basic identities. -/
theorem pauli_isHermitian (j : Fin 3) : (pauli j).IsHermitian := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.conjTranspose_apply]

theorem pauli_trace_zero (j : Fin 3) : (pauli j).trace = 0 := by
  fin_cases j <;> simp [Matrix.trace, Fin.sum_univ_two]

theorem pauli_mul_trace (j k : Fin 3) :
    (pauli j * pauli k).trace = if j = k then 2 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.trace, Fin.sum_univ_two] <;> norm_num

/-- `qubitFromBloch v` has trace 1. -/
theorem qubitFromBloch_trace (v : Fin 3 → ℝ) : (qubitFromBloch v).trace = 1 := by
  unfold qubitFromBloch
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, Matrix.trace_sum, pauli_trace_zero, smul_zero, Finset.sum_const_zero,
    add_zero, smul_eq_mul]
  norm_num

/-- `qubitFromBloch v` is Hermitian. -/
theorem qubitFromBloch_isHermitian (v : Fin 3 → ℝ) : (qubitFromBloch v).IsHermitian := by
  unfold qubitFromBloch
  rw [Matrix.IsHermitian]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, Matrix.conjTranspose_apply] <;> ring

/-- `qubitFromBloch v` is positive semidefinite iff `normSq3 v ≤ 1`. -/
theorem qubitFromBloch_posSemidef_iff (v : Fin 3 → ℝ) :
    (qubitFromBloch v).PosSemidef ↔ normSq3 v ≤ 1 := by
  have hH := qubitFromBloch_isHermitian v
  constructor
  · intro hP
    -- Use `det ≥ 0` from PSD on `2×2`
    have hdet : 0 ≤ (qubitFromBloch v).det.re := by
      have hd := hP.det_nonneg
      exact (Complex.le_def.mp hd).1
    have hd_calc : (qubitFromBloch v).det = ((1 - normSq3 v) / 4 : ℝ) := by
      unfold qubitFromBloch normSq3 dot3
      simp [Matrix.det_fin_two, Fin.sum_univ_three]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hd_calc, Complex.ofReal_re] at hdet
    linarith
  · intro hnorm
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x => ?_⟩
    -- Direct algebraic sum-of-squares check on `x = (x₀, x₁)`
    have hcalc : (star x ⬝ᵥ (qubitFromBloch v *ᵥ x)) =
        (((1 + v 2) / 2 * Complex.normSq (x 0) + (1 - v 2) / 2 * Complex.normSq (x 1) +
          v 0 * (star (x 0) * x 1).re + v 1 * (star (x 0) * x 1).im : ℝ) : ℂ) := by
      unfold qubitFromBloch
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three,
        Complex.ext_iff, Complex.normSq_apply]
      constructor <;> ring
    rw [hcalc]
    have hre : 0 ≤ (1 + v 2) / 2 * Complex.normSq (x 0) +
        (1 - v 2) / 2 * Complex.normSq (x 1) +
        v 0 * (star (x 0) * x 1).re + v 1 * (star (x 0) * x 1).im := by
      have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 := by
        simpa [normSq3, dot3, Fin.sum_univ_three, sq] using hnorm
      have ha : 0 ≤ Complex.normSq (x 0) := Complex.normSq_nonneg _
      have hb : 0 ≤ Complex.normSq (x 1) := Complex.normSq_nonneg _
      have hcs : (v 0 * (star (x 0) * x 1).re + v 1 * (star (x 0) * x 1).im) ^ 2 ≤
          (v 0 ^ 2 + v 1 ^ 2) * (Complex.normSq (x 0) * Complex.normSq (x 1)) := by
        have h1 : (star (x 0) * x 1).re ^ 2 + (star (x 0) * x 1).im ^ 2 =
            Complex.normSq (x 0) * Complex.normSq (x 1) := by
          simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          ring
        nlinarith [sq_nonneg (v 0 * (star (x 0) * x 1).im - v 1 * (star (x 0) * x 1).re)]
      have h12 : (v 0 ^ 2 + v 1 ^ 2) ≤ (1 + v 2) * (1 - v 2) := by nlinarith
      have hprod : (v 0 * (star (x 0) * x 1).re + v 1 * (star (x 0) * x 1).im) ^ 2 ≤
          ((1 + v 2) / 2 * Complex.normSq (x 0) + (1 - v 2) / 2 * Complex.normSq (x 1)) ^ 2 := by
        have hnonneg : 0 ≤ (1 + v 2) * (1 - v 2) := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        have h01 : 0 ≤ Complex.normSq (x 0) * Complex.normSq (x 1) := mul_nonneg ha hb
        nlinarith [sq_nonneg ((1 + v 2) / 2 * Complex.normSq (x 0) -
          (1 - v 2) / 2 * Complex.normSq (x 1))]
      have hsum_nn : 0 ≤ (1 + v 2) / 2 * Complex.normSq (x 0) +
          (1 - v 2) / 2 * Complex.normSq (x 1) := by
        have hv2 : -1 ≤ v 2 ∧ v 2 ≤ 1 := by
          constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        nlinarith
      nlinarith
    exact_mod_cast hre

/-- Every qubit density matrix is `qubitFromBloch (blochVec ρ.mat)`. -/
theorem densityMatrix_eq_qubitFromBloch (ρ : DensityMatrix 2) :
    ρ.mat = qubitFromBloch (blochVec ρ.mat) := by
  have hexp := QubitOutputEntanglementBreaking.pauli_expansion ρ.mat
  rw [ρ.trace_one, one_smul] at hexp
  unfold qubitFromBloch blochVec
  conv_lhs => rw [hexp]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hH : (ρ.mat * pauli j).trace.im = 0 := by
    have h1 := ρ.posSemidef.isHermitian
    have h2 := pauli_isHermitian j
    have htr : star (ρ.mat * pauli j).trace = (ρ.mat * pauli j).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, h2.eq, h1.eq,
        Matrix.trace_mul_comm]
    have him := congr_arg Complex.im htr
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  exact Complex.ext rfl (by simp [hH])

/-- The Bloch vector of any qubit density matrix has norm ≤ 1. -/
theorem blochVec_normSq_le_one (ρ : DensityMatrix 2) :
    normSq3 (blochVec ρ.mat) ≤ 1 := by
  rw [← qubitFromBloch_posSemidef_iff, ← densityMatrix_eq_qubitFromBloch ρ]
  exact ρ.posSemidef

/-- For any Hermitian matrix `A`, `star (⟨x | A | y⟩) = ⟨y | A | x⟩`. -/
theorem hermitian_quadForm_star {α : Type*} [Fintype α] {A : Matrix α α ℂ} (hH : A.IsHermitian)
    (x y : α → ℂ) :
    star (star x ⬝ᵥ (A *ᵥ y)) = star y ⬝ᵥ (A *ᵥ x) := by
  rw [star_dotProduct, star_star, Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]

/-- For any Hermitian matrix `A`, `⟨x | A | x⟩` has zero imaginary part. -/
theorem hermitian_quadForm_im_zero {α : Type*} [Fintype α] {A : Matrix α α ℂ} (hH : A.IsHermitian)
    (x : α → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have him := congr_arg Complex.im (hermitian_quadForm_star hH x x)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
