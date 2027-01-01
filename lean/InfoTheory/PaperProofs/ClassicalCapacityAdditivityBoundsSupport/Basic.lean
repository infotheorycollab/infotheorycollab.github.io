import InfoTheory.Core.Quantum
import InfoTheory.Bridge.Quantum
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

open Matrix InfoTheory.Bridge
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

/-- Holevo information `χ(N ⊗ M)` of a tensor product of two channels (in bits, matching `holevoInfoN`). -/
def holevoInfoTensor {d₁ d₂ e₁ e₂ : ℕ}
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂) : ℝ :=
  sSup { r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m)) (σ : Fin m → DensityMatrix (d₁ * e₁)),
    let avgMat := ∑ x : Fin m, (P.pmf x : ℂ) • tensorChannelApply N M (σ x).mat
    r = matEntropy avgMat - ∑ x : Fin m, P.pmf x * matEntropy (tensorChannelApply N M (σ x).mat) }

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

/-- A channel `N : M_d → M_2` is measure-and-prepare with at most `kMax` outcomes. -/
def IsMeasureAndPrepareLe {d : ℕ} (kMax : ℕ) (N : QuantumChannel d 2) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ kMax) (E : Fin k → Matrix (Fin d) (Fin d) ℂ) (σ : Fin k → DensityMatrix 2),
    (∀ i, (E i).PosSemidef) ∧
    (∑ i : Fin k, E i = 1) ∧
    (∀ ρ : Matrix (Fin d) (Fin d) ℂ, N.applyMat ρ = ∑ i : Fin k, (ρ * E i).trace • (σ i).mat)

theorem IsMeasureAndPrepareLe.toMeasureAndPrepare {d kMax : ℕ} {N : QuantumChannel d 2}
    (h : IsMeasureAndPrepareLe kMax N) : IsMeasureAndPrepare N := by
  rcases h with ⟨k, _, E, σ, hE, hsum, happ⟩
  exact ⟨k, E, σ, hE, hsum, happ⟩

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

/-! ### Shared Lemma Suite (L-b): `natEntropy` invariance, Kronecker additivity, and `minOutNatTensor` properties -/

theorem natEntropy_eq_matEntropy_mul_log2 {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) :
    natEntropy M = matEntropy M * Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [matEntropy_eq_natEntropy_div_log2 hM]
  field_simp

theorem natEntropy_nonneg_of_posSemidef_trace_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (htr : M.trace = 1) : 0 ≤ natEntropy M := by
  rw [natEntropy_eq_matEntropy_mul_log2 hM]
  exact mul_nonneg (matEntropy_nonneg_of_posSemidef_trace_one hM htr) (Real.log_pos one_lt_two).le

theorem natEntropy_unitary_conj {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    natEntropy (U * M * Uᴴ) = natEntropy M := by
  have hUM : (U * M * Uᴴ).PosSemidef := hM.mul_mul_conjTranspose_same U
  rw [natEntropy_eq_matEntropy_mul_log2 hUM, natEntropy_eq_matEntropy_mul_log2 hM,
    matEntropy_unitary_conj U hU M]

theorem natEntropy_submatrix_equiv {d : ℕ} (e : Fin d ≃ Fin d)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    natEntropy (M.submatrix e e) = natEntropy M := by
  have hMe : (M.submatrix e e).PosSemidef := hM.submatrix e
  rw [natEntropy_eq_matEntropy_mul_log2 hMe, natEntropy_eq_matEntropy_mul_log2 hM,
    matEntropy_submatrix_equiv e M]

theorem natEntropy_kronMat {dA dB : ℕ} {A : Matrix (Fin dA) (Fin dA) ℂ}
    {B : Matrix (Fin dB) (Fin dB) ℂ}
    (hA : A.PosSemidef) (htrA : A.trace = 1) (hB : B.PosSemidef) (htrB : B.trace = 1) :
    natEntropy (kronMat A B) = natEntropy A + natEntropy B := by
  have hAB : (kronMat A B).PosSemidef := kronMat_posSemidef hA hB
  rw [natEntropy_eq_matEntropy_mul_log2 hAB, natEntropy_eq_matEntropy_mul_log2 hA,
    natEntropy_eq_matEntropy_mul_log2 hB, matEntropy_kronMat hA htrA hB htrB]
  ring

theorem posSemidef_finset_sum {ι α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem tensorChannelApply_posSemidef {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    {ρ : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ} (hρ : ρ.PosSemidef) :
    (tensorChannelApply N₁ N₂ ρ).PosSemidef := by
  unfold tensorChannelApply
  refine posSemidef_finset_sum _ _ fun a _ => posSemidef_finset_sum _ _ fun b _ => ?_
  exact hρ.mul_mul_conjTranspose_same (kronMat (N₁.kraus a) (N₂.kraus b))

theorem tensorChannelApply_trace {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (ρ : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) :
    (tensorChannelApply N₁ N₂ ρ).trace = ρ.trace := by
  unfold tensorChannelApply
  simp only [Matrix.trace_sum]
  have hstep : ∀ a b, (kronMat (N₁.kraus a) (N₂.kraus b) * ρ *
      (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ).trace =
      (ρ * ((kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * kronMat (N₁.kraus a) (N₂.kraus b))).trace := by
    intro a b
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp_rw [hstep, kronMat_conjTranspose, kronMat_mul, ← Matrix.trace_sum, ← Matrix.mul_sum]
  have hsum : ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
      kronMat ((N₁.kraus a)ᴴ * N₁.kraus a) ((N₂.kraus b)ᴴ * N₂.kraus b) =
      (1 : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) := by
    ext i j
    have hm : 0 < e₁ := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ i.2)
    have hsum_apply : (∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
        kronMat ((N₁.kraus a)ᴴ * N₁.kraus a) ((N₂.kraus b)ᴴ * N₂.kraus b)) i j =
        (∑ a : Fin N₁.numKraus, ((N₁.kraus a)ᴴ * N₁.kraus a)
          ⟨i.1 / e₁, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩
          ⟨j.1 / e₁, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩) *
        (∑ b : Fin N₂.numKraus, ((N₂.kraus b)ᴴ * N₂.kraus b)
          ⟨i.1 % e₁, Nat.mod_lt _ hm⟩ ⟨j.1 % e₁, Nat.mod_lt _ hm⟩) := by
      simp only [Matrix.sum_apply, kronMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_apply]
    have h1 : (∑ a : Fin N₁.numKraus, ((N₁.kraus a)ᴴ * N₁.kraus a)
        ⟨i.1 / e₁, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩
        ⟨j.1 / e₁, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩) =
        (1 : Matrix (Fin d₁) (Fin d₁) ℂ)
        ⟨i.1 / e₁, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩
        ⟨j.1 / e₁, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩ := by
      rw [← Matrix.sum_apply, N₁.tracePreserving]
    have h2 : (∑ b : Fin N₂.numKraus, ((N₂.kraus b)ᴴ * N₂.kraus b)
        ⟨i.1 % e₁, Nat.mod_lt _ hm⟩ ⟨j.1 % e₁, Nat.mod_lt _ hm⟩) =
        (1 : Matrix (Fin e₁) (Fin e₁) ℂ)
        ⟨i.1 % e₁, Nat.mod_lt _ hm⟩ ⟨j.1 % e₁, Nat.mod_lt _ hm⟩ := by
      rw [← Matrix.sum_apply, N₂.tracePreserving]
    rw [h1, h2]
    have hk := congr_fun (congr_fun (kronMat_one d₁ e₁) i) j
    simpa [kronMat, Matrix.of_apply] using hk
  rw [hsum, Matrix.mul_one]

theorem tensorChannelApply_kronMat {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) (σ : Matrix (Fin e₁) (Fin e₁) ℂ) :
    tensorChannelApply N₁ N₂ (kronMat ρ σ) = kronMat (N₁.applyMat ρ) (N₂.applyMat σ) := by
  unfold tensorChannelApply QuantumChannel.applyMat
  have hterm : ∀ a b, kronMat (N₁.kraus a) (N₂.kraus b) * kronMat ρ σ *
      (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ =
      kronMat (N₁.kraus a * ρ * (N₁.kraus a)ᴴ) (N₂.kraus b * σ * (N₂.kraus b)ᴴ) := by
    intro a b
    rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul]
  simp_rw [hterm]
  ext i j
  simp only [Matrix.sum_apply, kronMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Existence of a density matrix in any positive dimension `d > 0` (`|0⟩⟨0|`). -/
def basisZeroDensity {d : ℕ} (hd : 0 < d) : DensityMatrix d :=
  pureState (Pi.single ⟨0, hd⟩ (1 : ℂ)) (by
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ _) h)

theorem minOutNat_nonneg {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) : 0 ≤ minOutNat N := by
  unfold minOutNat
  apply Real.sInf_nonneg
  rintro r ⟨ρ, rfl⟩
  exact natEntropy_nonneg_of_posSemidef_trace_one (applyMat_posSemidef N ρ.posSemidef)
    (by rw [applyMat_trace, ρ.trace_one])

theorem minOutNatTensor_nonneg {d₁ d₂ e₁ e₂ : ℕ}
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂) : 0 ≤ minOutNatTensor N M := by
  unfold minOutNatTensor
  apply Real.sInf_nonneg
  rintro r ⟨ρ, rfl⟩
  exact natEntropy_nonneg_of_posSemidef_trace_one (tensorChannelApply_posSemidef N M ρ.posSemidef)
    (by rw [tensorChannelApply_trace, ρ.trace_one])

/-- Subadditivity of `S_min` on product inputs: `S_min(N ⊗ M) ≤ S_min(N) + S_min(M)` for `d₁, e₁ > 0`. -/
theorem minOutNatTensor_le_add {d₁ d₂ e₁ e₂ : ℕ} (hd₁ : 0 < d₁) (he₁ : 0 < e₁)
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂) :
    minOutNatTensor N M ≤ minOutNat N + minOutNat M := by
  have hBdd : BddBelow { r : ℝ | ∃ ρ : DensityMatrix (d₁ * e₁), r = natEntropy (tensorChannelApply N M ρ.mat) } :=
    ⟨0, by
      rintro r ⟨ρ, rfl⟩
      exact natEntropy_nonneg_of_posSemidef_trace_one
        (tensorChannelApply_posSemidef N M ρ.posSemidef) (by rw [tensorChannelApply_trace, ρ.trace_one])⟩
  have hle_pair : ∀ (ρ : DensityMatrix d₁) (σ : DensityMatrix e₁),
      minOutNatTensor N M ≤ natEntropy (N.applyMat ρ.mat) + natEntropy (M.applyMat σ.mat) := by
    intro ρ σ
    have hmem : natEntropy (tensorChannelApply N M (kronDensity ρ σ).mat) ∈
        { r : ℝ | ∃ τ : DensityMatrix (d₁ * e₁), r = natEntropy (tensorChannelApply N M τ.mat) } :=
      ⟨kronDensity ρ σ, rfl⟩
    have h1 : minOutNatTensor N M ≤ natEntropy (tensorChannelApply N M (kronDensity ρ σ).mat) :=
      csInf_le hBdd hmem
    have h2 : natEntropy (tensorChannelApply N M (kronDensity ρ σ).mat) =
        natEntropy (N.applyMat ρ.mat) + natEntropy (M.applyMat σ.mat) := by
      simp only [kronDensity, tensorChannelApply_kronMat]
      exact natEntropy_kronMat (applyMat_posSemidef N ρ.posSemidef)
        (by rw [applyMat_trace, ρ.trace_one]) (applyMat_posSemidef M σ.posSemidef)
        (by rw [applyMat_trace, σ.trace_one])
    linarith
  have h1 : ∀ ρ : DensityMatrix d₁, minOutNatTensor N M - natEntropy (N.applyMat ρ.mat) ≤ minOutNat M := by
    intro ρ
    have hneM : { r : ℝ | ∃ σ : DensityMatrix e₁, r = natEntropy (M.applyMat σ.mat) }.Nonempty :=
      ⟨_, basisZeroDensity he₁, rfl⟩
    apply le_csInf hneM
    rintro r ⟨σ, rfl⟩
    linarith [hle_pair ρ σ]
  have h2 : minOutNatTensor N M - minOutNat M ≤ minOutNat N := by
    have hneN : { r : ℝ | ∃ ρ : DensityMatrix d₁, r = natEntropy (N.applyMat ρ.mat) }.Nonempty :=
      ⟨_, basisZeroDensity hd₁, rfl⟩
    apply le_csInf hneN
    rintro r ⟨ρ, rfl⟩
    linarith [h1 ρ]
  linarith

theorem additivityGap_nonneg {d₁ d₂ e₁ e₂ : ℕ} (hd₁ : 0 < d₁) (he₁ : 0 < e₁)
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂) :
    0 ≤ additivityGap N M := by
  unfold additivityGap
  linarith [minOutNatTensor_le_add hd₁ he₁ N M]

/-- Swap equivalence `Fin (a * b) ≃ Fin (b * a)` matching `kronMat` row-major indexing. -/
def finMulSwap (a b : ℕ) : Fin (a * b) ≃ Fin (b * a) :=
  (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin a) (Fin b))).trans finProdFinEquiv

theorem kronMat_swap {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (kronMat A B).submatrix (finMulSwap m₂ m₁) (finMulSwap n₂ n₁) = kronMat B A := by
  ext i j
  have hi_pos : 0 < m₂ * m₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hj_pos : 0 < n₂ * n₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hm₁ : 0 < m₁ := Nat.pos_of_mul_pos_left hi_pos
  have hm₂ : 0 < m₂ := Nat.pos_of_mul_pos_right hi_pos
  have hn₁ : 0 < n₁ := Nat.pos_of_mul_pos_left hj_pos
  have hn₂ : 0 < n₂ := Nat.pos_of_mul_pos_right hj_pos
  have hval_i : (finMulSwap m₂ m₁ i).1 = (i.1 % m₁) * m₂ + i.1 / m₁ := by
    simp [finMulSwap, finProdFinEquiv]; ring
  have hval_j : (finMulSwap n₂ n₁ j).1 = (j.1 % n₁) * n₂ + j.1 / n₁ := by
    simp [finMulSwap, finProdFinEquiv]; ring
  have hdiv_i : (finMulSwap m₂ m₁ i).1 / m₂ = i.1 % m₁ := by
    rw [hval_i, mul_comm, Nat.mul_add_div hm₂, Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith [i.2])), add_zero]
  have hmod_i : (finMulSwap m₂ m₁ i).1 % m₂ = i.1 / m₁ := by
    rw [hval_i, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith [i.2]))]
  have hdiv_j : (finMulSwap n₂ n₁ j).1 / n₂ = j.1 % n₁ := by
    rw [hval_j, mul_comm, Nat.mul_add_div hn₂, Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith [j.2])), add_zero]
  have hmod_j : (finMulSwap n₂ n₁ j).1 % n₂ = j.1 / n₁ := by
    rw [hval_j, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith [j.2]))]
  simp only [Matrix.submatrix_apply, kronMat, Matrix.of_apply]
  rw [mul_comm]
  congr 1
  · congr 1 <;> exact Fin.ext (by assumption)
  · congr 1 <;> exact Fin.ext (by assumption)

/-- Symmetry of tensor-product minimum output entropy: `S_min(N ⊗ M) = S_min(M ⊗ N)`. -/
theorem minOutNatTensor_comm {d₁ d₂ e₁ e₂ : ℕ}
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂) :
    minOutNatTensor N M = minOutNatTensor M N := by
  -- Show the sets of output entropies are identical by swapping inputs/outputs via `finMulSwap`.
  have hsub : ∀ {a₁ a₂ b₁ b₂ : ℕ} (A : QuantumChannel a₁ a₂) (B : QuantumChannel b₁ b₂)
      (ρ : DensityMatrix (a₁ * b₁)),
      ∃ σ : DensityMatrix (b₁ * a₁),
        natEntropy (tensorChannelApply B A σ.mat) = natEntropy (tensorChannelApply A B ρ.mat) := by
    intro a₁ a₂ b₁ b₂ A B ρ
    let eIn := finMulSwap b₁ a₁
    let eOut := finMulSwap b₂ a₂
    let σMat : Matrix (Fin (b₁ * a₁)) (Fin (b₁ * a₁)) ℂ := ρ.mat.submatrix eIn eIn
    have hσ_psd : σMat.PosSemidef := ρ.posSemidef.submatrix eIn
    have hσ_tr : σMat.trace = 1 := by
      have h1 : σMat.trace = ρ.mat.trace := by
        simp only [Matrix.trace, Matrix.diag, σMat, Matrix.submatrix_apply]
        exact Equiv.sum_comp eIn (fun x => ρ.mat x x)
      rw [h1, ρ.trace_one]
    refine ⟨⟨σMat, hσ_psd, hσ_tr⟩, ?_⟩
    have hmat : tensorChannelApply B A σMat =
        (tensorChannelApply A B ρ.mat).submatrix eOut eOut := by
      unfold tensorChannelApply
      rw [Finset.sum_comm]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, σMat]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hK : ∀ p q, kronMat (B.kraus b) (A.kraus a) p q =
          kronMat (A.kraus a) (B.kraus b) (eOut p) (eIn q) := fun p q => by
        have := congr_fun (congr_fun (kronMat_swap (A.kraus a) (B.kraus b)) p) q
        exact this.symm
      simp_rw [hK]
      refine Fintype.sum_equiv eIn _ _ fun x => ?_
      congr 1
      refine Fintype.sum_equiv eIn _ _ fun y => ?_
      rfl
    rw [hmat]
    -- `natEntropy (X.submatrix eOut eOut) = natEntropy X` via unitary conjugation / charpoly
    have hX : (tensorChannelApply A B ρ.mat).PosSemidef :=
      tensorChannelApply_posSemidef A B ρ.posSemidef
    have hXe : ((tensorChannelApply A B ρ.mat).submatrix eOut eOut).PosSemidef := hX.submatrix eOut
    rw [natEntropy_eq_matEntropy_mul_log2 hXe, natEntropy_eq_matEntropy_mul_log2 hX]
    congr 1
    have h1 : ∀ {m n : ℕ} (hmn : m = n) (M : Matrix (Fin n) (Fin n) ℂ) (e : Fin m ≃ Fin n),
        matEntropy (M.submatrix e e) = matEntropy M := by
      intro m n hmn M e
      subst hmn
      exact matEntropy_submatrix_equiv e M
    exact h1 (Nat.mul_comm b₂ a₂) (tensorChannelApply A B ρ.mat) eOut
  unfold minOutNatTensor
  congr 1
  ext r
  constructor
  · rintro ⟨ρ, rfl⟩
    obtain ⟨σ, hσ⟩ := hsub N M ρ
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, rfl⟩
    obtain ⟨ρ, hρ⟩ := hsub M N σ
    exact ⟨ρ, hρ.symm⟩

/-! ### Shared Lemma Suite (L-a): Qubit entropy `H(σ) = b(‖a‖)` and `S_min(N) = b(R_N)` -/

/-- Exact natural-log entropy of a qubit state `qubitFromBloch v` (`‖v‖² ≤ 1`):
    `natEntropy (qubitFromBloch v) = bNat (norm3 v)`. -/
theorem natEntropy_qubitFromBloch {v : Fin 3 → ℝ} (hv : normSq3 v ≤ 1) :
    natEntropy (qubitFromBloch v) = bNat (norm3 v) := by
  set M := qubitFromBloch v
  have hH : M.IsHermitian := qubitFromBloch_isHermitian v
  set r := norm3 v
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![( ((1 + r) / 2 : ℝ) : ℂ ), ( ((1 - r) / 2 : ℝ) : ℂ )]
  have hDH : D.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal, Matrix.conjTranspose_apply]
  -- Both `M` and `D` are 2×2 matrices with trace `1` and determinant `(1 - r²)/4`, so same charpoly!
  have htrM : M.trace = 1 := qubitFromBloch_trace v
  have hdetM : M.det = ((1 - r ^ 2) / 4 : ℝ) := by
    have hsq : r ^ 2 = normSq3 v := norm3_sq v
    rw [hsq]
    unfold M qubitFromBloch normSq3 dot3
    simp [Matrix.det_fin_two, Fin.sum_univ_three]
    ring_nf; simp [Complex.I_sq]; ring
  have htrD : D.trace = 1 := by
    simp [D, Matrix.trace, Fin.sum_univ_two]; push_cast; ring
  have hdetD : D.det = ((1 - r ^ 2) / 4 : ℝ) := by
    simp [D, Matrix.det_diagonal, Fin.prod_univ_two]; push_cast; ring
  have hcp : M.charpoly = D.charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htrM, hdetM, htrD, hdetD]
  have hP_M : M.PosSemidef := (qubitFromBloch_posSemidef_iff v).mpr hv
  have hr1 : r ≤ 1 := by
    have : r ^ 2 ≤ 1 := by rw [norm3_sq]; exact hv
    nlinarith [norm3_nonneg v]
  have hP_D : D.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hDH, fun x => ?_⟩
    have hval : star x ⬝ᵥ (D *ᵥ x) =
        (((1 + r) / 2 * Complex.normSq (x 0) + (1 - r) / 2 * Complex.normSq (x 1) : ℝ) : ℂ) := by
      simp only [D, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.star_def]
      have h0 : (starRingEnd ℂ) (x 0) * (((1 + r) / 2 : ℝ) * x 0) =
          (((1 + r) / 2 * Complex.normSq (x 0) : ℝ) : ℂ) := by
        push_cast; rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (x 0)), mul_assoc,
          mul_comm ((starRingEnd ℂ) (x 0)), Complex.mul_conj]
      have h1 : (starRingEnd ℂ) (x 1) * (((1 - r) / 2 : ℝ) * x 1) =
          (((1 - r) / 2 * Complex.normSq (x 1) : ℝ) : ℂ) := by
        push_cast; rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (x 1)), mul_assoc,
          mul_comm ((starRingEnd ℂ) (x 1)), Complex.mul_conj]
      rw [h0, h1, ← Complex.ofReal_add]
    rw [hval]
    have hnn : 0 ≤ (1 + r) / 2 * Complex.normSq (x 0) + (1 - r) / 2 * Complex.normSq (x 1) :=
      add_nonneg (mul_nonneg (by linarith [norm3_nonneg v]) (Complex.normSq_nonneg _))
        (mul_nonneg (by linarith) (Complex.normSq_nonneg _))
    exact_mod_cast hnn
  have hmat_eq : matEntropy M = matEntropy D := matEntropy_eq_of_charpoly_eq hH hDH hcp
  rw [natEntropy_eq_matEntropy_mul_log2 hP_M, hmat_eq, ← natEntropy_eq_matEntropy_mul_log2 hP_D]
  -- Compute `natEntropy D` directly via `matEntropy_diag_real`
  have hD_ent : matEntropy D = negPLogP ((1 + r) / 2) + negPLogP ((1 - r) / 2) := by
    have hD_eq : D = Matrix.diagonal (fun i : Fin 2 => (![(1 + r) / 2, (1 - r) / 2] i : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal]
    rw [hD_eq, matEntropy_diag_real]
    simp [Fin.sum_univ_two]
  rw [natEntropy_eq_matEntropy_mul_log2 hP_D, hD_ent,
    negPLogP_eq_fNat_div_log2 (by linarith [norm3_nonneg v]),
    negPLogP_eq_fNat_div_log2 (by linarith)]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold bNat hNat fNat
  have h1 : 1 - (1 + r) / 2 = (1 - r) / 2 := by ring
  rw [h1]
  field_simp
  ring

theorem natEntropy_qubit_density (ρ : DensityMatrix 2) :
    natEntropy ρ.mat = bNat (norm3 (blochVec ρ.mat)) := by
  conv_lhs => rw [densityMatrix_eq_qubitFromBloch ρ]
  exact natEntropy_qubitFromBloch (blochVec_normSq_le_one ρ)

theorem maxBlochRadius_nonneg {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) :
    0 ≤ maxBlochRadius N := by
  unfold maxBlochRadius
  have hbdd : BddAbove { r : ℝ | ∃ ρ : DensityMatrix d, r = norm3 (blochVec (N.applyMat ρ.mat)) } :=
    ⟨1, by
      rintro r ⟨ρ, rfl⟩
      have h1 : normSq3 (blochVec (applyDensity N ρ).mat) ≤ 1 := blochVec_normSq_le_one (applyDensity N ρ)
      have h2 : norm3 (blochVec (N.applyMat ρ.mat)) ^ 2 ≤ 1 := by rw [norm3_sq]; exact h1
      nlinarith [norm3_nonneg (blochVec (N.applyMat ρ.mat))]⟩
  exact le_trans (norm3_nonneg _)
    (le_csSup hbdd ⟨basisZeroDensity hd, rfl⟩)

theorem maxBlochRadius_le_one {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) :
    maxBlochRadius N ≤ 1 := by
  unfold maxBlochRadius
  have hne : { r : ℝ | ∃ ρ : DensityMatrix d, r = norm3 (blochVec (N.applyMat ρ.mat)) }.Nonempty :=
    ⟨_, basisZeroDensity hd, rfl⟩
  apply csSup_le hne
  rintro r ⟨ρ, rfl⟩
  have h1 : normSq3 (blochVec (applyDensity N ρ).mat) ≤ 1 := blochVec_normSq_le_one (applyDensity N ρ)
  have h2 : norm3 (blochVec (N.applyMat ρ.mat)) ^ 2 ≤ 1 := by rw [norm3_sq]; exact h1
  nlinarith [norm3_nonneg (blochVec (N.applyMat ρ.mat))]

theorem norm3_blochVec_le_maxBlochRadius {d : ℕ} (N : QuantumChannel d 2) (ρ : DensityMatrix d) :
    norm3 (blochVec (N.applyMat ρ.mat)) ≤ maxBlochRadius N := by
  unfold maxBlochRadius
  have hbdd : BddAbove { r : ℝ | ∃ σ : DensityMatrix d, r = norm3 (blochVec (N.applyMat σ.mat)) } :=
    ⟨1, by
      rintro r ⟨σ, rfl⟩
      have h1 : normSq3 (blochVec (applyDensity N σ).mat) ≤ 1 := blochVec_normSq_le_one (applyDensity N σ)
      have h2 : norm3 (blochVec (N.applyMat σ.mat)) ^ 2 ≤ 1 := by rw [norm3_sq]; exact h1
      nlinarith [norm3_nonneg (blochVec (N.applyMat σ.mat))]⟩
  exact le_csSup hbdd ⟨ρ, rfl⟩

/-- `bNat` is continuous on `ℝ`. -/
theorem continuous_bNat : Continuous bNat := by
  unfold bNat hNat
  have hcont : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
  exact ((hcont.comp ((continuous_const.add continuous_id).div_const 2)).add
    (hcont.comp (continuous_const.sub ((continuous_const.add continuous_id).div_const 2)))).neg

/-- `bNat` is antitone on `[0, 1]`. -/
theorem bNat_antitoneOn : AntitoneOn bNat (Set.Icc 0 1) := by
  -- Use `hNat p = -(p ln p + (1-p) ln(1-p))` is antitone on `[1/2, 1]` via concavity of `negPLogP`
  -- and symmetry `hNat (1 - p) = hNat p`!
  intro r₁ hr₁ r₂ hr₂ hle
  by_cases heq : r₁ = r₂
  · rw [heq]
  · -- Express `(1 + r₁)/2` as convex combination of `(1 + r₂)/2` and `(1 - r₂)/2`!
    have hr2_pos : 0 < r₂ := lt_of_le_of_lt hr₁.1 (lt_of_le_of_ne hle heq)
    let t : ℝ := (r₂ + r₁) / (2 * r₂)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hr₁.1]) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb : (1 + r₁) / 2 = t * ((1 + r₂) / 2) + (1 - t) * ((1 - r₂) / 2) := by
      dsimp only [t]; field_simp; ring
    have hsym : hNat ((1 - r₂) / 2) = hNat ((1 + r₂) / 2) := by
      unfold hNat
      have h1 : 1 - (1 - r₂) / 2 = (1 + r₂) / 2 := by ring
      have h2 : 1 - (1 + r₂) / 2 = (1 - r₂) / 2 := by ring
      rw [h1, h2]; ring
    have hconc : ConcaveOn ℝ (Set.Ici 0) fNat := by
      have h1 := concaveOn_negPLogP
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      have h2 := h1.2 hx hy ha hb hab
      have hx' : 0 ≤ x := hx
      have hy' : 0 ≤ y := hy
      have hxy' : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
      simp only [smul_eq_mul] at h2 ⊢
      rw [negPLogP_eq_fNat_div_log2 hx', negPLogP_eq_fNat_div_log2 hy',
        negPLogP_eq_fNat_div_log2 hxy'] at h2
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have := mul_le_mul_of_nonneg_right h2 hlog2.le
      field_simp at this ⊢
      linarith
    have hconc_h : t * hNat ((1 + r₂) / 2) + (1 - t) * hNat ((1 - r₂) / 2) ≤
        hNat (t * ((1 + r₂) / 2) + (1 - t) * ((1 - r₂) / 2)) := by
      unfold hNat
      have hp1 : 0 ≤ (1 + r₂) / 2 := by linarith
      have hm1 : 0 ≤ (1 - r₂) / 2 := by linarith [hr₂.2]
      have h1 := hconc.2 hp1 hm1 ht0 (sub_nonneg.mpr ht1) (by ring)
      have h2 := hconc.2 hm1 hp1 ht0 (sub_nonneg.mpr ht1) (by ring)
      simp only [smul_eq_mul, fNat] at h1 h2
      have heq1 : 1 - (1 + r₂) / 2 = (1 - r₂) / 2 := by ring
      have heq2 : 1 - (1 - r₂) / 2 = (1 + r₂) / 2 := by ring
      have heq3 : 1 - (t * ((1 + r₂) / 2) + (1 - t) * ((1 - r₂) / 2)) =
          t * ((1 - r₂) / 2) + (1 - t) * ((1 + r₂) / 2) := by ring
      rw [heq1, heq2, heq3]
      linarith
    unfold bNat
    rw [← hcomb, hsym] at hconc_h
    linarith

/-- **(L-a) Exact single-channel minimum output entropy for qubit-output channels:**
    `minOutNat N = bNat (maxBlochRadius N)` for every `N : QuantumChannel d 2` with `0 < d`. -/
theorem minOutNat_eq_bNat_maxBlochRadius {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) :
    minOutNat N = bNat (maxBlochRadius N) := by
  set R := maxBlochRadius N
  have hR0 : 0 ≤ R := maxBlochRadius_nonneg hd N
  have hR1 : R ≤ 1 := maxBlochRadius_le_one hd N
  have hset : { r : ℝ | ∃ ρ : DensityMatrix d, r = natEntropy (N.applyMat ρ.mat) } =
      { r : ℝ | ∃ ρ : DensityMatrix d, r = bNat (norm3 (blochVec (N.applyMat ρ.mat))) } := by
    ext r
    constructor
    · rintro ⟨ρ, rfl⟩
      exact ⟨ρ, by have := natEntropy_qubit_density (applyDensity N ρ); simpa [applyDensity] using this⟩
    · rintro ⟨ρ, rfl⟩
      exact ⟨ρ, by have := natEntropy_qubit_density (applyDensity N ρ); simpa [applyDensity] using this.symm⟩
  unfold minOutNat
  rw [hset]
  apply le_antisymm
  · -- `sInf ≤ bNat R`: for every `ε > 0`, pick `r` close to `R` by continuity of `bNat`
    by_contra hlt
    push Not at hlt
    set ε := sInf { r : ℝ | ∃ ρ : DensityMatrix d, r = bNat (norm3 (blochVec (N.applyMat ρ.mat))) } - bNat R
    have hε : 0 < ε := by linarith
    have hcont := (Metric.continuousAt_iff.mp (continuous_bNat.continuousAt (x := R))) ε hε
    rcases hcont with ⟨δ, hδ, hclose⟩
    -- Since `R = sSup S`, there exists `ρ` with `R - δ < norm3 (blochVec (N(ρ))) ≤ R`
    have hne : { r : ℝ | ∃ ρ : DensityMatrix d, r = norm3 (blochVec (N.applyMat ρ.mat)) }.Nonempty :=
      ⟨_, basisZeroDensity hd, rfl⟩
    obtain ⟨r, ⟨ρ, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hne (by linarith : R - δ < R)
    have hr_le : norm3 (blochVec (N.applyMat ρ.mat)) ≤ R := norm3_blochVec_le_maxBlochRadius N ρ
    have hdist : dist (norm3 (blochVec (N.applyMat ρ.mat))) R < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hbd := hclose hdist
    rw [Real.dist_eq] at hbd
    have hbdd : BddBelow { r : ℝ | ∃ σ : DensityMatrix d, r = bNat (norm3 (blochVec (N.applyMat σ.mat))) } :=
      ⟨bNat R, by
        rintro _ ⟨σ, rfl⟩
        exact bNat_antitoneOn ⟨norm3_nonneg _, le_trans (norm3_blochVec_le_maxBlochRadius N σ) hR1⟩
          ⟨hR0, hR1⟩ (norm3_blochVec_le_maxBlochRadius N σ)⟩
    have hinf_le : sInf { r : ℝ | ∃ σ : DensityMatrix d, r = bNat (norm3 (blochVec (N.applyMat σ.mat))) } ≤
        bNat (norm3 (blochVec (N.applyMat ρ.mat))) := csInf_le hbdd ⟨ρ, rfl⟩
    have hle_eps : bNat (norm3 (blochVec (N.applyMat ρ.mat))) - bNat R < ε :=
      lt_of_le_of_lt (le_abs_self _) hbd
    linarith
  · -- `bNat R ≤ sInf`: every output has radius `≤ R`, and `bNat` is antitone on `[0, 1]`
    have hne : { r : ℝ | ∃ ρ : DensityMatrix d, r = bNat (norm3 (blochVec (N.applyMat ρ.mat))) }.Nonempty :=
      ⟨_, basisZeroDensity hd, rfl⟩
    apply le_csInf hne
    rintro _ ⟨ρ, rfl⟩
    exact bNat_antitoneOn ⟨norm3_nonneg _, le_trans (norm3_blochVec_le_maxBlochRadius N ρ) hR1⟩
      ⟨hR0, hR1⟩ (norm3_blochVec_le_maxBlochRadius N ρ)

/-- Every measure-and-prepare channel has a PPT Choi matrix (unnormalized and normalized). -/
theorem isMeasureAndPrepare_ppt {d : ℕ} {N : QuantumChannel d 2}
    (hEB : IsMeasureAndPrepare N) :
    (transposeOutput (unnormChoiMat N)).PosSemidef := by
  rcases hEB with ⟨k, E, σ, hE_psd, _, hEq⟩
  -- `(d J_N)^{Γ_out} = ∑_i E_iᵀ ⊗ (σ_i)ᵀ`!
  have hdecomp : transposeOutput (unnormChoiMat N) =
      ∑ i : Fin k, (E i)ᵀ ⊗ₖ (σ i).matᵀ := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [transposeOutput, unnormChoiMat, Matrix.of_apply, Matrix.sum_apply,
      Matrix.kronecker_apply, Matrix.transpose_apply, hEq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htr : (Matrix.single a c (1 : ℂ) * E i).trace = E i c a := by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]
    rw [Matrix.smul_apply, htr, smul_eq_mul]
  rw [hdecomp]
  refine posSemidef_finset_sum _ _ fun i _ => ?_
  have hET : (E i)ᵀ.PosSemidef := (hE_psd i).transpose
  have hσT : (σ i).matᵀ.PosSemidef := (σ i).posSemidef.transpose
  exact hET.kronecker hσT

/-- For `d > 0`, `IsMeasureAndPrepare N → (transposeOutput (choiMat N)).PosSemidef`. -/
theorem isMeasureAndPrepare_choi_ppt {d : ℕ} (hd : 0 < d) {N : QuantumChannel d 2}
    (hEB : IsMeasureAndPrepare N) :
    (transposeOutput (choiMat N)).PosSemidef := by
  have heq : transposeOutput (choiMat N) =
      ((1 / (d : ℝ) : ℝ) : ℂ) • transposeOutput (unnormChoiMat N) := by
    ext p q; simp [transposeOutput, choiMat, unnormChoiMat]
  rw [heq]
  have hnn : (0 : ℂ) ≤ ((1 / (d : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
  exact (isMeasureAndPrepare_ppt hEB).smul hnn

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
