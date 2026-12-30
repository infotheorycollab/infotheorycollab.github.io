import InfoTheory.Bridge.Quantum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Shared Definitions for Quantitative Product-State Stability of Qubit Channels

Core definitions and elementary properties built on `InfoTheory.Core.Quantum` and
`InfoTheory.Bridge.Quantum`:
- Choi matrix `choiMatrix`, minimum Choi eigenvalue `choiMinEig`, and channel adjoint `channelAdjoint`
- Bloch vector representation `blochVec`, `blochMat`, affine action `blochLinearMap`/`blochShift`,
  top singular value `blochOpNorm`, determinant formula, and qubit entropy formula
- Convex roof `convexRoof` (`F_L`), constrained Holevo function `constrainedHolevo` (`h_L`),
  ensemble Holevo information `holevoEnsemble`, Holevo capacity `holevoCap`,
  additivity surplus `additivitySurplus` (`g_{N,M}`), quantum mutual information `quantumMutualInfo`,
  and `n`-qubit single-site marginals `singleSiteMarginal`
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-- Binary entropy in bits `H₂(p) = -p log₂ p - (1 - p) log₂ (1 - p)`. -/
def binaryEntropy (p : ℝ) : ℝ :=
  negPLogP p + negPLogP (1 - p)

lemma binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  simp [binaryEntropy, add_comm]

lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : log2 (1 / 2 : ℝ) = -1 := by
    rw [log2, one_div, Real.log_inv, neg_div, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  have hneg : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
  rw [binaryEntropy, h1]
  unfold negPLogP
  rw [if_neg hneg, hlog]
  ring

/-- Indexed Pauli matrices `σ₁, σ₂, σ₃`. -/
def pauli (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match j with
  | 0 => pauliX
  | 1 => pauliY
  | 2 => pauliZ

lemma pauli_isHermitian (j : Fin 3) : (pauli j).IsHermitian := by
  fin_cases j <;>
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [pauli, pauliX, pauliY, pauliZ]

lemma pauli_mul_self (j : Fin 3) : pauli j * pauli j = 1 := by
  fin_cases j <;>
  · ext i k
    fin_cases i <;> fin_cases k <;>
      simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli_trace (j : Fin 3) : (pauli j).trace = 0 := by
  fin_cases j <;> simp [pauli, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]

lemma pauli_trace_mul (j k : Fin 3) :
    (pauli j * pauli k).trace = if j = k then 2 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Rank-one outer product `|u⟩⟨v|`. -/
def ketBra {d : ℕ} (u v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => u i * star (v j)

lemma ketBra_conjTranspose {d : ℕ} (u v : Fin d → ℂ) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext i j
  simp [ketBra, Matrix.conjTranspose_apply, mul_comm]

lemma ketBra_posSemidef {d : ℕ} (u : Fin d → ℂ) : (ketBra u u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · exact ketBra_conjTranspose u u
  · have h : star x ⬝ᵥ (ketBra u u).mulVec x =
        star (∑ i, star (u i) * x i) * (∑ j, star (u j) * x j) := by
      simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h]
    exact star_mul_self_nonneg _

lemma ketBra_trace {d : ℕ} (u v : Fin d → ℂ) :
    (ketBra u v).trace = ∑ i, star (v i) * u i := by
  simp [Matrix.trace, ketBra, mul_comm]

/-- Hilbert–Schmidt adjoint `N*(Y) = ∑_a K_a† Y K_a` of a quantum channel. -/
def channelAdjoint {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  ∑ a : Fin N.numKraus, (N.kraus a)ᴴ * Y * N.kraus a

lemma channelAdjoint_one {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    channelAdjoint N 1 = 1 := by
  simp [channelAdjoint, N.tracePreserving]

lemma channelAdjoint_trace {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) (X : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (Y * N.applyMat X).trace = (channelAdjoint N Y * X).trace := by
  simp only [QuantumChannel.applyMat, channelAdjoint, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

lemma channelAdjoint_posSemidef {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    {Y : Matrix (Fin d₂) (Fin d₂) ℂ} (hY : Y.PosSemidef) :
    (channelAdjoint N Y).PosSemidef := by
  unfold channelAdjoint
  exact Finset.sum_induction (fun a => (N.kraus a)ᴴ * Y * N.kraus a)
    (fun M => M.PosSemidef) (fun _ _ h₁ h₂ => h₁.add h₂)
    Matrix.PosSemidef.zero (fun a _ => hY.conjTranspose_mul_mul_same (N.kraus a))

lemma channelAdjoint_add {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (Y₁ Y₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    channelAdjoint N (Y₁ + Y₂) = channelAdjoint N Y₁ + channelAdjoint N Y₂ := by
  simp [channelAdjoint, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma channelAdjoint_smul {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (c : ℂ)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) :
    channelAdjoint N (c • Y) = c • channelAdjoint N Y := by
  simp [channelAdjoint, Finset.smul_sum]

lemma channelAdjoint_conjTranspose {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (channelAdjoint N Y)ᴴ = channelAdjoint N Yᴴ := by
  simp [channelAdjoint, Matrix.conjTranspose_sum, Matrix.mul_assoc]

/-- Unnormalized Choi matrix `J_N = ∑_{i,j} |i⟩⟨j| ⊗ N(|i⟩⟨j|)` of a qubit channel (trace 2). -/
def choiMatrix (N : QuantumChannel 2 2) : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    kronMat (Matrix.single i j 1) (N.applyMat (Matrix.single i j 1))

lemma choiMatrix_apply (N : QuantumChannel 2 2) (r s : Fin (2 * 2)) :
    choiMatrix N r s =
      ∑ a : Fin N.numKraus,
        N.kraus a ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨r.1 / 2, by omega⟩ *
        star (N.kraus a ⟨s.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨s.1 / 2, by omega⟩) := by
  fin_cases r <;> fin_cases s <;>
    simp [choiMatrix, kronMat, QuantumChannel.applyMat, Matrix.single, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma choiMatrix_eq_sum_ketBra (N : QuantumChannel 2 2) :
    choiMatrix N = ∑ a : Fin N.numKraus,
      ketBra (fun r : Fin (2 * 2) =>
          N.kraus a ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨r.1 / 2, by omega⟩)
        (fun r : Fin (2 * 2) =>
          N.kraus a ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨r.1 / 2, by omega⟩) := by
  ext r s
  rw [choiMatrix_apply]
  simp [ketBra, Matrix.sum_apply]

lemma choiMatrix_posSemidef (N : QuantumChannel 2 2) : (choiMatrix N).PosSemidef := by
  rw [choiMatrix_eq_sum_ketBra]
  exact Finset.sum_induction (fun a => ketBra
      (fun r : Fin (2 * 2) =>
        N.kraus a ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨r.1 / 2, by omega⟩)
      (fun r : Fin (2 * 2) =>
        N.kraus a ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨r.1 / 2, by omega⟩))
    (fun M => M.PosSemidef) (fun _ _ h₁ h₂ => h₁.add h₂)
    Matrix.PosSemidef.zero (fun a _ => ketBra_posSemidef _)

lemma choiMatrix_trace (N : QuantumChannel 2 2) : (choiMatrix N).trace = 2 := by
  rw [choiMatrix_eq_sum_ketBra, Matrix.trace_sum]
  have h1 : ∀ a : Fin N.numKraus,
      (ketBra (fun r : Fin (2 * 2) =>
          N.kraus a ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨r.1 / 2, by omega⟩)
        (fun r : Fin (2 * 2) =>
          N.kraus a ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨r.1 / 2, by omega⟩)).trace =
      ((N.kraus a)ᴴ * N.kraus a).trace := by
    intro a
    rw [ketBra_trace]
    change (∑ r : Fin 4,
      star (N.kraus a ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨r.1 / 2, by omega⟩) *
      N.kraus a ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨r.1 / 2, by omega⟩) =
      ((N.kraus a)ᴴ * N.kraus a).trace
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num
    ring
  simp_rw [h1, ← Matrix.trace_sum, N.tracePreserving]
  simp [Matrix.trace]

/-- Minimum eigenvalue `λ = λ_min(J_N)` of the unnormalized Choi matrix. -/
def choiMinEig (N : QuantumChannel 2 2) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin (2 * 2) => (choiMatrix_posSemidef N).isHermitian.eigenvalues i)

lemma choiMinEig_nonneg (N : QuantumChannel 2 2) : 0 ≤ choiMinEig N := by
  unfold choiMinEig
  rw [Finset.le_inf'_iff]
  intro i _
  exact (choiMatrix_posSemidef N).eigenvalues_nonneg i

lemma choiMinEig_le_half (N : QuantumChannel 2 2) : choiMinEig N ≤ 1 / 2 := by
  have hsum : ∑ i : Fin (2 * 2), (choiMatrix_posSemidef N).isHermitian.eigenvalues i = 2 := by
    have htr := (choiMatrix_posSemidef N).isHermitian.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re htr
    rw [choiMatrix_trace] at hre
    simpa [Complex.re_sum] using hre.symm
  have hle : ∑ _i : Fin (2 * 2), choiMinEig N ≤
      ∑ i : Fin (2 * 2), (choiMatrix_posSemidef N).isHermitian.eigenvalues i :=
    Finset.sum_le_sum fun i _ => Finset.inf'_le _ (Finset.mem_univ i)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hle
  norm_num at hle
  linarith

lemma posSemidef_sub_smul_iff_le_eigenvalues {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (lam : ℝ) :
    (M - (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef ↔
      ∀ i : Fin d, lam ≤ hM.eigenvalues i := by
  let U : Matrix (Fin d) (Fin d) ℂ := hM.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdiag : Uᴴ * M * U = Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
    simpa [U, Function.comp_def] using h
  have hconj : Uᴴ * (M - (lam : ℂ) • 1) * U =
      Matrix.diagonal (fun i => ((hM.eigenvalues i - lam : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiag, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  constructor
  · intro hpos i
    have hD : (Matrix.diagonal (fun k => ((hM.eigenvalues k - lam : ℝ) : ℂ))).PosSemidef := by
      rw [← hconj]
      exact hpos.conjTranspose_mul_mul_same U
    have hdi := hD.diag_nonneg (i := i)
    simp only [Matrix.diagonal_apply_eq] at hdi
    have hre := (Complex.nonneg_iff.mp hdi).1
    simp only [Complex.ofReal_re] at hre
    linarith
  · intro hle
    have hD : (Matrix.diagonal (fun k => ((hM.eigenvalues k - lam : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hle i))
    have hback : M - (lam : ℂ) • 1 = U * (Uᴴ * (M - (lam : ℂ) • 1) * U) * Uᴴ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_assoc,
        hU', Matrix.mul_one]
    rw [hback, hconj]
    have := hD.conjTranspose_mul_mul_same Uᴴ
    simpa using this

lemma choiMatrix_sub_smul_posSemidef (N : QuantumChannel 2 2) {lam : ℝ}
    (h : lam ≤ choiMinEig N) :
    (choiMatrix N - (lam : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)).PosSemidef := by
  rw [posSemidef_sub_smul_iff_le_eigenvalues (choiMatrix_posSemidef N).isHermitian]
  intro i
  exact le_trans h (Finset.inf'_le _ (Finset.mem_univ i))

lemma le_choiMinEig_of_sub_posSemidef (N : QuantumChannel 2 2) {lam : ℝ}
    (h : (choiMatrix N - (lam : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)).PosSemidef) :
    lam ≤ choiMinEig N := by
  unfold choiMinEig
  rw [Finset.le_inf'_iff]
  intro i _
  exact (posSemidef_sub_smul_iff_le_eigenvalues (choiMatrix_posSemidef N).isHermitian lam).mp h i

/-! ### Bloch Coordinates and Qubit Channel Affine Action -/

/-- Bloch vector `v_a ∈ ℝ³` of a `2 × 2` matrix: `v_j = Re Tr(a σ_j)`. -/
def blochVec (a : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  fun j => (a * pauli j).trace.re

/-- Squared Euclidean norm `‖v‖₂²` in `ℝ³`. -/
def blochNormSq (v : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, (v j) ^ 2

/-- Euclidean norm `‖v‖₂` in `ℝ³`. -/
def blochNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (blochNormSq v)

lemma blochNormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ blochNormSq v :=
  Finset.sum_nonneg fun j _ => sq_nonneg (v j)

lemma blochNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ blochNorm v :=
  Real.sqrt_nonneg _

lemma blochNorm_sq (v : Fin 3 → ℝ) : blochNorm v ^ 2 = blochNormSq v :=
  Real.sq_sqrt (blochNormSq_nonneg v)

/-- Reconstruct a `2 × 2` matrix from a Bloch vector: `½ (I₂ + v · σ)`. -/
def blochMat (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ∑ j : Fin 3, (v j : ℂ) • pauli j)

lemma blochMat_trace (v : Fin 3 → ℝ) : (blochMat v).trace = 1 := by
  simp only [blochMat, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum,
    pauli_trace, Finset.sum_const_zero, add_zero, smul_eq_mul]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    simp [Matrix.trace]
  rw [h1]
  norm_num

lemma blochMat_isHermitian (v : Fin 3 → ℝ) : (blochMat v).IsHermitian := by
  unfold blochMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, (pauli_isHermitian j).eq, Complex.star_def, Complex.conj_ofReal]

lemma blochVec_blochMat (v : Fin 3 → ℝ) : blochVec (blochMat v) = v := by
  ext k
  unfold blochVec blochMat
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, pauli_trace, zero_add,
    pauli_trace_mul, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro j _ hjk; simp [hjk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma blochMat_blochVec {a : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : a.IsHermitian) (htr : a.trace = 1) :
    blochMat (blochVec a) = a := by
  have h00_im : (a 0 0).im = 0 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) hH.eq
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h11_im : (a 1 1).im = 0 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).im) hH.eq
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h10 : a 1 0 = star (a 0 1) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hH.eq
    simpa [Matrix.conjTranspose_apply] using this.symm
  have htr_re : (a 0 0).re + (a 1 1).re = 1 := by
    have := congrArg Complex.re htr
    simpa [Matrix.trace, Fin.sum_univ_two] using this
  have h0 : blochVec a 0 = 2 * (a 0 1).re := by
    simp [blochVec, pauli, pauliX, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have h1 : blochVec a 1 = -2 * (a 0 1).im := by
    simp [blochVec, pauli, pauliY, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have h2 : blochVec a 2 = (a 0 0).re - (a 1 1).re := by
    simp [blochVec, pauli, pauliZ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
  · apply Complex.ext <;>
    · simp [blochMat, Fin.sum_univ_three, pauli, pauliX, pauliY, pauliZ, h0, h1, h2, h10,
        h00_im, h11_im]
      try linarith

lemma det_blochMat (v : Fin 3 → ℝ) :
    (blochMat v).det = (((1 - blochNormSq v) / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [blochMat, blochNormSq, Fin.sum_univ_three, pauli, pauliX, pauliY, pauliZ,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_fin_one, smul_eq_mul]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma det_qubit_eq_bloch (a : DensityMatrix 2) :
    a.mat.det.re = (1 - blochNormSq (blochVec a.mat)) / 4 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.det.re)
    (blochMat_blochVec a.posSemidef.isHermitian a.trace_one)
  rw [det_blochMat] at h
  simpa using h.symm

lemma blochMat_posSemidef_iff (v : Fin 3 → ℝ) :
    (blochMat v).PosSemidef ↔ blochNormSq v ≤ 1 := by
  have hH := blochMat_isHermitian v
  have htr : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [blochMat_trace] at h
    simpa [Fin.sum_univ_two, Complex.re_sum] using h.symm
  have hdet : hH.eigenvalues 0 * hH.eigenvalues 1 = (1 - blochNormSq v) / 4 := by
    have h := congrArg Complex.re hH.det_eq_prod_eigenvalues
    rw [det_blochMat] at h
    simp [Fin.prod_univ_two] at h
    exact h.symm
  constructor
  · intro hpos
    have h0 : 0 ≤ hH.eigenvalues 0 := hpos.eigenvalues_nonneg 0
    have h1 : 0 ≤ hH.eigenvalues 1 := hpos.eigenvalues_nonneg 1
    have hprod_nonneg : 0 ≤ hH.eigenvalues 0 * hH.eigenvalues 1 := mul_nonneg h0 h1
    linarith
  · intro hv
    rw [hH.posSemidef_iff_eigenvalues_nonneg]
    intro i
    have hprod_nonneg : 0 ≤ hH.eigenvalues 0 * hH.eigenvalues 1 := by linarith
    fin_cases i
    · change 0 ≤ hH.eigenvalues 0
      by_contra hlt
      push Not at hlt
      have h1 : 0 < hH.eigenvalues 1 := by linarith
      nlinarith
    · change 0 ≤ hH.eigenvalues 1
      by_contra hlt
      push Not at hlt
      have h0 : 0 < hH.eigenvalues 0 := by linarith
      nlinarith

/-- Qubit density matrix constructed from a Bloch vector in the closed unit ball. -/
def blochDensity (v : Fin 3 → ℝ) (hv : blochNormSq v ≤ 1) : DensityMatrix 2 where
  mat := blochMat v
  posSemidef := (blochMat_posSemidef_iff v).mpr hv
  trace_one := blochMat_trace v

lemma blochNormSq_le_one (a : DensityMatrix 2) : blochNormSq (blochVec a.mat) ≤ 1 := by
  rw [← blochMat_posSemidef_iff, blochMat_blochVec a.posSemidef.isHermitian a.trace_one]
  exact a.posSemidef

lemma blochNorm_le_one (a : DensityMatrix 2) : blochNorm (blochVec a.mat) ≤ 1 := by
  unfold blochNorm
  calc Real.sqrt (blochNormSq (blochVec a.mat))
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (blochNormSq_le_one a)
    _ = 1 := Real.sqrt_one

lemma vonNeumannEntropy_qubit_eq_binaryEntropy (a : DensityMatrix 2) :
    vonNeumannEntropy a = binaryEntropy ((1 + blochNorm (blochVec a.mat)) / 2) := by
  have hH := a.posSemidef.isHermitian
  have htr : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [a.trace_one] at h
    simpa [Fin.sum_univ_two, Complex.re_sum] using h.symm
  have hdet : hH.eigenvalues 0 * hH.eigenvalues 1 = (1 - blochNormSq (blochVec a.mat)) / 4 := by
    have h := congrArg Complex.re hH.det_eq_prod_eigenvalues
    rw [det_qubit_eq_bloch] at h
    simp [Fin.prod_univ_two] at h
    exact h.symm
  set r := blochNorm (blochVec a.mat)
  have hr_sq : r ^ 2 = blochNormSq (blochVec a.mat) := blochNorm_sq _
  have hdiff_sq : (hH.eigenvalues 0 - hH.eigenvalues 1) ^ 2 = r ^ 2 := by
    nlinarith
  have hcases : hH.eigenvalues 0 - hH.eigenvalues 1 = r ∨
      hH.eigenvalues 0 - hH.eigenvalues 1 = -r := sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq
  unfold vonNeumannEntropy binaryEntropy
  rw [Fin.sum_univ_two]
  rcases hcases with hpos | hneg
  · have e0 : hH.eigenvalues 0 = (1 + r) / 2 := by linarith
    have e1 : hH.eigenvalues 1 = 1 - (1 + r) / 2 := by linarith
    rw [e0, e1]
  · have e0 : hH.eigenvalues 0 = 1 - (1 + r) / 2 := by linarith
    have e1 : hH.eigenvalues 1 = (1 + r) / 2 := by linarith
    rw [e0, e1, add_comm]

/-- Linear part `T_N ∈ ℝ^{3×3}` of a qubit channel's affine Bloch action. -/
def blochLinearMap (N : QuantumChannel 2 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (1 / 2 : ℝ) * (N.applyMat (pauli j) * pauli i).trace.re

/-- Translation vector `t_N ∈ ℝ³` of a qubit channel's affine Bloch action. -/
def blochShift (N : QuantumChannel 2 2) : Fin 3 → ℝ :=
  fun i => (1 / 2 : ℝ) * (N.applyMat 1 * pauli i).trace.re

lemma applyMat_add {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (X Y : Matrix (Fin d₁) (Fin d₁) ℂ) :
    N.applyMat (X + Y) = N.applyMat X + N.applyMat Y := by
  simp [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma applyMat_smul {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (c : ℂ)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) :
    N.applyMat (c • X) = c • N.applyMat X := by
  simp [QuantumChannel.applyMat, Finset.smul_sum]

lemma applyMat_sum {d₁ d₂ : ℕ} {ι : Type*} (s : Finset ι) (N : QuantumChannel d₁ d₂)
    (f : ι → Matrix (Fin d₁) (Fin d₁) ℂ) :
    N.applyMat (∑ i ∈ s, f i) = ∑ i ∈ s, N.applyMat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [QuantumChannel.applyMat]
  | insert a s ha ih => rw [Finset.sum_insert ha, applyMat_add, ih, Finset.sum_insert ha]

lemma blochVec_applyMat (N : QuantumChannel 2 2) (a : DensityMatrix 2) :
    blochVec (N.applyMat a.mat) = blochLinearMap N *ᵥ blochVec a.mat + blochShift N := by
  have ha := (blochMat_blochVec a.posSemidef.isHermitian a.trace_one).symm
  ext i
  conv_lhs => rw [ha]
  simp only [blochVec, blochMat, applyMat_smul, applyMat_add, applyMat_sum,
    Matrix.smul_mul, Matrix.add_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re, Complex.re_sum]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, blochLinearMap, blochShift, Matrix.of_apply]
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold blochVec
  ring

/-- Operator norm (top singular value) `s = ‖T_N‖_op` of the Bloch linear map. -/
def blochOpNorm (N : QuantumChannel 2 2) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin 3 → ℝ, blochNormSq v = 1 ∧ r = blochNorm (blochLinearMap N *ᵥ v) }

lemma blochOpNorm_attained (N : QuantumChannel 2 2) :
    ∃ e : Fin 3 → ℝ, blochNormSq e = 1 ∧ blochNorm (blochLinearMap N *ᵥ e) = blochOpNorm N := by
  let S : Set (Fin 3 → ℝ) := { v | blochNormSq v = 1 }
  have hS_ne : S.Nonempty := ⟨fun j => if j = 0 then 1 else 0, by simp [S, blochNormSq, Fin.sum_univ_three]⟩
  have hS_closed : IsClosed S := by
    have hcont : Continuous blochNormSq := by
      unfold blochNormSq
      fun_prop
    exact isClosed_singleton.preimage hcont
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hsq : (v j) ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
      simpa [S, blochNormSq] using hle.trans_eq hv
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (v j)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hf_cont : Continuous (fun v : Fin 3 → ℝ => blochNorm (blochLinearMap N *ᵥ v)) := by
    unfold blochNorm blochNormSq
    have hlin : ∀ i : Fin 3, Continuous (fun v : Fin 3 → ℝ => (blochLinearMap N *ᵥ v) i) := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    fun_prop
  obtain ⟨e, heS, hemax⟩ := hS_compact.exists_isMaxOn hS_ne hf_cont.continuousOn
  refine ⟨e, heS, ?_⟩
  unfold blochOpNorm
  have hset : { r : ℝ | ∃ v : Fin 3 → ℝ, blochNormSq v = 1 ∧
      r = blochNorm (blochLinearMap N *ᵥ v) } =
      (fun v => blochNorm (blochLinearMap N *ᵥ v)) '' S := by
    ext r; simp [S, eq_comm]
  rw [hset]
  apply le_antisymm
  · exact le_csSup ((hS_compact.image hf_cont).bddAbove) ⟨e, heS, rfl⟩
  · exact csSup_le (hS_ne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hemax hv)

lemma blochOpNorm_nonneg (N : QuantumChannel 2 2) : 0 ≤ blochOpNorm N := by
  obtain ⟨e, _, he⟩ := blochOpNorm_attained N
  rw [← he]
  exact blochNorm_nonneg _

/-! ### Convex Roof, Constrained Holevo, Holevo Capacity, Surplus, and Marginals -/

/-- Convex roof of the output entropy `F_L(a) = inf { ∑ q_k S(L(φ_k)) : ∑ q_k φ_k = a }`. -/
def convexRoof {d₁ d₂ : ℕ} (L : QuantumChannel d₁ d₂) (a : DensityMatrix d₁) : ℝ :=
  sInf { r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m)) (φ : Fin m → DensityMatrix d₁),
    a.mat = ∑ k : Fin m, (P.pmf k : ℂ) • (φ k).mat ∧
    r = ∑ k : Fin m, P.pmf k * matEntropy (L.applyMat (φ k).mat) }

/-- Constrained Holevo function `h_L(a) = S(L(a)) - F_L(a)`. -/
def constrainedHolevo {d₁ d₂ : ℕ} (L : QuantumChannel d₁ d₂) (a : DensityMatrix d₁) : ℝ :=
  matEntropy (L.applyMat a.mat) - convexRoof L a

/-- Holevo information `χ(L; E)` of a finite ensemble `E = {P(x), σ(x)}`. -/
def holevoEnsemble {d₁ d₂ m : ℕ} (L : QuantumChannel d₁ d₂)
    (P : ProbDist (Fin m)) (σ : Fin m → DensityMatrix d₁) : ℝ :=
  let avgMat := ∑ x : Fin m, (P.pmf x : ℂ) • L.applyMat (σ x).mat
  matEntropy avgMat - ∑ x : Fin m, P.pmf x * matEntropy (L.applyMat (σ x).mat)

/-- One-shot Holevo capacity `χ(L) = sup_E χ(L; E)`. -/
def holevoCap {d₁ d₂ : ℕ} (L : QuantumChannel d₁ d₂) : ℝ :=
  sSup { r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m)) (σ : Fin m → DensityMatrix d₁),
    r = holevoEnsemble L P σ }

/-- `n`-copy ensemble Holevo information `χ(N^{⊗ n}; E)`. -/
def holevoEnsembleN {d₁ d₂ m : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (P : ProbDist (Fin m)) (σ : Fin m → DensityMatrix (d₁ ^ n)) : ℝ :=
  let avgMat := ∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply N n (σ x).mat
  matEntropy avgMat - ∑ x : Fin m, P.pmf x * matEntropy (channelPowerApply N n (σ x).mat)

/-- Partial trace density matrix on system `A` (`Tr_B(ρ)`). -/
def marginalA {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) : DensityMatrix dA where
  mat := partialTraceB ρ.mat
  posSemidef := partialTraceB_posSemidef ρ.posSemidef
  trace_one := by rw [partialTraceB_trace, ρ.trace_one]

/-- Partial trace density matrix on system `B` (`Tr_A(ρ)`). -/
def marginalB {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) : DensityMatrix dB where
  mat := partialTraceA ρ.mat
  posSemidef := partialTraceA_posSemidef ρ.posSemidef
  trace_one := by rw [partialTraceA_trace, ρ.trace_one]

/-- Bipartite quantum mutual information `I(A:B)_ω = S(ω_A) + S(ω_B) - S(ω)`. -/
def quantumMutualInfo {dA dB : ℕ} (ω : DensityMatrix (dA * dB)) : ℝ :=
  vonNeumannEntropy (marginalA ω) + vonNeumannEntropy (marginalB ω) - vonNeumannEntropy ω

/-- Additivity surplus `g_{N,M}(ρ) = S((N ⊗ M)(ρ)) - F_N(a) - F_M(b)`. -/
def additivitySurplus {dB dB' : ℕ} (N : QuantumChannel 2 2) (M : QuantumChannel dB dB')
    (ρ : DensityMatrix (2 * dB)) : ℝ :=
  matEntropy (tensorChannelApply N M ρ.mat) -
    convexRoof N (marginalA ρ) - convexRoof M (marginalB ρ)

lemma convexRoof_bddBelow {d₁ d₂ : ℕ} (L : QuantumChannel d₁ d₂) (a : DensityMatrix d₁) :
    BddBelow { r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m)) (φ : Fin m → DensityMatrix d₁),
      a.mat = ∑ k : Fin m, (P.pmf k : ℂ) • (φ k).mat ∧
      r = ∑ k : Fin m, P.pmf k * matEntropy (L.applyMat (φ k).mat) } := by
  refine ⟨0, ?_⟩
  rintro r ⟨m, P, φ, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => mul_nonneg (P.nonneg k)
    (matEntropy_nonneg_of_posSemidef_trace_one (applyMat_posSemidef L (φ k).posSemidef)
      (by rw [applyMat_trace, (φ k).trace_one]))

lemma convexRoof_nonneg {d₁ d₂ : ℕ} (L : QuantumChannel d₁ d₂) (a : DensityMatrix d₁) :
    0 ≤ convexRoof L a := by
  have hne : { r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m)) (φ : Fin m → DensityMatrix d₁),
      a.mat = ∑ k : Fin m, (P.pmf k : ℂ) • (φ k).mat ∧
      r = ∑ k : Fin m, P.pmf k * matEntropy (L.applyMat (φ k).mat) }.Nonempty := by
    refine ⟨matEntropy (L.applyMat a.mat), 1,
      ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, fun _ => a, ?_, ?_⟩ <;> simp
  exact le_csInf hne (by
    rintro r ⟨m, P, φ, _, rfl⟩
    exact Finset.sum_nonneg fun k _ => mul_nonneg (P.nonneg k)
      (matEntropy_nonneg_of_posSemidef_trace_one (applyMat_posSemidef L (φ k).posSemidef)
        (by rw [applyMat_trace, (φ k).trace_one])))

lemma convexRoof_le_decomp {d₁ d₂ m : ℕ} (L : QuantumChannel d₁ d₂) (a : DensityMatrix d₁)
    (P : ProbDist (Fin m)) (φ : Fin m → DensityMatrix d₁)
    (hdecomp : a.mat = ∑ k : Fin m, (P.pmf k : ℂ) • (φ k).mat) :
    convexRoof L a ≤ ∑ k : Fin m, P.pmf k * matEntropy (L.applyMat (φ k).mat) :=
  csInf_le (convexRoof_bddBelow L a) ⟨m, P, φ, hdecomp, rfl⟩

lemma convexRoof_le_entropy {d₁ d₂ : ℕ} (L : QuantumChannel d₁ d₂) (a : DensityMatrix d₁) :
    convexRoof L a ≤ matEntropy (L.applyMat a.mat) := by
  let P1 : ProbDist (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have h := convexRoof_le_decomp L a P1 (fun _ => a) (by simp [P1])
  simpa [P1] using h

lemma constrainedHolevo_nonneg {d₁ d₂ : ℕ} (L : QuantumChannel d₁ d₂) (a : DensityMatrix d₁) :
    0 ≤ constrainedHolevo L a :=
  sub_nonneg.mpr (convexRoof_le_entropy L a)

lemma holevoCap_bddAbove {d₁ d₂ : ℕ} (L : QuantumChannel d₁ d₂) (hd₂ : 0 < d₂) :
    BddAbove { r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m)) (σ : Fin m → DensityMatrix d₁),
      r = holevoEnsemble L P σ } := by
  refine ⟨log2 (d₂ : ℝ), ?_⟩
  rintro r ⟨m, P, σ, rfl⟩
  unfold holevoEnsemble
  have havg_pos : (∑ x : Fin m, (P.pmf x : ℂ) • L.applyMat (σ x).mat).PosSemidef :=
    Finset.sum_induction (fun x => (P.pmf x : ℂ) • L.applyMat (σ x).mat)
      (fun M => M.PosSemidef) (fun _ _ h₁ h₂ => h₁.add h₂)
      Matrix.PosSemidef.zero (fun x _ =>
        (applyMat_posSemidef L (σ x).posSemidef).smul (Complex.zero_le_real.mpr (P.nonneg x)))
  have havg_tr : (∑ x : Fin m, (P.pmf x : ℂ) • L.applyMat (σ x).mat).trace = 1 := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, applyMat_trace, smul_eq_mul, (σ _).trace_one, mul_one,
      ← Complex.ofReal_sum, P.sum_one, Complex.ofReal_one]
  have h1 : matEntropy (∑ x : Fin m, (P.pmf x : ℂ) • L.applyMat (σ x).mat) ≤ log2 (d₂ : ℝ) :=
    matEntropy_le_log2_of_posSemidef_trace_one havg_pos havg_tr hd₂
  have h2 : 0 ≤ ∑ x : Fin m, P.pmf x * matEntropy (L.applyMat (σ x).mat) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x)
      (matEntropy_nonneg_of_posSemidef_trace_one (applyMat_posSemidef L (σ x).posSemidef)
        (by rw [applyMat_trace, (σ x).trace_one]))
  linarith

lemma holevoEnsemble_le_holevoCap {d₁ d₂ m : ℕ} (L : QuantumChannel d₁ d₂) (hd₂ : 0 < d₂)
    (P : ProbDist (Fin m)) (σ : Fin m → DensityMatrix d₁) :
    holevoEnsemble L P σ ≤ holevoCap L :=
  le_csSup (holevoCap_bddAbove L hd₂) ⟨m, P, σ, rfl⟩

lemma constrainedHolevo_le_holevoCap {d₁ d₂ : ℕ} (L : QuantumChannel d₁ d₂) (hd₂ : 0 < d₂)
    (a : DensityMatrix d₁) :
    constrainedHolevo L a ≤ holevoCap L := by
  unfold constrainedHolevo
  have hne : { r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m)) (φ : Fin m → DensityMatrix d₁),
      a.mat = ∑ k : Fin m, (P.pmf k : ℂ) • (φ k).mat ∧
      r = ∑ k : Fin m, P.pmf k * matEntropy (L.applyMat (φ k).mat) }.Nonempty := by
    refine ⟨matEntropy (L.applyMat a.mat), 1,
      ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, fun _ => a, ?_, ?_⟩ <;> simp
  have hle : matEntropy (L.applyMat a.mat) - holevoCap L ≤ convexRoof L a := by
    apply le_csInf hne
    rintro r ⟨m, P, φ, hdecomp, rfl⟩
    have havg : ∑ k : Fin m, (P.pmf k : ℂ) • L.applyMat (φ k).mat = L.applyMat a.mat := by
      rw [hdecomp, applyMat_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [applyMat_smul]
    have hchi : holevoEnsemble L P φ ≤ holevoCap L := holevoEnsemble_le_holevoCap L hd₂ P φ
    unfold holevoEnsemble at hchi
    rw [havg] at hchi
    linarith
  linarith

lemma convexRoof_convex {d₁ d₂ m : ℕ} (L : QuantumChannel d₁ d₂)
    (P : ProbDist (Fin m)) (σ : Fin m → DensityMatrix d₁) (a : DensityMatrix d₁)
    (ha : a.mat = ∑ x : Fin m, (P.pmf x : ℂ) • (σ x).mat) :
    convexRoof L a ≤ ∑ x : Fin m, P.pmf x * convexRoof L (σ x) := by
  by_contra hlt
  push Not at hlt
  set ε := (convexRoof L a - ∑ x : Fin m, P.pmf x * convexRoof L (σ x)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hex : ∀ x : Fin m, ∃ (k : ℕ) (Q : ProbDist (Fin k)) (φ : Fin k → DensityMatrix d₁),
      (σ x).mat = ∑ j : Fin k, (Q.pmf j : ℂ) • (φ j).mat ∧
      ∑ j : Fin k, Q.pmf j * matEntropy (L.applyMat (φ j).mat) < convexRoof L (σ x) + ε := by
    intro x
    have hlt_x : convexRoof L (σ x) < convexRoof L (σ x) + ε := by linarith
    have hne_x : { r : ℝ | ∃ (k : ℕ) (Q : ProbDist (Fin k)) (φ : Fin k → DensityMatrix d₁),
        (σ x).mat = ∑ j : Fin k, (Q.pmf j : ℂ) • (φ j).mat ∧
        r = ∑ j : Fin k, Q.pmf j * matEntropy (L.applyMat (φ j).mat) }.Nonempty := by
      refine ⟨matEntropy (L.applyMat (σ x).mat), 1,
        ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, fun _ => σ x, ?_, ?_⟩ <;> simp
    obtain ⟨r, ⟨k, Q, φ, hd, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne_x hlt_x
    exact ⟨k, Q, φ, hd, hr⟩
  choose ks Qs φs hdecomps hbounds using hex
  let T := Σ x : Fin m, Fin (ks x)
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let Qall : ProbDist (Fin (Fintype.card T)) :=
    { pmf := fun idx => P.pmf (e.symm idx).1 * (Qs (e.symm idx).1).pmf (e.symm idx).2
      nonneg := fun idx => mul_nonneg (P.nonneg _) ((Qs _).nonneg _)
      sum_one := by
        rw [Equiv.sum_comp e.symm (fun t : T => P.pmf t.1 * (Qs t.1).pmf t.2)]
        rw [Fintype.sum_sigma]
        simp_rw [← Finset.mul_sum, (Qs _).sum_one, mul_one, P.sum_one] }
  let φall : Fin (Fintype.card T) → DensityMatrix d₁ := fun idx => φs (e.symm idx).1 (e.symm idx).2
  have hdecomp_all : a.mat = ∑ idx : Fin (Fintype.card T), (Qall.pmf idx : ℂ) • (φall idx).mat := by
    rw [ha]
    rw [Equiv.sum_comp e.symm (fun t : T =>
      ((P.pmf t.1 * (Qs t.1).pmf t.2 : ℝ) : ℂ) • (φs t.1 t.2).mat)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hdecomps x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul, mul_smul]
  have hroof_le := convexRoof_le_decomp L a Qall φall hdecomp_all
  have hsum_eq : ∑ idx : Fin (Fintype.card T), Qall.pmf idx * matEntropy (L.applyMat (φall idx).mat) =
      ∑ x : Fin m, P.pmf x * ∑ j : Fin (ks x), (Qs x).pmf j * matEntropy (L.applyMat (φs x j).mat) := by
    rw [Equiv.sum_comp e.symm (fun t : T =>
      P.pmf t.1 * (Qs t.1).pmf t.2 * matEntropy (L.applyMat (φs t.1 t.2).mat))]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum_eq] at hroof_le
  have hsum_le : ∑ x : Fin m, P.pmf x * ∑ j : Fin (ks x), (Qs x).pmf j * matEntropy (L.applyMat (φs x j).mat) ≤
      ∑ x : Fin m, P.pmf x * (convexRoof L (σ x) + ε) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_of_lt (hbounds x)) (P.nonneg x)
  have hrhs : ∑ x : Fin m, P.pmf x * (convexRoof L (σ x) + ε) =
      (∑ x : Fin m, P.pmf x * convexRoof L (σ x)) + ε := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
  have hlt2 : (∑ x : Fin m, P.pmf x * convexRoof L (σ x)) + ε < convexRoof L a := by
    dsimp only [ε]; linarith
  linarith

/-- Bit-extraction of `n`-qubit basis index `idx : Fin (2 ^ n)` matching `kronPowerMat` ordering
(most-significant bit at index `0`, least-significant bit at index `n - 1`). -/
def bitOfIdx (n : ℕ) (idx : Fin (2 ^ n)) (j : Fin n) : Fin 2 :=
  ⟨(idx.1 / 2 ^ (n - 1 - j.1)) % 2, Nat.mod_lt _ (by omega)⟩

/-- Reconstruct an `n`-qubit basis index from its `n` bits. -/
def idxOfBits : (n : ℕ) → (Fin n → Fin 2) → Fin (2 ^ n)
  | 0, _ => ⟨0, by norm_num⟩
  | n + 1, f =>
    let prev := idxOfBits n (fun i => f i.castSucc)
    ⟨prev.1 * 2 + (f (Fin.last n)).1, by
      have hp := prev.2
      have hf := (f (Fin.last n)).2
      rw [pow_succ]
      omega⟩

lemma bitOfIdx_idxOfBits (n : ℕ) (f : Fin n → Fin 2) (j : Fin n) :
    bitOfIdx n (idxOfBits n f) j = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.lastCases with
    | last =>
      ext
      simp [bitOfIdx, idxOfBits]
      have hf := (f (Fin.last m)).2
      omega
    | cast i =>
      have hi : m - i.1 = (m - 1 - i.1) + 1 := by omega
      have hdiv : ((idxOfBits m (fun k => f k.castSucc)).1 * 2 + (f (Fin.last m)).1) /
          2 ^ (m - i.1) =
          (idxOfBits m (fun k => f k.castSucc)).1 / 2 ^ (m - 1 - i.1) := by
        rw [hi, pow_succ, mul_comm (2 ^ (m - 1 - i.1)) 2, ← Nat.div_div_eq_div_mul]
        have hf := (f (Fin.last m)).2
        have h2 : ((idxOfBits m (fun k => f k.castSucc)).1 * 2 + (f (Fin.last m)).1) / 2 =
            (idxOfBits m (fun k => f k.castSucc)).1 := by omega
        rw [h2]
      ext
      have hih := congrArg Fin.val (ih (fun k => f k.castSucc) i)
      simpa [bitOfIdx, idxOfBits, hdiv] using hih

lemma idxOfBits_bitOfIdx (n : ℕ) (idx : Fin (2 ^ n)) :
    idxOfBits n (bitOfIdx n idx) = idx := by
  induction n with
  | zero =>
    ext
    have := idx.2
    simp [idxOfBits]
  | succ m ih =>
    have hprev : idx.1 / 2 < 2 ^ m := by
      have hlt : idx.1 < 2 ^ m * 2 := by simpa [pow_succ] using idx.2
      omega
    have hbits : (fun k : Fin m => bitOfIdx (m + 1) idx k.castSucc) =
        bitOfIdx m ⟨idx.1 / 2, hprev⟩ := by
      ext k
      have hk : m - k.1 = (m - 1 - k.1) + 1 := by omega
      simp only [bitOfIdx, Fin.val_castSucc, Nat.add_sub_cancel, hk, pow_succ,
        mul_comm (2 ^ (m - 1 - k.1)) 2, ← Nat.div_div_eq_div_mul]
    ext
    simp only [idxOfBits, hbits, ih ⟨idx.1 / 2, hprev⟩]
    have hlast : (bitOfIdx (m + 1) idx (Fin.last m)).1 = idx.1 % 2 := by
      simp [bitOfIdx]
    rw [hlast]
    omega

/-- Equivalence `Fin (2 ^ n) ≃ (Fin n → Fin 2)` matching `kronPowerMat`. -/
def bitEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Fin 2) where
  toFun := bitOfIdx n
  invFun := idxOfBits n
  left_inv := idxOfBits_bitOfIdx n
  right_inv f := funext (bitOfIdx_idxOfBits n f)

/-- Single-site reduced matrix `ρ_j ∈ M₂(ℂ)` obtained by tracing out all sites other than `j`. -/
def singleSiteMarginalMat {n : ℕ} (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (j : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun b₁ b₂ =>
    ∑ x : {f : Fin n → Fin 2 // f j = 0},
      ρ (idxOfBits n (Function.update x.1 j b₁)) (idxOfBits n (Function.update x.1 j b₂))

lemma singleSiteMarginalMat_posSemidef {n : ℕ} {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hρ : ρ.PosSemidef) (j : Fin n) :
    (singleSiteMarginalMat ρ j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext b₁ b₂
    simp only [Matrix.conjTranspose_apply, singleSiteMarginalMat, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := congrArg (fun M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ =>
      M (idxOfBits n (Function.update x.1 j b₁)) (idxOfBits n (Function.update x.1 j b₂)))
      hρ.isHermitian.eq
    simpa [Matrix.conjTranspose_apply] using this
  · have hsum : star v ⬝ᵥ (singleSiteMarginalMat ρ j).mulVec v =
        ∑ x : {f : Fin n → Fin 2 // f j = 0},
          let w : Fin (2 ^ n) → ℂ := fun idx =>
            if ∀ k : Fin n, k ≠ j → bitOfIdx n idx k = x.1 k
            then v (bitOfIdx n idx j) else 0
          star w ⬝ᵥ ρ.mulVec w := by
      have hlhs' : star v ⬝ᵥ (singleSiteMarginalMat ρ j).mulVec v =
          ∑ x : {f : Fin n → Fin 2 // f j = 0},
            ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
              star (v b₁) * (ρ (idxOfBits n (Function.update x.1 j b₁))
                (idxOfBits n (Function.update x.1 j b₂)) * v b₂) := by
        simp only [dotProduct, Matrix.mulVec, singleSiteMarginalMat, Matrix.of_apply, Pi.star_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          arg 2; ext b₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hlhs']
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      let g : Fin 2 → Fin (2 ^ n) := fun b => idxOfBits n (Function.update x.1 j b)
      have hg_inj : Function.Injective g := by
        intro b₁ b₂ h
        have := congrArg (fun idx => bitOfIdx n idx j) h
        simpa [g, bitOfIdx_idxOfBits] using this
      have hterm : ∀ idx : Fin (2 ^ n),
          (if ∀ k : Fin n, k ≠ j → bitOfIdx n idx k = x.1 k then v (bitOfIdx n idx j) else 0) =
          if idx ∈ Finset.univ.image g then v (bitOfIdx n idx j) else 0 := by
        intro idx
        by_cases hcond : ∀ k : Fin n, k ≠ j → bitOfIdx n idx k = x.1 k
        · rw [if_pos hcond, if_pos]
          refine Finset.mem_image.mpr ⟨bitOfIdx n idx j, Finset.mem_univ _, ?_⟩
          have hupd : Function.update x.1 j (bitOfIdx n idx j) = bitOfIdx n idx := by
            ext k
            by_cases hk : k = j
            · subst hk; simp
            · simp [hk, hcond k hk]
          simp [g, hupd, idxOfBits_bitOfIdx]
        · rw [if_neg hcond, if_neg]
          intro hmem
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hmem
          apply hcond
          intro k hk
          simp [g, bitOfIdx_idxOfBits, hk]
      simp_rw [hterm]
      have hsum_restrict : ∀ F : Fin (2 ^ n) → ℂ,
          (∑ idx : Fin (2 ^ n),
            (if idx ∈ Finset.univ.image g then star (v (bitOfIdx n idx j)) else 0) * F idx) =
          ∑ b : Fin 2, star (v b) * F (g b) := by
        intro F
        have h1 : (∑ idx : Fin (2 ^ n),
            (if idx ∈ Finset.univ.image g then star (v (bitOfIdx n idx j)) else 0) * F idx) =
            ∑ idx ∈ Finset.univ.image g, star (v (bitOfIdx n idx j)) * F idx := by
          simp_rw [ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext idx; simp) fun idx _ => rfl
        rw [h1, Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [g, bitOfIdx_idxOfBits]
      have hstar_ite : ∀ idx : Fin (2 ^ n),
          star (if idx ∈ Finset.univ.image g then v (bitOfIdx n idx j) else 0) =
          if idx ∈ Finset.univ.image g then star (v (bitOfIdx n idx j)) else 0 := by
        intro idx; split_ifs <;> simp
      simp_rw [hstar_ite, hsum_restrict]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have hinner : (∑ idx : Fin (2 ^ n),
          ρ (g b₁) idx * (if idx ∈ Finset.univ.image g then v (bitOfIdx n idx j) else 0)) =
          ∑ b₂ : Fin 2, ρ (g b₁) (g b₂) * v b₂ := by
        have h1 : (∑ idx : Fin (2 ^ n),
            ρ (g b₁) idx * (if idx ∈ Finset.univ.image g then v (bitOfIdx n idx j) else 0)) =
            ∑ idx ∈ Finset.univ.image g, ρ (g b₁) idx * v (bitOfIdx n idx j) := by
          simp_rw [mul_ite, mul_zero]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext idx; simp) fun idx _ => rfl
        rw [h1, Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        simp [g, bitOfIdx_idxOfBits]
      rw [hinner, Finset.mul_sum]
    rw [hsum]
    exact Finset.sum_nonneg fun x _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

lemma singleSiteMarginalMat_trace {n : ℕ} (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (j : Fin n) :
    (singleSiteMarginalMat ρ j).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, singleSiteMarginalMat, Matrix.of_apply]
  let e : Fin 2 × {f : Fin n → Fin 2 // f j = 0} ≃ Fin (2 ^ n) :=
    { toFun := fun p => idxOfBits n (Function.update p.2.1 j p.1)
      invFun := fun idx => (bitOfIdx n idx j, ⟨Function.update (bitOfIdx n idx) j 0, by simp⟩)
      left_inv := fun ⟨b, ⟨f, hf⟩⟩ => by
        apply Prod.ext
        · simp [bitOfIdx_idxOfBits]
        · apply Subtype.ext
          funext k
          by_cases hk : k = j
          · subst hk; simp [hf]
          · simp [bitOfIdx_idxOfBits, hk]
      right_inv := fun idx => by
        have hupd : Function.update (Function.update (bitOfIdx n idx) j 0) j (bitOfIdx n idx j) =
            bitOfIdx n idx := by
          funext k
          by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
        simp [hupd, idxOfBits_bitOfIdx] }
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp e (fun idx => ρ idx idx)

/-- Single-site reduced density matrix `ρ_j ∈ D(ℂ²)` of an `n`-qubit state. -/
def singleSiteMarginal {n : ℕ} (ρ : DensityMatrix (2 ^ n)) (j : Fin n) : DensityMatrix 2 where
  mat := singleSiteMarginalMat ρ.mat j
  posSemidef := singleSiteMarginalMat_posSemidef ρ.posSemidef j
  trace_one := by rw [singleSiteMarginalMat_trace, ρ.trace_one]

lemma singleSiteMarginalMat_diag {n : ℕ} (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (j : Fin n)
    (b : Fin 2) :
    singleSiteMarginalMat ρ j b b =
      ∑ idx : Fin (2 ^ n), if bitOfIdx n idx j = b then ρ idx idx else 0 := by
  simp only [singleSiteMarginalMat, Matrix.of_apply]
  rw [← Finset.sum_filter]
  let g : {f : Fin n → Fin 2 // f j = 0} → Fin (2 ^ n) :=
    fun x => idxOfBits n (Function.update x.1 j b)
  have hg_inj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst hk; rw [x.2, y.2]
    · have := congrArg (fun idx => bitOfIdx n idx k) h
      simpa [g, bitOfIdx_idxOfBits, hk] using this
  have himg : Finset.univ.filter (fun idx : Fin (2 ^ n) => bitOfIdx n idx j = b) =
      Finset.univ.image g := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
    constructor
    · intro h
      refine ⟨⟨Function.update (bitOfIdx n idx) j 0, by simp⟩, ?_⟩
      have hupd : Function.update (Function.update (bitOfIdx n idx) j 0) j b = bitOfIdx n idx := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [h]
        · simp [hk]
      rw [hupd, idxOfBits_bitOfIdx]
    · rintro ⟨x, rfl⟩
      simp [bitOfIdx_idxOfBits]
  rw [himg, Finset.sum_image (fun a _ c _ h => hg_inj h)]

end

end InfoTheory.PaperProofs.QubitHolevoStability
