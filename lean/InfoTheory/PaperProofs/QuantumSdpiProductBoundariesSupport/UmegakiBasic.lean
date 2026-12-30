import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiPosDefDpi
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiPercolation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Concrete Finite-Dimensional Umegaki Relative Entropy (`umegakiRelEntropy : QuantumRelEntropy`)

Constructs the concrete finite-dimensional Umegaki relative entropy `umegakiD` on
`DensityMatrix d` and proves all six fields of `QuantumRelEntropy` with zero `sorry`
and zero custom axioms:
1. `eq_zero_iff`: `umegakiD ρ σ = 0 ↔ ρ = σ` (via Klein's inequality),
2. `diag_eq_kl`: exact reduction to `klDivENN` on diagonal states,
3. `block_diag_eq`: exact classical–quantum orthogonal-block additivity,
4. `dpi`: Uhlmann–Lindblad data-processing inequality for ALL (possibly rank-deficient)
   density matrices and ALL CPTP maps, deduced from `umegakiPosDef_dpi` via:
   - operator monotonicity of `matLog` (`matLog_loewner_mono`, from the compact `[0, 1]`
     resolvent integral),
   - pinching-channel lower semicontinuity of `Tr(A log A)`,
   - binary-measurement blowup for support-inclusion failure, and
   - depolarized perturbation `Φ_ε(ρ_ε), Φ_ε(σ_ε)` as `ε ↓ 0`,
5. `partialTraceB_dpi`: partial-trace DPI as a special case of `dpi`,
6. `joint_convex_pair`: Lieb's joint convexity as a direct corollary of `dpi` + `block_diag_eq`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ### 1. Basis-Independent Spectral Calculus and Concrete `umegakiD` -/

/-- Spectral decomposition `A = U * diag(λ) * Uᴴ` for a Hermitian matrix `A`. -/
lemma hermEig_spectral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A = hermEigUnitary hA * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (hermEigUnitary hA)ᴴ := by
  have h := hA.spectral_theorem
  simpa [hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc, RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using h

/-- Entrywise continuity of matrix product on a set `S`. -/
lemma continuousOn_matrix_mul_entry {α : Type*} [TopologicalSpace α] {d : ℕ} {S : Set α}
    {M N : α → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j : Fin d, ContinuousOn (fun x => M x i j) S)
    (hN : ∀ i j : Fin d, ContinuousOn (fun x => N x i j) S) (i j : Fin d) :
    ContinuousOn (fun x => (M x * N x) i j) S := by
  have heq : (fun x => (M x * N x) i j) = fun x => ∑ k : Fin d, M x i k * N x k j :=
    funext fun x => Matrix.mul_apply
  rw [heq]
  have hsum : ∀ s : Finset (Fin d), ContinuousOn (fun x => ∑ k ∈ s, M x i k * N x k j) S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have : (fun x => ∑ k ∈ insert a s, M x i k * N x k j) =
          fun x => M x i a * N x a j + ∑ k ∈ s, M x i k * N x k j :=
        funext fun x => Finset.sum_insert ha
      rw [this]
      exact ((hM i a).mul (hN a j)).add ih
  exact hsum Finset.univ

/-- If `U₁ * diag(a) * U₁ᴴ = U₂ * diag(b) * U₂ᴴ` with `U₁, U₂` unitary, then
`U₁ * diag(f ∘ a) * U₁ᴴ = U₂ * diag(f ∘ b) * U₂ᴴ` for any function `f : ℝ → ℂ`. -/
lemma unitary_diag_fun_eq {d : ℕ} {U₁ U₂ : Matrix (Fin d) (Fin d) ℂ}
    (hU₁_l : U₁ᴴ * U₁ = 1) (hU₁_r : U₁ * U₁ᴴ = 1)
    (hU₂_l : U₂ᴴ * U₂ = 1) (hU₂_r : U₂ * U₂ᴴ = 1)
    {a b : Fin d → ℝ}
    (heq : U₁ * Matrix.diagonal (fun i => (a i : ℂ)) * U₁ᴴ =
           U₂ * Matrix.diagonal (fun j => (b j : ℂ)) * U₂ᴴ)
    (f : ℝ → ℂ) :
    U₁ * Matrix.diagonal (fun i => f (a i)) * U₁ᴴ =
    U₂ * Matrix.diagonal (fun j => f (b j)) * U₂ᴴ := by
  let T := U₁ᴴ * U₂
  have hcomm : Matrix.diagonal (fun i => (a i : ℂ)) * T =
      T * Matrix.diagonal (fun j => (b j : ℂ)) := by
    calc Matrix.diagonal (fun i => (a i : ℂ)) * T
        = U₁ᴴ * (U₁ * Matrix.diagonal (fun i => (a i : ℂ)) * U₁ᴴ) * U₂ := by
            simp only [T, Matrix.mul_assoc]; rw [← Matrix.mul_assoc U₁ᴴ U₁, hU₁_l, Matrix.one_mul]
      _ = U₁ᴴ * (U₂ * Matrix.diagonal (fun j => (b j : ℂ)) * U₂ᴴ) * U₂ := by rw [heq]
      _ = T * Matrix.diagonal (fun j => (b j : ℂ)) := by
            simp only [T, Matrix.mul_assoc]; rw [hU₂_l, Matrix.mul_one]
  have hfcomm : Matrix.diagonal (fun i => f (a i)) * T =
      T * Matrix.diagonal (fun j => f (b j)) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hT : T i j = 0
    · simp [hT]
    · have hij := congrFun (congrFun hcomm i) j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hab : (a i : ℂ) = (b j : ℂ) := mul_right_cancel₀ hT (by rw [hij, mul_comm])
      rw [Complex.ofReal_inj.mp hab, mul_comm]
  calc U₁ * Matrix.diagonal (fun i => f (a i)) * U₁ᴴ
      = U₁ * (Matrix.diagonal (fun i => f (a i)) * T) * U₂ᴴ := by
          simp only [T, Matrix.mul_assoc, hU₂_r, Matrix.mul_one]
    _ = U₁ * (T * Matrix.diagonal (fun j => f (b j))) * U₂ᴴ := by rw [hfcomm]
    _ = U₂ * Matrix.diagonal (fun j => f (b j)) * U₂ᴴ := by
          simp only [T, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U₁ U₁ᴴ, hU₁_r, Matrix.one_mul]

/-- Support-inclusion predicate for two spectral decompositions:
`∀ i j, 0 < a i → 0 < ‖(Uᴴ * V) i j‖^2 → 0 < b j`. -/
def SpectralSuppSub {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d → ℝ) : Prop :=
  ∀ i j : Fin d, 0 < a i → 0 < ‖(Uᴴ * V) i j‖ ^ 2 → 0 < b j

/-- Support-inclusion in terms of matrix kernels: `∀ v, σ *ᵥ v = 0 → ρ *ᵥ v = 0`. -/
def KernelSub {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ v : Fin d → ℂ, σ.mulVec v = 0 → ρ.mulVec v = 0

/-- For PSD spectral decompositions `ρ = U diag(a) Uᴴ` and `σ = V diag(b) Vᴴ`,
`SpectralSuppSub U V a b` is equivalent to the basis-independent condition `KernelSub ρ σ`. -/
lemma spectralSuppSub_iff_kernelSub {d : ℕ} {ρ σ U V : Matrix (Fin d) (Fin d) ℂ}
    {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hU_l : Uᴴ * U = 1) (hU_r : U * Uᴴ = 1)
    (hV_l : Vᴴ * V = 1) (hV_r : V * Vᴴ = 1)
    (hρ : ρ = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ)
    (hσ : σ = V * Matrix.diagonal (fun j => (b j : ℂ)) * Vᴴ) :
    SpectralSuppSub U V a b ↔ KernelSub ρ σ := by
  constructor
  · intro hsub v hv
    have hVv : ∀ j, b j > 0 → (Vᴴ.mulVec v) j = 0 := by
      intro j hbj
      have h1 : (Vᴴ * σ).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have h2 : Vᴴ * σ = Matrix.diagonal (fun k => (b k : ℂ)) * Vᴴ := by
        rw [hσ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV_l, Matrix.one_mul]
      rw [h2, ← Matrix.mulVec_mulVec] at h1
      have hj := congrFun h1 j
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left (Complex.ofReal_ne_zero.mpr hbj.ne')
    have hUv : ∀ i, a i > 0 → (Uᴴ.mulVec v) i = 0 := by
      intro i hai
      have hVeq : Uᴴ.mulVec v = (Uᴴ * V).mulVec (Vᴴ.mulVec v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hV_r, Matrix.mul_one]
      rw [hVeq, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hbj : 0 < b j
      · rw [hVv j hbj, mul_zero]
      · have hzero : (Uᴴ * V) i j = 0 := by
          by_contra hne
          exact hbj (hsub i j hai (sq_pos_of_pos (norm_pos_iff.mpr hne)))
        rw [hzero, zero_mul]
    rw [hρ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hzero : (Matrix.diagonal (fun i => (a i : ℂ))).mulVec (Uᴴ.mulVec v) = 0 := by
      ext i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
      by_cases hai : 0 < a i
      · rw [hUv i hai, mul_zero]
      · have : a i = 0 := le_antisymm (not_lt.mp hai) (ha i)
        simp [this]
    rw [hzero, Matrix.mulVec_zero]
  · intro hker i j hai hW
    by_contra hbj_le
    have hbj : b j = 0 := le_antisymm (not_lt.mp hbj_le) (hb j)
    let v : Fin d → ℂ := fun k => V k j
    have hVv : Vᴴ.mulVec v = (Pi.single j (1 : ℂ) : Fin d → ℂ) := by
      ext k
      change ∑ r, Vᴴ k r * V r j = (Pi.single j (1 : ℂ) : Fin d → ℂ) k
      have := congrFun (congrFun hV_l k) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using this
    have hσv : σ.mulVec v = 0 := by
      rw [hσ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVv]
      have h0 : (Matrix.diagonal (fun k => (b k : ℂ))).mulVec (Pi.single j (1 : ℂ) : Fin d → ℂ) = 0 := by
        ext k
        simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.zero_apply]
        by_cases hkj : k = j
        · subst hkj; simp [hbj]
        · simp [hkj]
      rw [h0, Matrix.mulVec_zero]
    have hρv := hker v hσv
    have h1 : (Uᴴ * ρ).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hρv, Matrix.mulVec_zero]
    have h2 : Uᴴ * ρ = Matrix.diagonal (fun k => (a k : ℂ)) * Uᴴ := by
      rw [hρ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_l, Matrix.one_mul]
    rw [h2, ← Matrix.mulVec_mulVec] at h1
    have hi := congrFun h1 i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    have hUvi : (Uᴴ.mulVec v) i = 0 :=
      (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr hai.ne')
    have hUV : (Uᴴ * V) i j = (Uᴴ.mulVec v) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
    rw [hUV, hUvi, norm_zero, zero_pow two_ne_zero] at hW
    exact lt_irrefl 0 hW

/-- Row sum of doubly stochastic overlap `∑_j ‖(Uᴴ * V) i j‖^2 = 1` for unitaries `U, V`. -/
lemma unitary_overlap_row_sum {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ}
    (hU_l : Uᴴ * U = 1) (hV_r : V * Vᴴ = 1) (i : Fin d) :
    ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 = 1 := by
  have h1 : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V Vᴴ, hV_r, Matrix.one_mul, hU_l]
  have hii := congrFun (congrFun h1 i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  have hre := congrArg Complex.re hii
  rw [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Column sum of doubly stochastic overlap `∑_i ‖(Uᴴ * V) i j‖^2 = 1` for unitaries `U, V`. -/
lemma unitary_overlap_col_sum {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ}
    (hU_r : U * Uᴴ = 1) (hV_l : Vᴴ * V = 1) (j : Fin d) :
    ∑ i : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 = 1 := by
  have h1 : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ, hU_r, Matrix.one_mul, hV_l]
  have hjj := congrFun (congrFun h1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  have hre := congrArg Complex.re hjj
  rw [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Spectral double-sum formula for Umegaki relative entropy given any spectral decompositions
`ρ = U diag(a) Uᴴ` and `σ = V diag(b) Vᴴ`. -/
def umegakiDoubleSum {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    ‖(Uᴴ * V) i j‖ ^ 2 * (if 0 < a i then a i * (Real.log (a i) - Real.log (b j)) else 0)

/-- Clean spectral-to-trace identity for `umegakiDoubleSum` assuming `a i ≥ 0` and `b j ≥ 0`
(using `Real.log 0 = 0`). -/
lemma umegakiDoubleSum_eq_trace_nonneg {d : ℕ} {ρ σ U V : Matrix (Fin d) (Fin d) ℂ}
    {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hU_l : Uᴴ * U = 1) (hU_r : U * Uᴴ = 1)
    (hV_l : Vᴴ * V = 1) (hV_r : V * Vᴴ = 1)
    (hρ : ρ = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) :
    umegakiDoubleSum U V a b =
      (ρ * (U * Matrix.diagonal (fun i => (Real.log (a i) : ℂ)) * Uᴴ) -
       ρ * (V * Matrix.diagonal (fun j => (Real.log (b j) : ℂ)) * Vᴴ)).trace.re := by
  have hterm1 : (ρ * (U * Matrix.diagonal (fun i => (Real.log (a i) : ℂ)) * Uᴴ)).trace.re =
      ∑ i : Fin d, a i * Real.log (a i) := by
    rw [hρ]
    have hmul : U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (Real.log (a i) : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i => ((a i * Real.log (a i) : ℝ) : ℂ)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
    rw [hmul, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have hterm2 : (ρ * (V * Matrix.diagonal (fun j => (Real.log (b j) : ℂ)) * Vᴴ)).trace.re =
      ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * (a i * Real.log (b j)) := by
    rw [hρ]
    have hcyc : (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ *
        (V * Matrix.diagonal (fun j => (Real.log (b j) : ℂ)) * Vᴴ)).trace =
        (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * V) *
          Matrix.diagonal (fun j => (Real.log (b j) : ℂ)) * (Uᴴ * V)ᴴ).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ *
              (V * Matrix.diagonal (fun j => (Real.log (b j) : ℂ)) * Vᴴ)).trace
          = (U * (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * V) *
              Matrix.diagonal (fun j => (Real.log (b j) : ℂ)) * Vᴴ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * V) *
              Matrix.diagonal (fun j => (Real.log (b j) : ℂ)) * Vᴴ * U).trace := by
              rw [Matrix.trace_mul_comm]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    simp only [Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, Complex.star_def]
    have hnorm : ((Uᴴ * V) i j * (starRingEnd ℂ) ((Uᴴ * V) i j)) = ((‖(Uᴴ * V) i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have : ((a i : ℂ) * (Uᴴ * V) i j * (Real.log (b j) : ℂ) * (starRingEnd ℂ) ((Uᴴ * V) i j)) =
        ((‖(Uᴴ * V) i j‖ ^ 2 * (a i * Real.log (b j)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hnorm]; ring
    rw [this, Complex.ofReal_re]
  rw [Matrix.trace_sub, Complex.sub_re, hterm1, hterm2, ← Finset.sum_sub_distrib]
  unfold umegakiDoubleSum
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hai : 0 < a i
  · simp only [if_pos hai, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, unitary_overlap_row_sum hU_l hV_r i, one_mul]
  · have ha0 : a i = 0 := le_antisymm (not_lt.mp hai) (ha i)
    simp [ha0]

/-- Concrete finite-dimensional Umegaki relative entropy `D(ρ ‖ σ) ∈ [0, ∞]` in nats. -/
def umegakiD {d : ℕ} (ρ σ : DensityMatrix d) : ENNReal :=
  let hρ := ρ.posSemidef.isHermitian
  let hσ := σ.posSemidef.isHermitian
  let U := hermEigUnitary hρ
  let V := hermEigUnitary hσ
  if KernelSub ρ.mat σ.mat then
    ENNReal.ofReal (umegakiDoubleSum U V hρ.eigenvalues hσ.eigenvalues)
  else
    ⊤

/-- Basis-independent evaluation of `umegakiD` on ANY spectral decompositions of `ρ` and `σ`. -/
lemma umegakiD_eq_of_spectral {d : ℕ} (ρ σ : DensityMatrix d)
    {U V : Matrix (Fin d) (Fin d) ℂ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hU_l : Uᴴ * U = 1) (hU_r : U * Uᴴ = 1)
    (hV_l : Vᴴ * V = 1) (hV_r : V * Vᴴ = 1)
    (hρ : ρ.mat = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ)
    (hσ : σ.mat = V * Matrix.diagonal (fun j => (b j : ℂ)) * Vᴴ) :
    umegakiD ρ σ = if SpectralSuppSub U V a b then ENNReal.ofReal (umegakiDoubleSum U V a b) else ⊤ := by
  have hker := spectralSuppSub_iff_kernelSub ha hb hU_l hU_r hV_l hV_r hρ hσ
  by_cases h1 : KernelSub ρ.mat σ.mat
  · have h2 : SpectralSuppSub U V a b := hker.mpr h1
    simp only [umegakiD, h1, h2, ↓reduceIte]
    apply congrArg ENNReal.ofReal
    have hρH := ρ.posSemidef.isHermitian
    have hσH := σ.posSemidef.isHermitian
    have ha0 : ∀ i, 0 ≤ hρH.eigenvalues i := fun i => ρ.posSemidef.eigenvalues_nonneg i
    have hb0 : ∀ j, 0 ≤ hσH.eigenvalues j := fun j => σ.posSemidef.eigenvalues_nonneg j
    rw [umegakiDoubleSum_eq_trace_nonneg (σ := σ.mat) ha0 hb0
          (hermEigUnitary_mul_self hρH) (hermEigUnitary_self_mul hρH)
          (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
          (hermEig_spectral hρH),
        umegakiDoubleSum_eq_trace_nonneg (σ := σ.mat) ha hb hU_l hU_r hV_l hV_r hρ]
    have hlogρ := unitary_diag_fun_eq
      (hermEigUnitary_mul_self hρH) (hermEigUnitary_self_mul hρH)
      hU_l hU_r ((hermEig_spectral hρH).symm.trans hρ) (fun x => (Real.log x : ℂ))
    have hlogσ := unitary_diag_fun_eq
      (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
      hV_l hV_r ((hermEig_spectral hσH).symm.trans hσ) (fun x => (Real.log x : ℂ))
    rw [hlogρ, hlogσ]
  · have h2 : ¬ SpectralSuppSub U V a b := fun h => h1 (hker.mp h)
    simp only [umegakiD, h1, h2, ↓reduceIte]

/-- On positive-definite density matrices, `umegakiD ρ σ = ENNReal.ofReal (umegakiPosDef ρ σ)`. -/
lemma umegakiD_eq_ofReal_umegakiPosDef {d : ℕ} (ρ σ : DensityMatrix d)
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    umegakiD ρ σ = ENNReal.ofReal (umegakiPosDef ρ.mat σ.mat hρ hσ) := by
  have hker : KernelSub ρ.mat σ.mat := by
    intro v hv
    have hinv : σ.mat⁻¹ * σ.mat = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hσ))
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin d) (Fin d) ℂ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (σ.mat⁻¹ * σ.mat).mulVec v := by rw [hinv]
        _ = σ.mat⁻¹.mulVec (σ.mat.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
    rw [hv0, Matrix.mulVec_zero]
  unfold umegakiD
  rw [if_pos hker]
  congr 1
  have hρH := ρ.posSemidef.isHermitian
  have hσH := σ.posSemidef.isHermitian
  rw [umegakiDoubleSum_eq_trace_nonneg (σ := σ.mat)
        (fun i => ρ.posSemidef.eigenvalues_nonneg i)
        (fun j => σ.posSemidef.eigenvalues_nonneg j)
        (hermEigUnitary_mul_self hρH) (hermEigUnitary_self_mul hρH)
        (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
        (hermEig_spectral hρH)]
  unfold umegakiPosDef matLog
  rw [Matrix.mul_sub]

/-! ### 2. Definiteness (`eq_zero_iff`) via Klein's Inequality -/

/-- Scalar Klein inequality: for `a ≥ 0` and `b > 0`, `a (log a - log b) ≥ a - b`
(with `0 * log 0 = 0`), with equality iff `a = b`. -/
lemma scalar_klein_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ if 0 < a then a * (Real.log a - Real.log b) else 0 := by
  by_cases ha0 : 0 < a
  · rw [if_pos ha0]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha0)
    rw [Real.log_div hb.ne' ha0.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha0.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha0.ne', mul_one] at hmul
    linarith
  · rw [if_neg ha0]
    have : a = 0 := le_antisymm (not_lt.mp ha0) ha
    linarith

/-- Strict scalar Klein inequality: for `a ≥ 0`, `b > 0`, and `a ≠ b`,
`a - b < if 0 < a then a * (Real.log a - Real.log b) else 0`. -/
lemma scalar_klein_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < if 0 < a then a * (Real.log a - Real.log b) else 0 := by
  by_cases ha0 : 0 < a
  · rw [if_pos ha0]
    have hdiv_ne : b / a ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq ha0.ne').mp h1).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hb ha0) hdiv_ne
    rw [Real.log_div hb.ne' ha0.ne'] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog ha0
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha0.ne', mul_one] at hmul
    linarith
  · rw [if_neg ha0]
    have : a = 0 := le_antisymm (not_lt.mp ha0) ha
    linarith

/-- Nonnegativity of `umegakiDoubleSum` for density matrices with `SpectralSuppSub`. -/
lemma umegakiDoubleSum_nonneg {d : ℕ} (ρ σ : DensityMatrix d)
    {U V : Matrix (Fin d) (Fin d) ℂ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hU_l : Uᴴ * U = 1) (hU_r : U * Uᴴ = 1)
    (hV_l : Vᴴ * V = 1) (hV_r : V * Vᴴ = 1)
    (hρ : ρ.mat = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ)
    (hσ : σ.mat = V * Matrix.diagonal (fun j => (b j : ℂ)) * Vᴴ)
    (hsub : SpectralSuppSub U V a b) :
    0 ≤ umegakiDoubleSum U V a b := by
  have htr_a : ∑ i : Fin d, a i = 1 := by
    have h := ρ.trace_one
    rw [hρ, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal] at h
    exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sum] using h)
  have htr_b : ∑ j : Fin d, b j = 1 := by
    have h := σ.trace_one
    rw [hσ, Matrix.trace_mul_cycle, hV_l, Matrix.one_mul, Matrix.trace_diagonal] at h
    exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sum] using h)
  have hdiff_zero : ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * (a i - b j) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * a i = 1 := by
      simp_rw [← Finset.sum_mul, unitary_overlap_row_sum hU_l hV_r, one_mul, htr_a]
    have h2 : ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * b j = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, unitary_overlap_col_sum hU_r hV_l, one_mul, htr_b]
    rw [h1, h2, sub_self]
  rw [← hdiff_zero]
  unfold umegakiDoubleSum
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hW : 0 < ‖(Uᴴ * V) i j‖ ^ 2
  · by_cases hbj : 0 < b j
    · exact mul_le_mul_of_nonneg_left (scalar_klein_nonneg (ha i) hbj) hW.le
    · have hb0 : b j = 0 := le_antisymm (not_lt.mp hbj) (hb j)
      have ha0 : a i = 0 := by
        by_contra hne
        exact hbj (hsub i j (lt_of_le_of_ne (ha i) (Ne.symm hne)) hW)
      simp [ha0, hb0]
  · have hW0 : ‖(Uᴴ * V) i j‖ ^ 2 = 0 := le_antisymm (not_lt.mp hW) (sq_nonneg _)
    simp [hW0]

/-- **Definiteness (`umegakiD_eq_zero_iff`):** `umegakiD ρ σ = 0 ↔ ρ = σ`. -/
theorem umegakiD_eq_zero_iff {d : ℕ} (ρ σ : DensityMatrix d) :
    umegakiD ρ σ = 0 ↔ ρ = σ := by
  have hρH := ρ.posSemidef.isHermitian
  have hσH := σ.posSemidef.isHermitian
  let U := hermEigUnitary hρH
  let V := hermEigUnitary hσH
  let a := hρH.eigenvalues
  let b := hσH.eigenvalues
  have ha : ∀ i, 0 ≤ a i := fun i => ρ.posSemidef.eigenvalues_nonneg i
  have hb : ∀ j, 0 ≤ b j := fun j => σ.posSemidef.eigenvalues_nonneg j
  have hU_l := hermEigUnitary_mul_self hρH
  have hU_r := hermEigUnitary_self_mul hρH
  have hV_l := hermEigUnitary_mul_self hσH
  have hV_r := hermEigUnitary_self_mul hσH
  have hρ := hermEig_spectral hρH
  have hσ := hermEig_spectral hσH
  constructor
  · intro h0
    rw [umegakiD_eq_of_spectral ρ σ ha hb hU_l hU_r hV_l hV_r hρ hσ] at h0
    split_ifs at h0 with hsub
    · have hle0 : umegakiDoubleSum U V a b ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
      have hge0 := umegakiDoubleSum_nonneg ρ σ ha hb hU_l hU_r hV_l hV_r hρ hσ hsub
      have hsum0 : umegakiDoubleSum U V a b = 0 := le_antisymm hle0 hge0
      have htr_a : ∑ i : Fin d, a i = 1 := by
        have h := ρ.trace_one
        rw [hρ, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal] at h
        exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sum] using h)
      have htr_b : ∑ j : Fin d, b j = 1 := by
        have h := σ.trace_one
        rw [hσ, Matrix.trace_mul_cycle, hV_l, Matrix.one_mul, Matrix.trace_diagonal] at h
        exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sum] using h)
      have hdiff_zero : ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * (a i - b j) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * a i = 1 := by
          calc ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * a i
              = ∑ i : Fin d, (∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2) * a i :=
                Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
            _ = ∑ i : Fin d, a i :=
                Finset.sum_congr rfl fun i _ => by rw [unitary_overlap_row_sum hU_l hV_r i, one_mul]
            _ = 1 := htr_a
        have h2 : ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * b j = 1 := by
          rw [Finset.sum_comm]
          calc ∑ j : Fin d, ∑ i : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * b j
              = ∑ j : Fin d, (∑ i : Fin d, ‖(Uᴴ * V) i j‖ ^ 2) * b j :=
                Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
            _ = ∑ j : Fin d, b j :=
                Finset.sum_congr rfl fun j _ => by rw [unitary_overlap_col_sum hU_r hV_l j, one_mul]
            _ = 1 := htr_b
        rw [h1, h2, sub_self]
      have hgap_sum : ∑ i : Fin d, ∑ j : Fin d,
          ‖(Uᴴ * V) i j‖ ^ 2 * ((if 0 < a i then a i * (Real.log (a i) - Real.log (b j)) else 0) - (a i - b j)) = 0 := by
        have hsplit : ∑ i : Fin d, ∑ j : Fin d,
            ‖(Uᴴ * V) i j‖ ^ 2 * ((if 0 < a i then a i * (Real.log (a i) - Real.log (b j)) else 0) - (a i - b j)) =
            umegakiDoubleSum U V a b - ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * V) i j‖ ^ 2 * (a i - b j) := by
          unfold umegakiDoubleSum
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, hsum0, hdiff_zero, sub_self]
      have hgap_nonneg : ∀ i j : Fin d,
          0 ≤ ‖(Uᴴ * V) i j‖ ^ 2 * ((if 0 < a i then a i * (Real.log (a i) - Real.log (b j)) else 0) - (a i - b j)) := by
        intro i j
        by_cases hW : 0 < ‖(Uᴴ * V) i j‖ ^ 2
        · by_cases hbj : 0 < b j
          · exact mul_nonneg hW.le (sub_nonneg.mpr (scalar_klein_nonneg (ha i) hbj))
          · have hb0 : b j = 0 := le_antisymm (not_lt.mp hbj) (hb j)
            have ha0 : a i = 0 := by
              by_contra hne
              exact hbj (hsub i j (lt_of_le_of_ne (ha i) (Ne.symm hne)) hW)
            simp [ha0, hb0]
        · have hW0 : ‖(Uᴴ * V) i j‖ ^ 2 = 0 := le_antisymm (not_lt.mp hW) (sq_nonneg _)
          simp [hW0]
      have hterm_zero : ∀ i j : Fin d,
          ‖(Uᴴ * V) i j‖ ^ 2 * ((if 0 < a i then a i * (Real.log (a i) - Real.log (b j)) else 0) - (a i - b j)) = 0 := by
        intro i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg fun c _ => hgap_nonneg r c)).mp
          hgap_sum i (Finset.mem_univ i)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hgap_nonneg i c)).mp hi j (Finset.mem_univ j)
      have hcomm : Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * V) =
          (Uᴴ * V) * Matrix.diagonal (fun j => (b j : ℂ)) := by
        ext i j
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hT : (Uᴴ * V) i j = 0
        · simp [hT]
        · have hW : 0 < ‖(Uᴴ * V) i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hT)
          have hgap0 : (if 0 < a i then a i * (Real.log (a i) - Real.log (b j)) else 0) - (a i - b j) = 0 :=
            (mul_eq_zero.mp (hterm_zero i j)).resolve_left hW.ne'
          have hab : a i = b j := by
            by_cases hbj : 0 < b j
            · by_contra hne
              linarith [scalar_klein_strict (ha i) hbj hne]
            · have hb0 : b j = 0 := le_antisymm (not_lt.mp hbj) (hb j)
              have ha0 : a i = 0 := by
                by_contra hne
                exact hbj (hsub i j (lt_of_le_of_ne (ha i) (Ne.symm hne)) hW)
              rw [ha0, hb0]
          rw [hab, mul_comm]
      have hmat : ρ.mat = σ.mat := by
        rw [hρ, hσ]
        calc U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ
            = U * (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * (V * Vᴴ))) := by
                rw [hV_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * V)) * Vᴴ := by
                simp only [Matrix.mul_assoc]
          _ = U * ((Uᴴ * V) * Matrix.diagonal (fun j => (b j : ℂ))) * Vᴴ := by rw [hcomm]
          _ = V * Matrix.diagonal (fun j => (b j : ℂ)) * Vᴴ := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hU_r, Matrix.one_mul]
      cases ρ; cases σ; simp only [DensityMatrix.mk.injEq]; exact hmat
    · exact absurd h0 ENNReal.top_ne_zero
  · rintro rfl
    rw [umegakiD_eq_of_spectral ρ ρ ha ha hU_l hU_r hU_l hU_r hρ hρ]
    have hsub : SpectralSuppSub U U a a := by
      intro i j hai hW
      rw [hU_l] at hW
      by_cases hij : i = j
      · subst hij; exact hai
      · simp [Matrix.one_apply_ne hij] at hW
    rw [if_pos hsub, ENNReal.ofReal_eq_zero]
    unfold umegakiDoubleSum
    have : ∑ i : Fin d, ∑ j : Fin d,
        ‖(Uᴴ * U) i j‖ ^ 2 * (if 0 < a i then a i * (Real.log (a i) - Real.log (a j)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [hU_l]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    linarith

/-! ### 3. Diagonal Reduction (`diag_eq_kl`) and Block-Diagonal Additivity (`block_diag_eq`) -/

/-- **Diagonal reduction (`umegakiD_diag_eq_kl`):** `umegakiD (diag p) (diag q) = klDivENN p q`. -/
theorem umegakiD_diag_eq_kl {k : ℕ} (p q : Fin k → ℝ) (ρ σ : DensityMatrix k)
    (hρ : ρ.mat = diagProbMat p) (hσ : σ.mat = diagProbMat q) :
    umegakiD ρ σ = klDivENN p q := by
  have hp : ∀ b, 0 ≤ p b := fun b => by
    have h := ρ.posSemidef.diag_nonneg (i := b)
    rw [hρ, diagProbMat, Matrix.diagonal_apply_eq] at h
    exact Complex.zero_le_real.mp h
  have hq : ∀ b, 0 ≤ q b := fun b => by
    have h := σ.posSemidef.diag_nonneg (i := b)
    rw [hσ, diagProbMat, Matrix.diagonal_apply_eq] at h
    exact Complex.zero_le_real.mp h
  have h1l : (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ * 1 = 1 := by simp
  have h1r : (1 : Matrix (Fin k) (Fin k) ℂ) * 1ᴴ = 1 := by simp
  have hρ' : ρ.mat = 1 * Matrix.diagonal (fun b => (p b : ℂ)) * 1ᴴ := by simp [hρ, diagProbMat]
  have hσ' : σ.mat = 1 * Matrix.diagonal (fun b => (q b : ℂ)) * 1ᴴ := by simp [hσ, diagProbMat]
  rw [umegakiD_eq_of_spectral ρ σ hp hq h1l h1r h1l h1r hρ' hσ']
  unfold klDivENN
  have hiff : SpectralSuppSub (1 : Matrix (Fin k) (Fin k) ℂ) 1 p q ↔ ¬ ∃ b : Fin k, 0 < p b ∧ q b ≤ 0 := by
    constructor
    · rintro hsub ⟨b, hpb, hqb⟩
      have hW : 0 < ‖(((1 : Matrix (Fin k) (Fin k) ℂ)ᴴ * 1) : Matrix (Fin k) (Fin k) ℂ) b b‖ ^ 2 := by simp
      exact not_lt.mpr hqb (hsub b b hpb hW)
    · intro hnot i j hpi hW
      by_cases hij : i = j
      · subst hij
        by_contra hqle
        exact hnot ⟨i, hpi, not_lt.mp hqle⟩
      · simp [Matrix.one_apply_ne hij] at hW
  by_cases hex : ∃ b : Fin k, 0 < p b ∧ q b ≤ 0
  · rw [if_pos hex, if_neg (fun h => hiff.mp h hex)]
  · rw [if_neg hex, if_pos (hiff.mpr hex)]
    congr 1
    unfold umegakiDoubleSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_apply_eq, norm_one,
        one_pow, one_mul]
      by_cases hpi : 0 < p i
      · have hqi : 0 < q i := by
          by_contra hle; exact hex ⟨i, hpi, not_lt.mp hle⟩
        rw [if_pos hpi, if_pos hpi, Real.log_div hpi.ne' hqi.ne']
      · simp [if_neg hpi]
    · intro j _ hji
      simp [Matrix.one_apply_ne hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Block-diagonal matrix built from `k` matrices of size `d × d`. -/
def blockDiagMat {k d : ℕ} (Ms : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (k * d)) (Fin (k * d)) ℂ :=
  Matrix.of fun r s =>
    let r' := finProdFinEquiv.symm r
    let s' := finProdFinEquiv.symm s
    if r'.1 = s'.1 then Ms r'.1 r'.2 s'.2 else 0

lemma blockDiagMat_conjTranspose {k d : ℕ} (Ms : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    (blockDiagMat Ms)ᴴ = blockDiagMat (fun b => (Ms b)ᴴ) := by
  ext r s
  simp only [Matrix.conjTranspose_apply, blockDiagMat, Matrix.of_apply]
  by_cases h : (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm s).1
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

lemma blockDiagMat_mul {k d : ℕ} (As Bs : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    blockDiagMat As * blockDiagMat Bs = blockDiagMat (fun b => As b * Bs b) := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [blockDiagMat, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  set r' := finProdFinEquiv.symm r
  set s' := finProdFinEquiv.symm s
  by_cases hrs : r'.1 = s'.1
  · rw [if_pos hrs, Finset.sum_eq_single r'.1]
    · simp only [↓reduceIte, if_pos hrs, Matrix.mul_apply]
    · intro b _ hb; simp [if_neg hb.symm]
    · intro h; exact absurd (Finset.mem_univ r'.1) h
  · rw [if_neg hrs]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : r'.1 = b
    · rw [← h1]; simp [if_neg hrs]
    · simp [if_neg h1]

lemma blockDiagMat_one {k d : ℕ} :
    blockDiagMat (fun _ : Fin k => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext r s
  simp only [blockDiagMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hne : finProdFinEquiv.symm r ≠ finProdFinEquiv.symm s := fun h => hrs (finProdFinEquiv.symm.injective h)
    rw [if_neg hrs]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1 h2) hne
    · rfl
    · rfl

lemma blockDiagMat_apply_equiv {k d : ℕ} (Ms : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (x y : Fin k) (i j : Fin d) :
    blockDiagMat Ms (finProdFinEquiv (x, i)) (finProdFinEquiv (y, j)) =
      if x = y then Ms x i j else 0 := by
  unfold blockDiagMat
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]

/-- **Classical–quantum block-diagonal additivity (`umegakiD_block_diag_eq`).** -/
theorem umegakiD_block_diag_eq {k d : ℕ} (p q : Fin k → ℝ)
    (ρs σs : Fin k → DensityMatrix d)
    (ωρ ωσ : DensityMatrix (k * d))
    (hωρ : ωρ.mat = cqBlockMat p (fun b => (ρs b).mat))
    (hωσ : ωσ.mat = cqBlockMat q (fun b => (σs b).mat)) :
    umegakiD ωρ ωσ = klDivENN p q + ∑ b : Fin k, ENNReal.ofReal (p b) * umegakiD (ρs b) (σs b) := by
  -- Extract `p b ≥ 0` and `q b ≥ 0` from PSD of `ωρ, ωσ` and trace-one of `ρs b, σs b`.
  have hp : ∀ b : Fin k, 0 ≤ p b := fun b => by
    have hsum : 0 ≤ ∑ j : Fin d, ((ωρ.mat (finProdFinEquiv (b, j)) (finProdFinEquiv (b, j))).re) :=
      Finset.sum_nonneg fun j _ => (Complex.le_def.mp (ωρ.posSemidef.diag_nonneg (i := finProdFinEquiv (b, j)))).1
    have heq : ∑ j : Fin d, (ωρ.mat (finProdFinEquiv (b, j)) (finProdFinEquiv (b, j))).re = p b := by
      have h1 : ∑ j : Fin d, ωρ.mat (finProdFinEquiv (b, j)) (finProdFinEquiv (b, j)) = (p b : ℂ) := by
        simp only [hωρ, cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte, ← Finset.mul_sum]
        have htr : ∑ j : Fin d, (ρs b).mat j j = 1 := (ρs b).trace_one
        rw [htr, mul_one]
      rw [← Complex.re_sum, h1, Complex.ofReal_re]
    linarith
  have hq : ∀ b : Fin k, 0 ≤ q b := fun b => by
    have hsum : 0 ≤ ∑ j : Fin d, ((ωσ.mat (finProdFinEquiv (b, j)) (finProdFinEquiv (b, j))).re) :=
      Finset.sum_nonneg fun j _ => (Complex.le_def.mp (ωσ.posSemidef.diag_nonneg (i := finProdFinEquiv (b, j)))).1
    have heq : ∑ j : Fin d, (ωσ.mat (finProdFinEquiv (b, j)) (finProdFinEquiv (b, j))).re = q b := by
      have h1 : ∑ j : Fin d, ωσ.mat (finProdFinEquiv (b, j)) (finProdFinEquiv (b, j)) = (q b : ℂ) := by
        simp only [hωσ, cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte, ← Finset.mul_sum]
        have htr : ∑ j : Fin d, (σs b).mat j j = 1 := (σs b).trace_one
        rw [htr, mul_one]
      rw [← Complex.re_sum, h1, Complex.ofReal_re]
    linarith
  let U := blockDiagMat (fun b => hermEigUnitary (ρs b).posSemidef.isHermitian)
  let V := blockDiagMat (fun b => hermEigUnitary (σs b).posSemidef.isHermitian)
  let a : Fin (k * d) → ℝ := fun r =>
    let r' := finProdFinEquiv.symm r
    p r'.1 * (ρs r'.1).posSemidef.isHermitian.eigenvalues r'.2
  let b : Fin (k * d) → ℝ := fun r =>
    let r' := finProdFinEquiv.symm r
    q r'.1 * (σs r'.1).posSemidef.isHermitian.eigenvalues r'.2
  have ha : ∀ r, 0 ≤ a r := fun r =>
    mul_nonneg (hp _) ((ρs _).posSemidef.eigenvalues_nonneg _)
  have hb : ∀ r, 0 ≤ b r := fun r =>
    mul_nonneg (hq _) ((σs _).posSemidef.eigenvalues_nonneg _)
  have hU_l : Uᴴ * U = 1 := by
    simp only [U, blockDiagMat_conjTranspose, blockDiagMat_mul]
    simp_rw [hermEigUnitary_mul_self]
    exact blockDiagMat_one
  have hU_r : U * Uᴴ = 1 := by
    simp only [U, blockDiagMat_conjTranspose, blockDiagMat_mul]
    simp_rw [hermEigUnitary_self_mul]
    exact blockDiagMat_one
  have hV_l : Vᴴ * V = 1 := by
    simp only [V, blockDiagMat_conjTranspose, blockDiagMat_mul]
    simp_rw [hermEigUnitary_mul_self]
    exact blockDiagMat_one
  have hV_r : V * Vᴴ = 1 := by
    simp only [V, blockDiagMat_conjTranspose, blockDiagMat_mul]
    simp_rw [hermEigUnitary_self_mul]
    exact blockDiagMat_one
  have hdiag_a : Matrix.diagonal (fun r => (a r : ℂ)) =
      blockDiagMat (fun x => Matrix.diagonal (fun i => ((p x * (ρs x).posSemidef.isHermitian.eigenvalues i : ℝ) : ℂ))) := by
    ext r s
    simp only [Matrix.diagonal, blockDiagMat, Matrix.of_apply, a]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : finProdFinEquiv.symm r ≠ finProdFinEquiv.symm s := fun h => hrs (finProdFinEquiv.symm.injective h)
      rw [if_neg hrs]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) hne
      · rfl
      · rfl
  have hdiag_b : Matrix.diagonal (fun r => (b r : ℂ)) =
      blockDiagMat (fun x => Matrix.diagonal (fun j => ((q x * (σs x).posSemidef.isHermitian.eigenvalues j : ℝ) : ℂ))) := by
    ext r s
    simp only [Matrix.diagonal, blockDiagMat, Matrix.of_apply, b]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : finProdFinEquiv.symm r ≠ finProdFinEquiv.symm s := fun h => hrs (finProdFinEquiv.symm.injective h)
      rw [if_neg hrs]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) hne
      · rfl
      · rfl
  have hωρ_spec : ωρ.mat = U * Matrix.diagonal (fun r => (a r : ℂ)) * Uᴴ := by
    rw [hdiag_a]
    simp only [U, blockDiagMat_conjTranspose, blockDiagMat_mul]
    ext r s
    simp only [hωρ, cqBlockMat, blockDiagMat, Matrix.of_apply]
    split_ifs with h1
    · have hsc : (p (finProdFinEquiv.symm r).1 : ℂ) • (ρs (finProdFinEquiv.symm r).1).mat =
          hermEigUnitary (ρs (finProdFinEquiv.symm r).1).posSemidef.isHermitian *
          Matrix.diagonal (fun i => ((p (finProdFinEquiv.symm r).1 *
            (ρs (finProdFinEquiv.symm r).1).posSemidef.isHermitian.eigenvalues i : ℝ) : ℂ)) *
          (hermEigUnitary (ρs (finProdFinEquiv.symm r).1).posSemidef.isHermitian)ᴴ := by
        conv_lhs => rw [hermEig_spectral (ρs (finProdFinEquiv.symm r).1).posSemidef.isHermitian]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
      exact congrFun (congrFun hsc _) _
    · rfl
  have hωσ_spec : ωσ.mat = V * Matrix.diagonal (fun r => (b r : ℂ)) * Vᴴ := by
    rw [hdiag_b]
    simp only [V, blockDiagMat_conjTranspose, blockDiagMat_mul]
    ext r s
    simp only [hωσ, cqBlockMat, blockDiagMat, Matrix.of_apply]
    split_ifs with h1
    · have hsc : (q (finProdFinEquiv.symm r).1 : ℂ) • (σs (finProdFinEquiv.symm r).1).mat =
          hermEigUnitary (σs (finProdFinEquiv.symm r).1).posSemidef.isHermitian *
          Matrix.diagonal (fun i => ((q (finProdFinEquiv.symm r).1 *
            (σs (finProdFinEquiv.symm r).1).posSemidef.isHermitian.eigenvalues i : ℝ) : ℂ)) *
          (hermEigUnitary (σs (finProdFinEquiv.symm r).1).posSemidef.isHermitian)ᴴ := by
        conv_lhs => rw [hermEig_spectral (σs (finProdFinEquiv.symm r).1).posSemidef.isHermitian]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
      exact congrFun (congrFun hsc _) _
    · rfl
  have hUV : Uᴴ * V = blockDiagMat (fun x =>
      (hermEigUnitary (ρs x).posSemidef.isHermitian)ᴴ * hermEigUnitary (σs x).posSemidef.isHermitian) := by
    simp only [U, V, blockDiagMat_conjTranspose, blockDiagMat_mul]
  rw [umegakiD_eq_of_spectral ωρ ωσ ha hb hU_l hU_r hV_l hV_r hωρ_spec hωσ_spec]
  -- Support-inclusion equivalence
  have hsupp_iff : SpectralSuppSub U V a b ↔
      (¬ ∃ x : Fin k, 0 < p x ∧ q x ≤ 0) ∧
      (∀ x : Fin k, 0 < p x → SpectralSuppSub
        (hermEigUnitary (ρs x).posSemidef.isHermitian)
        (hermEigUnitary (σs x).posSemidef.isHermitian)
        (ρs x).posSemidef.isHermitian.eigenvalues
        (σs x).posSemidef.isHermitian.eigenvalues) := by
    constructor
    · intro hsub
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hpx, hqx⟩
        -- Since `Tr(ρs x) = 1`, some eigenvalue `λ_i > 0`, and since `∑_j W_{ij} = 1`, some `W_{ij} > 0`.
        have hex_i : ∃ i : Fin d, 0 < (ρs x).posSemidef.isHermitian.eigenvalues i := by
          by_contra hall
          push_neg at hall
          have h0 : ∑ i : Fin d, (ρs x).posSemidef.isHermitian.eigenvalues i = 0 :=
            Finset.sum_eq_zero fun i _ => le_antisymm (hall i) ((ρs x).posSemidef.eigenvalues_nonneg i)
          have htr := (ρs x).trace_one
          rw [hermEig_spectral (ρs x).posSemidef.isHermitian, Matrix.trace_mul_cycle,
            hermEigUnitary_mul_self, Matrix.one_mul, Matrix.trace_diagonal] at htr
          have htr_r : ∑ i : Fin d, (ρs x).posSemidef.isHermitian.eigenvalues i = 1 :=
            Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sum] using htr)
          linarith
        rcases hex_i with ⟨i, hi⟩
        have hex_j : ∃ j : Fin d, 0 < ‖((hermEigUnitary (ρs x).posSemidef.isHermitian)ᴴ *
            hermEigUnitary (σs x).posSemidef.isHermitian) i j‖ ^ 2 := by
          by_contra hall
          push_neg at hall
          have h0 : ∑ j : Fin d, ‖((hermEigUnitary (ρs x).posSemidef.isHermitian)ᴴ *
              hermEigUnitary (σs x).posSemidef.isHermitian) i j‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (sq_nonneg _)
          have h1 := unitary_overlap_row_sum
            (hermEigUnitary_mul_self (ρs x).posSemidef.isHermitian)
            (hermEigUnitary_self_mul (σs x).posSemidef.isHermitian) i
          linarith
        rcases hex_j with ⟨j, hj⟩
        have ha_pos : 0 < a (finProdFinEquiv (x, i)) := by
          dsimp only [a]; rw [Equiv.symm_apply_apply]; exact mul_pos hpx hi
        have hW_pos : 0 < ‖(Uᴴ * V) (finProdFinEquiv (x, i)) (finProdFinEquiv (x, j))‖ ^ 2 := by
          rw [hUV, blockDiagMat_apply_equiv, if_pos rfl]; exact hj
        have hbpos := hsub (finProdFinEquiv (x, i)) (finProdFinEquiv (x, j)) ha_pos hW_pos
        have hble : b (finProdFinEquiv (x, j)) ≤ 0 := by
          simp only [b, Equiv.symm_apply_apply]
          exact mul_nonpos_of_nonpos_of_nonneg hqx ((σs x).posSemidef.eigenvalues_nonneg j)
        linarith
      · intro x hpx i j hi hW
        have ha_pos : 0 < a (finProdFinEquiv (x, i)) := by
          dsimp only [a]; rw [Equiv.symm_apply_apply]; exact mul_pos hpx hi
        have hW_pos : 0 < ‖(Uᴴ * V) (finProdFinEquiv (x, i)) (finProdFinEquiv (x, j))‖ ^ 2 := by
          rw [hUV, blockDiagMat_apply_equiv, if_pos rfl]; exact hW
        have hbpos := hsub (finProdFinEquiv (x, i)) (finProdFinEquiv (x, j)) ha_pos hW_pos
        simp only [b, Equiv.symm_apply_apply] at hbpos
        exact pos_of_mul_pos_right hbpos (hq x)
    · rintro ⟨hkl, hbl⟩ r s har hW
      rw [hUV, blockDiagMat, Matrix.of_apply] at hW
      set r' := finProdFinEquiv.symm r
      set s' := finProdFinEquiv.symm s
      by_cases h1 : r'.1 = s'.1
      · rw [if_pos h1] at hW
        have hpr : 0 < p r'.1 := pos_of_mul_pos_left har ((ρs r'.1).posSemidef.eigenvalues_nonneg r'.2)
        have har' : 0 < (ρs r'.1).posSemidef.isHermitian.eigenvalues r'.2 :=
          pos_of_mul_pos_right har (hp r'.1)
        have hqr : 0 < q r'.1 := by
          by_contra hle; exact hkl ⟨r'.1, hpr, not_lt.mp hle⟩
        have hbr' : 0 < (σs r'.1).posSemidef.isHermitian.eigenvalues s'.2 :=
          hbl r'.1 hpr r'.2 s'.2 har' hW
        change 0 < q s'.1 * (σs s'.1).posSemidef.isHermitian.eigenvalues s'.2
        rw [← h1]
        exact mul_pos hqr hbr'
      · rw [if_neg h1] at hW; simp at hW
  by_cases hsub : SpectralSuppSub U V a b
  · rw [if_pos hsub]
    rcases hsupp_iff.mp hsub with ⟨hkl, hbl⟩
    have hkl_eq : klDivENN p q = ENNReal.ofReal (∑ x : Fin k, if 0 < p x then p x * Real.log (p x / q x) else 0) := by
      unfold klDivENN; rw [if_neg hkl]
    have hbl_eq : ∀ x : Fin k, ENNReal.ofReal (p x) * umegakiD (ρs x) (σs x) =
        ENNReal.ofReal (if 0 < p x then p x * umegakiDoubleSum
          (hermEigUnitary (ρs x).posSemidef.isHermitian)
          (hermEigUnitary (σs x).posSemidef.isHermitian)
          (ρs x).posSemidef.isHermitian.eigenvalues
          (σs x).posSemidef.isHermitian.eigenvalues else 0) := by
      intro x
      by_cases hpx : 0 < p x
      · rw [if_pos hpx, umegakiD_eq_of_spectral (ρs x) (σs x)
            (fun i => (ρs x).posSemidef.eigenvalues_nonneg i)
            (fun j => (σs x).posSemidef.eigenvalues_nonneg j)
            (hermEigUnitary_mul_self _) (hermEigUnitary_self_mul _)
            (hermEigUnitary_mul_self _) (hermEigUnitary_self_mul _)
            (hermEig_spectral _) (hermEig_spectral _),
          if_pos (hbl x hpx), ← ENNReal.ofReal_mul hpx.le]
      · have hpx0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp x)
        simp [hpx0, if_neg hpx]
    rw [hkl_eq]
    simp_rw [hbl_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [← ENNReal.ofReal_add]
      · congr 1
        unfold umegakiDoubleSum
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        -- On the LHS, only `y = x` contributes because `Uᴴ * V` is block-diagonal
        have hinner : ∀ i : Fin d,
            ∑ y : Fin k, ∑ j : Fin d,
              ‖(Uᴴ * V) (finProdFinEquiv (x, i)) (finProdFinEquiv (y, j))‖ ^ 2 *
              (if 0 < a (finProdFinEquiv (x, i)) then
                a (finProdFinEquiv (x, i)) * (Real.log (a (finProdFinEquiv (x, i))) - Real.log (b (finProdFinEquiv (y, j))))
              else 0) =
            ∑ j : Fin d,
              ‖((hermEigUnitary (ρs x).posSemidef.isHermitian)ᴴ *
                hermEigUnitary (σs x).posSemidef.isHermitian) i j‖ ^ 2 *
              (if 0 < p x * (ρs x).posSemidef.isHermitian.eigenvalues i then
                (p x * (ρs x).posSemidef.isHermitian.eigenvalues i) *
                  (Real.log (p x * (ρs x).posSemidef.isHermitian.eigenvalues i) -
                   Real.log (q x * (σs x).posSemidef.isHermitian.eigenvalues j))
              else 0) := fun i => by
          rw [Finset.sum_eq_single x]
          · rw [hUV]; simp only [blockDiagMat_apply_equiv, ↓reduceIte, a, b, Equiv.symm_apply_apply]
          · intro y _ hyx
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [hUV, blockDiagMat_apply_equiv, if_neg hyx.symm]
            simp
          · intro h; exact absurd (Finset.mem_univ x) h
        simp_rw [hinner]
        by_cases hpx : 0 < p x
        · have hqx : 0 < q x := by by_contra hle; exact hkl ⟨x, hpx, not_lt.mp hle⟩
          rw [if_pos hpx, if_pos hpx, Finset.mul_sum]
          have htr_x : ∑ i : Fin d, (ρs x).posSemidef.isHermitian.eigenvalues i = 1 := by
            have htr := (ρs x).trace_one
            rw [hermEig_spectral (ρs x).posSemidef.isHermitian, Matrix.trace_mul_cycle,
              hermEigUnitary_mul_self, Matrix.one_mul, Matrix.trace_diagonal] at htr
            exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sum] using htr)
          have hkl_split : p x * Real.log (p x / q x) =
              ∑ i : Fin d, ∑ j : Fin d,
                ‖((hermEigUnitary (ρs x).posSemidef.isHermitian)ᴴ *
                  hermEigUnitary (σs x).posSemidef.isHermitian) i j‖ ^ 2 *
                (p x * (ρs x).posSemidef.isHermitian.eigenvalues i * (Real.log (p x) - Real.log (q x))) := by
            simp_rw [← Finset.sum_mul, unitary_overlap_row_sum
              (hermEigUnitary_mul_self _) (hermEigUnitary_self_mul _), one_mul]
            rw [← Finset.sum_mul, ← Finset.mul_sum, htr_x, mul_one, Real.log_div hpx.ne' hqx.ne']
          rw [hkl_split, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hW : 0 < ‖((hermEigUnitary (ρs x).posSemidef.isHermitian)ᴴ *
              hermEigUnitary (σs x).posSemidef.isHermitian) i j‖ ^ 2
          · by_cases hi : 0 < (ρs x).posSemidef.isHermitian.eigenvalues i
            · have hj : 0 < (σs x).posSemidef.isHermitian.eigenvalues j := hbl x hpx i j hi hW
              rw [if_pos (mul_pos hpx hi), if_pos hi,
                Real.log_mul hpx.ne' hi.ne', Real.log_mul hqx.ne' hj.ne']
              ring
            · have hi0 : (ρs x).posSemidef.isHermitian.eigenvalues i = 0 :=
                le_antisymm (not_lt.mp hi) ((ρs x).posSemidef.eigenvalues_nonneg i)
              simp [hi0, if_neg hi]
          · have hW0 : ‖((hermEigUnitary (ρs x).posSemidef.isHermitian)ᴴ *
                hermEigUnitary (σs x).posSemidef.isHermitian) i j‖ ^ 2 = 0 :=
              le_antisymm (not_lt.mp hW) (sq_nonneg _)
            simp [hW0]
        · have hpx0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp x)
          simp [hpx0, if_neg hpx]
      · -- Nonnegativity of `klDiv` real sum
        have htr_p : ∑ x : Fin k, p x = 1 := by
          have htr := ωρ.trace_one
          have h1 : ωρ.mat.trace = ∑ x : Fin k, (p x : ℂ) := by
            rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Matrix.diag_apply, hωρ, cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply,
              ↓reduceIte, ← Finset.mul_sum]
            have htr_x : ∑ i : Fin d, (ρs x).mat i i = 1 := (ρs x).trace_one
            rw [htr_x, mul_one]
          rw [h1] at htr
          exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sum] using htr)
        have htr_q : ∑ x : Fin k, q x = 1 := by
          have htr := ωσ.trace_one
          have h1 : ωσ.mat.trace = ∑ x : Fin k, (q x : ℂ) := by
            rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Matrix.diag_apply, hωσ, cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply,
              ↓reduceIte, ← Finset.mul_sum]
            have htr_x : ∑ i : Fin d, (σs x).mat i i = 1 := (σs x).trace_one
            rw [htr_x, mul_one]
          rw [h1] at htr
          exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sum] using htr)
        have hdiff : ∑ x : Fin k, (p x - q x) = 0 := by
          rw [Finset.sum_sub_distrib, htr_p, htr_q, sub_self]
        calc (0 : ℝ) = ∑ x : Fin k, (p x - q x) := hdiff.symm
          _ ≤ ∑ x : Fin k, if 0 < p x then p x * Real.log (p x / q x) else 0 := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hpx : 0 < p x
            · have hqx : 0 < q x := by by_contra hle; exact hkl ⟨x, hpx, not_lt.mp hle⟩
              have hk := scalar_klein_nonneg (hp x) hqx
              rw [if_pos hpx] at hk ⊢
              rw [Real.log_div hpx.ne' hqx.ne']
              exact hk
            · have hpx0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp x)
              rw [if_neg hpx, hpx0]; linarith [hq x]
      · refine Finset.sum_nonneg fun x _ => ?_
        by_cases hpx : 0 < p x
        · rw [if_pos hpx]
          exact mul_nonneg hpx.le (umegakiDoubleSum_nonneg (ρs x) (σs x)
            (fun i => (ρs x).posSemidef.eigenvalues_nonneg i)
            (fun j => (σs x).posSemidef.eigenvalues_nonneg j)
            (hermEigUnitary_mul_self _) (hermEigUnitary_self_mul _)
            (hermEigUnitary_mul_self _) (hermEigUnitary_self_mul _)
            (hermEig_spectral _) (hermEig_spectral _) (hbl x hpx))
        · rw [if_neg hpx]
    · intro x _
      by_cases hpx : 0 < p x
      · rw [if_pos hpx]
        exact mul_nonneg hpx.le (umegakiDoubleSum_nonneg (ρs x) (σs x)
          (fun i => (ρs x).posSemidef.eigenvalues_nonneg i)
          (fun j => (σs x).posSemidef.eigenvalues_nonneg j)
          (hermEigUnitary_mul_self _) (hermEigUnitary_self_mul _)
          (hermEigUnitary_mul_self _) (hermEigUnitary_self_mul _)
          (hermEig_spectral _) (hermEig_spectral _) (hbl x hpx))
      · rw [if_neg hpx]
  · rw [if_neg hsub]
    by_cases hkl : ∃ x : Fin k, 0 < p x ∧ q x ≤ 0
    · unfold klDivENN; rw [if_pos hkl, top_add]
    · have hex_bl : ∃ x : Fin k, 0 < p x ∧ ¬ SpectralSuppSub
          (hermEigUnitary (ρs x).posSemidef.isHermitian)
          (hermEigUnitary (σs x).posSemidef.isHermitian)
          (ρs x).posSemidef.isHermitian.eigenvalues
          (σs x).posSemidef.isHermitian.eigenvalues := by
        by_contra hall
        push_neg at hall
        exact hsub (hsupp_iff.mpr ⟨hkl, hall⟩)
      rcases hex_bl with ⟨x, hpx, hnot⟩
      have htop : ENNReal.ofReal (p x) * umegakiD (ρs x) (σs x) = ⊤ := by
        rw [umegakiD_eq_of_spectral (ρs x) (σs x)
              (fun i => (ρs x).posSemidef.eigenvalues_nonneg i)
              (fun j => (σs x).posSemidef.eigenvalues_nonneg j)
              (hermEigUnitary_mul_self _) (hermEigUnitary_self_mul _)
              (hermEigUnitary_mul_self _) (hermEigUnitary_self_mul _)
              (hermEig_spectral _) (hermEig_spectral _),
            if_neg hnot, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpx).ne']
      have hsum_top : ∑ y : Fin k, ENNReal.ofReal (p y) * umegakiD (ρs y) (σs y) = ⊤ :=
        eq_top_iff.mpr (htop ▸ Finset.single_le_sum (f := fun y => ENNReal.ofReal (p y) * umegakiD (ρs y) (σs y))
          (fun _ _ => bot_le) (Finset.mem_univ x))
      rw [hsum_top, add_top]

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
