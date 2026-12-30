import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.QubitEntropy

/-! Splitting a two-qubit state into rank-two states with a fixed receiver observable. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

lemma diag_entry {P N : Type} [Fintype N] [DecidableEq N] (V : Matrix P N ℂ) (d : N → ℂ)
    (i j : P) : (V * Matrix.diagonal d * Vᴴ) i j = ∑ k, V i k * d k * star (V j k) := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

abbrev Frame := Matrix (Qb × Qb) (Fin 4) ℂ

/-- The operator with eigenvectors the columns of `V` and eigenvalues `w`. -/
def mixJ (V : Frame) (w : Fin 4 → ℝ) : Joint := V * Matrix.diagonal (fun i => (w i : ℂ)) * Vᴴ

lemma diag_pos {w : Fin 4 → ℝ} (h : ∀ i, 0 ≤ w i) :
    (Matrix.diagonal (fun i => (w i : ℂ))).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (h i)

section
variable {V : Frame} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) {w : Fin 4 → ℝ}
include hV

lemma mix_state (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : IsState (mixJ V w) := by
  refine ⟨(diag_pos h0).mul_mul_conjTranspose_same V, ?_⟩
  rw [mixJ, trace_mul_cycle, hV, Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum, h1,
    Complex.ofReal_one]

lemma mix_S : S (mixJ V w) = ∑ i, negPLogP (w i) := by
  rw [mixJ, S_iso _ hV, S_diag]; simp

lemma mix_sq : (mixJ V w * mixJ V w).trace.re = ∑ i, w i ^ 2 := by
  have h : mixJ V w * mixJ V w =
      V * Matrix.diagonal (fun i => ((w i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
    simp only [mixJ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    congr; funext i; push_cast; ring
  rw [h, trace_mul_cycle, hV, Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum,
    Complex.ofReal_re]

include hV' in
lemma mix_det : (mixJ V w).det.re = ∏ i, w i := by
  rw [mixJ, Matrix.det_conj_of_mul_eq_one hV' hV, Matrix.det_diagonal, ← Complex.ofReal_prod,
    Complex.ofReal_re]
end

lemma mix_combo (V : Frame) (v w : Fin 4 → ℝ) (s t : ℝ) :
    mixJ V (fun i => s * v i + t * w i) = (s:ℂ) • mixJ V v + (t:ℂ) • mixJ V w := by
  have h : Matrix.diagonal (fun i => ((s * v i + t * w i : ℝ) : ℂ)) =
      (s:ℂ) • Matrix.diagonal (fun i => (v i:ℂ)) + (t:ℂ) • Matrix.diagonal (fun i => (w i:ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [mixJ, h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul]
  rfl

/-- Spectral form with the largest eigenvalue first. -/
lemma exists_mix {J : Joint} (h : IsState J) : ∃ (V : Frame) (w : Fin 4 → ℝ),
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, w i ≤ w 0) ∧ J = mixJ V w := by
  let U : Op (Qb × Qb) := h.1.isHermitian.eigenvectorUnitary
  let d := h.1.isHermitian.eigenvalues
  have hU : Uᴴ * U = 1 := h.1.isHermitian.eigenvectorUnitary.property.1
  have hU' : U * Uᴴ = 1 := h.1.isHermitian.eigenvectorUnitary.property.2
  have hJ : J = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := spectral_decomp_mat h.1.isHermitian
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ d ⟨(0,0), Finset.mem_univ _⟩
  let e₀ : Fin 4 ≃ Qb × Qb := (finProdFinEquiv (m := 2) (n := 2)).symm
  let e : Fin 4 ≃ Qb × Qb := e₀.trans (Equiv.swap (e₀ 0) i0)
  have he : e 0 = i0 := by simp [e]
  have hd (i) : 0 ≤ d i := h.1.eigenvalues_nonneg i
  refine ⟨U.submatrix id e, fun i => d (e i), ?_, ?_, fun i => hd _, ?_, fun i => ?_, ?_⟩
  · ext i j
    have := congrFun (congrFun hU (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq] at this ⊢
    rw [this]; simp [Matrix.one_apply]
  · ext i j
    have := congrFun (congrFun hU' i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq] at this ⊢
    rw [← this]
    exact e.sum_comp (fun k => U i k * star (U j k))
  · exact (e.sum_comp d).trans h.spectrum.sum_one
  · change d (e i) ≤ d (e 0)
    rw [he]; exact hi0 _ (Finset.mem_univ _)
  · refine hJ.trans ?_
    ext i j
    rw [mixJ, diag_entry, diag_entry]
    exact (e.sum_comp (fun k => U i k * (d k:ℂ) * star (U j k))).symm

/-- A real orthogonal matrix with entries of equal modulus. -/
def had : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2, 1/2, 1/2, 1/2; 1/2, -1/2, 1/2, -1/2; 1/2, 1/2, -1/2, -1/2; 1/2, -1/2, -1/2, 1/2]

lemma had_unit : had * hadᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [had, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num

lemma had_flat (l : Fin 4 → ℂ) (j : Fin 4) :
    (hadᴴ * Matrix.diagonal l * had) j j = (∑ i, l i) / 4 := by
  fin_cases j <;>
    simp [had, Matrix.mul_apply, Fin.sum_univ_four, Matrix.mul_diagonal, map_ofNat] <;> ring

/-- Every positive operator has a factor whose columns all have the same expectation of a
Hermitian observable, relative to their weight. -/
lemma flat_factor (W : Frame) (O : Joint) (hO : O.IsHermitian) (c : ℝ)
    (hc : (O * (W * Wᴴ)).trace = (c:ℂ) * (W * Wᴴ).trace) :
    ∃ X : Frame, X * Xᴴ = W * Wᴴ ∧ ∀ j, (Xᴴ * O * X) j j = (c:ℂ) * (Xᴴ * X) j j := by
  let K : Joint := O - (c:ℂ) • 1
  have hK : K.IsHermitian := by
    refine hO.sub ?_
    change ((c:ℂ) • (1 : Joint))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hG : (Wᴴ * K * W).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul W hK
  let R : Matrix (Fin 4) (Fin 4) ℂ := hG.eigenvectorUnitary
  let l : Fin 4 → ℂ := fun i => (hG.eigenvalues i : ℂ)
  have hR : Rᴴ * R = 1 := hG.eigenvectorUnitary.property.1
  have hR' : R * Rᴴ = 1 := hG.eigenvectorUnitary.property.2
  have hsp : Wᴴ * K * W = R * Matrix.diagonal l * Rᴴ := spectral_decomp_mat hG
  have hl : ∑ i, l i = 0 := by
    have h1 : (Wᴴ * K * W).trace = ∑ i, l i := by
      rw [hsp, trace_mul_cycle, hR, Matrix.one_mul, Matrix.trace_diagonal]
    rw [← h1, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [K, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    rw [hc, sub_self]
  refine ⟨W * R * had, ?_, fun j => ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc had, had_unit, Matrix.one_mul, ← Matrix.mul_assoc R, hR', Matrix.one_mul]
  · have h1 : (W * R * had)ᴴ * K * (W * R * had) = hadᴴ * Matrix.diagonal l * had := by
      have : (W * R * had)ᴴ * K * (W * R * had) = hadᴴ * (Rᴴ * (Wᴴ * K * W) * R) * had := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [this, hsp]
      have h2 : Rᴴ * (R * Matrix.diagonal l * Rᴴ) * R = (Rᴴ * R) * Matrix.diagonal l * (Rᴴ * R) := by
        simp only [Matrix.mul_assoc]
      rw [h2, hR, Matrix.one_mul, Matrix.mul_one]
    have h3 := had_flat l j
    rw [← h1, hl, zero_div] at h3
    have h4 : (W * R * had)ᴴ * K * (W * R * had) = (W * R * had)ᴴ * O * (W * R * had) -
        (c:ℂ) • ((W * R * had)ᴴ * (W * R * had)) := by
      simp only [K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    rw [h4, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_zero] at h3
    exact h3

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
