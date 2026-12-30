import InfoTheory.PaperProofs.IdentificationEntropySupport.MultiscaleCode

/-!
# Quantum Multiscale Identification Code Achievability

This module proves `quantum_multiscale_code`: given `n` nonempty `t`-separated coordinate
letter sets `S i` of size `≤ m^B'` for a fixed finite-dimensional quantum channel
`ρ : X → DensityMatrix d` (`0 < d`), for sufficiently large `m` there exists a
`QuantumIdCode` with all codewords in `∏_i S i`, both error probabilities at most
`exp (-s - η)`, and log message count at least `∑_i log |S i| - O_{B'}(n log L)`.
-/

open scoped BigOperators ENNReal Matrix ComplexOrder
open InfoTheory

namespace InfoTheory.PaperProofs.IdentificationEntropy

section QuantumHelpers

/-- Operator square inequality for Hermitian matrices: `2 (A² + B²) - (A - B)² = (A + B)² ≥ 0`. -/
lemma hermitian_diff_sq_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((2 : ℂ) • (A * A + B * B) - (A - B) * (A - B)).PosSemidef := by
  have hsum_herm : (A + B).IsHermitian := hA.add hB
  have heq : (2 : ℂ) • (A * A + B * B) - (A - B) * (A - B) = (A + B) * (A + B)ᴴ := by
    rw [hsum_herm.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_add, two_smul, two_smul]
    abel
  rw [heq]
  have h := Matrix.PosSemidef.one.mul_mul_conjTranspose_same (A + B)
  rwa [Matrix.mul_one] at h

/-- Eigenvalue bound for a Hermitian difference `L₁ - L₂` of two `posDefLog` matrices
whose eigenvalues have `|log λ| ≤ M`: every eigenvalue of `L₁ - L₂` has `|v| ≤ 2 M`. -/
lemma eigenvalues_posDefLog_sub_le {d : ℕ} (σ τ : DensityMatrix d) {M : ℝ} (hM : 0 ≤ M)
    (hMσ : ∀ i, |Real.log (σ.posSemidef.isHermitian.eigenvalues i)| ≤ M)
    (hMτ : ∀ i, |Real.log (τ.posSemidef.isHermitian.eigenvalues i)| ≤ M) :
    let H := posDefLog σ.posSemidef - posDefLog τ.posSemidef
    have hH : H.IsHermitian := (posDefLog_isHermitian σ.posSemidef).sub (posDefLog_isHermitian τ.posSemidef)
    ∀ k : Fin d, |hH.eigenvalues k| ≤ 2 * M := by
  intro H hH k
  have hL_bd : ∀ (ρ : DensityMatrix d),
      (∀ i, |Real.log (ρ.posSemidef.isHermitian.eigenvalues i)| ≤ M) →
      (((M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - posDefLog ρ.posSemidef).PosSemidef ∧
       ((M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + posDefLog ρ.posSemidef).PosSemidef) := by
    intro ρ hMρ
    set hA := ρ.posSemidef.isHermitian
    set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose_gen hA]
    have hL : posDefLog ρ.posSemidef = U * Matrix.diagonal (fun i => (Real.log (hA.eigenvalues i) : ℂ)) * Uᴴ := by
      dsimp only [posDefLog, U, hA]
    constructor
    · have hdiag : (M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - posDefLog ρ.posSemidef =
          U * Matrix.diagonal (fun i => ((M - Real.log (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
        rw [h1, hL, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hdiag]
      have hd : (Matrix.diagonal (fun i => ((M - Real.log (hA.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; exact_mod_cast (by linarith [le_abs_self (Real.log (hA.eigenvalues i)), hMρ i] : 0 ≤ M - Real.log (hA.eigenvalues i))
      simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same U
    · have hdiag : (M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + posDefLog ρ.posSemidef =
          U * Matrix.diagonal (fun i => ((M + Real.log (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
        rw [h1, hL, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hdiag]
      have hd : (Matrix.diagonal (fun i => ((M + Real.log (hA.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; exact_mod_cast (by linarith [neg_abs_le (Real.log (hA.eigenvalues i)), hMρ i] : 0 ≤ M + Real.log (hA.eigenvalues i))
      simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same U
  have hσ_bd := hL_bd σ hMσ
  have hτ_bd := hL_bd τ hMτ
  have hpos1 : (((2 * M : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H).PosSemidef := by
    have heq : ((2 * M : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H =
        ((M : ℂ) • 1 - posDefLog σ.posSemidef) + ((M : ℂ) • 1 + posDefLog τ.posSemidef) := by
      simp only [H, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_smul, two_smul]; abel
    rw [heq]; exact hσ_bd.1.add hτ_bd.2
  have hpos2 : (((2 * M : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + H).PosSemidef := by
    have heq : ((2 * M : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + H =
        ((M : ℂ) • 1 + posDefLog σ.posSemidef) + ((M : ℂ) • 1 - posDefLog τ.posSemidef) := by
      simp only [H, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_smul, two_smul]; abel
    rw [heq]; exact hσ_bd.2.add hτ_bd.1
  -- Evaluate quadratic form at the `k`-th eigenvector `v` of `H`.
  set v : Fin d → ℂ := fun i => hH.eigenvectorBasis k i
  have hv_eig : H.mulVec v = ((hH.eigenvalues k : ℝ) : ℂ) • v := hH.mulVec_eigenvectorBasis k
  have hvv : dotProduct (star v) v = 1 := by
    have h1 := hH.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq
    simp only [dotProduct, Pi.star_apply]
    have hsum : ∑ i : Fin d, star (v i) * v i = ∑ i : Fin d, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, ← Complex.ofReal_sum]
    simpa [v] using congrArg (fun r : ℝ => (r : ℂ)) hsq
  have hquad : ∀ (Q : Matrix (Fin d) (Fin d) ℂ), Q.PosSemidef → 0 ≤ (dotProduct (star v) (Q.mulVec v)).re := by
    intro Q hQ
    have hq' := hQ.2 (Finsupp.equivFunOnFinite.symm v)
    have heq_dot : dotProduct (star v) (Q.mulVec v) =
        ∑ x, ∑ y, (starRingEnd ℂ) (v x) * Q x y * v y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc, Complex.star_def]
    rw [heq_dot]
    have hq'' : 0 ≤ ∑ x, ∑ y, (starRingEnd ℂ) (v x) * Q x y * v y := by
      simpa [Finsupp.sum_fintype, mul_assoc] using hq'
    exact (Complex.le_def.mp hq'').1
  have h1 := hquad _ hpos1
  have h2 := hquad _ hpos2
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one, mul_one,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h1
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one, mul_one,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at h2
  rw [abs_le]; constructor <;> linarith

/-- Born-rule reduction for a product-eigenbasis projection:
given local Hermitian matrices `H i` with eigenbases `U i` and eigenvalues `v i`, and a predicate
`P : (Fin n → Fin d) → Prop`, the projection `Π = (⊗ U) diag(1_P) (⊗ U)ᴴ` is a Hermitian
projection whose Born probabilities on any product density matrix `⊗ σ_i` equal the finite
product distribution `p i k = Re ((U i)ᴴ σ_i U i)_{k,k}` with coordinate moments matching
`Re Tr(σ_i H_i)` and `Re Tr(σ_i H_i²)`. -/
lemma product_eigenbasis_projection {n d : ℕ}
    (H : Fin n → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ i, (H i).IsHermitian)
    (P : (Fin n → Fin d) → Prop) [DecidablePred P] :
    let U : Fin n → Matrix (Fin d) (Fin d) ℂ := fun i => ((hH i).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    let v : Fin n → Fin d → ℝ := fun i => (hH i).eigenvalues
    let Proj : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
      tensorProdMat U * Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0) * (tensorProdMat U)ᴴ
    Proj.IsHermitian ∧ Proj * Proj = Proj ∧
    ∀ (σ : Fin n → DensityMatrix d),
      let p : Fin n → Fin d → ℝ := fun i k => (((U i)ᴴ * (σ i).mat * U i) k k).re
      (∀ i k, 0 ≤ p i k) ∧
      (∀ i, ∑ k : Fin d, p i k = 1) ∧
      (∀ i, ∑ k : Fin d, p i k * v i k = ((σ i).mat * H i).trace.re) ∧
      (∀ i, ∑ k : Fin d, p i k * (v i k) ^ 2 = ((σ i).mat * (H i * H i)).trace.re) ∧
      ((tensorProdMat (fun i => (σ i).mat) * Proj).trace.re =
        ∑ a ∈ (Finset.univ : Finset (Fin n → Fin d)).filter P, ∏ i : Fin n, p i (a i)) ∧
      ((tensorProdMat (fun i => (σ i).mat) * (1 - Proj)).trace.re =
        ∑ a ∈ (Finset.univ : Finset (Fin n → Fin d)).filter (fun a => ¬ P a), ∏ i : Fin n, p i (a i)) := by
  intro U v Proj
  have hU_mul : (tensorProdMat U)ᴴ * tensorProdMat U = 1 := by
    rw [tensorProdMat_conjTranspose, tensorProdMat_mul]
    have h1 : (fun i => (U i)ᴴ * U i) = fun _ => (1 : Matrix (Fin d) (Fin d) ℂ) := by
      funext i; exact unitary_conjTranspose_mul (hH i)
    rw [h1]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [tensorProdMat]
    · simp only [tensorProdMat, Matrix.of_apply, Matrix.one_apply, hab, ↓reduceIte]
      have hex : ∃ i, a i ≠ b i := by
        by_contra hall; push_neg at hall; exact hab (funext hall)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hD_herm : (Matrix.diagonal (fun a : Fin n → Fin d => if P a then (1 : ℂ) else 0))ᴴ =
      Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0) := by
    ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  have hProj_herm : Proj.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Proj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm, ← Matrix.mul_assoc]
  have hProj_id : Proj * Proj = Proj := by
    simp only [Proj]
    calc
      tensorProdMat U * Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0) * (tensorProdMat U)ᴴ *
        (tensorProdMat U * Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0) * (tensorProdMat U)ᴴ)
        = tensorProdMat U * (Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0) *
            (((tensorProdMat U)ᴴ * tensorProdMat U) *
              Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0))) * (tensorProdMat U)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = tensorProdMat U * Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0) * (tensorProdMat U)ᴴ := by
            rw [hU_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; funext a; split_ifs <;> simp
  refine ⟨hProj_herm, hProj_id, fun σ => ?_⟩
  intro p
  have hrot_psd : ∀ i, ((U i)ᴴ * (σ i).mat * U i).PosSemidef := fun i => by
    simpa [Matrix.mul_assoc] using (σ i).posSemidef.conjTranspose_mul_mul_same (U i)
  have hdiag_nn_im : ∀ i k, 0 ≤ (((U i)ᴴ * (σ i).mat * U i) k k).re ∧ (((U i)ᴴ * (σ i).mat * U i) k k).im = 0 := by
    intro i k
    have hdiag := (hrot_psd i).diag_nonneg (i := k)
    exact ⟨(Complex.le_def.mp hdiag).1, (Complex.le_def.mp hdiag).2.symm⟩
  have hdiag_eq : ∀ i k, ((U i)ᴴ * (σ i).mat * U i) k k = (p i k : ℂ) := fun i k =>
    Complex.ext rfl (by simp [(hdiag_nn_im i k).2])
  have hp0 : ∀ i k, 0 ≤ p i k := fun i k => (hdiag_nn_im i k).1
  have hp1 : ∀ i, ∑ k : Fin d, p i k = 1 := by
    intro i
    have htr : ((U i)ᴴ * (σ i).mat * U i).trace = 1 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_mul_conjTranspose_gen (hH i), Matrix.one_mul,
        (σ i).trace_one]
    have hre := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum, p] using hre
  have hmom1 : ∀ i, ∑ k : Fin d, p i k * v i k = ((σ i).mat * H i).trace.re := by
    intro i
    have hspec : H i = U i * Matrix.diagonal (fun k => (v i k : ℂ)) * (U i)ᴴ := spectral_decomp_gen (hH i)
    rw [hspec]
    have htr : ((σ i).mat * (U i * Matrix.diagonal (fun k => (v i k : ℂ)) * (U i)ᴴ)).trace =
        (((U i)ᴴ * (σ i).mat * U i) * Matrix.diagonal (fun k => (v i k : ℂ))).trace := by
      calc
        ((σ i).mat * (U i * Matrix.diagonal (fun k => (v i k : ℂ)) * (U i)ᴴ)).trace
          = ((σ i).mat * (U i * Matrix.diagonal (fun k => (v i k : ℂ))) * (U i)ᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((U i)ᴴ * ((σ i).mat * (U i * Matrix.diagonal (fun k => (v i k : ℂ))))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((U i)ᴴ * (σ i).mat * U i) * Matrix.diagonal (fun k => (v i k : ℂ))).trace := by
              simp only [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, hdiag_eq, Complex.re_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hmom2 : ∀ i, ∑ k : Fin d, p i k * (v i k) ^ 2 = ((σ i).mat * (H i * H i)).trace.re := by
    intro i
    have hspec2 : H i * H i = U i * Matrix.diagonal (fun k => ((v i k ^ 2 : ℝ) : ℂ)) * (U i)ᴴ := by
      have hspec : H i = U i * Matrix.diagonal (fun k => (v i k : ℂ)) * (U i)ᴴ := spectral_decomp_gen (hH i)
      rw [hspec]
      calc
        U i * Matrix.diagonal (fun k => (v i k : ℂ)) * (U i)ᴴ *
          (U i * Matrix.diagonal (fun k => (v i k : ℂ)) * (U i)ᴴ)
          = U i * (Matrix.diagonal (fun k => (v i k : ℂ)) * (((U i)ᴴ * U i) *
              Matrix.diagonal (fun k => (v i k : ℂ)))) * (U i)ᴴ := by simp only [Matrix.mul_assoc]
        _ = U i * Matrix.diagonal (fun k => ((v i k ^ 2 : ℝ) : ℂ)) * (U i)ᴴ := by
              rw [unitary_conjTranspose_mul (hH i), Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              congr 2; congr 1; funext k; push_cast; ring
    rw [hspec2]
    have htr : ((σ i).mat * (U i * Matrix.diagonal (fun k => ((v i k ^ 2 : ℝ) : ℂ)) * (U i)ᴴ)).trace =
        (((U i)ᴴ * (σ i).mat * U i) * Matrix.diagonal (fun k => ((v i k ^ 2 : ℝ) : ℂ))).trace := by
      calc
        ((σ i).mat * (U i * Matrix.diagonal (fun k => ((v i k ^ 2 : ℝ) : ℂ)) * (U i)ᴴ)).trace
          = ((σ i).mat * (U i * Matrix.diagonal (fun k => ((v i k ^ 2 : ℝ) : ℂ))) * (U i)ᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((U i)ᴴ * ((σ i).mat * (U i * Matrix.diagonal (fun k => ((v i k ^ 2 : ℝ) : ℂ))))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((U i)ᴴ * (σ i).mat * U i) * Matrix.diagonal (fun k => ((v i k ^ 2 : ℝ) : ℂ))).trace := by
              simp only [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, hdiag_eq, Complex.re_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hborn : (tensorProdMat (fun i => (σ i).mat) * Proj).trace.re =
      ∑ a ∈ (Finset.univ : Finset (Fin n → Fin d)).filter P, ∏ i : Fin n, p i (a i) := by
    have htr : (tensorProdMat (fun i => (σ i).mat) * Proj).trace =
        (tensorProdMat (fun i => (U i)ᴴ * (σ i).mat * U i) *
          Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0)).trace := by
      simp only [Proj]
      calc
        (tensorProdMat (fun i => (σ i).mat) *
          (tensorProdMat U * Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0) * (tensorProdMat U)ᴴ)).trace
          = ((tensorProdMat (fun i => (σ i).mat) * (tensorProdMat U *
              Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0))) * (tensorProdMat U)ᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((tensorProdMat U)ᴴ * (tensorProdMat (fun i => (σ i).mat) * (tensorProdMat U *
              Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((tensorProdMat U)ᴴ * tensorProdMat (fun i => (σ i).mat) * tensorProdMat U) *
              Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (tensorProdMat (fun i => (U i)ᴴ * (σ i).mat * U i) *
              Matrix.diagonal (fun a => if P a then (1 : ℂ) else 0)).trace := by
              rw [tensorProdMat_conjTranspose, tensorProdMat_mul, tensorProdMat_mul]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, tensorProdMat, Matrix.of_apply,
      hdiag_eq, ← Complex.ofReal_prod, Complex.re_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp [← Complex.ofReal_prod]
  have hborn_compl : (tensorProdMat (fun i => (σ i).mat) * (1 - Proj)).trace.re =
      ∑ a ∈ (Finset.univ : Finset (Fin n → Fin d)).filter (fun a => ¬ P a), ∏ i : Fin n, p i (a i) := by
    have hsum1 : ∑ a : Fin n → Fin d, ∏ i : Fin n, p i (a i) = 1 := by
      rw [← Fintype.prod_sum p]
      exact Finset.prod_eq_one fun i _ => hp1 i
    have hpart : (∑ a ∈ (Finset.univ : Finset (Fin n → Fin d)).filter P, ∏ i : Fin n, p i (a i)) +
        (∑ a ∈ (Finset.univ : Finset (Fin n → Fin d)).filter (fun a => ¬ P a), ∏ i : Fin n, p i (a i)) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum1]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, tensorProdMat_trace_one,
      Complex.sub_re, Complex.one_re, hborn]
    linarith
  exact ⟨hp0, hp1, hmom1, hmom2, hborn, hborn_compl⟩

end QuantumHelpers

section QuantumAchievability

variable {X : Type*}

/-- Explicit log-scale threshold for `quantum_multiscale_code`. -/
noncomputable def quantumLogThreshold (d : ℕ) (B' η : ℝ) : ℝ :=
  max (max (treeLogThreshold B' 5) (Real.log (d : ℝ))) (max (10000 * 25 * 2) (10 * η + 100))

set_option maxHeartbeats 800000 in
/-- Quantum multiscale identification code achievability (Sections IV–V of `main.tex`):
given a fixed finite-dimensional quantum channel `ρ : X → DensityMatrix d` (`0 < d`),
and `n` nonempty `t`-separated coordinate alphabets `S i` with `|S i| ≤ m^B'`,
produces a `QuantumIdCode` with all codewords in `∏_i S i`, both errors `≤ exp (-s - η)`,
and `n⁻¹ log M ≥ n⁻¹ ∑_i log |S i| - 4 (B' + 6) log L`. -/
theorem quantum_multiscale_code {d : ℕ} (hd : 0 < d) (ρ : X → DensityMatrix d)
    {n : ℕ} {s B' η : ℝ} (hs : 1 ≤ s) (hB' : 1 ≤ B') (hη : 0 ≤ η)
    (hm_large : Real.exp (quantumLogThreshold d B' η) ≤ (n : ℝ) / s)
    (S : Fin n → Finset X) (hS_ne : ∀ i, (S i).Nonempty)
    (hS_card : ∀ i, ((S i).card : ℝ) ≤ ((n : ℝ) / s) ^ B')
    (hS_pack : ∀ i, IsPacking (fun x y => quantumHellinger (ρ x) (ρ y))
      ((Real.log ((n : ℝ) / s)) ^ 10 / Real.sqrt ((n : ℝ) / s)) (S i)) :
    let m := (n : ℝ) / s
    let L := Real.log m
    ∃ (M : ℕ) (C : QuantumIdCode ρ n M (Real.exp (-s - η)) (Real.exp (-s - η))),
      0 < M ∧
      (∀ k : Fin M, ∀ i : Fin n, C.code k i ∈ S i) ∧
      (1 / (n : ℝ)) * (∑ i : Fin n, Real.log ((S i).card : ℝ)) -
          (4 * (B' + 6)) * Real.log L ≤
        (1 / (n : ℝ)) * Real.log (M : ℝ) := by
  classical
  set m : ℝ := (n : ℝ) / s
  set L : ℝ := Real.log m
  set C₁ : ℝ := 5
  set α : ℝ := m ^ (-4 : ℤ)
  have hs_pos : 0 < s := by linarith
  have hC₁ : (1 : ℝ) ≤ C₁ := by norm_num [C₁]
  have hm_tree : Real.exp (treeLogThreshold B' C₁) ≤ m :=
    le_trans (Real.exp_le_exp.mpr (le_trans (le_max_left _ _) (le_max_left _ _))) hm_large
  have hL_ge_thresh : quantumLogThreshold d B' η ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hm_large
    rwa [Real.log_exp] at this
  have hL_ge_logd : Real.log (d : ℝ) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge_thresh
  have hL_ge_500k : (500000 : ℝ) ≤ L := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge_thresh
    linarith
  have hL_ge_η : 10 * η + 100 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge_thresh
  have hL_pos : 0 < L := by linarith
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos _) hm_large
  have hm_ge_e10 : Real.exp 10 ≤ m :=
    le_trans (Real.exp_le_exp.mpr (by linarith : (10 : ℝ) ≤ L)) (by rw [Real.exp_log hm_pos])
  have hm_ge2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    exact le_trans h1 hm_ge_e10
  have hα_pos : 0 < α := by positivity
  have hα_le_half : α ≤ 1 / 2 := by
    simp only [α, zpow_neg, zpow_ofNat]
    rw [inv_le_comm₀ (pow_pos hm_pos 4) (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
    have : (2 : ℝ) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hm_ge2 4
    linarith
  have hα_lt1 : α < 1 := by linarith
  -- Regularized quantum states, distances, and KL divergences.
  let ρreg : X → DensityMatrix d := fun x => regQuantumState hd α hα_pos.le hα_lt1.le (ρ x)
  let h_reg : Fin n → X → X → ℝ := fun _ x y => quantumHellinger (ρreg x) (ρreg y)
  let D_reg : Fin n → X → X → ℝ := fun _ x y => quantumKL (ρreg x) (ρreg y)
  -- Eigenvalue bounds on `ρreg x`: `α / d ≤ λ_i ≤ 1`, hence `|log λ_i| ≤ 5 * L = C₁ * L`.
  have heig_pos : ∀ x i, 0 < (ρreg x).posSemidef.isHermitian.eigenvalues i := fun x i =>
    lt_of_lt_of_le (div_pos hα_pos (Nat.cast_pos.mpr hd))
      (regQuantumState_eigenvalues_bounds hd hα_pos hα_lt1.le (ρ x) i).1
  have hlog_eig_bd : ∀ x i, |Real.log ((ρreg x).posSemidef.isHermitian.eigenvalues i)| ≤ C₁ * L := by
    intro x i
    have hb := regQuantumState_eigenvalues_bounds hd hα_pos hα_lt1.le (ρ x) i
    have h1 : Real.log (α / (d : ℝ)) ≤ Real.log ((ρreg x).posSemidef.isHermitian.eigenvalues i) :=
      Real.log_le_log (div_pos hα_pos (Nat.cast_pos.mpr hd)) hb.1
    have h2 : Real.log ((ρreg x).posSemidef.isHermitian.eigenvalues i) ≤ 0 := by
      simpa using Real.log_le_log (heig_pos x i) hb.2
    have hlog_ad : Real.log (α / (d : ℝ)) = -4 * L - Real.log (d : ℝ) := by
      rw [Real.log_div hα_pos.ne' (Nat.cast_pos.mpr hd).ne']
      simp only [α, zpow_neg, zpow_ofNat, Real.log_inv, Real.log_pow, L]; ring
    rw [abs_le]; constructor <;> linarith [Real.log_nonneg (by exact_mod_cast hd : (1 : ℝ) ≤ (d : ℝ))]
  -- Separation preservation: `2 * √(2 α) ≤ t / 2`.
  have hpert_le : 2 * Real.sqrt (2 * α) ≤ (L ^ 10 / Real.sqrt m) / 2 := by
    have h1 : 2 * Real.sqrt (2 * α) = 2 * Real.sqrt 2 / m ^ 2 := by
      simp only [α, zpow_neg, zpow_ofNat]
      rw [← div_eq_mul_inv, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
        show m ^ 4 = (m ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg m)]
      ring
    rw [h1, div_div, div_le_div_iff₀ (pow_pos hm_pos 2) (by positivity)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hL10 : (1 : ℝ) ≤ L ^ 10 := one_le_pow₀ (by linarith)
    have hm32 : 8 ≤ m ^ 2 / Real.sqrt m := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hm_pos)]
      have hsq : Real.sqrt m ≤ m := by
        have h1' : Real.sqrt m ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hm_pos.le] at h1'
      have hm_ge8 : 8 ≤ m := by
        have : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
        linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hm32 (Real.sqrt_pos.mpr hm_pos).le
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm_pos).ne'] at hmul
    have h8 : 2 * Real.sqrt 2 * (2 * Real.sqrt m) ≤ 8 * Real.sqrt m := by nlinarith [Real.sqrt_nonneg m]
    have hm2 : 8 * Real.sqrt m ≤ L ^ 10 * m ^ 2 := by nlinarith [pow_pos hm_pos 2]
    linarith
  have h_sep_reg : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y →
      (L ^ 10 / Real.sqrt m) / 2 ≤ h_reg i x y := by
    intro i x hx y hy hne
    have h1 := hS_pack i x hx y hy hne
    have h2 := quantumHellinger_triangle (ρ x) (ρreg x) (ρ y)
    have h3 := quantumHellinger_triangle (ρreg x) (ρreg y) (ρ y)
    have hrx := quantumHellinger_reg_le hd hα_pos.le hα_lt1.le (ρ x)
    have hry := quantumHellinger_reg_le hd hα_pos.le hα_lt1.le (ρ y)
    rw [quantumHellinger_symm] at hrx
    linarith
  have h_le_sqrt2 : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, h_reg i x y ≤ Real.sqrt 2 := by
    intro i x _ y _
    unfold h_reg quantumHellinger quantumHellingerSq
    apply Real.sqrt_le_sqrt
    linarith [quantumAffinity_nonneg (ρreg x) (ρreg y)]
  have hD_le : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, D_reg i x y ≤ 2 * C₁ * L := by
    intro _ x _ y _
    set H := posDefLog (ρreg x).posSemidef - posDefLog (ρreg y).posSemidef
    have hH : H.IsHermitian := (posDefLog_isHermitian _).sub (posDefLog_isHermitian _)
    have heig := eigenvalues_posDefLog_sub_le (ρreg x) (ρreg y) (by positivity) (hlog_eig_bd x) (hlog_eig_bd y)
    have hsub_psd : (((2 * C₁ * L : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H).PosSemidef := by
      set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose_gen hH]
      have hspec : H = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ := spectral_decomp_gen hH
      have hdiag : ((2 * C₁ * L : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H =
          U * Matrix.diagonal (fun k => ((2 * C₁ * L - hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [h1, hspec]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext a b; by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [hdiag]
      have hd_psd : (Matrix.diagonal (fun k => ((2 * C₁ * L - hH.eigenvalues k : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro k
        have hk : hH.eigenvalues k ≤ 2 * C₁ * L := by
          have := le_abs_self (hH.eigenvalues k); have := heig k; linarith
        exact_mod_cast (by linarith : 0 ≤ 2 * C₁ * L - hH.eigenvalues k)
      simpa [Matrix.mul_assoc] using hd_psd.mul_mul_conjTranspose_same U
    have htr := trace_mul_le_of_posSemidef_sub (ρreg x).posSemidef hsub_psd
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, (ρreg x).trace_one] at htr
    simpa [D_reg, quantumKL, H] using htr
  -- Extract the multiscale tree!
  obtain ⟨J, codeWords, center, hJ_pos, hJ_le_log, hR_gt, hcw_ne, hcw_sub, hcen_sub,
    hdist_xc, hdiv_rival, hlog_ret⟩ :=
    multiscale_tree_from_regularized hs hB' hC₁ hm_tree S hS_ne hS_card h_reg
      (fun _ x y => quantumHellinger_nonneg _ _)
      (fun _ x => quantumHellinger_self _)
      (fun _ x y => quantumHellinger_symm _ _)
      (fun _ x y z => quantumHellinger_triangle _ _ _)
      h_le_sqrt2 h_sep_reg D_reg
      (fun _ x _ y _ => by
        have h := quantumKL_ge_hellingerSq (ρreg x) (ρreg y) (heig_pos x) (heig_pos y)
        rwa [← quantumHellinger_sq_eq] at h)
      hD_le
  -- Tail bound `ε := exp (-L^4 * s / (2304 * C₁^2))`.
  let W : Fin J → ℝ := fun j => L ^ 3 * Real.sqrt s * treeRadius n s L j.1
  set ε : ℝ := Real.exp (-L ^ 4 * s / (2304 * C₁ ^ 2))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ L ^ 4 * s / (2304 * C₁ ^ 2) := by positivity
    linarith)
  have hbern_le_ε : ∀ j : Fin J,
      Real.exp (-min ((W j / 3) ^ 2 / (4 * (64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)))
        ((W j / 3) / (2 * (4 * C₁ * L)))) ≤ ε := by
    intro j
    have hRj_pos : 0 < treeRadius n s L j.1 := lt_trans (by positivity) (hR_gt j)
    apply Real.exp_le_exp.mpr
    have h1 : L ^ 4 * s / (2304 * C₁ ^ 2) ≤
        (W j / 3) ^ 2 / (4 * (64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)) := by
      have heq : (W j / 3) ^ 2 / (4 * (64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)) =
          L ^ 4 * s / (2304 * C₁ ^ 2) := by
        simp only [W]
        have hsq : (L ^ 3 * Real.sqrt s * treeRadius n s L j.1 / 3) ^ 2 =
            L ^ 6 * s * treeRadius n s L j.1 ^ 2 / 9 := by
          have : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_pos.le
          calc
            (L ^ 3 * Real.sqrt s * treeRadius n s L j.1 / 3) ^ 2
              = L ^ 6 * (Real.sqrt s) ^ 2 * treeRadius n s L j.1 ^ 2 / 9 := by ring
            _ = L ^ 6 * s * treeRadius n s L j.1 ^ 2 / 9 := by rw [this]
        rw [hsq]
        have hC₁_ne : C₁ ≠ 0 := by linarith
        field_simp [hC₁_ne, hL_pos.ne', hRj_pos.ne']
        ring
      linarith
    have h2 : L ^ 4 * s / (2304 * C₁ ^ 2) ≤ (W j / 3) / (2 * (4 * C₁ * L)) := by
      have hgt := hR_gt j
      have hW_gt : 2 * L ^ 11 * s < W j := by
        simp only [W]
        calc
          2 * L ^ 11 * s = L ^ 3 * Real.sqrt s * (2 * L ^ 8 * Real.sqrt s) := by
            have : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
            calc
              2 * L ^ 11 * s = 2 * L ^ 11 * (Real.sqrt s * Real.sqrt s) := by rw [this]
              _ = L ^ 3 * Real.sqrt s * (2 * L ^ 8 * Real.sqrt s) := by ring
          _ < L ^ 3 * Real.sqrt s * treeRadius n s L j.1 := mul_lt_mul_of_pos_left hgt (by positivity)
      have hL10 : L ^ 4 ≤ L ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hW_div : L ^ 10 * s / (12 * C₁) ≤ (W j / 3) / (2 * (4 * C₁ * L)) := by
        have hC₁_ne : C₁ ≠ 0 := by linarith
        have heq : (2 * L ^ 11 * s / 3) / (2 * (4 * C₁ * L)) = L ^ 10 * s / (12 * C₁) := by
          field_simp [hC₁_ne, hL_pos.ne']; ring
        rw [← heq]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hW_gt.le (by norm_num)) (by positivity)
      have hcomp : L ^ 4 * s / (2304 * C₁ ^ 2) ≤ L ^ 10 * s / (12 * C₁) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1' : L ^ 4 * s * (12 * C₁) ≤ L ^ 10 * s * (12 * C₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL10 hs_pos.le) (by positivity)
        have h2' : 12 * C₁ ≤ 2304 * C₁ ^ 2 := by nlinarith
        have h3' : L ^ 10 * s * (12 * C₁) ≤ L ^ 10 * s * (2304 * C₁ ^ 2) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
        linarith
      exact le_trans hcomp hW_div
    have hmin := le_min h1 h2
    have hneg : -(L ^ 4 * s / (2304 * C₁ ^ 2)) = -L ^ 4 * s / (2304 * C₁ ^ 2) := by ring
    linarith
  -- Final error bound: `((1 - α)^n)⁻¹ * ((J + 4) * √ε) ≤ exp (-s - η)`.
  have hfinal_err : ((1 - α) ^ n)⁻¹ * (((J : ℝ) + 4) * Real.sqrt ε) ≤ Real.exp (-s - η) := by
    have htr := transfer_factor_le_exp hs_pos hm_ge_e10
    have hJ_le_L : (J : ℝ) + 4 ≤ L := by
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : Real.log L / Real.log 2 ≤ 2 * Real.log L := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
        nlinarith [Real.log_nonneg (by linarith : 1 ≤ L), hlog2]
      have h2 : Real.log L ≤ L / 4 := by
        have := log_le_two_sqrt (by linarith : 1 ≤ L)
        have hsq : 8 ≤ Real.sqrt L := by
          have h := Real.sqrt_le_sqrt (show (64 : ℝ) ≤ L by linarith)
          rwa [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
        nlinarith [Real.mul_self_sqrt hL_pos.le]
      linarith
    have hJ_exp : (J : ℝ) + 4 ≤ Real.exp L := le_trans hJ_le_L (by linarith [Real.add_one_le_exp L])
    have hm3_ge2 : 2 ≤ m ^ 3 := by
      have : (2 : ℝ) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by norm_num) hm_ge2 3
      linarith
    have h2sm3 : 2 * s / m ^ 3 ≤ s := by
      rw [div_le_iff₀ (pow_pos hm_pos 3)]; nlinarith
    have hsqrt_ε : Real.sqrt ε = Real.exp (-L ^ 4 * s / (4608 * C₁ ^ 2)) := by
      simp only [ε]
      rw [← Real.exp_half]
      congr 1; ring
    calc
      ((1 - α) ^ n)⁻¹ * (((J : ℝ) + 4) * Real.sqrt ε)
        ≤ Real.exp (2 * s / m ^ 3) * (Real.exp L * Real.exp (-L ^ 4 * s / (4608 * C₁ ^ 2))) := by
            rw [hsqrt_ε]
            exact mul_le_mul htr (mul_le_mul_of_nonneg_right hJ_exp (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 * s / m ^ 3 + L - L ^ 4 * s / (4608 * C₁ ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-s - η) := by
            apply Real.exp_le_exp.mpr
            have hL4 : 4 * L * s ≤ L ^ 4 * s / (4608 * C₁ ^ 2) := by
              rw [le_div_iff₀ (by positivity)]
              have h1 : 4 * 4608 * C₁ ^ 2 ≤ L := by linarith
              have h2 : 4 * 4608 * C₁ ^ 2 * L ≤ L ^ 4 := by
                calc
                  4 * 4608 * C₁ ^ 2 * L ≤ L * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
                  _ = L ^ 2 := by ring
                  _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
              nlinarith
            nlinarith
  -- For each `x ∈ codeWords`, construct the quantum effect `Q x` via `quantum_spectral_cutoff`.
  have hex_Q : ∀ x ∈ codeWords,
      ∃ Q : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
        Q.PosSemidef ∧ (1 - Q).PosSemidef ∧
        (tensorProdMat (fun i => (ρreg (x i)).mat) * (1 - Q)).trace.re ≤ ((J : ℝ) + 4) * Real.sqrt ε ∧
        ∀ y ∈ codeWords, y ≠ x →
          (tensorProdMat (fun i => (ρreg (y i)).mat) * Q).trace.re ≤ ((J : ℝ) + 4) * Real.sqrt ε := by
    intro x hx
    -- For each level `j : Fin J`, build the commuting projection `P j`.
    let H : Fin J → Fin n → Matrix (Fin d) (Fin d) ℂ := fun j i =>
      posDefLog (ρreg (x i)).posSemidef - posDefLog (ρreg (center x j i)).posSemidef
    have hH : ∀ j i, (H j i).IsHermitian := fun j i =>
      (posDefLog_isHermitian _).sub (posDefLog_isHermitian _)
    let pred : Fin J → (Fin n → Fin d) → Prop := fun j a =>
      wordDiv D_reg (center x j) x - W j / 2 ≤ ∑ i : Fin n, (hH j i).eigenvalues (a i)
    let U : Fin J → Fin n → Matrix (Fin d) (Fin d) ℂ := fun j i =>
      ((hH j i).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    let P : Fin J → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := fun j =>
      tensorProdMat (U j) * Matrix.diagonal (fun a => if pred j a then (1 : ℂ) else 0) * (tensorProdMat (U j))ᴴ
    have hP_props : ∀ j, (P j).IsHermitian ∧ P j * P j = P j := fun j =>
      ⟨(product_eigenbasis_projection (H j) (hH j) (pred j)).1,
       (product_eigenbasis_projection (H j) (hH j) (pred j)).2.1⟩
    obtain ⟨Q, hQ_psd, h1Q_psd, hQ_err1, hQ_err2⟩ :=
      quantum_spectral_cutoff P (fun j => (hP_props j).1) (fun j => (hP_props j).2) hε_pos
    refine ⟨Q, hQ_psd, h1Q_psd, ?_, ?_⟩
    · -- Target miss bound: `≤ (1/√ε) ∑_j ε = J * √ε ≤ (J + 4) * √ε`.
      have hlevel : ∀ j : Fin J,
          (tensorProdMat (fun i => (ρreg (x i)).mat) * (1 - P j)).trace.re ≤ ε := by
        intro j
        have hRj_pos : 0 < treeRadius n s L j.1 := lt_trans (by positivity) (hR_gt j)
        have hborn := (product_eigenbasis_projection (H j) (hH j) (pred j)).2.2 (fun i => ρreg (x i))
        rcases hborn with ⟨hp0, hp1, hmom1, hmom2, _, hborn_compl⟩
        set p_loc : Fin n → Fin d → ℝ := fun i k => (((U j i)ᴴ * (ρreg (x i)).mat * U j i) k k).re
        set v_loc : Fin n → Fin d → ℝ := fun i => (hH j i).eigenvalues
        -- Centered coordinate variable `Z i k = D_reg i (x i) (c i) - v_loc i k`.
        let Z : Fin n → Fin d → ℝ := fun i k => D_reg i (x i) (center x j i) - v_loc i k
        have hZ_bd : ∀ i k, |Z i k| ≤ 4 * C₁ * L := fun i k => by
          have hv := eigenvalues_posDefLog_sub_le (ρreg (x i)) (ρreg (center x j i)) (by positivity)
            (hlog_eig_bd (x i)) (hlog_eig_bd (center x j i)) k
          have hDnn : 0 ≤ D_reg i (x i) (center x j i) :=
            le_trans (sq_nonneg _) (by
              have h := quantumKL_ge_hellingerSq (ρreg (x i)) (ρreg (center x j i))
                (heig_pos (x i)) (heig_pos (center x j i))
              rwa [← quantumHellinger_sq_eq] at h)
          have hDle := hD_le i (x i) (hcw_sub x hx i) (center x j i) (hcen_sub x hx j i)
          have h1 := abs_sub (D_reg i (x i) (center x j i)) (v_loc i k)
          rw [abs_of_nonneg hDnn] at h1
          linarith
        have hZ_mean : ∀ i, ∑ k : Fin d, p_loc i k * Z i k = 0 := by
          intro i
          simp only [Z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1 i, one_mul, hmom1 i]
          simp [D_reg, quantumKL, H]
        have hZ_var : ∑ i : Fin n, ∑ k : Fin d, p_loc i k * Z i k ^ 2 ≤
            64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 := by
          have hcoord : ∀ i : Fin n, ∑ k : Fin d, p_loc i k * Z i k ^ 2 ≤
              16 * (C₁ * L) ^ 2 * h_reg i (x i) (center x j i) ^ 2 := by
            intro i
            have hvar_le : ∑ k : Fin d, p_loc i k * Z i k ^ 2 ≤ ∑ k : Fin d, p_loc i k * v_loc i k ^ 2 := by
              have hexp : ∑ k : Fin d, p_loc i k * Z i k ^ 2 =
                  (∑ k : Fin d, p_loc i k * v_loc i k ^ 2) - D_reg i (x i) (center x j i) ^ 2 := by
                have h1 : ∀ k, p_loc i k * Z i k ^ 2 =
                    p_loc i k * v_loc i k ^ 2 - 2 * D_reg i (x i) (center x j i) * (p_loc i k * v_loc i k) +
                    D_reg i (x i) (center x j i) ^ 2 * p_loc i k := fun k => by simp only [Z]; ring
                simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1 i, mul_one, hmom1 i]
                have htr_eq : ((ρreg (x i)).mat * H j i).trace.re = D_reg i (x i) (center x j i) := rfl
                rw [htr_eq]; ring
              linarith [sq_nonneg (D_reg i (x i) (center x j i))]
            have hsm := quantum_second_moment_le (ρreg (x i)) (ρreg (center x j i)) (by linarith : 1 ≤ C₁ * L)
              (heig_pos (x i)) (heig_pos (center x j i)) (hlog_eig_bd (x i)) (hlog_eig_bd (center x j i))
            rw [← quantumHellinger_sq_eq] at hsm
            rw [hmom2 i, ← sq] at hvar_le
            exact le_trans hvar_le hsm
          calc
            ∑ i : Fin n, ∑ k : Fin d, p_loc i k * Z i k ^ 2
              ≤ ∑ i : Fin n, 16 * (C₁ * L) ^ 2 * h_reg i (x i) (center x j i) ^ 2 :=
                  Finset.sum_le_sum fun i _ => hcoord i
            _ = 16 * (C₁ * L) ^ 2 * wordDistSq h_reg x (center x j) := by rw [← Finset.mul_sum]; rfl
            _ ≤ 16 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 :=
                  mul_le_mul_of_nonneg_left (hdist_xc x hx j) (by positivity)
            _ ≤ 64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 := by nlinarith [sq_nonneg (C₁ * L), sq_nonneg (treeRadius n s L j.1)]
        rw [hborn_compl]
        have hsub : (Finset.univ.filter fun a : Fin n → Fin d => ¬ pred j a) ⊆
            Finset.univ.filter (fun a : Fin n → Fin d => W j / 3 ≤ ∑ i : Fin n, Z i (a i)) := by
          intro a ha
          have hnot : ¬ wordDiv D_reg (center x j) x - W j / 2 ≤ ∑ i : Fin n, v_loc i (a i) :=
            (Finset.mem_filter.mp ha).2
          have hlt := not_le.mp hnot
          have hsum_eq : ∑ i : Fin n, Z i (a i) = wordDiv D_reg (center x j) x - ∑ i : Fin n, v_loc i (a i) := by
            simp only [Z, Finset.sum_sub_distrib, wordDiv]
          have hW_pos : 0 < W j := by positivity
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by linarith⟩
        have hsum_le : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin d => ¬ pred j a), ∏ i, p_loc i (a i) ≤
            ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin d => W j / 3 ≤ ∑ i, Z i (a i)), ∏ i, p_loc i (a i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => Finset.prod_nonneg fun i _ => hp0 i (a i)
        have htail := finite_prod_bernstein_tail p_loc hp0 hp1 Z
          (by positivity : 0 < 4 * C₁ * L)
          (by positivity : 0 < 64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)
          (by positivity : 0 < W j / 3)
          hZ_bd hZ_mean hZ_var
        exact le_trans (le_trans hsum_le htail) (hbern_le_ε j)
      have hmarkov := hQ_err1 (tensorProdMat (fun i => (ρreg (x i)).mat))
        (tensorProdMat_posSemidef fun i => (ρreg (x i)).posSemidef)
      have hsum_le : ∑ j : Fin J, (tensorProdMat (fun i => (ρreg (x i)).mat) * (1 - P j)).trace.re ≤ (J : ℝ) * ε := by
        calc
          ∑ j : Fin J, (tensorProdMat (fun i => (ρreg (x i)).mat) * (1 - P j)).trace.re
            ≤ ∑ _j : Fin J, ε := Finset.sum_le_sum fun j _ => hlevel j
          _ = (J : ℝ) * ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / Real.sqrt ε)
      have hsimp : 1 / Real.sqrt ε * ((J : ℝ) * ε) = (J : ℝ) * Real.sqrt ε := by
        have hsq : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
        have hpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
        calc
          1 / Real.sqrt ε * ((J : ℝ) * ε)
            = 1 / Real.sqrt ε * ((J : ℝ) * (Real.sqrt ε * Real.sqrt ε)) := by rw [← hsq]
          _ = (J : ℝ) * Real.sqrt ε := by field_simp [hpos.ne']
      linarith [Real.sqrt_nonneg ε]
    · -- Rival false acceptance bound: `√(Tr(σ Q)) ≤ √ε + ε^{1/4} ≤ 2 ε^{1/4}`, so `Tr(σ Q) ≤ 4 √ε ≤ (J + 4) √ε`.
      intro y hy hne
      obtain ⟨j, hcen_eq, hbin_le, hdist_yx, hdist_yc, hsep_W⟩ := hdiv_rival x hx y hy hne.symm
      have hRj_pos : 0 < treeRadius n s L j.1 := lt_trans (by positivity) (hR_gt j)
      have hPj_le : (tensorProdMat (fun i => (ρreg (y i)).mat) * P j).trace.re ≤ ε := by
        have hborn := (product_eigenbasis_projection (H j) (hH j) (pred j)).2.2 (fun i => ρreg (y i))
        rcases hborn with ⟨hp0, hp1, hmom1, hmom2, hborn_acc, _⟩
        set p_loc : Fin n → Fin d → ℝ := fun i k => (((U j i)ᴴ * (ρreg (y i)).mat * U j i) k k).re
        set v_loc : Fin n → Fin d → ℝ := fun i => (hH j i).eigenvalues
        let μ_g : Fin n → ℝ := fun i => D_reg i (y i) (center x j i) - D_reg i (y i) (x i)
        let Z : Fin n → Fin d → ℝ := fun i k => v_loc i k - μ_g i
        have hmom1_eq : ∀ i, ∑ k : Fin d, p_loc i k * v_loc i k = μ_g i := by
          intro i
          rw [hmom1 i]
          simp only [μ_g, D_reg, quantumKL, H]
          have hsub : posDefLog (ρreg (x i)).posSemidef - posDefLog (ρreg (center x j i)).posSemidef =
              (posDefLog (ρreg (y i)).posSemidef - posDefLog (ρreg (center x j i)).posSemidef) -
              (posDefLog (ρreg (y i)).posSemidef - posDefLog (ρreg (x i)).posSemidef) := by abel
          rw [hsub, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
        have hμg_bd : ∀ i, |μ_g i| ≤ 2 * C₁ * L := fun i => by
          have hD1_nn : 0 ≤ D_reg i (y i) (center x j i) :=
            le_trans (sq_nonneg _) (by
              have h := quantumKL_ge_hellingerSq (ρreg (y i)) (ρreg (center x j i)) (heig_pos _) (heig_pos _)
              rwa [← quantumHellinger_sq_eq] at h)
          have hD2_nn : 0 ≤ D_reg i (y i) (x i) :=
            le_trans (sq_nonneg _) (by
              have h := quantumKL_ge_hellingerSq (ρreg (y i)) (ρreg (x i)) (heig_pos _) (heig_pos _)
              rwa [← quantumHellinger_sq_eq] at h)
          have hD1_le := hD_le i (y i) (hcw_sub y hy i) (center x j i) (hcen_sub x hx j i)
          have hD2_le := hD_le i (y i) (hcw_sub y hy i) (x i) (hcw_sub x hx i)
          rw [abs_le]; constructor <;> linarith
        have hZ_bd : ∀ i k, |Z i k| ≤ 4 * C₁ * L := fun i k => by
          have hv := eigenvalues_posDefLog_sub_le (ρreg (x i)) (ρreg (center x j i)) (by positivity)
            (hlog_eig_bd (x i)) (hlog_eig_bd (center x j i)) k
          have h1 := abs_sub (v_loc i k) (μ_g i)
          linarith [hμg_bd i]
        have hZ_mean : ∀ i, ∑ k : Fin d, p_loc i k * Z i k = 0 := by
          intro i
          simp only [Z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1 i, one_mul, hmom1_eq i, sub_self]
        have hZ_var : ∑ i : Fin n, ∑ k : Fin d, p_loc i k * Z i k ^ 2 ≤
            64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 := by
          have hcoord : ∀ i : Fin n, ∑ k : Fin d, p_loc i k * Z i k ^ 2 ≤
              32 * (C₁ * L) ^ 2 * (h_reg i (y i) (x i) ^ 2 + h_reg i (y i) (center x j i) ^ 2) := by
            intro i
            have hvar_le : ∑ k : Fin d, p_loc i k * Z i k ^ 2 ≤ ∑ k : Fin d, p_loc i k * v_loc i k ^ 2 := by
              have hexp : ∑ k : Fin d, p_loc i k * Z i k ^ 2 =
                  (∑ k : Fin d, p_loc i k * v_loc i k ^ 2) - (μ_g i) ^ 2 := by
                have h1 : ∀ k, p_loc i k * Z i k ^ 2 =
                    p_loc i k * v_loc i k ^ 2 - 2 * μ_g i * (p_loc i k * v_loc i k) +
                    (μ_g i) ^ 2 * p_loc i k := fun k => by simp only [Z]; ring
                simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1 i, mul_one, hmom1_eq i]
                ring
              linarith [sq_nonneg (μ_g i)]
            -- Use `hermitian_diff_sq_le` on `A = L_y - L_x` and `B = L_y - L_c` (`B - A = H j i`).
            set A_i := posDefLog (ρreg (y i)).posSemidef - posDefLog (ρreg (x i)).posSemidef
            set B_i := posDefLog (ρreg (y i)).posSemidef - posDefLog (ρreg (center x j i)).posSemidef
            have hA_h : A_i.IsHermitian := (posDefLog_isHermitian _).sub (posDefLog_isHermitian _)
            have hB_h : B_i.IsHermitian := (posDefLog_isHermitian _).sub (posDefLog_isHermitian _)
            have hH_eq : H j i * H j i = (A_i - B_i) * (A_i - B_i) := by
              have h1 : H j i = -(A_i - B_i) := by simp only [H, A_i, B_i]; abel
              rw [h1, neg_mul_neg]
            have htr_le := trace_mul_le_of_posSemidef_sub (ρreg (y i)).posSemidef (hermitian_diff_sq_le hA_h hB_h)
            rw [← hH_eq, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
              smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
              Complex.add_re] at htr_le
            have hsm1 := quantum_second_moment_le (ρreg (y i)) (ρreg (x i)) (by linarith : 1 ≤ C₁ * L)
              (heig_pos _) (heig_pos _) (hlog_eig_bd _) (hlog_eig_bd _)
            have hsm2 := quantum_second_moment_le (ρreg (y i)) (ρreg (center x j i)) (by linarith : 1 ≤ C₁ * L)
              (heig_pos _) (heig_pos _) (hlog_eig_bd _) (hlog_eig_bd _)
            rw [← quantumHellinger_sq_eq, sq] at hsm1 hsm2
            rw [hmom2 i] at hvar_le
            linarith
          calc
            ∑ i : Fin n, ∑ k : Fin d, p_loc i k * Z i k ^ 2
              ≤ ∑ i : Fin n, 32 * (C₁ * L) ^ 2 * (h_reg i (y i) (x i) ^ 2 + h_reg i (y i) (center x j i) ^ 2) :=
                  Finset.sum_le_sum fun i _ => hcoord i
            _ = 32 * (C₁ * L) ^ 2 * (wordDistSq h_reg y x + wordDistSq h_reg y (center x j)) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
            _ ≤ 32 * (C₁ * L) ^ 2 * (treeRadius n s L j.1 ^ 2 + treeRadius n s L j.1 ^ 2) :=
                  mul_le_mul_of_nonneg_left (add_le_add hdist_yx hdist_yc) (by positivity)
            _ = 64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2 := by ring
        rw [hborn_acc]
        have hsub : (Finset.univ.filter fun a : Fin n → Fin d => pred j a) ⊆
            Finset.univ.filter (fun a : Fin n → Fin d => W j / 3 ≤ ∑ i : Fin n, Z i (a i)) := by
          intro a ha
          have hacc : wordDiv D_reg (center x j) x - W j / 2 ≤ ∑ i : Fin n, v_loc i (a i) :=
            (Finset.mem_filter.mp ha).2
          have hsum_eq : ∑ i : Fin n, Z i (a i) = (∑ i : Fin n, v_loc i (a i)) -
              (wordDiv D_reg (center x j) y - wordDiv D_reg x y) := by
            simp only [Z, μ_g, Finset.sum_sub_distrib, wordDiv]
          have hD_yx_ge : W j ≤ wordDiv D_reg x y := by
            calc
              W j ≤ wordDistSq h_reg y x := hsep_W
              _ ≤ wordDiv D_reg x y := Finset.sum_le_sum fun i _ => by
                    have h := quantumKL_ge_hellingerSq (ρreg (y i)) (ρreg (x i)) (heig_pos _) (heig_pos _)
                    rwa [← quantumHellinger_sq_eq] at h
          have hbin_y : wordDiv D_reg (center x j) y ≤ wordDiv D_reg (center x j) x + 1 := by
            linarith [neg_abs_le (wordDiv D_reg (center x j) x - wordDiv D_reg (center x j) y), hbin_le]
          have hW_ge6 : 6 ≤ W j := by
            have hgt := hR_gt j
            have hL11 : (100 : ℝ) ≤ L ^ 11 := by
              have : (100 : ℝ) ^ 11 ≤ L ^ 11 := pow_le_pow_left₀ (by norm_num) (by linarith) 11
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 100) 10]
            have hW_gt : 2 * L ^ 11 * s < W j := by
              simp only [W]
              calc
                2 * L ^ 11 * s = L ^ 3 * Real.sqrt s * (2 * L ^ 8 * Real.sqrt s) := by
                  have : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
                  calc
                    2 * L ^ 11 * s = 2 * L ^ 11 * (Real.sqrt s * Real.sqrt s) := by rw [this]
                    _ = L ^ 3 * Real.sqrt s * (2 * L ^ 8 * Real.sqrt s) := by ring
                _ < L ^ 3 * Real.sqrt s * treeRadius n s L j.1 := mul_lt_mul_of_pos_left hgt (by positivity)
            nlinarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by linarith⟩
        have hsum_le : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin d => pred j a), ∏ i, p_loc i (a i) ≤
            ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin d => W j / 3 ≤ ∑ i, Z i (a i)), ∏ i, p_loc i (a i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => Finset.prod_nonneg fun i _ => hp0 i (a i)
        have htail := finite_prod_bernstein_tail p_loc hp0 hp1 Z
          (by positivity : 0 < 4 * C₁ * L)
          (by positivity : 0 < 64 * (C₁ * L) ^ 2 * treeRadius n s L j.1 ^ 2)
          (by positivity : 0 < W j / 3)
          hZ_bd hZ_mean hZ_var
        exact le_trans (le_trans hsum_le htail) (hbern_le_ε j)
      have hcut := hQ_err2 (tensorProdMat (fun i => (ρreg (y i)).mat))
        (tensorProdMat_posSemidef fun i => (ρreg (y i)).posSemidef)
        (tensorProdMat_trace_one fun i => ρreg (y i)) j
      have hsqrt_le : Real.sqrt ((tensorProdMat (fun i => (ρreg (y i)).mat) * Q).trace.re) ≤
          2 * Real.sqrt (Real.sqrt ε) := by
        have h1 : Real.sqrt ((tensorProdMat (fun i => (ρreg (y i)).mat) * P j).trace.re) ≤ Real.sqrt ε :=
          Real.sqrt_le_sqrt hPj_le
        have h2 : Real.sqrt ε ≤ Real.sqrt (Real.sqrt ε) := by
          have hle : Real.sqrt ε ≤ 1 := by
            simpa using Real.sqrt_le_sqrt hε_le1
          have hsq : ε ≤ Real.sqrt ε := by
            have := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg ε)
            rwa [Real.mul_self_sqrt hε_pos.le, mul_one] at this
          exact Real.sqrt_le_sqrt hsq
        linarith
      have htr_nn : 0 ≤ (tensorProdMat (fun i => (ρreg (y i)).mat) * Q).trace.re :=
        (trace_mul_posSemidef_nonneg (tensorProdMat_posSemidef fun i => (ρreg (y i)).posSemidef) hQ_psd).1
      have hsq_bound : (tensorProdMat (fun i => (ρreg (y i)).mat) * Q).trace.re ≤ 4 * Real.sqrt ε := by
        have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
        rw [Real.mul_self_sqrt htr_nn] at h1
        have h2 : (2 * Real.sqrt (Real.sqrt ε)) * (2 * Real.sqrt (Real.sqrt ε)) = 4 * Real.sqrt ε := by
          calc
            (2 * Real.sqrt (Real.sqrt ε)) * (2 * Real.sqrt (Real.sqrt ε))
              = 4 * (Real.sqrt (Real.sqrt ε) * Real.sqrt (Real.sqrt ε)) := by ring
            _ = 4 * Real.sqrt ε := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg ε)]
        linarith
      have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
      nlinarith [Real.sqrt_nonneg ε]
  -- Package into a `QuantumIdCode` indexed by `Fin codeWords.card`!
  let e := codeWords.equivFin
  choose Qfn hQfn_psd h1Qfn_psd hQfn_err1 hQfn_err2 using fun (k : Fin codeWords.card) =>
    hex_Q (e.symm k).1 (e.symm k).2
  let C : QuantumIdCode ρ n codeWords.card (Real.exp (-s - η)) (Real.exp (-s - η)) :=
    { code := fun k => (e.symm k).1
      test := Qfn
      test_pos := hQfn_psd
      test_le_one := h1Qfn_psd
      err1 := fun k => by
        have htr := quantum_tensorProd_transfer hd hα_pos.le hα_lt1 (fun i => ρ ((e.symm k).1 i))
          (1 - Qfn k) (h1Qfn_psd k)
        exact le_trans htr (le_trans (mul_le_mul_of_nonneg_left (hQfn_err1 k) (by positivity)) hfinal_err)
      err2 := fun k l hne => by
        have htr := quantum_tensorProd_transfer hd hα_pos.le hα_lt1 (fun i => ρ ((e.symm l).1 i))
          (Qfn k) (hQfn_psd k)
        have hne_w : (e.symm l).1 ≠ (e.symm k).1 := fun heq => hne (e.symm.injective (Subtype.ext heq))
        have hreg := hQfn_err2 k (e.symm l).1 (e.symm l).2 hne_w
        exact le_trans htr (le_trans (mul_le_mul_of_nonneg_left hreg (by positivity)) hfinal_err) }
  exact ⟨codeWords.card, C, Finset.card_pos.mpr hcw_ne,
    fun k i => hcw_sub (e.symm k).1 (e.symm k).2 i, hlog_ret⟩

end QuantumAchievability

end InfoTheory.PaperProofs.IdentificationEntropy
