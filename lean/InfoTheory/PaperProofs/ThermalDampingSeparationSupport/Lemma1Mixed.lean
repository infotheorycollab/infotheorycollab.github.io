import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi

/-!
# Lemma 1 (`lem:mixed`): Mixed Witness at Each Finite-Block First Zero

Proves Lemma 1 of the paper directly on `Thresholds.gammaN` and `Core.coherentInfoN`:
for every `n ≥ 1` and `p ∈ (0, 1/2]`, at `g = gammaN n p` there exists a **mixed** density
matrix `ρ : DensityMatrix (2 ^ n)` (largest eigenvalue `< 1`) with `coherentInfoN (gadcCh g p) n ρ = 0`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter
open InfoTheory.PaperProofs.QubitUnboundedHorizon
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.FiniteBlockOrdering

/-! ### 1. Basic Spectral & Pure-State Lemmas -/

/-- Permutation matrix `P_e` with `(P_e)_{i, j} = 1` iff `e j = i`. -/
def permMat {d : ℕ} (e : Fin d ≃ Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if e j = i then 1 else 0

theorem permMat_conjTranspose_mul {d : ℕ} (e : Fin d ≃ Fin d) :
    (permMat e)ᴴ * permMat e = 1 := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : e j ≠ e i := fun h => hij (e.injective h.symm)
      simp [hij, hne]
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMat_mul_conjTranspose {d : ℕ} (e : Fin d ≃ Fin d) :
    permMat e * (permMat e)ᴴ = 1 := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro x _ hx
    have hne : e x ≠ i := fun h => hx (e.injective (by simp [h]))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `Real.log 2 * negPLogP t = negMulLog t` for `0 ≤ t`. -/
theorem log2_mul_negPLogP_eq {t : ℝ} (ht : 0 ≤ t) :
    Real.log 2 * negPLogP t = negMulLog t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [negPLogP, negMulLog]
  · unfold negPLogP log2 negMulLog
    rw [if_neg (not_le.mpr hpos)]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]

/-- `Real.log 2 * matEntropy M = ∑ k, negMulLog (sortedEigvals hM k)` for PSD `M`. -/
theorem log2_mul_matEntropy_eq_sum_negMulLog {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) :
    Real.log 2 * matEntropy M = ∑ k : Fin d, negMulLog (sortedEigvals hM.isHermitian k) := by
  rw [matEntropy_eq_sum_sortedEigvals hM.isHermitian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact log2_mul_negPLogP_eq (hM.eigenvalues_nonneg _)

/-- For a PSD matrix `M` with `Tr M = 1`, `frobNorm M ≤ 1`. -/
theorem frobNorm_le_one_of_posSemidef_trace_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (htr : M.trace = 1) : frobNorm M ≤ 1 := by
  unfold frobNorm
  rw [Real.sqrt_le_one]
  have hsum : (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) = ((Mᴴ * M).trace).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsum, hM.isHermitian.eq]
  -- `Tr(M^2) = ∑ λ_k^2 ≤ (∑ λ_k)^2 = 1`
  let U : Matrix (Fin d) (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary
  let lam := hM.isHermitian.eigenvalues
  have hU_l : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2)
  have hspec : M = U * Matrix.diagonal (fun a => (lam a : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hM2 : (M * M).trace = ∑ k : Fin d, ((lam k : ℝ) : ℂ) ^ 2 := by
    conv_lhs => rw [hspec]
    have hsimp : Uᴴ * (U * Matrix.diagonal (fun a => (lam a : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun a => (lam a : ℂ)))) =
        Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ) ^ 2) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext a; ring
    have htr2 : (U * Matrix.diagonal (fun a => (lam a : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun a => (lam a : ℂ)) * Uᴴ)).trace =
        (Uᴴ * (U * Matrix.diagonal (fun a => (lam a : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun a => (lam a : ℂ))))).trace := by
      rw [← Matrix.mul_assoc (U * Matrix.diagonal (fun a => (lam a : ℂ)) * Uᴴ)
          (U * Matrix.diagonal (fun a => (lam a : ℂ))) Uᴴ,
        Matrix.trace_mul_cycle, Matrix.mul_assoc]
    rw [htr2, hsimp, Matrix.trace_diagonal]
  rw [hM2]
  have hre : (∑ k : Fin d, ((lam k : ℝ) : ℂ) ^ 2).re = ∑ k : Fin d, (lam k) ^ 2 := by
    simp [sq]
  rw [hre]
  have hsum_lam : ∑ k : Fin d, lam k = 1 := by
    have h := hM.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h
    exact Complex.ofReal_injective (by simpa [lam, Complex.ofReal_sum] using h.symm)
  have hle : ∑ k : Fin d, (lam k) ^ 2 ≤ (∑ k : Fin d, lam k) ^ 2 := by
    have hnonneg : ∀ k : Fin d, 0 ≤ lam k := hM.eigenvalues_nonneg
    have hterm : ∀ k : Fin d, (lam k) ^ 2 ≤ lam k * (∑ j : Fin d, lam j) := fun k => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ k)) (hnonneg k)
    calc ∑ k, (lam k) ^ 2
        ≤ ∑ k, lam k * (∑ j, lam j) := Finset.sum_le_sum fun k _ => hterm k
      _ = (∑ k, lam k) * (∑ j, lam j) := (Finset.sum_mul _ _ _).symm
      _ = (∑ k, lam k) ^ 2 := (sq _).symm
  rw [hsum_lam, one_pow] at hle
  exact hle

/-- Triangle inequality for `frobNorm` on weighted sums of differences. -/
theorem frobNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  unfold frobNorm
  have hnnA : 0 ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) := Real.sqrt_nonneg _
  have hnnB : 0 ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) := Real.sqrt_nonneg _
  have hcs : (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖) ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) * (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    simpa only [Fintype.sum_prod_type] using h
  have hcs' : ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖ ≤
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) *
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2) := by
    have h1 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hsq : (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖) ^ 2 ≤
        (Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) *
         Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hcs
    nlinarith [mul_nonneg hnnA hnnB]
  rw [Real.sqrt_le_left (add_nonneg hnnA hnnB)]
  calc ∑ i : Fin d, ∑ j : Fin d, ‖(A + B) i j‖ ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin d, (‖A i j‖ + ‖B i j‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.add_apply]
        have htri := norm_add_le (A i j) (B i j)
        nlinarith [norm_nonneg (A i j + B i j)]
    _ = (∑ i, ∑ j, ‖A i j‖ ^ 2) + 2 * (∑ i, ∑ j, ‖A i j‖ * ‖B i j‖) + (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
        have h2 : ∑ i : Fin d, ∑ j : Fin d, 2 * ‖A i j‖ * ‖B i j‖ =
            2 * ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [add_sq, Finset.sum_add_distrib]
        linarith
    _ ≤ (Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) + Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        linarith

theorem frobNorm_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm ((c : ℂ) • A) = |c| * frobNorm A := by
  unfold frobNorm
  have h : (∑ i : Fin d, ∑ j : Fin d, ‖((c : ℂ) • A) i j‖ ^ 2) =
      c ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.smul_apply, Complex.norm_real, mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem frobNorm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : frobNorm (-A) = frobNorm A := by
  unfold frobNorm
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp

theorem frobNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, frobNorm, Matrix.zero_apply, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, Real.sqrt_zero, le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have htri := frobNorm_add_le (f a) (∑ i ∈ s, f i)
    linarith

theorem permMat_mul_diagonal_mul_conjTranspose {d : ℕ} (σ : Equiv.Perm (Fin d)) (f : Fin d → ℂ) :
    permMat σ * Matrix.diagonal (fun k => f (σ k)) * (permMat σ)ᴴ = Matrix.diagonal f := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · rw [Finset.sum_eq_single (σ.symm j)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have hne : σ b ≠ j := fun h => hb (by rw [← h]; simp)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If a density matrix `ρ` is pure (`sortedEigvals ρ 0 = 1`), its coherent information is `0`. -/
theorem coherentInfoN_pure_eq_zero {d_in d_out : ℕ} (N : QuantumChannel d_in d_out) (n : ℕ)
    (ρ : DensityMatrix (d_in ^ n)) (h0 : 0 < d_in ^ n)
    (hpure : sortedEigvals ρ.posSemidef.isHermitian ⟨0, h0⟩ = 1) :
    coherentInfoN N n ρ = 0 := by
  let hH := ρ.posSemidef.isHermitian
  let σp := sortPerm hH
  let lam := sortedEigvals hH
  have hsum : ∑ k : Fin (d_in ^ n), lam k = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [ρ.trace_one] at htr
    have h1 : ∑ k : Fin (d_in ^ n), hH.eigenvalues k = 1 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using htr.symm)
    simpa [lam, sortedEigvals, σp] using (Equiv.sum_comp σp hH.eigenvalues).trans h1
  have hzero : ∀ k : Fin (d_in ^ n), k ≠ ⟨0, h0⟩ → lam k = 0 := by
    intro k hk
    have hnn : ∀ j : Fin (d_in ^ n), 0 ≤ lam j := fun j => ρ.posSemidef.eigenvalues_nonneg _
    have hsub : ∑ j ∈ Finset.univ.erase ⟨0, h0⟩, lam j = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ (⟨0, h0⟩ : Fin (d_in ^ n)))
      linarith
    have hmem : k ∈ Finset.univ.erase ⟨0, h0⟩ := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
    exact le_antisymm (hsub ▸ Finset.single_le_sum (fun j _ => hnn j) hmem) (hnn k)
  -- Take `X = U * diag(√lam)` where columns of `U` are sorted eigenvectors.
  -- Since only column `0` of `X` is nonzero, `jointState` is supported on block `(0, ·)`.
  let U : Matrix (Fin (d_in ^ n)) (Fin (d_in ^ n)) ℂ :=
    hH.eigenvectorUnitary.1 * permMat σp
  have hU_l : Uᴴ * U = 1 := by
    have h1 : hH.eigenvectorUnitary.1ᴴ * hH.eigenvectorUnitary.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc hH.eigenvectorUnitary.1ᴴ,
      h1, Matrix.one_mul, permMat_conjTranspose_mul]
  let X : Matrix (Fin (d_in ^ n)) (Fin (d_in ^ n)) ℂ :=
    U * Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ))
  have hX : ρ.mat = X * Xᴴ := by
    have hspec : ρ.mat = hH.eigenvectorUnitary.1 *
        Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) *
        hH.eigenvectorUnitary.1ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    have hperm : permMat σp * Matrix.diagonal (fun k => (lam k : ℂ)) * (permMat σp)ᴴ =
        Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) :=
      permMat_mul_diagonal_mul_conjTranspose σp (fun a => (hH.eigenvalues a : ℂ))
    have hsq : Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ)) *
        (Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ)))ᴴ =
        Matrix.diagonal (fun k => (lam k : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; funext k
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt (ρ.posSemidef.eigenvalues_nonneg _)
    dsimp only [X, U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc ρ.mat
        = hH.eigenvectorUnitary.1 *
            (permMat σp * Matrix.diagonal (fun k => (lam k : ℂ)) * (permMat σp)ᴴ) *
            hH.eigenvectorUnitary.1ᴴ := by rw [hperm]; exact hspec
      _ = hH.eigenvectorUnitary.1 * permMat σp *
            Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ)) *
            ((Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ)))ᴴ *
             ((permMat σp)ᴴ * hH.eigenvectorUnitary.1ᴴ)) := by
          rw [← hsq]; simp only [Matrix.mul_assoc]
  rw [coherentInfoN_eq_famInfo N n ρ X hX]
  unfold famInfo
  -- `jointState (krausN N n) X` is `E_{0,0} ⊗ partialTraceA (jointState (krausN N n) X)`!
  have hcol0 : ∀ (a r : Fin (d_in ^ n)), r ≠ ⟨0, h0⟩ → X a r = 0 := by
    intro a r hr
    simp only [X, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hzero r hr, Real.sqrt_zero,
      Complex.ofReal_zero, mul_zero]
  let ω := jointState (krausN N n) X
  let ωB := partialTraceA ω
  have hω_eq : ω = kronMat (Matrix.of fun r₁ r₂ : Fin (d_in ^ n) =>
      if r₁ = ⟨0, h0⟩ ∧ r₂ = ⟨0, h0⟩ then (1 : ℂ) else 0) ωB := by
    ext i j
    obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply]
    by_cases hr : r₁ = ⟨0, h0⟩ ∧ r₂ = ⟨0, h0⟩
    · rcases hr with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, one_mul]
      dsimp only [ωB, partialTraceA]
      rw [Matrix.of_apply, Finset.sum_eq_single (⟨0, h0⟩ : Fin (d_in ^ n))]
      · congr 1 <;> (ext; simp [finProdFinEquiv_apply_val])
      · intro r _ hr0
        dsimp only [ω, jointState]
        simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecR,
          Equiv.symm_apply_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hkx : (krausN N n k * X) b₁ r = 0 := by
          simp only [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun a _ => by rw [hcol0 a r hr0, mul_zero]
        have hidx1 : (⟨r.1 * d_out ^ n + b₁.1, by
            calc r.1 * d_out ^ n + b₁.1 < r.1 * d_out ^ n + d_out ^ n := Nat.add_lt_add_left b₁.2 _
              _ = (r.1 + 1) * d_out ^ n := by ring
              _ ≤ d_in ^ n * d_out ^ n := Nat.mul_le_mul_right _ r.2⟩ : Fin (d_in ^ n * d_out ^ n)) =
            finProdFinEquiv (r, b₁) := by ext; simp [finProdFinEquiv_apply_val]; ring
        rw [hidx1, Equiv.symm_apply_apply]; simp [hkx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hr, ↓reduceIte, zero_mul]
      dsimp only [ω, jointState]
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecR,
        Equiv.symm_apply_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : r₁ = ⟨0, h0⟩
      · have h2 : r₂ ≠ ⟨0, h0⟩ := fun h => hr ⟨h1, h⟩
        have hkx : (krausN N n k * X) b₂ r₂ = 0 := by
          simp only [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun a _ => by rw [hcol0 a r₂ h2, mul_zero]
        simp [hkx]
      · have hkx : (krausN N n k * X) b₁ r₁ = 0 := by
          simp only [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun a _ => by rw [hcol0 a r₁ h1, mul_zero]
        simp [hkx]
  have hE0_psd : (Matrix.of fun r₁ r₂ : Fin (d_in ^ n) =>
      if r₁ = ⟨0, h0⟩ ∧ r₂ = ⟨0, h0⟩ then (1 : ℂ) else 0).PosSemidef := by
    have hdiag : (Matrix.of fun r₁ r₂ : Fin (d_in ^ n) =>
        if r₁ = ⟨0, h0⟩ ∧ r₂ = ⟨0, h0⟩ then (1 : ℂ) else 0) =
        Matrix.diagonal (fun r : Fin (d_in ^ n) => if r = ⟨0, h0⟩ then (1 : ℂ) else 0) := by
      ext i j; simp only [Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hi : i = ⟨0, h0⟩ <;> by_cases hj : j = ⟨0, h0⟩ <;> by_cases hij : i = j <;>
        simp_all
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun r => by split_ifs <;> simp
  have hE0_tr : (Matrix.of fun r₁ r₂ : Fin (d_in ^ n) =>
      if r₁ = ⟨0, h0⟩ ∧ r₂ = ⟨0, h0⟩ then (1 : ℂ) else 0).trace = 1 := by
    simp [Matrix.trace, Matrix.diag]
  have hE0_ent : matEntropy (Matrix.of fun r₁ r₂ : Fin (d_in ^ n) =>
      if r₁ = ⟨0, h0⟩ ∧ r₂ = ⟨0, h0⟩ then (1 : ℂ) else 0) = 0 := by
    have hdiag : (Matrix.of fun r₁ r₂ : Fin (d_in ^ n) =>
        if r₁ = ⟨0, h0⟩ ∧ r₂ = ⟨0, h0⟩ then (1 : ℂ) else 0) =
        Matrix.diagonal (fun r : Fin (d_in ^ n) => ((if r = ⟨0, h0⟩ then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
      ext i j; simp only [Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hi : i = ⟨0, h0⟩ <;> by_cases hj : j = ⟨0, h0⟩ <;> by_cases hij : i = j <;>
        simp_all
    rw [hdiag, matEntropy_diag_real]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r = ⟨0, h0⟩
    · subst hr; simp [negPLogP, log2]
    · simp [hr, negPLogP]
  have hωB_psd : ωB.PosSemidef := partialTraceA_posSemidef (jointState_posSemidef _ _)
  have hωB_tr : ωB.trace = 1 := by
    rw [partialTraceA_trace, jointState_trace _ _ (krausN_complete N n), ← hX, ρ.trace_one]
  change matEntropy ωB - matEntropy ω = 0
  rw [hω_eq, matEntropy_kronMat hE0_psd hE0_tr hωB_psd hωB_tr, hE0_ent, zero_add, sub_self]

/-! ### 2. `n`-Fold Choi Lower Bound for `𝒜_{g,p}^{⊗ n}` -/

/-- `gadcChoi g p` matches `∑_k (gadcKraus g p k)_{b₁, a₁} star((gadcKraus g p k)_{b₂, a₂})`. -/
theorem gadcChoi_eq_kraus_sum {g p : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a₁ b₁ a₂ b₂ : Fin 2) :
    gadcChoi g p (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) =
      ∑ k : Fin 4, gadcKraus g p k b₁ a₁ * star (gadcKraus g p k b₂ a₂) := by
  -- Use `gadc_applyMat` on `E_{a₁, a₂}`!
  have h1g : 0 ≤ 1 - g := by linarith
  have h1p : 0 ≤ 1 - p := by linarith
  have hgp : 0 ≤ g * p := mul_nonneg hg0 hp0
  have hg1p : 0 ≤ g * (1 - p) := mul_nonneg hg0 h1p
  have hs1p : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1p
  have hsp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hs1g : ((Real.sqrt (1 - g) : ℝ) : ℂ) * ((Real.sqrt (1 - g) : ℝ) : ℂ) = ((1 - g : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1g
  have hsgp : ((Real.sqrt (g * p) : ℝ) : ℂ) * ((Real.sqrt (g * p) : ℝ) : ℂ) = ((g * p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hgp
  have hsg1p : ((Real.sqrt (g * (1 - p)) : ℝ) : ℂ) * ((Real.sqrt (g * (1 - p)) : ℝ) : ℂ) =
      ((g * (1 - p) : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hg1p
  push_cast at hs1p hsp hs1g hsgp hsg1p
  have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := rfl
  have h01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := rfl
  have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) := rfl
  have h11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := rfl
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [gadcChoi, Fin.sum_univ_four, gadcKraus, gadcE0, gadcE1, gadcE2, gadcE3,
      h00, h01, h10, h11]
  · linear_combination -hs1p - ((Real.sqrt (1 - g) : ℂ) ^ 2) * hsp - (p : ℂ) * hs1g
  · linear_combination -((Real.sqrt (1 - g) : ℂ) * (hs1p + hsp))
  · linear_combination -hsgp
  · linear_combination -hsg1p
  · linear_combination -((Real.sqrt (1 - g) : ℂ) * (hs1p + hsp))
  · linear_combination -hsp - ((Real.sqrt (1 - g) : ℂ) ^ 2) * hs1p - (1 - (p : ℂ)) * hs1g

/-- Kronecker product of two PSD matrices `A ≥ B ≥ 0` and `C ≥ D ≥ 0` satisfies `A ⊗ C ≥ B ⊗ D`. -/
theorem kronMat_sub_posSemidef {d₁ d₂ : ℕ}
    {A B : Matrix (Fin d₁) (Fin d₁) ℂ} {C D : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hAB : (A - B).PosSemidef) (hCD : (C - D).PosSemidef) :
    (kronMat A C - kronMat B D).PosSemidef := by
  have heq : kronMat A C - kronMat B D = kronMat (A - B) C + kronMat B (C - D) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, kronMat_eq_reindex, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply]
    ring
  rw [heq]
  exact (kronMat_posSemidef hAB hC).add (kronMat_posSemidef hB hCD)

/-- `n`-fold Choi lower bound: if `g ∈ [g_lo, 1)` with `0 < g_lo` and `0 < p < 1`, then for
`ε₀ = min (min (g_lo * p) (g_lo * (1 - p))) (g_lo ^ 2 * p * (1 - p) / 2) > 0`,
`jointState (krausN (gadcCh g p) n) X - ε₀^n • (Xᵀ * (Xᵀ)ᴴ ⊗ I_{2^n})` is PSD. -/
theorem jointState_ge_depolarizing {g_lo g p : ℝ} (hglo : 0 < g_lo) (hg_ge : g_lo ≤ g)
    (hg1 : g < 1) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    let ε₀ := min (min (g_lo * p) (g_lo * (1 - p))) (g_lo ^ 2 * p * (1 - p) / 2)
    0 < ε₀ ∧
    (jointState (krausN (gadcCh g p) n) X -
      ((ε₀ ^ n : ℝ) : ℂ) • kronMat (Xᵀ * (Xᵀ)ᴴ) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).PosSemidef := by
  intro ε₀
  have hg0 : 0 < g := lt_of_lt_of_le hglo hg_ge
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min (mul_pos hglo hp0) (mul_pos hglo (by linarith)))
    (by positivity)
  have hε₁ := gadcChoi_sub_smul_posSemidef hg0 hg1 hp0 hp1
  set ε₁ := min (min (g * p) (g * (1 - p))) (g ^ 2 * p * (1 - p) / 2)
  have hε_le : ε₀ ≤ ε₁ := by
    apply le_min
    · apply le_min
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by nlinarith)
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by
        have hsq : g_lo ^ 2 ≤ g ^ 2 := by nlinarith
        have hP : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
        nlinarith)
  have hJ1 : (gadcChoi g p - (ε₀ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef := by
    have heq : gadcChoi g p - (ε₀ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        (gadcChoi g p - (ε₁ : ℂ) • 1) + ((ε₁ - ε₀ : ℝ) : ℂ) • 1 := by
      ext i j; simp; ring
    rw [heq]
    exact hε₁.2.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith : 0 ≤ ε₁ - ε₀)))
  have hJ1_psd : (gadcChoi g p).PosSemidef := by
    have heq : gadcChoi g p = (gadcChoi g p - (ε₀ : ℂ) • 1) + (ε₀ : ℂ) • 1 := by simp
    rw [heq]
    exact hJ1.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hε₀_pos.le))
  -- Induct to get `kronPowerMat m (fun _ => gadcChoi g p) - ε₀^m • 1 ≥ 0`
  have hJn_all : ∀ m : ℕ, (kronPowerMat m (fun _ => gadcChoi g p) -
      ((ε₀ ^ m : ℝ) : ℂ) • (1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℂ)).PosSemidef := by
    intro m
    induction m with
    | zero =>
      have h0 : kronPowerMat 0 (fun _ => gadcChoi g p) -
          ((ε₀ ^ 0 : ℝ) : ℂ) • (1 : Matrix (Fin (4 ^ 0)) (Fin (4 ^ 0)) ℂ) = 0 := by
        ext i j; fin_cases i; fin_cases j; simp [kronPowerMat]
      rw [h0]; exact Matrix.PosSemidef.zero
    | succ m ih =>
      have h1_pow : ((ε₀ ^ (m + 1) : ℝ) : ℂ) • (1 : Matrix (Fin (4 ^ m * 4)) (Fin (4 ^ m * 4)) ℂ) =
          kronMat (((ε₀ ^ m : ℝ) : ℂ) • (1 : Matrix (Fin (4 ^ m)) (Fin (4 ^ m)) ℂ))
            ((ε₀ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
        ext i j
        obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
        obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
        rw [Matrix.smul_apply, Matrix.one_apply, kronMat_eq_reindex, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
        by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2, pow_succ]
      change (kronMat (kronPowerMat m fun _ => gadcChoi g p) (gadcChoi g p) -
        ((ε₀ ^ (m + 1) : ℝ) : ℂ) • (1 : Matrix (Fin (4 ^ m * 4)) (Fin (4 ^ m * 4)) ℂ)).PosSemidef
      rw [h1_pow]
      exact kronMat_sub_posSemidef
        (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity : 0 ≤ ε₀ ^ m)))
        hJ1_psd ih hJ1
  have hJn := hJn_all n
  -- Reindex `4 ^ n` to `2 ^ n * 2 ^ n` via `eChoi`
  let eChoi : Fin (2 ^ n * 2 ^ n) ≃ Fin (4 ^ n) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (bigEndianEquiv 2 n).symm (bigEndianEquiv 2 n).symm).trans
        ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
          ((Equiv.piCongrRight fun _ => finProdFinEquiv).trans
            (bigEndianEquiv 4 n))))
  let choiN : Matrix (Fin (2 ^ n * 2 ^ n)) (Fin (2 ^ n * 2 ^ n)) ℂ :=
    (kronPowerMat n (fun _ => gadcChoi g p)).submatrix eChoi eChoi
  have hchoiN_ge : (choiN - ((ε₀ ^ n : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n * 2 ^ n)) (Fin (2 ^ n * 2 ^ n)) ℂ)).PosSemidef := by
    have hsub : choiN - ((ε₀ ^ n : ℝ) : ℂ) • 1 =
        (kronPowerMat n (fun _ => gadcChoi g p) - ((ε₀ ^ n : ℝ) : ℂ) • 1).submatrix eChoi eChoi := by
      ext i j
      simp only [choiN, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, eChoi.injective.eq_iff]
    rw [hsub]
    exact hJn.submatrix eChoi
  -- Express `jointState (krausN (gadcCh g p) n) X = M * choiN * Mᴴ` with `M = Xᵀ ⊗ I`!
  let M : Matrix (Fin (2 ^ n * 2 ^ n)) (Fin (2 ^ n * 2 ^ n)) ℂ :=
    kronMat Xᵀ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hjoint_eq : jointState (krausN (gadcCh g p) n) X = M * choiN * Mᴴ := by
    ext i j
    obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [gadcCh_eq hg0.le hg1.le hp0.le hp1.le]
    -- Expand `M * choiN * Mᴴ` at `(r₁, b₁), (r₂, b₂)`
    have hM_mul : (M * choiN * Mᴴ) (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) =
        ∑ a₁ : Fin (2 ^ n), ∑ a₂ : Fin (2 ^ n),
          X a₁ r₁ * choiN (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) * star (X a₂ r₂) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      have h1 : ∀ a₂ c₂ : Fin (2 ^ n),
          (∑ x : Fin (2 ^ n * 2 ^ n),
            M (finProdFinEquiv (r₁, b₁)) x * choiN x (finProdFinEquiv (a₂, c₂))) *
          star (M (finProdFinEquiv (r₂, b₂)) (finProdFinEquiv (a₂, c₂))) =
          if c₂ = b₂ then
            (∑ a₁ : Fin (2 ^ n), X a₁ r₁ * choiN (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))) *
              star (X a₂ r₂)
          else 0 := fun a₂ c₂ => by
        dsimp only [M]
        simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply]
        by_cases hc : c₂ = b₂
        · subst hc
          simp only [↓reduceIte, mul_one]
          congr 1
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          simp only [kronMat_eq_reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          have h2 : ∀ c₁ : Fin (2 ^ n),
              X a₁ r₁ * (if b₁ = c₁ then (1 : ℂ) else 0) * choiN (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (a₂, c₂)) =
              if c₁ = b₁ then X a₁ r₁ * choiN (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, c₂)) else 0 := fun c₁ => by
            by_cases h : c₁ = b₁
            · subst h; simp
            · simp [h, Ne.symm h]
          simp_rw [h2]; simp
        · simp [hc, Ne.symm hc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h3 : ∀ c₂ : Fin (2 ^ n),
          (∑ a₂ : Fin (2 ^ n), if c₂ = b₂ then
            (∑ a₁ : Fin (2 ^ n), X a₁ r₁ * choiN (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))) *
              star (X a₂ r₂) else 0) =
          if c₂ = b₂ then ∑ a₂ : Fin (2 ^ n),
            (∑ a₁ : Fin (2 ^ n), X a₁ r₁ * choiN (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))) *
              star (X a₂ r₂) else 0 := fun c₂ => by
        by_cases hc : c₂ = b₂
        · subst hc; simp
        · simp [hc]
      simp_rw [h3]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hM_mul]
    -- Show `choiN (a₁, b₁) (a₂, b₂) = ∑ k, krausN k b₁ a₁ * star (krausN k b₂ a₂)`
    have hchoi_entry : ∀ a₁ a₂ : Fin (2 ^ n),
        choiN (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) =
        ∑ k : Fin n → Fin 4,
          krausN (gadcChannel g p hg0.le hg1.le hp0.le hp1.le) n k b₁ a₁ *
          star (krausN (gadcChannel g p hg0.le hg1.le hp0.le hp1.le) n k b₂ a₂) := by
      intro a₁ a₂
      dsimp only [choiN, Matrix.submatrix_apply, eChoi]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply]
      rw [kronPowerMat_bigEndian]
      change (∏ i : Fin n, gadcChoi g p
        (finProdFinEquiv ((bigEndianEquiv 2 n).symm a₁ i, (bigEndianEquiv 2 n).symm b₁ i))
        (finProdFinEquiv ((bigEndianEquiv 2 n).symm a₂ i, (bigEndianEquiv 2 n).symm b₂ i))) = _
      simp_rw [gadcChoi_eq_kraus_sum hg0.le hg1.le hp0.le hp1.le]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_mul_distrib, ← star_prod]
      unfold krausN
      congr 1
      · rw [← (bigEndianEquiv 2 n).apply_symm_apply b₁, ← (bigEndianEquiv 2 n).apply_symm_apply a₁,
          kronPowerMat_bigEndian]
        simp only [Equiv.symm_apply_apply]; rfl
      · congr 1
        rw [← (bigEndianEquiv 2 n).apply_symm_apply b₂, ← (bigEndianEquiv 2 n).apply_symm_apply a₂,
          kronPowerMat_bigEndian]
        simp only [Equiv.symm_apply_apply]; rfl
    simp_rw [hchoi_entry]
    unfold jointState
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, vecR,
      Equiv.symm_apply_apply, Matrix.mul_apply, star_sum, star_mul']
    -- Swap sums between `k` and `(a₁, a₂)`
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  refine ⟨hε₀_pos, ?_⟩
  have hM_one : M * (((ε₀ ^ n : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n * 2 ^ n)) (Fin (2 ^ n * 2 ^ n)) ℂ)) * Mᴴ =
      ((ε₀ ^ n : ℝ) : ℂ) • kronMat (Xᵀ * (Xᵀ)ᴴ) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    congr 1
    dsimp only [M]
    rw [Bridge.kronMat_conjTranspose, Bridge.kronMat_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [hjoint_eq, ← hM_one, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact hchoiN_ge.mul_mul_conjTranspose_same M

/-! ### 3. Uniform Near-Purity Exclusion and Lemma 1 -/

/-- Sorted eigenvalues of `Matrix.diagonal lam ⊗ I_d` where `lam : Fin d → ℝ` is antitone. -/
theorem sortedEigvals_diag_kron_one {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) (hanti : Antitone lam) :
    let A : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
      kronMat (Matrix.diagonal (fun i => (lam i : ℂ))) (1 : Matrix (Fin d) (Fin d) ℂ)
    ∀ (hA : A.IsHermitian) (k : Fin (d * d)),
      sortedEigvals hA k = lam (finProdFinEquiv.symm k).1 := by
  intro A hA
  -- `A` is literally `Matrix.diagonal (fun k => (lam (finProdFinEquiv.symm k).1 : ℂ))`!
  have hAdiag : A = Matrix.diagonal (fun k : Fin (d * d) => (lam (finProdFinEquiv.symm k).1 : ℂ)) := by
    ext i j
    simp only [A, kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      split_ifs with h1 h2
      · exfalso
        exact hij (finProdFinEquiv.symm.injective (Prod.ext h2 h1))
      · rfl
      · rfl
  -- Specifically, `k ↦ lam (finProdFinEquiv.symm k).1` is antitone because `k.1 / d` is monotone!
  have hf_anti : Antitone (fun k : Fin (d * d) => lam (finProdFinEquiv.symm k).1) := by
    intro k₁ k₂ hle
    apply hanti
    change k₁.1 / d ≤ k₂.1 / d
    exact Nat.div_le_div_right hle
  -- Prove equality via Courant–Fischer / `sortedEigval_mono_of_posSemidef`? Even simpler:
  -- The characteristic polynomial / multiset of eigenvalues of `Matrix.diagonal f` equals `f`!
  -- Actually, use `le_sortedEigval_of_subspace` and `exists_subspace_ge_sortedEigval` directly:
  -- For any `k`, on `span {e_j | j ≤ k}` (dim `k+1`), `quadForm A v ≥ f k * sqNorm v`, so `f k ≤ sortedEigvals hA k`.
  -- On `span {e_j | j ≥ k}` (dim `d*d - k`), `quadForm A v ≤ f k * sqNorm v`, so `sortedEigvals hA k ≤ f k`!
  intro k
  have hquad : ∀ v : Fin (d * d) → ℂ,
      quadForm A v = ∑ j : Fin (d * d), lam (finProdFinEquiv.symm j).1 * ‖v j‖ ^ 2 := fun v => by
    unfold quadForm
    rw [hAdiag]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : star (v j) * ((lam (finProdFinEquiv.symm j).1 : ℂ) * v j) =
        ((lam (finProdFinEquiv.symm j).1 * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
      have hnv : star (v j) * v j = ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      rw [← mul_assoc, mul_comm (star (v j)), mul_assoc, hnv]; push_cast; ring
    rw [hmul, Complex.ofReal_re]
  apply le_antisymm
  · -- Upper bound `sortedEigvals hA k ≤ f k` using `exists_subspace_ge_sortedEigval hA k`
    -- intersected with `W = {v | ∀ j < k, v j = 0}` (dim `d*d - k`).
    obtain ⟨U, hUdim, hUge⟩ := exists_subspace_ge_sortedEigval hA k
    let W : Submodule ℂ (Fin (d * d) → ℂ) :=
      { carrier := {v | ∀ j : Fin (d * d), j < k → v j = 0}
        add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ hv j hj => by simp [hv j hj] }
    have hWdim : Module.finrank ℂ W = d * d - k.1 := by
      let S : Finset (Fin (d * d)) := Finset.univ.filter (fun j => k ≤ j)
      have hcard : S.card = d * d - k.1 := by
        have hcompl : S = Finset.univ \ (Finset.univ.filter (fun j : Fin (d * d) => j < k)) := by
          ext j; simp [S, not_lt]
        have hlt_card : (Finset.univ.filter (fun j : Fin (d * d) => j < k)).card = k.1 := by
          have : Finset.univ.filter (fun j : Fin (d * d) => j < k) =
              (Finset.range k.1).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) k.2⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
            exact ⟨fun hj => ⟨j.1, hj, rfl⟩, fun ⟨m, hm, hmj⟩ => by subst hmj; exact hm⟩
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hlt_card]
      let eW : W ≃ₗ[ℂ] (S → ℂ) :=
        { toFun := fun v j => v.1 j.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun w => ⟨fun j => if h : j ∈ S then w ⟨j, h⟩ else 0, fun j hj => by
            have hnot : j ∉ S := by simp [S, not_le.mpr hj]
            simp [hnot]⟩
          left_inv := fun v => by
            ext j; by_cases h : j ∈ S
            · simp [h]
            · have hlt : j < k := by simp [S] at h; exact h
              simp [h, v.2 j hlt]
          right_inv := fun w => by ext ⟨j, hj⟩; simp [hj] }
      rw [eW.finrank_eq, Module.finrank_pi, Fintype.card_coe, hcard]
    have hinf_pos : 0 < Module.finrank ℂ (U ⊓ W : Submodule ℂ (Fin (d * d) → ℂ)) := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W
      have hsup : Module.finrank ℂ (U ⊔ W : Submodule ℂ (Fin (d * d) → ℂ)) ≤ d * d := by
        simpa [Module.finrank_pi] using Submodule.finrank_le (U ⊔ W)
      omega
    haveI : Nontrivial (U ⊓ W : Submodule ℂ (Fin (d * d) → ℂ)) :=
      Module.nontrivial_of_finrank_pos hinf_pos
    obtain ⟨⟨v, hvU, hvW⟩, hvne⟩ := exists_ne (0 : (U ⊓ W : Submodule ℂ (Fin (d * d) → ℂ)))
    have hv0 : v ≠ 0 := fun h => hvne (Subtype.ext h)
    have hsq_pos : 0 < sqNorm v := sqNorm_pos_of_ne_zero hv0
    have hge := hUge v hvU
    have hle : quadForm A v ≤ lam (finProdFinEquiv.symm k).1 * sqNorm v := by
      rw [hquad v, sqNorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hjk : j < k
      · rw [hvW j hjk]; simp
      · exact mul_le_mul_of_nonneg_right (hf_anti (not_lt.mp hjk)) (sq_nonneg _)
    nlinarith
  · -- Lower bound `f k ≤ sortedEigvals hA k` using `V = {v | ∀ j > k, v j = 0}` (dim `k+1`)
    let V : Submodule ℂ (Fin (d * d) → ℂ) :=
      { carrier := {v | ∀ j : Fin (d * d), k < j → v j = 0}
        add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ hv j hj => by simp [hv j hj] }
    have hVdim : k.1 + 1 ≤ Module.finrank ℂ V := by
      let S : Finset (Fin (d * d)) := Finset.univ.filter (fun j => j ≤ k)
      have hcard : S.card = k.1 + 1 := by
        have : S = (Finset.range (k.1 + 1)).attach.image
            (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) k.2⟩) := by
          ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          exact ⟨fun hj => ⟨j.1, Nat.lt_succ_of_le hj, rfl⟩,
            fun ⟨m, hm, hmj⟩ => by subst hmj; exact Nat.lt_succ_iff.mp hm⟩
        rw [this, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      let eV : V ≃ₗ[ℂ] (S → ℂ) :=
        { toFun := fun v j => v.1 j.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun w => ⟨fun j => if h : j ∈ S then w ⟨j, h⟩ else 0, fun j hj => by
            have hnot : j ∉ S := by simp [S, not_le.mpr hj]
            simp [hnot]⟩
          left_inv := fun v => by
            ext j; by_cases h : j ∈ S
            · simp [h]
            · have hgt : k < j := by simp [S] at h; exact h
              simp [h, v.2 j hgt]
          right_inv := fun w => by ext ⟨j, hj⟩; simp [hj] }
      rw [eV.finrank_eq, Module.finrank_pi, Fintype.card_coe, hcard]
    refine le_sortedEigval_of_subspace hA k V hVdim fun v hv => ?_
    rw [hquad v, sqNorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hjk : k < j
    · rw [hv j hjk]; simp
    · exact mul_le_mul_of_nonneg_right (hf_anti (not_lt.mp hjk)) (sq_nonneg _)

theorem vecMulVec_star_posSemidef {d : ℕ} (u : Fin d → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext a b; simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm], fun v => ?_⟩
  have h1 : star v ⬝ᵥ (Matrix.vecMulVec u (star u)).mulVec v =
      star (∑ b, star (u b) * v b) * (∑ b, star (u b) * v b) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1]; exact star_mul_self_nonneg _

set_option maxHeartbeats 400000 in
/-- **Uniform near-purity exclusion:** for `n ≥ 1`, `0 < p < 1`, and `0 < g_lo < 1`,
there exists `r₀ ∈ (0, 1/2)` such that for every `g ∈ [g_lo, 1)` and every density matrix
`ρ : DensityMatrix (2 ^ n)` with `0 < 1 - sortedEigvals ρ 0 < r₀`,
`coherentInfoN (gadcCh g p) n ρ < 0`. -/
theorem uniform_near_purity_exclusion {n : ℕ} (hn : 0 < n) {p g_lo : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hglo : 0 < g_lo) (hglo1 : g_lo < 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 / 2 ∧
      ∀ g : ℝ, g_lo ≤ g → g < 1 →
        ∀ ρ : DensityMatrix (2 ^ n),
          let r := 1 - sortedEigvals ρ.posSemidef.isHermitian ⟨0, by positivity⟩
          0 < r → r < r₀ →
          coherentInfoN (gadcCh g p) n ρ < 0 := by
  let D : ℕ := 2 ^ n
  have hD_pos : 0 < D := by positivity
  let ε₀ := min (min (g_lo * p) (g_lo * (1 - p))) (g_lo ^ 2 * p * (1 - p) / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min (mul_pos hglo hp0) (mul_pos hglo (by linarith)))
    (by positivity)
  have hε₀_le : ε₀ ≤ 1 := by
    calc ε₀ ≤ g_lo * p := (min_le_left _ _).trans (min_le_left _ _)
      _ ≤ 1 * 1 := by nlinarith
      _ = 1 := one_mul 1
  let c : ℝ := ε₀ ^ n / 2
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    have hpow : ε₀ ^ n ≤ 1 := pow_le_one₀ hε₀_pos.le hε₀_le
    dsimp only [c]; linarith
  let L : ℝ := (|Real.log c| + 1) * (D : ℝ)
  have hL0 : 0 ≤ L := by positivity
  let ε : ℝ := (D : ℝ) * ε₀ ^ n
  have hε_pos : 0 < ε := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hr₀_neg⟩ := near_purity_exclusion_radius hε_pos hL0
  refine ⟨r₀, hr₀_pos, hr₀_lt, ?_⟩
  intro g hg_ge hg1 ρ r hr0 hrr₀
  have hg0 : 0 < g := lt_of_lt_of_le hglo hg_ge
  have hr_lt_half : r < 1 / 2 := lt_trans hrr₀ hr₀_lt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices hnat : Real.log 2 * coherentInfoN (gadcCh g p) n ρ < 0 by nlinarith
  -- Construct sorted Schmidt purification `X = U * diag(√lam)`
  let hH := ρ.posSemidef.isHermitian
  let σp := sortPerm hH
  let lam := sortedEigvals hH
  have hlam0 : lam ⟨0, hD_pos⟩ = 1 - r := by dsimp only [r, lam]; ring
  have hlam_nn : ∀ j : Fin D, 0 ≤ lam j := fun j => ρ.posSemidef.eigenvalues_nonneg _
  have hsum_lam : ∑ j : Fin D, lam j = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [ρ.trace_one] at htr
    have h1 : ∑ k : Fin D, hH.eigenvalues k = 1 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using htr.symm)
    simpa [lam, sortedEigvals, σp] using (Equiv.sum_comp σp hH.eigenvalues).trans h1
  let U : Matrix (Fin D) (Fin D) ℂ :=
    hH.eigenvectorUnitary.1 * permMat σp
  have hU_l : Uᴴ * U = 1 := by
    have h1 : hH.eigenvectorUnitary.1ᴴ * hH.eigenvectorUnitary.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc hH.eigenvectorUnitary.1ᴴ,
      h1, Matrix.one_mul, permMat_conjTranspose_mul]
  let X : Matrix (Fin D) (Fin D) ℂ :=
    U * Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ))
  have hX : ρ.mat = X * Xᴴ := by
    have hspec : ρ.mat = hH.eigenvectorUnitary.1 *
        Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) *
        hH.eigenvectorUnitary.1ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    have hperm : permMat σp * Matrix.diagonal (fun k => (lam k : ℂ)) * (permMat σp)ᴴ =
        Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) :=
      permMat_mul_diagonal_mul_conjTranspose σp (fun a => (hH.eigenvalues a : ℂ))
    have hsq : Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ)) *
        (Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ)))ᴴ =
        Matrix.diagonal (fun k => (lam k : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; funext k
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt (hlam_nn k)
    dsimp only [X, U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc ρ.mat
        = hH.eigenvectorUnitary.1 *
            (permMat σp * Matrix.diagonal (fun k => (lam k : ℂ)) * (permMat σp)ᴴ) *
            hH.eigenvectorUnitary.1ᴴ := by rw [hperm]; exact hspec
      _ = hH.eigenvectorUnitary.1 * permMat σp *
            Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ)) *
            ((Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ)))ᴴ *
             ((permMat σp)ᴴ * hH.eigenvectorUnitary.1ᴴ)) := by
          rw [← hsq]; simp only [Matrix.mul_assoc]
  have hXt : Xᵀ * (Xᵀ)ᴴ = Matrix.diagonal (fun k => (lam k : ℂ)) := by
    have hXhX : Xᴴ * X = Matrix.diagonal (fun k => (lam k : ℂ)) := by
      dsimp only [X]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; funext k
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt (hlam_nn k)
    have htrans : (Xᴴ * X)ᵀ = Xᵀ * (Xᵀ)ᴴ := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [← htrans, hXhX]
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.transpose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  -- Define `ω`, `ωB`, and pure-eigenvector outputs `σ_j`
  let ω := jointState (krausN (gadcCh g p) n) X
  let ωB := partialTraceA ω
  have hω_psd : ω.PosSemidef := jointState_posSemidef _ _
  have hω_tr : ω.trace = 1 := by
    rw [jointState_trace _ _ (krausN_complete _ n), ← hX, ρ.trace_one]
  have hωB_psd : ωB.PosSemidef := partialTraceA_posSemidef hω_psd
  have hωB_tr : ωB.trace = 1 := by rw [partialTraceA_trace, hω_tr]
  -- Depolarizing lower bound: `ω ≥ ε₀^n • (diag(lam) ⊗ I_D)`
  have hdep := (jointState_ge_depolarizing hglo hg_ge hg1 hp0 hp1 n X).2
  rw [hXt] at hdep
  -- Principal block isometry `V_j : Fin D → Fin (D * D)` sending `b ↦ (j, b)`
  let V : Fin D → Matrix (Fin (D * D)) (Fin D) ℂ := fun j =>
    Matrix.of fun idx b => if idx = finProdFinEquiv (j, b) then 1 else 0
  have hV_iso : ∀ j, (V j)ᴴ * V j = 1 := fun j => by
    ext a b
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv (j, a))]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : finProdFinEquiv (j, a) ≠ finProdFinEquiv (j, b) := fun h =>
          hab (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [hab, hne]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Output density matrix `σ_j` for each eigenvector column `j` of `U`
  let σ : Fin D → Matrix (Fin D) (Fin D) ℂ := fun j =>
    (channelPower (gadcCh g p) n).applyMat (Matrix.vecMulVec (fun a => U a j) (star (fun a => U a j)))
  have hσ_psd : ∀ j, (σ j).PosSemidef := fun j =>
    applyMat_posSemidef (channelPower (gadcCh g p) n) (vecMulVec_star_posSemidef (fun a => U a j))
  have hσ_tr : ∀ j, (σ j).trace = 1 := fun j => by
    rw [applyMat_trace (channelPower (gadcCh g p) n)]
    have hcol : (Matrix.vecMulVec (fun a => U a j) (star (fun a => U a j))).trace = 1 := by
      have h := congrFun (congrFun hU_l j) j
      simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, mul_comm] using h
    exact hcol
  -- Principal block `j` of `ω` is `(lam j : ℂ) • σ j`!
  have hblock : ∀ j : Fin D, (V j)ᴴ * ω * V j = (lam j : ℂ) • σ j := fun j => by
    ext b₁ b₂
    have hV_pick : ∀ (M : Matrix (Fin (D * D)) (Fin (D * D)) ℂ),
        ((V j)ᴴ * M * V j) b₁ b₂ = M (finProdFinEquiv (j, b₁)) (finProdFinEquiv (j, b₂)) := fun M => by
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (finProdFinEquiv (j, b₂))]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (finProdFinEquiv (j, b₁))]
        · simp
        · intro x _ hx; split_ifs with h; exact absurd h hx; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; split_ifs with h; exact absurd h hx; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hV_pick]
    dsimp only [ω, jointState, σ]
    rw [channelPower_applyMat, channelPowerApply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply, vecR, Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hXcol : ∀ a : Fin D, X a j = U a j * ((Real.sqrt (lam j) : ℝ) : ℂ) := fun a => by
      simp [X, Matrix.mul_apply, Matrix.diagonal_apply]
    have hsq : ((Real.sqrt (lam j) : ℝ) : ℂ) * star ((Real.sqrt (lam j) : ℝ) : ℂ) = (lam j : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt (hlam_nn j)
    simp_rw [hXcol]
    have hsum1 : (∑ a₁ : Fin D, krausN (gadcCh g p) n k b₁ a₁ * (U a₁ j * ((Real.sqrt (lam j) : ℝ) : ℂ))) *
        star (∑ a₂ : Fin D, krausN (gadcCh g p) n k b₂ a₂ * (U a₂ j * ((Real.sqrt (lam j) : ℝ) : ℂ))) =
        ∑ a₁ : Fin D, ∑ a₂ : Fin D,
          (krausN (gadcCh g p) n k b₁ a₁ * U a₁ j * ((Real.sqrt (lam j) : ℝ) : ℂ)) *
          (star ((Real.sqrt (lam j) : ℝ) : ℂ) * (star (U a₂ j) * star (krausN (gadcCh g p) n k b₂ a₂))) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      simp only [star_mul']; ring
    rw [hsum1]
    have hsum2 : (∑ a₁ : Fin D, ∑ a₂ : Fin D,
        (krausN (gadcCh g p) n k b₁ a₁ * U a₁ j * ((Real.sqrt (lam j) : ℝ) : ℂ)) *
        (star ((Real.sqrt (lam j) : ℝ) : ℂ) * (star (U a₂ j) * star (krausN (gadcCh g p) n k b₂ a₂)))) =
        (lam j : ℂ) * ∑ a₂ : Fin D, (∑ a₁ : Fin D, krausN (gadcCh g p) n k b₁ a₁ * (U a₁ j * star (U a₂ j))) *
          star (krausN (gadcCh g p) n k b₂ a₂) := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      linear_combination (krausN (gadcCh g p) n k b₁ a₁ * U a₁ j * star (U a₂ j) *
        star (krausN (gadcCh g p) n k b₂ a₂)) * hsq
    simpa only [krausN, Finset.sum_mul, Finset.mul_sum, mul_assoc] using hsum2
  -- Also `ωB = ∑ j, (lam j : ℂ) • σ j`!
  have hωB_eq : ωB = ∑ j : Fin D, (lam j : ℂ) • σ j := by
    ext b₁ b₂
    simp only [ωB, partialTraceA, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hb := congrFun (congrFun (hblock j) b₁) b₂
    have hV_pick : ((V j)ᴴ * ω * V j) b₁ b₂ = ω (finProdFinEquiv (j, b₁)) (finProdFinEquiv (j, b₂)) := by
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (finProdFinEquiv (j, b₂))]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (finProdFinEquiv (j, b₁))]
        · simp
        · intro x _ hx; split_ifs with h; exact absurd h hx; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; split_ifs with h; exact absurd h hx; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hV_pick] at hb
    have hidx1 : (⟨j.1 * 2 ^ n + b₁.1, by
        calc j.1 * 2 ^ n + b₁.1 < j.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left b₁.2 _
          _ = (j.1 + 1) * 2 ^ n := by ring
          _ ≤ D * 2 ^ n := Nat.mul_le_mul_right _ j.2⟩ : Fin (D * 2 ^ n)) = finProdFinEquiv (j, b₁) :=
      Fin.ext (by change j.1 * 2 ^ n + b₁.1 = b₁.1 + 2 ^ n * j.1; ring)
    have hidx2 : (⟨j.1 * 2 ^ n + b₂.1, by
        calc j.1 * 2 ^ n + b₂.1 < j.1 * 2 ^ n + 2 ^ n := Nat.add_lt_add_left b₂.2 _
          _ = (j.1 + 1) * 2 ^ n := by ring
          _ ≤ D * 2 ^ n := Nat.mul_le_mul_right _ j.2⟩ : Fin (D * 2 ^ n)) = finProdFinEquiv (j, b₂) :=
      Fin.ext (by change j.1 * 2 ^ n + b₂.1 = b₂.1 + 2 ^ n * j.1; ring)
    rw [hidx1, hidx2]
    simpa only [Matrix.smul_apply, smul_eq_mul] using hb
  -- Set `σ₀ := σ ⟨0, hD_pos⟩`
  let σ₀ := σ ⟨0, hD_pos⟩
  have hσ₀_psd : σ₀.PosSemidef := hσ_psd ⟨0, hD_pos⟩
  have hσ₀_tr : σ₀.trace = 1 := hσ_tr ⟨0, hD_pos⟩
  -- 1. Lower bound on eigenvalues of `σ₀` and `ωB`: both `≥ ε₀^n`!
  have hσ₀_ge : (σ₀ - ((ε₀ ^ n : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosSemidef := by
    have h1 := hdep.mul_mul_conjTranspose_same (V ⟨0, hD_pos⟩)ᴴ
    rw [Matrix.conjTranspose_conjTranspose] at h1
    rw [Matrix.mul_sub, Matrix.sub_mul, hblock ⟨0, hD_pos⟩] at h1
    have hdiag0 : (V ⟨0, hD_pos⟩)ᴴ * (((ε₀ ^ n : ℝ) : ℂ) •
        kronMat (Matrix.diagonal (fun k => (lam k : ℂ))) (1 : Matrix (Fin D) (Fin D) ℂ)) *
        V ⟨0, hD_pos⟩ = ((lam ⟨0, hD_pos⟩ * ε₀ ^ n : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      ext b₁ b₂
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      rw [Finset.sum_eq_single (finProdFinEquiv (⟨0, hD_pos⟩, b₂))]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (finProdFinEquiv (⟨0, hD_pos⟩, b₁))]
        · simp [kronMat_eq_reindex, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.diagonal_apply, Matrix.one_apply]; ring
        · intro x _ hx; split_ifs with h; exact absurd h hx; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; split_ifs with h; exact absurd h hx; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag0] at h1
    have h1r_pos : 0 < 1 - r := by linarith
    have hscale : σ₀ - ((ε₀ ^ n : ℝ) : ℂ) • 1 =
        (((1 - r)⁻¹ : ℝ) : ℂ) • ((lam ⟨0, hD_pos⟩ : ℂ) • σ₀ -
          ((lam ⟨0, hD_pos⟩ * ε₀ ^ n : ℝ) : ℂ) • 1) := by
      have h1rc : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast h1r_pos.ne'
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hlam0]
      push_cast; field_simp [h1rc]
    rw [hscale]
    exact h1.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr h1r_pos.le))
  have hωB_ge : (ωB - ((ε₀ ^ n : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosSemidef := by
    have hpt := partialTraceA_posSemidef hdep
    have htr_sub : partialTraceA (ω - ((ε₀ ^ n : ℝ) : ℂ) •
        kronMat (Matrix.diagonal (fun k => (lam k : ℂ))) (1 : Matrix (Fin D) (Fin D) ℂ)) =
        ωB - ((ε₀ ^ n : ℝ) : ℂ) • 1 := by
      ext b₁ b₂
      simp only [partialTraceA, ωB, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      rw [Finset.sum_sub_distrib]
      congr 1
      have hterm : ∀ j : Fin D,
          ((ε₀ ^ n : ℝ) : ℂ) * kronMat (Matrix.diagonal (fun k => (lam k : ℂ))) (1 : Matrix (Fin D) (Fin D) ℂ)
            ⟨j.1 * D + b₁.1, by
              calc j.1 * D + b₁.1 < j.1 * D + D := Nat.add_lt_add_left b₁.2 _
                _ = (j.1 + 1) * D := by ring
                _ ≤ D * D := Nat.mul_le_mul_right _ j.2⟩
            ⟨j.1 * D + b₂.1, by
              calc j.1 * D + b₂.1 < j.1 * D + D := Nat.add_lt_add_left b₂.2 _
                _ = (j.1 + 1) * D := by ring
                _ ≤ D * D := Nat.mul_le_mul_right _ j.2⟩ =
          ((ε₀ ^ n : ℝ) : ℂ) * (lam j : ℂ) * (if b₁ = b₂ then 1 else 0) := fun j => by
        have h1 : (⟨j.1 * D + b₁.1, by
            calc j.1 * D + b₁.1 < j.1 * D + D := Nat.add_lt_add_left b₁.2 _
              _ = (j.1 + 1) * D := by ring
              _ ≤ D * D := Nat.mul_le_mul_right _ j.2⟩ : Fin (D * D)) = finProdFinEquiv (j, b₁) :=
          Fin.ext (by change j.1 * D + b₁.1 = b₁.1 + D * j.1; ring)
        have h2 : (⟨j.1 * D + b₂.1, by
            calc j.1 * D + b₂.1 < j.1 * D + D := Nat.add_lt_add_left b₂.2 _
              _ = (j.1 + 1) * D := by ring
              _ ≤ D * D := Nat.mul_le_mul_right _ j.2⟩ : Fin (D * D)) = finProdFinEquiv (j, b₂) :=
          Fin.ext (by change j.1 * D + b₂.1 = b₂.1 + D * j.1; ring)
        rw [h1, h2, kronMat_eq_reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
        simp only [↓reduceIte]
        ring
      have hsum_term : ∑ j : Fin D, ((ε₀ ^ n : ℝ) : ℂ) *
          kronMat (Matrix.diagonal (fun k => (lam k : ℂ))) (1 : Matrix (Fin D) (Fin D) ℂ)
            ⟨j.1 * D + b₁.1, by
              calc j.1 * D + b₁.1 < j.1 * D + D := Nat.add_lt_add_left b₁.2 _
                _ = (j.1 + 1) * D := by ring
                _ ≤ D * D := Nat.mul_le_mul_right _ j.2⟩
            ⟨j.1 * D + b₂.1, by
              calc j.1 * D + b₂.1 < j.1 * D + D := Nat.add_lt_add_left b₂.2 _
                _ = (j.1 + 1) * D := by ring
                _ ≤ D * D := Nat.mul_le_mul_right _ j.2⟩ =
          ∑ j : Fin D, ((ε₀ ^ n : ℝ) : ℂ) * (lam j : ℂ) * (if b₁ = b₂ then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => hterm j
      rw [hsum_term, ← Finset.sum_mul, ← Finset.mul_sum]
      have hsumc : ∑ j : Fin D, (lam j : ℂ) = 1 := by exact_mod_cast hsum_lam
      rw [hsumc, mul_one]
    rwa [htr_sub] at hpt
  -- `a • I ≤ M` directly gives `a ≤ sortedEigvals M k` in 3 lines via `quadForm`!
  have hge_eig : ∀ {M : Matrix (Fin D) (Fin D) ℂ} (hM : M.IsHermitian) {a : ℝ},
      (M - (a : ℂ) • 1).PosSemidef → ∀ k : Fin D, a ≤ sortedEigvals hM k := by
    intro M hM a hge k
    refine le_sortedEigval_of_subspace hM k ⊤ (by simp) fun v _ => ?_
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hge).2 v
    have hre : 0 ≤ (star v ⬝ᵥ (M - (a : ℂ) • 1).mulVec v).re := (Complex.le_def.mp hq).1
    have h1 : (star v ⬝ᵥ ((a : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).mulVec v).re = a * sqNorm v := by
      simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, Complex.re_sum, sqNorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnv : star (v j) * ((a : ℂ) * v j) = ((a * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
        have h : star (v j) * v j = ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
        rw [← mul_assoc, mul_comm (star (v j)), mul_assoc, h]; push_cast; ring
      rw [hnv]; exact Complex.ofReal_re _
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1] at hre
    unfold quadForm; linarith
  have hσ₀_eig_ge : ∀ k : Fin D, ε₀ ^ n ≤ sortedEigvals hσ₀_psd.isHermitian k :=
    hge_eig hσ₀_psd.isHermitian hσ₀_ge
  have hωB_eig_ge : ∀ k : Fin D, ε₀ ^ n ≤ sortedEigvals hωB_psd.isHermitian k :=
    hge_eig hωB_psd.isHermitian hωB_ge
  -- Upper bound `≤ 1` on eigenvalues of any density matrix
  have hle_one : ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef),
      M.trace = 1 → ∀ k : Fin m, sortedEigvals hM.isHermitian k ≤ 1 := by
    intro m M hM htr k
    have hsum : ∑ j : Fin m, sortedEigvals hM.isHermitian j = 1 := by
      have h := hM.isHermitian.trace_eq_sum_eigenvalues
      rw [htr] at h
      have h1 : ∑ j, hM.isHermitian.eigenvalues j = 1 :=
        Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
      simpa [sortedEigvals] using (Equiv.sum_comp (sortPerm hM.isHermitian) hM.isHermitian.eigenvalues).trans h1
    exact hsum ▸ Finset.single_le_sum (fun j _ => hM.eigenvalues_nonneg _) (Finset.mem_univ k)
  -- 2. Receiver entropy bound: `H(ωB) ≤ H(σ₀) + 2 * L * r`
  have hfrob_diff : frobNorm (ωB - σ₀) ≤ 2 * r := by
    have hdiff : ωB - σ₀ = ∑ j ∈ Finset.univ.erase ⟨0, hD_pos⟩, (lam j : ℂ) • (σ j - σ₀) := by
      rw [hωB_eq, ← Finset.add_sum_erase Finset.univ (fun j => (lam j : ℂ) • σ j) (Finset.mem_univ ⟨0, hD_pos⟩)]
      have hsum_er : ∑ j ∈ Finset.univ.erase ⟨0, hD_pos⟩, (lam j : ℂ) = (r : ℂ) := by
        have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ ⟨0, hD_pos⟩)
        have : ∑ j ∈ Finset.univ.erase ⟨0, hD_pos⟩, lam j = r := by linarith
        exact_mod_cast this
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_er]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hlam0]
      push_cast; ring
    rw [hdiff]
    calc frobNorm (∑ j ∈ Finset.univ.erase ⟨0, hD_pos⟩, (lam j : ℂ) • (σ j - σ₀))
        ≤ ∑ j ∈ Finset.univ.erase ⟨0, hD_pos⟩, frobNorm ((lam j : ℂ) • (σ j - σ₀)) :=
          frobNorm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase ⟨0, hD_pos⟩, lam j * 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [frobNorm_smul, abs_of_nonneg (hlam_nn j)]
          have hsub : frobNorm (σ j - σ₀) ≤ 2 := by
            rw [sub_eq_add_neg]
            calc frobNorm (σ j + -σ₀)
                ≤ frobNorm (σ j) + frobNorm (-σ₀) := frobNorm_add_le _ _
              _ = frobNorm (σ j) + frobNorm σ₀ := by rw [frobNorm_neg]
              _ ≤ 1 + 1 := add_le_add (frobNorm_le_one_of_posSemidef_trace_one (hσ_psd j) (hσ_tr j))
                  (frobNorm_le_one_of_posSemidef_trace_one hσ₀_psd hσ₀_tr)
              _ = 2 := by norm_num
          exact mul_le_mul_of_nonneg_left hsub (hlam_nn j)
      _ = (∑ j ∈ Finset.univ.erase ⟨0, hD_pos⟩, lam j) * 2 := (Finset.sum_mul _ _ _).symm
      _ = 2 * r := by
          have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ ⟨0, hD_pos⟩)
          linarith
  have hHB_le : Real.log 2 * matEntropy ωB ≤ Real.log 2 * matEntropy σ₀ + 2 * L * r := by
    rw [log2_mul_matEntropy_eq_sum_negMulLog hωB_psd, log2_mul_matEntropy_eq_sum_negMulLog hσ₀_psd]
    have hdiff : (∑ k : Fin D, negMulLog (sortedEigvals hωB_psd.isHermitian k)) -
        (∑ k : Fin D, negMulLog (sortedEigvals hσ₀_psd.isHermitian k)) ≤ 2 * L * r := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ k : Fin D, (negMulLog (sortedEigvals hωB_psd.isHermitian k) -
              negMulLog (sortedEigvals hσ₀_psd.isHermitian k))
          ≤ ∑ k : Fin D, (|Real.log c| + 1) * (2 * r) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hlip := negMulLog_lipschitz_on_Icc hc0 hc1
              ⟨by dsimp only [c]; linarith [hωB_eig_ge k, pow_pos hε₀_pos n], hle_one hωB_psd hωB_tr k⟩
              ⟨by dsimp only [c]; linarith [hσ₀_eig_ge k, pow_pos hε₀_pos n], hle_one hσ₀_psd hσ₀_tr k⟩
            have hweyl := (abs_sortedEigval_sub_le hωB_psd.isHermitian hσ₀_psd.isHermitian k).trans hfrob_diff
            exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hweyl (by positivity)))
        _ = (D : ℝ) * ((|Real.log c| + 1) * (2 * r)) := by simp
        _ = 2 * L * r := by dsimp only [L]; ring
    linarith
  -- 3. Joint entropy lower bound: `H(ω) ≥ H(σ₀) - 2 * L * r + ε * r * ln(1 / r)`
  have hD_le_DD : D ≤ D * D := Nat.le_mul_self D
  -- Split `Fin (D * D)` into head `k < D` and tail `k ≥ D`
  have hhead_ge : ∀ k : Fin D,
      (1 - r) * sortedEigvals hσ₀_psd.isHermitian k ≤
        sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ := by
    intro k
    have hblk := hblock ⟨0, hD_pos⟩
    have hblk_H : ((V ⟨0, hD_pos⟩)ᴴ * ω * V ⟨0, hD_pos⟩).IsHermitian := by
      rw [hblk]; exact (hσ₀_psd.smul (Complex.zero_le_real.mpr (by linarith [hlam0] : 0 ≤ lam ⟨0, hD_pos⟩))).isHermitian
    have hinter := sortedEigval_isometry_le hω_psd.isHermitian (V ⟨0, hD_pos⟩)
      (hV_iso ⟨0, hD_pos⟩) hblk_H k (lt_of_lt_of_le k.2 hD_le_DD)
    -- Show `(1 - r) * sortedEigvals σ₀ k ≤ sortedEigvals ((1 - r) • σ₀) k` via `le_sortedEigval_of_subspace`
    have hscale : (1 - r) * sortedEigvals hσ₀_psd.isHermitian k ≤ sortedEigvals hblk_H k := by
      obtain ⟨U', hU'dim, hU'ge⟩ := exists_subspace_ge_sortedEigval hσ₀_psd.isHermitian k
      refine le_sortedEigval_of_subspace hblk_H k U' (le_of_eq hU'dim.symm) fun v hv => ?_
      have hq : quadForm ((V ⟨0, hD_pos⟩)ᴴ * ω * V ⟨0, hD_pos⟩) v = (1 - r) * quadForm σ₀ v := by
        rw [hblk, hlam0]
        change (star v ⬝ᵥ (((1 - r : ℝ) : ℂ) • σ₀).mulVec v).re = (1 - r) * (star v ⬝ᵥ σ₀.mulVec v).re
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
        simp
      rw [hq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hU'ge v hv) (by linarith : (0 : ℝ) ≤ 1 - r)
    exact hscale.trans hinter
  have hsum_ω : ∑ k : Fin (D * D), sortedEigvals hω_psd.isHermitian k = 1 := by
    have h := hω_psd.isHermitian.trace_eq_sum_eigenvalues
    rw [hω_tr] at h
    have h1 : ∑ j, hω_psd.isHermitian.eigenvalues j = 1 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
    simpa [sortedEigvals] using (Equiv.sum_comp (sortPerm hω_psd.isHermitian) hω_psd.isHermitian.eigenvalues).trans h1
  have hsum_σ₀ : ∑ k : Fin D, sortedEigvals hσ₀_psd.isHermitian k = 1 := by
    have h := hσ₀_psd.isHermitian.trace_eq_sum_eigenvalues
    rw [hσ₀_tr] at h
    have h1 : ∑ j, hσ₀_psd.isHermitian.eigenvalues j = 1 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
    simpa [sortedEigvals] using (Equiv.sum_comp (sortPerm hσ₀_psd.isHermitian) hσ₀_psd.isHermitian.eigenvalues).trans h1
  let headSet : Finset (Fin (D * D)) := Finset.univ.filter (fun k => k.1 < D)
  let tailSet : Finset (Fin (D * D)) := Finset.univ.filter (fun k => ¬ k.1 < D)
  have hhead_sum_eq : ∀ f : Fin (D * D) → ℝ,
      ∑ k ∈ headSet, f k = ∑ k : Fin D, f ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ := fun f => by
    have hbij : headSet = Finset.univ.image (fun k : Fin D => (⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ : Fin (D * D))) := by
      ext x; simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx => ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; exact k.2⟩
    rw [hbij, Finset.sum_image]
    intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hhead_lb : 1 - r ≤ ∑ k : Fin D, sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ := by
    calc 1 - r = (1 - r) * ∑ k : Fin D, sortedEigvals hσ₀_psd.isHermitian k := by rw [hsum_σ₀, mul_one]
      _ = ∑ k : Fin D, (1 - r) * sortedEigvals hσ₀_psd.isHermitian k := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin D, sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ :=
          Finset.sum_le_sum fun k _ => hhead_ge k
  have hsplit_sum : ∀ f : Fin (D * D) → ℝ,
      ∑ k : Fin (D * D), f k = (∑ k ∈ headSet, f k) + (∑ k ∈ tailSet, f k) := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (D * D) => k.1 < D) f).symm
  have hhead_le_one : ∑ k : Fin D, sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ ≤ 1 := by
    have h1 := hsplit_sum (sortedEigvals hω_psd.isHermitian)
    rw [hsum_ω, hhead_sum_eq] at h1
    have htail_nn : 0 ≤ ∑ k ∈ tailSet, sortedEigvals hω_psd.isHermitian k :=
      Finset.sum_nonneg fun k _ => hω_psd.eigenvalues_nonneg _
    linarith
  have htail_le_r : ∑ k ∈ tailSet, sortedEigvals hω_psd.isHermitian k ≤ r := by
    have h1 := hsplit_sum (sortedEigvals hω_psd.isHermitian)
    rw [hsum_ω, hhead_sum_eq] at h1
    linarith
  -- Head entropy comparison: `∑_{k < D} η(α_k) ≥ H(σ₀) - 2 * L * r`
  have hhead_abs_sum : ∑ k : Fin D,
      |sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ -
       sortedEigvals hσ₀_psd.isHermitian k| ≤ 2 * r := by
    calc ∑ k : Fin D, |sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ -
            sortedEigvals hσ₀_psd.isHermitian k|
        ≤ ∑ k : Fin D, ((sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ -
              (1 - r) * sortedEigvals hσ₀_psd.isHermitian k) +
              r * sortedEigvals hσ₀_psd.isHermitian k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : 0 ≤ sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ -
              (1 - r) * sortedEigvals hσ₀_psd.isHermitian k := sub_nonneg.mpr (hhead_ge k)
          have h2 : 0 ≤ r * sortedEigvals hσ₀_psd.isHermitian k :=
            mul_nonneg hr0.le (hσ₀_psd.eigenvalues_nonneg _)
          rw [abs_le]
          constructor <;> linarith
      _ = (∑ k : Fin D, sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩) -
            (1 - r) * (∑ k : Fin D, sortedEigvals hσ₀_psd.isHermitian k) +
            r * (∑ k : Fin D, sortedEigvals hσ₀_psd.isHermitian k) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ 1 - (1 - r) * 1 + r * 1 := by rw [hsum_σ₀]; linarith
      _ = 2 * r := by ring
  have hhead_ent : Real.log 2 * matEntropy σ₀ - 2 * L * r ≤
      ∑ k ∈ headSet, negMulLog (sortedEigvals hω_psd.isHermitian k) := by
    rw [log2_mul_matEntropy_eq_sum_negMulLog hσ₀_psd, hhead_sum_eq]
    have hdiff : (∑ k : Fin D, negMulLog (sortedEigvals hσ₀_psd.isHermitian k)) -
        (∑ k : Fin D, negMulLog (sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩)) ≤
        2 * L * r := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ k : Fin D, (negMulLog (sortedEigvals hσ₀_psd.isHermitian k) -
              negMulLog (sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩))
          ≤ ∑ k : Fin D, (|Real.log c| + 1) *
              |sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ -
               sortedEigvals hσ₀_psd.isHermitian k| := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hα_ge : c ≤ sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ := by
              have h1 := hhead_ge k
              have h2 := hσ₀_eig_ge k
              have h3 : (1 / 2 : ℝ) * ε₀ ^ n ≤ (1 - r) * ε₀ ^ n :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              have h4 : (1 - r) * ε₀ ^ n ≤ (1 - r) * sortedEigvals hσ₀_psd.isHermitian k :=
                mul_le_mul_of_nonneg_left h2 (by linarith)
              dsimp only [c]; linarith
            have hlip := negMulLog_lipschitz_on_Icc hc0 hc1
              ⟨by dsimp only [c]; linarith [hσ₀_eig_ge k, pow_pos hε₀_pos n], hle_one hσ₀_psd hσ₀_tr k⟩
              ⟨hα_ge, hle_one hω_psd hω_tr ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩⟩
            rw [abs_sub_comm (sortedEigvals hσ₀_psd.isHermitian k)] at hlip
            exact (le_abs_self _).trans hlip
        _ = (|Real.log c| + 1) * ∑ k : Fin D,
              |sortedEigvals hω_psd.isHermitian ⟨k.1, lt_of_lt_of_le k.2 hD_le_DD⟩ -
               sortedEigvals hσ₀_psd.isHermitian k| := (Finset.mul_sum _ _ _).symm
        _ ≤ (|Real.log c| + 1) * (2 * r) := mul_le_mul_of_nonneg_left hhead_abs_sum (by positivity)
        _ ≤ 2 * L * r := by
            have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
            have hpos : 0 ≤ (|Real.log c| + 1) * (2 * r) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hD1 hpos
            dsimp only [L]; linarith
    linarith
  -- Tail entropy lower bound via Weyl monotonicity on `ω ≥ ε₀^n • (diag(lam) ⊗ I_D)`!
  have htail_mass : ε * r ≤ ∑ k ∈ tailSet, sortedEigvals hω_psd.isHermitian k := by
    let B : Matrix (Fin (D * D)) (Fin (D * D)) ℂ :=
      kronMat (Matrix.diagonal (fun i => ((ε₀ ^ n * lam i : ℝ) : ℂ))) (1 : Matrix (Fin D) (Fin D) ℂ)
    have hB_eq : B = ((ε₀ ^ n : ℝ) : ℂ) •
        kronMat (Matrix.diagonal (fun i => (lam i : ℂ))) (1 : Matrix (Fin D) (Fin D) ℂ) := by
      ext i j
      simp only [B, Matrix.smul_apply, smul_eq_mul, kronMat_eq_reindex, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp [mul_assoc]
    have hB_H : B.IsHermitian := by
      rw [hB_eq]
      exact ((kronMat_posSemidef (Matrix.PosSemidef.diagonal fun i => by
        exact Complex.zero_le_real.mpr (hlam_nn i)) Matrix.PosSemidef.one).smul
          (Complex.zero_le_real.mpr (by positivity))).isHermitian
    have hB_le : (ω - B).PosSemidef := by rwa [hB_eq]
    have hB_anti : Antitone (fun i : Fin D => ε₀ ^ n * lam i) := fun i j hij =>
      mul_le_mul_of_nonneg_left (sortedEigvals_antitone hH hij) (by positivity)
    have hB_eig := sortedEigvals_diag_kron_one hD_pos (fun i => ε₀ ^ n * lam i) hB_anti hB_H
    calc ε * r
        = ∑ j ∈ Finset.univ.erase (⟨0, hD_pos⟩ : Fin D), ∑ _b : Fin D, ε₀ ^ n * lam j := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ ⟨0, hD_pos⟩)
          have hsum_er : ∑ j ∈ Finset.univ.erase (⟨0, hD_pos⟩ : Fin D), lam j = r := by linarith
          rw [hsum_er]; dsimp only [ε]; ring
      _ = ∑ k ∈ tailSet, ε₀ ^ n * lam (finProdFinEquiv.symm k).1 := by
          have htail_bij : tailSet =
              ((Finset.univ.erase (⟨0, hD_pos⟩ : Fin D)) ×ˢ (Finset.univ : Finset (Fin D))).image
                finProdFinEquiv := by
            ext k
            simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_product, Finset.mem_erase, and_true, not_lt]
            constructor
            · intro hk
              refine ⟨finProdFinEquiv.symm k, ?_, finProdFinEquiv.apply_symm_apply k⟩
              intro h0
              have hdiv : k.1 / D = 0 := congrArg Fin.val h0
              have : k.1 < D := (Nat.div_eq_zero_iff.mp hdiv).resolve_left hD_pos.ne'
              omega
            · rintro ⟨⟨j, b⟩, hj, rfl⟩
              have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
              change D ≤ b.1 + D * j.1
              nlinarith [b.2]
          rw [htail_bij, Finset.sum_image (fun x _ y _ h => finProdFinEquiv.injective h),
            Finset.sum_product]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [Equiv.symm_apply_apply]
      _ = ∑ k ∈ tailSet, sortedEigvals hB_H k := Finset.sum_congr rfl fun k _ => (hB_eig k).symm
      _ ≤ ∑ k ∈ tailSet, sortedEigvals hω_psd.isHermitian k :=
          Finset.sum_le_sum fun k _ => sortedEigval_mono_of_posSemidef hB_H hω_psd.isHermitian hB_le k
  have htail_ent : ε * r * Real.log (1 / r) ≤
      ∑ k ∈ tailSet, negMulLog (sortedEigvals hω_psd.isHermitian k) := by
    have h := tail_entropy_lower_bound (ε := ε) (fun k : tailSet => sortedEigvals hω_psd.isHermitian k.1)
      hr0 (by linarith)
      (fun k => hω_psd.eigenvalues_nonneg _)
      (fun k => (Finset.single_le_sum (fun j _ => hω_psd.eigenvalues_nonneg _) k.2).trans htail_le_r)
      (by rw [Finset.sum_coe_sort tailSet (fun k => sortedEigvals hω_psd.isHermitian k)]; exact htail_mass)
    rw [Finset.sum_coe_sort tailSet (fun k => negMulLog (sortedEigvals hω_psd.isHermitian k))] at h
    exact h
  have hHRB_ge : Real.log 2 * matEntropy σ₀ - 2 * L * r + ε * r * Real.log (1 / r) ≤
      Real.log 2 * matEntropy ω := by
    rw [log2_mul_matEntropy_eq_sum_negMulLog hω_psd, hsplit_sum]
    linarith
  -- Combine via `near_purity_exclusion_radius`!
  rw [coherentInfoN_eq_famInfo (gadcCh g p) n ρ X hX]
  unfold famInfo
  change Real.log 2 * (matEntropy ωB - matEntropy ω) < 0
  rw [mul_sub]
  exact hr₀_neg r (Real.log 2 * matEntropy σ₀) (Real.log 2 * matEntropy ωB)
    (Real.log 2 * matEntropy ω) hr0 hrr₀ hHB_le hHRB_ge

/-- **Lemma 1 (`lem:mixed`):** for every `n ≥ 1` and `p ∈ (0, 1/2]`, at `g = gammaN n p`
there exists a strictly mixed density matrix `ρ : DensityMatrix (2 ^ n)` (largest eigenvalue `< 1`)
with `coherentInfoN (gadcCh (gammaN n p) p) n ρ = 0`. -/
theorem lemma1_mixed_at_threshold {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    ∃ ρ : DensityMatrix (2 ^ n),
      sortedEigvals ρ.posSemidef.isHermitian ⟨0, by positivity⟩ < 1 ∧
      coherentInfoN (gadcCh (gammaN n p) p) n ρ = 0 := by
  let γ := gammaN n p
  have ⟨hγ0, hγ1⟩ := gammaN_pos_le_half hn hp0.le (by linarith)
  have hγ_lt1 : γ < 1 := by linarith
  have hD_pos : 0 < 2 ^ n := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hexcl⟩ :=
    uniform_near_purity_exclusion hn hp0 (by linarith) (half_pos hγ0) (by linarith)
  -- Sequence `g_m = γ - (γ / 2) / (m + 1) ↑ γ` in `[γ / 2, γ)`
  let gseq : ℕ → ℝ := fun m => γ - (γ / 2) / ((m : ℝ) + 1)
  have hg_mem : ∀ m : ℕ, γ / 2 ≤ gseq m ∧ gseq m < γ := fun m => by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv_le : (γ / 2) / ((m : ℝ) + 1) ≤ γ / 2 := div_le_self (by linarith) hm1
    have hdiv_pos : 0 < (γ / 2) / ((m : ℝ) + 1) := div_pos (by linarith) (by positivity)
    exact ⟨by dsimp only [gseq]; linarith, by dsimp only [gseq]; linarith⟩
  have hg_tendsto : Tendsto gseq atTop (𝓝 γ) := by
    have h0 : Tendsto (fun m : ℕ => (γ / 2) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [gseq] using tendsto_const_nhds.sub h0
  -- For each `m`, pick an optimizer `ρ_m` achieving `Qn n (gseq m) p > 0`
  have hex_opt : ∀ m : ℕ, ∃ ρ : DensityMatrix (2 ^ n),
      Real.log 2 * (coherentInfoN (gadcCh (gseq m) p) n ρ / (n : ℝ)) = Qn n (gseq m) p ∧
      sortedEigvals ρ.posSemidef.isHermitian ⟨0, hD_pos⟩ ≤ 1 - r₀ := by
    intro m
    have ⟨hgl, hgu⟩ := hg_mem m
    have hpos : 0 < Qn n (gseq m) p :=
      (Qn_pos_iff_lt_gammaN hn hp0.le (by linarith) (by linarith) (by linarith)).mpr hgu
    obtain ⟨ρ, hρ_eq⟩ := exists_maximizer_Qn hn (g := gseq m) (p := p) (by linarith) (by linarith)
    refine ⟨ρ, hρ_eq, ?_⟩
    by_contra hgt
    push Not at hgt
    have hle1 : sortedEigvals ρ.posSemidef.isHermitian ⟨0, hD_pos⟩ ≤ 1 := by
      have h := ρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [ρ.trace_one] at h
      have h1 : ∑ j, ρ.posSemidef.isHermitian.eigenvalues j = 1 :=
        Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h.symm)
      have hsum : ∑ j, sortedEigvals ρ.posSemidef.isHermitian j = 1 := by
        simpa [sortedEigvals] using
          (Equiv.sum_comp (sortPerm ρ.posSemidef.isHermitian) ρ.posSemidef.isHermitian.eigenvalues).trans h1
      exact hsum ▸ Finset.single_le_sum (fun j _ => ρ.posSemidef.eigenvalues_nonneg _) (Finset.mem_univ _)
    -- Check `r = 1 - λ_0`: either `r = 0` (pure, `I_c = 0`) or `0 < r < r₀` (`I_c < 0`)!
    have hIc_pos : 0 < coherentInfoN (gadcCh (gseq m) p) n ρ := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have : 0 < coherentInfoN (gadcCh (gseq m) p) n ρ / (n : ℝ) := by nlinarith
      exact (div_pos_iff_of_pos_right hn').mp this
    rcases eq_or_lt_of_le hle1 with hpure | hlt1
    · have h0 := coherentInfoN_pure_eq_zero (gadcCh (gseq m) p) n ρ hD_pos hpure
      linarith
    · have hneg := hexcl (gseq m) hgl (by linarith) ρ (by linarith) (by linarith)
      linarith
  choose ρseq hρ_opt hρ_mix using hex_opt
  -- Extract convergent subsequence using `isCompact_densityMatSet`
  letI : FirstCountableTopology (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin (2 ^ n) → Fin (2 ^ n) → ℂ))
  have hmem : ∀ m, (ρseq m).mat ∈ densityMatSet (2 ^ n) := fun m =>
    ⟨(ρseq m).posSemidef, (ρseq m).trace_one⟩
  obtain ⟨M, hM_mem, φ, hφ_mono, hM_tendsto⟩ :=
    (isCompact_densityMatSet (2 ^ n)).isSeqCompact hmem
  let ρ_star : DensityMatrix (2 ^ n) := ⟨M, hM_mem.1, hM_mem.2⟩
  -- 1. `ρ_star` is strictly mixed: `sortedEigvals ρ_star 0 ≤ 1 - r₀ < 1`
  have hmix_star : sortedEigvals ρ_star.posSemidef.isHermitian ⟨0, hD_pos⟩ ≤ 1 - r₀ := by
    -- `frobNorm ((ρseq (φ m)).mat - M) → 0`
    have hfrob_t : Tendsto (fun m => frobNorm ((ρseq (φ m)).mat - M)) atTop (𝓝 0) := by
      have hcont_frob : Continuous (fun A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => frobNorm (A - M)) := by
        unfold frobNorm
        fun_prop
      have h0 : frobNorm (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 0 := by
        unfold frobNorm; simp
      have hcomp := (hcont_frob.tendsto M).comp hM_tendsto
      simpa only [Function.comp_def, sub_self, h0] using hcomp
    by_contra hgt
    push Not at hgt
    set δ := sortedEigvals ρ_star.posSemidef.isHermitian ⟨0, hD_pos⟩ - (1 - r₀)
    have hδ : 0 < δ := by linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfrob_t) (δ / 2) (by linarith)
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold frobNorm; exact Real.sqrt_nonneg _)] at hdist
    have hweyl := abs_sortedEigval_sub_le (ρseq (φ N)).posSemidef.isHermitian
      ρ_star.posSemidef.isHermitian ⟨0, hD_pos⟩
    have h1 := hρ_mix (φ N)
    linarith [(abs_le.mp hweyl).1]
  -- 2. `coherentInfoN (gadcCh γ p) n ρ_star = 0` by joint continuity
  have hval_zero : rawCoherentInfoN n γ p ρ_star.mat = 0 := by
    have hpair : Tendsto (fun m => (gseq (φ m), (ρseq (φ m)).mat)) atTop (𝓝 (γ, M)) :=
      (hg_tendsto.comp hφ_mono.tendsto_atTop).prodMk_nhds hM_tendsto
    have hcont := (continuousOn_rawCoherentInfoN n p).continuousWithinAt
      (Set.mk_mem_prod (⟨hγ0.le, hγ1.trans (by norm_num)⟩ : γ ∈ Set.Icc (0 : ℝ) 1) hM_mem)
    have hmem_pair : ∀ m, (gseq (φ m), (ρseq (φ m)).mat) ∈ Set.Icc (0 : ℝ) 1 ×ˢ densityMatSet (2 ^ n) :=
      fun m => ⟨⟨by linarith [(hg_mem (φ m)).1], by linarith [(hg_mem (φ m)).2]⟩, hmem (φ m)⟩
    have hlim1 : Tendsto (fun m => Real.log 2 * (rawCoherentInfoN n (gseq (φ m)) p (ρseq (φ m)).mat / (n : ℝ)))
        atTop (𝓝 (Real.log 2 * (rawCoherentInfoN n γ p M / (n : ℝ)))) :=
      (tendsto_const_nhds.mul ((hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
        (Eventually.of_forall hmem_pair))).div_const (n : ℝ)))
    have hlim2 : Tendsto (fun m => Qn n (gseq (φ m)) p) atTop (𝓝 (Qn n γ p)) := by
      have hc := (continuousOn_Qn_g hn p).continuousWithinAt
        (⟨hγ0.le, hγ1.trans (by norm_num)⟩ : γ ∈ Set.Icc (0 : ℝ) 1)
      exact hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hg_tendsto.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun m => ⟨by linarith [(hg_mem (φ m)).1], by linarith [(hg_mem (φ m)).2]⟩))
    have heq_seq : (fun m => Real.log 2 * (rawCoherentInfoN n (gseq (φ m)) p (ρseq (φ m)).mat / (n : ℝ))) =
        fun m => Qn n (gseq (φ m)) p := funext fun m => hρ_opt (φ m)
    rw [heq_seq] at hlim1
    have hlim_eq := tendsto_nhds_unique hlim1 hlim2
    rw [(gammaN_mem_and_eq_zero hn hp0.le (by linarith)).2] at hlim_eq
    have hlog2 : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hdiv0 : rawCoherentInfoN n γ p M / (n : ℝ) = 0 :=
      (mul_eq_zero.mp hlim_eq).resolve_left hlog2
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hn'
  exact ⟨ρ_star, by linarith, hval_zero⟩

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Lemma1Mixed
