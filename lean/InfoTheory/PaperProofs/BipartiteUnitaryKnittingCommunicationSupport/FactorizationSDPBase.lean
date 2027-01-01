import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Matrix.Block

/-!
# Factorization SDP, Multiplicativity, Channel Negativity, and Universal `L_e ≤ γ_PPT`

Formalizes Proposition 1 (`prop:sdp_campbell`) of `main.tex` together with the
universal lower bound `L_e(U) ≤ γ_PPT(U)` and the optimal-factorization extraction
driving Theorems 1 and 2:
- Spectral / SVD / Schatten Cauchy–Schwarz / variational trace-norm toolkit.
- Universal entanglement-robustness lower bound `L_e(U) ≤ γ_PPT(U)`.
- Equivalence of the `(d_A² + d_B²)`-dimensional factorization SDP `S_sdp(U)` and the
  factorization norm `S_fact(U)`.
- Weak and strong duality `S_sdp(U) = S_param(U)` with primal attainment via
  Hahn–Banach separation on the closed convex SDP cone.
- Optimal factorization `U^Γ = X_A^{1/2} K_0 X_B^{1/2}` with contraction `K_0` and
  the partial-transpose sandwich `-X_A ⊗ X_B ⪯ J_U^{T_B} ⪯ X_A ⊗ X_B`.
- Proposition 1(a): exact multiplicativity `S(U ⊗ V) = S(U) S(V)`.
- Proposition 1(b): diamond-norm identity `‖T_B ∘ U ∘ T_B‖_◇ = S(U)² = (L_e(U) + 1) / 2`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

section SpectralAndTraceNorm

/-- `posSemidefSqrt hA` is Hermitian. -/
lemma posSemidefSqrt_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (posSemidefSqrt hA).IsHermitian := by
  unfold posSemidefSqrt
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hd : Matrix.diagonal (star fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hd]

/-- `posSemidefSqrt hA` is positive semidefinite. -/
lemma posSemidefSqrt_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (posSemidefSqrt hA).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨posSemidefSqrt_isHermitian hA, fun x => ?_⟩
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let y : ι → ℂ := Uᴴ.mulVec x
  have hcalc : star x ⬝ᵥ (posSemidefSqrt hA).mulVec x =
      ∑ i : ι, ((Real.sqrt (hA.isHermitian.eigenvalues i) * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    have hstar : star x ᵥ* U = star y := by
      ext i
      simp only [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul, star_star, mul_comm]
    dsimp only [posSemidefSqrt]
    rw [Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hstar]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change star (y i) * ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) * y i) =
      ((Real.sqrt (hA.isHermitian.eigenvalues i) * ‖y i‖ ^ 2 : ℝ) : ℂ)
    rw [mul_left_comm, complex_star_mul_self]; push_cast; rfl
  rw [hcalc, ← Complex.ofReal_sum]
  exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

lemma frobNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNormSq_eq_trace_conjTranspose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    (frobNormSq A : ℂ) = (Aᴴ * A).trace := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [complex_star_mul_self]; norm_cast

lemma frobNormSq_eq_trace_mul_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    (frobNormSq A : ℂ) = (A * Aᴴ).trace := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [complex_mul_star_self]; norm_cast

lemma frobNormSq_eq_trace_conjTranspose_mul_re {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    frobNormSq A = (Aᴴ * A).trace.re := by
  have h := congr_arg Complex.re (frobNormSq_eq_trace_conjTranspose_mul A)
  simpa using h

lemma frobNormSq_eq_trace_mul_conjTranspose_re {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    frobNormSq A = (A * Aᴴ).trace.re := by
  have h := congr_arg Complex.re (frobNormSq_eq_trace_mul_conjTranspose A)
  simpa using h

lemma trace_posSemidef_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  have h := trace_mul_posSemidef_nonneg hA Matrix.PosSemidef.one
  simpa using h

lemma posSemidef_conj_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (B : Matrix ι κ ℂ) :
    (Bᴴ * A * B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.1.eq, Matrix.mul_assoc]
  · have hstar : star x ᵥ* Bᴴ = star (B.mulVec x) := by
      ext i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul, mul_comm]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hstar]
    exact hA.2 (B.mulVec x)

lemma posSemidef_mul_conj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.PosSemidef) (B : Matrix ι κ ℂ) :
    (B * A * Bᴴ).PosSemidef := by
  have h := posSemidef_conj_mul hA Bᴴ
  simpa [Matrix.conjTranspose_conjTranspose] using h

lemma posSemidef_le_smul_one_of_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ℝ}
    (ht : ∀ i, hA.isHermitian.eigenvalues i ≤ t) :
    ((t : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  · let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    let y : ι → ℂ := Uᴴ.mulVec x
    have hU : U * Uᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.prop
    have hspec := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hstar : star x ᵥ* U = star y := by
      ext i
      simp only [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul, star_star, mul_comm]
    have hdiff : (t : ℂ) • (1 : Matrix ι ι ℂ) - A =
        U * Matrix.diagonal (fun i => ((t - hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have hdiag_t : Matrix.diagonal (fun _ : ι => (t : ℂ)) = (t : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      calc (t : ℂ) • (1 : Matrix ι ι ℂ) - A
          = U * Matrix.diagonal (fun _ => (t : ℂ)) * Uᴴ -
              U * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hA.isHermitian.eigenvalues) * Uᴴ := by
              have h1 : (t : ℂ) • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ => (t : ℂ)) * Uᴴ := by
                rw [hdiag_t, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
              have h2 : A = U * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hA.isHermitian.eigenvalues) * Uᴴ := by
                simpa [U, Matrix.star_eq_conjTranspose] using hspec
              exact congr_arg₂ (· - ·) h1 h2
        _ = U * (Matrix.diagonal (fun _ => (t : ℂ)) -
              Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hA.isHermitian.eigenvalues)) * Uᴴ := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * Matrix.diagonal (fun i => ((t - hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
              have hd : Matrix.diagonal (fun _ : ι => (t : ℂ)) -
                  Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hA.isHermitian.eigenvalues) =
                  Matrix.diagonal (fun i => ((t - hA.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
                ext i j; by_cases h : i = j <;> simp [h]
              rw [hd]
    rw [hdiff, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    have hsum : ∑ i : ι, star (y i) * (((t - hA.isHermitian.eigenvalues i : ℝ) : ℂ) * y i) =
        ∑ i : ι, (((t - hA.isHermitian.eigenvalues i) * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, complex_star_mul_self]; push_cast; rfl
    rw [hsum, ← Complex.ofReal_sum]
    exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (ht i)) (sq_nonneg _))

lemma eig_le_of_posSemidef_le_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ℝ}
    (hle : ((t : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef) (i : ι) :
    hA.isHermitian.eigenvalues i ≤ t := by
  let v : ι → ℂ := fun k => (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) k i
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have hU := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.prop
    have h := congr_fun (congr_fun hU i) i
    simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h
  have hv_eig : A.mulVec v = (hA.isHermitian.eigenvalues i : ℂ) • v := by
    have hspec := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hU := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.prop
    ext k
    have h1 : (A * (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) k i =
        ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hA.isHermitian.eigenvalues)) k i := by
      have hmul : A * (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) =
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hA.isHermitian.eigenvalues) := by
        calc A * (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
            = ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
                Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hA.isHermitian.eigenvalues) *
                star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
              (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) :=
                congr_arg (fun M : Matrix ι ι ℂ => M * (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) hspec
          _ = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
                Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hA.isHermitian.eigenvalues) := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
      exact congr_fun (congr_fun hmul k) i
    rw [Matrix.mul_diagonal] at h1
    simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Pi.smul_apply, smul_eq_mul,
      mul_comm] using h1
  have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 v
  have hval : star v ⬝ᵥ ((t : ℂ) • (1 : Matrix ι ι ℂ) - A).mulVec v =
      ((t - hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, Complex.ofReal_sub]
  rw [hval] at h0
  have hre := (Complex.le_def.mp h0).1
  simp only [Complex.zero_re, Complex.ofReal_re] at hre
  linarith

/-- For PSD `A` on a nonempty index type, `A ⪯ t I` iff `spectralNorm A ≤ t`. -/
lemma posSemidef_le_smul_one_iff_spectralNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef ↔ spectralNorm A ≤ t := by
  have hAA : Aᴴ * A = A * A := by rw [hA.isHermitian.eq]
  have hP := Matrix.posSemidef_conjTranspose_mul_self A
  constructor
  · intro hle
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j, rfl⟩
    rw [Real.sqrt_le_left ht]
    have hsq : (((t ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A).PosSemidef := by
      have hA_eig : ∀ i, hA.isHermitian.eigenvalues i ≤ t :=
        eig_le_of_posSemidef_le_smul_one hA hle
      have hspec := hA.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hU := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.prop
      have hU' := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.prop
      have hdiag_t2 : Matrix.diagonal (fun _ : ι => ((t ^ 2 : ℝ) : ℂ)) = ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      have hA2 : A * A = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ 2 : ℝ) : ℂ)) *
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
        let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)
        have hU'c : Uᴴ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using hU'
        have hspec' : A = U * D * Uᴴ := by simpa [U, D, Matrix.star_eq_conjTranspose] using hspec
        calc A * A = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hspec']
          _ = U * (D * ((Uᴴ * U) * D)) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (D * D) * Uᴴ := by rw [hU'c, Matrix.one_mul]
          _ = U * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              congr 2
              dsimp only [D]
              rw [Matrix.diagonal_mul_diagonal]
              ext i j
              by_cases h : i = j
              · subst h; simp [sq]
              · simp [h]
      have hAA_diag : ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A =
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (fun i => ((t ^ 2 - (hA.isHermitian.eigenvalues i) ^ 2 : ℝ) : ℂ)) *
            (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        have hUc : (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
            (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using hU
        rw [hAA, hA2]
        calc ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - _
            = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
                Matrix.diagonal (fun _ => ((t ^ 2 : ℝ) : ℂ)) *
                (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ - _ := by
                congr 1
                rw [hdiag_t2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUc]
          _ = _ := by
                rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
                by_cases h : i = j <;> simp [h]
      rw [hAA_diag]
      apply posSemidef_mul_conj
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.zero_le_real.mpr (by
        have hi0 := hA.eigenvalues_nonneg i
        have hit := hA_eig i
        nlinarith)
    exact eig_le_of_posSemidef_le_smul_one hP hsq j
  · intro hsp
    apply posSemidef_le_smul_one_of_eig hA
    intro i
    have hsq : (((t ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A).PosSemidef := by
      have hb : BddAbove (Set.range fun j : ι => Real.sqrt (hP.isHermitian.eigenvalues j)) :=
        Set.Finite.bddAbove (Set.finite_range _)
      apply posSemidef_le_smul_one_of_eig hP
      intro j
      have hj : Real.sqrt (hP.isHermitian.eigenvalues j) ≤ t :=
        le_trans (le_csSup hb ⟨j, rfl⟩) hsp
      exact (Real.sqrt_le_left ht).mp hj
    let v : ι → ℂ := fun k => (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) k i
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have hU := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.prop
      have h := congr_fun (congr_fun hU i) i
      simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h
    have hv_eig : A.mulVec v = (hA.isHermitian.eigenvalues i : ℂ) • v := by
      have hspec := hA.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hU := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.prop
      ext k
      have hmul : A * (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) =
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
        calc A * (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
            = ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
                Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
                star (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
              (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) :=
                congr_arg (fun M : Matrix ι ι ℂ => M * (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) hspec
          _ = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
                Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
      have h1 := congr_fun (congr_fun hmul k) i
      rw [Matrix.mul_diagonal] at h1
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Pi.smul_apply, smul_eq_mul,
        mul_comm] using h1
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsq).2 v
    have hval : star v ⬝ᵥ (((t ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A).mulVec v =
        ((t ^ 2 - (hA.isHermitian.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
      rw [hAA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        hv_eig, Matrix.mulVec_smul, hv_eig, smul_smul, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      push_cast; ring
    rw [hval] at h0
    have hge : 0 ≤ t ^ 2 - (hA.isHermitian.eigenvalues i) ^ 2 := by
      have := (Complex.le_def.mp h0).1
      rw [Complex.zero_re, Complex.ofReal_re] at this; exact this
    have hi0 := hA.eigenvalues_nonneg i
    nlinarith

lemma spectralNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (M : Matrix ι κ ℂ) : 0 ≤ spectralNorm M := by
  have hb : BddAbove (Set.range fun j : κ =>
      Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues j)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  obtain ⟨j⟩ := ‹Nonempty κ›
  exact le_trans (Real.sqrt_nonneg _) (le_csSup hb ⟨j, rfl⟩)

lemma traceNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) : 0 ≤ traceNorm M :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

noncomputable def svdSigma {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (j : κ) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues j)

noncomputable def svdRight {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (j : κ) : κ → ℂ :=
  fun k => ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) k j

noncomputable def svdLeft {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (j : κ) : ι → ℂ :=
  if svdSigma M j = 0 then 0 else ((svdSigma M j : ℂ)⁻¹) • M.mulVec (svdRight M j)

set_option maxHeartbeats 400000 in
/-- Singular value decomposition of any finite complex matrix `M : Matrix ι κ ℂ`. -/
lemma matrix_svd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) :
    (∀ i j, star (svdRight M i) ⬝ᵥ svdRight M j = if i = j then 1 else 0) ∧
    (∀ i j, star (svdLeft M i) ⬝ᵥ svdLeft M j = if i = j ∧ svdSigma M i ≠ 0 then 1 else 0) ∧
    M = ∑ j : κ, (svdSigma M j : ℂ) • vecOuter (svdLeft M j) (svdRight M j) := by
  let hP := Matrix.posSemidef_conjTranspose_mul_self M
  let σ : κ → ℝ := svdSigma M
  let v : κ → (κ → ℂ) := svdRight M
  let u : κ → (ι → ℂ) := svdLeft M
  have hU_l : (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ *
      (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hP.isHermitian.eigenvectorUnitary.prop
  have hv_orth : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have h := congr_fun (congr_fun hU_l i) j
    simpa [v, svdRight, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply,
      Matrix.one_apply] using h
  have hv_eig : ∀ j, (Mᴴ * M).mulVec (v j) = ((σ j ^ 2 : ℝ) : ℂ) • v j := by
    intro j
    have hspec := hP.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext k
    have hmul : (Mᴴ * M) * (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) =
        (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) := by
      calc (Mᴴ * M) * (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)
          = ((hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) *
              Matrix.diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) *
              star (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)) *
            (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) :=
              congr_arg (fun X : Matrix κ κ ℂ => X * (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)) hspec
        _ = (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) *
              Matrix.diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) := by
            rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, hU_l, Matrix.mul_one]
    have h1 := congr_fun (congr_fun hmul k) j
    rw [Matrix.mul_diagonal] at h1
    have hsq : σ j ^ 2 = hP.isHermitian.eigenvalues j := Real.sq_sqrt (hP.eigenvalues_nonneg j)
    rw [hsq]
    simpa [v, svdRight, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Pi.smul_apply, smul_eq_mul,
      mul_comm] using h1
  have hMv_inner : ∀ i j, star (M.mulVec (v i)) ⬝ᵥ M.mulVec (v j) =
      if i = j then ((σ j ^ 2 : ℝ) : ℂ) else 0 := by
    intro i j
    have hstar : star (M.mulVec (v i)) = star (v i) ᵥ* Mᴴ := by
      ext r
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul, mul_comm]
    rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hv_eig j, dotProduct_smul,
      hv_orth i j, smul_eq_mul]
    split_ifs <;> simp
  have hu_orth : ∀ i j, star (u i) ⬝ᵥ u j = if i = j ∧ σ i ≠ 0 then 1 else 0 := by
    intro i j
    dsimp only [u, svdLeft]
    by_cases hi : σ i = 0
    · simp [hi, σ]
    · by_cases hj : σ j = 0
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp [hi, hj, hij, σ]
      · simp only [hi, hj, σ, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
        rw [star_smul, smul_dotProduct, dotProduct_smul, hMv_inner i j]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
            Complex.ofReal_pow, sq, hi, ne_eq, not_false_eq_true, and_self]
          have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
          rw [Complex.ofReal_mul]
          calc (σ i : ℂ)⁻¹ * ((σ i : ℂ)⁻¹ * ((σ i : ℂ) * (σ i : ℂ)))
              = ((σ i : ℂ)⁻¹ * (σ i : ℂ)) * ((σ i : ℂ)⁻¹ * (σ i : ℂ)) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hne, mul_one]
        · simp [hij]
  refine ⟨hv_orth, hu_orth, ?_⟩
  -- Check equality by multiplying on the right by the unitary eigenvector matrix U
  let U := (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)
  have hU_r : U * Uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hP.isHermitian.eigenvectorUnitary.prop
  suffices hmul : M * U = (∑ j : κ, (σ j : ℂ) • vecOuter (u j) (v j)) * U by
    calc M = M * (U * Uᴴ) := by rw [hU_r, Matrix.mul_one]
      _ = (M * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = ((∑ j : κ, (σ j : ℂ) • vecOuter (u j) (v j)) * U) * Uᴴ := by rw [hmul]
      _ = ∑ j : κ, (σ j : ℂ) • vecOuter (u j) (v j) := by rw [Matrix.mul_assoc, hU_r, Matrix.mul_one]
  ext r k
  have hL : (M * U) r k = M.mulVec (v k) r := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, svdRight, U]
  have hR : ((∑ j : κ, (σ j : ℂ) • vecOuter (u j) (v j)) * U) r k =
      ((σ k : ℂ) • u k) r := by
    rw [Matrix.sum_mul]
    simp only [Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, vecOuter, Matrix.of_apply, Pi.smul_apply]
    have hterm : ∀ j : κ,
        (σ j : ℂ) * ∑ c : κ, u j r * star (v j c) * U c k =
        (σ j : ℂ) * u j r * (star (v j) ⬝ᵥ v k) := by
      intro j
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hvU : U c k = v k c := by dsimp only [U, v, svdRight, hP]
      rw [hvU]; ring
    simp_rw [hterm, hv_orth]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hL, hR]
  dsimp only [u, svdLeft]
  by_cases hk : σ k = 0
  · simp only [hk, σ, ↓reduceIte, Complex.ofReal_zero, zero_smul, Pi.zero_apply]
    have h0 := hMv_inner k k
    simp only [↓reduceIte, hk, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Complex.ofReal_zero] at h0
    have hsum0 : ∑ i : ι, ‖M.mulVec (v k) i‖ ^ 2 = 0 := by
      have hre := congr_arg Complex.re h0
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
      have hconv : ∑ i : ι, (star (M.mulVec (v k) i) * M.mulVec (v k) i).re =
          ∑ i : ι, ‖M.mulVec (v k) i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [complex_star_mul_self, ← Complex.ofReal_pow, Complex.ofReal_re]
      linarith
    have hr0 : ‖M.mulVec (v k) r‖ ^ 2 = 0 :=
      le_antisymm (by
        calc ‖M.mulVec (v k) r‖ ^ 2
            ≤ ∑ i : ι, ‖M.mulVec (v k) i‖ ^ 2 :=
              Finset.single_le_sum (f := fun i => ‖M.mulVec (v k) i‖ ^ 2)
                (fun i _ => sq_nonneg _) (Finset.mem_univ r)
          _ = 0 := hsum0)
        (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr0)
  · simp only [hk, σ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have hne : (σ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Schatten Cauchy–Schwarz inequality: `‖L R‖₁ ≤ ‖L‖₂ ‖R‖₂`. -/
theorem traceNorm_mul_le_frob {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (L : Matrix ι κ ℂ) (R : Matrix κ μ ℂ) :
    traceNorm (L * R) ≤ frobNorm L * frobNorm R := by
  let M := L * R
  obtain ⟨hv_orth, hu_orth, hsvd⟩ := matrix_svd M
  let hP := Matrix.posSemidef_conjTranspose_mul_self M
  let σ : μ → ℝ := svdSigma M
  let v : μ → (μ → ℂ) := svdRight M
  let u : μ → (ι → ℂ) := svdLeft M
  -- For each j, σ j = ⟨u j, M v j⟩ = ⟨Lᴴ u j, R v j⟩ ≤ ‖Lᴴ u j‖₂ ‖R v j‖₂
  have hterm : ∀ j : μ,
      σ j ≤ Real.sqrt (∑ c : κ, ‖Lᴴ.mulVec (u j) c‖ ^ 2) *
            Real.sqrt (∑ c : κ, ‖R.mulVec (v j) c‖ ^ 2) := by
    intro j
    by_cases hj : σ j = 0
    · rw [hj]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hinner : (σ j : ℂ) = star (Lᴴ.mulVec (u j)) ⬝ᵥ R.mulVec (v j) := by
        have h1 : star (u j) ⬝ᵥ M.mulVec (v j) = (σ j : ℂ) := by
          have hu_eq : M.mulVec (v j) = (σ j : ℂ) • u j := by
            dsimp only [u, svdLeft]; rw [if_neg hj, smul_smul,
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hj), one_smul]
          rw [hu_eq, dotProduct_smul, hu_orth j j, if_pos ⟨rfl, hj⟩, smul_eq_mul, mul_one]
        rw [← h1]
        have hstar : star (Lᴴ.mulVec (u j)) = star (u j) ᵥ* L := by
          ext c
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            Pi.star_apply, star_sum, star_mul, star_star, mul_comm]
        rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hle : σ j ≤ ∑ c : κ, ‖Lᴴ.mulVec (u j) c‖ * ‖R.mulVec (v j) c‖ := by
        have hσ0 : 0 ≤ σ j := Real.sqrt_nonneg _
        calc σ j = ‖(σ j : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ0]
          _ = ‖∑ c : κ, star (Lᴴ.mulVec (u j) c) * R.mulVec (v j) c‖ := by
              rw [hinner]; rfl
          _ ≤ ∑ c : κ, ‖star (Lᴴ.mulVec (u j) c) * R.mulVec (v j) c‖ := norm_sum_le _ _
          _ = ∑ c : κ, ‖Lᴴ.mulVec (u j) c‖ * ‖R.mulVec (v j) c‖ := by
              refine Finset.sum_congr rfl fun c _ => by rw [norm_mul, norm_star]
      exact le_trans hle (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _)
  have hsum : traceNorm M ≤
      Real.sqrt (∑ j : μ, ∑ c : κ, ‖Lᴴ.mulVec (u j) c‖ ^ 2) *
      Real.sqrt (∑ j : μ, ∑ c : κ, ‖R.mulVec (v j) c‖ ^ 2) := by
    calc traceNorm M = ∑ j : μ, σ j := rfl
      _ ≤ ∑ j : μ, Real.sqrt (∑ c : κ, ‖Lᴴ.mulVec (u j) c‖ ^ 2) *
            Real.sqrt (∑ c : κ, ‖R.mulVec (v j) c‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm j
      _ ≤ Real.sqrt (∑ j : μ, (Real.sqrt (∑ c : κ, ‖Lᴴ.mulVec (u j) c‖ ^ 2)) ^ 2) *
            Real.sqrt (∑ j : μ, (Real.sqrt (∑ c : κ, ‖R.mulVec (v j) c‖ ^ 2)) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = _ := by
            congr 2 <;> refine Finset.sum_congr rfl fun j _ =>
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Bound the two sums by frobNormSq L and frobNormSq R
  have hRsum : ∑ j : μ, ∑ c : κ, ‖R.mulVec (v j) c‖ ^ 2 = frobNormSq R := by
    have hU : (hP.isHermitian.eigenvectorUnitary : Matrix μ μ ℂ) *
        (hP.isHermitian.eigenvectorUnitary : Matrix μ μ ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hP.isHermitian.eigenvectorUnitary.prop
    have h1 : ((∑ j : μ, ∑ c : κ, ‖R.mulVec (v j) c‖ ^ 2 : ℝ) : ℂ) = (R * Rᴴ).trace := by
      have hket : ∑ j : μ, ketbra (v j) = 1 := by
        ext a b
        have h := congr_fun (congr_fun hU a) b
        simpa [Matrix.sum_apply, ketbra, vecOuter, Matrix.of_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, v, svdRight] using h
      calc ((∑ j : μ, ∑ c : κ, ‖R.mulVec (v j) c‖ ^ 2 : ℝ) : ℂ)
          = ∑ j : μ, (Rᴴ * R * ketbra (v j)).trace := by
              push_cast
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [trace_mul_ketbra]
              have hstar : star (R.mulVec (v j)) = star (v j) ᵥ* Rᴴ := by
                ext c
                simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                  Pi.star_apply, star_sum, star_mul, mul_comm]
              calc ∑ c : κ, (‖R.mulVec (v j) c‖ ^ 2 : ℂ)
                  = star (R.mulVec (v j)) ⬝ᵥ R.mulVec (v j) := by
                      simp only [dotProduct, Pi.star_apply]
                      refine Finset.sum_congr rfl fun c _ => (complex_star_mul_self _).symm
                _ = star (v j) ⬝ᵥ (Rᴴ * R).mulVec (v j) := by
                      rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = (Rᴴ * R * ∑ j : μ, ketbra (v j)).trace := by
              rw [Matrix.mul_sum, Matrix.trace_sum]
        _ = (Rᴴ * R).trace := by rw [hket, Matrix.mul_one]
        _ = (R * Rᴴ).trace := Matrix.trace_mul_comm Rᴴ R
    have hre := congr_arg Complex.re h1
    rw [Complex.ofReal_re, ← frobNormSq_eq_trace_mul_conjTranspose_re] at hre
    exact hre
  have hLsum : ∑ j : μ, ∑ c : κ, ‖Lᴴ.mulVec (u j) c‖ ^ 2 ≤ frobNormSq L := by
    let P_u : Matrix ι ι ℂ := ∑ j : μ, ketbra (u j)
    have hPu_le : (1 - P_u).PosSemidef := by
      -- P_u² = P_u (orthogonal projection since u is sub-orthonormal)
      have hPu_herm : P_u.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun j _ => (ketbra_isHermitian _).eq
      have hPu_sq : P_u * P_u = P_u := by
        dsimp only [P_u]
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_sum]
        have hterm2 : ∀ j : μ, ketbra (u i) * ketbra (u j) =
            (star (u i) ⬝ᵥ u j) • vecOuter (u i) (u j) := by
          intro j; ext a b
          simp only [Matrix.mul_apply, ketbra, vecOuter, Matrix.of_apply, Matrix.smul_apply,
            smul_eq_mul, dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        simp_rw [hterm2]
        simp only [u, σ, hu_orth]
        by_cases hi : σ i = 0
        · simp only [hi, σ, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_smul,
            Finset.sum_const_zero]
          ext a b; simp [u, svdLeft, σ, hi, ketbra, vecOuter]
        · rw [Finset.sum_eq_single i]
          · simp only [hi, σ, ne_eq, not_false_eq_true, and_self, ↓reduceIte, one_smul]; rfl
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
      have h1sub : (1 - P_u) = (1 - P_u)ᴴ * (1 - P_u) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPu_herm.eq]
        calc 1 - P_u = 1 - P_u - (P_u - P_u * P_u) := by rw [hPu_sq, sub_self, sub_zero]
          _ = (1 - P_u) * (1 - P_u) := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [h1sub]
      exact Matrix.posSemidef_conjTranspose_mul_self (1 - P_u)
    have htr_nonneg : 0 ≤ ((L * Lᴴ) * (1 - P_u)).trace.re :=
      trace_mul_posSemidef_nonneg (by
        have h := Matrix.posSemidef_conjTranspose_mul_self Lᴴ
        simpa [Matrix.conjTranspose_conjTranspose] using h) hPu_le
    have hL_eq : ((∑ j : μ, ∑ c : κ, ‖Lᴴ.mulVec (u j) c‖ ^ 2 : ℝ) : ℂ) =
        ((L * Lᴴ) * P_u).trace := by
      dsimp only [P_u]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [trace_mul_ketbra]
      have hstar : star (Lᴴ.mulVec (u j)) = star (u j) ᵥ* L := by
        ext c
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul, star_star, mul_comm]
      calc ∑ c : κ, (‖Lᴴ.mulVec (u j) c‖ ^ 2 : ℂ)
          = star (Lᴴ.mulVec (u j)) ⬝ᵥ Lᴴ.mulVec (u j) := by
              simp only [dotProduct, Pi.star_apply]
              refine Finset.sum_congr rfl fun c _ => (complex_star_mul_self _).symm
        _ = star (u j) ⬝ᵥ (L * Lᴴ).mulVec (u j) := by
              rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hL_re := congr_arg Complex.re hL_eq
    rw [Complex.ofReal_re] at hL_re
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at htr_nonneg
    rw [frobNormSq_eq_trace_mul_conjTranspose_re]
    linarith
  calc traceNorm M
      ≤ Real.sqrt (∑ j : μ, ∑ c : κ, ‖Lᴴ.mulVec (u j) c‖ ^ 2) *
        Real.sqrt (∑ j : μ, ∑ c : κ, ‖R.mulVec (v j) c‖ ^ 2) := hsum
    _ ≤ Real.sqrt (frobNormSq L) * Real.sqrt (frobNormSq R) := by
        rw [hRsum]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hLsum) (Real.sqrt_nonneg _)
    _ = frobNorm L * frobNorm R := rfl

/-- Variational upper bound: for any contraction `W` (`Wᴴ W ⪯ 1`), `Re Tr(Wᴴ M) ≤ ‖M‖₁`. -/
lemma trace_mul_le_traceNorm_of_contraction {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {W M : Matrix ι κ ℂ} (hW : (1 - Wᴴ * W).PosSemidef) :
    (Wᴴ * M).trace.re ≤ traceNorm M := by
  obtain ⟨hv_orth, hu_orth, hsvd⟩ := matrix_svd M
  let hP := Matrix.posSemidef_conjTranspose_mul_self M
  let σ : κ → ℝ := svdSigma M
  let v : κ → (κ → ℂ) := svdRight M
  let u : κ → (ι → ℂ) := svdLeft M
  conv_lhs => rw [hsvd]
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have htr : (Wᴴ * vecOuter (u j) (v j)).trace = star (W.mulVec (v j)) ⬝ᵥ u j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      vecOuter, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  rw [htr]
  have hcs : (star (W.mulVec (v j)) ⬝ᵥ u j).re ≤ 1 := by
    have hnormW : ∑ r : ι, ‖W.mulVec (v j) r‖ ^ 2 ≤ 1 := by
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 (v j)
      have hstar : star (W.mulVec (v j)) = star (v j) ᵥ* Wᴴ := by
        ext r
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul, mul_comm]
      have h1 : star (v j) ⬝ᵥ (1 - Wᴴ * W).mulVec (v j) =
          1 - ∑ r : ι, (((‖W.mulVec (v j) r‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv_orth j j, if_pos rfl]
        congr 1
        calc star (v j) ⬝ᵥ (Wᴴ * W).mulVec (v j)
            = star (W.mulVec (v j)) ⬝ᵥ W.mulVec (v j) := by
                rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = ∑ r : ι, (((‖W.mulVec (v j) r‖ ^ 2 : ℝ) : ℂ)) := by
                simp only [dotProduct, Pi.star_apply]
                refine Finset.sum_congr rfl fun r _ => by rw [complex_star_mul_self, Complex.ofReal_pow]
      rw [h1] at h0
      have hre := (Complex.le_def.mp h0).1
      simp only [Complex.sub_re, Complex.one_re, Complex.re_sum, Complex.zero_re, Complex.ofReal_re] at hre
      linarith
    have hnormU : ∑ r : ι, ‖u j r‖ ^ 2 ≤ 1 := by
      have h1 : (∑ r : ι, (((‖u j r‖ ^ 2 : ℝ) : ℂ))) = star (u j) ⬝ᵥ u j := by
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun r _ => by rw [complex_star_mul_self, Complex.ofReal_pow]
      rw [hu_orth j j] at h1
      have hre := congr_arg Complex.re h1
      simp only [Complex.re_sum, Complex.ofReal_re] at hre
      split_ifs at hre <;> simp at hre <;> linarith
    calc (star (W.mulVec (v j)) ⬝ᵥ u j).re
        ≤ ‖star (W.mulVec (v j)) ⬝ᵥ u j‖ := Complex.re_le_norm _
      _ ≤ ∑ r : ι, ‖star (W.mulVec (v j) r) * u j r‖ := norm_sum_le _ _
      _ = ∑ r : ι, ‖W.mulVec (v j) r‖ * ‖u j r‖ :=
          Finset.sum_congr rfl fun r _ => by rw [norm_mul, norm_star]
      _ ≤ Real.sqrt (∑ r : ι, ‖W.mulVec (v j) r‖ ^ 2) * Real.sqrt (∑ r : ι, ‖u j r‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
          mul_le_mul (Real.sqrt_le_sqrt hnormW) (Real.sqrt_le_sqrt hnormU)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 1 := by norm_num
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hcs

/-- Every matrix `M` admits a partial-isometry contraction `W` (`Wᴴ W ⪯ 1` and `W Wᴴ ⪯ 1`)
    attaining `Re Tr(Wᴴ M) = ‖M‖₁`. -/
lemma exists_contraction_trace_eq_traceNorm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ) :
    ∃ W : Matrix ι κ ℂ,
      (1 - Wᴴ * W).PosSemidef ∧ (1 - W * Wᴴ).PosSemidef ∧ (Wᴴ * M).trace = (traceNorm M : ℂ) := by
  obtain ⟨hv_orth, hu_orth, hsvd⟩ := matrix_svd M
  let hP := Matrix.posSemidef_conjTranspose_mul_self M
  let σ : κ → ℝ := svdSigma M
  let v : κ → (κ → ℂ) := svdRight M
  let u : κ → (ι → ℂ) := svdLeft M
  let W : Matrix ι κ ℂ := ∑ j : κ, vecOuter (u j) (v j)
  have hWhW : Wᴴ * W = ∑ j : κ, (if σ j ≠ 0 then (1 : ℂ) else 0) • ketbra (v j) := by
    have hWh : Wᴴ = ∑ i : κ, vecOuter (v i) (u i) := by
      dsimp only [W]; rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b; simp [vecOuter, Matrix.conjTranspose_apply, mul_comm]
    rw [hWh]
    dsimp only [W]
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    have hterm : ∀ j : κ, vecOuter (v i) (u i) * vecOuter (u j) (v j) =
        (star (u i) ⬝ᵥ u j) • vecOuter (v i) (v j) := by
      intro j; ext a b
      simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hterm]
    simp only [u, σ, hu_orth]
    rw [Finset.sum_eq_single i]
    · by_cases hi : σ i = 0
      · simp [hi, σ]
      · simp only [hi, σ, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; rfl
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hWWh : W * Wᴴ = ∑ j : κ, ketbra (u j) := by
    have hWh : Wᴴ = ∑ i : κ, vecOuter (v i) (u i) := by
      dsimp only [W]; rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b; simp [vecOuter, Matrix.conjTranspose_apply, mul_comm]
    rw [hWh]
    dsimp only [W]
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    have hterm : ∀ j : κ, vecOuter (u i) (v i) * vecOuter (v j) (u j) =
        (star (v i) ⬝ᵥ v j) • vecOuter (u i) (u j) := by
      intro j; ext a b
      simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hterm]
    simp only [v, hv_orth]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_smul]; rfl
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h1_WhW : (1 - Wᴴ * W).PosSemidef := by
    have hU := Matrix.mem_unitaryGroup_iff.mp hP.isHermitian.eigenvectorUnitary.prop
    have hket : ∑ j : κ, ketbra (v j) = 1 := by
      ext a b
      have h := congr_fun (congr_fun hU a) b
      simpa [Matrix.sum_apply, ketbra, vecOuter, Matrix.of_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, v, svdRight] using h
    rw [hWhW, ← hket, ← Finset.sum_sub_distrib]
    refine posSemidef_sum Finset.univ _ fun j _ => ?_
    by_cases hj : σ j = 0
    · simp [hj, ketbra_posSemidef]
    · simp [hj, Matrix.PosSemidef.zero]
  have h1_WWh : (1 - W * Wᴴ).PosSemidef := by
    let P_u := W * Wᴴ
    have hPu_herm : P_u.IsHermitian := by
      dsimp only [P_u]; rw [hWWh, Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ => (ketbra_isHermitian _).eq
    have hPu_sq : P_u * P_u = P_u := by
      dsimp only [P_u]; rw [hWWh, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum]
      have hterm : ∀ j : κ, ketbra (u i) * ketbra (u j) =
          (star (u i) ⬝ᵥ u j) • vecOuter (u i) (u j) := by
        intro j; ext a b
        simp only [Matrix.mul_apply, ketbra, vecOuter, Matrix.of_apply, Matrix.smul_apply,
          smul_eq_mul, dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hterm]
      simp only [u, σ, hu_orth]
      by_cases hi : σ i = 0
      · simp only [hi, σ, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_smul,
          Finset.sum_const_zero]
        ext a b; simp [u, svdLeft, σ, hi, ketbra, vecOuter]
      · rw [Finset.sum_eq_single i]
        · simp only [hi, σ, ne_eq, not_false_eq_true, and_self, ↓reduceIte, one_smul]; rfl
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
    have h1sub : (1 - P_u) = (1 - P_u)ᴴ * (1 - P_u) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPu_herm.eq]
      calc 1 - P_u = 1 - P_u - (P_u - P_u * P_u) := by rw [hPu_sq, sub_self, sub_zero]
        _ = (1 - P_u) * (1 - P_u) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    change (1 - P_u).PosSemidef
    rw [h1sub]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - P_u)
  have htr : (Wᴴ * M).trace = (traceNorm M : ℂ) := by
    have hWh : Wᴴ = ∑ i : κ, vecOuter (v i) (u i) := by
      dsimp only [W]; rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b; simp [vecOuter, Matrix.conjTranspose_apply, mul_comm]
    conv_lhs => rw [hsvd, hWh]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    simp only [traceNorm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ j : κ, (vecOuter (v i) (u i) * ((svdSigma M j : ℂ) • vecOuter (svdLeft M j) (svdRight M j))).trace =
        (svdSigma M j : ℂ) * (star (svdLeft M i) ⬝ᵥ svdLeft M j) * (star (svdRight M j) ⬝ᵥ svdRight M i) := by
      intro j
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hmul : (vecOuter (v i) (u i) * vecOuter (svdLeft M j) (svdRight M j)).trace =
          (star (svdLeft M i) ⬝ᵥ svdLeft M j) * (star (svdRight M j) ⬝ᵥ svdRight M i) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter, Matrix.of_apply,
          dotProduct, Pi.star_apply, u, v]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hmul]; ring
    simp_rw [hterm, hu_orth, hv_orth]
    rw [Finset.sum_eq_single i]
    · by_cases hi : svdSigma M i = 0
      · simp only [hi, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Complex.ofReal_zero,
          zero_mul, mul_zero]
        exact (Complex.ofReal_eq_zero.mpr (by simpa [svdSigma] using hi)).symm
      · simp only [hi, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mul_one]
        rfl
    · intro j _ hji; simp [hji, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact ⟨W, h1_WhW, h1_WWh, htr⟩

/-- Kronecker supermultiplicativity of trace norm: `‖M₁‖₁ ‖M₂‖₁ ≤ ‖M₁ ⊗ M₂‖₁`. -/
lemma traceNorm_kron_ge {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    (M₁ : Matrix ι₁ κ₁ ℂ) (M₂ : Matrix ι₂ κ₂ ℂ) :
    traceNorm M₁ * traceNorm M₂ ≤ traceNorm (kron M₁ M₂) := by
  obtain ⟨W₁', hW₁', _, htr₁'⟩ := exists_contraction_trace_eq_traceNorm M₁
  obtain ⟨W₂', hW₂', _, htr₂'⟩ := exists_contraction_trace_eq_traceNorm M₂
  have hWk' : (1 - (kron W₁' W₂')ᴴ * kron W₁' W₂').PosSemidef := by
    rw [kron_conjTranspose, kron_mul, ← kron_one]
    have hsplit : kron (1 : Matrix κ₁ κ₁ ℂ) (1 : Matrix κ₂ κ₂ ℂ) - kron (W₁'ᴴ * W₁') (W₂'ᴴ * W₂') =
        kron (1 - W₁'ᴴ * W₁') 1 + kron (W₁'ᴴ * W₁') (1 - W₂'ᴴ * W₂') := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, kron, Matrix.of_apply]; ring
    rw [hsplit]
    exact (kron_posSemidef hW₁' Matrix.PosSemidef.one).add
      (kron_posSemidef (Matrix.posSemidef_conjTranspose_mul_self W₁') hW₂')
  have hle' := trace_mul_le_traceNorm_of_contraction (M := kron M₁ M₂) hWk'
  rw [kron_conjTranspose, kron_mul, kron_trace, htr₁', htr₂', ← Complex.ofReal_mul,
    Complex.ofReal_re] at hle'
  exact hle'

/-- For any difference of PSD matrices `A = P - Q`, `‖A‖₁ ≤ Tr(P + Q)`. -/
lemma traceNorm_le_trace_sum_of_diff_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    traceNorm (P - Q) ≤ (P + Q).trace.re := by
  obtain ⟨W, hW, _, htrC⟩ := exists_contraction_trace_eq_traceNorm (P - Q)
  have htr : (Wᴴ * (P - Q)).trace.re = traceNorm (P - Q) := by
    rw [htrC, Complex.ofReal_re]
  rw [← htr, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.trace_add, Complex.add_re]
  have hbound : ∀ {R : Matrix ι ι ℂ} (hR : R.PosSemidef) (s : ℝ), |s| ≤ 1 →
      s * (Wᴴ * R).trace.re ≤ R.trace.re := by
    intro R hR s hs
    conv_lhs => rw [posSemidef_eq_sum_ketbra hR]
    conv_rhs => rw [posSemidef_eq_sum_ketbra hR]
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let v : ι → ℂ := fun i => (hR.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i r
    have hv_norm : ∑ i : ι, ‖v i‖ ^ 2 = 1 := by
      have hU := Matrix.mem_unitaryGroup_iff'.mp hR.isHermitian.eigenvectorUnitary.prop
      rw [Matrix.star_eq_conjTranspose] at hU
      have h := congr_fun (congr_fun hU r) r
      have hre := congr_arg Complex.re h
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at hre
      have hconv : ∑ i : ι, (star (v i) * v i).re = ∑ i : ι, ‖v i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [complex_star_mul_self, ← Complex.ofReal_pow, Complex.ofReal_re]
      linarith
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      zero_mul, sub_zero, trace_ketbra_re, hv_norm, mul_one, trace_mul_ketbra]
    have hnormW : ∑ i : ι, ‖W.mulVec v i‖ ^ 2 ≤ 1 := by
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 v
      have hstar : star (W.mulVec v) = star v ᵥ* Wᴴ := by
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul, mul_comm]
      have hvv : star v ⬝ᵥ v = 1 := by
        simp only [dotProduct, Pi.star_apply]
        have : ∑ i : ι, star (v i) * v i = ∑ i : ι, (((‖v i‖ ^ 2 : ℝ) : ℂ)) :=
          Finset.sum_congr rfl fun i _ => by rw [complex_star_mul_self, Complex.ofReal_pow]
        rw [this, ← Complex.ofReal_sum, hv_norm, Complex.ofReal_one]
      have h1 : star v ⬝ᵥ (1 - Wᴴ * W).mulVec v = 1 - ∑ i : ι, (((‖W.mulVec v i‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hvv]
        congr 1
        calc star v ⬝ᵥ (Wᴴ * W).mulVec v
            = star (W.mulVec v) ⬝ᵥ W.mulVec v := by
                rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = ∑ i : ι, (((‖W.mulVec v i‖ ^ 2 : ℝ) : ℂ)) := by
                simp only [dotProduct, Pi.star_apply]
                refine Finset.sum_congr rfl fun i _ => by rw [complex_star_mul_self, Complex.ofReal_pow]
      rw [h1] at h0
      have hre := (Complex.le_def.mp h0).1
      simp only [Complex.sub_re, Complex.one_re, Complex.re_sum, Complex.zero_re, Complex.ofReal_re] at hre
      linarith
    have hq : |(star v ⬝ᵥ Wᴴ.mulVec v).re| ≤ 1 := by
      have hstar : star (W.mulVec v) = star v ᵥ* Wᴴ := by
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul, mul_comm]
      have heq : star v ⬝ᵥ Wᴴ.mulVec v = star (W.mulVec v) ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, hstar]
      rw [heq]
      calc |(star (W.mulVec v) ⬝ᵥ v).re|
          ≤ ‖star (W.mulVec v) ⬝ᵥ v‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ i : ι, ‖star (W.mulVec v i) * v i‖ := norm_sum_le _ _
        _ = ∑ i : ι, ‖W.mulVec v i‖ * ‖v i‖ :=
            Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
        _ ≤ Real.sqrt (∑ i : ι, ‖W.mulVec v i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ ≤ Real.sqrt 1 * Real.sqrt 1 := by
            rw [hv_norm]
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnormW) (Real.sqrt_nonneg _)
        _ = 1 := by norm_num
    have hle1 : s * (star v ⬝ᵥ Wᴴ.mulVec v).re ≤ 1 :=
      le_trans (le_abs_self _) (by rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (star v ⬝ᵥ Wᴴ.mulVec v).re])
    calc s * (hR.isHermitian.eigenvalues r * (star v ⬝ᵥ Wᴴ.mulVec v).re)
        = hR.isHermitian.eigenvalues r * (s * (star v ⬝ᵥ Wᴴ.mulVec v).re) := by ring
      _ ≤ hR.isHermitian.eigenvalues r * 1 :=
          mul_le_mul_of_nonneg_left hle1 (hR.eigenvalues_nonneg r)
      _ = hR.isHermitian.eigenvalues r := mul_one _
  have h1 := hbound hP 1 (by norm_num)
  have h2 := hbound hQ (-1) (by norm_num)
  linarith

/-- Key PPT lemma: if `W Wᴴ ⪯ 1`, then `(ketbra (vec W))^{T_B} ⪯ 1`. -/
lemma contraction_ketbra_partialTransposeB_le_one {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι κ ℂ} (hW : (1 - W * Wᴴ).PosSemidef) :
    (1 - partialTransposeB (ketbra (fun p : ι × κ => W p.1 p.2))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    congr 1
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [partialTransposeB, ketbra, vecOuter, Matrix.conjTranspose_apply, mul_comm]
  · -- Write X_{a, b} = x (a, b) and A = Xᴴ * W : Matrix κ κ ℂ
    let X : Matrix ι κ ℂ := Matrix.of fun a b => x (a, b)
    let A : Matrix κ κ ℂ := Xᴴ * W
    have hquad : star x ⬝ᵥ (partialTransposeB (ketbra (fun p : ι × κ => W p.1 p.2))).mulVec x =
        ∑ b : κ, ∑ b' : κ, A b b' * star (A b' b) := by
      simp only [dotProduct, Matrix.mulVec, partialTransposeB, ketbra, vecOuter, Matrix.of_apply,
        Fintype.sum_prod_type, Pi.star_apply, A, X, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul, star_star]
      -- Reorder sums to (b, b', a, a')
      calc ∑ a : ι, ∑ b : κ, star (x (a, b)) *
              ∑ a' : ι, ∑ b' : κ, W a b' * star (W a' b) * x (a', b')
          = ∑ a : ι, ∑ b : κ, ∑ a' : ι, ∑ b' : κ,
              star (x (a, b)) * W a b' * (x (a', b') * star (W a' b)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b' _ => by ring
        _ = ∑ b : κ, ∑ b' : κ, ∑ a : ι, ∑ a' : ι,
              star (x (a, b)) * W a b' * (x (a', b') * star (W a' b)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              trans (∑ a : ι, ∑ b' : κ, ∑ a' : ι,
                star (x (a, b)) * W a b' * (x (a', b') * star (W a' b)))
              · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
              · rw [Finset.sum_comm]
        _ = ∑ b : κ, ∑ b' : κ,
              (∑ a : ι, star (x (a, b)) * W a b') *
              (∑ a' : ι, x (a', b') * star (W a' b)) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        _ = _ := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
              congr 1; refine Finset.sum_congr rfl fun a' _ => by ring
    have hreal_quad : (star x ⬝ᵥ (partialTransposeB (ketbra (fun p : ι × κ => W p.1 p.2))).mulVec x).im = 0 := by
      rw [hquad]
      have hconj : star (∑ b : κ, ∑ b' : κ, A b b' * star (A b' b)) =
          ∑ b : κ, ∑ b' : κ, A b b' * star (A b' b) := by
        simp only [star_sum, star_mul, star_star]
        rw [Finset.sum_comm]
      exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
    have hnormA : frobNormSq A ≤ ∑ p : ι × κ, ‖x p‖ ^ 2 := by
      have h0 : 0 ≤ (X * Xᴴ * (1 - W * Wᴴ)).trace.re :=
        trace_mul_posSemidef_nonneg (by
          have h := Matrix.posSemidef_conjTranspose_mul_self Xᴴ
          simpa [Matrix.conjTranspose_conjTranspose] using h) hW
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at h0
      have hA_tr : frobNormSq A = (X * Xᴴ * (W * Wᴴ)).trace.re := by
        rw [frobNormSq_eq_trace_mul_conjTranspose_re]
        dsimp only [A]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        congr 1
        calc (Xᴴ * W * (Wᴴ * X)).trace
            = (Xᴴ * (W * Wᴴ * X)).trace := by simp only [Matrix.mul_assoc]
          _ = (W * Wᴴ * X * Xᴴ).trace := Matrix.trace_mul_comm _ _
          _ = (X * Xᴴ * (W * Wᴴ)).trace := by
              rw [Matrix.mul_assoc (W * Wᴴ), Matrix.trace_mul_comm (W * Wᴴ)]
      have hX_tr : (X * Xᴴ).trace.re = ∑ p : ι × κ, ‖x p‖ ^ 2 := by
        rw [← frobNormSq_eq_trace_mul_conjTranspose_re]
        simp [frobNormSq, X, Fintype.sum_prod_type]
      linarith
    have hcs : (∑ b : κ, ∑ b' : κ, A b b' * star (A b' b)).re ≤ frobNormSq A := by
      calc (∑ b : κ, ∑ b' : κ, A b b' * star (A b' b)).re
          ≤ ‖∑ b : κ, ∑ b' : κ, A b b' * star (A b' b)‖ := Complex.re_le_norm _
        _ ≤ ∑ b : κ, ∑ b' : κ, ‖A b b' * star (A b' b)‖ :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ = ∑ p : κ × κ, ‖A p.1 p.2‖ * ‖A p.2 p.1‖ := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by
              rw [norm_mul, norm_star]
        _ ≤ Real.sqrt (∑ p : κ × κ, ‖A p.1 p.2‖ ^ 2) *
            Real.sqrt (∑ p : κ × κ, ‖A p.2 p.1‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = frobNormSq A := by
            have h1 : ∑ p : κ × κ, ‖A p.1 p.2‖ ^ 2 = frobNormSq A := by
              rw [Fintype.sum_prod_type]; rfl
            have h2 : ∑ p : κ × κ, ‖A p.2 p.1‖ ^ 2 = frobNormSq A := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
            rw [h1, h2, Real.mul_self_sqrt (frobNormSq_nonneg A)]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.le_def]
    have hxx : star x ⬝ᵥ x = ((∑ p : ι × κ, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [complex_star_mul_self, Complex.ofReal_pow]
    rw [hxx]
    constructor
    · simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re]
      rw [hquad]
      linarith
    · simp only [Complex.zero_im, Complex.sub_im, Complex.ofReal_im, hreal_quad, sub_self]

end SpectralAndTraceNorm

section ExtendedChoiAndDiamondNorm

/-- Action of a bipartite linear map with Choi matrix `J` on an extended operator `ρ`
    on `γ × (α × β)`. -/
def applyChoiExt {γ α β : Type*} [Fintype α] [Fintype β]
    (J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (ρ : Matrix (γ × (α × β)) (γ × (α × β)) ℂ) :
    Matrix (γ × (α × β)) (γ × (α × β)) ℂ :=
  Matrix.of fun ⟨r, a_o, b_o⟩ ⟨r', a_o', b_o'⟩ =>
    ∑ a_i : α, ∑ b_i : β, ∑ a_i' : α, ∑ b_i' : β,
      J ((a_i, a_o), (b_i, b_o)) ((a_i', a_o'), (b_i', b_o')) *
      ρ (r, a_i, b_i) (r', a_i', b_i')

lemma applyChoiExt_add {γ α β : Type*} [Fintype α] [Fintype β]
    (J₁ J₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (ρ : Matrix (γ × (α × β)) (γ × (α × β)) ℂ) :
    applyChoiExt (J₁ + J₂) ρ = applyChoiExt J₁ ρ + applyChoiExt J₂ ρ := by
  ext ⟨r, a_o, b_o⟩ ⟨r', a_o', b_o'⟩
  simp only [applyChoiExt, Matrix.add_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]

lemma applyChoiExt_sub {γ α β : Type*} [Fintype α] [Fintype β]
    (J₁ J₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (ρ : Matrix (γ × (α × β)) (γ × (α × β)) ℂ) :
    applyChoiExt (J₁ - J₂) ρ = applyChoiExt J₁ ρ - applyChoiExt J₂ ρ := by
  ext ⟨r, a_o, b_o⟩ ⟨r', a_o', b_o'⟩
  simp only [applyChoiExt, Matrix.sub_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]

lemma applyChoiExt_smul {γ α β : Type*} [Fintype α] [Fintype β]
    (c : ℂ) (J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (ρ : Matrix (γ × (α × β)) (γ × (α × β)) ℂ) :
    applyChoiExt (c • J) ρ = c • applyChoiExt J ρ := by
  ext ⟨r, a_o, b_o⟩ ⟨r', a_o', b_o'⟩
  simp only [applyChoiExt, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

lemma applyChoiExt_posSemidef {γ α β : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    {ρ : Matrix (γ × (α × β)) (γ × (α × β)) ℂ}
    (hJ : J.PosSemidef) (hρ : ρ.PosSemidef) :
    (applyChoiExt J ρ).PosSemidef := by
  have hsum : applyChoiExt J ρ =
      ∑ r₁ : (α × α) × (β × β), ∑ r₂ : γ × (α × β),
        ((hJ.isHermitian.eigenvalues r₁ * hρ.isHermitian.eigenvalues r₂ : ℝ) : ℂ) •
        ketbra (fun p : γ × (α × β) => ∑ a_i : α, ∑ b_i : β,
          hJ.isHermitian.eigenvectorUnitary.1 ((a_i, p.2.1), (b_i, p.2.2)) r₁ *
          hρ.isHermitian.eigenvectorUnitary.1 (p.1, a_i, b_i) r₂) := by
    conv_lhs => rw [posSemidef_eq_sum_ketbra hJ, posSemidef_eq_sum_ketbra hρ]
    ext ⟨r, a_o, b_o⟩ ⟨r', a_o', b_o'⟩
    simp only [applyChoiExt, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ketbra, vecOuter, star_sum, star_mul, Complex.ofReal_mul]
    have hprod : ∀ a_i b_i a_i' b_i',
        (∑ r₁, (hJ.isHermitian.eigenvalues r₁ : ℂ) *
          (hJ.isHermitian.eigenvectorUnitary.1 ((a_i, a_o), (b_i, b_o)) r₁ *
           star (hJ.isHermitian.eigenvectorUnitary.1 ((a_i', a_o'), (b_i', b_o')) r₁))) *
        (∑ r₂, (hρ.isHermitian.eigenvalues r₂ : ℂ) *
          (hρ.isHermitian.eigenvectorUnitary.1 (r, a_i, b_i) r₂ *
           star (hρ.isHermitian.eigenvectorUnitary.1 (r', a_i', b_i') r₂))) =
        ∑ r₁, ∑ r₂,
          (hJ.isHermitian.eigenvalues r₁ : ℂ) * (hρ.isHermitian.eigenvalues r₂ : ℂ) *
          ((hJ.isHermitian.eigenvectorUnitary.1 ((a_i, a_o), (b_i, b_o)) r₁ *
            hρ.isHermitian.eigenvectorUnitary.1 (r, a_i, b_i) r₂) *
           (star (hρ.isHermitian.eigenvectorUnitary.1 (r', a_i', b_i') r₂) *
            star (hJ.isHermitian.eigenvectorUnitary.1 ((a_i', a_o'), (b_i', b_o')) r₁))) := by
      intro a_i b_i a_i' b_i'
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => by ring
    simp_rw [hprod]
    -- Collapse both sides to a single sum over (r₁, r₂, a_i, b_i, a_i', b_i')
    have hR : ∀ r₁ r₂,
        (hJ.isHermitian.eigenvalues r₁ : ℂ) * (hρ.isHermitian.eigenvalues r₂ : ℂ) *
        ((∑ a_i, ∑ b_i,
            hJ.isHermitian.eigenvectorUnitary.1 ((a_i, a_o), (b_i, b_o)) r₁ *
            hρ.isHermitian.eigenvectorUnitary.1 (r, a_i, b_i) r₂) *
         (∑ a_i', ∑ b_i',
            star (hρ.isHermitian.eigenvectorUnitary.1 (r', a_i', b_i') r₂) *
            star (hJ.isHermitian.eigenvectorUnitary.1 ((a_i', a_o'), (b_i', b_o')) r₁))) =
        ∑ a_i, ∑ b_i, ∑ a_i', ∑ b_i',
          (hJ.isHermitian.eigenvalues r₁ : ℂ) * (hρ.isHermitian.eigenvalues r₂ : ℂ) *
          ((hJ.isHermitian.eigenvectorUnitary.1 ((a_i, a_o), (b_i, b_o)) r₁ *
            hρ.isHermitian.eigenvectorUnitary.1 (r, a_i, b_i) r₂) *
           (star (hρ.isHermitian.eigenvectorUnitary.1 (r', a_i', b_i') r₂) *
            star (hJ.isHermitian.eigenvectorUnitary.1 ((a_i', a_o'), (b_i', b_o')) r₁))) := by
      intro r₁ r₂
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a_i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b_i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a_i' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hRHS_eq : (∑ r₁, ∑ r₂,
        (hJ.isHermitian.eigenvalues r₁ : ℂ) * (hρ.isHermitian.eigenvalues r₂ : ℂ) *
        ((∑ a_i, ∑ b_i,
            hJ.isHermitian.eigenvectorUnitary.1 ((a_i, a_o), (b_i, b_o)) r₁ *
            hρ.isHermitian.eigenvectorUnitary.1 (r, a_i, b_i) r₂) *
         (∑ a_i', ∑ b_i',
            star (hρ.isHermitian.eigenvectorUnitary.1 (r', a_i', b_i') r₂) *
            star (hJ.isHermitian.eigenvectorUnitary.1 ((a_i', a_o'), (b_i', b_o')) r₁)))) =
        ∑ r₁, ∑ r₂, ∑ a_i, ∑ b_i, ∑ a_i', ∑ b_i',
          (hJ.isHermitian.eigenvalues r₁ : ℂ) * (hρ.isHermitian.eigenvalues r₂ : ℂ) *
          ((hJ.isHermitian.eigenvectorUnitary.1 ((a_i, a_o), (b_i, b_o)) r₁ *
            hρ.isHermitian.eigenvectorUnitary.1 (r, a_i, b_i) r₂) *
           (star (hρ.isHermitian.eigenvectorUnitary.1 (r', a_i', b_i') r₂) *
            star (hJ.isHermitian.eigenvectorUnitary.1 ((a_i', a_o'), (b_i', b_o')) r₁))) :=
      Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => hR r₁ r₂
    rw [hRHS_eq]
    -- Swap sums via Fintype.sum_prod_type
    let f : ((α × β) × (α × β)) → (((α × α) × (β × β)) × (γ × (α × β))) → ℂ :=
      fun ⟨⟨a_i, b_i⟩, ⟨a_i', b_i'⟩⟩ ⟨r₁, r₂⟩ =>
        (hJ.isHermitian.eigenvalues r₁ : ℂ) * (hρ.isHermitian.eigenvalues r₂ : ℂ) *
        ((hJ.isHermitian.eigenvectorUnitary.1 ((a_i, a_o), (b_i, b_o)) r₁ *
          hρ.isHermitian.eigenvectorUnitary.1 (r, a_i, b_i) r₂) *
         (star (hρ.isHermitian.eigenvectorUnitary.1 (r', a_i', b_i') r₂) *
          star (hJ.isHermitian.eigenvectorUnitary.1 ((a_i', a_o'), (b_i', b_o')) r₁)))
    calc ∑ a_i, ∑ b_i, ∑ a_i', ∑ b_i', ∑ r₁, ∑ r₂, f ((a_i, b_i), (a_i', b_i')) (r₁, r₂)
        = ∑ x : (α × β) × (α × β), ∑ y : ((α × α) × (β × β)) × (γ × (α × β)), f x y := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ y : ((α × α) × (β × β)) × (γ × (α × β)), ∑ x : (α × β) × (α × β), f x y :=
            Finset.sum_comm
      _ = ∑ r₁, ∑ r₂, ∑ a_i, ∑ b_i, ∑ a_i', ∑ b_i', f ((a_i, b_i), (a_i', b_i')) (r₁, r₂) := by
            simp only [Fintype.sum_prod_type]
  rw [hsum]
  refine posSemidef_sum Finset.univ _ fun r₁ _ => posSemidef_sum Finset.univ _ fun r₂ _ => ?_
  have hnn : (0 : ℂ) ≤ ((hJ.isHermitian.eigenvalues r₁ * hρ.isHermitian.eigenvalues r₂ : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (mul_nonneg (hJ.eigenvalues_nonneg r₁) (hρ.eigenvalues_nonneg r₂))
  exact (ketbra_posSemidef _).smul hnn

lemma trace_applyChoiExt {γ α β : Type*} [Fintype γ] [DecidableEq γ] [Fintype α] [Fintype β]
    (J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (ρ : Matrix (γ × (α × β)) (γ × (α × β)) ℂ) :
    (applyChoiExt J ρ).trace =
      (kron (1 : Matrix γ γ ℂ) (partialTraceOutBip J)ᵀ * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, applyChoiExt, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, kron, Matrix.one_apply, Matrix.transpose_apply, partialTraceOutBip]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc ∑ a_o : α, ∑ b_o : β, ∑ a_i : α, ∑ b_i : β, ∑ a_i' : α, ∑ b_i' : β,
          J ((a_i, a_o), (b_i, b_o)) ((a_i', a_o), (b_i', b_o)) * ρ (r, a_i, b_i) (r, a_i', b_i')
      = ∑ a_i' : α, ∑ b_i' : β, ∑ a_i : α, ∑ b_i : β,
          (∑ a_o : α, ∑ b_o : β, J ((a_i, a_o), (b_i, b_o)) ((a_i', a_o), (b_i', b_o))) *
          ρ (r, a_i, b_i) (r, a_i', b_i') := by
          let g : (α × β) → ((α × β) × (α × β)) → ℂ :=
            fun ⟨a_o, b_o⟩ ⟨⟨a_i', b_i'⟩, ⟨a_i, b_i⟩⟩ =>
              J ((a_i, a_o), (b_i, b_o)) ((a_i', a_o), (b_i', b_o)) * ρ (r, a_i, b_i) (r, a_i', b_i')
          calc ∑ a_o, ∑ b_o, ∑ a_i, ∑ b_i, ∑ a_i', ∑ b_i', g (a_o, b_o) ((a_i', b_i'), (a_i, b_i))
              = ∑ o : α × β, ∑ p : (α × β) × (α × β), g o p := by
                  simp only [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun a_o _ => Finset.sum_congr rfl fun b_o _ => ?_
                  calc ∑ a_i : α, ∑ b_i : β, ∑ a_i' : α, ∑ b_i' : β, g (a_o, b_o) ((a_i', b_i'), (a_i, b_i))
                      = ∑ p1 : α × β, ∑ p2 : α × β, g (a_o, b_o) (p2, p1) := by
                          simp only [Fintype.sum_prod_type]
                    _ = ∑ p2 : α × β, ∑ p1 : α × β, g (a_o, b_o) (p2, p1) := Finset.sum_comm
                    _ = ∑ a_i' : α, ∑ b_i' : β, ∑ a_i : α, ∑ b_i : β, g (a_o, b_o) ((a_i', b_i'), (a_i, b_i)) := by
                          simp only [Fintype.sum_prod_type]
            _ = ∑ p : (α × β) × (α × β), ∑ o : α × β, g o p := Finset.sum_comm
            _ = _ := by
                  simp only [Fintype.sum_prod_type, g, Finset.sum_mul]
    _ = ∑ a_i' : α, ∑ b_i' : β, ∑ r' : γ, ∑ a_i : α, ∑ b_i : β,
          (if r = r' then (1 : ℂ) else 0) *
          (∑ a_o : α, ∑ b_o : β, J ((a_i, a_o), (b_i, b_o)) ((a_i', a_o), (b_i', b_o))) *
          ρ (r', a_i, b_i) (r, a_i', b_i') := by
          refine Finset.sum_congr rfl fun a_i' _ => Finset.sum_congr rfl fun b_i' _ => ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [Ne.symm hr']
          · intro h; exact absurd (Finset.mem_univ r) h

/-- Diamond norm of a bipartite Hermitian-preserving map with Choi matrix `J`:
    `‖Φ‖_◇ = sup_{ρ ∈ D(H_{AB} ⊗ H_{AB})} ‖(id_{AB} ⊗ Φ)(ρ)‖₁`. -/
noncomputable def diamondNormChoi {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : ℝ :=
  sSup { v : ℝ | ∃ (ρ : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℂ),
    IsDensityMatrix ρ ∧ v = traceNorm (applyChoiExt J ρ) }

/-- Watrous diamond-norm upper bound: if `J = Y_+ - Y_-` with `Y_± ⪰ 0` and
    `Tr_out(Y_+ + Y_-) ⪯ t I`, then `‖Φ‖_◇ ≤ t`. -/
lemma diamondNormChoi_le_of_decomp {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {J Yp Ym : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ} {t : ℝ}
    (hYp : Yp.PosSemidef) (hYm : Ym.PosSemidef)
    (hdiff : J = Yp - Ym)
    (htp : ((t : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) - partialTraceOutBip (Yp + Ym)).PosSemidef) :
    diamondNormChoi J ≤ t := by
  have hne : { v : ℝ | ∃ (ρ : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℂ),
      IsDensityMatrix ρ ∧ v = traceNorm (applyChoiExt J ρ) }.Nonempty := by
    let e0 : (α × β) × (α × β) := ((Classical.arbitrary α, Classical.arbitrary β),
      (Classical.arbitrary α, Classical.arbitrary β))
    let v0 : (α × β) × (α × β) → ℂ := fun p => if p = e0 then 1 else 0
    refine ⟨traceNorm (applyChoiExt J (ketbra v0)), ketbra v0, ⟨ketbra_posSemidef v0, ?_⟩, rfl⟩
    rw [trace_ketbra, Finset.sum_eq_single e0]
    · simp [v0]
    · intro p _ hp; simp [v0, hp]
    · intro h; exact absurd (Finset.mem_univ e0) h
  apply csSup_le hne
  rintro _ ⟨ρ, hρ, rfl⟩
  rw [hdiff, applyChoiExt_sub]
  have hle := traceNorm_le_trace_sum_of_diff_psd
    (applyChoiExt_posSemidef hYp hρ.1) (applyChoiExt_posSemidef hYm hρ.1)
  rw [← applyChoiExt_add, trace_applyChoiExt] at hle
  have hdiff_psd : ((t : ℂ) • (1 : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℂ) -
      kron (1 : Matrix (α × β) (α × β) ℂ) (partialTraceOutBip (Yp + Ym))ᵀ).PosSemidef := by
    have heq : (t : ℂ) • (1 : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℂ) -
        kron (1 : Matrix (α × β) (α × β) ℂ) (partialTraceOutBip (Yp + Ym))ᵀ =
        kron (1 : Matrix (α × β) (α × β) ℂ)
          (((t : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) - partialTraceOutBip (Yp + Ym))ᵀ) := by
      ext ⟨r, p⟩ ⟨r', p'⟩
      by_cases hr : r = r' <;> by_cases hp : p = p' <;>
        simp [kron, Matrix.one_apply, hr, hp, Ne.symm]
    rw [heq]
    exact kron_posSemidef Matrix.PosSemidef.one (transpose_posSemidef htp)
  have h0 := trace_mul_posSemidef_nonneg hdiff_psd hρ.1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    hρ.2, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h0
  linarith

end ExtendedChoiAndDiamondNorm

section UniversalLeLowerBound

lemma frobNormSq_kron_sqrt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    frobNormSq (kron (posSemidefSqrt hρ.1) (1 : Matrix ι ι ℂ)) = (Fintype.card ι : ℝ) := by
  rw [frobNormSq_eq_trace_conjTranspose_mul_re, kron_conjTranspose, Matrix.conjTranspose_one,
    (posSemidefSqrt_isHermitian hρ.1).eq, kron_mul, posSemidefSqrt_mul_self hρ.1, Matrix.one_mul,
    kron_trace, hρ.2, one_mul, Matrix.trace_one, Complex.natCast_re]

lemma frobNormSq_mul_le_frobNormSq_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  simp only [frobNormSq, Matrix.mul_apply]
  calc ∑ i : ι, ∑ j : μ, ‖∑ k : κ, A i k * B k j‖ ^ 2
      ≤ ∑ i : ι, ∑ j : μ, (∑ k : κ, ‖A i k‖ ^ 2) * (∑ k : κ, ‖B k j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 : ‖∑ k : κ, A i k * B k j‖ ≤ ∑ k : κ, ‖A i k‖ * ‖B k j‖ :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => by rw [norm_mul])
          have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖)
          have h3 := le_trans h1 h2
          calc ‖∑ k : κ, A i k * B k j‖ ^ 2
              ≤ (Real.sqrt (∑ k : κ, ‖A i k‖ ^ 2) * Real.sqrt (∑ k : κ, ‖B k j‖ ^ 2)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h3 2
            _ = (∑ k : κ, ‖A i k‖ ^ 2) * (∑ k : κ, ‖B k j‖ ^ 2) := by
                  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
                    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ = (∑ i : ι, ∑ k : κ, ‖A i k‖ ^ 2) * (∑ k : κ, ∑ j : μ, ‖B k j‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm

lemma S_param_bddAbove {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) :
    BddAbove { v : ℝ | ∃ (ρA : Matrix α α ℂ) (ρB : Matrix β β ℂ)
      (hA : IsDensityMatrix ρA) (hB : IsDensityMatrix ρB),
      v = traceNorm (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U *
        kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)) } := by
  refine ⟨Real.sqrt (Fintype.card α : ℝ) * frobNorm (realign U) *
      Real.sqrt (Fintype.card β : ℝ), ?_⟩
  rintro _ ⟨ρA, ρB, hA, hB, rfl⟩
  have h1 := traceNorm_mul_le_frob
    (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U)
    (kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ))
  have h2 : frobNorm (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U) ≤
      Real.sqrt (Fintype.card α : ℝ) * frobNorm (realign U) := by
    unfold frobNorm
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt
    calc frobNormSq (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U)
        ≤ frobNormSq (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ)) * frobNormSq (realign U) :=
          frobNormSq_mul_le_frobNormSq_mul _ _
      _ = (Fintype.card α : ℝ) * frobNormSq (realign U) := by rw [frobNormSq_kron_sqrt_one hA]
  have h3 : frobNorm (kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)) =
      Real.sqrt (Fintype.card β : ℝ) := by
    unfold frobNorm; rw [frobNormSq_kron_sqrt_one hB]
  rw [h3] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))

lemma S_param_nonneg {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (U : Matrix (α × β) (α × β) ℂ) : 0 ≤ S_param U := by
  unfold S_param
  let a0 := Classical.arbitrary α
  let b0 := Classical.arbitrary β
  let ρA := ketbra (fun a : α => if a = a0 then (1 : ℂ) else 0)
  let ρB := ketbra (fun b : β => if b = b0 then (1 : ℂ) else 0)
  have hA : IsDensityMatrix ρA := ⟨ketbra_posSemidef _, by
    rw [trace_ketbra, Finset.sum_eq_single a0] <;> simp⟩
  have hB : IsDensityMatrix ρB := ⟨ketbra_posSemidef _, by
    rw [trace_ketbra, Finset.sum_eq_single b0] <;> simp⟩
  exact le_trans (traceNorm_nonneg _)
    (le_csSup (S_param_bddAbove U) ⟨ρA, ρB, hA, hB, rfl⟩)

lemma S_param_ge_one {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) : 1 ≤ S_param U := by
  let a0 := Classical.arbitrary α
  let b0 := Classical.arbitrary β
  let ρA := ketbra (fun a : α => if a = a0 then (1 : ℂ) else 0)
  let ρB := ketbra (fun b : β => if b = b0 then (1 : ℂ) else 0)
  have hA : IsDensityMatrix ρA := ⟨ketbra_posSemidef _, by
    rw [trace_ketbra, Finset.sum_eq_single a0] <;> simp⟩
  have hB : IsDensityMatrix ρB := ⟨ketbra_posSemidef _, by
    rw [trace_ketbra, Finset.sum_eq_single b0] <;> simp⟩
  have hmem := le_csSup (S_param_bddAbove U) ⟨ρA, ρB, hA, hB, rfl⟩
  let M := kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U *
      kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)
  -- For any matrix M, frobNorm M ≤ traceNorm M (since ∑ σ_j² ≤ (∑ σ_j)²), and frobNormSq M = 1!
  have hfrob_le : frobNorm M ≤ traceNorm M := by
    have hsq : frobNormSq M ≤ (traceNorm M) ^ 2 := by
      have hP := Matrix.posSemidef_conjTranspose_mul_self M
      have htr : frobNormSq M = ∑ j : β × β, hP.isHermitian.eigenvalues j := by
        rw [frobNormSq_eq_trace_conjTranspose_mul_re]
        have hspec := hP.isHermitian.trace_eq_sum_eigenvalues
        have hre := congr_arg Complex.re hspec
        simpa [Complex.re_sum] using hre
      rw [htr, traceNorm]
      have hsum_sq : ∑ j : β × β, hP.isHermitian.eigenvalues j =
          ∑ j : β × β, (Real.sqrt (hP.isHermitian.eigenvalues j)) ^ 2 :=
        Finset.sum_congr rfl fun j _ => (Real.sq_sqrt (hP.eigenvalues_nonneg j)).symm
      rw [hsum_sq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => Real.sqrt_nonneg _
    exact Real.sqrt_le_iff.mpr ⟨traceNorm_nonneg M, hsq⟩
  have hfrob_eq : frobNormSq M = 1 := by
    rw [frobNormSq_eq_trace_conjTranspose_mul_re]
    have hM_tr : (Mᴴ * M).trace =
        (kron ρA (1 : Matrix α α ℂ) * realign U * kron ρB (1 : Matrix β β ℂ) * (realign U)ᴴ).trace := by
      dsimp only [M]
      simp only [Matrix.conjTranspose_mul, kron_conjTranspose, Matrix.conjTranspose_one,
        (posSemidefSqrt_isHermitian hA.1).eq, (posSemidefSqrt_isHermitian hB.1).eq]
      calc (kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ) * ((realign U)ᴴ *
            kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ)) *
            (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U *
             kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ))).trace
          = (kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ) * ((realign U)ᴴ *
            (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) *
             kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ)) * realign U *
            kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ) *
            kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ) *
            ((realign U)ᴴ * kron ρA (1 : Matrix α α ℂ) * realign U)).trace := by
              rw [kron_mul, posSemidefSqrt_mul_self hA.1, Matrix.one_mul,
                Matrix.trace_mul_comm (kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ))]
              calc (((realign U)ᴴ * kron ρA (1 : Matrix α α ℂ) * realign U *
                    kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)) *
                    kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)).trace
                  = (((realign U)ᴴ * kron ρA (1 : Matrix α α ℂ) * realign U) *
                    (kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ) *
                     kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ))).trace := by
                      simp only [Matrix.mul_assoc]
                _ = (kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ) *
                    kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ) *
                    ((realign U)ᴴ * kron ρA (1 : Matrix α α ℂ) * realign U)).trace :=
                      Matrix.trace_mul_comm _ _
        _ = (kron ρB (1 : Matrix β β ℂ) * ((realign U)ᴴ * kron ρA (1 : Matrix α α ℂ) * realign U)).trace := by
              rw [kron_mul, posSemidefSqrt_mul_self hB.1, Matrix.one_mul]
        _ = (kron ρA (1 : Matrix α α ℂ) * realign U * kron ρB (1 : Matrix β β ℂ) * (realign U)ᴴ).trace := by
              calc (kron ρB (1 : Matrix β β ℂ) * ((realign U)ᴴ * kron ρA (1 : Matrix α α ℂ) * realign U)).trace
                  = (kron ρB (1 : Matrix β β ℂ) * (realign U)ᴴ * (kron ρA (1 : Matrix α α ℂ) * realign U)).trace := by
                      simp only [Matrix.mul_assoc]
                _ = (kron ρA (1 : Matrix α α ℂ) * realign U * (kron ρB (1 : Matrix β β ℂ) * (realign U)ᴴ)).trace :=
                      Matrix.trace_mul_comm _ _
                _ = _ := by simp only [Matrix.mul_assoc]
    rw [hM_tr]
    have hcalc : (kron ρA (1 : Matrix α α ℂ) * realign U * kron ρB (1 : Matrix β β ℂ) * (realign U)ᴴ).trace =
        (Uᴴ * U) (a0, b0) (a0, b0) := by
      have h1 : ∀ a a_o b b_o,
          (kron ρA (1 : Matrix α α ℂ) * realign U) (a, a_o) (b, b_o) =
          if a = a0 then U (a_o, b_o) (a0, b) else 0 := by
        intro a a_o b b_o
        simp only [Matrix.mul_apply, kron, ρA, ketbra, vecOuter, Matrix.of_apply, Matrix.one_apply,
          realign, Fintype.sum_prod_type]
        by_cases ha : a = a0
        · subst ha
          rw [Finset.sum_eq_single a0]
          · rw [Finset.sum_eq_single a_o]
            · simp
            · intro a_o' _ h; simp [Ne.symm h]
            · intro h; exact absurd (Finset.mem_univ a_o) h
          · intro a' _ h; refine Finset.sum_eq_zero fun a_o' _ => by simp [h]
          · intro h; exact absurd (Finset.mem_univ a0) h
        · simp [ha]
      have h2 : ∀ a a_o b b_o,
          (kron ρA (1 : Matrix α α ℂ) * realign U * kron ρB (1 : Matrix β β ℂ)) (a, a_o) (b, b_o) =
          if a = a0 ∧ b = b0 then U (a_o, b_o) (a0, b0) else 0 := by
        intro a a_o b b_o
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [h1]
        simp only [kron, ρB, ketbra, vecOuter, Matrix.of_apply, Matrix.one_apply]
        by_cases hab : a = a0 ∧ b = b0
        · rcases hab with ⟨rfl, rfl⟩
          rw [Finset.sum_eq_single b0]
          · rw [Finset.sum_eq_single b_o]
            · simp
            · intro b_o' _ h; simp [h]
            · intro h; exact absurd (Finset.mem_univ b_o) h
          · intro b' _ h; refine Finset.sum_eq_zero fun b_o' _ => by simp [h]
          · intro h; exact absurd (Finset.mem_univ b0) h
        · simp only [hab, ↓reduceIte]
          refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun b_o' _ => ?_
          by_cases ha : a = a0
          · have hb : b ≠ b0 := fun h => hab ⟨ha, h⟩
            simp [ha, hb, Ne.symm hb]
          · simp [ha]
      simp only [Matrix.trace, Matrix.diag]
      rw [Fintype.sum_prod_type]
      have hterm_tr : ∀ a a_o : α,
          ((kron ρA (1 : Matrix α α ℂ) * realign U * kron ρB (1 : Matrix β β ℂ)) * (realign U)ᴴ) (a, a_o) (a, a_o) =
          ∑ b' : β, ∑ b_o : β, (if a = a0 ∧ b' = b0 then U (a_o, b_o) (a0, b0) else 0) *
            star (U (a_o, b_o) (a, b')) := by
        intro a a_o
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b_o _ => ?_
        rw [h2 a a_o b' b_o]
        simp [Matrix.conjTranspose_apply, realign]
      simp_rw [hterm_tr]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single a0]
      · simp only [true_and]
        refine Finset.sum_congr rfl fun a_o _ => ?_
        rw [Finset.sum_eq_single b0]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun b_o _ => mul_comm _ _
        · intro b' _ hb'; refine Finset.sum_eq_zero fun b_o _ => by simp [hb']
        · intro h; exact absurd (Finset.mem_univ b0) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun a_o _ => Finset.sum_eq_zero fun b' _ =>
          Finset.sum_eq_zero fun b_o _ => by simp [ha']
      · intro h; exact absurd (Finset.mem_univ a0) h
    rw [hcalc, hU, Matrix.one_apply_eq]; simp
  have h1 : 1 ≤ frobNorm M := by unfold frobNorm; rw [hfrob_eq]; norm_num
  exact le_trans (le_trans h1 hfrob_le) hmem

/-- Reindexing equivalence between `(α × α) × (β × β)` and `(α × β) × (α × β)`. -/
def reindexBip (α β : Type*) : ((α × α) × (β × β)) ≃ ((α × β) × (α × β)) where
  toFun := fun ⟨⟨a', a_o⟩, ⟨b', b_o⟩⟩ => ((a', b'), (a_o, b_o))
  invFun := fun ⟨⟨a', b'⟩, ⟨a_o, b_o⟩⟩ => ((a', a_o), (b', b_o))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

private lemma applyChoiExt_choiMat_ketbra_prod {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (applyChoiExt (choiMat U)
      (ketbra fun p : (α × β) × (α × β) => A p.1.1 p.2.1 * B p.2.2 p.1.2)).submatrix
      (reindexBip α β) (reindexBip α β) =
    ketbra (fun p : (α × α) × (β × β) =>
      (kron A (1 : Matrix α α ℂ) * realign U * kron B (1 : Matrix β β ℂ)) p.1 p.2) := by
  ext ⟨⟨a', a_o⟩, ⟨b', b_o⟩⟩ ⟨⟨a'', a_o'⟩, ⟨b'', b_o'⟩⟩
  simp only [Matrix.submatrix_apply, reindexBip, Equiv.coe_fn_mk, applyChoiExt, choiMat, ketbra,
    vecOuter, choiVec, Matrix.of_apply, Matrix.mul_apply, kron, Matrix.one_apply,
    realign, Fintype.sum_prod_type]
  have hM_entry : ∀ (x' x_o : α) (y' y_o : β),
      (∑ a1 : β, ∑ a2 : β,
        (∑ a3 : α, ∑ a4 : α, A x' a3 * (if x_o = a4 then 1 else 0) * U (a4, a2) (a3, a1)) *
        (B a1 y' * (if a2 = y_o then 1 else 0))) =
      ∑ a_i : α, ∑ b_i : β, U (x_o, y_o) (a_i, b_i) * (A x' a_i * B b_i y') := by
    intro x' x_o y' y_o
    trans (∑ a1 : β, (∑ a3 : α, A x' a3 * U (x_o, y_o) (a3, a1)) * B a1 y')
    · refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_eq_single y_o]
      · simp only [↓reduceIte, mul_one]; congr 1
        refine Finset.sum_congr rfl fun a3 _ => ?_
        rw [Finset.sum_eq_single x_o]
        · simp
        · intro a4 _ ha4; simp [Ne.symm ha4]
        · intro h; exact absurd (Finset.mem_univ x_o) h
      · intro a2 _ ha2; simp [ha2]
      · intro h; exact absurd (Finset.mem_univ y_o) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a3 _ => by ring
  rw [hM_entry a' a_o b' b_o, hM_entry a'' a_o' b'' b_o', star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a_i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b_i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a_i' _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b_i' _ => ?_
  simp only [star_mul]; ring

private lemma partialTransposeB_applyChoiExt_prod {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (Ep : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    partialTransposeB ((applyChoiExt Ep
      (ketbra fun p : (α × β) × (α × β) => A p.1.1 p.2.1 * B p.2.2 p.1.2)).submatrix
      (reindexBip α β) (reindexBip α β)) =
    (applyChoiExt (partialTransposeB Ep)
      (ketbra fun p : (α × β) × (α × β) => A p.1.1 p.2.1 * star (B p.2.2 p.1.2))).submatrix
      (reindexBip α β) (reindexBip α β) := by
  have hswap3 : ∀ (F : β → α → β → ℂ),
      (∑ b_i : β, ∑ a_i' : α, ∑ b_i' : β, F b_i a_i' b_i') =
      ∑ b_i' : β, ∑ a_i' : α, ∑ b_i : β, F b_i a_i' b_i' := by
    intro F
    calc (∑ b_i, ∑ a_i', ∑ b_i', F b_i a_i' b_i')
        = ∑ a_i', ∑ b_i, ∑ b_i', F b_i a_i' b_i' := Finset.sum_comm
      _ = ∑ a_i', ∑ b_i', ∑ b_i, F b_i a_i' b_i' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b_i', ∑ a_i', ∑ b_i, F b_i a_i' b_i' := Finset.sum_comm
  ext ⟨⟨a', a_o⟩, ⟨b', b_o⟩⟩ ⟨⟨a'', a_o'⟩, ⟨b'', b_o'⟩⟩
  simp only [partialTransposeB, Matrix.submatrix_apply, reindexBip, Equiv.coe_fn_mk,
    applyChoiExt, ketbra, vecOuter, Matrix.of_apply, star_mul, star_star]
  refine Finset.sum_congr rfl fun a_i _ => ?_
  rw [hswap3]
  refine Finset.sum_congr rfl fun b_i' _ => Finset.sum_congr rfl fun a_i' _ =>
    Finset.sum_congr rfl fun b_i _ => by ring

lemma trace_partialTransposeB_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix (ι × κ) (ι × κ) ℂ) :
    (A * B).trace = (partialTransposeB A * partialTransposeB B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeB, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  calc ∑ b1 : κ, ∑ a2 : ι, ∑ b2 : κ, A (a1, b1) (a2, b2) * B (a2, b2) (a1, b1)
      = ∑ a2 : ι, ∑ b1 : κ, ∑ b2 : κ, A (a1, b1) (a2, b2) * B (a2, b2) (a1, b1) := Finset.sum_comm
    _ = ∑ a2 : ι, ∑ b2 : κ, ∑ b1 : κ, A (a1, b1) (a2, b2) * B (a2, b2) (a1, b1) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b2 : κ, ∑ a2 : ι, ∑ b1 : κ, A (a1, b1) (a2, b2) * B (a2, b2) (a1, b1) := Finset.sum_comm

set_option maxHeartbeats 600000 in
private lemma traceNorm_kron_le_of_ppt_split {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {U : Matrix (α × β) (α × β) ℂ} {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    {Ep Em : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ} {g : ℝ}
    (hA_tr : (A * Aᴴ).trace = 1) (hB_tr : (B * Bᴴ).trace = 1)
    (hEm_psd : Em.PosSemidef) (hEp_ppt : (partialTransposeB Ep).PosSemidef)
    (hdiff : choiMat U = Ep - Em)
    (htp_Ep : partialTraceOutBip Ep = (((g + 1) / 2 : ℝ) : ℂ) • 1) :
    traceNorm (kron A (1 : Matrix α α ℂ) * realign U * kron B (1 : Matrix β β ℂ)) ≤
      Real.sqrt ((g + 1) / 2) := by
  let M := kron A (1 : Matrix α α ℂ) * realign U * kron B (1 : Matrix β β ℂ)
  obtain ⟨W, _, hWWh, htrWC⟩ := exists_contraction_trace_eq_traceNorm M
  have htrW : (Wᴴ * M).trace.re = traceNorm M := by rw [htrWC, Complex.ofReal_re]
  let ψ : (α × β) × (α × β) → ℂ := fun p => A p.1.1 p.2.1 * B p.2.2 p.1.2
  have hψ_norm : (ketbra ψ).trace = 1 := by
    rw [trace_ketbra, Fintype.sum_prod_type]
    have h1 : ∀ a' b', ∑ p : α × β, (‖ψ ((a', b'), p)‖ ^ 2 : ℂ) =
        (∑ a_i : α, (‖A a' a_i‖ ^ 2 : ℂ)) * (∑ b_i : β, (‖B b_i b'‖ ^ 2 : ℂ)) := by
      intro a' b'
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a_i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b_i _ => ?_
      simp only [ψ, norm_mul, mul_pow, Complex.ofReal_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [h1]
    have hA_sq : ∑ a' : α, ∑ a_i : α, (‖A a' a_i‖ ^ 2 : ℂ) = 1 := by
      have h1' : (∑ a' : α, ∑ a_i : α, ((‖A a' a_i‖ ^ 2 : ℝ) : ℂ)) = (frobNormSq A : ℂ) := by
        simp only [frobNormSq, Complex.ofReal_sum]
      simpa [Complex.ofReal_pow] using h1'.trans ((frobNormSq_eq_trace_mul_conjTranspose A).trans hA_tr)
    have hB_sq : ∑ b' : β, ∑ b_i : β, (‖B b_i b'‖ ^ 2 : ℂ) = 1 := by
      have h1' : (∑ b' : β, ∑ b_i : β, ((‖B b_i b'‖ ^ 2 : ℝ) : ℂ)) = (frobNormSq B : ℂ) := by
        rw [Finset.sum_comm]; simp only [frobNormSq, Complex.ofReal_sum]
      simpa [Complex.ofReal_pow] using h1'.trans ((frobNormSq_eq_trace_mul_conjTranspose B).trans hB_tr)
    calc ∑ a' : α, ∑ b' : β, (∑ a_i : α, (‖A a' a_i‖ ^ 2 : ℂ)) * (∑ b_i : β, (‖B b_i b'‖ ^ 2 : ℂ))
        = (∑ a' : α, ∑ a_i : α, (‖A a' a_i‖ ^ 2 : ℂ)) * (∑ b' : β, ∑ b_i : β, (‖B b_i b'‖ ^ 2 : ℂ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => (Finset.mul_sum _ _ _).symm
      _ = 1 * 1 := by rw [hA_sq, hB_sq]
      _ = 1 := one_mul 1
  let e := reindexBip α β
  let σp : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
    (applyChoiExt Ep (ketbra ψ)).submatrix e e
  let σm : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
    (applyChoiExt Em (ketbra ψ)).submatrix e e
  let χ : (α × α) × (β × β) → ℂ := fun p => M p.1 p.2
  have hU_act : (applyChoiExt (choiMat U) (ketbra ψ)).submatrix e e = ketbra χ :=
    applyChoiExt_choiMat_ketbra_prod U A B
  have hσ_diff : ketbra χ = σp - σm := by
    rw [← hU_act, hdiff, applyChoiExt_sub]
    ext p q; simp [σp, σm]
  have hσm_psd : σm.PosSemidef :=
    (applyChoiExt_posSemidef hEm_psd (ketbra_posSemidef ψ)).submatrix e
  have hσp_ppt : (partialTransposeB σp).PosSemidef := by
    let ψ' : (α × β) × (α × β) → ℂ := fun p => A p.1.1 p.2.1 * star (B p.2.2 p.1.2)
    have heq : partialTransposeB σp = (applyChoiExt (partialTransposeB Ep) (ketbra ψ')).submatrix e e :=
      partialTransposeB_applyChoiExt_prod Ep A B
    rw [heq]
    exact (applyChoiExt_posSemidef hEp_ppt (ketbra_posSemidef ψ')).submatrix e
  let w : (α × α) × (β × β) → ℂ := fun p => W p.1 p.2
  have hsq_M : (traceNorm M) ^ 2 ≤ (ketbra w * ketbra χ).trace.re := by
    have hinner : star w ⬝ᵥ χ = (Wᴴ * M).trace := by
      simp only [dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, w, χ, Pi.star_apply]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    have htr : (ketbra w * ketbra χ).trace = ((‖star w ⬝ᵥ χ‖ ^ 2 : ℝ) : ℂ) := by
      rw [trace_mul_ketbra]
      have h1 : star χ ⬝ᵥ (ketbra w).mulVec χ = star (star w ⬝ᵥ χ) * (star w ⬝ᵥ χ) := by
        simp only [dotProduct, Matrix.mulVec, ketbra, vecOuter, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [h1, complex_star_mul_self, Complex.ofReal_pow]
    rw [htr, Complex.ofReal_re, hinner, ← htrW]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _)
  have hle_σp : (ketbra w * ketbra χ).trace.re ≤ (ketbra w * σp).trace.re := by
    rw [hσ_diff, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have h0 := trace_mul_posSemidef_nonneg (ketbra_posSemidef w) hσm_psd
    linarith
  have hpt_tr : (ketbra w * σp).trace = (partialTransposeB (ketbra w) * partialTransposeB σp).trace :=
    trace_partialTransposeB_mul (ketbra w) σp
  have hle_tr : (partialTransposeB (ketbra w) * partialTransposeB σp).trace.re ≤
      (partialTransposeB σp).trace.re := by
    have h0 := trace_mul_posSemidef_nonneg (contraction_ketbra_partialTransposeB_le_one hWWh) hσp_ppt
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h0
    linarith
  have htr_σp : (partialTransposeB σp).trace.re = (g + 1) / 2 := by
    have htr1 : (partialTransposeB σp).trace = σp.trace := by
      simp [Matrix.trace, Matrix.diag, partialTransposeB]
    have htr2 : σp.trace = (applyChoiExt Ep (ketbra ψ)).trace := by
      simp only [Matrix.trace, Matrix.diag, σp, Matrix.submatrix_apply]
      exact Equiv.sum_comp e (fun p => applyChoiExt Ep (ketbra ψ) p p)
    rw [htr1, htr2, trace_applyChoiExt, htp_Ep]
    have hsmul : kron (1 : Matrix (α × β) (α × β) ℂ)
        ((((g + 1) / 2 : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ))ᵀ =
        (((g + 1) / 2 : ℝ) : ℂ) • 1 := by
      ext ⟨r, p⟩ ⟨r', p'⟩
      by_cases hr : r = r' <;> by_cases hp : p = p' <;>
        simp [kron, Matrix.one_apply, hr, hp, Ne.symm]
    rw [hsmul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hψ_norm, smul_eq_mul,
      mul_one, Complex.ofReal_re]
  have hsq_bound : (traceNorm M) ^ 2 ≤ (g + 1) / 2 := by linarith [congr_arg Complex.re hpt_tr]
  exact Real.le_sqrt_of_sq_le hsq_bound

private lemma S_param_le_of_ppt_split {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix (α × β) (α × β) ℂ}
    {Ep Em : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ} {g : ℝ}
    (_hEp_psd : Ep.PosSemidef) (hEm_psd : Em.PosSemidef)
    (hEp_ppt : (partialTransposeB Ep).PosSemidef)
    (hdiff : choiMat U = Ep - Em)
    (htp_Ep : partialTraceOutBip Ep = (((g + 1) / 2 : ℝ) : ℂ) • 1) :
    S_param U ≤ Real.sqrt ((g + 1) / 2) := by
  have hne_S : { v : ℝ | ∃ (ρA : Matrix α α ℂ) (ρB : Matrix β β ℂ)
      (hA : IsDensityMatrix ρA) (hB : IsDensityMatrix ρB),
      v = traceNorm (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U *
        kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)) }.Nonempty := by
    let a0 := Classical.arbitrary α
    let b0 := Classical.arbitrary β
    let ρA := ketbra (fun a : α => if a = a0 then (1 : ℂ) else 0)
    let ρB := ketbra (fun b : β => if b = b0 then (1 : ℂ) else 0)
    have hA : IsDensityMatrix ρA := ⟨ketbra_posSemidef _, by
      rw [trace_ketbra, Finset.sum_eq_single a0] <;> simp⟩
    have hB : IsDensityMatrix ρB := ⟨ketbra_posSemidef _, by
      rw [trace_ketbra, Finset.sum_eq_single b0] <;> simp⟩
    exact ⟨_, ρA, ρB, hA, hB, rfl⟩
  apply csSup_le hne_S
  rintro _ ⟨ρA, ρB, hA, hB, rfl⟩
  have hA_tr : (posSemidefSqrt hA.1 * (posSemidefSqrt hA.1)ᴴ).trace = 1 := by
    rw [(posSemidefSqrt_isHermitian hA.1).eq, posSemidefSqrt_mul_self hA.1, hA.2]
  have hB_tr : (posSemidefSqrt hB.1 * (posSemidefSqrt hB.1)ᴴ).trace = 1 := by
    rw [(posSemidefSqrt_isHermitian hB.1).eq, posSemidefSqrt_mul_self hB.1, hB.2]
  exact traceNorm_kron_le_of_ppt_split hA_tr hB_tr hEm_psd hEp_ppt hdiff htp_Ep

/-- Helper for `L_e_le_gammaPPT`: any signed PPT decomposition of `J_U` has cost `≥ L_e(U)`. -/
private lemma L_e_le_of_ppt_decomp {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β]
  {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) :
  ∀ g ∈ { g : ℝ | ∃ (k : ℕ) (a : Fin k → ℝ)
    (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
    (∀ i, IsSignedPPT (M i)) ∧ choiMat U = ∑ i, (a i : ℂ) • M i ∧ g = ∑ i, |a i| },
    L_e U ≤ g := by
  rintro g ⟨k, a, M, hM, hJ, rfl⟩
  -- Combine all signed PPT instruments into E_+ - E_- = choiMat U with E_± PSD, PPT,
  -- and partialTraceOutBip (E_+ + E_-) = (∑ |a_i|) • 1.
  choose m E c hE htp hc hMeq using hM
  let Ep : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
    ∑ i : Fin k, ∑ z : Fin (m i),
      ((( |a i| + a i * c i z ) / 2 : ℝ) : ℂ) • E i z
  let Em : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
    ∑ i : Fin k, ∑ z : Fin (m i),
      ((( |a i| - a i * c i z ) / 2 : ℝ) : ℂ) • E i z
  have hcoeff_p : ∀ i z, 0 ≤ (|a i| + a i * c i z) / 2 := by
    intro i z
    have h1 : |a i * c i z| ≤ |a i| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hc i z)
    linarith [neg_abs_le (a i * c i z)]
  have hcoeff_m : ∀ i z, 0 ≤ (|a i| - a i * c i z) / 2 := by
    intro i z
    have h1 : |a i * c i z| ≤ |a i| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hc i z)
    linarith [le_abs_self (a i * c i z)]
  have hEp_psd : Ep.PosSemidef :=
    posSemidef_sum Finset.univ _ fun i _ => posSemidef_sum Finset.univ _ fun z _ =>
      (hE i z).1.smul (Complex.zero_le_real.mpr (hcoeff_p i z))
  have hEm_psd : Em.PosSemidef :=
    posSemidef_sum Finset.univ _ fun i _ => posSemidef_sum Finset.univ _ fun z _ =>
      (hE i z).1.smul (Complex.zero_le_real.mpr (hcoeff_m i z))
  have hEp_ppt : (partialTransposeB Ep).PosSemidef := by
    have hpt_sum : partialTransposeB Ep =
        ∑ i : Fin k, ∑ z : Fin (m i),
          ((( |a i| + a i * c i z ) / 2 : ℝ) : ℂ) • partialTransposeB (E i z) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [Ep, partialTransposeB, Matrix.sum_apply, Matrix.smul_apply]
    rw [hpt_sum]
    exact posSemidef_sum Finset.univ _ fun i _ => posSemidef_sum Finset.univ _ fun z _ =>
      (hE i z).2.smul (Complex.zero_le_real.mpr (hcoeff_p i z))
  have hdiff : choiMat U = Ep - Em := by
    rw [hJ]
    simp_rw [hMeq, Finset.smul_sum, smul_smul]
    dsimp only [Ep, Em]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← sub_smul]
    congr 1; push_cast; ring
  have htp_sum : partialTraceOutBip (Ep + Em) = ((∑ i, |a i| : ℝ) : ℂ) • 1 := by
    have hadd : Ep + Em = ∑ i : Fin k, ((|a i| : ℝ) : ℂ) • ∑ z : Fin (m i), E i z := by
      dsimp only [Ep, Em]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← add_smul]; congr 1; push_cast; ring
    rw [hadd, partialTraceOutBip_sum]
    have hterm : ∀ i : Fin k,
        partialTraceOutBip (((|a i| : ℝ) : ℂ) • ∑ z : Fin (m i), E i z) = ((|a i| : ℝ) : ℂ) • 1 := by
      intro i
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      have h := congr_fun (congr_fun (htp i) (a1, b1)) (a2, b2)
      simp only [partialTraceOutBip, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        ← Finset.mul_sum] at h ⊢
      rw [h]
    simp_rw [hterm, ← Finset.sum_smul, Complex.ofReal_sum]
  have htp_Ep : partialTraceOutBip Ep = (((∑ i, |a i| + 1) / 2 : ℝ) : ℂ) • 1 := by
    have h1 : partialTraceOutBip (Ep - Em) = 1 := by
      rw [← hdiff, partialTraceOutBip_choiMat hU]
    have hadd : partialTraceOutBip Ep + partialTraceOutBip Em = ((∑ i, |a i| : ℝ) : ℂ) • 1 := by
      rw [← htp_sum]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [partialTraceOutBip, Matrix.add_apply, Finset.sum_add_distrib]
    have hsub : partialTraceOutBip Ep - partialTraceOutBip Em = 1 := by
      rw [← h1]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [partialTraceOutBip, Matrix.sub_apply, Finset.sum_sub_distrib]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have ha := congr_fun (congr_fun hadd (a1, b1)) (a2, b2)
    have hs := congr_fun (congr_fun hsub (a1, b1)) (a2, b2)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at ha hs ⊢
    push_cast at ha ⊢; linear_combination (ha + hs) / 2
  -- Show S_param U ≤ √((g + 1) / 2), hence L_e U = 2 S_param U ^ 2 - 1 ≤ g!
  have hS_le : S_param U ≤ Real.sqrt ((∑ i, |a i| + 1) / 2) :=
    S_param_le_of_ppt_split hEp_psd hEm_psd hEp_ppt hdiff htp_Ep
  have hS0 := S_param_nonneg U
  have hg0 : 0 ≤ (∑ i, |a i| + 1) / 2 := by
    have : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hsq := pow_le_pow_left₀ hS0 hS_le 2
  rw [Real.sq_sqrt hg0] at hsq
  unfold L_e; linarith

lemma gammaPPT_feasible_nonempty {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β]
  (U : Matrix (α × β) (α × β) ℂ) :
  { g : ℝ | ∃ (k : ℕ) (a : Fin k → ℝ)
    (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
    (∀ i, IsSignedPPT (M i)) ∧ choiMat U = ∑ i, (a i : ℂ) • M i ∧ g = ∑ i, |a i| }.Nonempty := by
  -- Take c = Fintype.card α * Fintype.card β (spectral norm of J_U and J_U^{T_B} is ≤ d_A d_B)
  let dA : ℝ := Fintype.card α
  let dB : ℝ := Fintype.card β
  let c : ℝ := dA * dB + 1
  have hc_pos : 0 < c := by positivity
  have hdA_pos : 0 < dA := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_pos : 0 < dB := Nat.cast_pos.mpr Fintype.card_pos
  -- I_out / (dA dB) is a CPTP PPT channel with partialTraceOutBip = 1!
  let Jid : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
    ((dA * dB : ℝ)⁻¹ : ℂ) • (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
  have hJid_tp : partialTraceOutBip Jid = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceOutBip, Jid, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases h : a1 = a2 ∧ b1 = b2
    · rcases h with ⟨rfl, rfl⟩
      simp only [true_and, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hne : (dA * dB : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (mul_pos hdA_pos hdB_pos)
      simp only [dA, dB]; push_cast; field_simp
    · simp only [and_true, h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  -- Show (c • 1 - choiMat U) and (c • 1 + choiMat U) and their T_B are PSD!
  -- Even simpler: ‖choiMat U‖_F = dA * dB and ‖partialTransposeB (choiMat U)‖_F = dA * dB,
  -- and for any Hermitian H, (‖H‖_F • 1 ± H) is PSD!
  have hHerm_le_frob : ∀ (H : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      H.IsHermitian → ((frobNorm H : ℂ) • (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) - H).PosSemidef := by
    let ι := (α × α) × (β × β)
    intro H hH
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hH.eq, Complex.star_def, Complex.conj_ofReal]
    · have hq_im : (star x ⬝ᵥ H.mulVec x).im = 0 := by
        have hconj : star (star x ⬝ᵥ H.mulVec x) = star x ⬝ᵥ H.mulVec x := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : star (H j i) = H i j := by
            have h := congr_fun (congr_fun hH.eq i) j
            simpa [Matrix.conjTranspose_apply] using h
          rw [hij]; ring
        exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
      have hq_re : (star x ⬝ᵥ H.mulVec x).re ≤ frobNorm H * ∑ i : ι, ‖x i‖ ^ 2 := by
        calc (star x ⬝ᵥ H.mulVec x).re
            ≤ ‖star x ⬝ᵥ H.mulVec x‖ := Complex.re_le_norm _
          _ ≤ ∑ i : ι, ∑ j : ι, ‖star (x i) * (H i j * x j)‖ := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
              exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
          _ = ∑ p : ι × ι, ‖H p.1 p.2‖ * (‖x p.1‖ * ‖x p.2‖) := by
              symm; rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [norm_mul, norm_mul, norm_star]; ring
          _ ≤ Real.sqrt (∑ p : ι × ι, ‖H p.1 p.2‖ ^ 2) *
              Real.sqrt (∑ p : ι × ι, (‖x p.1‖ * ‖x p.2‖) ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
          _ = frobNorm H * ∑ i : ι, ‖x i‖ ^ 2 := by
              congr 1
              · unfold frobNorm frobNormSq; rw [Fintype.sum_prod_type]
              · have h2 : ∑ p : ι × ι, (‖x p.1‖ * ‖x p.2‖) ^ 2 = (∑ i : ι, ‖x i‖ ^ 2) ^ 2 := by
                  rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                rw [h2, Real.sqrt_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hxx : star x ⬝ᵥ x = ((∑ i : ι, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [complex_star_mul_self, Complex.ofReal_pow]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, hxx, smul_eq_mul, Complex.le_def]
      exact ⟨by simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]; linarith,
        by simp only [Complex.zero_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, add_zero, hq_im, sub_self]⟩
  let M0 := ((frobNorm (choiMat U) + frobNorm (partialTransposeB (choiMat U)) + 1) * (dA * dB) + 1)
  let K : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ := (M0 : ℂ) • Jid
  have hK_psd : K.PosSemidef := by
    dsimp only [K, Jid]; rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    have hnn : 0 ≤ M0 * (dA * dB)⁻¹ := by
      have h1 : 0 ≤ frobNorm (choiMat U) := frobNorm_nonneg _
      have h2 : 0 ≤ frobNorm (partialTransposeB (choiMat U)) := frobNorm_nonneg _
      have h3 : 0 ≤ dA * dB := mul_nonneg (le_of_lt hdA_pos) (le_of_lt hdB_pos)
      positivity
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hnn)
  have hK_ge_J : (K - choiMat U).PosSemidef := by
    have hsplit : K - choiMat U =
        (((M0 * (dA * dB)⁻¹ - frobNorm (choiMat U) : ℝ) : ℂ) • 1) +
        ((frobNorm (choiMat U) : ℂ) • 1 - choiMat U) := by
      dsimp only [K, Jid]; rw [smul_smul]; ext p q; simp; push_cast; ring
    rw [hsplit]
    have hnn : 0 ≤ M0 * (dA * dB)⁻¹ - frobNorm (choiMat U) := by
      have h1 : 0 ≤ frobNorm (choiMat U) := frobNorm_nonneg _
      have h2 : 0 ≤ frobNorm (partialTransposeB (choiMat U)) := frobNorm_nonneg _
      have hd : 0 < dA * dB := mul_pos hdA_pos hdB_pos
      dsimp only [M0]
      have : ((frobNorm (choiMat U) + frobNorm (partialTransposeB (choiMat U)) + 1) * (dA * dB) + 1) *
          (dA * dB)⁻¹ = frobNorm (choiMat U) + frobNorm (partialTransposeB (choiMat U)) + 1 + (dA * dB)⁻¹ := by
        field_simp
      rw [this]; linarith [inv_pos.mpr hd]
    exact (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hnn)).add
      (hHerm_le_frob (choiMat U) (ketbra_isHermitian _))
  have hK_ge_Jtb : (partialTransposeB (K - choiMat U)).PosSemidef := by
    have hptK : partialTransposeB K = K := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [partialTransposeB, K, Jid, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases h : a1 = a2 ∧ b1 = b2
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h1 : ¬ (a1 = a2 ∧ b2 = b1) := by intro ⟨ha, hb⟩; exact h ⟨ha, hb.symm⟩
        rw [if_neg h, if_neg h1]
    have hpt_sub : partialTransposeB (K - choiMat U) = K - partialTransposeB (choiMat U) := by
      calc partialTransposeB (K - choiMat U)
          = partialTransposeB K - partialTransposeB (choiMat U) := by
              ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [partialTransposeB]
        _ = K - partialTransposeB (choiMat U) := by rw [hptK]
    rw [hpt_sub]
    have hsplit : K - partialTransposeB (choiMat U) =
        (((M0 * (dA * dB)⁻¹ - frobNorm (partialTransposeB (choiMat U)) : ℝ) : ℂ) • 1) +
        ((frobNorm (partialTransposeB (choiMat U)) : ℂ) • 1 - partialTransposeB (choiMat U)) := by
      dsimp only [K, Jid]; rw [smul_smul]; ext p q; simp; push_cast; ring
    rw [hsplit]
    have hnn : 0 ≤ M0 * (dA * dB)⁻¹ - frobNorm (partialTransposeB (choiMat U)) := by
      have h1 : 0 ≤ frobNorm (choiMat U) := frobNorm_nonneg _
      have h2 : 0 ≤ frobNorm (partialTransposeB (choiMat U)) := frobNorm_nonneg _
      have hd : 0 < dA * dB := mul_pos hdA_pos hdB_pos
      dsimp only [M0]
      have : ((frobNorm (choiMat U) + frobNorm (partialTransposeB (choiMat U)) + 1) * (dA * dB) + 1) *
          (dA * dB)⁻¹ = frobNorm (choiMat U) + frobNorm (partialTransposeB (choiMat U)) + 1 + (dA * dB)⁻¹ := by
        field_simp
      rw [this]; linarith [inv_pos.mpr hd]
    have hHtb : (partialTransposeB (choiMat U)).IsHermitian := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [partialTransposeB, choiMat, ketbra, vecOuter, Matrix.conjTranspose_apply, mul_comm]
    exact (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hnn)).add
      (hHerm_le_frob (partialTransposeB (choiMat U)) hHtb)
  have hK_ge_negJ : (K + choiMat U).PosSemidef := hK_psd.add (ketbra_posSemidef _)
  have hK_ge_negJtb : (partialTransposeB (K + choiMat U)).PosSemidef := by
    have hptK : partialTransposeB K = K := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [partialTransposeB, K, Jid, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases h : a1 = a2 ∧ b1 = b2
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h1 : ¬ (a1 = a2 ∧ b2 = b1) := by intro ⟨ha, hb⟩; exact h ⟨ha, hb.symm⟩
        rw [if_neg h, if_neg h1]
    have hpt_add : partialTransposeB (K + choiMat U) = K - (-partialTransposeB (choiMat U)) := by
      calc partialTransposeB (K + choiMat U)
          = partialTransposeB K + partialTransposeB (choiMat U) := by
              ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [partialTransposeB]
        _ = K - (-partialTransposeB (choiMat U)) := by rw [hptK, sub_neg_eq_add]
    rw [hpt_add]
    have hfneg : frobNorm (-partialTransposeB (choiMat U)) = frobNorm (partialTransposeB (choiMat U)) := by
      simp [frobNorm, frobNormSq]
    have hsplit : K - (-partialTransposeB (choiMat U)) =
        (((M0 * (dA * dB)⁻¹ - frobNorm (-partialTransposeB (choiMat U)) : ℝ) : ℂ) • 1) +
        ((frobNorm (-partialTransposeB (choiMat U)) : ℂ) • 1 - (-partialTransposeB (choiMat U))) := by
      dsimp only [K, Jid]; rw [smul_smul]; ext p q; simp; push_cast; ring
    rw [hsplit]
    have hnn : 0 ≤ M0 * (dA * dB)⁻¹ - frobNorm (-partialTransposeB (choiMat U)) := by
      rw [hfneg]
      have h1 : 0 ≤ frobNorm (choiMat U) := frobNorm_nonneg _
      have h2 : 0 ≤ frobNorm (partialTransposeB (choiMat U)) := frobNorm_nonneg _
      have hd : 0 < dA * dB := mul_pos hdA_pos hdB_pos
      dsimp only [M0]
      have : ((frobNorm (choiMat U) + frobNorm (partialTransposeB (choiMat U)) + 1) * (dA * dB) + 1) *
          (dA * dB)⁻¹ = frobNorm (choiMat U) + frobNorm (partialTransposeB (choiMat U)) + 1 + (dA * dB)⁻¹ := by
        field_simp
      rw [this]; linarith [inv_pos.mpr hd]
    have hHtb : (-partialTransposeB (choiMat U)).IsHermitian := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [partialTransposeB, choiMat, ketbra, vecOuter, Matrix.conjTranspose_apply, mul_comm]
    exact (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hnn)).add
      (hHerm_le_frob (-partialTransposeB (choiMat U)) hHtb)
  -- Now (2 * M0)⁻¹ • (K + choiMat U) and (2 * M0)⁻¹ • (K - choiMat U) form a 2-outcome PPT instrument
  -- with signs (+1, -1) and weight M0!
  have hM0_pos : 0 < M0 := by
    have h1 : 0 ≤ frobNorm (choiMat U) := frobNorm_nonneg _
    have h2 : 0 ≤ frobNorm (partialTransposeB (choiMat U)) := frobNorm_nonneg _
    have hd : 0 < dA * dB := mul_pos hdA_pos hdB_pos
    positivity
  let E0 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
    ((2 * M0 : ℝ)⁻¹ : ℂ) • (K + choiMat U)
  let E1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
    ((2 * M0 : ℝ)⁻¹ : ℂ) • (K - choiMat U)
  have h2M0_nn : (0 : ℂ) ≤ ((2 * M0 : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (by linarith [hM0_pos]))
  have hPPT_M : IsSignedPPT (E0 - E1) := by
    refine ⟨2, ![E0, E1], ![1, -1], ?_, ?_, ?_, ?_⟩
    · intro z; fin_cases z
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        refine ⟨by dsimp only [E0]; exact hK_ge_negJ.smul h2M0_nn, ?_⟩
        have hpt0 : partialTransposeB E0 = ((2 * M0 : ℝ)⁻¹ : ℂ) • partialTransposeB (K + choiMat U) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp only [E0, partialTransposeB, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hpt0]; exact hK_ge_negJtb.smul h2M0_nn
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        refine ⟨by dsimp only [E1]; exact hK_ge_J.smul h2M0_nn, ?_⟩
        have hpt1 : partialTransposeB E1 = ((2 * M0 : ℝ)⁻¹ : ℂ) • partialTransposeB (K - choiMat U) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp only [E1, partialTransposeB, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hpt1]; exact hK_ge_Jtb.smul h2M0_nn
    · rw [Fin.sum_univ_two]
      have hsum : E0 + E1 = Jid := by
        dsimp only [E0, E1, K]; ext p q; simp only [Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        have hne : (M0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM0_pos)
        push_cast; field_simp; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsum, hJid_tp]
    · intro z; fin_cases z <;> norm_num
    · rw [Fin.sum_univ_two]; simp [sub_eq_add_neg]
  refine ⟨|M0|, 1, fun _ => M0, fun _ => E0 - E1, fun _ => hPPT_M, ?_, by simp⟩
  rw [Fin.sum_univ_one]
  dsimp only [E0, E1]
  ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hne : (M0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM0_pos)
  push_cast; field_simp; ring

/-- **Universal entanglement-robustness lower bound:** `L_e(U) ≤ γ_PPT(U)` for every
    bipartite unitary `U` on nonempty finite-dimensional spaces. -/
theorem L_e_le_gammaPPT {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) :
    L_e U ≤ gammaPPT U :=
  le_csInf (gammaPPT_feasible_nonempty U) (L_e_le_of_ppt_decomp hU)

end UniversalLeLowerBound

section Proposition1

/-- Compact `(d_A² + d_B²)`-dimensional primal factorization SDP `S_sdp(U)` (eq. (5)). -/
noncomputable def S_sdp {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ ∃ (XA : Matrix (α × α) (α × α) ℂ) (XB : Matrix (β × β) (β × β) ℂ),
    (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).PosSemidef ∧
    ((t : ℂ) • (1 : Matrix α α ℂ) - partialTraceOut XA).PosSemidef ∧
    ((t : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut XB).PosSemidef }

/-- Factorization-norm characterization `S_fact(U)` (eq. (6)). -/
noncomputable def S_fact {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf { v : ℝ | ∃ (m : ℕ) (L : Matrix (α × α) (Fin m) ℂ) (R : Matrix (Fin m) (β × β) ℂ),
    realign U = L * R ∧
    v = Real.sqrt (spectralNorm (partialTraceOut (L * Lᴴ)) *
      spectralNorm (partialTraceOut (Rᴴ * R))) }

lemma partialTraceOut_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix (ι × ι) (ι × ι) ℂ} (hX : X.PosSemidef) :
    (partialTraceOut X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hX ⊢
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [partialTraceOut, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h := congr_fun (congr_fun hX.1.eq (i, o)) (j, o)
    simpa [Matrix.conjTranspose_apply] using h
  · have hsum : star v ⬝ᵥ (partialTraceOut X).mulVec v =
        ∑ o : ι, star (fun p : ι × ι => if p.2 = o then v p.1 else 0) ⬝ᵥ
          X.mulVec (fun p : ι × ι => if p.2 = o then v p.1 else 0) := by
      simp only [dotProduct, Matrix.mulVec, partialTraceOut, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_prod_type]
      trans (∑ o : ι, ∑ i : ι, star (v i) * ∑ j : ι, X (i, o) (j, o) * v j)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc star (v i) * ∑ j : ι, (∑ o : ι, X (i, o) (j, o)) * v j
            = ∑ j : ι, ∑ o : ι, star (v i) * (X (i, o) (j, o) * v j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ o : ι, ∑ j : ι, star (v i) * (X (i, o) (j, o) * v j) := Finset.sum_comm
          _ = ∑ o : ι, star (v i) * ∑ j : ι, X (i, o) (j, o) * v j := by
                refine Finset.sum_congr rfl fun o _ => (Finset.mul_sum _ _ _).symm
      · refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun i _ => ?_
        symm
        rw [Finset.sum_eq_single o]
        · simp only [↓reduceIte]; congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single o]
          · simp
          · intro o' _ ho'; simp [ho']
          · intro h; exact absurd (Finset.mem_univ o) h
        · intro o' _ ho'; simp [ho']
        · intro h; exact absurd (Finset.mem_univ o) h
    rw [hsum]
    exact Finset.sum_nonneg fun o _ => hX.2 _

/-- Diagonal blocks of a block-PSD matrix are PSD. -/
lemma fromBlocks_posSemidef_left {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {M : Matrix ι κ ℂ} {B : Matrix κ κ ℂ}
    (h : (Matrix.fromBlocks A M Mᴴ B).PosSemidef) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun h.1.eq (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks] using hij
  · have hx := h.2 (Sum.elim x 0)
    have heq : star (Sum.elim x (0 : κ → ℂ)) ⬝ᵥ (Matrix.fromBlocks A M Mᴴ B).mulVec (Sum.elim x 0) =
        star x ⬝ᵥ A.mulVec x := by
      simp [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type]
    rwa [heq] at hx

lemma fromBlocks_posSemidef_right {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {M : Matrix ι κ ℂ} {B : Matrix κ κ ℂ}
    (h : (Matrix.fromBlocks A M Mᴴ B).PosSemidef) : B.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h ⊢
  refine ⟨?_, fun y => ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun h.1.eq (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks] using hij
  · have hy := h.2 (Sum.elim 0 y)
    have heq : star (Sum.elim (0 : ι → ℂ) y) ⬝ᵥ (Matrix.fromBlocks A M Mᴴ B).mulVec (Sum.elim 0 y) =
        star y ⬝ᵥ B.mulVec y := by
      simp [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type]
    rwa [heq] at hy

/-- Gram factorization of a block-PSD matrix: `[[XA, M], [Mᴴ, XB]] ⪰ 0` implies
    `M = L R`, `XA = L Lᴴ`, `XB = Rᴴ R`. -/
lemma fromBlocks_gram_factorization {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {XA : Matrix ι ι ℂ} {M : Matrix ι κ ℂ} {XB : Matrix κ κ ℂ}
    (h : (Matrix.fromBlocks XA M Mᴴ XB).PosSemidef) :
    ∃ (m : ℕ) (L : Matrix ι (Fin m) ℂ) (R : Matrix (Fin m) κ ℂ),
      M = L * R ∧ XA = L * Lᴴ ∧ XB = Rᴴ * R := by
  let S := posSemidefSqrt h
  have hS_sq : S * S = Matrix.fromBlocks XA M Mᴴ XB := posSemidefSqrt_mul_self h
  have hS_herm : Sᴴ = S := (posSemidefSqrt_isHermitian h).eq
  let e : (ι ⊕ κ) ≃ Fin (Fintype.card (ι ⊕ κ)) := Fintype.equivFin (ι ⊕ κ)
  let L : Matrix ι (Fin (Fintype.card (ι ⊕ κ))) ℂ :=
    Matrix.of fun i j => S (Sum.inl i) (e.symm j)
  let R : Matrix (Fin (Fintype.card (ι ⊕ κ))) κ ℂ :=
    Matrix.of fun j k => S (e.symm j) (Sum.inr k)
  refine ⟨Fintype.card (ι ⊕ κ), L, R, ?_, ?_, ?_⟩
  · ext i k
    have h1 := congr_fun (congr_fun hS_sq (Sum.inl i)) (Sum.inr k)
    simp only [Matrix.mul_apply, Matrix.fromBlocks_apply₁₂, L, R, Matrix.of_apply] at h1 ⊢
    rw [← h1]
    exact (Equiv.sum_comp e.symm (fun p => S (Sum.inl i) p * S p (Sum.inr k))).symm
  · ext i i'
    have h1 := congr_fun (congr_fun hS_sq (Sum.inl i)) (Sum.inl i')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
      L, Matrix.of_apply] at h1 ⊢
    rw [← h1]
    trans (∑ p : ι ⊕ κ, S (Sum.inl i) p * star (S (Sum.inl i') p))
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hs := congr_fun (congr_fun hS_herm p) (Sum.inl i')
      simpa [Matrix.conjTranspose_apply] using congr_arg (S (Sum.inl i) p * ·) hs.symm
    · exact (Equiv.sum_comp e.symm (fun p => S (Sum.inl i) p * star (S (Sum.inl i') p))).symm
  · ext k k'
    have h1 := congr_fun (congr_fun hS_sq (Sum.inr k)) (Sum.inr k')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂,
      R, Matrix.of_apply] at h1 ⊢
    rw [← h1]
    trans (∑ p : ι ⊕ κ, star (S p (Sum.inr k)) * S p (Sum.inr k'))
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hs := congr_fun (congr_fun hS_herm (Sum.inr k)) p
      simpa [Matrix.conjTranspose_apply] using congr_arg (· * S p (Sum.inr k')) hs.symm
    · exact (Equiv.sum_comp e.symm (fun p => star (S p (Sum.inr k)) * S p (Sum.inr k'))).symm

/-- Conversely, any factorization `M = L R` gives a block-PSD matrix `[[L Lᴴ, M], [Mᴴ, Rᴴ R]]`. -/
lemma fromBlocks_posSemidef_of_factorization {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (L : Matrix ι μ ℂ) (R : Matrix μ κ ℂ) :
    (Matrix.fromBlocks (L * Lᴴ) (L * R) (L * R)ᴴ (Rᴴ * R)).PosSemidef := by
  let Z : Matrix μ (ι ⊕ κ) ℂ := Matrix.of fun m p => Sum.elim (fun i => star (L i m)) (fun k => R m k) p
  have heq : Matrix.fromBlocks (L * Lᴴ) (L * R) (L * R)ᴴ (Rᴴ * R) = Zᴴ * Z := by
    ext p q
    cases p with
    | inl i =>
      cases q with
      | inl i' =>
        simp [Z, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
      | inr k =>
        simp [Z, Matrix.mul_apply, Matrix.conjTranspose_apply]
    | inr k =>
      cases q with
      | inl i =>
        simp [Z, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul, mul_comm]
      | inr k' =>
        simp [Z, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self Z

/-- **Proposition 1 (SDP = Factorization norm):** `S_sdp(U) = S_fact(U)`. -/
theorem prop_sdp_fact_eq {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (U : Matrix (α × β) (α × β) ℂ) :
    S_sdp U = S_fact U := by
  -- Both feasible sets are nonempty and bounded below by 0
  have hne_sdp : { t : ℝ | 0 ≤ t ∧ ∃ (XA : Matrix (α × α) (α × α) ℂ) (XB : Matrix (β × β) (β × β) ℂ),
      (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).PosSemidef ∧
      ((t : ℂ) • (1 : Matrix α α ℂ) - partialTraceOut XA).PosSemidef ∧
      ((t : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut XB).PosSemidef }.Nonempty := by
    -- Take L = realign U, R = 1 via equivFin
    let e : (β × β) ≃ Fin (Fintype.card (β × β)) := Fintype.equivFin (β × β)
    let L : Matrix (α × α) (Fin (Fintype.card (β × β))) ℂ :=
      Matrix.of fun a j => realign U a (e.symm j)
    let R : Matrix (Fin (Fintype.card (β × β))) (β × β) ℂ :=
      Matrix.of fun j b => if e.symm j = b then 1 else 0
    have hLR : realign U = L * R := by
      ext a b
      simp only [Matrix.mul_apply, L, R, Matrix.of_apply]
      rw [Finset.sum_eq_single (e b)]
      · simp
      · intro j _ hj; have : e.symm j ≠ b := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ (e b)) h
    have hblk := fromBlocks_posSemidef_of_factorization L R
    rw [← hLR] at hblk
    let t := max (spectralNorm (partialTraceOut (L * Lᴴ))) (spectralNorm (partialTraceOut (Rᴴ * R)))
    have ht0 : 0 ≤ t := le_trans (spectralNorm_nonneg _) (le_max_left _ _)
    have hLL : (L * Lᴴ).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self Lᴴ
      simpa [Matrix.conjTranspose_conjTranspose] using h
    have hRR : (Rᴴ * R).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self R
    refine ⟨t, ht0, L * Lᴴ, Rᴴ * R, hblk, ?_, ?_⟩
    · exact (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hLL) ht0).mpr (le_max_left _ _)
    · exact (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hRR) ht0).mpr (le_max_right _ _)
  have hne_fact : { v : ℝ | ∃ (m : ℕ) (L : Matrix (α × α) (Fin m) ℂ) (R : Matrix (Fin m) (β × β) ℂ),
      realign U = L * R ∧
      v = Real.sqrt (spectralNorm (partialTraceOut (L * Lᴴ)) *
        spectralNorm (partialTraceOut (Rᴴ * R))) }.Nonempty := by
    rcases hne_sdp with ⟨t, _, XA, XB, hblk, _, _⟩
    obtain ⟨m, L, R, hLR, _, _⟩ := fromBlocks_gram_factorization hblk
    exact ⟨_, m, L, R, hLR, rfl⟩
  have hbdd_sdp : BddBelow { t : ℝ | 0 ≤ t ∧ ∃ (XA : Matrix (α × α) (α × α) ℂ) (XB : Matrix (β × β) (β × β) ℂ),
      (Matrix.fromBlocks XA (realign U) (realign U)ᴴ XB).PosSemidef ∧
      ((t : ℂ) • (1 : Matrix α α ℂ) - partialTraceOut XA).PosSemidef ∧
      ((t : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut XB).PosSemidef } :=
    ⟨0, fun _ ht => ht.1⟩
  have hbdd_fact : BddBelow { v : ℝ | ∃ (m : ℕ) (L : Matrix (α × α) (Fin m) ℂ) (R : Matrix (Fin m) (β × β) ℂ),
      realign U = L * R ∧
      v = Real.sqrt (spectralNorm (partialTraceOut (L * Lᴴ)) *
        spectralNorm (partialTraceOut (Rᴴ * R))) } :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact Real.sqrt_nonneg _⟩
  apply le_antisymm
  · -- S_sdp U ≤ S_fact U
    apply le_csInf hne_fact
    rintro _ ⟨m, L, R, hLR, rfl⟩
    let a := spectralNorm (partialTraceOut (L * Lᴴ))
    let b := spectralNorm (partialTraceOut (Rᴴ * R))
    have ha0 : 0 ≤ a := spectralNorm_nonneg _
    have hb0 : 0 ≤ b := spectralNorm_nonneg _
    have hLL : (L * Lᴴ).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self Lᴴ
      simpa [Matrix.conjTranspose_conjTranspose] using h
    have hRR : (Rᴴ * R).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self R
    -- For every ε > 0, rescale by ((b+ε)/(a+ε))^(1/4) to get S_sdp U ≤ √((a+ε)(b+ε))
    have heps : ∀ ε : ℝ, 0 < ε → S_sdp U ≤ Real.sqrt ((a + ε) * (b + ε)) := by
      intro ε hε
      have hae : 0 < a + ε := by linarith
      have hbe : 0 < b + ε := by linarith
      let s : ℝ := Real.sqrt (Real.sqrt ((b + ε) / (a + ε)))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hbe hae))
      let L' : Matrix (α × α) (Fin m) ℂ := (s : ℂ) • L
      let R' : Matrix (Fin m) (β × β) ℂ := (s⁻¹ : ℂ) • R
      have hLR' : realign U = L' * R' := by
        rw [hLR]; dsimp only [L', R']
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)), one_smul]
      have hblk := fromBlocks_posSemidef_of_factorization L' R'
      rw [← hLR'] at hblk
      have hs_sq : s ^ 2 = Real.sqrt ((b + ε) / (a + ε)) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have hA_tp : (((Real.sqrt ((a + ε) * (b + ε)) : ℝ) : ℂ) • (1 : Matrix α α ℂ) -
          partialTraceOut (L' * L'ᴴ)).PosSemidef := by
        have hLL' : partialTraceOut (L' * L'ᴴ) = ((s ^ 2 : ℝ) : ℂ) • partialTraceOut (L * Lᴴ) := by
          ext i j
          simp only [partialTraceOut, L', Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        rw [hLL']
        have hle := (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hLL)
          (le_of_lt hae)).mpr (by linarith)
        have hscaled := hle.smul (Complex.zero_le_real.mpr (sq_nonneg s))
        have hcoeff : s ^ 2 * (a + ε) = Real.sqrt ((a + ε) * (b + ε)) := by
          rw [hs_sq, Real.sqrt_div (le_of_lt hbe)]
          have hsqA : Real.sqrt (a + ε) * Real.sqrt (a + ε) = a + ε := Real.mul_self_sqrt (le_of_lt hae)
          rw [Real.sqrt_mul (le_of_lt hae)]
          have hne : Real.sqrt (a + ε) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hae)
          field_simp; nlinarith [hsqA]
        convert hscaled using 1
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, hcoeff]
      have hB_tp : (((Real.sqrt ((a + ε) * (b + ε)) : ℝ) : ℂ) • (1 : Matrix β β ℂ) -
          partialTraceOut (R'ᴴ * R')).PosSemidef := by
        have hRR' : partialTraceOut (R'ᴴ * R') = (((s ^ 2)⁻¹ : ℝ) : ℂ) • partialTraceOut (Rᴴ * R) := by
          ext i j
          simp only [partialTraceOut, R', Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.smul_apply, smul_eq_mul, star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        rw [hRR']
        have hle := (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hRR)
          (le_of_lt hbe)).mpr (by linarith)
        have hscaled := hle.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (sq_nonneg s)))
        have hcoeff : (s ^ 2)⁻¹ * (b + ε) = Real.sqrt ((a + ε) * (b + ε)) := by
          rw [hs_sq, Real.sqrt_div (le_of_lt hbe), inv_div, Real.sqrt_mul (le_of_lt hae)]
          have hsqB : Real.sqrt (b + ε) * Real.sqrt (b + ε) = b + ε := Real.mul_self_sqrt (le_of_lt hbe)
          have hne : Real.sqrt (b + ε) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hbe)
          field_simp; nlinarith [hsqB]
        convert hscaled using 1
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, hcoeff]
      exact csInf_le hbdd_sdp ⟨Real.sqrt_nonneg _, L' * L'ᴴ, R'ᴴ * R', hblk, hA_tp, hB_tp⟩
    -- Take ε → 0
    by_contra hlt
    push_neg at hlt
    have hcont : Filter.Tendsto (fun ε : ℝ => Real.sqrt ((a + ε) * (b + ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (a * b))) := by
      have h1 : Filter.Tendsto (fun ε : ℝ => Real.sqrt ((a + ε) * (b + ε)))
          (nhds 0) (nhds (Real.sqrt ((a + 0) * (b + 0)))) :=
        Continuous.tendsto (by fun_prop) 0
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hev := (tendsto_order.mp hcont).2 (S_sdp U) hlt
    rw [eventually_nhdsWithin_iff] at hev
    rcases (Metric.eventually_nhds_iff.mp hev) with ⟨δ, hδ, hmem⟩
    have hε : 0 < δ / 2 := half_pos hδ
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]; linarith
    have hlt2 := hmem hdist hε
    linarith [heps (δ / 2) hε]
  · -- S_fact U ≤ S_sdp U
    apply le_csInf hne_sdp
    rintro t ⟨ht0, XA, XB, hblk, hAtp, hBtp⟩
    obtain ⟨m, L, R, hLR, hXA, hXB⟩ := fromBlocks_gram_factorization hblk
    have hLL : (L * Lᴴ).PosSemidef := hXA ▸ fromBlocks_posSemidef_left hblk
    have hRR : (Rᴴ * R).PosSemidef := hXB ▸ fromBlocks_posSemidef_right hblk
    have ha := (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hLL) ht0).mp
      (hXA ▸ hAtp)
    have hb := (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hRR) ht0).mp
      (hXB ▸ hBtp)
    have hsqrt : Real.sqrt (spectralNorm (partialTraceOut (L * Lᴴ)) *
        spectralNorm (partialTraceOut (Rᴴ * R))) ≤ t := by
      calc Real.sqrt (spectralNorm (partialTraceOut (L * Lᴴ)) *
              spectralNorm (partialTraceOut (Rᴴ * R)))
          ≤ Real.sqrt (t * t) := Real.sqrt_le_sqrt
              (mul_le_mul ha hb (spectralNorm_nonneg _) ht0)
        _ = t := Real.sqrt_mul_self ht0
    exact le_trans (csInf_le hbdd_fact ⟨m, L, R, hLR, rfl⟩) hsqrt

/-- **Proposition 1 (Weak duality):** `S(U) ≤ S_sdp(U)`. -/
theorem prop_sdp_weak_duality {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (U : Matrix (α × β) (α × β) ℂ) :
    S_param U ≤ S_sdp U := by
  rw [prop_sdp_fact_eq]
  have hne_S : { v : ℝ | ∃ (ρA : Matrix α α ℂ) (ρB : Matrix β β ℂ)
      (hA : IsDensityMatrix ρA) (hB : IsDensityMatrix ρB),
      v = traceNorm (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * realign U *
        kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)) }.Nonempty := by
    let a0 := Classical.arbitrary α
    let b0 := Classical.arbitrary β
    let ρA := ketbra (fun a : α => if a = a0 then (1 : ℂ) else 0)
    let ρB := ketbra (fun b : β => if b = b0 then (1 : ℂ) else 0)
    exact ⟨_, ρA, ρB, ⟨ketbra_posSemidef _, by rw [trace_ketbra, Finset.sum_eq_single a0] <;> simp⟩,
      ⟨ketbra_posSemidef _, by rw [trace_ketbra, Finset.sum_eq_single b0] <;> simp⟩, rfl⟩
  have hne_fact : { v : ℝ | ∃ (m : ℕ) (L : Matrix (α × α) (Fin m) ℂ) (R : Matrix (Fin m) (β × β) ℂ),
      realign U = L * R ∧
      v = Real.sqrt (spectralNorm (partialTraceOut (L * Lᴴ)) *
        spectralNorm (partialTraceOut (Rᴴ * R))) }.Nonempty := by
    let e : (β × β) ≃ Fin (Fintype.card (β × β)) := Fintype.equivFin (β × β)
    let L : Matrix (α × α) (Fin (Fintype.card (β × β))) ℂ :=
      Matrix.of fun a j => realign U a (e.symm j)
    let R : Matrix (Fin (Fintype.card (β × β))) (β × β) ℂ :=
      Matrix.of fun j b => if e.symm j = b then 1 else 0
    refine ⟨_, Fintype.card (β × β), L, R, ?_, rfl⟩
    ext a b
    simp only [Matrix.mul_apply, L, R, Matrix.of_apply]
    rw [Finset.sum_eq_single (e b)]
    · simp
    · intro j _ hj; have : e.symm j ≠ b := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ (e b)) h
  apply le_csInf hne_fact
  rintro _ ⟨m, L, R, hLR, rfl⟩
  apply csSup_le hne_S
  rintro _ ⟨ρA, ρB, hA, hB, rfl⟩
  rw [hLR, ← Matrix.mul_assoc, Matrix.mul_assoc (kron (posSemidefSqrt hA.1) 1 * L)]
  have hcs := traceNorm_mul_le_frob
    (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * L)
    (R * kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ))
  have hL_frob : frobNormSq (kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) * L) ≤
      spectralNorm (partialTraceOut (L * Lᴴ)) := by
    rw [frobNormSq_eq_trace_mul_conjTranspose_re, Matrix.conjTranspose_mul,
      kron_conjTranspose, Matrix.conjTranspose_one, (posSemidefSqrt_isHermitian hA.1).eq,
      Matrix.mul_assoc, Matrix.trace_mul_comm (kron (posSemidefSqrt hA.1) 1)]
    have hmul : L * (Lᴴ * kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ)) *
        kron (posSemidefSqrt hA.1) (1 : Matrix α α ℂ) =
        L * Lᴴ * kron ρA (1 : Matrix α α ℂ) := by
      simp only [Matrix.mul_assoc]
      rw [kron_mul, posSemidefSqrt_mul_self hA.1, Matrix.one_mul]
    rw [hmul]
    have htr : (L * Lᴴ * kron ρA (1 : Matrix α α ℂ)).trace =
        (partialTraceOut (L * Lᴴ) * ρA).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceOut, kron,
        Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.sum_eq_single o]
      · simp
      · intro o' _ ho'; simp [ho']
      · intro h; exact absurd (Finset.mem_univ o) h
    rw [htr]
    have hLL : (L * Lᴴ).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self Lᴴ
      simpa [Matrix.conjTranspose_conjTranspose] using h
    have hle := (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hLL)
      (spectralNorm_nonneg _)).mpr le_rfl
    have h0 := trace_mul_posSemidef_nonneg hle hA.1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hA.2, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h0
    linarith
  have hR_frob : frobNormSq (R * kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)) ≤
      spectralNorm (partialTraceOut (Rᴴ * R)) := by
    rw [frobNormSq_eq_trace_conjTranspose_mul_re, Matrix.conjTranspose_mul,
      kron_conjTranspose, Matrix.conjTranspose_one, (posSemidefSqrt_isHermitian hB.1).eq,
      Matrix.mul_assoc, Matrix.trace_mul_comm (kron (posSemidefSqrt hB.1) 1)]
    have hmul : Rᴴ * (R * kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ)) *
        kron (posSemidefSqrt hB.1) (1 : Matrix β β ℂ) =
        Rᴴ * R * kron ρB (1 : Matrix β β ℂ) := by
      simp only [Matrix.mul_assoc]
      rw [kron_mul, posSemidefSqrt_mul_self hB.1, Matrix.one_mul]
    rw [hmul]
    have htr : (Rᴴ * R * kron ρB (1 : Matrix β β ℂ)).trace =
        (partialTraceOut (Rᴴ * R) * ρB).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceOut, kron,
        Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.sum_eq_single o]
      · simp
      · intro o' _ ho'; simp [ho']
      · intro h; exact absurd (Finset.mem_univ o) h
    rw [htr]
    have hRR : (Rᴴ * R).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self R
    have hle := (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hRR)
      (spectralNorm_nonneg _)).mpr le_rfl
    have h0 := trace_mul_posSemidef_nonneg hle hB.1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hB.2, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h0
    linarith
  calc traceNorm _
      ≤ frobNorm (kron (posSemidefSqrt hA.1) 1 * L) *
        frobNorm (R * kron (posSemidefSqrt hB.1) 1) := hcs
    _ ≤ Real.sqrt (spectralNorm (partialTraceOut (L * Lᴴ))) *
        Real.sqrt (spectralNorm (partialTraceOut (Rᴴ * R))) :=
        mul_le_mul (Real.sqrt_le_sqrt hL_frob) (Real.sqrt_le_sqrt hR_frob)
          (frobNorm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (spectralNorm (partialTraceOut (L * Lᴴ)) *
        spectralNorm (partialTraceOut (Rᴴ * R))) :=
        (Real.sqrt_mul (spectralNorm_nonneg _) _).symm

/-- Closedness of the PSD cone in `Matrix ι ι ℂ`. -/
lemma isClosed_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsClosed { A : Matrix ι ι ℂ | A.PosSemidef } := by
  have heq : { A : Matrix ι ι ℂ | A.PosSemidef } =
      (⋂ i : ι, ⋂ j : ι, { A : Matrix ι ι ℂ | star (A j i) = A i j }) ∩
      (⋂ x : ι → ℂ, { A : Matrix ι ι ℂ | 0 ≤ (star x ⬝ᵥ A.mulVec x).re } ∩
        { A : Matrix ι ι ℂ | (star x ⬝ᵥ A.mulVec x).im = 0 }) := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Complex.le_def, Complex.zero_re, Complex.zero_im]
    constructor
    · rintro ⟨hH, hq⟩
      refine ⟨fun i j => congr_fun (congr_fun hH.eq i) j, fun x => ⟨(hq x).1, (hq x).2.symm⟩⟩
    · rintro ⟨hH, hq⟩
      exact ⟨by ext i j; exact hH i j, fun x => ⟨(hq x).1, (hq x).2.symm⟩⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · refine isClosed_iInter fun x => IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const

/-- For PSD `X`, every entry satisfies `‖X i j‖ ≤ Tr(X).re`. -/
lemma posSemidef_entry_norm_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (i j : ι) :
    ‖X i j‖ ≤ X.trace.re := by
  have hdiag : ∀ k : ι, 0 ≤ (X k k).re ∧ (X k k).im = 0 := by
    intro k
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 (fun r => if r = k then 1 else 0)
    have hval : star (fun r : ι => if r = k then (1 : ℂ) else 0) ⬝ᵥ
        X.mulVec (fun r : ι => if r = k then (1 : ℂ) else 0) = X k k := by
      simp [dotProduct, Matrix.mulVec]
    rw [hval, Complex.le_def] at h0
    exact ⟨h0.1, h0.2.symm⟩
  have hdiag_le : ∀ k : ι, (X k k).re ≤ X.trace.re := by
    intro k
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.single_le_sum (fun r _ => (hdiag r).1) (Finset.mem_univ k)
  -- For 2×2 principal minor, |X i j|² ≤ (X i i).re * (X j j).re
  have h2x2 : ‖X i j‖ ^ 2 ≤ (X i i).re * (X j j).re := by
    by_cases h0 : X i j = 0
    · rw [h0, norm_zero, zero_pow (by norm_num)]
      exact mul_nonneg (hdiag i).1 (hdiag j).1
    · by_cases hij : i = j
      · subst hij
        have him := (hdiag i).2
        have hre := (hdiag i).1
        have hnorm : ‖X i i‖ = (X i i).re := by
          conv_lhs => rw [← Complex.re_add_im (X i i), him, Complex.ofReal_zero, zero_mul, add_zero]
          rw [Complex.norm_real, Real.norm_of_nonneg hre]
        rw [hnorm, sq]
      · -- Test quadratic form on v = t e_i - u e_j with u = star (X i j) / ‖X i j‖
        let u : ℂ := star (X i j) / (‖X i j‖ : ℂ)
        have hu_norm : star u * u = 1 := by
          rw [complex_star_mul_self]
          have hne : ‖X i j‖ ≠ 0 := norm_ne_zero_iff.mpr h0
          simp [u, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self hne]
        have hu_prod : X i j * u = (‖X i j‖ : ℂ) := by
          dsimp only [u]
          rw [← mul_div_assoc, complex_mul_star_self]
          have hne : (‖X i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          field_simp
        have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (X i i).re - 2 * t * ‖X i j‖ + (X j j).re := by
          intro t
          let v : ι → ℂ := fun r => (if r = i then (t : ℂ) else 0) + (if r = j then -u else 0)
          have hv0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v
          have hval : star v ⬝ᵥ X.mulVec v =
              (t : ℂ) ^ 2 * X i i - (t : ℂ) * (X i j * u + star u * X j i) + (star u * u) * X j j := by
            simp only [dotProduct, Matrix.mulVec, v, Pi.star_apply, star_add, add_mul,
              Finset.sum_add_distrib]
            have hX_v : ∀ r : ι, ∑ c : ι, X r c * ((if c = i then (t : ℂ) else 0) + (if c = j then -u else 0)) =
                X r i * (t : ℂ) + X r j * (-u) := by
              intro r
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_eq_single i]
                · simp
                · intro c _ hc; simp [hc]
                · intro h; exact absurd (Finset.mem_univ i) h
              · rw [Finset.sum_eq_single j]
                · simp
                · intro c _ hc; simp [hc]
                · intro h; exact absurd (Finset.mem_univ j) h
            simp_rw [hX_v]
            have h1 : ∑ r : ι, star (if r = i then (t : ℂ) else 0) * (X r i * (t : ℂ) + X r j * (-u)) =
                (t : ℂ) * (X i i * (t : ℂ) + X i j * (-u)) := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro r _ hr; simp [hr]
              · intro h; exact absurd (Finset.mem_univ i) h
            have h2 : ∑ r : ι, star (if r = j then -u else 0) * (X r i * (t : ℂ) + X r j * (-u)) =
                star (-u) * (X j i * (t : ℂ) + X j j * (-u)) := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro r _ hr; simp [hr]
              · intro h; exact absurd (Finset.mem_univ j) h
            rw [h1, h2, star_neg]; ring
          have hji : X j i = star (X i j) := by
            have h := congr_fun (congr_fun hX.isHermitian.eq j) i
            simpa [Matrix.conjTranspose_apply] using h.symm
          have hsym : X i j * u + star u * X j i = 2 * (‖X i j‖ : ℂ) := by
            rw [hu_prod, hji]
            have h2 : star u * star (X i j) = (‖X i j‖ : ℂ) := by
              have h := congr_arg star hu_prod
              simpa [star_mul] using h
            rw [h2]; ring
          rw [hval, hsym, hu_norm, one_mul, ← Complex.ofReal_pow] at hv0
          have hre := (Complex.le_def.mp hv0).1
          simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
            Complex.re_ofNat, Complex.im_ofNat] at hre
          linarith
        -- Discriminant of quadratic ≥ 0 gives ‖X i j‖² ≤ (X i i).re * (X j j).re
        by_cases hxi : (X i i).re = 0
        · by_contra hgt
          push_neg at hgt
          rw [hxi, zero_mul] at hgt
          have hnorm_pos : 0 < ‖X i j‖ := norm_pos_iff.mpr h0
          have hq := hquad (((X j j).re + 1) / (2 * ‖X i j‖))
          rw [hxi, mul_zero, zero_sub] at hq
          have hne : 2 * ‖X i j‖ ≠ 0 := by positivity
          have : 2 * (((X j j).re + 1) / (2 * ‖X i j‖)) * ‖X i j‖ = (X j j).re + 1 := by field_simp
          linarith
        · have hxi_pos : 0 < (X i i).re := lt_of_le_of_ne (hdiag i).1 (Ne.symm hxi)
          have hq := hquad (‖X i j‖ / (X i i).re)
          have hne : (X i i).re ≠ 0 := ne_of_gt hxi_pos
          have hsimp : (‖X i j‖ / (X i i).re) ^ 2 * (X i i).re -
              2 * (‖X i j‖ / (X i i).re) * ‖X i j‖ + (X j j).re =
              ((X i i).re * (X j j).re - ‖X i j‖ ^ 2) / (X i i).re := by
            field_simp; ring
          rw [hsimp] at hq
          have := (div_nonneg_iff.mp hq).resolve_right (fun ⟨_, hle⟩ => not_lt_of_ge hle hxi_pos)
          linarith [this.1]
  have hle1 := hdiag_le i
  have hle2 := hdiag_le j
  have htr0 : 0 ≤ X.trace.re := trace_posSemidef_nonneg hX
  nlinarith [norm_nonneg (X i j), (hdiag i).1, (hdiag j).1]

end Proposition1

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
