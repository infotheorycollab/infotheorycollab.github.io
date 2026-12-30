import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiMomentLimit
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Simultaneous diagonalization and densities for `N(θ, (A + sH)⁻¹)` (Lemma 5)
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Frobenius norm over a general finite index type. -/
noncomputable def fsq (M : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

lemma fsq_nonneg (M : Matrix ι ι ℝ) : 0 ≤ fsq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma fsq_transpose (M : Matrix ι ι ℝ) : fsq Mᵀ = fsq M := by
  unfold fsq; rw [Finset.sum_comm]; rfl

lemma inv_le_two {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA2 : (A - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef) :
    ((2 : ℝ) • (1 : Matrix ι ι ℝ) - A⁻¹).PosSemidef := by
  have h1 : ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul (by norm_num)
  have h2 := inv_sub_inv_posSemidef h1 hA hA2
  rw [inv_smul_pos PosDef.one (by norm_num : (0:ℝ) < 1/2), inv_one] at h2
  norm_num at h2
  exact h2

/-- If `R Rᵀ ⪯ 2 I` then `‖Rᵀ M‖_F² ≤ 2 ‖M‖_F²`. -/
lemma fsq_mul_le {R P : Matrix ι ι ℝ} (hR : R * Rᵀ = P)
    (hP : ((2 : ℝ) • (1 : Matrix ι ι ℝ) - P).PosSemidef) (M : Matrix ι ι ℝ) :
    fsq (Rᵀ * M) ≤ 2 * fsq M := by
  have hcol : ∀ c : ι → ℝ, ∑ i, (Rᵀ *ᵥ c) i ^ 2 ≤ 2 * ∑ i, c i ^ 2 := by
    intro c
    have h1 : ∑ i, (Rᵀ *ᵥ c) i ^ 2 = c ⬝ᵥ P *ᵥ c := by
      rw [← hR, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      simp [dotProduct, sq]
    have h2 : 0 ≤ c ⬝ᵥ ((2 : ℝ) • (1 : Matrix ι ι ℝ) - P) *ᵥ c := by
      simpa using hP.dotProduct_mulVec_nonneg c
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul] at h2
    have h3 : c ⬝ᵥ c = ∑ i, c i ^ 2 := by simp [dotProduct, sq]
    rw [h1, ← h3]; simp only [smul_eq_mul] at h2; linarith
  unfold fsq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => M i j ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hcol fun i => M i j

/-- Simultaneous diagonalization of `A ⪰ ½ I` and a symmetric `H`. -/
theorem exists_simdiag {A H : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA2 : (A - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef) (hH : H.IsHermitian) :
    ∃ (R : Matrix ι ι ℝ) (k : ι → ℝ), R * Rᵀ = A⁻¹ ∧ IsUnit R.det ∧
      Rᵀ * H * R = diagonal k ∧ ∑ j, k j ^ 2 ≤ 4 * fsq H := by
  obtain ⟨R₀, hR₀, hu₀⟩ := exists_root hA.inv
  have hK : (R₀ᵀ * H * R₀).IsHermitian := by
    have := isHermitian_conjTranspose_mul_mul R₀ hH
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  let U : Matrix ι ι ℝ := (hK.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU1 : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hK.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hU2 : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hK.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hdiag : Uᵀ * (R₀ᵀ * H * R₀) * U = diagonal hK.eigenvalues := by
    have := hK.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, U] using this
  have hRR : (R₀ * U) * (R₀ * U)ᵀ = A⁻¹ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hR₀]
  have hd : (R₀ * U)ᵀ * H * (R₀ * U) = diagonal hK.eigenvalues := by
    rw [← hdiag, transpose_mul]; simp only [Matrix.mul_assoc]
  refine ⟨R₀ * U, hK.eigenvalues, hRR, ?_, hd, ?_⟩
  · rw [det_mul]
    refine hu₀.mul ?_
    have : U.det * U.det = 1 := by
      have := congrArg det hU1; rwa [det_mul, det_transpose, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  · have h1 : ∑ j, hK.eigenvalues j ^ 2 = fsq ((R₀ * U)ᵀ * (H * (R₀ * U))) := by
      rw [← Matrix.mul_assoc, hd, fsq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [diagonal_apply_ne _ hj.symm]
      · simp
    have h2 := inv_le_two hA hA2
    have h3 : fsq (H * (R₀ * U)) ≤ 2 * fsq H := by
      have := fsq_mul_le hRR h2 Hᵀ
      rwa [← transpose_mul, fsq_transpose, fsq_transpose] at this
    rw [h1]
    linarith [fsq_mul_le hRR h2 (H * (R₀ * U))]

section Density
variable {A H R : Matrix ι ι ℝ} {k : ι → ℝ} {s : ℝ}

/-- Normalized noise coordinate `R⁻¹ (x - θ)`. -/
noncomputable def zc (R : Matrix ι ι ℝ) (θ : ι → ℝ) (x : EuclideanSpace ℝ ι) : ι → ℝ :=
  R⁻¹ *ᵥ (x.ofLp - θ)

lemma measurable_zc (R : Matrix ι ι ℝ) (θ : ι → ℝ) : Measurable (zc R θ) := by
  have : Continuous (zc R θ) := by unfold zc; fun_prop
  exact this.measurable

/-- `(A + sH)⁻¹ = R_s R_sᵀ`, where `R_s = R diag((1+s k)^{-1/2})`. -/
lemma pert_inv (hA : A.PosDef) (hR : R * Rᵀ = A⁻¹) (hu : IsUnit R.det)
    (hd : Rᵀ * H * R = diagonal k) (hs : ∀ j, 0 < 1 + s * k j) :
    (R * diagonal fun j => (Real.sqrt (1 + s * k j))⁻¹) *
      (R * diagonal fun j => (Real.sqrt (1 + s * k j))⁻¹)ᵀ = (A + s • H)⁻¹ := by
  have hRi : R⁻¹ * R = 1 := nonsing_inv_mul R hu
  have hRi2 : R * R⁻¹ = 1 := mul_nonsing_inv R hu
  have hAA : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  -- `Rᵀ A R = 1`
  have hRAR : Rᵀ * A * R = 1 := by
    have h1 : R * (Rᵀ * A * R) = R * 1 := by
      calc R * (Rᵀ * A * R) = (R * Rᵀ) * A * R := by simp only [Matrix.mul_assoc]
        _ = R * 1 := by
          rw [hR, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mul,
            Matrix.mul_one]
    calc Rᵀ * A * R = R⁻¹ * (R * (Rᵀ * A * R)) := by rw [← Matrix.mul_assoc R⁻¹, hRi, Matrix.one_mul]
      _ = 1 := by rw [h1, Matrix.mul_one, hRi]
  have h2 : Rᵀ * (A + s • H) * R = diagonal fun j => 1 + s * k j := by
    rw [Matrix.mul_add, Matrix.add_mul, hRAR, Matrix.mul_smul, Matrix.smul_mul, hd]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  symm
  refine inv_eq_right_inv ?_
  rw [transpose_mul, diagonal_transpose]
  have h3 : (R * diagonal fun j => (Real.sqrt (1 + s * k j))⁻¹) *
      ((diagonal fun j => (Real.sqrt (1 + s * k j))⁻¹) * Rᵀ) =
      R * (diagonal fun j => (1 + s * k j)⁻¹) * Rᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
    congr 3; ext j
    rw [← mul_inv, Real.mul_self_sqrt (hs j).le]
  rw [h3]
  -- multiply on the left by `Rᵀ` and use invertibility
  have hRt : (Rᵀ)⁻¹ * Rᵀ = 1 := nonsing_inv_mul Rᵀ (by rwa [det_transpose])
  have h4 : Rᵀ * ((A + s • H) * (R * (diagonal fun j => (1 + s * k j)⁻¹) * Rᵀ)) = Rᵀ := by
    calc _ = (Rᵀ * (A + s • H) * R) * (diagonal fun j => (1 + s * k j)⁻¹) * Rᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Rᵀ := by
          rw [h2, diagonal_mul_diagonal]
          have : (fun j => (1 + s * k j) * (1 + s * k j)⁻¹) = fun _ => (1 : ℝ) := by
            funext j; exact mul_inv_cancel₀ (hs j).ne'
          rw [this, diagonal_one, Matrix.one_mul]
  calc _ = (Rᵀ)⁻¹ * (Rᵀ * ((A + s • H) * (R * (diagonal fun j => (1 + s * k j)⁻¹) * Rᵀ))) := by
        rw [← Matrix.mul_assoc (Rᵀ)⁻¹, hRt, Matrix.one_mul]
    _ = 1 := by rw [h4, hRt]

/-- Change of measure between `N(θ, A⁻¹)` and `N(θ, (A+sH)⁻¹)`. -/
theorem lintegral_pert (hA : A.PosDef) (hR : R * Rᵀ = A⁻¹) (hu : IsUnit R.det)
    (hd : Rᵀ * H * R = diagonal k) (hs : ∀ j, 0 < 1 + s * k j) (θ : ι → ℝ)
    {G : EuclideanSpace ℝ ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂(gN θ (A + s • H)⁻¹) =
      ∫⁻ x, ENNReal.ofReal (rat k s (zc R θ x)) * G x ∂(gN θ A⁻¹) := by
  have hΦ : Continuous fun z : ι → ℝ => (toLp 2 (R *ᵥ z + θ) : EuclideanSpace ℝ ι) := by fun_prop
  have hzc : ∀ z : ι → ℝ, zc R θ (toLp 2 (R *ᵥ z + θ)) = z := by
    intro z; simp [zc, mulVec_mulVec, nonsing_inv_mul R hu]
  have hm : Measurable fun x => ENNReal.ofReal (rat k s (zc R θ x)) * G x :=
    ((measurable_rat k s).comp (measurable_zc R θ)).ennreal_ofReal.mul hG
  rw [gN_eq_map R hR θ, lintegral_map hm hΦ.measurable]
  simp only [hzc]
  rw [← pert_inv hA hR hu hd hs, gN_eq_map _ rfl θ]
  have h1 : (fun z : ι → ℝ => (toLp 2 ((R * diagonal fun j => (Real.sqrt (1 + s * k j))⁻¹) *ᵥ z + θ) :
      EuclideanSpace ℝ ι)) = (fun z : ι → ℝ => (toLp 2 (R *ᵥ z + θ) : EuclideanSpace ℝ ι)) ∘
        fun z j => (Real.sqrt (1 + s * k j))⁻¹ * z j := by
    funext z
    simp only [Function.comp, ← mulVec_mulVec]
    congr 3
    ext j; simp [mulVec_diagonal]
  rw [h1, ← Measure.map_map hΦ.measurable (by fun_prop), stdPi_map_scale hs,
    lintegral_map hG hΦ.measurable]
  exact lintegral_withDensity_eq_lintegral_mul _
    (measurable_rat k s).ennreal_ofReal (hG.comp hΦ.measurable)

/-- Integrals of functions of the noise under `N(θ, A⁻¹)`. -/
lemma lintegral_noise (hR : R * Rᵀ = A⁻¹) (hu : IsUnit R.det) (θ : ι → ℝ) {F : (ι → ℝ) → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ x, F (zc R θ x) ∂(gN θ A⁻¹) = ∫⁻ z, F z ∂(stdPi ι) := by
  have hΦ : Continuous fun z : ι → ℝ => (toLp 2 (R *ᵥ z + θ) : EuclideanSpace ℝ ι) := by fun_prop
  have hm : Measurable fun x => F (zc R θ x) := hF.comp (measurable_zc R θ)
  rw [gN_eq_map R hR θ, lintegral_map hm hΦ.measurable]
  refine lintegral_congr fun z => ?_
  simp [zc, mulVec_mulVec, nonsing_inv_mul R hu]

lemma pert_posDef (hA : A.PosDef) (hR : R * Rᵀ = A⁻¹) (hu : IsUnit R.det)
    (hd : Rᵀ * H * R = diagonal k) (hs : ∀ j, 0 < 1 + s * k j) : (A + s • H).PosDef := by
  have h := pert_inv hA hR hu hd hs
  set B := R * diagonal fun j => (Real.sqrt (1 + s * k j))⁻¹
  have hB : IsUnit B.det := by
    simp only [B]
    rw [det_mul, det_diagonal]
    refine hu.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => ?_))
    exact inv_ne_zero (Real.sqrt_pos.mpr (hs j)).ne'
  have h1 : (B * Bᵀ).PosDef := by
    have := (PosDef.one : (1 : Matrix ι ι ℝ).PosDef).mul_mul_conjTranspose_same (B := B)
      (vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det B).mpr hB))
    rwa [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] at this
  rw [h] at h1
  have h2 := h1.inv
  have h3 : ((A + s • H)⁻¹)⁻¹ = A + s • H := by
    refine nonsing_inv_nonsing_inv _ ?_
    have := h1.det_pos
    rw [det_nonsing_inv] at this
    by_contra hno
    rw [Ring.inverse_non_unit _ hno] at this
    exact lt_irrefl _ this
  rwa [h3] at h2

end Density

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
