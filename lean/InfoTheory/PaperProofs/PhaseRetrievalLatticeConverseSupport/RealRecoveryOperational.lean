import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRecoveryProbability
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.DyadicAmplitude
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Deterministic recovery guarantees for the real dyadic lattice estimator. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Module Submodule Set Matrix
open scoped RealInnerProductSpace ENNReal Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Matrix of the real sensing operator in the coordinate basis. -/
def realSensingMatrix {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j => a i j

theorem realSensingMatrix_toEuclideanLin {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) :
    (realSensingMatrix a).toEuclideanLin = (realSensingMap a).toLinearMap := by
  ext x i
  change ∑ j, a i j * x j = ⟪a i, x⟫
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- A uniform lower norm bound gives an invertible column Gram matrix. -/
theorem real_column_gram_det_isUnit_of_lower_norm {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    {c : ℝ} (hc : 0 < c) (hl : ∀ x, c * ‖x‖ ≤ ‖A.toEuclideanLin x‖) :
    IsUnit (Aᵀ * A).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (Aᵀ * A).mulVecLin
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]
  rw [LinearMap.ker_eq_bot]
  intro v w h
  have h0 : A.toEuclideanLin (WithLp.toLp 2 (v - w)) = 0 := by
    change WithLp.toLp 2 (A *ᵥ (v - w)) = 0
    rw [Matrix.mulVec_sub]
    change A *ᵥ v = A *ᵥ w at h
    simp [h]
  have H := hl (WithLp.toLp 2 (v - w))
  rw [h0, norm_zero] at H
  have hnorm : ‖WithLp.toLp 2 (v - w)‖ = 0 :=
    le_antisymm (by nlinarith only [H, hc]) (norm_nonneg _)
  have hvw : WithLp.toLp 2 (v - w) = 0 := norm_eq_zero.mp hnorm
  exact sub_eq_zero.mp (WithLp.toLp_injective 2 (by simpa using hvw))

/-- The exact Gram-inverse formula agrees with the orthogonal residual used in the probability bound. -/
theorem realNullProjector_toEuclideanLin_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit (Aᵀ * A).det) (y : EuclideanSpace ℝ (Fin m)) :
    (realNullProjector A).toEuclideanLin y = A.toEuclideanLin.rangeᗮ.starProjection y := by
  let P := realNullProjector A
  have hAP : Aᵀ * P = 0 := by
    simpa only [Matrix.transpose_mul, realNullProjector_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose (realNullProjector_mul A hA)
  have hp : P.toEuclideanLin y ∈ A.toEuclideanLin.rangeᗮ := by
    rw [LinearMap.orthogonal_range, LinearMap.mem_ker,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change WithLp.toLp 2 (Aᵀ *ᵥ (P *ᵥ y.ofLp)) = 0
    rw [Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec]
    rfl
  have hy : y - P.toEuclideanLin y ∈ A.toEuclideanLin.range := by
    refine ⟨WithLp.toLp 2 (realPinv A *ᵥ y.ofLp), ?_⟩
    change WithLp.toLp 2 (A *ᵥ (realPinv A *ᵥ y.ofLp)) = y - WithLp.toLp 2 (P *ᵥ y.ofLp)
    rw [Matrix.mulVec_mulVec, ← realColProjector_eq_mul_pinv]
    change WithLp.toLp 2 (realColProjector A *ᵥ y.ofLp) =
      WithLp.toLp 2 (y.ofLp - P *ᵥ y.ofLp)
    congr 1
    have hI := realNullProjector_add_colProjector A
    change P + realColProjector A = 1 at hI
    have hIapp := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M *ᵥ y.ofLp) hI
    simp only [Matrix.add_mulVec, Matrix.one_mulVec] at hIapp
    calc
      _ = (P *ᵥ y.ofLp + realColProjector A *ᵥ y.ofLp) - P *ᵥ y.ofLp :=
        (add_sub_cancel_left _ _).symm
      _ = _ := congrArg (fun q => q - P *ᵥ y.ofLp) hIapp
  exact (Submodule.eq_starProjection_of_mem_orthogonal hp (Submodule.le_orthogonal_orthogonal _ hy)).symm

private theorem sqrt_realEnergy_eq_norm {d : ℕ} (v : Fin d → ℝ) :
    Real.sqrt (realEnergy v) = ‖WithLp.toLp 2 v‖ := by
  rw [← norm_toLp_sq_eq_realEnergy, Real.sqrt_sq (norm_nonneg _)]

private theorem sqrt_realEnergy_le_of_bound {d : ℕ} (v : Fin d → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) :
    Real.sqrt (realEnergy v) ≤ Real.sqrt d * C := by
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  unfold realEnergy
  calc
    _ ≤ ∑ _ : Fin d, C ^ 2 := Finset.sum_le_sum fun i _ => (sq_le_sq₀ (abs_nonneg _) hC).2 (hv i)
      |>.trans_eq' (sq_abs _)
    _ = _ := by simp [nsmul_eq_mul]

private theorem real_sensing_lower_bound_from_units {m d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin d)) {c : ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → c ≤ ‖realSensingMap a v‖) :
    ∀ v, c * ‖v‖ ≤ ‖realSensingMap a v‖ := by
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnorm : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have H := h _ hnorm
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)] at H
    apply (le_div_iff₀ hp).mp
    simpa [div_eq_mul_inv, mul_comm] using H

/-- Coordinate signs used by the real algorithm on nonzero integer entries. -/
def realIntegerSigns {m : ℕ} (u : Fin m → ℤ) (i : Fin m) : ℤ :=
  if u i < 0 then -1 else 1

private theorem realIntegerSigns_mul_measurement_sign {m : ℕ} (z : EuclideanSpace ℝ (Fin m))
    (c : ℤ) (hc : c ≠ 0) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ i, (realIntegerSigns (c • realMeasurementSigns z) i : ℝ) = τ * (realMeasurementSigns z i : ℝ) := by
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · refine ⟨-1, Or.inr rfl, fun i => ?_⟩
    rcases realMeasurementSigns_eq z i with hi | hi
    · simp [realIntegerSigns, Pi.smul_apply, hi, hc']
    · simp [realIntegerSigns, Pi.smul_apply, hi, not_lt_of_ge hc'.le]
  · refine ⟨1, Or.inl rfl, fun i => ?_⟩
    rcases realMeasurementSigns_eq z i with hi | hi
    · simp [realIntegerSigns, Pi.smul_apply, hi, hc'.le]
    · simp [realIntegerSigns, Pi.smul_apply, hi, not_le_of_gt hc']

set_option maxHeartbeats 2200000 in
/-- Pointwise sign and reconstruction bounds for a solver output on the real recovery good event. -/
theorem real_recovery_solver_output_correct {m d : ℕ} (hm : 4 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (Ahat : Matrix (Fin m) (Fin d) ℝ) (Dhat : Fin m → ℝ) (u : Fin m → ℤ)
    {δ N F σ : ℝ} (hδ : 0 ≤ δ) (hN : 1 ≤ N) (hF : 1 ≤ F)
    (hprec : δ ≤ (N * (m : ℝ)^30)⁻¹) (hσ : |σ - Real.sqrt d| ≤ δ)
    (hA : ∀ i j, |Ahat i j - a i j| ≤ δ)
    (hx : ‖x‖ ≤ 2 * Real.sqrt d)
    (ha : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      ((m : ℝ)^3)⁻¹ ≤ ‖realSensingMap a v‖)
    (hu : u ≠ 0) :
    let z := (Real.sqrt d)⁻¹ • realSensingMap a x
    let s := realMeasurementSigns z
    let V := (realSensingMap a).toLinearMap.range
    let T := 2 * F * Real.sqrt m
    let Ptilde := realNullProjector Ahat
    let Dtilde := diagonal Dhat
    let xhat := WithLp.toLp 2 (σ • (realPinv Ahat *ᵥ
      fun i => (realIntegerSigns u i : ℝ) * Dhat i))
    (∀ i, |z i| ≤ m) →
    (∀ i, abs (Dhat i - |z i|) ≤ 2 * (m : ℝ)^2 * δ) →
    (∀ w : Fin m → ℤ, ‖WithLp.toLp 2 (fun i => (w i : ℝ))‖ ≤ T →
      ‖Vᗮ.starProjection (WithLp.toLp 2 (fun i => |z i| * (w i : ℝ)))‖ ≤ 2 * T / N →
      ∃ c : ℤ, w = c • s) →
    Real.sqrt (realLatticeEnergy Ptilde Dtilde N (fun i => (u i : ℝ))) ≤
      F * Real.sqrt (realLatticeEnergy Ptilde Dtilde N (fun i => (s i : ℝ))) →
    IsUnit (Ahatᵀ * Ahat).det ∧ (∀ i, u i ≠ 0) ∧
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (∀ i, (realIntegerSigns u i : ℝ) = τ * (s i : ℝ)) ∧
      ‖xhat - τ • x‖ ≤ 10 * (m : ℝ)^6 * δ ∧ ‖xhat‖ ≤ 3 * Real.sqrt d := by
  classical
  intro z s V T Ptilde Dtilde xhat hz hD hNoSpurious hApprox
  let A := realSensingMatrix a
  let D : Matrix (Fin m) (Fin m) ℝ := diagonal (fun i => |z i|)
  let P := realNullProjector A
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdPos : (0 : ℝ) < d := by positivity
  have hNpos : 0 < N := by linarith
  have hδ' : δ ≤ ((m : ℝ)^30)⁻¹ := by
    refine hprec.trans ?_
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    simpa using mul_le_mul_of_nonneg_right hN (pow_nonneg (by positivity : (0 : ℝ) ≤ m) 30)
  have hLower := real_sensing_lower_bound_from_units a ha
  have hAσ : ∀ v : Fin d → ℝ, ((m : ℝ)^3)⁻¹ * Real.sqrt (realEnergy v) ≤
      Real.sqrt (realEnergy (A *ᵥ v)) := by
    intro v
    simp only [sqrt_realEnergy_eq_norm]
    change _ ≤ ‖A.toEuclideanLin (WithLp.toLp 2 v)‖
    rw [realSensingMatrix_toEuclideanLin]
    exact hLower _
  have hGram : IsUnit (Aᵀ * A).det :=
    real_column_gram_det_isUnit_of_lower_norm A (c := ((m : ℝ)^3)⁻¹) (by positivity) (by
      intro v
      rw [realSensingMatrix_toEuclideanLin]
      exact hLower v)
  have hGramTilde : IsUnit (Ahatᵀ * Ahat).det := by
    apply real_column_gram_det_isUnit_of_lower_norm _ (by
      positivity : 0 < ((2 : ℝ)⁻¹ * ((m : ℝ)^3)⁻¹))
    intro v
    have H := perturbed_sigma_min_ge hm hdm A Ahat hδ hδ' hA hAσ v.ofLp
    change _ ≤ ‖WithLp.toLp 2 (Ahat *ᵥ v.ofLp)‖
    simpa only [sqrt_realEnergy_eq_norm, WithLp.toLp_ofLp] using H
  have hDnorm : ‖D‖ ≤ (m : ℝ) := by
    rw [show D = diagonal (fun i => |z i|) by rfl, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    simpa only [Real.norm_eq_abs, abs_abs] using hz
  have hDnormDiff : ‖Dtilde - D‖ ≤ 2 * (m : ℝ)^2 * δ := by
    change ‖diagonal Dhat - diagonal (fun i => |z i|)‖ ≤ _
    rw [diagonal_sub, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hD)
  have hPD := perturbed_PD_opNorm_le hm hdm A Ahat D Dtilde hGram hGramTilde
    hδ hNpos hprec hA hAσ hDnorm hDnormDiff hN
  have hProj (v : Fin m → ℝ) :
      WithLp.toLp 2 (P *ᵥ v) = Vᗮ.starProjection (WithLp.toLp 2 v) := by
    have H := realNullProjector_toEuclideanLin_apply A hGram (WithLp.toLp 2 v)
    rw [realSensingMatrix_toEuclideanLin] at H
    exact H
  have hzV : z ∈ V := Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  have hDz : D *ᵥ (fun i => (s i : ℝ)) = z.ofLp := by
    ext i
    simp only [D, Matrix.mulVec_diagonal]
    change |z i| * (s i : ℝ) = z i
    rw [← sign_mul_measurement z i]
    rcases realMeasurementSigns_eq z i with he | he <;> simp [s, he]
  have hNull : P *ᵥ (D *ᵥ fun i => (s i : ℝ)) = 0 := by
    apply WithLp.toLp_injective 2
    rw [hDz, hProj, WithLp.toLp_ofLp, Submodule.starProjection_orthogonal_apply_eq_zero hzV]
    rfl
  have hExclude (w : Fin m → ℤ) (hwT : Real.sqrt (realEnergy (fun i => (w i : ℝ))) ≤ T)
      (hwP : Real.sqrt (realEnergy (P *ᵥ (D *ᵥ fun i => (w i : ℝ)))) ≤ 2 * T / N) :
      ∃ c : ℤ, w = c • s := by
    simp only [sqrt_realEnergy_eq_norm, hProj] at hwT hwP
    have hDiag : (D *ᵥ (fun i => (w i : ℝ))) = fun i => |z i| * (w i : ℝ) :=
      funext fun i => Matrix.mulVec_diagonal _ _ i
    rw [hDiag] at hwP
    exact hNoSpurious w hwT hwP
  obtain ⟨c, hc, huc, _⟩ := real_perturbed_approx_svp_recovers_signs (by omega)
    P D Ptilde Dtilde s (realMeasurementSigns_eq z) hNull hNpos hF
    (hPD.1.trans hPD.2) u hu hApprox hExclude
  obtain ⟨τ, hτ, hSigns⟩ := realIntegerSigns_mul_measurement_sign z c hc
  rw [← huc] at hSigns
  refine ⟨hGramTilde, fun i => ?_, τ, hτ, hSigns, ?_⟩
  · rw [huc]
    change c * s i ≠ 0
    rcases realMeasurementSigns_eq z i with he | he <;> simp [s, he, hc]
  let zhat (i : Fin m) := (s i : ℝ) * Dhat i
  let xbase := WithLp.toLp 2 (σ • (realPinv Ahat *ᵥ zhat))
  have hAx : A *ᵥ x.ofLp = Real.sqrt d • z.ofLp := by
    apply WithLp.toLp_injective 2
    change A.toEuclideanLin x = Real.sqrt d • z
    rw [realSensingMatrix_toEuclideanLin]
    change realSensingMap a x = Real.sqrt d • ((Real.sqrt d)⁻¹ • realSensingMap a x)
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hdPos).ne', one_smul]
  have hSignAbs (i : Fin m) : |(s i : ℝ)| = 1 := by
    rcases realMeasurementSigns_eq z i with he | he <;> simp [s, he]
  have hzDiff (i : Fin m) : |zhat i - z.ofLp i| ≤ 2 * (m : ℝ)^2 * δ := by
    have hzRel : (s i : ℝ) * |z i| = z i := by
      rw [mul_comm]
      simpa only [D, Matrix.mulVec_diagonal] using congrFun hDz i
    change |(s i : ℝ) * Dhat i - z i| ≤ _
    rw [← hzRel, ← mul_sub, abs_mul, hSignAbs, one_mul]
    exact hD i
  have hmp (j : ℕ) : Real.sqrt m * (m : ℝ)^j = (m : ℝ) ^ ((j : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by positivity), add_comm]
  have hzNorm : Real.sqrt (realEnergy z.ofLp) ≤ (m : ℝ) ^ (3 / 2 : ℝ) := by
    simpa only [pow_one, Nat.cast_one, show (1 : ℝ) + 1/2 = 3/2 by norm_num] using
      (sqrt_realEnergy_le_of_bound z.ofLp (by positivity) hz).trans_eq (by
        simpa only [pow_one, Nat.cast_one, show (1 : ℝ) + 1/2 = 3/2 by norm_num] using hmp 1)
  have hzDiffNorm : Real.sqrt (realEnergy (zhat - z.ofLp)) ≤ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * δ := by
    refine (sqrt_realEnergy_le_of_bound (zhat - z.ofLp) (by positivity) hzDiff).trans_eq ?_
    calc
      _ = 2 * (Real.sqrt m * (m : ℝ)^2) * δ := by ring
      _ = _ := by rw [hmp 2]; norm_num
  have hBase : ‖xbase - x‖ ≤ 10 * (m : ℝ)^6 * δ := by
    have H := perturbed_least_squares_error hm hdm A Ahat x.ofLp z.ofLp zhat hGramTilde
      hδ hδ' hA hAσ (by simpa only [sqrt_realEnergy_eq_norm, WithLp.toLp_ofLp] using hx)
      hAx hzNorm hzDiffNorm hσ
    simpa only [sqrt_realEnergy_eq_norm, WithLp.toLp_sub, WithLp.toLp_ofLp, xbase] using H
  have hxhat : xhat = τ • xbase := by
    dsimp only [xhat,xbase]
    rw [← WithLp.toLp_smul]
    congr 1
    change σ • (realPinv Ahat *ᵥ fun i => (realIntegerSigns u i : ℝ) * Dhat i) =
      τ • (σ • (realPinv Ahat *ᵥ zhat))
    have hvec : (fun i => (realIntegerSigns u i : ℝ) * Dhat i) = τ • zhat := by
      funext i
      simp only [hSigns, Pi.smul_apply, smul_eq_mul, zhat, mul_assoc]
      rfl
    rw [hvec, Matrix.mulVec_smul, smul_comm σ τ]
  have hτnorm : ‖τ‖ = 1 := by rcases hτ with h | h <;> simp [h]
  have hErr : ‖xhat - τ • x‖ ≤ 10 * (m : ℝ)^6 * δ := by
    rw [hxhat, ← smul_sub, norm_smul, hτnorm, one_mul]
    exact hBase
  refine ⟨hErr, ?_⟩
  have hsmall : 10 * (m : ℝ)^6 * δ ≤ Real.sqrt d := by
    have hpow : 10 ≤ (m : ℝ)^24 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hmR 24
      exact (by norm_num : (10 : ℝ) ≤ 4^24).trans h
    have hscale : 10 * (m : ℝ)^6 ≤ (m : ℝ)^30 := by
      simpa only [← pow_add] using mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (m : ℝ)^6)
    have H := mul_le_mul hscale hδ' hδ (by positivity)
    rw [mul_inv_cancel₀ (by positivity : (m : ℝ)^30 ≠ 0)] at H
    exact H.trans (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdR)
  calc
    _ ≤ ‖xhat - τ • x‖ + ‖τ • x‖ := by simpa using norm_add_le (xhat - τ • x) (τ • x)
    _ ≤ _ := by rw [norm_smul, hτnorm, one_mul]; linarith [hErr.trans hsmall]


set_option maxHeartbeats 1500000 in
/-- The rounded inputs pass the guards and give the stated sign and error guarantee on the good event. -/
theorem real_recovery_dyadic_solver_output_correct {m d B : ℕ} (hm : 4 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (Ahat : Matrix (Fin m) (Fin d) ℝ) (yhat : Fin m → ℝ) (u : Fin m → ℤ)
    {N F : ℝ} (hN : 1 ≤ N) (hF : 1 ≤ F)
    (hprec : ((2 : ℝ)^B)⁻¹ ≤ (N * (m : ℝ)^30)⁻¹)
    (hx : ‖x‖ ≤ 2 * Real.sqrt d)
    (ha : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      ((m : ℝ)^3)⁻¹ ≤ ‖realSensingMap a v‖) (haEntry : ∀ i j, |a i j| ≤ m)
    (hu : u ≠ 0) :
    let δ := ((2 : ℝ)^B)⁻¹
    let z := (Real.sqrt d)⁻¹ • realSensingMap a x
    let y (i : Fin m) := (d : ℝ) * (z i)^2
    let s := realMeasurementSigns z
    let V := (realSensingMap a).toLinearMap.range
    let T := 2 * F * Real.sqrt m
    let Dhat (i : Fin m) := dyadicAmplitude B d (yhat i)
    let σ := dyadicAmplitude B 1 d
    let Ptilde := realNullProjector Ahat
    let Dtilde := diagonal Dhat
    let xhat := WithLp.toLp 2 (σ • (realPinv Ahat *ᵥ
      fun i => (realIntegerSigns u i : ℝ) * Dhat i))
    (∀ i j, |Ahat i j - a i j| ≤ δ) →
    (∀ i, |yhat i - y i| ≤ δ) →
    (∀ i, ((m : ℝ)^2)⁻¹ ≤ |z i| ∧ |z i| ≤ m) →
    (∀ w : Fin m → ℤ, ‖WithLp.toLp 2 (fun i => (w i : ℝ))‖ ≤ T →
      ‖Vᗮ.starProjection (WithLp.toLp 2 (fun i => |z i| * (w i : ℝ)))‖ ≤ 2 * T / N →
      ∃ c : ℤ, w = c • s) →
    Real.sqrt (realLatticeEnergy Ptilde Dtilde N (fun i => (u i : ℝ))) ≤
      F * Real.sqrt (realLatticeEnergy Ptilde Dtilde N (fun i => (s i : ℝ))) →
    (∀ i j, |Ahat i j| ≤ (m : ℝ)^2) ∧ (∀ i, |yhat i| ≤ (m : ℝ)^5) ∧
    IsUnit (Ahatᵀ * Ahat).det ∧ (∀ i, u i ≠ 0) ∧
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (∀ i, (realIntegerSigns u i : ℝ) = τ * (s i : ℝ)) ∧
      ‖xhat - τ • x‖ ≤ 10 * (m : ℝ)^6 * δ ∧ ‖xhat‖ ≤ 3 * Real.sqrt d := by
  intro δ z y s V T Dhat σ Ptilde Dtilde xhat hAinput hyinput hz hB hApprox
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by norm_num)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hDerror (i : Fin m) : abs (Dhat i - |z i|) ≤ 2 * (m : ℝ)^2 * δ := by
    have he : Real.sqrt (y i / d) = |z i| := by
      dsimp only [y]
      rw [mul_comm (d : ℝ), mul_div_cancel_right₀ _ (by positivity : (d : ℝ) ≠ 0), Real.sqrt_sq_eq_abs]
    have h := dyadicAmplitude_error (m := m) (B := B) (by omega) hd
      (show 0 ≤ y i by dsimp [y]; positivity) (by rw [he]; exact (hz i).1) (hyinput i)
    simpa only [he] using h
  have hσ : |σ - Real.sqrt d| ≤ δ := by
    obtain ⟨h₁, h₂⟩ := dyadicAmplitude_rounding B 1 (d : ℝ)
    have hdR0 : (0 : ℝ) ≤ d := by positivity
    simp only [Nat.cast_one, div_one, max_eq_left hdR0] at h₁ h₂
    change 0 ≤ Real.sqrt d - σ at h₁
    change Real.sqrt d - σ < δ at h₂
    rw [abs_sub_comm, abs_of_nonneg h₁]
    exact h₂.le
  have hoverA (i : Fin m) (j : Fin d) : |Ahat i j| ≤ (m : ℝ)^2 := by
    calc
      _ ≤ |Ahat i j - a i j| + |a i j| := by
        simpa only [sub_add_cancel] using abs_add_le (Ahat i j - a i j) (a i j)
      _ ≤ δ + m := add_le_add (hAinput i j) (haEntry i j)
      _ ≤ _ := by nlinarith only [hmR, hδ1, sq_nonneg ((m : ℝ) - 2)]
  have hoverY (i : Fin m) : |yhat i| ≤ (m : ℝ)^5 := by
    have hYpos : 0 ≤ y i := by dsimp [y]; positivity
    have hY : y i ≤ (m : ℝ)^3 := by
      have hdR' : (d : ℝ) ≤ m := by exact_mod_cast hdm
      have hzR := (sq_le_sq₀ (abs_nonneg (z i)) (by positivity : (0 : ℝ) ≤ m)).mpr (hz i).2
      rw [sq_abs] at hzR
      exact (mul_le_mul hdR' hzR (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hpow : (m : ℝ)^3 + 1 ≤ (m : ℝ)^5 := by
      have h2 : (2 : ℝ) ≤ (m : ℝ)^2 := (by norm_num : (2 : ℝ) ≤ 4^2).trans
        (pow_le_pow_left₀ (by norm_num) hmR 2)
      have h3 : (1 : ℝ) ≤ (m : ℝ)^3 := one_le_pow₀ (by linarith)
      have H := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (m : ℝ)^3)
      rw [← pow_add] at H
      norm_num only [Nat.reduceAdd] at H
      nlinarith only [H, h3]
    calc
      _ ≤ |yhat i - y i| + |y i| := by simpa only [sub_add_cancel] using abs_add_le (yhat i - y i) (y i)
      _ ≤ 1 + (m : ℝ)^3 := add_le_add ((hyinput i).trans hδ1) (by simpa only [abs_of_nonneg hYpos] using hY)
      _ ≤ _ := by simpa only [add_comm] using hpow
  exact ⟨hoverA, hoverY, real_recovery_solver_output_correct hm hd hdm a x Ahat Dhat u hδ hN hF
    hprec hσ hAinput hx ha hu (fun i => (hz i).2) hDerror hB hApprox⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
