import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridPosterior
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The normalized auxiliaries and received signal have the advertised covariance. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

private def normalizedHybridRows (ρ c g₁ g₂ q₁ q₂ : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  let s := (Real.sqrt (2 : ℝ))⁻¹
  let A := s * Real.sqrt (a ρ)
  let B := s * Real.sqrt (b ρ)
  !![A, B, (Real.sqrt q₁)⁻¹, 0, 0;
     A, -B, 0, (Real.sqrt q₂)⁻¹, 0;
     2 * c * A, 0, (c - g₁) / Real.sqrt q₁, (c - g₂) / Real.sqrt q₂, 1]

private theorem normalizedHybridRows_eq {ρ c g₁ g₂ q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₂ : 0 < q₂) :
    normalizedHybridRows ρ c g₁ g₂ q₁ q₂ =
      Matrix.diagonal ![(Real.sqrt q₁)⁻¹, (Real.sqrt q₂)⁻¹, 1] *
        hybridReceivedRows ρ q₁ q₂ g₁ g₂ ((c - g₁) / Real.sqrt q₁) ((c - g₂) / Real.sqrt q₂) := by
  let d₁ := (c - g₁) / Real.sqrt q₁
  let d₂ := (c - g₂) / Real.sqrt q₂
  change normalizedHybridRows ρ c g₁ g₂ q₁ q₂ =
    Matrix.diagonal ![(Real.sqrt q₁)⁻¹, (Real.sqrt q₂)⁻¹, 1] *
      (!![1, 0, 0; 0, 1, 0; d₁, d₂, 1] * hybridObservationRows ρ q₁ q₂ g₁ g₂)
  let s := (Real.sqrt (2 : ℝ))⁻¹
  have hDesign : hybridDesign q₁ q₂ g₁ g₂ =
      !![Real.sqrt q₁ * s, Real.sqrt q₁ * s; Real.sqrt q₂ * s, -Real.sqrt q₂ * s;
        (g₁ + g₂) * s, (g₁ - g₂) * s] := rfl
  have hq₁ := (Real.sqrt_pos.mpr h₁).ne'
  have hq₂ := (Real.sqrt_pos.mpr h₂).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedHybridRows, d₁, d₂, hybridObservationRows, hDesign, s, hybridModeRows,
      hybridNoiseRows, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;>
    field_simp [hq₁, hq₂] <;> ring

private theorem normalizedHybridRows_gram {ρ c g₁ g₂ q₁ q₂ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    let R := normalizedHybridRows ρ c g₁ g₂ q₁ q₂
    R * Rᵀ = normalizedObservationCov ρ c g₁ g₂ q₁ q₂ := by
  dsimp only
  have hA : 0 ≤ a ρ := by unfold a; positivity
  have hB : 0 ≤ b ρ := by unfold b; linarith
  have hs : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hAuxA : ((Real.sqrt 2)⁻¹ * Real.sqrt (a ρ)) ^ 2 = a ρ / 2 := by
    rw [mul_pow, hs, Real.sq_sqrt hA]
    ring
  have hAuxB : ((Real.sqrt 2)⁻¹ * Real.sqrt (b ρ)) ^ 2 = b ρ / 2 := by
    rw [mul_pow, hs, Real.sq_sqrt hB]
    ring
  have hCross :
      (Real.sqrt 2)⁻¹ * Real.sqrt (a ρ) * (2 * c * ((Real.sqrt 2)⁻¹ * Real.sqrt (a ρ))) =
        a ρ * c := by
    calc
      _ = 2 * c * ((Real.sqrt 2)⁻¹ * Real.sqrt (a ρ)) ^ 2 := by ring
      _ = _ := by rw [hAuxA]; ring
  have hCross' :
      2 * c * ((Real.sqrt 2)⁻¹ * Real.sqrt (a ρ)) * ((Real.sqrt 2)⁻¹ * Real.sqrt (a ρ)) =
        a ρ * c := by
    rw [mul_comm (2 * c * ((Real.sqrt 2)⁻¹ * Real.sqrt (a ρ)))]
    exact hCross
  have hNoise {q g : ℝ} (hq : 0 < q) :
      (Real.sqrt q)⁻¹ * ((c - g) / Real.sqrt q) = (c - g) / q := by
    calc
      _ = (c - g) / (Real.sqrt q) ^ 2 := by
        field_simp [(Real.sqrt_pos.mpr hq).ne'] <;> ring
      _ = _ := by rw [Real.sq_sqrt hq.le]
  have hNoise' {q g : ℝ} (hq : 0 < q) :
      ((c - g) / Real.sqrt q) * (Real.sqrt q)⁻¹ = (c - g) / q := by
    rw [mul_comm]
    exact hNoise hq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedHybridRows, normalizedObservationCov, receivedVariance, Matrix.mul_apply,
      Fin.sum_univ_succ, ← pow_two, mul_pow, div_pow, inv_pow, Real.sq_sqrt hq₁.le,
      Real.sq_sqrt hq₂.le, hAuxA, hAuxB, hCross, hCross', hNoise hq₁, hNoise hq₂,
      hNoise' hq₁, hNoise' hq₂] <;>
    simp only [a, b] <;> ring

theorem hybrid_normalized_observation_covariance {ρ c g₁ g₂ q₁ q₂ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (i j : Fin 3) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin 5))
    let O := hybridReceivedRows ρ q₁ q₂ g₁ g₂ ((c - g₁) / Real.sqrt q₁) ((c - g₂) / Real.sqrt q₂)
    let factors : Fin 3 → ℝ := ![(Real.sqrt q₁)⁻¹, (Real.sqrt q₂)⁻¹, 1]
    let observed := fun z k => factors k * gaussianReadouts O z k
    cov[fun z => observed z i, fun z => observed z j; μ] =
      normalizedObservationCov ρ c g₁ g₂ q₁ q₂ i j := by
  intro μ O factors observed
  have hReadouts : observed = gaussianReadouts (normalizedHybridRows ρ c g₁ g₂ q₁ q₂) := by
    funext z k
    rw [normalizedHybridRows_eq hq₁ hq₂, gaussianReadouts_eq_mulVec, ← mulVec_mulVec,
      mulVec_diagonal, ← gaussianReadouts_eq_mulVec]
  rw [hReadouts, gaussianReadouts_covariance, normalizedHybridRows_gram hρ hρ₁ hq₁ hq₂]

/-- Restoring the original units of the auxiliaries multiplies row and
column i of their normalized covariance by the same square-root factor. -/
theorem hybrid_received_gram {ρ c g₁ g₂ q₁ q₂ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    let O := hybridReceivedRows ρ q₁ q₂ g₁ g₂ ((c - g₁) / Real.sqrt q₁) ((c - g₂) / Real.sqrt q₂)
    let D := Matrix.diagonal ![Real.sqrt q₁, Real.sqrt q₂, 1]
    O * Oᵀ = D * normalizedObservationCov ρ c g₁ g₂ q₁ q₂ * D := by
  intro O D
  let M := Matrix.diagonal ![(Real.sqrt q₁)⁻¹, (Real.sqrt q₂)⁻¹, (1 : ℝ)]
  let R := normalizedHybridRows ρ c g₁ g₂ q₁ q₂
  have hNormal : R = M * O := normalizedHybridRows_eq hq₁ hq₂
  have hInv : D * M = 1 := by
    rw [show D = Matrix.diagonal ![Real.sqrt q₁, Real.sqrt q₂, 1] from rfl, show M =
      Matrix.diagonal ![(Real.sqrt q₁)⁻¹, (Real.sqrt q₂)⁻¹, 1] from rfl, Matrix.diagonal_mul_diagonal]
    have hFactors : (fun i : Fin 3 => ![Real.sqrt q₁, Real.sqrt q₂, 1] i *
        ![(Real.sqrt q₁)⁻¹, (Real.sqrt q₂)⁻¹, 1] i) = 1 := by
      funext i
      fin_cases i
      · change Real.sqrt q₁ * (Real.sqrt q₁)⁻¹ = 1
        exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hq₁).ne'
      · change Real.sqrt q₂ * (Real.sqrt q₂)⁻¹ = 1
        exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hq₂).ne'
      · change (1 : ℝ) * 1 = 1
        exact mul_one 1
    rw [hFactors] <;> exact Matrix.diagonal_one
  have hRead : O = D * R := by rw [hNormal, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
  have hDiag : Dᵀ = D := Matrix.diagonal_transpose _
  rw [hRead, Matrix.transpose_mul, hDiag, ← Matrix.mul_assoc,
    Matrix.mul_assoc D R, show R * Rᵀ = normalizedObservationCov ρ c g₁ g₂ q₁ q₂ from
      normalizedHybridRows_gram hρ hρ₁ hq₁ hq₂]

theorem hybrid_received_det {ρ c g₁ g₂ q₁ q₂ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    let O := hybridReceivedRows ρ q₁ q₂ g₁ g₂ ((c - g₁) / Real.sqrt q₁) ((c - g₂) / Real.sqrt q₂)
    (O * Oᵀ).det = q₁ * q₂ * (normalizedObservationCov ρ c g₁ g₂ q₁ q₂).det := by
  intro O
  rw [show O * Oᵀ = _ from hybrid_received_gram hρ hρ₁ hq₁ hq₂, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  change Real.sqrt q₁ * Real.sqrt q₂ * 1 * (normalizedObservationCov ρ c g₁ g₂ q₁ q₂).det *
    (Real.sqrt q₁ * Real.sqrt q₂ * 1) =
      q₁ * q₂ * (normalizedObservationCov ρ c g₁ g₂ q₁ q₂).det
  simp only [mul_one]
  rw [show Real.sqrt q₁ * Real.sqrt q₂ * (normalizedObservationCov ρ c g₁ g₂ q₁ q₂).det *
    (Real.sqrt q₁ * Real.sqrt q₂) =
    (Real.sqrt q₁) ^ 2 * (Real.sqrt q₂) ^ 2 * (normalizedObservationCov ρ c g₁ g₂ q₁ q₂).det by ring,
    Real.sq_sqrt hq₁.le, Real.sq_sqrt hq₂.le]

theorem hybrid_received_minors {ρ c g₁ g₂ q₁ q₂ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    let O := hybridReceivedRows ρ q₁ q₂ g₁ g₂ ((c - g₁) / Real.sqrt q₁) ((c - g₂) / Real.sqrt q₂)
    let K := normalizedObservationCov ρ c g₁ g₂ q₁ q₂
    (O * Oᵀ) 2 2 = receivedVariance ρ c g₁ g₂ q₁ q₂ ∧
      auxiliaryOutputMinor (O * Oᵀ) 0 = q₁ * auxiliaryOutputMinor K 0 ∧
      auxiliaryOutputMinor (O * Oᵀ) 1 = q₂ * auxiliaryOutputMinor K 1 := by
  intro O K
  have hGram : O * Oᵀ = Matrix.diagonal ![Real.sqrt q₁, Real.sqrt q₂, 1] * K *
      Matrix.diagonal ![Real.sqrt q₁, Real.sqrt q₂, 1] :=
    hybrid_received_gram hρ hρ₁ hq₁ hq₂
  let d : Fin 3 → ℝ := ![Real.sqrt q₁, Real.sqrt q₂, 1]
  have hEntry (i j : Fin 3) : (O * Oᵀ) i j = (d i * K i j) * d j := by
    rw [hGram, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hd₀ : d 0 = Real.sqrt q₁ := rfl
  have hd₁ : d 1 = Real.sqrt q₂ := rfl
  have hd₂ : d 2 = 1 := rfl
  have h₀ : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h₁ : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hEntry]
    change (1 * receivedVariance ρ c g₁ g₂ q₁ q₂) * 1 = _
    ring
  · simp only [auxiliaryOutputMinor, h₀, hEntry, hd₀, hd₂, mul_one, one_mul]
    conv_rhs => rw [← Real.sq_sqrt hq₁.le]
    ring
  · simp only [auxiliaryOutputMinor, h₁, hEntry, hd₁, hd₂, mul_one, one_mul]
    conv_rhs => rw [← Real.sq_sqrt hq₂.le]
    ring

/-- The actual covariance, in the original auxiliary units, meets the two
strict conditional-variance tests and the unit sum determinant. -/
theorem scheme_actual_covariance_tests {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) :
    let O := hybridReceivedRows ρ (q₁ ρ p) (q₂ ρ p) (g₁ ρ p) (g₂ ρ p) (d₁ ρ p) (d₂ ρ p)
    let G := O * Oᵀ
    0 < G 2 2 ∧ G.det = G 2 2 ∧
      (∀ i, 0 < auxiliaryOutputMinor G i) ∧
      G.det / auxiliaryOutputMinor G 1 < 1 ∧ G.det / auxiliaryOutputMinor G 0 < 1 := by
  intro O G
  let K := normalizedObservationCov ρ (c ρ p) (g₁ ρ p) (g₂ ρ p) (q₁ ρ p) (q₂ ρ p)
  let H := receivedVariance ρ (c ρ p) (g₁ ρ p) (g₂ ρ p) (q₁ ρ p) (q₂ ρ p)
  obtain ⟨hq₁, hq₂⟩ := quantizers_pos hρ hρ₁ hp hh
  have hMinors : G 2 2 = H ∧ auxiliaryOutputMinor G 0 = q₁ ρ p * auxiliaryOutputMinor K 0 ∧
      auxiliaryOutputMinor G 1 = q₂ ρ p * auxiliaryOutputMinor K 1 :=
    hybrid_received_minors hρ hρ₁ hq₁ hq₂
  have hDet : G.det = q₁ ρ p * q₂ ρ p * K.det := hybrid_received_det hρ hρ₁ hq₁ hq₂
  have hH : 0 < H := by
    rw [show H = u ρ p * tStar ρ p from scheme_received_variance hρ hρ₁ hp hh]
    have hu := (scheme_base_identities hρ hρ₁ hp hh.le).1
    have ht := (outer_value_high hρ hρ₁ hp hh.le).1
    positivity
  have hUnit : q₁ ρ p * q₂ ρ p * K.det / H = 1 := scheme_sum_condition_det_one hρ hρ₁ hp hh
  have hKDet : 0 < K.det := by
    have hDetH := (div_eq_iff hH.ne').mp hUnit
    rw [one_mul] at hDetH
    exact (mul_pos_iff_of_pos_left (mul_pos hq₁ hq₂)).mp (hDetH.symm ▸ hH)
  obtain ⟨-, -, -, -, -, hn₁, hn₂⟩ := scheme_strict_feasibility_signs hρ hρ₁ hp hh
  change 0 < q₁ ρ p ^ 3 * q₂ ρ p ^ 4 *
    (auxiliaryOutputMinor K 1 - q₁ ρ p * K.det) at hn₁
  change 0 < q₂ ρ p ^ 3 * q₁ ρ p ^ 4 *
    (auxiliaryOutputMinor K 0 - q₂ ρ p * K.det) at hn₂
  have hK₁ : 0 < auxiliaryOutputMinor K 1 :=
    (mul_pos hq₁ hKDet).trans (sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity)).mp hn₁))
  have hK₀ : 0 < auxiliaryOutputMinor K 0 :=
    (mul_pos hq₂ hKDet).trans (sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity)).mp hn₂))
  have hStrict : q₁ ρ p * (K.det / auxiliaryOutputMinor K 1) < 1 ∧
      q₂ ρ p * (K.det / auxiliaryOutputMinor K 0) < 1 :=
    scheme_individual_conditions_strict hρ hρ₁ hp hh
  refine ⟨hMinors.1.symm ▸ hH, ?_, ?_, ?_, ?_⟩
  · rw [hDet, hMinors.1]
    simpa only [one_mul] using (div_eq_iff hH.ne').mp hUnit
  · intro i
    fin_cases i
    · change 0 < auxiliaryOutputMinor G 0
      rw [hMinors.2.1]
      exact mul_pos hq₁ hK₀
    · change 0 < auxiliaryOutputMinor G 1
      rw [hMinors.2.2]
      exact mul_pos hq₂ hK₁
  · rw [hDet, hMinors.2.2]
    convert hStrict.1 using 1
    field_simp [hq₂.ne', hK₁.ne'] <;> ring
  · rw [hDet, hMinors.2.1]
    convert hStrict.2 using 1
    field_simp [hq₁.ne', hK₀.ne'] <;> ring

/-- The three independent unit noises form an invertible triangular block
of the readout matrix. In particular every principal covariance is positive. -/
theorem hybrid_received_covariance_posDef (ρ q₁ q₂ g₁ g₂ d₁ d₂ : ℝ) :
    let O := hybridReceivedRows ρ q₁ q₂ g₁ g₂ d₁ d₂
    (O * Oᵀ).PosDef := by
  intro O
  have hO : O = !![1, 0, 0; 0, 1, 0; d₁, d₂, 1] * hybridObservationRows ρ q₁ q₂ g₁ g₂ := rfl
  have hTwo (x : Fin 3 → ℝ) : (Oᵀ *ᵥ x) 2 = x 0 + d₁ * x 2 := by
    simp [hO, hybridObservationRows, hybridDesign, hybridModeRows, hybridNoiseRows,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hThree (x : Fin 3 → ℝ) : (Oᵀ *ᵥ x) 3 = x 1 + d₂ * x 2 := by
    simp [hO, hybridObservationRows, hybridDesign, hybridModeRows, hybridNoiseRows,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hFour (x : Fin 3 → ℝ) : (Oᵀ *ᵥ x) 4 = x 2 := by
    simp [hO, hybridObservationRows, hybridDesign, hybridModeRows, hybridNoiseRows,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hInj : Function.Injective (Oᵀ).mulVec := by
    intro x y hxy
    have hLast : x 2 = y 2 := by simpa only [hFour] using congrFun hxy 4
    have hFirst := congrFun hxy 2
    have hSecond := congrFun hxy 3
    simp only [hTwo, hThree, hLast] at hFirst hSecond
    funext i
    fin_cases i
    · change x 0 = y 0
      exact add_right_cancel hFirst
    · change x 1 = y 1
      exact add_right_cancel hSecond
    · exact hLast
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.PosDef.conjTranspose_mul_self Oᵀ hInj

theorem hybrid_received_gram_swap {ρ c g₁ g₂ q₁ q₂ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    let first := hybridReceivedRows ρ q₁ q₂ g₁ g₂ ((c - g₁) / Real.sqrt q₁) ((c - g₂) / Real.sqrt q₂)
    let swapped := hybridReceivedRows ρ q₂ q₁ g₂ g₁ ((c - g₂) / Real.sqrt q₂) ((c - g₁) / Real.sqrt q₁)
    let e := Equiv.swap (0 : Fin 3) 1
    swapped * swappedᵀ = (first * firstᵀ).submatrix e e := by
  intro first swapped e
  have hFirst := hybrid_received_gram (c := c) (g₁ := g₁) (g₂ := g₂) hρ hρ₁ hq₁ hq₂
  have hSecond := hybrid_received_gram (c := c) (g₁ := g₂) (g₂ := g₁) hρ hρ₁ hq₂ hq₁
  dsimp only at hFirst hSecond
  change _ = _ at hSecond
  rw [show swapped * swappedᵀ = _ from hSecond, show first * firstᵀ = _ from hFirst]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, e, Equiv.swap_apply_def,
      normalizedObservationCov, receivedVariance] <;> ring

theorem scheme_swapped_covariance_tests {ρ p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) :
    let O := hybridReceivedRows ρ (q₂ ρ p) (q₁ ρ p) (g₂ ρ p) (g₁ ρ p) (d₂ ρ p) (d₁ ρ p)
    let G := O * Oᵀ
    0 < G 2 2 ∧ G.det = G 2 2 ∧
      (∀ i, 0 < auxiliaryOutputMinor G i) ∧
      G.det / auxiliaryOutputMinor G 1 < 1 ∧ G.det / auxiliaryOutputMinor G 0 < 1 := by
  intro O G
  let first := hybridReceivedRows ρ (q₁ ρ p) (q₂ ρ p) (g₁ ρ p) (g₂ ρ p) (d₁ ρ p) (d₂ ρ p)
  let F := first * firstᵀ
  let e := Equiv.swap (0 : Fin 3) 1
  obtain ⟨hq₁, hq₂⟩ := quantizers_pos hρ hρ₁ hp hh
  have hEq : G = F.submatrix e e := hybrid_received_gram_swap hρ hρ₁ hq₁ hq₂
  have hDet : G.det = F.det := by rw [hEq, Matrix.det_submatrix_equiv_self]
  have hY : G 2 2 = F 2 2 := by rw [hEq]; rfl
  have hMinor0 : auxiliaryOutputMinor G 0 = auxiliaryOutputMinor F 1 := by rw [hEq]; rfl
  have hMinor1 : auxiliaryOutputMinor G 1 = auxiliaryOutputMinor F 0 := by rw [hEq]; rfl
  obtain ⟨hPos, hDetY, hMinor, hStrict1, hStrict0⟩ := scheme_actual_covariance_tests hρ hρ₁ hp hh
  rw [hY, hDet, hMinor0, hMinor1]
  refine ⟨hPos, hDetY, ?_, hStrict0, hStrict1⟩
  intro i
  fin_cases i
  · exact hMinor0.symm ▸ hMinor 1
  · exact hMinor1.symm ▸ hMinor 0

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
