import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.ChannelComparison
import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.LoewnerMargin
import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.PowerCovariance
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Theorem 1(a): minimal two-mode Stinespring dilations (including the direct
additive-noise dilation), passive-symplectic intertwining, single-mode scalar
identities, multimode Loewner margin (eq. 11), and strict displacement-exponent
dominance D_E(s) > D_B(s) across all three canonical channels. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open Matrix

noncomputable section

/-! ### 1. Direct minimal two-mode Stinespring dilation for additive noise N_σ -/

/-- Position symplectic block M_q of the direct two-mode dilation of N_σ (eq. 5). -/
def addNoiseMq (σ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, σ, σ;
     -σ, 1 - σ ^ 2 / 2, -(σ ^ 2 / 2);
     σ, σ ^ 2 / 2, 1 + σ ^ 2 / 2]

/-- Momentum symplectic block M_p = M_q^{-T} of the direct two-mode dilation of N_σ (eq. 5). -/
def addNoiseMp (σ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, σ, -σ;
     -σ, 1 - σ ^ 2 / 2, σ ^ 2 / 2;
     -σ, -(σ ^ 2 / 2), 1 + σ ^ 2 / 2]

theorem addNoise_Mq_mul_Mp_transpose (σ : ℝ) :
    addNoiseMq σ * (addNoiseMp σ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [addNoiseMq, addNoiseMp, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem addNoise_Mq_det (σ : ℝ) : (addNoiseMq σ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [addNoiseMq]
  ring

theorem addNoise_channel_covariance (σ v : ℝ) :
    (addNoiseMq σ * Matrix.diagonal ![v, 1, 1] * (addNoiseMq σ)ᵀ) 0 0 = v + 2 * σ ^ 2 ∧
    (addNoiseMp σ * Matrix.diagonal ![1 / v, 1, 1] * (addNoiseMp σ)ᵀ) 0 0 = 1 / v + 2 * σ ^ 2 := by
  constructor <;> (
    simp [addNoiseMq, addNoiseMp, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.diagonal_apply, Fin.sum_univ_three]
    ring)

/-! ### 2. Single-mode environment covariance blocks X(v), P(v) for all three channels -/

/-- Attenuator environment position covariance block X(v) (eq. 6). -/
def attX (η ν v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - η) * v + η * ν, Real.sqrt η * Real.sqrt (ν ^ 2 - 1);
     Real.sqrt η * Real.sqrt (ν ^ 2 - 1), ν]

/-- Attenuator environment momentum covariance block P(v) (eq. 6). -/
def attP (η ν v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - η) / v + η * ν, -(Real.sqrt η * Real.sqrt (ν ^ 2 - 1));
     -(Real.sqrt η * Real.sqrt (ν ^ 2 - 1)), ν]

/-- Amplifier environment position covariance block X(v) (eq. 7). -/
def ampX (G ν v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(G - 1) * v + G * ν, Real.sqrt G * Real.sqrt (ν ^ 2 - 1);
     Real.sqrt G * Real.sqrt (ν ^ 2 - 1), ν]

/-- Amplifier environment momentum covariance block P(v) (eq. 7). -/
def ampP (G ν v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(G - 1) / v + G * ν, -(Real.sqrt G * Real.sqrt (ν ^ 2 - 1));
     -(Real.sqrt G * Real.sqrt (ν ^ 2 - 1)), ν]

/-- Additive-noise environment position covariance block X(v) (eq. 8). -/
def addX (σ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let M : Matrix (Fin 2) (Fin 3) ℝ :=
    !![-σ, 1 - σ ^ 2 / 2, -(σ ^ 2 / 2);
       σ, σ ^ 2 / 2, 1 + σ ^ 2 / 2]
  M * Matrix.diagonal ![v, 1, 1] * Mᵀ

/-- Additive-noise environment momentum covariance block P(v) (eq. 8). -/
def addP (σ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let M : Matrix (Fin 2) (Fin 3) ℝ :=
    !![-σ, 1 - σ ^ 2 / 2, σ ^ 2 / 2;
       -σ, -(σ ^ 2 / 2), 1 + σ ^ 2 / 2]
  M * Matrix.diagonal ![1 / v, 1, 1] * Mᵀ

/-- Orthogonal rotation U = (1/√2) [[-1, 1], [1, 1]] simplifying N_σ (eq. 14). -/
def rotU : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![-1, 1; 1, 1]

theorem rotU_orth : rotU * rotUᵀ = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotU, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try field_simp [hne]; try ring_nf; try rw [h2]; try ring)

/-- Rotated additive-noise blocks U X(v) Uᵀ and U P(v) Uᵀ (eq. 14). -/
theorem add_rot_XP (σ v : ℝ) :
    rotU * addX σ v * rotUᵀ = !![2 * σ ^ 2 * v + σ ^ 4 + 1, σ ^ 2; σ ^ 2, 1] ∧
    rotU * addP σ v * rotUᵀ = !![1, σ ^ 2; σ ^ 2, 2 * σ ^ 2 / v + σ ^ 4 + 1] := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor <;> (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotU, addX, addP, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      (try field_simp [hne]; try ring_nf; try rw [h2]; try ring))

/-- Symplectic-spectrum check det(X(v) P(v)) = w² and Tr(X(v) P(v)) = w² + 1 for attenuator. -/
theorem att_XP_spectrum {η ν v : ℝ} (hη : 0 ≤ η) (hν : 1 ≤ ν) (hv : v ≠ 0) :
    let w2 := (η * v + (1 - η) * ν) * (η / v + (1 - η) * ν)
    (attX η ν v * attP η ν v).det = w2 ∧ (attX η ν v * attP η ν v).trace = w2 + 1 := by
  set sη := Real.sqrt η
  set sν := Real.sqrt (ν ^ 2 - 1)
  have h1 : sη ^ 2 = η := Real.sq_sqrt hη
  have h2 : sν ^ 2 = ν ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have h14 : sη ^ 4 = η ^ 2 := by rw [show sη ^ 4 = (sη ^ 2) ^ 2 by ring, h1]
  have h24 : sν ^ 4 = (ν ^ 2 - 1) ^ 2 := by rw [show sν ^ 4 = (sν ^ 2) ^ 2 by ring, h2]
  constructor
  · rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [attX, attP, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    change (((1 - η) * v + η * ν) * ν - sη * sν * (sη * sν)) *
      (((1 - η) / v + η * ν) * ν - -(sη * sν) * -(sη * sν)) = _
    field_simp [hv]
    ring_nf; rw [h14, h24, h1, h2]; ring
  · simp only [attX, attP, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.head_fin_const]
    change (((1 - η) * v + η * ν) * ((1 - η) / v + η * ν) + sη * sν * -(sη * sν)) +
      (sη * sν * -(sη * sν) + ν * ν) = _
    field_simp [hv]
    ring_nf; rw [h1, h2]; ring

/-- Symplectic-spectrum check det(X(v) P(v)) = w² and Tr(X(v) P(v)) = w² + 1 for amplifier. -/
theorem amp_XP_spectrum {G ν v : ℝ} (hG : 0 ≤ G) (hν : 1 ≤ ν) (hv : v ≠ 0) :
    let w2 := (G * v + (G - 1) * ν) * (G / v + (G - 1) * ν)
    (ampX G ν v * ampP G ν v).det = w2 ∧ (ampX G ν v * ampP G ν v).trace = w2 + 1 := by
  set sG := Real.sqrt G
  set sν := Real.sqrt (ν ^ 2 - 1)
  have h1 : sG ^ 2 = G := Real.sq_sqrt hG
  have h2 : sν ^ 2 = ν ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have h14 : sG ^ 4 = G ^ 2 := by rw [show sG ^ 4 = (sG ^ 2) ^ 2 by ring, h1]
  have h24 : sν ^ 4 = (ν ^ 2 - 1) ^ 2 := by rw [show sν ^ 4 = (sν ^ 2) ^ 2 by ring, h2]
  constructor
  · rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [ampX, ampP, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    change (((G - 1) * v + G * ν) * ν - sG * sν * (sG * sν)) *
      (((G - 1) / v + G * ν) * ν - -(sG * sν) * -(sG * sν)) = _
    field_simp [hv]
    ring_nf; rw [h14, h24, h1, h2]; ring
  · simp only [ampX, ampP, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.head_fin_const]
    change (((G - 1) * v + G * ν) * ((G - 1) / v + G * ν) + sG * sν * -(sG * sν)) +
      (sG * sν * -(sG * sν) + ν * ν) = _
    field_simp [hv]
    ring_nf; rw [h1, h2]; ring

/-- Symplectic-spectrum check det(X(v) P(v)) = w² and Tr(X(v) P(v)) = w² + 1 for additive noise. -/
theorem add_XP_spectrum {σ v : ℝ} (hv : v ≠ 0) :
    let w2 := (v + 2 * σ ^ 2) * (1 / v + 2 * σ ^ 2)
    (addX σ v * addP σ v).det = w2 ∧ (addX σ v * addP σ v).trace = w2 + 1 := by
  have hrot := add_rot_XP σ v
  have hU_det : rotU.det * rotUᵀ.det = 1 := by
    rw [← Matrix.det_mul, rotU_orth, Matrix.det_one]
  have hU_sym : rotUᵀ = rotU := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotU]
  have hU_mul : rotUᵀ * rotU = 1 := by
    have := rotU_orth
    rwa [hU_sym] at this ⊢
  have hprod : rotU * (addX σ v * addP σ v) * rotUᵀ =
      (rotU * addX σ v * rotUᵀ) * (rotU * addP σ v * rotUᵀ) := by
    calc _ = (rotU * addX σ v) * (rotUᵀ * rotU) * (addP σ v * rotUᵀ) := by
            rw [hU_mul]; simp [Matrix.mul_assoc]
      _ = _ := by simp [Matrix.mul_assoc]
  constructor
  · have hdet : (rotU * (addX σ v * addP σ v) * rotUᵀ).det = (addX σ v * addP σ v).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      calc rotU.det * (addX σ v * addP σ v).det * rotUᵀ.det
          = (rotU.det * rotUᵀ.det) * (addX σ v * addP σ v).det := by ring
        _ = (addX σ v * addP σ v).det := by rw [hU_det, one_mul]
    rw [← hdet, hprod, hrot.1, hrot.2, Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const]
    field_simp [hv]; ring
  · have htr : (rotU * (addX σ v * addP σ v) * rotUᵀ).trace = (addX σ v * addP σ v).trace := by
      rw [Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul]
    rw [← htr, hprod, hrot.1, hrot.2]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hv]; ring

/-! ### 3. Momentum-block v ↦ 1/v reflection identities -/

theorem att_momentum_reflect (η ν v : ℝ) :
    let J := Matrix.diagonal ![(1 : ℝ), -1]
    J * attP η ν v * J = attX η ν (1 / v) ∧ J * attX η ν v * J = attP η ν (1 / v) := by
  constructor <;> (
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [attX, attP, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;> ring)

theorem amp_momentum_reflect (G ν v : ℝ) :
    let J := Matrix.diagonal ![(-1 : ℝ), 1]
    J * ampP G ν v * J = ampX G ν (1 / v) ∧ J * ampX G ν v * J = ampP G ν (1 / v) := by
  constructor <;> (
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ampX, ampP, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;> ring)

theorem add_momentum_reflect (σ v : ℝ) :
    let J := Matrix.diagonal ![(1 : ℝ), -1]
    J * addP σ v * J = addX σ (1 / v) ∧ J * addX σ v * J = addP σ (1 / v) := by
  constructor <;> (
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [addX, addP, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> ring)

/-! ### 4. Exact single-mode scalar A and R evaluations (Step 2 of Theorem 1(a)) -/

/-- Attenuator single-mode A (independent of v) and R (matching thermalInverseDifference). -/
theorem att_single_mode_AR {η ν v : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hν : 1 < ν) (hv : 0 < v) :
    let c := (ν - 1) / (Real.sqrt η * Real.sqrt (ν ^ 2 - 1))
    let u : Fin 2 → ℝ := ![1, -c]
    let b := η * v + (1 - η) * ν
    let b' := η / v + (1 - η) * ν
    u ⬝ᵥ (attX η ν v *ᵥ u) - ((1 - η) / η) * b = 2 * (η - attenuatorBaseline ν) / η ∧
    u ⬝ᵥ ((attP η ν v)⁻¹ *ᵥ u) - ((1 - η) / (η * b')) =
      thermalInverseDifference η (1 - η) ν c (1 / v) := by
  intro c u b b'
  have hηsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη0.le
  have hνsq : Real.sqrt (ν ^ 2 - 1) ^ 2 = ν ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hηne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη0).ne'
  have hνne : Real.sqrt (ν ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hc2 : c ^ 2 = (ν - 1) / (η * (ν + 1)) := by
    dsimp [c]
    rw [div_pow, mul_pow, hηsq, hνsq]
    have hν2 : ν ^ 2 - 1 ≠ 0 := by nlinarith
    have hνp : ν + 1 ≠ 0 := by linarith
    field_simp [hη0.ne', hν2, hνp]; ring
  have hc_mul : c * (Real.sqrt η * Real.sqrt (ν ^ 2 - 1)) = ν - 1 := by
    dsimp [c]; field_simp [hηne, hνne]
  constructor
  · simp only [u, attX, b, attenuatorBaseline, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.of_apply,
      Matrix.head_fin_const]
    have hquad : 1 * (((1 - η) * v + η * ν) * 1 + Real.sqrt η * Real.sqrt (ν ^ 2 - 1) * -c) +
        -c * (Real.sqrt η * Real.sqrt (ν ^ 2 - 1) * 1 + ν * -c) =
        (1 - η) * v + η * ν - 2 * (c * (Real.sqrt η * Real.sqrt (ν ^ 2 - 1))) + c ^ 2 * ν := by ring
    rw [hquad, hc_mul, hc2]
    have hνp : ν + 1 ≠ 0 := by linarith
    field_simp [hη0.ne', hνp]; ring
  · have hdet : (attP η ν v).det = (1 - η) * ν / v + η := by
      rw [Matrix.det_fin_two]
      simp only [attP, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
      set sη := Real.sqrt η
      set sν := Real.sqrt (ν ^ 2 - 1)
      have h1 : sη ^ 2 = η := hηsq
      have h2 : sν ^ 2 = ν ^ 2 - 1 := hνsq
      calc ((1 - η) / v + η * ν) * ν - -(sη * sν) * -(sη * sν)
          = ((1 - η) / v + η * ν) * ν - sη ^ 2 * sν ^ 2 := by ring
        _ = ((1 - η) / v + η * ν) * ν - η * (ν ^ 2 - 1) := by rw [h1, h2]
        _ = (1 - η) * ν / v + η := by ring
    rw [Matrix.inv_def, hdet, Matrix.adjugate_fin_two]
    simp only [u, attP, b', thermalInverseDifference, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    have hquad : 1 * (((1 - η) * ν / v + η)⁻¹ * ν * 1 +
        ((1 - η) * ν / v + η)⁻¹ * -(-(Real.sqrt η * Real.sqrt (ν ^ 2 - 1))) * -c) +
        -c * (((1 - η) * ν / v + η)⁻¹ * -(-(Real.sqrt η * Real.sqrt (ν ^ 2 - 1))) * 1 +
        ((1 - η) * ν / v + η)⁻¹ * ((1 - η) / v + η * ν) * -c) =
        ((1 - η) * ν / v + η)⁻¹ * (ν - 2 * (c * (Real.sqrt η * Real.sqrt (ν ^ 2 - 1))) +
          c ^ 2 * ((1 - η) / v + η * ν)) := by ring
    change (1 * (((1 - η) * ν / v + η)⁻¹ * ν * 1 +
        ((1 - η) * ν / v + η)⁻¹ * -(-(Real.sqrt η * Real.sqrt (ν ^ 2 - 1))) * -c) +
        -c * (((1 - η) * ν / v + η)⁻¹ * -(-(Real.sqrt η * Real.sqrt (ν ^ 2 - 1))) * 1 +
        ((1 - η) * ν / v + η)⁻¹ * ((1 - η) / v + η * ν) * -c)) - _ = _
    rw [hquad, hc_mul, hc2]
    have hν0 : ν ≠ 0 := by linarith
    have hνp : ν + 1 ≠ 0 := by linarith
    have hden1 : (1 - η) * ν / v + η ≠ 0 := by positivity
    have hden2 : (1 - η) * ν * (1 / v) + η ≠ 0 := by positivity
    have hden3 : η / v + (1 - η) * ν ≠ 0 := by positivity
    have hden4 : η * (1 / v) + (1 - η) * ν ≠ 0 := by positivity
    field_simp [hη0.ne', hν0, hνp, hv.ne', hden1, hden2, hden3, hden4]
    ring

/-- Amplifier single-mode A (independent of v) and R (matching thermalInverseDifference). -/
theorem amp_single_mode_AR {G ν v : ℝ} (hG : 1 < G) (hν : 1 < ν) (hv : 0 < v) :
    let k := G - 1
    let c := (ν + 1) / (Real.sqrt G * Real.sqrt (ν ^ 2 - 1))
    let u : Fin 2 → ℝ := ![1, -c]
    let b := G * v + k * ν
    let b' := G / v + k * ν
    u ⬝ᵥ (ampX G ν v *ᵥ u) - (k / G) * b = 2 * (G - k * ν) / (G * (ν - 1)) ∧
    u ⬝ᵥ ((ampP G ν v)⁻¹ *ᵥ u) - (k / (G * b')) =
      thermalInverseDifference G k ν c (1 / v) := by
  intro k c u b b'
  have hG0 : 0 < G := by linarith
  have hk0 : 0 < k := sub_pos.mpr hG
  have hGsq : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG0.le
  have hνsq : Real.sqrt (ν ^ 2 - 1) ^ 2 = ν ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hGne : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG0).ne'
  have hνne : Real.sqrt (ν ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hc2 : c ^ 2 = (ν + 1) / (G * (ν - 1)) := by
    dsimp [c]
    rw [div_pow, mul_pow, hGsq, hνsq]
    have hν2 : ν ^ 2 - 1 ≠ 0 := by nlinarith
    have hν1 : ν - 1 ≠ 0 := (sub_pos.mpr hν).ne'
    field_simp [hG0.ne', hν2, hν1]; ring
  have hc_mul : c * (Real.sqrt G * Real.sqrt (ν ^ 2 - 1)) = ν + 1 := by
    dsimp [c]; field_simp [hGne, hνne]
  constructor
  · simp only [u, ampX, b, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.of_apply,
      Matrix.head_fin_const]
    have hquad : 1 * (((G - 1) * v + G * ν) * 1 + Real.sqrt G * Real.sqrt (ν ^ 2 - 1) * -c) +
        -c * (Real.sqrt G * Real.sqrt (ν ^ 2 - 1) * 1 + ν * -c) =
        (G - 1) * v + G * ν - 2 * (c * (Real.sqrt G * Real.sqrt (ν ^ 2 - 1))) + c ^ 2 * ν := by ring
    rw [hquad, hc_mul, hc2]
    dsimp [k]
    have hν1 : ν - 1 ≠ 0 := (sub_pos.mpr hν).ne'
    field_simp [hG0.ne', hν1]; ring
  · have hdet : (ampP G ν v).det = k * ν / v + G := by
      rw [Matrix.det_fin_two]
      simp only [ampP, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
      set sG := Real.sqrt G
      set sν := Real.sqrt (ν ^ 2 - 1)
      have h1 : sG ^ 2 = G := hGsq
      have h2 : sν ^ 2 = ν ^ 2 - 1 := hνsq
      calc ((G - 1) / v + G * ν) * ν - -(sG * sν) * -(sG * sν)
          = ((G - 1) / v + G * ν) * ν - sG ^ 2 * sν ^ 2 := by ring
        _ = ((G - 1) / v + G * ν) * ν - G * (ν ^ 2 - 1) := by rw [h1, h2]
        _ = k * ν / v + G := by dsimp [k]; ring
    rw [Matrix.inv_def, hdet, Matrix.adjugate_fin_two]
    simp only [u, ampP, b', thermalInverseDifference, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    have hquad : 1 * ((k * ν / v + G)⁻¹ * ν * 1 +
        (k * ν / v + G)⁻¹ * -(-(Real.sqrt G * Real.sqrt (ν ^ 2 - 1))) * -c) +
        -c * ((k * ν / v + G)⁻¹ * -(-(Real.sqrt G * Real.sqrt (ν ^ 2 - 1))) * 1 +
        (k * ν / v + G)⁻¹ * ((G - 1) / v + G * ν) * -c) =
        (k * ν / v + G)⁻¹ * (ν - 2 * (c * (Real.sqrt G * Real.sqrt (ν ^ 2 - 1))) +
          c ^ 2 * (k / v + G * ν)) := by dsimp [k]; ring
    change (1 * ((k * ν / v + G)⁻¹ * ν * 1 +
        (k * ν / v + G)⁻¹ * -(-(Real.sqrt G * Real.sqrt (ν ^ 2 - 1))) * -c) +
        -c * ((k * ν / v + G)⁻¹ * -(-(Real.sqrt G * Real.sqrt (ν ^ 2 - 1))) * 1 +
        (k * ν / v + G)⁻¹ * ((G - 1) / v + G * ν) * -c)) - _ = _
    rw [hquad, hc_mul, hc2]
    have hν0 : ν ≠ 0 := by linarith
    have hν1 : ν - 1 ≠ 0 := (sub_pos.mpr hν).ne'
    have hden1 : k * ν / v + G ≠ 0 := by positivity
    have hden2 : k * ν * (1 / v) + G ≠ 0 := by positivity
    have hden3 : G / v + k * ν ≠ 0 := by positivity
    have hden4 : G * (1 / v) + k * ν ≠ 0 := by positivity
    field_simp [hG0.ne', hν0, hν1, hv.ne', hden1, hden2, hden3, hden4]
    dsimp [k]; ring

/-- Additive-noise single-mode A (independent of v) and R (matching additiveInverseDifference). -/
theorem add_single_mode_AR {σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) :
    let u : Fin 2 → ℝ := ![(σ ^ 2 - 2) / (2 * σ), σ / 2]
    u ⬝ᵥ (addX σ v *ᵥ u) - (v + 2 * σ ^ 2) = (1 - 2 * σ ^ 2) / σ ^ 2 ∧
    u ⬝ᵥ ((addP σ v)⁻¹ *ᵥ u) - 1 / (1 / v + 2 * σ ^ 2) =
      additiveInverseDifference (σ ^ 2) (1 / v) := by
  intro u
  have hrot := add_rot_XP σ v
  have hU_sym : rotUᵀ = rotU := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotU]
  have hU_mul : rotU * rotU = 1 := by
    have := rotU_orth
    rwa [hU_sym] at this
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hw_def : rotU *ᵥ u = ![1 / (Real.sqrt 2 * σ), (σ ^ 2 - 1) / (Real.sqrt 2 * σ)] := by
    ext i; fin_cases i <;> (
      simp [rotU, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hσ.ne', h2ne]; ring)
  constructor
  · have hquad : u ⬝ᵥ (addX σ v *ᵥ u) = (rotU *ᵥ u) ⬝ᵥ ((rotU * addX σ v * rotUᵀ) *ᵥ (rotU *ᵥ u)) := by
      have h1 : rotUᵀ * (rotU * addX σ v * rotUᵀ) * rotU = addX σ v := by
        rw [hU_sym]
        calc rotU * (rotU * addX σ v * rotU) * rotU
            = (rotU * rotU) * addX σ v * (rotU * rotU) := by simp [Matrix.mul_assoc]
          _ = addX σ v := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      calc u ⬝ᵥ (addX σ v *ᵥ u)
          = u ⬝ᵥ ((rotUᵀ * (rotU * addX σ v * rotUᵀ) * rotU) *ᵥ u) := by rw [h1]
        _ = (rotU *ᵥ u) ⬝ᵥ ((rotU * addX σ v * rotUᵀ) *ᵥ (rotU *ᵥ u)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad, hw_def, hrot.1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    field_simp [hσ.ne', h2ne]
    ring_nf; rw [h2]; ring
  · have hdetP : (rotU * addP σ v * rotUᵀ).det = 2 * σ ^ 2 / v + 1 := by
      rw [hrot.2, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.head_fin_const]
      ring
    have hdet_pos : 0 < (rotU * addP σ v * rotUᵀ).det := by rw [hdetP]; positivity
    have hinv_rot : (addP σ v)⁻¹ = rotUᵀ * (rotU * addP σ v * rotUᵀ)⁻¹ * rotU := by
      have hunit : IsUnit (rotU * addP σ v * rotUᵀ).det := hdet_pos.ne'.isUnit
      have hmul : addP σ v * (rotUᵀ * (rotU * addP σ v * rotUᵀ)⁻¹ * rotU) = 1 := by
        calc addP σ v * (rotUᵀ * (rotU * addP σ v * rotUᵀ)⁻¹ * rotU)
            = rotUᵀ * (rotU * addP σ v * rotUᵀ) * (rotU * addP σ v * rotUᵀ)⁻¹ * rotU := by
                rw [hU_sym]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc rotU rotU, hU_mul, Matrix.one_mul]
          _ = rotUᵀ * ((rotU * addP σ v * rotUᵀ) * (rotU * addP σ v * rotUᵀ)⁻¹) * rotU := by
                simp [Matrix.mul_assoc]
          _ = rotUᵀ * rotU := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
          _ = 1 := by rw [hU_sym]; exact hU_mul
      exact Matrix.inv_eq_right_inv hmul
    have hquad : u ⬝ᵥ ((addP σ v)⁻¹ *ᵥ u) =
        (rotU *ᵥ u) ⬝ᵥ ((rotU * addP σ v * rotUᵀ)⁻¹ *ᵥ (rotU *ᵥ u)) := by
      rw [hinv_rot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad, hw_def, Matrix.inv_def, hdetP, hrot.2, Matrix.adjugate_fin_two]
    simp only [additiveInverseDifference, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    have hden1 : 2 * σ ^ 2 / v + 1 ≠ 0 := by positivity
    have hden2 : 2 * σ ^ 2 * (1 / v) + 1 ≠ 0 := by positivity
    have hden3 : 1 / v + 2 * σ ^ 2 ≠ 0 := by positivity
    field_simp [hσ.ne', h2ne, hv.ne', hden1, hden2, hden3]
    ring_nf; rw [h2]; ring

/-! ### 5. Passive-symplectic intertwining (Step 1 of Theorem 1(a)) -/

/-- Momentum reflection Z = diag(I_m, -I_m) on m ⊕ m. -/
def momReflect (m : Type*) [Fintype m] [DecidableEq m] : Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  Matrix.fromBlocks (1 : Matrix m m ℝ) 0 0 (-1 : Matrix m m ℝ)

theorem momReflect_transpose (m : Type*) [Fintype m] [DecidableEq m] :
    (momReflect m)ᵀ = momReflect m := by
  ext (i | i) (j | j) <;> simp [momReflect, Matrix.one_apply, eq_comm]

theorem momReflect_sq (m : Type*) [Fintype m] [DecidableEq m] :
    momReflect m * momReflect m = 1 := by
  rw [momReflect, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Conjugate passive matrix K̄ = Z K Z. -/
def conjPassive {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix (m ⊕ m) (m ⊕ m) ℝ) : Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  momReflect m * K * momReflect m

/-- Eq. (3): K Z K̄ᵀ = Z and K̄ Z Kᵀ = Z for any orthogonal K. -/
theorem conjPassive_intertwine {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix (m ⊕ m) (m ⊕ m) ℝ) (hK : K * Kᵀ = 1) :
    K * momReflect m * (conjPassive K)ᵀ = momReflect m ∧
    conjPassive K * momReflect m * Kᵀ = momReflect m := by
  have hZ : (momReflect m)ᵀ = momReflect m := momReflect_transpose m
  have hZ2 : momReflect m * momReflect m = 1 := momReflect_sq m
  constructor
  · unfold conjPassive
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hZ]
    calc K * momReflect m * (momReflect m * (Kᵀ * momReflect m))
        = K * (momReflect m * momReflect m) * Kᵀ * momReflect m := by simp [Matrix.mul_assoc]
      _ = (K * Kᵀ) * momReflect m := by rw [hZ2, Matrix.mul_one]
      _ = momReflect m := by rw [hK, Matrix.one_mul]
  · unfold conjPassive
    calc momReflect m * K * momReflect m * momReflect m * Kᵀ
        = momReflect m * K * (momReflect m * momReflect m) * Kᵀ := by simp [Matrix.mul_assoc]
      _ = momReflect m * (K * Kᵀ) := by rw [hZ2, Matrix.mul_one, Matrix.mul_assoc]
      _ = momReflect m := by rw [hK, Matrix.mul_one]

/-- Conjugation by J = diag(I, Z) turns K ⊕ K̄ into K ⊕ K (attenuator & additive noise). -/
theorem J_att_intertwine {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix (m ⊕ m) (m ⊕ m) ℝ) :
    let J := Matrix.fromBlocks (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ) 0 0 (momReflect m)
    J * Matrix.fromBlocks K 0 0 (conjPassive K) * J = Matrix.fromBlocks K 0 0 K := by
  intro J
  have hZ2 : momReflect m * momReflect m = 1 := momReflect_sq m
  dsimp [J, conjPassive]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  calc momReflect m * (momReflect m * K * momReflect m) * momReflect m
      = (momReflect m * momReflect m) * K * (momReflect m * momReflect m) := by
          simp [Matrix.mul_assoc]
    _ = K := by rw [hZ2, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation by J = diag(Z, I) turns K̄ ⊕ K into K ⊕ K (amplifier). -/
theorem J_amp_intertwine {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix (m ⊕ m) (m ⊕ m) ℝ) :
    let J := Matrix.fromBlocks (momReflect m) 0 0 (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ)
    J * Matrix.fromBlocks (conjPassive K) 0 0 K * J = Matrix.fromBlocks K 0 0 K := by
  intro J
  have hZ2 : momReflect m * momReflect m = 1 := momReflect_sq m
  dsimp [J, conjPassive]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  calc momReflect m * (momReflect m * K * momReflect m) * momReflect m
      = (momReflect m * momReflect m) * K * (momReflect m * momReflect m) := by
          simp [Matrix.mul_assoc]
    _ = K := by rw [hZ2, Matrix.one_mul, Matrix.mul_one]

/-- Linear intertwining map L = [a₁ I_{2m}, a₂ I_{2m}] : ℝ^{4m} → ℝ^{2m}. -/
def intertwineMap (m : Type*) [Fintype m] [DecidableEq m] (a₁ a₂ : ℝ) :
    Matrix (m ⊕ m) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ :=
  Matrix.of fun i j => match j with
    | Sum.inl j' => (a₁ • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ)) i j'
    | Sum.inr j' => (a₂ • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ)) i j'

/-- Universal passive-symplectic intertwining: L (K ⊕ K) = K L for every K. -/
theorem intertwineMap_comm {m : Type*} [Fintype m] [DecidableEq m]
    (a₁ a₂ : ℝ) (K : Matrix (m ⊕ m) (m ⊕ m) ℝ) :
    intertwineMap m a₁ a₂ * Matrix.fromBlocks K 0 0 K = K * intertwineMap m a₁ a₂ := by
  ext i (j | j) <;>
    simp [intertwineMap, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-- Displacement intertwining for all three channels:
L Δ_E^{rev} = c Δ_B with c = -√(τ/η) (attenuator), √(k/G) (amplifier), 1 (additive noise). -/
theorem displacement_intertwining_all_channels {m : Type*} [Fintype m] [DecidableEq m]
    (Δ : (m ⊕ m) → ℝ) :
    (∀ η c : ℝ, 0 < η → η < 1 →
      intertwineMap m 1 (-c) *ᵥ Sum.elim (-Real.sqrt (1 - η) • Δ) 0 =
        (-Real.sqrt ((1 - η) / η)) • (Real.sqrt η • Δ)) ∧
    (∀ G c : ℝ, 1 < G →
      intertwineMap m 1 (-c) *ᵥ Sum.elim (Real.sqrt (G - 1) • Δ) 0 =
        Real.sqrt ((G - 1) / G) • (Real.sqrt G • Δ)) ∧
    (∀ σ : ℝ, 0 < σ →
      intertwineMap m ((σ ^ 2 - 2) / (2 * σ)) (σ / 2) *ᵥ
        Sum.elim (-σ • Δ) (σ • Δ) = (1 : ℝ) • Δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro η c hη0 hη1
    ext i
    simp only [intertwineMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Pi.smul_apply, one_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Real.sqrt_div (by linarith)]
    have hne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη0).ne'
    field_simp [hne]
  · intro G c hG
    ext i
    simp only [intertwineMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Pi.smul_apply, one_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Real.sqrt_div (by linarith)]
    have hne : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hne]
  · intro σ hσ
    ext i
    simp only [intertwineMap, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_sum_type]
    simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.smul_apply, one_mul]
    have h1 : ∀ a b : ℝ, ∑ x : m ⊕ m, a * (if i = x then (1 : ℝ) else 0) * (b * Δ x) = a * b * Δ i := by
      intro a b
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro x _ hxi; simp [hxi.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [h1 ((σ ^ 2 - 2) / (2 * σ)) (-σ), h1 (σ / 2) σ]
    field_simp [hσ.ne']
    ring

/-! ### 6. Master multimode Loewner margin & displacement-exponent dominance (Theorem 1(a)) -/

/-- Auxiliary: symplectic eigenvalue w(v) = √((α v + β)(α/v + β)) satisfies w ∈ [α + β, w_max]
for v ∈ [S⁻¹, S] (S ≥ 1, α > 0, β > 0). -/
theorem sympEig_bounds {α β S v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS : 1 ≤ S)
    (hv_lo : S⁻¹ ≤ v) (hv_hi : v ≤ S) :
    α + β ≤ Real.sqrt ((α * v + β) * (α / v + β)) ∧
    Real.sqrt ((α * v + β) * (α / v + β)) ≤ Real.sqrt ((α * S + β) * (α / S + β)) := by
  have hS0 : 0 < S := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.mpr hS0) hv_lo
  have hprod : (α * v + β) * (α / v + β) = α ^ 2 + β ^ 2 + α * β * (v + 1 / v) := by
    field_simp [hv0.ne']; ring
  have hprodS : (α * S + β) * (α / S + β) = α ^ 2 + β ^ 2 + α * β * (S + 1 / S) := by
    field_simp [hS0.ne']; ring
  have hamgm : 2 ≤ v + 1 / v := by
    have hsq : 0 ≤ (v - 1) ^ 2 / v := div_nonneg (sq_nonneg _) hv0.le
    have heq : v + 1 / v - 2 = (v - 1) ^ 2 / v := by field_simp [hv0.ne']; ring
    linarith
  have hmax : v + 1 / v ≤ S + 1 / S := by
    have heq : (S + 1 / S) - (v + 1 / v) = (S - v) * (v * S - 1) / (v * S) := by
      field_simp [hv0.ne', hS0.ne']; ring
    have h1 : 0 ≤ S - v := sub_nonneg.mpr hv_hi
    have h2 : 0 ≤ v * S - 1 := by
      have := mul_le_mul_of_nonneg_right hv_lo hS0.le
      rw [inv_mul_cancel₀ hS0.ne'] at this
      linarith
    have h3 : 0 ≤ (S - v) * (v * S - 1) / (v * S) :=
      div_nonneg (mul_nonneg h1 h2) (by positivity)
    linarith
  have hαβ : 0 < α * β := mul_pos hα hβ
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ α + β)]
    apply Real.sqrt_le_sqrt
    rw [hprod]
    have := mul_le_mul_of_nonneg_left hamgm hαβ.le
    linarith
  · apply Real.sqrt_le_sqrt
    rw [hprod, hprodS]
    have := mul_le_mul_of_nonneg_left hmax hαβ.le
    linarith

/-- Unified multimode Loewner margin (Theorem 1(a), eq. 11) and strict displacement-exponent
dominance D_E(s) > D_B(s). -/
theorem theorem1a_multimode_loewner_and_dominance
    {m : Type*} [Fintype m] [DecidableEq m]
    (K₁ K₂ : Matrix (m ⊕ m) (m ⊕ m) ℝ)
    (hK₁ : K₁ * K₁ᵀ = 1) (hK₂ : K₂ * K₂ᵀ = 1)
    (B₁ B₂ : Matrix (m ⊕ m) (m ⊕ m) ℝ)
    (E₁ E₂ : Matrix ((m ⊕ m) ⊕ (m ⊕ m)) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ)
    (L : Matrix (m ⊕ m) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ)
    (hB : (B₁ + B₂).PosDef) (hE : (E₁ + E₂).PosDef)
    {s ε₀ R_min γ_ch c : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε₀ : 0 < ε₀) (hR : 0 < R_min) (hγ : 0 ≤ γ_ch) (hc : c ≠ 0)
    (d₁ d₂ : (m ⊕ m) → ℝ)
    (hdiag₁ : L * E₁ * Lᵀ - c ^ 2 • B₁ = K₁ * Matrix.diagonal d₁ * K₁ᵀ)
    (hdiag₂ : L * E₂ * Lᵀ - c ^ 2 • B₂ = K₂ * Matrix.diagonal d₂ * K₂ᵀ)
    (hd₁ : ∀ i, ∃ l₁ R₁ : ℝ, (1 + ε₀) * (1 / s - 1) ≤ l₁ ∧ R_min ≤ R₁ ∧
      d₁ i = (1 + l₁) * (R_min / 2 - γ_ch) - l₁ * R₁)
    (hd₂ : ∀ i, ∃ l₂ R₂ : ℝ, (1 + ε₀) * (1 / (1 - s) - 1) ≤ l₂ ∧ R_min ≤ R₂ ∧
      d₂ i = (1 + l₂) * (R_min / 2 - γ_ch) - l₂ * R₂) :
    let Γ := ε₀ * R_min + 4 * γ_ch
    0 < Γ ∧
    (c ^ 2 • (B₁ + B₂) - L * (E₁ + E₂) * Lᵀ - Γ • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ)).PosSemidef ∧
    ∀ (dB : (m ⊕ m) → ℝ) (dE : ((m ⊕ m) ⊕ (m ⊕ m)) → ℝ),
      dB ≠ 0 → L *ᵥ dE = c • dB →
      (dB ⬝ᵥ ((B₁ + B₂)⁻¹ *ᵥ dB)) / 2 < (dE ⬝ᵥ ((E₁ + E₂)⁻¹ *ᵥ dE)) / 2 := by
  intro Γ
  have hΓ : 0 < Γ := by dsimp [Γ]; positivity
  let c₁ := (2 - 1 / s - ε₀ * (1 / s - 1)) * (R_min / 2) - γ_ch / s
  let c₂ := (2 - 1 / (1 - s) - ε₀ * (1 / (1 - s) - 1)) * (R_min / 2) - γ_ch / (1 - s)
  have hsingle : ∀ (t l R : ℝ), 0 < t → t < 1 →
      (1 + ε₀) * (1 / t - 1) ≤ l → R_min ≤ R →
      (1 + l) * (R_min / 2 - γ_ch) - l * R ≤
        (2 - 1 / t - ε₀ * (1 / t - 1)) * (R_min / 2) - γ_ch / t := by
    intro t l R ht0 ht1 hl hRR
    have ht1' : 1 ≤ 1 / t := (le_div_iff₀ ht0).mpr (by linarith)
    have hl0 : 0 ≤ l := (mul_nonneg (by linarith) (sub_nonneg.mpr ht1')).trans hl
    have h1l : 1 / t ≤ 1 + l := by
      have : 0 ≤ ε₀ * (1 / t - 1) := mul_nonneg hε₀.le (sub_nonneg.mpr ht1')
      linarith
    have hstep1 : (1 + l) * (R_min / 2 - γ_ch) - l * R ≤ (1 - l) * (R_min / 2) - (1 + l) * γ_ch := by
      nlinarith only [mul_le_mul_of_nonneg_left hRR hl0]
    have hstep2 : (1 - l) * (R_min / 2) ≤ (2 - 1 / t - ε₀ * (1 / t - 1)) * (R_min / 2) := by
      nlinarith only [hl, hR]
    have hstep3 : (1 + l) * γ_ch ≥ γ_ch / t := by
      have := mul_le_mul_of_nonneg_right h1l hγ
      simpa [div_eq_mul_inv, mul_comm] using this
    linarith
  have hd₁_ub : ∀ i, d₁ i ≤ c₁ := by
    intro i; rcases hd₁ i with ⟨l₁, R₁, hl₁, hR₁, hdi⟩
    rw [hdi]; exact hsingle s l₁ R₁ hs0 hs1 hl₁ hR₁
  have hd₂_ub : ∀ i, d₂ i ≤ c₂ := by
    intro i; rcases hd₂ i with ⟨l₂, R₂, hl₂, hR₂, hdi⟩
    rw [hdi]; exact hsingle (1 - s) l₂ R₂ (sub_pos.mpr hs1) (by linarith) hl₂ hR₂
  have hc_sum : c₁ + c₂ ≤ -Γ := by
    set S := 1 / s + 1 / (1 - s)
    have h4 : 4 ≤ S := by
      have he : S - 4 = (2 * s - 1) ^ 2 / (s * (1 - s)) := by
        have hp : 0 < 1 - s := sub_pos.mpr hs1
        dsimp [S]; field_simp [hs0.ne', hp.ne']; ring
      have hnn : 0 ≤ (2 * s - 1) ^ 2 / (s * (1 - s)) :=
        div_nonneg (sq_nonneg _) (mul_pos hs0 (sub_pos.mpr hs1)).le
      linarith
    have hrew : c₁ + c₂ = (4 - S - ε₀ * (S - 2)) * (R_min / 2) - γ_ch * S := by
      dsimp [c₁, c₂, S]; ring
    rw [hrew]; dsimp [Γ]
    have h1 : 4 - S ≤ 0 := by linarith
    have h2 : 2 ≤ S - 2 := by linarith
    have h3 : 4 * γ_ch ≤ γ_ch * S := by nlinarith
    have h4' : 2 * ε₀ ≤ ε₀ * (S - 2) := by nlinarith
    nlinarith
  have hrot := rotated_diagonal_sum_upper K₁ K₂ d₁ d₂ c₁ c₂ hK₁ hK₂ hd₁_ub hd₂_ub
  have hdiff : ((c₁ + c₂) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ) -
      (K₁ * Matrix.diagonal d₁ * K₁ᵀ + K₂ * Matrix.diagonal d₂ * K₂ᵀ)) =
      c ^ 2 • (B₁ + B₂) - L * (E₁ + E₂) * Lᵀ + (c₁ + c₂) • 1 := by
    rw [← hdiag₁, ← hdiag₂]
    simp [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  have hgap : (c ^ 2 • (B₁ + B₂) - L * (E₁ + E₂) * Lᵀ - Γ • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ)).PosSemidef := by
    rw [hdiff] at hrot
    have hextra : ((-Γ - (c₁ + c₂)) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, eq_comm]
      · intro x
        simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    have hadd := hrot.add hextra
    convert hadd using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨hΓ, hgap, fun dB dE hdB hL => ?_⟩
  exact displacement_exponent_dominance (B₁ + B₂) (E₁ + E₂) L hB hE dB dE hdB hc hΓ hL hgap

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
