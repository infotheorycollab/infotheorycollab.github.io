import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OptimalHybridParameters
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridSchemeCovariance

/-! A low-resolution vector-quantizer state supplies strict rate slack. -/

noncomputable section

open Matrix
open scoped Matrix

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

def repairHybridParameters {η : ℝ} (hη : 0 < η) (p : ℝ) : GaussianHybridParameters where
  q := fun _ => η
  gains := fun _ => 0
  digital := fun _ => Real.sqrt (p / (1 + η))
  q_pos := fun _ => hη

theorem repair_resolution_exists {p : ℝ} (hp : 0 < p) : ∃ η : ℝ, 0 < η ∧ η * (1 + η) < p := by
  let η := min 1 (p / 4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hOne : η ≤ 1 := min_le_left _ _
  have hP : η ≤ p / 4 := min_le_right _ _
  refine ⟨η, hη, ?_⟩
  calc
    η * (1 + η) ≤ η * 2 := mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ < p := by linarith

theorem repair_actual_power {ρ η p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hη : 0 < η) (hp : 0 ≤ p) (i : Fin 2) :
    (repairHybridParameters hη p).power ρ i = p := by
  let s := repairHybridParameters hη p
  let d := Real.sqrt (p / (1 + η))
  have hGain (i : Fin 2) : s.gains i + s.digital i * Real.sqrt (s.q i) = d * Real.sqrt η := by
    change 0 + d * Real.sqrt η = _
    exact zero_add _
  change s.power ρ i = p
  rw [hybrid_equal_analog_power s hρ hρ₁ hGain]
  change (d * Real.sqrt η) ^ 2 + d ^ 2 = p
  rw [mul_pow, Real.sq_sqrt hη.le, show d ^ 2 = p / (1 + η) from Real.sq_sqrt (by positivity)]
  field_simp [show 1 + η ≠ 0 by positivity]
  ring

/-- The two residual-variance criteria for the symmetric repair component. -/
theorem repair_variance_criteria {ρ η p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hη : 0 < η) (hSlack : η * (1 + η) < p) :
    let D := p / (1 + η)
    let V := (1 + η) - (ρ * η) ^ 2 / (1 + η)
    V / (1 + D * V) < 1 ∧
      ((1 + η) ^ 2 - (ρ * η) ^ 2) / (1 + 2 * D * ((1 + η) + ρ * η)) < 1 := by
  intro D V
  have hp : 0 < p := (by positivity : 0 < η * (1 + η)).trans hSlack
  have hDen : 0 < 1 + η := by positivity
  have hD : 0 < D := div_pos hp hDen
  have hDη : η < D := (lt_div_iff₀ hDen).mpr hSlack
  have hCV : (ρ * η) ^ 2 ≤ η ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hρ₁.le)]
  have hV : 1 ≤ V := by
    have h := (div_le_iff₀ hDen).mpr (show (ρ * η) ^ 2 ≤ η * (1 + η) by nlinarith)
    dsimp only [V]
    linarith
  have hVmax : V ≤ 1 + η := sub_le_self _ (div_nonneg (sq_nonneg _) hDen.le)
  have hDV : η < D * V := by
    calc
      η < D := hDη
      _ = D * 1 := (mul_one D).symm
      _ ≤ D * V := mul_le_mul_of_nonneg_left hV hD.le
  have hAdj : 1 + 2 * p ≤ 1 + 2 * D * ((1 + η) + ρ * η) := by
    have hDscale : D * (1 + η) = p := div_mul_cancel₀ p hDen.ne'
    nlinarith only [hDscale, mul_nonneg hD.le (mul_nonneg hρ.le hη.le)]
  constructor
  · exact div_lt_one (by positivity) |>.mpr (lt_of_le_of_lt hVmax (by linarith))
  · have hNum : (1 + η) ^ 2 - (ρ * η) ^ 2 < 1 + 2 * p := by
      nlinarith only [hSlack, sq_nonneg η, sq_nonneg (ρ * η)]
    exact div_lt_one (by positivity) |>.mpr (hNum.trans_le hAdj)

theorem repair_covariance {ρ η p : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hη : 0 < η) :
    let d := Real.sqrt (p / (1 + η))
    let v := 1 + η
    let r := ρ * η
    let H := 1 + 2 * d ^ 2 * (v + r)
    let m := d * (v + r)
    let O := hybridReceivedRows ρ η η 0 0 d d
    O * Oᵀ = !![v, r, m; r, v, m; m, m, H] := by
  intro d v r H m O
  let c := d * Real.sqrt η
  have hq := (Real.sqrt_pos.mpr hη).ne'
  have hD : (c - 0) / Real.sqrt η = d := by
    dsimp only [c]
    rw [sub_zero, mul_div_cancel_right₀ _ hq]
  have h := hybrid_received_gram (c := c) (g₁ := 0) (g₂ := 0) hρ hρ₁ hη hη
  dsimp only at h
  rw [hD] at h
  rw [show O * Oᵀ = _ from h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedObservationCov, receivedVariance, Matrix.diagonal_mul, Matrix.mul_diagonal,
      c, v, r, m, H, a, ← pow_two, mul_pow, Real.sq_sqrt hη.le] <;>
    field_simp [hη.ne', hq] <;>
    (try rw [Real.sq_sqrt hη.le]) <;> ring

theorem repair_actual_covariance_tests {ρ η p : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hη : 0 < η) (hSlack : η * (1 + η) < p) :
    let d := Real.sqrt (p / (1 + η))
    let O := hybridReceivedRows ρ η η 0 0 d d
    let G := O * Oᵀ
    (∀ i, G.det / auxiliaryOutputMinor G (1 - i) < 1) ∧ G.det / G 2 2 < 1 := by
  intro d O G
  let v := 1 + η
  let r := ρ * η
  let D := p / v
  let H := 1 + 2 * D * (v + r)
  let m := d * (v + r)
  have hp : 0 < p := (by positivity : 0 < η * (1 + η)).trans hSlack
  have hv : 0 < v := by dsimp [v]; positivity
  have hD : 0 < D := div_pos hp hv
  have hd : d ^ 2 = D := Real.sq_sqrt hD.le
  have hG : G = !![v, r, m; r, v, m; m, m, H] := by
    have h := repair_covariance (p := p) hρ hρ₁ hη
    dsimp only at h
    change G = !![v, r, m; r, v, m; m, m, 1 + 2 * d ^ 2 * (v + r)] at h
    rwa [hd] at h
  have hDet : G.det = v ^ 2 - r ^ 2 := by
    rw [hG, Matrix.det_fin_three]
    change v * v * H - v * m * m - r * r * H + r * m * m + m * r * m - m * v * m = _
    dsimp only [m, H]
    rw [← hd]
    ring
  have hMinor (i : Fin 2) : auxiliaryOutputMinor G i = v * (1 + D * (v - r ^ 2 / v)) := by
    fin_cases i <;>
      simp [auxiliaryOutputMinor, hG, m, H, ← hd] <;>
      field_simp [hv.ne'] <;> ring
  have hApply : G 2 2 = H := by rw [hG]; rfl
  have hTests := repair_variance_criteria hρ hρ₁ hη hSlack
  change (v - r ^ 2 / v) / (1 + D * (v - r ^ 2 / v)) < 1 ∧
    (v ^ 2 - r ^ 2) / H < 1 at hTests
  refine ⟨?_, by rw [hDet, hApply]; exact hTests.2⟩
  intro i
  rw [hDet, hMinor]
  convert hTests.1 using 1
  have hResidual : (v ^ 2 - r ^ 2) / v = v - r ^ 2 / v := by
    field_simp [hv.ne'] <;> ring
  rw [div_mul_eq_div_div, hResidual]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
