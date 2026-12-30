import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrAmplitudeExpansion
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrAntipodalTrial
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianRankOneMaxima

/-! The capacity expansion at zero power over all Borel input laws. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

variable {n r : ℕ}

private theorem sixth_isBigO_fourth :
    (fun s : ℝ => s ^ 6) =O[𝓝 0] (fun s => s ^ 4) := by
  apply IsBigO.of_bound'
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  simpa only [Real.norm_eq_abs, abs_pow] using
    pow_le_pow_of_le_one (abs_nonneg s) hs.le (by decide : 4 ≤ 6)

private theorem gaussianAntipodalInformation_quadratic (H : Fin r → Fin n → ℝ)
    (v : Fin n → ℝ) {ρ : ℝ} (htop : (∑ i, rowReadout (H i) v ^ 2) = π * ρ) :
    (fun s => gaussianSignAmplitude H (s • v) -
      gaussianSignOutputDeficit H (gaussianAntipodalInput (s • v)) - ρ * s ^ 2)
      =O[𝓝 0] (fun s : ℝ => s ^ 4) := by
  let κ := (π - 1) / (3 * π ^ 2) * ∑ i, rowReadout (H i) v ^ 4
  have hForm (s : ℝ) :
      s ^ 2 / π * (∑ i, rowReadout (H i) v ^ 2) -
        (π - 1) / (3 * π ^ 2) * s ^ 4 * (∑ i, rowReadout (H i) v ^ 4) =
      ρ * s ^ 2 - κ * s ^ 4 := by
    rw [htop]
    dsimp [κ]
    field_simp [pi_ne_zero]
  have ha := (gaussianSignAmplitude_radial_expansion H v).trans sixth_isBigO_fourth
  have hk := (isBigO_refl (fun s : ℝ => s ^ 4) (𝓝 0)).const_mul_left κ
  have hd := gaussianSignOutputDeficit_antipodal_isBigO H v
  refine ((ha.sub hk).sub hd).congr_left fun s => ?_
  simp only [hForm]
  ring

/-- The capacity has the printed first-order coefficient with quadratic remainder as power
decreases to zero. The top direction is supplied with its exact quadratic-form characterization. -/
theorem gaussianMimoCapacity_lowSnr_isBigO (H : Fin r → Fin n → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ π * ρ * inputPower x)
    (v : Fin n → ℝ) (hv : inputPower v = 1)
    (htop : (∑ i, rowReadout (H i) v ^ 2) = π * ρ) :
    (fun P => gaussianMimoCapacity H P - ρ * P) =O[𝓝[Set.Ioi 0] 0] (fun P : ℝ => P ^ 2) := by
  let trial := fun P : ℝ => gaussianSignAmplitude H (sqrt P • v) -
    gaussianSignOutputDeficit H (gaussianAntipodalInput (sqrt P • v))
  have hs₀ : Tendsto sqrt (𝓝 0) (𝓝 0) := by
    have hsqrt : Tendsto sqrt (𝓝 0) (𝓝 (sqrt 0)) := continuous_sqrt.continuousAt
    rwa [sqrt_zero] at hsqrt
  have hs : Tendsto sqrt (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
    hs₀.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ P : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < P := self_mem_nhdsWithin
  have ht : (fun P => trial P - ρ * P) =O[𝓝[Set.Ioi 0] 0] (fun P : ℝ => P ^ 2) := by
    refine ((gaussianAntipodalInformation_quadratic H v htop).comp_tendsto hs).congr' ?_ ?_
    · filter_upwards [hmem] with P hP
      simp only [Function.comp_apply, trial, sq_sqrt hP.le]
    · filter_upwards [hmem] with P hP
      simp only [Function.comp_apply, show (sqrt P) ^ 4 = ((sqrt P) ^ 2) ^ 2 by ring,
        sq_sqrt hP.le]
  obtain ⟨K, hK⟩ := ht.bound
  refine IsBigO.of_bound K ?_
  filter_upwards [hmem, hK] with P hP herr
  have hpower : inputPower (sqrt P • v) ≤ P := by
    rw [inputPower_smul, hv, mul_one, sq_sqrt hP.le]
  have hu := gaussianMimoCapacity_le_quadratic H hρ hP.le hH
  have hl : trial P ≤ gaussianMimoCapacity H P :=
    gaussianAntipodalInput_capacity_lower H hP.le hpower
  refine le_trans ?_ herr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hu),
    abs_of_nonpos (sub_nonpos.mpr (hl.trans hu))]
  linarith only [hl]

private theorem gaussianMimo_zero_nonneg (H : Fin r → Fin n → ℝ) :
    0 ≤ gaussianMimoCapacity H 0 := by
  let μ : ProbabilityMeasure (Fin n → ℝ) := ⟨Measure.dirac 0, inferInstance⟩
  have hμ : μ ∈ powerFeasible n 0 := by
    change (∫⁻ x, ENNReal.ofReal (inputPower x) ∂(Measure.dirac (0 : Fin n → ℝ))) ≤ ENNReal.ofReal 0
    simp [inputPower]
  have hI : gaussianMimoInformation H μ = 0 := by
    have hout (y : Fin r → Bool) : gaussianMimoOutputMass H μ y = gaussianMimoMass H 0 y :=
      integral_dirac _ _
    unfold gaussianMimoInformation
    simp only [hout]
    rw [show (∫ x, conditionalSignEntropy H x ∂μ.toMeasure) = conditionalSignEntropy H 0 from
      integral_dirac _ _]
    exact sub_self _
  simpa only [hI] using gaussianMimoInformation_le_capacity H (P := 0) le_rfl hμ

/-- Every supporting price differs from the low-power slope by at most a linear error in power. -/
theorem gaussianMimoCapacity_lowSnr_price_bounds (H : Fin r → Fin n → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ π * ρ * inputPower x)
    (v : Fin n → ℝ) (hv : inputPower v = 1)
    (htop : (∑ i, rowReadout (H i) v ^ 2) = π * ρ) :
    ∃ δ > 0, ∃ K > 0, ∀ P ∈ Ioo 0 δ, ∀ price : ℝ,
      GaussianPowerSupergradient H P price → ρ - K * P ≤ price ∧ price ≤ ρ := by
  obtain ⟨K₀, hK₀⟩ := (gaussianMimoCapacity_lowSnr_isBigO H hρ hH v hv htop).bound
  let K := max 1 K₀
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have herr : ∀ᶠ P in 𝓝[Set.Ioi (0 : ℝ)] 0,
      |gaussianMimoCapacity H P - ρ * P| ≤ K * P ^ 2 := by
    filter_upwards [hK₀] with P hP
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg P)] at hP
    exact hP.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg P))
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp herr
  refine ⟨δ / 2, div_pos hδ (by norm_num), 4 * K, mul_pos (by norm_num) hK, ?_⟩
  intro P hP price hp
  have hu := gaussianMimoCapacity_le_quadratic H hρ hP.1.le hH
  have h2 : 2 * P ∈ Ioo 0 δ := ⟨by linarith [hP.1], by linarith [hP.2]⟩
  have habs : |gaussianMimoCapacity H (2 * P) - ρ * (2 * P)| ≤ K * (2 * P) ^ 2 := hsmall h2
  have hleft := (abs_le.mp habs).1
  constructor
  · have hprice := hp (2 * P) h2.1.le
    refine (le_of_mul_le_mul_right ?_ hP.1)
    nlinarith only [hprice, hleft, hu]
  · have hprice := hp 0 le_rfl
    refine (le_of_mul_le_mul_right ?_ hP.1)
    nlinarith only [hprice, hu, gaussianMimo_zero_nonneg H]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimoCapacity_lowSnr_isBigO, ``gaussianMimoCapacity_lowSnr_price_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
