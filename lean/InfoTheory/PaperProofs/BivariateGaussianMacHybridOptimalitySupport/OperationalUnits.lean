import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.UncodedAchievability

/-! Rescaling the operational source and noise variances. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

namespace GaussianMacCode

variable {n : ℕ}

private def scaledInput (code : GaussianMacCode n) (σ ρ : ℝ) (i : Fin 2)
    (w : MacLatents n) : MacBlock n :=
  code.encode i (σ • macSource ρ i w)

private def scaledOutput (code : GaussianMacCode n) (σ τ ρ : ℝ)
    (w : MacLatents n) : MacBlock n :=
  code.scaledInput σ ρ 0 w + code.scaledInput σ ρ 1 w + τ • w 3

def scaledPower (code : GaussianMacCode n) (σ ρ : ℝ) (i : Fin 2) : ℝ≥0∞ :=
  (∫⁻ w, ENNReal.ofReal (‖code.scaledInput σ ρ i w‖ ^ 2) ∂macLatentLaw n) / (n : ℝ≥0∞)

def scaledDistortion (code : GaussianMacCode n) (σ τ ρ : ℝ) (i : Fin 2) : ℝ≥0∞ :=
  (∫⁻ w, ENNReal.ofReal (‖σ • macSource ρ i w - code.decode i (code.scaledOutput σ τ ρ w)‖ ^ 2)
    ∂macLatentLaw n) / (n : ℝ≥0∞)

/-- Transport an encoder and its reconstructor to source and channel units
whose standard deviations are scaled by `σ` and `τ`, respectively. -/
def changeUnits (code : GaussianMacCode n) (σ τ : ℝ) : GaussianMacCode n where
  encode i x := τ • code.encode i (σ⁻¹ • x)
  decode i y := σ • code.decode i (τ⁻¹ • y)
  measurable_encode i := ((code.measurable_encode i).comp (measurable_id.const_smul σ⁻¹)).const_smul τ
  measurable_decode i := ((code.measurable_decode i).comp (measurable_id.const_smul τ⁻¹)).const_smul σ

private theorem changeUnits_cancel (code : GaussianMacCode n) {σ τ : ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) : (code.changeUnits σ τ).changeUnits σ⁻¹ τ⁻¹ = code := by
  cases code
  simp [changeUnits, smul_smul, hσ, hτ]

private theorem changeUnits_input (code : GaussianMacCode n) {σ : ℝ} (hσ : σ ≠ 0) (τ ρ : ℝ)
    (i : Fin 2) (w : MacLatents n) :
    (code.changeUnits σ τ).scaledInput σ ρ i w = τ • code.input ρ i w := by
  simp [scaledInput, changeUnits, input, smul_smul, hσ]

private theorem changeUnits_output (code : GaussianMacCode n) {σ : ℝ} (hσ : σ ≠ 0) (τ ρ : ℝ)
    (w : MacLatents n) :
    (code.changeUnits σ τ).scaledOutput σ τ ρ w = τ • code.output ρ w := by
  simp only [scaledOutput, changeUnits_input code hσ, output, smul_add]

private theorem squaredNorm_scale (c : ℝ) (x : MacBlock n) :
    ENNReal.ofReal (‖c • x‖ ^ 2) = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg c)]

theorem changeUnits_power (code : GaussianMacCode n) {σ : ℝ} (hσ : σ ≠ 0) (τ ρ : ℝ) (i : Fin 2) :
    (code.changeUnits σ τ).scaledPower σ ρ i = ENNReal.ofReal (τ ^ 2) * code.power ρ i := by
  simp only [scaledPower, power, changeUnits_input code hσ, squaredNorm_scale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem changeUnits_distortion (code : GaussianMacCode n) {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (ρ : ℝ) (i : Fin 2) :
    (code.changeUnits σ τ).scaledDistortion σ τ ρ i = ENNReal.ofReal (σ ^ 2) * code.distortion ρ i := by
  have hError (w : MacLatents n) :
      σ • macSource ρ i w - (code.changeUnits σ τ).decode i
        ((code.changeUnits σ τ).scaledOutput σ τ ρ w) =
      σ • (macSource ρ i w - code.decode i (code.output ρ w)) := by
    rw [changeUnits_output code hσ, smul_sub]
    simp [changeUnits, smul_smul, hτ]
  simp only [scaledDistortion, distortion, hError, squaredNorm_scale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

end GaussianMacCode

/-- The same code criterion as in normalized units, evaluated on source
standard deviation `σ` and independent channel noise standard deviation `τ`. -/
def MacScaledDistortionsAchievable (σ τ ρ P : ℝ) (D : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ D i) ∧ ∃ code : ∀ n : ℕ, GaussianMacCode n,
    (∀ n, 0 < n → ∀ i, (code n).scaledPower σ ρ i ≤ ENNReal.ofReal P) ∧
    ∀ i ε, 0 < ε → ∀ᶠ n in atTop, (code n).scaledDistortion σ τ ρ i ≤ ENNReal.ofReal (D i + ε)

private theorem ofReal_scale_le_iff {r x : ℝ} (hr : 0 < r) {v : ℝ≥0∞} :
    ENNReal.ofReal r * v ≤ ENNReal.ofReal (r * x) ↔ v ≤ ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul hr.le]
  have hne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  constructor
  · intro h
    have h' : (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r * v) ≤
        (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r * ENNReal.ofReal x) := by gcongr
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul, one_mul] at h'
  · intro h
    gcongr

theorem macScaledDistortionsAchievable_iff {σ τ ρ P : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (D : Fin 2 → ℝ) : MacScaledDistortionsAchievable σ τ ρ P D ↔
      MacDistortionsAchievable ρ (P / τ ^ 2) (fun i => D i / σ ^ 2) := by
  have hs : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have ht : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hp : τ ^ 2 * (P / τ ^ 2) = P := mul_div_cancel₀ _ ht.ne'
  constructor
  · rintro ⟨hD, code, hPower, hDist⟩
    let normalized n := (code n).changeUnits σ⁻¹ τ⁻¹
    have hCode (n : ℕ) : (normalized n).changeUnits σ τ = code n := by
      simpa only [normalized, inv_inv] using
        (code n).changeUnits_cancel (inv_ne_zero hσ.ne') (inv_ne_zero hτ.ne')
    refine ⟨fun i => div_nonneg (hD i) hs.le, normalized, ?_, ?_⟩
    · intro n hn i
      apply (ofReal_scale_le_iff ht).mp
      rw [hp, ← (normalized n).changeUnits_power hσ.ne' τ ρ i, hCode]
      exact hPower n hn i
    · intro i ε hε
      filter_upwards [hDist i (σ ^ 2 * ε) (mul_pos hs hε)] with n hn
      apply (ofReal_scale_le_iff hs).mp
      rw [mul_add, mul_div_cancel₀ _ hs.ne', ← (normalized n).changeUnits_distortion hσ.ne' hτ.ne' ρ i,
        hCode]
      exact hn
  · rintro ⟨hD, code, hPower, hDist⟩
    refine ⟨?_, fun n => (code n).changeUnits σ τ, ?_, ?_⟩
    · intro i
      have h := mul_nonneg hs.le (hD i)
      rwa [mul_div_cancel₀ _ hs.ne'] at h
    · intro n hn i
      rw [(code n).changeUnits_power hσ.ne', ← hp]
      exact (ofReal_scale_le_iff ht).mpr (hPower n hn i)
    · intro i ε hε
      filter_upwards [hDist i (ε / σ ^ 2) (div_pos hε hs)] with n hn
      rw [(code n).changeUnits_distortion hσ.ne' hτ.ne']
      have hTarget : σ ^ 2 * (D i / σ ^ 2 + ε / σ ^ 2) = D i + ε := by
        rw [mul_add, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
      rw [← hTarget]
      exact (ofReal_scale_le_iff hs).mpr hn

def macScaledOptimalDistortion (σ τ ρ P : ℝ) : ℝ :=
  sInf {D | MacScaledDistortionsAchievable σ τ ρ P (fun _ => D)}

theorem macScaledOptimalDistortion_eq {σ τ ρ P : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hP : 0 ≤ P) :
    macScaledOptimalDistortion σ τ ρ P = σ ^ 2 * macOptimalDistortion ρ (P / τ ^ 2) := by
  let S := {D | MacDistortionsAchievable ρ (P / τ ^ 2) (fun _ => D)}
  have hs : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hImage : {D | MacScaledDistortionsAchievable σ τ ρ P (fun _ => D)} =
      (fun D : ℝ => σ ^ 2 * D) '' S := by
    ext D
    change MacScaledDistortionsAchievable σ τ ρ P (fun _ => D) ↔ ∃ d ∈ S, σ ^ 2 * d = D
    rw [macScaledDistortionsAchievable_iff hσ hτ]
    constructor
    · exact fun h => ⟨D / σ ^ 2, h, mul_div_cancel₀ _ hs.ne'⟩
    · rintro ⟨d, hd, rfl⟩
      change MacDistortionsAchievable ρ (P / τ ^ 2) (fun _ => d) at hd
      simpa only [mul_div_cancel_left₀ _ hs.ne'] using hd
  have hS : S.Nonempty := ⟨_, uncodedMac_distortions_achievable hρ hρ₁ (by positivity)⟩
  have hB : BddBelow S := ⟨0, fun _ h => h.1 0⟩
  unfold macScaledOptimalDistortion macOptimalDistortion
  rw [hImage]
  exact ((isGLB_csInf hS hB).mul_left hs.le).csInf_eq (hS.image _)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
