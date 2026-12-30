import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianBlockEnergy
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianSourceModes

/-! The finite-length uncoded scheme in the normalized Gaussian MAC model. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

private def uncodedGain (ρ p : ℝ) : ℝ := Real.sqrt p * a ρ / T ρ p

/-- Each encoder sends a scaled source block. Both reconstructors use the
linear estimate from the shared received block. -/
def uncodedMacCode (n : ℕ) (ρ p : ℝ) : GaussianMacCode n where
  encode _ s := Real.sqrt p • s
  decode _ y := uncodedGain ρ p • y
  measurable_encode _ := by fun_prop
  measurable_decode _ := by fun_prop

private theorem macLinear_scale {n : ℕ} (r : ℝ) (c : Fin 4 → ℝ) (z : MacLatents n) :
    r • macLinear c z = macLinear (fun i => r * c i) z := by
  simp [macLinear_apply, Finset.smul_sum, mul_smul]

private theorem macLinear_add_weights {n : ℕ} (c d : Fin 4 → ℝ) (z : MacLatents n) :
    macLinear c z + macLinear d z = macLinear (fun i => c i + d i) z := by
  simp [macLinear_apply, add_smul, Finset.sum_add_distrib]

private theorem macLinear_sub_weights {n : ℕ} (c d : Fin 4 → ℝ) (z : MacLatents n) :
    macLinear c z - macLinear d z = macLinear (fun i => c i - d i) z := by
  simp [macLinear_apply, sub_smul, Finset.sum_sub_distrib]

private def noiseWeights : Fin 4 → ℝ := ![0, 0, 0, 1]

private theorem noise_eq_linear {n : ℕ} (z : MacLatents n) : z 3 = macLinear noiseWeights z := by
  simp [macLinear_apply, noiseWeights, Fin.sum_univ_succ]

private def uncodedInputWeights (ρ p : ℝ) (i : Fin 2) (j : Fin 4) : ℝ :=
  Real.sqrt p * macSourceWeights ρ i j

private theorem uncoded_input_eq_linear {n : ℕ} (ρ p : ℝ) (i : Fin 2) (z : MacLatents n) :
    (uncodedMacCode n ρ p).input ρ i z = macLinear (uncodedInputWeights ρ p i) z := by
  simp only [GaussianMacCode.input, uncodedMacCode, macSource_eq_linear, macLinear_scale]
  rfl

private def uncodedOutputWeights (ρ p : ℝ) (j : Fin 4) : ℝ :=
  uncodedInputWeights ρ p 0 j + uncodedInputWeights ρ p 1 j + noiseWeights j

private theorem uncoded_output_eq_linear {n : ℕ} (ρ p : ℝ) (z : MacLatents n) :
    (uncodedMacCode n ρ p).output ρ z = macLinear (uncodedOutputWeights ρ p) z := by
  simp only [GaussianMacCode.output, uncoded_input_eq_linear, noise_eq_linear,
    macLinear_add_weights]
  rfl

private def uncodedErrorWeights (ρ p : ℝ) (i : Fin 2) (j : Fin 4) : ℝ :=
  macSourceWeights ρ i j - uncodedGain ρ p * uncodedOutputWeights ρ p j

private theorem uncoded_error_eq_linear {n : ℕ} (ρ p : ℝ) (i : Fin 2) (z : MacLatents n) :
    macSource ρ i z - (uncodedMacCode n ρ p).decode i ((uncodedMacCode n ρ p).output ρ z) =
      macLinear (uncodedErrorWeights ρ p i) z := by
  change macSource ρ i z - uncodedGain ρ p • (uncodedMacCode n ρ p).output ρ z = _
  rw [uncoded_output_eq_linear, macSource_eq_linear, macLinear_scale, macLinear_sub_weights]
  rfl

private theorem uncoded_error_energy {ρ p : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hp : 0 ≤ p)
    (i : Fin 2) : ∑ j, uncodedErrorWeights ρ p i j ^ 2 = (1 + a ρ * b ρ * p) / T ρ p := by
  let x := Real.sqrt p
  let g := uncodedGain ρ p
  have hb : 0 ≤ b ρ := by unfold b; linarith
  have hT : 0 < T ρ p := by unfold T a; positivity
  have hGain : g * T ρ p = x * a ρ := by
    exact div_mul_cancel₀ _ hT.ne'
  have hSquares : ∑ j, uncodedErrorWeights ρ p i j ^ 2 =
      (Real.sqrt ρ * (1 - 2*g*x)) ^ 2 + (Real.sqrt (b ρ) * (1-g*x)) ^ 2 +
        (Real.sqrt (b ρ) * (g*x)) ^ 2 + g ^ 2 := by
    fin_cases i <;>
      simp [uncodedErrorWeights, uncodedOutputWeights, uncodedInputWeights,
        macSourceWeights, macPrivateIndex, noiseWeights, Fin.sum_univ_succ, x, g] <;> ring
  have hx : x ^ 2 = p := Real.sq_sqrt hp
  calc
    _ = 1 - 2 * a ρ * x * g + g ^ 2 * T ρ p := by
      rw [hSquares, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h₀, Real.sq_sqrt hb, ← hx]
      unfold T a b
      ring
    _ = 1 - a ρ * x * g := by
      rw [pow_two, mul_assoc g g (T ρ p), hGain]
      ring
    _ = (1 + a ρ * b ρ * p) / T ρ p := by
      change 1 - a ρ * x * (x * a ρ / T ρ p) = _
      field_simp [hT.ne']
      rw [← hx]
      unfold T a b
      ring

theorem uncodedMacCode_power {n : ℕ} (hn : 0 < n) {ρ p : ℝ}
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hp : 0 ≤ p) (i : Fin 2) :
    (uncodedMacCode n ρ p).power ρ i = ENNReal.ofReal p := by
  simp only [GaussianMacCode.power, uncoded_input_eq_linear]
  rw [macLinear_average_energy hn]
  congr 1
  have hb : 0 ≤ b ρ := by unfold b; linarith
  fin_cases i <;>
    simp [uncodedInputWeights, macSourceWeights, macPrivateIndex, Fin.sum_univ_succ,
      mul_pow, Real.sq_sqrt hp, Real.sq_sqrt h₀, Real.sq_sqrt hb] <;> simp [b] <;> ring

theorem uncodedMacCode_distortion {n : ℕ} (hn : 0 < n) {ρ p : ℝ}
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hp : 0 ≤ p) (i : Fin 2) :
    (uncodedMacCode n ρ p).distortion ρ i = ENNReal.ofReal ((1 + a ρ * b ρ * p) / T ρ p) := by
  simp only [GaussianMacCode.distortion, uncoded_error_eq_linear]
  rw [macLinear_average_energy hn, uncoded_error_energy h₀ h₁ hp]

theorem uncodedMac_distortions_achievable {ρ p : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hp : 0 ≤ p) :
    MacDistortionsAchievable ρ p (fun _ => (1 + a ρ * b ρ * p) / T ρ p) := by
  have hD : 0 ≤ (1 + a ρ * b ρ * p) / T ρ p := by
    have hb : 0 ≤ b ρ := by unfold b; linarith
    unfold T a
    positivity
  refine ⟨fun _ => hD, fun n => uncodedMacCode n ρ p, ?_, ?_⟩
  · intro n hn i
    exact (uncodedMacCode_power hn h₀ h₁ hp i).le
  · intro i ε hε
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [uncodedMacCode_distortion hn h₀ h₁ hp]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le)

theorem macOptimalDistortion_le_uncoded {ρ p : ℝ}
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hp : 0 ≤ p) :
    macOptimalDistortion ρ p ≤ (1 + a ρ * b ρ * p) / T ρ p :=
  macOptimalDistortion_le (uncodedMac_distortions_achievable h₀ h₁ hp)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
