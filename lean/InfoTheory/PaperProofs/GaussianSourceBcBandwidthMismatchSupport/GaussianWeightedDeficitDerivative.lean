import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrHessian
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianChannelMmse
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianFrobeniusBound

/-! The weighted MMSE deficit derivative for the actual Gaussian observations. -/

noncomputable section

open MeasureTheory Matrix Filter
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The channel MMSE deficit of the actual finite Gaussian code. -/
def dualSnrChannelMmseDeficit {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) : ℝ :=
  ((n : ℝ) / (k : ℝ)) / (1 + s) - dualSnrChannelMmse code t s

theorem dualSnrChannelDeviation_bracket_eq {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) (t s : ℝ) :
    let μ := dualSnrMeasure code
    frobBracket μ k (dualSnrChannelDeviation code t s) =
      ((n : ℝ) / (k : ℝ)) - 2 * (1 + s) * dualSnrChannelMmse code t s +
        (1 + s) ^ 2 * frobBracket μ k (dualSnrChannelCovariance code t s) := by
  intro μ
  let B := dualSnrChannelCovariance code t s
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hPoint : ∀ᵐ ω ∂μ, frobNormSq (dualSnrChannelDeviation code t s ω) =
      (1 + s) ^ 2 * frobNormSq (B ω) - 2 * (1 + s) * (B ω).trace + (n : ℝ) := by
    filter_upwards [dualSnrCovarianceBlock_posSemidef code t s] with ω h
    have hSym : (B ω).IsSymm := posSemidef_isSymm (h.submatrix Sum.inr)
    exact frobNormSq_Bdev hSym s
  have hG := dualSnrStrongOutput_coord_memLp_of_radiallyBounded code hρ 4 (by norm_num)
  have hTrace : Integrable (fun ω => (B ω).trace) μ :=
    integrable_finsetSum _ fun i _ =>
      (conditionalCrossCovariance_entry_memLp (dualSnrSigma code t s) i i (hG i) (hG i)).integrable
        (by norm_num)
  have hFrob : Integrable (fun ω => frobNormSq (B ω)) μ := (dualSnrCovariance_integrability code hρ t s).2.2.1
  have h₁ := hFrob.const_mul ((1 + s) ^ 2)
  have h₂ := hTrace.const_mul (2 * (1 + s))
  unfold frobBracket dualSnrChannelMmse
  change (∫ ω, frobNormSq (dualSnrChannelDeviation code t s ω) ∂μ) / (k : ℝ) = _
  have hDifference : Integrable
      (fun ω => (1 + s) ^ 2 * frobNormSq (B ω) - 2 * (1 + s) * (B ω).trace) μ :=
    h₁.sub h₂
  rw [integral_congr_ae hPoint, integral_add hDifference (integrable_const _),
    integral_sub (f := fun ω => (1 + s) ^ 2 * frobNormSq (B ω))
      (g := fun ω => 2 * (1 + s) * (B ω).trace) h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  field_simp [Nat.cast_ne_zero.mpr hk.ne']
  <;> ring

/-- The pointwise derivative feeding the weighted integral in Theorem 1(a)
is exactly the channel covariance deficit for the actual code. -/
theorem hasDerivAt_dualSnrWeightedChannelMmseDeficit {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun r => (1 + r) ^ 2 * dualSnrChannelMmseDeficit code t r)
      (frobBracket (dualSnrMeasure code) k (dualSnrChannelDeviation code t s)) s := by
  let b := (n : ℝ) / (k : ℝ)
  have hB := (dualSnrMmse_derivative_identities code hP hN hρ ht hs).2.2
  have hLin : HasDerivAt (fun r : ℝ => 1 + r) 1 s :=
    (hasDerivAt_id s).const_add (1 : ℝ)
  have hLin' : HasDerivAt (fun r : ℝ => b * (1 + r)) b s := by simpa using hLin.const_mul b
  have hSquare : HasDerivAt (fun r : ℝ => (1 + r) ^ 2) (2 * (1 + s)) s := by
    simpa using hLin.fun_pow 2
  have h := hLin'.sub (hSquare.mul hB)
  rw [dualSnrChannelDeviation_bracket_eq code hk hρ t s]
  have hRewrite : (fun r => b * (1 + r) - (1 + r) ^ 2 * dualSnrChannelMmse code t r) =ᶠ[𝓝 s]
      (fun r => (1 + r) ^ 2 * dualSnrChannelMmseDeficit code t r) := by
    filter_upwards [eventually_gt_nhds hs] with r hr
    unfold dualSnrChannelMmseDeficit
    have hNonzero : 1 + r ≠ 0 := by linarith
    change b * (1 + r) - (1 + r) ^ 2 * dualSnrChannelMmse code t r =
      (1 + r) ^ 2 * (b / (1 + r) - dualSnrChannelMmse code t r)
    field_simp [hNonzero]
    <;> ring
  convert h.congr_of_eventuallyEq hRewrite.symm using 1
  dsimp only [b]
  ring

/-- The derivative of the once-weighted MMSE deficit gives the difference
of the two integrands in Theorem 1(a). -/
theorem hasDerivAt_dualSnrFirstWeightedChannelMmseDeficit {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun r => (1 + r) * dualSnrChannelMmseDeficit code t r)
      (frobBracket (dualSnrMeasure code) k (dualSnrChannelDeviation code t s) / (1 + s) -
        dualSnrChannelMmseDeficit code t s) s := by
  have h₀ : 1 + s ≠ 0 := by linarith
  have hSq := hasDerivAt_dualSnrWeightedChannelMmseDeficit code hk hP hN hρ ht hs
  have hLin : HasDerivAt (fun r : ℝ => 1 + r) 1 s :=
    (hasDerivAt_id s).const_add (1 : ℝ)
  have hInv : HasDerivAt (fun r : ℝ => (1 + r)⁻¹) (-1 / (1 + s) ^ 2) s := hLin.inv h₀
  have hAll := hSq.mul hInv
  have hRewrite : (fun r => ((1 + r) ^ 2 * dualSnrChannelMmseDeficit code t r) * (1 + r)⁻¹) =ᶠ[𝓝 s]
      (fun r => (1 + r) * dualSnrChannelMmseDeficit code t r) := by
    filter_upwards [eventually_gt_nhds hs] with r hr
    have h₀ : 1 + r ≠ 0 := by linarith
    field_simp [h₀]
    <;> ring
  convert hAll.congr_of_eventuallyEq hRewrite.symm using 1
  field_simp [h₀]
  <;> ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
