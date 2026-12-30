import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationDivergence

/-! The conditional transport cost of one Gaussian probe innovation. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The conditional Gaussian transport inequality gives an integrable squared
coupling cost bounded by twice the integrated conditional divergence. -/
theorem conditionalGaussianT2_integrated_cost {F : Type} [MeasurableSpace F] {n : ℕ}
    (hCT : ConditionalGaussianT2)
    (ρ : Measure F) [IsProbabilityMeasure ρ] (χ : Kernel F (V n)) [IsMarkovKernel χ]
    (hFin : (∫⁻ f, klDiv (χ f) (gam n 1) ∂ρ) ≠ ⊤) :
    ∃ (η : Kernel (F × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ f ∂ρ, (χ f).bind (fun a => η (f, a)) = gam n 1) ∧
      let J := (ρ ⊗ₘ χ) ⊗ₘ η
      Integrable (fun p => nsq (p.1.2 - p.2)) J ∧
      (∫ p, nsq (p.1.2 - p.2) ∂J) ≤ 2 * (∫⁻ f, klDiv (χ f) (gam n 1) ∂ρ).toReal := by
  let D := ∫⁻ f, klDiv (χ f) (gam n 1) ∂ρ
  obtain ⟨η, hη, hLaw, hCost⟩ := hCT n F ρ χ hFin
  let J := (ρ ⊗ₘ χ) ⊗ₘ η
  let L (p : (F × V n) × V n) := nsq (p.1.2 - p.2)
  have hL : Measurable L :=
    measurable_nsq.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hEq : (∫⁻ p, ENNReal.ofReal (L p) ∂J) =
      ∫⁻ f, ∫⁻ a, ∫⁻ g, ENNReal.ofReal (nsq (a - g)) ∂(η (f, a)) ∂(χ f) ∂ρ := by
    change (∫⁻ p, ENNReal.ofReal (L p) ∂((ρ ⊗ₘ χ) ⊗ₘ η)) = _
    rw [Measure.lintegral_compProd hL.ennreal_ofReal,
      Measure.lintegral_compProd hL.ennreal_ofReal.lintegral_kernel_prod_right']
  have hCostJoint : (∫⁻ p, ENNReal.ofReal (L p) ∂J) ≤ 2 * D := by
    rw [hEq]
    exact hCost
  have hRight : 2 * D ≠ ⊤ := ENNReal.mul_ne_top (by simp) hFin
  have hLeft : (∫⁻ p, ENNReal.ofReal (L p) ∂J) ≠ ⊤ := ne_top_of_le_ne_top hRight hCostJoint
  have hNonneg : 0 ≤ᵐ[J] L := ae_of_all _ fun _ => nsq_nonneg _
  have hInt : Integrable L J :=
    (lintegral_ofReal_ne_top_iff_integrable hL.aestronglyMeasurable hNonneg).1 hLeft
  have hRealCost : (∫ p, L p ∂J) ≤ 2 * D.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hNonneg hL.aestronglyMeasurable]
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hRight hCostJoint
  exact ⟨η, hη, hLaw, hInt, hRealCost⟩

/-- If the information increment dominates the square of the probe coefficient
times the updated risk, conditional Gaussian transport couples the innovation
with a standard draw at the risk decrement cost. -/
theorem relayProbeInnovation_transport_cost {F : Type} [MeasurableSpace F] {n : ℕ}
    (hCT : ConditionalGaussianT2) (hn : 0 < n)
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) {u : ℝ} (hu : 0 ≤ u)
    (hSq : ∀ᵐ f ∂ρ, Integrable (fun z => nsq (z - m f)) (κ f))
    (hRisk : Integrable (fun f => ∫ z, nsq (z - m f) ∂(κ f)) ρ)
    (hI : Integrable (fun f => awgnMI ((κ f).map (fun z => z - m f)) (u ^ 2)) ρ)
    {mPrev mCurr : ℝ}
    (hPrev : (1 / (n : ℝ)) * (∫ f, ∫ z, nsq (z - m f) ∂(κ f) ∂ρ) = mPrev)
    (hCurr : u ^ 2 * mCurr ≤
      (2 / (n : ℝ)) * (∫ f, awgnMI ((κ f).map (fun z => z - m f)) (u ^ 2) ∂ρ)) :
    let χ := relayProbeInnovationKernel κ m u
    ∃ (η : Kernel (F × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ f ∂ρ, (χ f).bind (fun a => η (f, a)) = gam n 1) ∧
      let J := (ρ ⊗ₘ χ) ⊗ₘ η
      Integrable (fun p => nsq (p.1.2 - p.2)) J ∧
      (1 / (n : ℝ)) * (∫ p, nsq (p.1.2 - p.2) ∂J) ≤ u ^ 2 * (mPrev - mCurr) := by
  let χ := relayProbeInnovationKernel κ m u
  let D := ∫⁻ f, klDiv (χ f) (gam n 1) ∂ρ
  let r (f : F) := ∫ z, nsq (z - m f) ∂(κ f)
  let I (f : F) := awgnMI ((κ f).map (fun z => z - m f)) (u ^ 2)
  haveI : IsMarkovKernel χ := relayProbeInnovationKernel_isMarkov κ hm u
  obtain ⟨hFin, hD⟩ := relayProbeInnovation_integrated_divergence ρ κ hm hu hSq hRisk hI
  obtain ⟨η, hη, hLaw, hInt, hRealCost⟩ := conditionalGaussianT2_integrated_cost hCT ρ χ hFin
  let J := (ρ ⊗ₘ χ) ⊗ₘ η
  let L (p : (F × V n) × V n) := nsq (p.1.2 - p.2)
  refine ⟨η, hη, hLaw, hInt, ?_⟩
  change (1 / (n : ℝ)) * (∫ p, L p ∂J) ≤ _
  calc
    _ ≤ (1 / (n : ℝ)) * (2 * D.toReal) :=
      mul_le_mul_of_nonneg_left hRealCost (one_div_nonneg.mpr (Nat.cast_nonneg n))
    _ = u ^ 2 * mPrev - (2 / (n : ℝ)) * (∫ f, I f ∂ρ) := by
      change D.toReal = (u ^ 2 / 2) * (∫ f, r f ∂ρ) - ∫ f, I f ∂ρ at hD
      change (1 / (n : ℝ)) * (∫ f, r f ∂ρ) = mPrev at hPrev
      rw [hD, ← hPrev]
      ring
    _ ≤ _ := by
      change u ^ 2 * mCurr ≤ (2 / (n : ℝ)) * (∫ f, I f ∂ρ) at hCurr
      rw [mul_sub]
      exact sub_le_sub_left hCurr _

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
