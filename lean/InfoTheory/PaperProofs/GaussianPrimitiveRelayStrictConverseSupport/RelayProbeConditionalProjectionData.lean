import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeTransportStep
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryMoments

/-! Posterior projection identities for a consecutive relay probe step. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The difference of two square-integrable vectors is square-integrable. -/
theorem integrable_square_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {X Y : Ω → V n} (hX : Measurable X) (hY : Measurable Y)
    (iX : Integrable (fun p => nsq (X p)) μ)
    (iY : Integrable (fun p => nsq (Y p)) μ) :
    Integrable (fun p => nsq (X p - Y p)) μ := by
  simp_rw [sub_eq_add_neg]
  exact integrable_square_add hX hY.neg iX (by simpa only [nsq_neg] using iY)

/-- Covariance is linear in square-integrable vectors. -/
theorem integral_dot_sub_left_of_square {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {X Y A : Ω → V n} (hX : Measurable X) (hY : Measurable Y)
    (hA : Measurable A) (iX : Integrable (fun p => nsq (X p)) μ)
    (iY : Integrable (fun p => nsq (Y p)) μ) (iA : Integrable (fun p => nsq (A p)) μ) :
    (∫ p, dot (X p - Y p) (A p) ∂μ) =
      (∫ p, dot (X p) (A p) ∂μ) - ∫ p, dot (Y p) (A p) ∂μ := by
  simp_rw [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  exact integral_sub (integrable_dot_of_square hX hA iX iA)
    (integrable_dot_of_square hY hA iY iA)

/-- The squared posterior-mean change is the error reduction. Its covariance with
the innovation is the covariance of the preceding error with that innovation. -/
theorem relayProbeTransport_projection_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {m : MeasurableSpace Ω} {n : ℕ} {μ : @Measure Ω mΩ}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {Z prev curr A : Ω → V n}
    (hZ : @Measurable Ω (V n) mΩ _ Z) (hPrev : @Measurable Ω (V n) m _ prev)
    (hCurr : @Measurable Ω (V n) m _ curr) (hA : @Measurable Ω (V n) m _ A)
    (hMean : (WithLp.toLp 2 ∘ curr : Ω → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
      μ[WithLp.toLp 2 ∘ Z | m])
    (iZ : Integrable (fun p => nsq (Z p)) μ)
    (iPrev : Integrable (fun p => nsq (Z p - prev p)) μ)
    (iCurr : Integrable (fun p => nsq (Z p - curr p)) μ)
    (iA : Integrable (fun p => nsq (A p)) μ) :
    let D (p : Ω) := curr p - prev p
    Integrable (fun p => nsq (D p)) μ ∧
      Integrable (fun p => dot (D p) (A p)) μ ∧
      (∫ p, nsq (D p) ∂μ) =
        (∫ p, nsq (Z p - prev p) ∂μ) - (∫ p, nsq (Z p - curr p) ∂μ) ∧
      (∫ p, dot (D p) (A p) ∂μ) = ∫ p, dot (Z p - prev p) (A p) ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  let D (p : Ω) := curr p - prev p
  have hPrev' : @Measurable Ω (V n) mΩ _ prev := hPrev.mono hm le_rfl
  have hCurr' : @Measurable Ω (V n) mΩ _ curr := hCurr.mono hm le_rfl
  have hA' : @Measurable Ω (V n) mΩ _ A := hA.mono hm le_rfl
  have hD : @Measurable Ω (V n) mΩ _ D := hCurr'.sub hPrev'
  have iPM : Integrable (fun p => nsq (prev p)) μ := by
    have h := integrable_square_sub hZ (hZ.sub hPrev') iZ iPrev
    exact h.congr (ae_of_all _ fun p => by
      change nsq (Z p - (Z p - prev p)) = nsq (prev p)
      rw [sub_sub_cancel])
  have iCM : Integrable (fun p => nsq (curr p)) μ := by
    have h := integrable_square_sub hZ (hZ.sub hCurr') iZ iCurr
    exact h.congr (ae_of_all _ fun p => by
      change nsq (Z p - (Z p - curr p)) = nsq (curr p)
      rw [sub_sub_cancel])
  have iD : Integrable (fun p => nsq (D p)) μ :=
    integrable_square_sub hCurr' hPrev' iCM iPM
  have hDiff :=
    relayProbeTransport_risk_difference hm hZ hCurr hPrev hMean iZ iCM iCurr iD
  have hCov := integral_dot_conditionalMean_eq hm hZ hA iZ iA hMean
  refine ⟨iD, integrable_dot_of_square hD hA' iD iA, ?_, ?_⟩
  · change (∫ p, nsq (D p) ∂μ) = _
    linarith only [hDiff]
  · change (∫ p, dot (curr p - prev p) (A p) ∂μ) = _
    rw [integral_dot_sub_left_of_square hCurr' hPrev' hA' iCM iPM iA, hCov,
      integral_dot_sub_left_of_square hZ hPrev' hA' iZ iPM iA]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
