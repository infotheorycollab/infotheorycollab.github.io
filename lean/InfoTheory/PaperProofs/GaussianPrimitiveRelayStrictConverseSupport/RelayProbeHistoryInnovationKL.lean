import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryInnovationInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationDensity
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationPower
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryZero

/-! Exact divergence of the next innovation in a finite Gaussian history. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- In a single relay cell, the innovation divergence is the centered input power
minus the difference of the accumulated mutual informations. -/
theorem relayProbeHistory_innovation_kl_eq {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 ≤ u)
    {m : (Fin j → V n) → V n} (hm : Measurable m)
    (hSq : Integrable (nsq : V n → ℝ) μ)
    (hCentered : Integrable (fun p : (Fin j → V n) × V n => nsq (p.2 - m p.1))
      ((relayProbeHistoryJoint j μ u).map Prod.swap)) :
    let t := (j : ℝ) * u ^ 2
    let t' := ((j + 1 : ℕ) : ℝ) * u ^ 2
    let P := relayProbeHistoryJoint j μ u
    let Q := P.map Prod.swap
    let ρ := P.map Prod.snd
    let K := relayProbeInnovationKernel (relayProbeHistoryPosterior μ t) m u
    let D := ∫⁻ f, klDiv (K f) (gam n 1) ∂ρ
    D ≠ ⊤ ∧ D.toReal =
      (u ^ 2 / 2) * (∫ p, nsq (p.2 - m p.1) ∂Q) - (awgnMI μ t' - awgnMI μ t) := by
  let t := (j : ℝ) * u ^ 2
  let t' := ((j + 1 : ℕ) : ℝ) * u ^ 2
  let P := relayProbeHistoryJoint j μ u
  let P' := relayProbeHistoryJoint (j + 1) μ u
  let Q := P.map Prod.swap
  let ρ := P.map Prod.snd
  let κ := relayProbeHistoryPosterior (j := j) μ t
  let K := relayProbeInnovationKernel κ m u
  let γ := gam n 1
  let X (p : (Fin j → V n) × V n) := u • (p.2 - m p.1)
  let T (p : ((Fin j → V n) × V n) × V n) := (p.1, X p.1 + p.2)
  let R (p : ((Fin j → V n) × V n) × V n) := (p.1.1, p.2)
  let J := (Q.prod γ).map T
  let D := ∫⁻ f, klDiv (K f) γ ∂ρ
  let I₀ := klDiv P (μ.prod ρ)
  let I₁ := klDiv P' (μ.prod (P'.map Prod.snd))
  have hT0 : Real.sqrt t = Real.sqrt (j : ℝ) * u := relayProbeHistory_sqrt_snr j hu
  have hT1 : Real.sqrt t' = Real.sqrt ((j + 1 : ℕ) : ℝ) * u :=
    relayProbeHistory_sqrt_snr (j + 1) hu
  have hPos : 0 < j + 1 := Nat.succ_pos j
  have hI0 : I₀ = klDiv (awgnJoint μ t) (μ.prod (awgnMarg μ t)) := by
    by_cases hj : 0 < j
    · exact relayProbeHistory_information_eq hj μ hT0
    · have hj0 : j = 0 := Nat.eq_zero_of_not_pos hj
      have ht0 : t = 0 := by simp [t, hj0]
      have hEmpty : I₀ = 0 := by
        change klDiv (relayProbeHistoryJoint j μ u) (μ.prod ((relayProbeHistoryJoint j μ u).map Prod.snd)) = 0
        rw [hj0]
        exact relayProbeHistory_information_zero μ u
      rw [hEmpty, ht0, awgnJoint_zero, awgnMarg_zero, klDiv_self]
  have hI1 := relayProbeHistory_information_eq hPos μ hT1
  have hFin0 : I₀ ≠ ⊤ := by rw [show I₀ = _ from hI0]; exact awgnMI_ne_top μ hSq t
  have hFin1 : I₁ ≠ ⊤ := by rw [show I₁ = _ from hI1]; exact awgnMI_ne_top μ hSq t'
  have hVal0 : I₀.toReal = awgnMI μ t := congrArg ENNReal.toReal hI0
  have hVal1 : I₁.toReal = awgnMI μ t' := congrArg ENNReal.toReal hI1
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hQ : Q = ρ ⊗ₘ κ := by
    change (relayProbeHistoryJoint j μ u).map Prod.swap =
      ((relayProbeHistoryJoint j μ u).map Prod.snd) ⊗ₘ relayProbeHistoryPosterior μ t
    exact relayProbeHistoryJoint_swap_eq_posterior_all μ hu
  have hX : Measurable X := ((measurable_const (a := u)).smul
    (measurable_snd.sub (hm.comp measurable_fst)))
  have hSqX : Integrable (fun p => nsq (X p)) Q := by
    simp_rw [X, nsq_smul]
    exact hCentered.const_mul _
  obtain ⟨hJF, hJV⟩ := gaussian_fresh_output_joint_kl hX hSqX
  have hJM : J.map R = ρ ⊗ₘ K := by
    have hR : Measurable R := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hT : Measurable T := measurable_fst.prodMk ((hX.comp measurable_fst).add measurable_snd)
    change ((Q.prod γ).map T).map R = _
    rw [Measure.map_map hR hT, hQ]
    exact relayProbeInnovation_jointLaw ρ κ hm u
  have hKL : klDiv (J.map R) (ρ.prod γ) = D := by
    rw [hJM]
    exact relayProbeInnovation_joint_kl_eq_lintegral ρ κ hm hu
  have hSum := relayProbeHistory_information_increment_kl μ u hm
  change I₀ + klDiv J (Q.prod γ) = klDiv (J.map R) (ρ.prod γ) + I₁ at hSum
  rw [hKL] at hSum
  change klDiv J (Q.prod γ) ≠ ⊤ at hJF
  have hDF : D ≠ ⊤ := by
    intro hTop
    exact ENNReal.add_ne_top.2 ⟨hFin0, hJF⟩ (hSum.trans (by simp [hTop]))
  refine ⟨hDF, ?_⟩
  have hEq := congrArg ENNReal.toReal hSum
  rw [ENNReal.toReal_add hFin0 hJF, ENNReal.toReal_add hDF hFin1, hVal0, hVal1] at hEq
  change (klDiv J (Q.prod γ)).toReal = _ at hJV
  rw [hJV] at hEq
  have hSignal : (∫ p, nsq (X p) ∂Q) / 2 =
      (u ^ 2 / 2) * ∫ p, nsq (p.2 - m p.1) ∂Q := by
    simp_rw [X, nsq_smul]
    rw [integral_const_mul]
    ring
  rw [hSignal] at hEq
  linarith

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
