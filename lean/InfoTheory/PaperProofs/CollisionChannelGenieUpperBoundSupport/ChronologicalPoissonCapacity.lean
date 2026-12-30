import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ChronologicalPoissonArrivals
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialCertificate0551

/-! Capacity of independently marked chronological Poisson arrivals. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω Υ Ξ η : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ] [MeasurableSpace Ξ]
  [MeasurableSpace η]

/-- The positive-rate CRA arrival model uses chronological Poisson times
and i.i.d. private marks independent of those times. The Poisson count law
and common seed independence are already fields of the actual run. -/
def SeededPacketRealization.chronologicalArrivalModel {P : Measure Ω}
    {rate : ℝ≥0} {H : Ω → PacketHistory ℕ}
    (R : SeededPacketRealization P rate H Υ Ξ η) : Prop :=
  let Q := P.map R.sample
  ∃ ρ : Measure η, IsProbabilityMeasure ρ ∧
    (∀ᵐ x ∂Q, Monotone (fun k => R.field.arrival k x)) ∧
    (∀ T : ℕ, 0 < T → ConditionalArrivalOrderStatistics Q R.field T) ∧
    IndepFun (fun x k => R.field.arrival k x) (fun x k => R.field.mark k x) Q ∧
    iIndepFun R.field.mark Q ∧ (∀ k, HasLaw (R.field.mark k) ρ Q)

/-- A drift certificate bounds each stability capacity of the chronological
Poisson CRA model. The private mark law can vary with the policy. -/
theorem chronological_cra_capacity_le (P : Measure Ω) [IsProbabilityMeasure P]
    (permits : ℝ≥0 → (Ω → PacketHistory ℕ) → Prop)
    (run : ∀ rate H, permits rate H → SeededPacketRealization P rate H Υ Ξ η)
    (hmodel : ∀ r H (hp : permits r H), 0 < r → (run r H hp).chronologicalArrivalModel)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hψ₁ : ∀ x, 0 ≤ x → 0 ≤ ψ₁ x) (hψ₂ : ∀ x, 0 ≤ x → 0 ≤ ψ₂ x)
    (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (hG₁ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hG₂ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gTwoCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0) :
    sSup (packetRatesWithStability permits (PacketHistory.backlogStable P)) ≤ c ∧
      sSup (packetRatesWithStability permits (PacketHistory.finiteCesaroMeanDelay P)) ≤ c := by
  apply seeded_packet_capacity_le_of_actual_throughput P permits run hc
  intro rate H hp T hT
  let R := run rate H hp
  have hfixed (u : Υ) : (∫ x, (R.successes T (u, x) : ℝ) ∂(P.map R.sample)) ≤ c * T := by
    by_cases hr : 0 < rate
    · obtain ⟨ρ, hρ, hmono, hstats, hindep, hIID, hmark⟩ := hmodel rate H hp hr
      let _ : IsProbabilityMeasure ρ := hρ
      let _ : IsProbabilityMeasure (P.map R.sample) :=
        (Measure.isProbabilityMeasure_map_iff R.measurable_sample.aemeasurable).mpr inferInstance
      let window := ChronologicalPacketWindow.ofArrivalModel (P.map R.sample) R.field rate hr ρ T
        hmono (R.count_law (T + 1)) (hstats T hT) hindep hIID hmark
      exact R.fixedSeed_chronological_cap ρ hr T u window
        c β ψ₁ ψ₂ hc hc₁ hβ hβ₁ hψ₁ hψ₂ hψ hF hG₁ hG₂
    · have hz : rate = 0 := le_antisymm (le_of_not_gt hr) bot_le
      subst rate
      rw [R.fixedSeed_success_integral_zero T u]
      positivity
  simpa only [R.delivery_count T] using (R.delivery_throughput T c hfixed).2

/-- The printed 0.551 bound. The remaining premises are exactly (F), (G1),
and (G2) for the printed polynomials, certified by the ball-arithmetic
verification. -/
theorem chronological_cra_capacity_le_0551 (P : Measure Ω) [IsProbabilityMeasure P]
    (permits : ℝ≥0 → (Ω → PacketHistory ℕ) → Prop)
    (run : ∀ rate H, permits rate H → SeededPacketRealization P rate H Υ Ξ η)
    (hmodel : ∀ r H (hp : permits r H), 0 < r → (run r H hp).chronologicalArrivalModel)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) →
      shadowSup (465 / 1000) (freshT₀ certificate0551PsiTwo x)
        (freshB (551 / 1000) certificate0551PsiOne x) (551 / 1000) ≤ 0)
    (hG₁ : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      let abc := gOneCertificate (551 / 1000) (465 / 1000)
        certificate0551PsiOne certificate0551PsiTwo a b
      0 ≤ abc.2.1 ∧ shadowSup (465 / 1000) abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hG₂ : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      let abc := gTwoCertificate (551 / 1000) (465 / 1000)
        certificate0551PsiOne certificate0551PsiTwo a b
      0 ≤ abc.2.1 ∧ shadowSup (465 / 1000) abc.1 abc.2.1 abc.2.2 ≤ 0) :
    sSup (packetRatesWithStability permits (PacketHistory.backlogStable P)) ≤ 551 / 1000 ∧
      sSup (packetRatesWithStability permits (PacketHistory.finiteCesaroMeanDelay P)) ≤ 551 / 1000 :=
  chronological_cra_capacity_le P permits run hmodel (551 / 1000) (465 / 1000)
    certificate0551PsiOne certificate0551PsiTwo (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun x hx => (certificate0551_P x hx).1)
    (fun x hx => (certificate0551_P x hx).2.1)
    (fun x => (certificate0551_P x x.property).2.2) hF hG₁ hG₂

open Lean Elab Command in
run_cmd do
  for n in [``chronological_cra_capacity_le, ``chronological_cra_capacity_le_0551] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
