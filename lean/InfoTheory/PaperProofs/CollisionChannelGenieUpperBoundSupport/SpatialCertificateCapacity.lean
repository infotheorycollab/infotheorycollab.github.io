import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialCertificate0551
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialWindowCapacity

/-! Exact specialization of the chronological capacity reduction to the
printed Bernstein certificate. The three inequalities certified by ball
arithmetic are explicit premises. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω Υ Ξ η : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ] [MeasurableSpace Ξ]
  [MeasurableSpace η]

theorem seeded_chronological_packet_capacity_le_0551 (P : Measure Ω) [IsProbabilityMeasure P]
    (permits : ℝ≥0 → (Ω → PacketHistory ℕ) → Prop)
    (run : ∀ rate H, permits rate H → SeededPacketRealization P rate H Υ Ξ η)
    (ρ : Measure η) [IsProbabilityMeasure ρ]
    (windows : ∀ rate H (hp : permits rate H), 0 < rate → ∀ T > 0,
      ChronologicalPacketWindow (P.map (run rate H hp).sample) (run rate H hp).field rate ρ T)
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
    sSup {x : ℝ | ∃ (rate : ℝ≥0) (H : Ω → PacketHistory ℕ),
      (rate : ℝ) = x ∧ permits rate H ∧
      (TendstoInMeasure P (fun t ω => (((H ω).backlog t).card : ℝ) / t) atTop
        (fun _ => (0 : ℝ)) ∨
        (∀ t, AEMeasurable (fun ω => (H ω).totalDelay t) P) ∧
          limsup (fun t : ℕ => (∫⁻ ω, (H ω).totalDelay t ∂P) / (t : ℝ≥0∞)) atTop < ∞)} ≤
      551 / 1000 :=
  seeded_chronological_packet_capacity_le P permits run ρ windows (551 / 1000) (465 / 1000)
    certificate0551PsiOne certificate0551PsiTwo (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun x hx => (certificate0551_P x hx).1)
    (fun x hx => (certificate0551_P x hx).2.1)
    (fun x => (certificate0551_P x x.property).2.2) hF hG₁ hG₂

open Lean Elab Command in
run_cmd do
  let n := ``seeded_chronological_packet_capacity_le_0551
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
