import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialSlotPotential

/-! Analytic scan observations attached to geometric old-cell splits. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

private theorem gOneStep_admissible {c β : ℝ} (ψ₁ ψ₂ : ℝ → ℝ) {a b : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ b)
    (hG : let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0) :
    (gOneStep c ψ₁ ψ₂ a b).Admissible c β := by
  dsimp only at hG
  rw [gOneCertificate_eq_scan hβ ha hb] at hG
  obtain ⟨h₀, h₁⟩ := gOneLaw_valid ha hb
  exact Or.inr ⟨h₀, h₁, hG.1, hG.2⟩

private theorem gTwoStep_admissible {c β : ℝ} (ψ₁ ψ₂ : ℝ → ℝ) {a b : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ b)
    (hG : let abc := gTwoCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0) :
    (gTwoStep c ψ₁ ψ₂ a b).Admissible c β := by
  dsimp only at hG
  rw [gTwoCertificate_eq_scan hβ ha hb] at hG
  obtain ⟨h₀, h₁⟩ := gTwoLaw_valid ha hb
  exact Or.inr ⟨h₀, h₁, hG.1, hG.2⟩

private theorem spatialAccountingPiece_cell {mass : Set α → ℝ≥0} {count : Set α → Ω → ℕ}
    {ν : Measure Ω} (p : SpatialAccountingPiece mass count ν) :
    p.accounting.cell = match p.geometry.kind with
      | .knownSingle | .fresh => .singleton
      | .atLeastOne => .atLeastOne (mass p.geometry.hit) (mass p.geometry.rest)
      | .atLeastTwo => .atLeastTwo (mass p.geometry.hit) (mass p.geometry.rest) := by
  obtain ⟨⟨hit, rest, kind⟩, hold, _⟩ := p
  cases kind
  all_goals first | rfl | exact (hold rfl).elim

/-- Construct the geometric accounting observation for an actual conditioned
count of a positive inspected piece. -/
theorem spatialOldAccountingPiece_exists (μ : Measure α) {ν : Measure Ω} [IsProbabilityMeasure ν]
    (count : Set α → Ω → ℕ) (p : SpatialGeniePiece α)
    (hold : p.kind ≠ .fresh) (hm₁ : MeasurableSet p.hit) (hm₂ : MeasurableSet p.rest)
    (hdisj : Disjoint p.hit p.rest) (hpos : μ p.hit ≠ 0) (hfin : μ (p.hit ∪ p.rest) ≠ ∞)
    (hlaw : HasLaw (count p.hit)
      (spatialInspectedCountLaw μ (p.hit ∪ p.rest) p.hit {n | p.kind.totalAllowed n}) ν)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (hβ : 0 < β)
    (hG₁ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hG₂ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gTwoCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0) :
    ∃ q : SpatialAccountingPiece (fun S => (μ S).toNNReal) count ν,
      q.geometry = p ∧ q.observation.step.summary.Admissible c β ∧
      (q.observation.step.atZero, q.observation.step.atOne) = q.accounting.cell.countGains c ψ₁ ψ₂ := by
  let C := p.hit ∪ p.rest
  have hC : MeasurableSet C := hm₁.union hm₂
  have hC₀ : μ C ≠ 0 := fun h => hpos (measure_mono_null subset_union_left h)
  have hsub : p.hit ⊆ C := subset_union_left
  have hrem : C \ p.hit = p.rest := by
    ext x
    constructor
    · rintro ⟨hx | hx, hnot⟩
      · exact (hnot hx).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun h => Set.disjoint_left.mp hdisj h hx⟩
  have hm : (μ C).toNNReal = (μ p.hit).toNNReal + (μ p.rest).toNNReal := by
    simpa only [hrem] using (spatial_poisson_split_rate μ hm₁ hsub hfin).symm
  let a := (μ p.hit).toNNReal
  let b := (μ p.rest).toNNReal
  have ha : 0 < (a : ℝ) := ENNReal.toReal_pos hpos (measure_ne_top_of_subset hsub hfin)
  have hb : 0 ≤ (b : ℝ) := b.property
  let law := spatialInspectedCountLaw μ C p.hit {n | p.kind.totalAllowed n}
  let hprob : IsProbabilityMeasure law := hlaw.isProbabilityMeasure_iff.mp inferInstance
  cases hk : p.kind with
  | fresh => exact (hold hk).elim
  | knownSingle =>
    let step := spatialSingletonOperationalStep μ C p.hit hC₀ hfin
    have he : law = step.law := by
      simp [law, step, spatialSingletonOperationalStep, hk, GenieCellKind.totalAllowed]
    let obs : OperationalCountObservation ν := ⟨step, count p.hit, he ▸ hlaw⟩
    let q : SpatialAccountingPiece (fun S => (μ S).toNNReal) count ν := ⟨p, hold, obs, rfl, hm⟩
    refine ⟨q, rfl, (spatial_singleton_count_step μ hC hm₁ hsub hC₀ hfin c β).2, ?_⟩
    simp [q, obs, step, spatialAccountingPiece_cell, hk, SlotAccountingCell.countGains,
      spatialSingletonOperationalStep]
  | atLeastOne =>
    let g := gOneCountGains c ψ₁ ψ₂ a b
    let step : OperationalCountStep := ⟨law, hprob, g.1, g.2⟩
    let obs : OperationalCountObservation ν := ⟨step, count p.hit, hlaw⟩
    let q : SpatialAccountingPiece (fun S => (μ S).toNNReal) count ν := ⟨p, hold, obs, rfl, hm⟩
    refine ⟨q, rfl, ?_, ?_⟩
    · have he : step.summary = gOneStep c ψ₁ ψ₂ a b := by
        simpa [step, OperationalCountStep.summary, law, g, hk, GenieCellKind.totalAllowed, Set.Ici, hrem,
          a, b] using spatial_gOne_count_step μ hC hm₁ hsub hC₀ hfin c ψ₁ ψ₂
      change step.summary.Admissible c β
      rw [he]
      exact gOneStep_admissible ψ₁ ψ₂ hβ ha hb (hG₁ a b ha hb)
    · simp [q, obs, step, spatialAccountingPiece_cell, hk, SlotAccountingCell.countGains, g, a, b]
  | atLeastTwo =>
    let g := gTwoCountGain c ψ₁ ψ₂ a b
    let step : OperationalCountStep := ⟨law, hprob, g, g⟩
    let obs : OperationalCountObservation ν := ⟨step, count p.hit, hlaw⟩
    let q : SpatialAccountingPiece (fun S => (μ S).toNNReal) count ν := ⟨p, hold, obs, rfl, hm⟩
    refine ⟨q, rfl, ?_, ?_⟩
    · have he : step.summary = gTwoStep c ψ₁ ψ₂ a b := by
        simpa [step, OperationalCountStep.summary, law, g, hk, GenieCellKind.totalAllowed, Set.Ici, hrem,
          a, b] using spatial_gTwo_count_step μ hC hm₁ hsub hC₀ hfin c ψ₁ ψ₂
      change step.summary.Admissible c β
      rw [he]
      exact gTwoStep_admissible ψ₁ ψ₂ hβ ha hb (hG₂ a b ha hb)
    · simp [q, obs, step, spatialAccountingPiece_cell, hk, SlotAccountingCell.countGains, g, a, b]

open Lean Elab Command in
run_cmd do
  let n := ``spatialOldAccountingPiece_exists
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
