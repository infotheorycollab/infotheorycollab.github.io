import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.EarliestFirstPhaseLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.NonCrossingVisitMass

/-! The uniform phase realizes the earliest-first consecutive-edge flow. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

attribute [local instance] Measure.Subtype.measureSpace

private def phasePredecessorLeft {q : ℝ} (F : DAGFlow q) (i : ℕ) : ℝ :=
  if i = 0 then -1 else bCum F (i - 1)

private lemma phaseSchedule_edge_location {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop)
    (u : Set.Ico (0 : ℝ) 1) {i j : ℕ}
    (hij : phaseSchedule F hF u ∈ Continuation.traverses i j) :
    ∃ x : ℝ, phasePredecessorLeft F i ≤ x - 1 ∧ x - 1 < bCum F i ∧
      bCum F (j - 1) ≤ x ∧ x < bCum F j := by
  obtain ⟨n, hi, hj⟩ := hij
  have hTarget := phaseSchedule_slot_location F hF u n
  dsimp only at hTarget
  rw [hj] at hTarget
  refine ⟨(u : ℝ) + (n : ℝ), ?_, ?_, hTarget.1, hTarget.2⟩
  · cases n with
    | zero =>
        rw [(phaseSchedule F hF u).start_eq] at hi
        subst i
        simp only [phasePredecessorLeft, ↓reduceIte, Nat.cast_zero, add_zero]
        linarith [u.property.1]
    | succ n =>
        have hSource := phaseSchedule_slot_location F hF u n
        dsimp only at hSource
        rw [hi] at hSource
        have hi0 : i ≠ 0 := by
          have h := (phaseSchedule F hF u).strictMono (show 0 < n + 1 by omega)
          rw [(phaseSchedule F hF u).start_eq, hi] at h
          omega
        rw [phasePredecessorLeft, if_neg hi0]
        push_cast
        linarith [hSource.1]
  · cases n with
    | zero =>
        rw [(phaseSchedule F hF u).start_eq] at hi
        subst i
        simp only [bCum, Nat.cast_zero, add_zero]
        linarith [u.property.2]
    | succ n =>
        have hSource := phaseSchedule_slot_location F hF u n
        dsimp only at hSource
        rw [hi] at hSource
        push_cast
        linarith [hSource.2]

/-- The phase law's edge flow is noncrossing because the predecessor
and successor locations differ by one for every phase. -/
theorem phaseScheduleLaw_nonCrossing {q : ℝ} (F : DAGFlow q) (hF : Tendsto (bCum F) atTop atTop) :
    (Continuation.flowOfMeasure q (phaseScheduleLaw F hF : Measure (Continuation 0))).NonCrossing := by
  let μ := (phaseScheduleLaw F hF : Measure (Continuation 0))
  let G := Continuation.flowOfMeasure q μ
  have hWitness {i j : ℕ} (h : 0 < G.pi i j) :
      ∃ u, phaseSchedule F hF u ∈ Continuation.traverses i j := by
    have hn : μ (Continuation.traverses i j) ≠ 0 := by
      intro hz
      change 0 < (μ (Continuation.traverses i j)).toReal at h
      rw [hz, ENNReal.toReal_zero] at h
      exact (lt_irrefl 0) h
    change (volume.map (phaseSchedule F hF)) (Continuation.traverses i j) ≠ 0 at hn
    rw [Measure.map_apply (measurable_phaseSchedule F hF) (Continuation.measurableSet_traverses i j)] at hn
    exact nonempty_of_measure_ne_zero hn
  intro i h j k hih hhj hjk
  by_contra! hcross
  have hik : 0 < G.pi i k := lt_of_le_of_ne (G.nonneg i k) hcross.1.symm
  have hhj' : 0 < G.pi h j := lt_of_le_of_ne (G.nonneg h j) hcross.2.symm
  obtain ⟨u, hu⟩ := hWitness hik
  obtain ⟨v, hv⟩ := hWitness hhj'
  obtain ⟨x, _, hxi, hxk, _⟩ := phaseSchedule_edge_location F hF u hu
  obtain ⟨y, hyl, _, _, hyj⟩ := phaseSchedule_edge_location F hF v hv
  have horder : bCum F i ≤ phasePredecessorLeft F h := by
    rw [phasePredecessorLeft, if_neg (by omega : h ≠ 0)]
    exact bCum_mono F (by omega)
  have hkorder := bCum_mono F (show j ≤ k - 1 by omega)
  linarith

/-- The uniform phase induces exactly the consecutive-edge probabilities
of the greedy earliest-first flow. -/
theorem earliestFirst_phaseScheduleLaw_edges {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) (i j : ℕ) :
    let F := efFlow hq0 hq1 p hp
    let μ := phaseScheduleLaw F (efFlow_bCum_tendsto_atTop hq0 hq1 p hp)
    (Continuation.flowOfMeasure q (μ : Measure (Continuation 0))).pi i j = F.pi i j := by
  intro F μ
  exact DAGFlow.pi_eq_of_nonCrossing_of_rho_eq _ _
    (phaseScheduleLaw_nonCrossing F _) (efFlow_nonCrossing hq0 hq1 p hp)
    (phaseScheduleLaw_flow_rho F _) i j

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``phaseScheduleLaw_nonCrossing, ``earliestFirst_phaseScheduleLaw_edges] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
