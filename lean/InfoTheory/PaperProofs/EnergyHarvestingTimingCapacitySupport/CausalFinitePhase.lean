import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalPhaseAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensorPhysicalWait
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteWaitProfiles
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SchedulePrefixWait

/-! The first `N` phase decisions yield an actual causal strategy with at most
`N + 1` letters after censoring and physical completion. -/

noncomputable section

open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

attribute [local instance] Measure.Subtype.measureSpace

/-- An earliest-first phase law completed at slot `N + 1` can be represented
by a finite causal alphabet of size at most `N + 1`, with identical rate. -/
theorem exists_finite_censored_phase_strategy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) (hfin : p.FiniteMean) (N : ℕ) :
    let F := efFlow hq0 hq1 p hp
    let μ := phaseScheduleLaw F (efFlow_bCum_tendsto_atTop hq0 hq1 p hp)
    let hμ := (earliestFirst_phaseScheduleLaw_functionals hq0 hq1 p hp hfin).1
    let L := Continuation.toMeasurableCausalLaw q μ hμ
    let T := (L.censorTiming (N + 1)).physicalLaw (by omega) hq0 hq1
    ∃ D : DiscreteStrategy q, D.SupportLe (N + 1) ∧ D.rate = T.mutualInfo / T.mean := by
  intro F μ hμ L T
  let hF := efFlow_bCum_tendsto_atTop hq0 hq1 p hp
  obtain ⟨B, hB, hPhase⟩ := phaseSchedule_prefix_card_le hq0 hq1 p hp N
  let P := B.image (decodeVisitPrefix (N := N))
  have hP : P.card ≤ N + 1 := Finset.card_image_le.trans hB
  have hWaitProfile (S : Continuation 0) : T.waitProfile (N + 1) S = decodeVisitPrefix (S.visitPrefix N) := by
    funext g
    change (L.censorTiming (N + 1)).physicalWait S g.val = _
    rw [L.censorTiming_physicalWait_prefix S g.isLt.le, S.decodeVisitPrefix_eq]
    change min (if g.val = 0 then 0 else S.firstAttempt g.val) (N + 1) = _
    by_cases hg : g.val = 0 <;> simp [hg]
  have hPMeas : MeasurableSet {S : Continuation 0 | T.waitProfile (N + 1) S ∈ P} :=
    (T.measurable_waitProfile (N + 1)) (Finset.measurableSet P)
  have hRealized : ∀ᵐ S ∂(T.auxiliaryLaw : Measure (Continuation 0)), T.waitProfile (N + 1) S ∈ P := by
    change ∀ᵐ S ∂((volume : Measure (Set.Ico (0 : ℝ) 1)).map (phaseSchedule F hF)),
      T.waitProfile (N + 1) S ∈ P
    apply (ae_map_iff (measurable_phaseSchedule F hF).aemeasurable hPMeas).mpr
    refine Eventually.of_forall fun u => ?_
    rw [hWaitProfile]
    exact Finset.mem_image_of_mem _ (hPhase u)
  have hSupport := T.encodedProfileStrategy_support hq0 hq1 (N + 1) P hRealized
  have hTail (S : Continuation 0) (g : ℕ) (hg : N + 1 ≤ g) : T.wait S g = g :=
    L.censorTiming_physicalWait_tail S hg
  refine ⟨T.encodedProfileStrategy hq0 hq1 (N + 1), ?_,
    T.encodedProfileStrategy_rate_eq hq0 hq1 (N + 1) hTail⟩
  obtain ⟨I, hI, hOff⟩ := hSupport
  exact ⟨I, hI.trans hP, hOff⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``exists_finite_censored_phase_strategy
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_finite_censored_phase_strategy depends on disallowed axioms: {extra}"
