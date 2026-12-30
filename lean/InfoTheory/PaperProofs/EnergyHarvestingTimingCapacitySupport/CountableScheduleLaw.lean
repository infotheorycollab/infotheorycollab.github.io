import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CountableScheduleTable
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleLawOptimality

/-! Countable atomic schedule mixtures as probability measures. -/

noncomputable section

open Classical MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem measurableSet_continuation_singleton (C : Continuation 0) :
    MeasurableSet ({C} : Set (Continuation 0)) := by
  have h : ({C} : Set (Continuation 0)) = ⋂ n : ℕ, {S | S.s n = C.s n} := by
    ext S
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
    refine ⟨fun h _ => by rw [h], fun h => ?_⟩
    cases S with
    | mk s h0 hm =>
      cases C with
      | mk t ht0 htm =>
        change ∀ n, s n = t n at h
        cases funext h
        rfl
  rw [h]
  exact MeasurableSet.iInter (fun n => Continuation.measurable_schedule_coordinate n (measurableSet_singleton _))

namespace DiscreteScheduleMix

variable {q : ℝ}

/-- The table entry as a continuation from time zero. -/
def continuationAt (M : DiscreteScheduleMix q) (u : ℕ) : Continuation 0 :=
  ⟨(M.sched u).s, (M.sched u).zero_eq, (M.sched u).strictMono⟩

/-- The law of the table entry under the discrete mixture weights. -/
def scheduleMeasure (M : DiscreteScheduleMix q) : Measure (Continuation 0) :=
  Measure.sum (fun u => ENNReal.ofReal (M.prob u) • Measure.dirac (M.continuationAt u))

private theorem weight_restrict_summable (M : DiscreteScheduleMix q) (s : Set (Continuation 0)) :
    Summable (fun u => if M.continuationAt u ∈ s then M.prob u else 0) := by
  apply M.prob_hasSum.summable.of_nonneg_of_le
  · intro u
    split_ifs <;> first | exact M.prob_nonneg u | exact le_rfl
  · intro u
    split_ifs <;> first | exact le_rfl | exact M.prob_nonneg u

/-- On measurable events, the atom weights add over the table entries in the event. -/
theorem scheduleMeasure_apply (M : DiscreteScheduleMix q) {s : Set (Continuation 0)} (hs : MeasurableSet s) :
    M.scheduleMeasure s = ENNReal.ofReal (∑' u, if M.continuationAt u ∈ s then M.prob u else 0) := by
  rw [scheduleMeasure, Measure.sum_apply _ hs, ENNReal.ofReal_tsum_of_nonneg
    (fun u => by split_ifs <;> first | exact M.prob_nonneg u | exact le_rfl) (M.weight_restrict_summable s)]
  apply tsum_congr
  intro u
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases h : M.continuationAt u ∈ s <;> simp [h]

instance scheduleMeasure_probability (M : DiscreteScheduleMix q) : IsProbabilityMeasure M.scheduleMeasure where
  measure_univ := by
    rw [M.scheduleMeasure_apply MeasurableSet.univ]
    simp only [Set.mem_univ, ↓reduceIte, M.prob_hasSum.tsum_eq, ENNReal.ofReal_one]

private theorem scheduleMeasure_carried (M : DiscreteScheduleMix q) {s : Set (Continuation 0)}
    (hs : MeasurableSet s) (hzero : ∀ u, M.continuationAt u ∉ s → M.prob u = 0) :
    M.scheduleMeasure sᶜ = 0 := by
  rw [M.scheduleMeasure_apply hs.compl]
  apply ENNReal.ofReal_eq_zero.mpr
  apply tsum_nonpos
  intro u
  split_ifs with hu
  · rw [hzero u hu]
  · exact le_rfl

theorem scheduleMeasure_countable_carrier (M : DiscreteScheduleMix q) :
    ∃ s : Set (Continuation 0), s.Countable ∧ M.scheduleMeasure sᶜ = 0 := by
  letI : MeasurableSingletonClass (Continuation 0) := ⟨measurableSet_continuation_singleton⟩
  refine ⟨Set.range M.continuationAt, Set.countable_range _, M.scheduleMeasure_carried
    (Set.countable_range _).measurableSet (fun u h => False.elim (h ⟨u, rfl⟩))⟩

theorem scheduleMeasure_finite_carrier (M : DiscreteScheduleMix q) {m : ℕ} (h : M.SupportLe m) :
    ∃ s : Finset (Continuation 0), s.card ≤ m ∧ M.scheduleMeasure (s : Set (Continuation 0))ᶜ = 0 := by
  letI : MeasurableSingletonClass (Continuation 0) := ⟨measurableSet_continuation_singleton⟩
  obtain ⟨U, hU, hz⟩ := h
  refine ⟨U.image M.continuationAt, Finset.card_image_le.trans hU,
    M.scheduleMeasure_carried (U.image M.continuationAt).finite_toSet.measurableSet ?_⟩
  exact fun u hu => hz u (fun hmem => hu (Finset.mem_image_of_mem M.continuationAt hmem))

private theorem scheduleMeasure_flow_edge (M : DiscreteScheduleMix q) (i j : ℕ) (hij : i < j) :
    (Continuation.flowOfMeasure q M.scheduleMeasure).pi i j = M.flow.pi i j := by
  change (M.scheduleMeasure (Continuation.traverses i j)).toReal = _
  rw [M.scheduleMeasure_apply (Continuation.measurableSet_traverses i j), M.flow_eq i j hij,
    ENNReal.toReal_ofReal (tsum_nonneg (fun u => by split_ifs <;> first | exact M.prob_nonneg u | exact le_rfl))]
  rfl

/-- The actual schedule law gives the same mean and information as the discrete flow. -/
theorem scheduleMeasure_functionals (M : DiscreteScheduleMix q) (hq0 : 0 < q) (hq1 : q < 1) :
    ScheduleLawFiniteMean q M.scheduleMeasure ∧
      scheduleLawMean q M.scheduleMeasure = M.flow.mean ∧
      scheduleLawMutualInfo q M.scheduleMeasure = M.flow.mutualInfo := by
  let F := Continuation.flowOfMeasure q M.scheduleMeasure
  have hOut (j : ℕ) : F.outP j = M.flow.outP j := by
    unfold DAGFlow.outP
    exact Finset.sum_congr rfl (fun i hi => by rw [M.scheduleMeasure_flow_edge i j (Finset.mem_range.mp hi)])
  have hCond : F.condEnt = M.flow.condEnt := by
    unfold DAGFlow.condEnt
    apply tsum_congr
    intro j
    exact Finset.sum_congr rfl (fun i hi => by rw [M.scheduleMeasure_flow_edge i j (Finset.mem_range.mp hi)])
  have hFin : ScheduleLawFiniteMean q M.scheduleMeasure := by
    rw [scheduleLawFiniteMean_iff]
    change F.FiniteMean
    simpa only [DAGFlow.FiniteMean, hOut] using M.finiteMean
  refine ⟨hFin, ?_, ?_⟩
  · rw [scheduleLawMean_eq_flow]
    change F.mean = M.flow.mean
    simp only [DAGFlow.mean, hOut]
  · rw [scheduleLawMutualInfo_eq_flow hq0 hq1 _ hFin]
    change F.mutualInfo = M.flow.mutualInfo
    simp only [DAGFlow.mutualInfo, DAGFlow.margEnt, hOut, hCond]

theorem maxAtom_le_scheduleMeasure (M : DiscreteScheduleMix q) :
    M.maxAtom ≤ ⨆ C : Continuation 0, (M.scheduleMeasure {C}).toReal := by
  let μ := M.scheduleMeasure
  have hb : BddAbove (Set.range (fun C : Continuation 0 => (μ {C}).toReal)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨C, rfl⟩
    rw [← ENNReal.toReal_one, ← measure_univ (μ := μ)]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
  unfold maxAtom
  letI : Nonempty InfSchedule := ⟨M.sched 0⟩
  apply ciSup_le
  intro S
  let C : Continuation 0 := ⟨S.s, S.zero_eq, S.strictMono⟩
  have heq (u : ℕ) : M.continuationAt u = C ↔ M.sched u = S := by
    cases hu : M.sched u
    cases S
    simp only [continuationAt, C, hu, Continuation.mk.injEq, InfSchedule.mk.injEq]
  calc
    _ = (μ {C}).toReal := by
      change _ = (M.scheduleMeasure {C}).toReal
      rw [M.scheduleMeasure_apply (measurableSet_continuation_singleton C),
        ENNReal.toReal_ofReal (tsum_nonneg (fun u => by split_ifs <;> first | exact M.prob_nonneg u | exact le_rfl))]
      simp only [Set.mem_singleton_iff, heq]
    _ ≤ _ := le_ciSup hb C

end DiscreteScheduleMix

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DiscreteScheduleMix.scheduleMeasure_functionals, ``DiscreteScheduleMix.maxAtom_le_scheduleMeasure,
      ``DiscreteScheduleMix.scheduleMeasure_countable_carrier, ``DiscreteScheduleMix.scheduleMeasure_finite_carrier] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
