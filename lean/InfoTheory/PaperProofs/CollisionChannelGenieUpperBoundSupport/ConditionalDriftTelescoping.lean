import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.AdaptiveCountScan
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.CommonSeedAveraging
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.OperationalDrift
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PacketCapacity
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.StatePotential
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Lean.Util.CollectAxioms

/-! Conditional drift on adaptive transcript atoms and finite-horizon telescoping. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory Function

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ω Γ : Type*} [mΩ : MeasurableSpace Ω]

private def scanPrefix (pieces : List OperationalCountStep) : OperationalScanState :=
  pieces.foldl (fun s p => p.run s) OperationalScanState.initial

def freshGainAt (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ≥0) (z : ℕ × ℕ) : ℝ :=
  (freshCountGains c ψ₁ ψ₂ x).1.active 0 z + (freshCountGains c ψ₁ ψ₂ x).2.active 1 z

private theorem freshGainAt_integrable (M : Measure (ℕ × ℕ)) [IsFiniteMeasure M]
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ≥0) : Integrable (freshGainAt c ψ₁ ψ₂ x) M := by
  have hi (E : Set (ℕ × ℕ)) (a : ℝ) : Integrable (E.indicator fun _ => a) M :=
    (integrable_const a).indicator MeasurableSet.of_discrete
  exact (((hi _ _).add (hi _ _)).add (hi _ _)).add (((hi _ _).add (hi _ _)).add (hi _ _))

/-- Data for one state law. The prefix has accumulated the scan reward, the
fresh count is jointly independent of the actual prefix counter, and the
pathwise gain records the corresponding potential update and success. -/
structure OperationalSlotRealization (ν : Measure Ω) (gain : Ω → ℝ)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) where
  pieces : List OperationalCountStep
  admissible : ∀ p ∈ pieces, p.summary.Admissible c β
  freshRate : ℝ≥0
  prefixGain : Ω → ℝ
  prefixIntegrable : Integrable prefixGain ν
  prefixIntegral : (∫ ω, prefixGain ω ∂ν) = (scanPrefix pieces).reward
  terminalCounts : Ω → ℕ × ℕ
  terminalLaw : HasLaw terminalCounts
    ((scanPrefix pieces).law.prod (poissonMeasure freshRate)) ν
  gain_eq : gain =ᵐ[ν] fun ω => prefixGain ω + freshGainAt c ψ₁ ψ₂ freshRate (terminalCounts ω)

/-- The count actually inspected in a cell, with its state-conditional law. -/
structure OperationalCountObservation (ν : Measure Ω) where
  step : OperationalCountStep
  count : Ω → ℕ
  hasLaw : HasLaw count step.law ν

def observedCountAdvance (count next : Ω → ℕ) : Ω → ℕ :=
  fun ω => min (count ω + next ω) 2

def observedStepGain (step : OperationalCountStep) (z : ℕ × ℕ) : ℝ :=
  step.atZero.active 0 z + step.atOne.active 1 z

private theorem observedStepGain_integrable (step : OperationalCountStep)
    (M : Measure (ℕ × ℕ)) [IsFiniteMeasure M] : Integrable (observedStepGain step) M := by
  have hi (E : Set (ℕ × ℕ)) (a : ℝ) : Integrable (E.indicator fun _ => a) M :=
    (integrable_const a).indicator MeasurableSet.of_discrete
  exact (((hi _ _).add (hi _ _)).add (hi _ _)).add (((hi _ _).add (hi _ _)).add (hi _ _))

/-- Replay the stopped counter and the accumulated potential gain on the
actual cell counts. An absorbing counter of two adds no branch gain. -/
def observedCountScan {ν : Measure Ω} : List (OperationalCountObservation ν) →
    (Ω → ℕ) → (Ω → ℝ) → (Ω → ℕ) × (Ω → ℝ)
  | [], count, gain => (count, gain)
  | o :: os, count, gain => observedCountScan os (observedCountAdvance count o.count)
      (fun ω => gain ω + observedStepGain o.step (count ω, o.count ω))

/-- The state-conditional independence needed by the replay. In a product
cell law, the next count is independent of the counter formed from its
predecessors. -/
def observedCountScanIndependent {ν : Measure Ω} :
    List (OperationalCountObservation ν) → (Ω → ℕ) → Prop
  | [], _ => True
  | o :: os, count =>
    IndepFun count o.count ν ∧ observedCountScanIndependent os (observedCountAdvance count o.count)

private theorem independentCountCappedSum {ι : Type*} {ν : Measure Ω} [IsProbabilityMeasure ν]
    (q : ι → OperationalCountObservation ν) (hindep : iIndepFun (fun i => (q i).count) ν)
    (s : Finset ι) {i : ι} (hi : i ∉ s) :
    IndepFun (fun ω => min ((∑ j ∈ s, (q j).count) ω) 2) (q i).count ν := by
  exact (hindep.indepFun_finsetSum_of_notMem₀ (fun j => (q j).hasLaw.aemeasurable) hi).comp
    (Measurable.of_discrete (f := fun n : ℕ => min n 2)) measurable_id

private theorem observedCountScan_jointly_independent_aux {ι : Type*} {ν : Measure Ω}
    [DecidableEq ι] [IsProbabilityMeasure ν] (q : ι → OperationalCountObservation ν)
    (hindep : iIndepFun (fun i => (q i).count) ν)
    (order : List ι) (horder : order.Nodup) (s : Finset ι)
    (hdisj : ∀ i ∈ order, i ∉ s) (gain : Ω → ℝ) :
    let count := fun ω => min ((∑ j ∈ s, (q j).count) ω) 2
    observedCountScanIndependent (order.map q) count ∧
      (observedCountScan (order.map q) count gain).1 =
        fun ω => min ((∑ j ∈ s ∪ order.toFinset, (q j).count) ω) 2 := by
  classical
  induction order generalizing s gain with
  | nil => simp [observedCountScanIndependent, observedCountScan]
  | cons i is ih =>
    have hi := hdisj i List.mem_cons_self
    have his := (List.nodup_cons.mp horder).1
    have hdisj' (j : ι) (hj : j ∈ is) : j ∉ insert i s := by
      intro hjins
      rcases Finset.mem_insert.mp hjins with rfl | hjs
      · exact his hj
      · exact hdisj j (List.mem_cons_of_mem _ hj) hjs
    have hupdate :
        observedCountAdvance (fun ω => min ((∑ j ∈ s, (q j).count) ω) 2) (q i).count =
          fun ω => min ((∑ j ∈ insert i s, (q j).count) ω) 2 := by
      funext ω
      simp only [observedCountAdvance, Finset.sum_insert hi, Pi.add_apply]
      omega
    have hunion : insert i s ∪ is.toFinset = s ∪ (i :: is).toFinset := by
      ext j
      simp
    simp only [List.map_cons, observedCountScan, observedCountScanIndependent]
    rw [hupdate]
    obtain ⟨hscan, hcounter⟩ := ih (List.nodup_cons.mp horder).2 (insert i s) hdisj'
      (fun ω => gain ω + observedStepGain (q i).step
        (min ((∑ j ∈ s, (q j).count) ω) 2, (q i).count ω))
    exact ⟨⟨independentCountCappedSum q hindep s hi, hscan⟩, hcounter.trans (by rw [hunion])⟩

/-- Under a joint independent cell law, scanning distinct old cells
supplies all prefix independence premises and leaves the terminal count
independent of the fresh slice. -/
theorem observedCountScan_jointly_independent {ι : Type*} {ν : Measure Ω}
    [IsProbabilityMeasure ν] (q : ι → OperationalCountObservation ν)
    (hindep : iIndepFun (fun i => (q i).count) ν)
    (order : List ι) (horder : order.Nodup) {fresh : ι} (hfresh : fresh ∉ order) :
    let obs := order.map q
    observedCountScanIndependent obs (fun _ => 0) ∧
      IndepFun (observedCountScan obs (fun _ => 0) (fun _ => 0)).1 (q fresh).count ν := by
  classical
  have hscan := observedCountScan_jointly_independent_aux q hindep order horder ∅ (by simp) (fun _ => 0)
  simp only [Finset.sum_empty, Pi.zero_apply, Nat.zero_min, Finset.empty_union] at hscan
  refine ⟨hscan.1, ?_⟩
  rw [hscan.2]
  exact independentCountCappedSum q hindep order.toFinset (by simpa using hfresh)

/-- Under a product law of full configurations, actual cell-count
functions have the corresponding pushforward marginals and are jointly
independent. The configurations may live on an ambient packet space. -/
theorem countFamily_of_configuration_product {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    (cells : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (cells i)]
    (config : Ω → ∀ i, α i) (hconfig : HasLaw config (Measure.pi cells) ν)
    (count : ∀ i, α i → ℕ) (hcount : ∀ i, Measurable (count i)) :
    (∀ i, HasLaw (fun ω => count i (config ω i)) ((cells i).map (count i)) ν) ∧
      iIndepFun (fun i ω => count i (config ω i)) ν := by
  have hlaw (i : ι) :
      HasLaw (fun ω => count i (config ω i)) ((cells i).map (count i)) ν :=
    (hasLaw_map (hcount i).aemeasurable).fun_comp
      ((measurePreserving_eval cells i).hasLaw.fun_comp hconfig)
  have hm : Measurable (fun z : (∀ i, α i) => fun i => count i (z i)) :=
    measurable_pi_iff.mpr fun i => (hcount i).comp (measurable_pi_apply i)
  have hjoint := (hasLaw_map hm.aemeasurable).fun_comp hconfig
  refine ⟨hlaw, (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hlaw i).aemeasurable)).2 ?_⟩
  rw [hjoint.map_eq, Measure.pi_map_pi (fun i => (hcount i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (hlaw i).map_eq.symm)

private theorem independentCountPair_hasLaw {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X Y : Ω → ℕ} {μ₁ μ₂ : Measure ℕ} (hX : HasLaw X μ₁ ν) (hY : HasLaw Y μ₂ ν)
    (hindep : IndepFun X Y ν) :
    HasLaw (fun ω => (X ω, Y ω)) (μ₁.prod μ₂) ν := by
  refine ⟨hX.aemeasurable.prodMk hY.aemeasurable, ?_⟩
  rw [hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq]

/-- The actual stopped counter has the folded pushforward law, and the
actual branch gains integrate to the folded reward. -/
theorem operational_observed_scan {ν : Measure Ω} [IsProbabilityMeasure ν]
    (obs : List (OperationalCountObservation ν)) (state : OperationalScanState)
    (count : Ω → ℕ) (gain : Ω → ℝ) (hcount : HasLaw count state.law ν)
    (hgain : Integrable gain ν) (hreward : (∫ ω, gain ω ∂ν) = state.reward)
    (hindep : observedCountScanIndependent obs count) :
    let out := observedCountScan obs count gain
    let expected := (obs.map OperationalCountObservation.step).foldl
      (fun st p => p.run st) state
    HasLaw out.1 expected.law ν ∧ Integrable out.2 ν ∧ (∫ ω, out.2 ω ∂ν) = expected.reward := by
  induction obs generalizing state count gain with
  | nil => exact ⟨hcount, hgain, hreward⟩
  | cons o os ih =>
    obtain ⟨ho, hos⟩ := hindep
    have hpair := independentCountPair_hasLaw hcount o.hasLaw ho
    have hadvance : HasLaw (observedCountAdvance count o.count) (o.step.run state).law ν :=
      (hasLaw_map (Measurable.of_discrete (f := fun z : ℕ × ℕ => min (z.1 + z.2) 2)).aemeasurable).fun_comp hpair
    have hi : Integrable (observedStepGain o.step) (state.law.prod o.step.law) :=
      observedStepGain_integrable _ _
    have hstep : Integrable (fun ω => observedStepGain o.step (count ω, o.count ω)) ν :=
      hpair.integrable_comp hi
    have he : (∫ ω, gain ω + observedStepGain o.step (count ω, o.count ω) ∂ν) =
        (o.step.run state).reward := by
      rw [integral_add hgain hstep, hreward]
      exact congrArg (state.reward + ·) (hpair.integral_comp hi.aestronglyMeasurable)
    exact ih (o.step.run state) _ _ hadvance (hgain.add hstep) he hos

/-- Build a slot realization from the actual independent inspected counts.
The only gain premise is the pathwise accounting identity for the scan and
fresh slice. -/
def OperationalSlotRealization.ofObservations {ν : Measure Ω} [IsProbabilityMeasure ν]
    {gain : Ω → ℝ} {c β : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (obs : List (OperationalCountObservation ν))
    (hadmissible : ∀ o ∈ obs, o.step.summary.Admissible c β)
    (hindep : observedCountScanIndependent obs (fun _ => 0))
    (freshRate : ℝ≥0) (freshCount : Ω → ℕ)
    (hfresh : HasLaw freshCount (poissonMeasure freshRate) ν)
    (hterminal : IndepFun (observedCountScan obs (fun _ => 0) (fun _ => 0)).1 freshCount ν)
    (hgain : let out := observedCountScan obs (fun _ => 0) (fun _ => 0)
      gain =ᵐ[ν] fun ω => out.2 ω + freshGainAt c ψ₁ ψ₂ freshRate (out.1 ω, freshCount ω)) :
    OperationalSlotRealization ν gain c β ψ₁ ψ₂ := by
  have hzero : HasLaw (fun _ : Ω => (0 : ℕ)) OperationalScanState.initial.law ν := by
    refine ⟨aemeasurable_const, ?_⟩
    change ν.map (fun _ : Ω => (0 : ℕ)) = Measure.dirac 0
    simp
  obtain ⟨hcount, hi, hs⟩ := operational_observed_scan obs OperationalScanState.initial
    (fun _ => 0) (fun _ => 0) hzero (integrable_const 0) (by simp [OperationalScanState.initial]) hindep
  refine ⟨obs.map OperationalCountObservation.step, ?_, freshRate,
    (observedCountScan obs (fun _ => 0) (fun _ => 0)).2, hi, hs, _, ?_, hgain⟩
  · intro step hstep
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hstep
    exact hadmissible o ho
  · exact independentCountPair_hasLaw hcount hfresh hterminal

/-- A list of distinct inspected cells followed by a fresh cell yields the
slot realization whenever the branch gains account for the total gain. -/
def OperationalSlotRealization.ofIndependentFamily {ι : Type*}
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {gain : Ω → ℝ} {c β : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (q : ι → OperationalCountObservation ν) (hindep : iIndepFun (fun i => (q i).count) ν)
    (order : List ι) (horder : order.Nodup) (hadmissible : ∀ i ∈ order, (q i).step.summary.Admissible c β)
    (fresh : ι) (hfresh : fresh ∉ order) (freshRate : ℝ≥0)
    (hlaw : HasLaw (q fresh).count (poissonMeasure freshRate) ν)
    (hgain : let out := observedCountScan (order.map q) (fun _ => 0) (fun _ => 0)
      gain =ᵐ[ν] fun ω => out.2 ω + freshGainAt c ψ₁ ψ₂ freshRate (out.1 ω, (q fresh).count ω)) :
    OperationalSlotRealization ν gain c β ψ₁ ψ₂ := by
  obtain ⟨hs, ht⟩ := observedCountScan_jointly_independent q hindep order horder hfresh
  refine OperationalSlotRealization.ofObservations (order.map q) ?_ hs freshRate _ hlaw ht hgain
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
  exact hadmissible i hi

/-- On a fixed state law, the expected operational slot gain is bounded by
the integrated independent-count drift bound. -/
theorem OperationalSlotRealization.integral_le {ν : Measure Ω} {gain : Ω → ℝ}
    {c β : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} (s : OperationalSlotRealization ν gain c β ψ₁ ψ₂)
    (hc : 0 ≤ c) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hψ : ψ₁ s.freshRate ≤ c)
    (hF : 0 < (s.freshRate : ℝ) →
      shadowSup β (freshT₀ ψ₂ s.freshRate) (freshB c ψ₁ s.freshRate) c ≤ 0) :
    (∫ ω, gain ω ∂ν) ≤ c := by
  let G := freshGainAt c ψ₁ ψ₂ s.freshRate
  have hG : Integrable G ((scanPrefix s.pieces).law.prod (poissonMeasure s.freshRate)) :=
    freshGainAt_integrable _ _ _ _ _
  have hterm := s.terminalLaw.integral_comp hG.aestronglyMeasurable
  calc
    (∫ ω, gain ω ∂ν) = ∫ ω, s.prefixGain ω + G (s.terminalCounts ω) ∂ν :=
      integral_congr_ae s.gain_eq
    _ = (∫ ω, s.prefixGain ω ∂ν) + ∫ ω, G (s.terminalCounts ω) ∂ν :=
      integral_add s.prefixIntegrable (s.terminalLaw.integrable_comp hG)
    _ = (scanPrefix s.pieces).reward + ∫ z, G z ∂((scanPrefix s.pieces).law.prod
        (poissonMeasure s.freshRate)) := by
      rw [s.prefixIntegral]
      exact congrArg (fun y => (scanPrefix s.pieces).reward + y) hterm
    _ ≤ c := operational_count_scan_drift hc hβ s.pieces s.admissible ψ₁ ψ₂ s.freshRate hψ hF

private theorem setIntegral_le_of_cond_le (μ : Measure Ω) [IsFiniteMeasure μ] (gain : Ω → ℝ)
    {A : Set Ω} {c : ℝ}
    (h : μ A ≠ 0 → (∫ ω, gain ω ∂(ProbabilityTheory.cond μ A)) ≤ c) :
    (∫ ω in A, gain ω ∂μ) ≤ μ.real A * c := by
  by_cases hA : μ A = 0
  · rw [setIntegral_measure_zero gain hA, measureReal_def, hA, ENNReal.toReal_zero, zero_mul]
  · have ha : 0 < μ.real A := ENNReal.toReal_pos hA (measure_ne_top _ _)
    have hi : (∫ ω, gain ω ∂(ProbabilityTheory.cond μ A)) =
        (μ.real A)⁻¹ * (∫ ω in A, gain ω ∂μ) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
    calc
      _ = μ.real A * (∫ ω, gain ω ∂(ProbabilityTheory.cond μ A)) := by
        rw [hi, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h hA) ha.le

/-- Averaging a uniform drift bound on positive history atoms gives the
corresponding bound on every set measurable with respect to that history. -/
theorem finite_history_setIntegral_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (history : Ω → Γ) (hfinite : (range history).Finite)
    (hmeas : @Measurable Ω Γ _ ⊤ history) {gain : Ω → ℝ} (hgain : Integrable gain μ) {c : ℝ}
    (hatom : ∀ h, μ (history ⁻¹' {h}) ≠ 0 →
      (∫ ω, gain ω ∂(ProbabilityTheory.cond μ (history ⁻¹' {h}))) ≤ c)
    {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap history ⊤] A) :
    (∫ ω in A, gain ω ∂μ) ≤ μ.real A * c := by
  classical
  obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have hB : (B ∩ range history).Finite := hfinite.subset inter_subset_right
  letI : Fintype ↥(B ∩ range history) := hB.fintype
  let fiber := fun h : ↥(B ∩ range history) => history ⁻¹' {h.1}
  have hcover : (⋃ h, fiber h) = history ⁻¹' B := by
    ext ω
    constructor
    · intro hω
      obtain ⟨h, hh⟩ := mem_iUnion.1 hω
      have he : history ω = h.1 := hh
      change history ω ∈ B
      rw [he]
      exact h.2.1
    · intro hω
      exact mem_iUnion.2 ⟨⟨history ω, hω, mem_range_self ω⟩, rfl⟩
  have hdisj : Pairwise (Disjoint on fiber) := by
    intro i j hij
    apply disjoint_left.2
    intro ω hi hj
    have hi' : history ω = i.1 := hi
    have hj' : history ω = j.1 := hj
    exact hij (Subtype.ext (hi'.symm.trans hj'))
  have hmf (h : ↥(B ∩ range history)) : MeasurableSet (fiber h) :=
    hmeas MeasurableSpace.measurableSet_top
  rw [← hcover, integral_iUnion_fintype hmf hdisj (fun _ => hgain.integrableOn),
    measureReal_iUnion_fintype hdisj hmf, Finset.sum_mul]
  exact Finset.sum_le_sum fun h _ =>
    setIntegral_le_of_cond_le μ gain (hatom h.1)

/-- Conditional expectation of the gain is at most the common atom bound,
almost surely in the original probability space. -/
theorem finite_history_condExp_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (history : Ω → Γ) (hfinite : (range history).Finite)
    (hmeas : @Measurable Ω Γ _ ⊤ history) {gain : Ω → ℝ} (hgain : Integrable gain μ) {c : ℝ}
    (hatom : ∀ h, μ (history ⁻¹' {h}) ≠ 0 →
      (∫ ω, gain ω ∂(ProbabilityTheory.cond μ (history ⁻¹' {h}))) ≤ c) :
    μ[gain | MeasurableSpace.comap history ⊤] ≤ᵐ[μ] (fun _ => c) := by
  have hm : MeasurableSpace.comap history ⊤ ≤ mΩ := hmeas.comap_le
  have hs : StronglyMeasurable[MeasurableSpace.comap history ⊤]
      (μ[gain | MeasurableSpace.comap history ⊤]) := stronglyMeasurable_condExp
  have hc : StronglyMeasurable[MeasurableSpace.comap history ⊤] (fun _ : Ω => c) :=
    stronglyMeasurable_const
  have htrim : μ[gain | MeasurableSpace.comap history ⊤] ≤ᵐ[μ.trim hm] (fun _ => c) := by
    refine ae_le_of_forall_setIntegral_le
      (integrable_condExp.trim hm hs) ((integrable_const c).trim hm hc) ?_
    intro A hA _
    rw [← setIntegral_trim hm hs hA, ← setIntegral_trim hm hc hA,
      setIntegral_condExp hm hgain hA, setIntegral_const, smul_eq_mul]
    exact finite_history_setIntegral_le μ history hfinite hmeas hgain hatom hA
  exact ae_le_of_ae_le_trim (hm := hm) htrim

/-- Slot-`t` gain using zero-based slots and cumulative values at the two
consecutive horizons. -/
def operationalSlotGain (J Ψ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (J (t + 1) ω - J t ω) + (Ψ (t + 1) ω - Ψ t ω)

/-- The operational count scan gives the conditional drift bound at every
adaptive prefix. Each positive state event supplies its own fixed-state
product-law realization. -/
theorem adaptive_scan_condExp_drift {ι : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω ι)
    (hcount : ∀ t h q, q ∈ (plan t h).pieces → Measurable q.count)
    (hinit : (univ : Set Ω) =ᵐ[μ] (plan 0 []).before)
    (hcoherent : ∀ t h r, μ ((plan t h).after r) ≠ 0 →
      (plan t h).after r =ᵐ[μ] (plan (t + 1) (r :: h)).before)
    {c β : ℝ} (hc : 0 ≤ c) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (ψ₁ ψ₂ : ℝ → ℝ) (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (J Ψ : ℕ → Ω → ℝ) (hJ : ∀ t, Integrable (J t) μ) (hΨ : ∀ t, Integrable (Ψ t) μ)
    (hrealize : ∀ t h, μ (adaptiveCountScanHistory plan t ⁻¹' {h}) ≠ 0 →
      Nonempty (OperationalSlotRealization (ProbabilityTheory.cond μ ((plan t h).before))
        (operationalSlotGain J Ψ t) c β ψ₁ ψ₂))
    (t : ℕ) :
    μ[operationalSlotGain J Ψ t | MeasurableSpace.comap (adaptiveCountScanHistory plan t) ⊤]
      ≤ᵐ[μ] (fun _ => c) := by
  have hf : Integrable (operationalSlotGain J Ψ t) μ :=
    ((hJ (t + 1)).sub (hJ t)).add ((hΨ (t + 1)).sub (hΨ t))
  have hfinite : (range (adaptiveCountScanHistory plan t)).Finite :=
    adaptiveHistory_finite_range (fun u h => (plan u h).report)
      (fun u h => genieCountTrace_finite_range ⟨0, none⟩ (plan u h).pieces) t
  refine finite_history_condExp_le μ (adaptiveCountScanHistory plan t) hfinite
    (adaptiveCountScanHistory_measurable plan hcount t) hf ?_
  intro h hh
  have he := adaptiveCountScan_state_ae plan μ hinit hcoherent t h hh
  have hcond : ProbabilityTheory.cond μ (adaptiveCountScanHistory plan t ⁻¹' {h}) =
      ProbabilityTheory.cond μ (plan t h).before := by
    unfold ProbabilityTheory.cond
    rw [measure_congr he, Measure.restrict_congr_set he]
  rw [hcond]
  obtain ⟨s⟩ := hrealize t h hh
  exact s.integral_le hc hβ (hψ s.freshRate) (hF s.freshRate)

/-- Conditional slot bounds suffice for the exact finite-horizon inequality
for cumulative successes and nonnegative terminal potential. -/
theorem telescope_conditional_slot_gain (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ t, m t ≤ (inferInstance : MeasurableSpace Ω))
    (J Ψ : ℕ → Ω → ℝ) (hJ : ∀ t, Integrable (J t) μ) (hΨ : ∀ t, Integrable (Ψ t) μ)
    (hJ₀ : J 0 =ᵐ[μ] 0) (hΨ₀ : Ψ 0 =ᵐ[μ] 0)
    (hΨnon : ∀ t, 0 ≤ᵐ[μ] Ψ t) {c : ℝ}
    (hslot : ∀ t, μ[operationalSlotGain J Ψ t | m t] ≤ᵐ[μ] (fun _ => c)) (T : ℕ) :
    (∫ ω, J T ω ∂μ) ≤ c * T - (∫ ω, Ψ T ω ∂μ) ∧ (∫ ω, J T ω ∂μ) ≤ c * T := by
  let expectedJ := fun t => ∫ ω, J t ω ∂μ
  let expectedΨ := fun t => ∫ ω, Ψ t ω ∂μ
  have hj : expectedJ 0 = 0 := (integral_congr_ae hJ₀).trans (integral_zero _ _)
  have hψ : expectedΨ 0 = 0 := (integral_congr_ae hΨ₀).trans (integral_zero _ _)
  have hψn (t) : 0 ≤ expectedΨ t := integral_nonneg_of_ae (hΨnon t)
  have hd (t) : (expectedJ (t+1) - expectedJ t) + (expectedΨ (t+1) - expectedΨ t) ≤ c := by
    have hi : (∫ ω, (μ[operationalSlotGain J Ψ t | m t]) ω ∂μ) ≤ ∫ _ : Ω, c ∂μ :=
      integral_mono_ae integrable_condExp (integrable_const c) (hslot t)
    rw [integral_condExp (hm t), integral_const, probReal_univ, one_smul] at hi
    unfold operationalSlotGain at hi
    have hJI : Integrable (fun ω => J (t + 1) ω - J t ω) μ := (hJ (t + 1)).sub (hJ t)
    have hΨI : Integrable (fun ω => Ψ (t + 1) ω - Ψ t ω) μ := (hΨ (t + 1)).sub (hΨ t)
    rw [integral_add hJI hΨI, integral_sub (hJ (t + 1)) (hJ t),
      integral_sub (hΨ (t + 1)) (hΨ t)] at hi
    exact hi
  exact expected_throughput_with_terminal_potential c expectedJ expectedΨ hj hψ hd hψn T

/-- Finite-horizon reduction for the adaptive operational scan, retaining
the expected terminal-potential saving. The per-history interface identifies
the actual gain and the terminal product law before the drift bound is used. -/
theorem adaptive_scan_expected_throughput {ι : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω ι)
    (hcount : ∀ t h q, q ∈ (plan t h).pieces → Measurable q.count)
    (hinit : (univ : Set Ω) =ᵐ[μ] (plan 0 []).before)
    (hcoherent : ∀ t h r, μ ((plan t h).after r) ≠ 0 →
      (plan t h).after r =ᵐ[μ] (plan (t + 1) (r :: h)).before)
    {c β : ℝ} (hc : 0 ≤ c) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (ψ₁ ψ₂ : ℝ → ℝ) (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (J Ψ : ℕ → Ω → ℝ) (hJ : ∀ t, Integrable (J t) μ) (hΨ : ∀ t, Integrable (Ψ t) μ)
    (hJ₀ : J 0 =ᵐ[μ] 0) (hΨ₀ : Ψ 0 =ᵐ[μ] 0) (hΨnon : ∀ t, 0 ≤ᵐ[μ] Ψ t)
    (hrealize : ∀ t h, μ (adaptiveCountScanHistory plan t ⁻¹' {h}) ≠ 0 →
      Nonempty (OperationalSlotRealization (ProbabilityTheory.cond μ ((plan t h).before))
        (operationalSlotGain J Ψ t) c β ψ₁ ψ₂))
    (T : ℕ) :
    (∫ ω, J T ω ∂μ) ≤ c * T - (∫ ω, Ψ T ω ∂μ) ∧ (∫ ω, J T ω ∂μ) ≤ c * T :=
  telescope_conditional_slot_gain μ (fun t => MeasurableSpace.comap (adaptiveCountScanHistory plan t) ⊤)
    (fun t => measurable_iff_comap_le.mp (adaptiveCountScanHistory_measurable plan hcount t))
    J Ψ hJ hΨ hJ₀ hΨ₀ hΨnon
    (adaptive_scan_condExp_drift μ plan hcount hinit hcoherent hc hβ ψ₁ ψ₂ hψ hF J Ψ hJ hΨ hrealize) T

/-- The count-scan and potential data of a policy with a fixed common seed. -/
structure FixedSeedOperationalScan {Ξ ι : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (J : ℕ → Ξ → ℝ) (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) where
  plan : ℕ → List (List GenieReveal) → CountScanPlan Ξ ι
  count_measurable : ∀ t h q, q ∈ (plan t h).pieces → Measurable q.count
  initial_state : (univ : Set Ξ) =ᵐ[ν] (plan 0 []).before
  coherent : ∀ t h r, ν ((plan t h).after r) ≠ 0 →
    (plan t h).after r =ᵐ[ν] (plan (t + 1) (r :: h)).before
  potential : ℕ → Ξ → ℝ
  potential_integrable : ∀ t, Integrable (potential t) ν
  success_zero : J 0 =ᵐ[ν] 0
  potential_zero : potential 0 =ᵐ[ν] 0
  potential_nonnegative : ∀ t, 0 ≤ᵐ[ν] potential t
  realize : ∀ t h, ν (adaptiveCountScanHistory plan t ⁻¹' {h}) ≠ 0 →
    Nonempty (OperationalSlotRealization (ProbabilityTheory.cond ν ((plan t h).before))
      (operationalSlotGain J potential t) c β ψ₁ ψ₂)

/-- The manuscript potential along the adaptive state history gives the
integrable nonnegative potential required for conditional telescoping. -/
def FixedSeedOperationalScan.ofState {Ξ ι : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (J : ℕ → Ξ → ℝ) (c β : ℝ)
    (ψ₁ ψ₂ : ℝ → ℝ) (hc : c ≤ 1)
    (h₁ : ∀ x, 0 ≤ x → 0 ≤ ψ₁ x) (h₂ : ∀ x, 0 ≤ x → 0 ≤ ψ₂ x)
    (plan : ℕ → List (List GenieReveal) → CountScanPlan Ξ ι)
    (hcount : ∀ t h q, q ∈ (plan t h).pieces → Measurable q.count)
    (hinit : (univ : Set Ξ) =ᵐ[ν] (plan 0 []).before)
    (hcoherent : ∀ t h r, ν ((plan t h).after r) ≠ 0 →
      (plan t h).after r =ᵐ[ν] (plan (t + 1) (r :: h)).before)
    (state : ℕ → List (List GenieReveal) → PotentialState) (hstate₀ : state 0 [] = .empty)
    (hJ₀ : J 0 =ᵐ[ν] 0)
    (hrealize : let Ψ := fun t ω => (state t (adaptiveCountScanHistory plan t ω)).potential c ψ₁ ψ₂
      ∀ t h, ν (adaptiveCountScanHistory plan t ⁻¹' {h}) ≠ 0 →
        Nonempty (OperationalSlotRealization (ProbabilityTheory.cond ν ((plan t h).before))
          (operationalSlotGain J Ψ t) c β ψ₁ ψ₂)) :
    FixedSeedOperationalScan (ι := ι) ν J c β ψ₁ ψ₂ := by
  refine ⟨plan, hcount, hinit, hcoherent, _, ?_, hJ₀, ?_, ?_, hrealize⟩
  · intro t
    have hrange : (range (adaptiveCountScanHistory plan t)).Finite :=
      adaptiveHistory_finite_range (fun u h => (plan u h).report)
        (fun u h => genieCountTrace_finite_range ⟨0, none⟩ (plan u h).pieces) t
    exact potential_integrable_of_history _
      (adaptiveCountScanHistory_measurable plan hcount t) hrange (state t) c ψ₁ ψ₂
  · apply Filter.Eventually.of_forall
    intro ω
    change (state 0 []).potential c ψ₁ ψ₂ = 0
    rw [hstate₀, PotentialState.potential_empty]
  · intro t
    exact Filter.Eventually.of_forall fun ω =>
      (state t (adaptiveCountScanHistory plan t ω)).potential_nonneg hc h₁ h₂

/-- The delivery count of a policy with independent common randomness obeys
the fixed-state drift bound at each finite horizon. The delivery record is
identified almost surely with the measurable success count of the policy. -/
theorem commonSeed_operational_packet_throughput
    {Υ Ξ ι κ : Type*} [MeasurableSpace Υ] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Υ) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (seed : Ω → Υ) (field : Ω → Ξ) (hseed : Measurable seed) (hfield : Measurable field)
    (hseedLaw : P.map seed = μ) (hfieldLaw : P.map field = ν)
    (hindep : IndepFun seed field P) (H : Ω → PacketHistory κ)
    (successes : ℕ → Υ × Ξ → ℕ) (hJ : ∀ t, Measurable (successes t))
    (hT : ∀ t z, successes t z ≤ t)
    (hdelivery : ∀ t, (fun ω => ((H ω).deliveries t).card) =ᵐ[P]
      fun ω => successes t (seed ω, field ω))
    {c β : ℝ} (hc : 0 ≤ c) (hβ : β ∈ Icc (0 : ℝ) 1)
    (ψ₁ ψ₂ : ℝ → ℝ) (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (hscan : ∀ᵐ u ∂μ, Nonempty
      (FixedSeedOperationalScan (ι := ι) ν (fun t x => (successes t (u, x) : ℝ)) c β ψ₁ ψ₂))
    (T : ℕ) :
    Integrable (fun ω => (((H ω).deliveries T).card : ℝ)) P ∧
      (∫ ω, (((H ω).deliveries T).card : ℝ) ∂P) ≤ c * T := by
  have hfixed (u : Υ) (hu : Nonempty
      (FixedSeedOperationalScan (ι := ι) ν (fun t x => (successes t (u, x) : ℝ)) c β ψ₁ ψ₂)) :
      (∫ x, (successes T (u, x) : ℝ) ∂ν) ≤ c * T := by
    obtain ⟨s⟩ := hu
    have hi (t : ℕ) : Integrable (fun x => (successes t (u, x) : ℝ)) ν := by
      have hs : Measurable (fun x : Ξ => (successes t (u, x) : ℝ)) :=
        (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
          ((hJ t).comp (measurable_const.prodMk measurable_id))
      apply Integrable.of_bound hs.aestronglyMeasurable (t : ℝ)
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (hT t (u, x))
    exact (adaptive_scan_expected_throughput ν s.plan s.count_measurable s.initial_state
      s.coherent hc hβ ψ₁ ψ₂ hψ hF _ s.potential hi s.potential_integrable
      s.success_zero s.potential_zero s.potential_nonnegative s.realize T).2
  obtain ⟨hi, hb⟩ := commonSeed_expected_successes_le P μ ν seed field hseed hfield
    hseedLaw hfieldLaw hindep T c (successes T) (hJ T) (hT T) _ hscan hfixed
  have he : (fun ω => (((H ω).deliveries T).card : ℝ)) =ᵐ[P]
      fun ω => (successes T (seed ω, field ω) : ℝ) :=
    (hdelivery T).mono fun ω hω => congrArg (fun n : ℕ => (n : ℝ)) hω
  exact ⟨hi.congr he.symm, (integral_congr_ae he).le.trans hb⟩

/-- An operational representation of a packet history under independent
common randomness. All fixed-seed scans use the unchanged packet-field law. -/
structure CommonSeedPacketScan {Υ Ξ ι κ : Type*} [MeasurableSpace Υ] [MeasurableSpace Ξ]
    (P : Measure Ω) (H : Ω → PacketHistory κ) (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) where
  seed : Ω → Υ
  field : Ω → Ξ
  seed_measurable : Measurable seed
  field_measurable : Measurable field
  independent : IndepFun seed field P
  successes : ℕ → Υ × Ξ → ℕ
  success_measurable : ∀ t, Measurable (successes t)
  success_le_slots : ∀ t z, successes t z ≤ t
  deliveries_eq : ∀ t, (fun ω => ((H ω).deliveries t).card) =ᵐ[P]
    fun ω => successes t (seed ω, field ω)
  fixed_scans : ∀ᵐ u ∂(P.map seed), Nonempty (FixedSeedOperationalScan (ι := ι)
    (P.map field) (fun t x => (successes t (u, x) : ℝ)) c β ψ₁ ψ₂)

/-- The drift certificate bounds the supremum of the stable Poisson arrival
rates of policies represented by the operational independent-seed scans. -/
theorem commonSeed_operational_packet_capacity_le
    {Υ Ξ ι κ : Type*} [MeasurableSpace Υ] [MeasurableSpace Ξ] [DecidableEq κ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (permits : ℝ≥0 → (Ω → PacketHistory κ) → Prop)
    {c β : ℝ} (hc : 0 < c) (hβ : β ∈ Icc (0 : ℝ) 1)
    (ψ₁ ψ₂ : ℝ → ℝ) (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (hN : ∀ r H, permits r H →
      ∀ t, HasLaw (fun ω => ((H ω).arrivals t).card) (poissonMeasure (r * t)) P)
    (hscan : ∀ r H, permits r H → Nonempty (CommonSeedPacketScan (Υ := Υ) (Ξ := Ξ)
      (ι := ι) P H c β ψ₁ ψ₂)) :
    sSup (attainablePacketRates P permits) ≤ c := by
  have hbound (r : ℝ≥0) (H : Ω → PacketHistory κ) (hH : permits r H) (t : ℕ) :
      Integrable (fun ω => (((H ω).deliveries t).card : ℝ)) P ∧
        (∫ ω, (((H ω).deliveries t).card : ℝ) ∂P) ≤ c * t := by
    obtain ⟨s⟩ := hscan r H hH
    letI : IsProbabilityMeasure (P.map s.seed) := by infer_instance
    letI : IsProbabilityMeasure (P.map s.field) := by infer_instance
    exact commonSeed_operational_packet_throughput P (P.map s.seed) (P.map s.field)
      s.seed s.field s.seed_measurable s.field_measurable rfl rfl s.independent
      H s.successes s.success_measurable s.success_le_slots s.deliveries_eq
      hc.le hβ ψ₁ ψ₂ hψ hF s.fixed_scans t
  exact packet_capacity_le P permits hc hN
    (fun r H hH t => (hbound r H hH t).1) (fun r H hH t _ => (hbound r H hH t).2)

open Lean Elab Command in
run_cmd do
  for n in [``OperationalSlotRealization.integral_le, ``finite_history_setIntegral_le,
      ``finite_history_condExp_le, ``adaptive_scan_condExp_drift, ``telescope_conditional_slot_gain,
      ``adaptive_scan_expected_throughput, ``commonSeed_operational_packet_throughput,
      ``commonSeed_operational_packet_capacity_le, ``operational_observed_scan,
      ``OperationalSlotRealization.ofObservations, ``FixedSeedOperationalScan.ofState,
      ``observedCountScan_jointly_independent, ``countFamily_of_configuration_product,
      ``OperationalSlotRealization.ofIndependentFamily] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
