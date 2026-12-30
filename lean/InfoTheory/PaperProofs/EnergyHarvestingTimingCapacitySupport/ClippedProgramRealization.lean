import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedGeometricContinuation
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedMarkovEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedPrefixUpper
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedStrictComparison

/-! Geometric completion of a Markov prefix realizes the finite clipped
Lagrangian exactly. The positive zero is the clipped timing capacity. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem scheduleCausal_row {q : ℝ} (μ : ProbabilityMeasure (Continuation 0))
    (hμ : ScheduleLawFiniteMean q (μ : Measure (Continuation 0))) (C : Continuation 0) (j : ℕ) :
    causalWaitMass q ((Continuation.toMeasurableCausalLaw q μ hμ).wait C) j = (C.pathFlow q).outP j := by
  rw [C.pathFlow_outP_eq_firstAttempt]
  unfold causalWaitMass
  apply tsum_congr
  intro g
  change (if (if g = 0 then 0 else C.firstAttempt g) = j then geomPMF q g else 0) = _
  by_cases hg : g = 0 <;> simp [hg, geomPMF]

/-- Every finite unit flow and every positive penalty admit an actual clipped
encoder with exactly the finite program objective. -/
theorem CensoredFlow.exists_clipped_realization {q : ℝ} {N : ℕ} (F : CensoredFlow q N)
    (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    ∃ (α : Type) (M : MeasurableSpace α) (L : @ClippedCausalLaw q (N + 1) α M),
      L.mutualInfo - x * L.mean = psiObj q N x F := by
  let m := N + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  let μ : ProbabilityMeasure (Continuation 0) := ⟨F.extend.markovScheduleLaw, inferInstance⟩
  have hfin := F.extend_finiteMean hq0 hq1
  obtain ⟨hμ, hOut, _, _⟩ := F.extend.markovScheduleLaw_functionals hq0 hq1 hfin
  let P := Continuation.toMeasurableCausalLaw q μ hμ
  let C := P.clippedGeometricContinuation hq0 hq1 m x hx
  let d := C.outputDist hm hq0 hq1
  have hrow (a j) : causalWaitMass q (P.wait a) j = (a.pathFlow q).outP j := scheduleCausal_row μ hμ a j
  have hP (j : ℕ) : P.output j = F.extend.outP j := by
    change (∫ a, causalWaitMass q (P.wait a) j ∂(μ : Measure (Continuation 0))) = _
    have heq : P.output j = scheduleLawOutput q F.extend.markovScheduleLaw j := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun a => (hrow a j).trans (a.pathFlow_outP_eq_firstAttempt q j))
    exact heq.trans (hOut j)
  have hprefix (j : ℕ) (hj : j ≤ N) : F.outP j = d.p j := by
    change F.outP j = C.output j
    rw [P.geometricContinuation_output hq0 hq1 hm hx, ite_eq_left (Nat.lt_succ_of_le hj), hP,
      ← F.extend.censor_outP_eq hj]
    unfold CensoredFlow.outP
    simp_rw [F.extend_censor_pi]
  have hS : d.surv N = ((F.extend).toDistN hq0 hq1).surv N := by
    rw [d.surv_eq_one_sub_sum, DistN.surv_eq_one_sub_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    change C.output j = F.extend.outP j
    have hjm := Finset.mem_range.mp hj
    rw [P.geometricContinuation_output hq0 hq1 hm hx, ite_eq_left hjm, hP]
  have hs : 0 < d.surv N := by
    rw [hS]
    exact (xGrid_pos hq1 N).trans_le (F.extend.output_feasible hq0 hq1 hfin N)
  have hTail (k : ℕ) : d.p (k + (N + 1)) = (d.surv N) * (1 - Real.exp (-x)) * Real.exp (-x * (k : ℝ)) := by
    change C.output (k + m) = _
    have hS' : (1 - ∑ j ∈ Finset.range m, P.output j) = d.surv N := by
      simp_rw [hP]
      rw [hS, DistN.surv_eq_one_sub_sum]
      rfl
    rw [P.geometricContinuation_output hq0 hq1 hm hx, ite_eq_right (by omega), hS']
    simp only [Nat.add_sub_cancel]
  have hObj := d.geometricTail_lagrangian_eq C.finiteMean F hprefix hx hs hTail
  have hSurvival (a : Continuation 0) : P.cutoffSurvival m a = ((a.pathFlow q).toDistN hq0 hq1).surv N := by
    change (∑' j : ℕ, if N + 1 ≤ j then causalWaitMass q (P.wait a) j else 0) =
      ∑' j : ℕ, if N < j then (a.pathFlow q).outP j else 0
    apply tsum_congr
    intro j
    by_cases hj : N < j
    · simp only [hrow, hj, Nat.succ_le_of_lt hj, ↓reduceIte]
    · simp only [hj, show ¬N + 1 ≤ j by omega, ↓reduceIte]
  have hCond : (∫ a, C.rowEntropy a ∂(C.auxiliaryLaw : Measure (Continuation 0 × ℕ))) = F.condEnt := by
    rw [P.geometricContinuation_condEnt hq0 hq1 hm hx]
    simp_rw [hrow, hSurvival]
    exact F.extend_markov_prefixEntropy hq0 hq1
  refine ⟨Continuation 0 × ℕ, inferInstance, C, ?_⟩
  change d.entropy - (∫ a, C.rowEntropy a ∂(C.auxiliaryLaw : Measure (Continuation 0 × ℕ))) -
    x * d.mean = _
  rw [hCond, psiObj, CensoredFlow.mutualInfo]
  linarith

/-- The positive root of the finite program is the clipped timing capacity in
Eq. (bn-def), and a measurable clipped timing law attains it. -/
theorem clippedTimingCapacity_eq_clippedProgram_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    clippedTimingCapacity q (N + 1) = clippedCapNats q N ∧
      clippedCapNats q N ∈ clippedTimingRates q (N + 1) := by
  let b := clippedCapNats q N
  obtain ⟨hb, hz⟩ := clippedCapNats_spec hq0 hq1 hN
  obtain ⟨F, hF, _⟩ := CensoredFlow.psiN_attains q N b
  obtain ⟨α, M, C, hC⟩ := F.exists_clipped_realization hq0 hq1 hb
  have hcap : b ∈ clippedTimingRates q (N + 1) := by
    refine ⟨α, M, C, ?_⟩
    rw [ClippedCausalLaw.rate, eq_comm, div_eq_iff (C.mean_pos (by omega) hq0 hq1).ne']
    rw [hF, hz] at hC
    linarith
  have hle : ∀ t ∈ clippedTimingRates q (N + 1), t ≤ b := by
    rintro t ⟨A, _, L, rfl⟩
    have h := L.lagrangian_le_program hq0 hq1 hb
    rw [hz] at h
    exact (div_le_iff₀ (L.mean_pos (by omega) hq0 hq1)).mpr (sub_nonpos.mp h)
  have hbd : BddAbove (clippedTimingRates q (N + 1)) := ⟨b, hle⟩
  exact ⟨le_antisymm (csSup_le ⟨b, hcap⟩ hle) (le_csSup hbd hcap), hcap⟩

/-- Theorem 5(1) for the actual measurable clipped timing experiment, and the
strict inequality in the first half of Theorem 5(2). -/
theorem theorem5_clipped_capacity_program {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    StrictAntiOn (PsiN q N) (Set.Ioi 0) ∧ ContinuousOn (PsiN q N) (Set.Ioi 0) ∧
    (0 < clippedTimingCapacity q (N + 1) ∧ PsiN q N (clippedTimingCapacity q (N + 1)) = 0 ∧
      ∀ x, 0 < x → PsiN q N x = 0 → x = clippedTimingCapacity q (N + 1)) ∧
    (∀ (u : ℕ → ℝ), (∀ j ∈ Finset.Icc 1 (N + 1), 0 < u j) →
      (∑ j ∈ Finset.Icc 1 (N + 1), u j = 1) → ∀ x, 0 < x →
        PsiN q N x ≤ dualW q N u x 0 ∧ (dualW q N u x 0 < 0 → clippedTimingCapacity q (N + 1) < x)) ∧
    capNats q < clippedTimingCapacity q (N + 1) := by
  obtain ⟨hanti, hcont, _, _⟩ := psiN_properties hq0 hq1 hN
  obtain ⟨heq, _⟩ := clippedTimingCapacity_eq_clippedProgram_zero hq0 hq1 hN
  obtain ⟨hb, hz⟩ := clippedCapNats_spec hq0 hq1 hN
  rw [heq]
  refine ⟨hanti, hcont, ⟨hb, hz, ?_⟩, ?_, capNats_lt_clippedProgram_zero hq0 hq1 hN⟩
  · intro x hx hzero
    exact hanti.injOn hx hb (hzero.trans hz.symm)
  · intro u hu hsum x hx
    exact clippedProgram_dual_bound hq0 hq1 hN u hu hsum hx

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``CensoredFlow.exists_clipped_realization, ``clippedTimingCapacity_eq_clippedProgram_zero,
      ``theorem5_clipped_capacity_program] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
