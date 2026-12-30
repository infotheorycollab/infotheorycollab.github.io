import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCountableLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedConditionalEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedFlowMixture
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedPrefixStats
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedProgram

/-! The clipped finite-flow program bounds the Lagrangian of every measurable
clipped encoder. Each coded conditional row is refined at the finite cutoff. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

variable {q : ℝ} {N : ℕ}

private theorem DAGFlow.censor_condEnt_le_margEnt (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) : (F.censor N).condEnt ≤ (F.censor N).margEnt := by
  let G := F.censor N
  unfold CensoredFlow.condEnt CensoredFlow.margEnt
  apply Finset.sum_le_sum
  intro j hj
  have hjN := (Finset.mem_Icc.mp hj).2
  by_cases h : j ≤ N
  · rw [F.censor_outP_eq h]
    apply (Finset.sum_congr rfl ?_).le.trans (F.condEnt_column_le_margEnt hq0 hq1 j)
    intro i hi
    have hiN := (Finset.mem_range.mp hi).le.trans h
    simp only [DAGFlow.censor, h, ↓reduceIte, censoredWeight, censoredGrid, hiN, edgeWeight]
  · have heq : j = N + 1 := by omega
    subst j
    have h1 : ∑ i ∈ Finset.range (N + 1), G.pi i (N + 1) = 1 := by
      rw [G.in_sum _ (by omega) le_rfl]
      simp [G, DAGFlow.censor, show ¬ N + 1 ≤ N by omega]
    have hn (i : ℕ) (hi : i ∈ Finset.range (N + 1)) : 0 ≤ censoredWeight q N i (N + 1) := by
      have hiN : i ≤ N := by have := Finset.mem_range.mp hi; omega
      simpa [censoredWeight, censoredGrid, hiN] using (xGrid_pos hq1 i).le
    simpa only [smul_eq_mul, Real.negMulLog_eq_neg, negMulLog, CensoredFlow.outP, G] using
      Real.concaveOn_negMulLog.le_map_sum
        (t := Finset.range (N + 1)) (w := fun i => G.pi i (N + 1)) (p := fun i => censoredWeight q N i (N + 1))
        (fun i _ => G.nonneg i (N + 1)) h1 hn

/-- A clipped timing law has Lagrangian at most the printed finite maximum. -/
theorem ClippedCausalLaw.lagrangian_le_program {q : ℝ} {α : Type*} [MeasurableSpace α] {N : ℕ}
    (L : ClippedCausalLaw q (N + 1) α) (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    L.mutualInfo - x * L.mean ≤ PsiN q N x := by
  let m := N + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  let P := L.physicalLaw hm hq0 hq1
  let C := L.countableProfile hm hq0 hq1
  let D := P.encodedProfileStrategy hq0 hq1 (m + 1)
  let R (u : ℕ) := efFlow hq0 hq1 (D.conditionalDist hq0 hq1 u) (D.conditionalDist_feasible hq0 hq1 u)
  let F (u : ℕ) := (R u).censor N
  have hrow (u j : ℕ) (hj : j ≤ N) : (F u).outP j = (C.conditionalDist hm hq0 hq1 u).p j := by
    rw [DAGFlow.censor_outP_eq _ hj, efFlow_outP]
    change causalWaitMass q (MeasurableCausalLaw.decodedWait (m + 1) u) j =
      causalWaitMass q (C.decision u) j
    unfold causalWaitMass
    apply tsum_congr
    intro g
    by_cases hg : g ≤ m
    · simp only [C, m, ClippedCausalLaw.countableProfile, ClippedCausalLaw.decision, min_eq_left hg]
    · have hge : m ≤ MeasurableCausalLaw.decodedWait (m + 1) u g :=
        (Nat.le_of_not_ge hg).trans (MeasurableCausalLaw.decodedWait_ge (m + 1) u g)
      have hC := C.decision_ge_clip u g
      rw [min_eq_right (Nat.le_of_not_ge hg)] at hC
      have hjm : j < m := Nat.lt_succ_of_le hj
      simp [ne_of_gt (hjm.trans_le hge), ne_of_gt (hjm.trans_le hC)]
  have hsink (u : ℕ) : (F u).outP (N + 1) = (C.conditionalDist hm hq0 hq1 u).surv N :=
    (C.conditionalDist hm hq0 hq1 u).prefixSink_eq (F u) (hrow u)
  have hr0 (u : ℕ) : xGrid q N ≤ (F u).outP (N + 1) := by
    change xGrid q N ≤ ((R u).censor N).outP (N + 1)
    rw [DAGFlow.censor_outP_sink (R u) hq0 hq1]
    have heq : ((R u).toDistN hq0 hq1).p = (D.conditionalDist hq0 hq1 u).p :=
      funext (efFlow_outP hq0 hq1 _ _)
    unfold DistN.surv
    rw [heq]
    exact D.conditionalDist_feasible hq0 hq1 u N
  have hc (u : ℕ) : (F u).condEnt ≤ C.rowEntropy u := by
    let d := C.conditionalDist hm hq0 hq1 u
    have hh := d.censored_entropy_le (C.conditionalDist_finiteMean hm hq0 hq1 u) N
    rw [d.prefixEntropy_eq (F u) (hrow u) (hsink u)] at hh
    exact ((R u).censor_condEnt_le_margEnt hq0 hq1 N).trans hh
  obtain ⟨G, hGOut, hGCond⟩ := CensoredFlow.exists_countableMixture_functionals D.prob D.prob_hasSum D.prob_nonneg F
  have hPout (j : ℕ) (hj : j ≤ N) : G.outP j = C.output j := by
    have hI := integral_countable (integrable_waitTableMass C.auxiliaryLaw C.decision C.measurable_decision hq0 hq1 j)
    change C.output j = ∑' u, D.prob u * causalWaitMass q (C.decision u) j at hI
    rw [hI, ← (hGOut j).tsum_eq]
    exact tsum_congr (fun u => congrArg (D.prob u * ·) (hrow u j hj))
  let E := C.outputDist hm hq0 hq1
  have hS : G.outP (N + 1) = E.surv N := E.prefixSink_eq G hPout
  have hs : 0 < E.surv N := by
    have ha := D.prob_hasSum.mul_right (xGrid q N)
    have h := ha.summable.tsum_le_tsum
      (fun u => mul_le_mul_of_nonneg_left (hr0 u) (D.prob_nonneg u)) (hGOut (N + 1)).summable
    rw [ha.tsum_eq, one_mul, (hGOut (N + 1)).tsum_eq, hS] at h
    exact (xGrid_pos hq1 N).trans_le h
  have hEnt := C.integrable_rowEntropy hm hq0 hq1
  have hNneg (u : ℕ) : 0 ≤ (F u).condEnt := by
    unfold CensoredFlow.condEnt
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro i hi
    have hij := Finset.mem_range.mp hi
    have hjN := (Finset.mem_Icc.mp hj).2
    have hiN : i ≤ N := by omega
    have hj' : censoredGrid q N j ≤ censoredGrid q N i := by
      by_cases h : j ≤ N
      · simpa [censoredGrid, h, hiN] using (xGrid_strictAnti hq0 hq1 hij).le
      · simp [censoredGrid, h, hiN, (xGrid_pos hq1 i).le]
    have hW : censoredWeight q N i j ≤ 1 := by
      have h0 : 0 ≤ censoredGrid q N j := by
        unfold censoredGrid
        split_ifs
        · exact (xGrid_pos hq1 j).le
        · exact le_rfl
      have h1 : censoredGrid q N i ≤ 1 := by simpa [censoredGrid, hiN] using xGrid_le_one hq0 hq1 i
      unfold censoredWeight
      linarith
    exact mul_nonneg ((F u).nonneg i j) (negMulLog_nonneg (sub_nonneg.mpr hj') hW)
  have hIntC : Integrable (fun u => (F u).condEnt) (C.auxiliaryLaw : Measure ℕ) :=
    hEnt.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by rw [Real.norm_of_nonneg (hNneg u)]; exact hc u))
  have hIntEq := integral_countable hIntC
  change (∫ u, (F u).condEnt ∂(C.auxiliaryLaw : Measure ℕ)) = ∑' u, D.prob u * (F u).condEnt at hIntEq
  have hEntLe : G.condEnt ≤ ∫ u, C.rowEntropy u ∂(C.auxiliaryLaw : Measure ℕ) := by
    rw [← hGCond.tsum_eq, ← hIntEq]
    exact integral_mono hIntC hEnt hc
  have hMarg := E.entropy_sub_cost_le_censor C.finiteMean N hx hs
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hMarg
  have hBound : E.entropy - x * E.mean ≤ G.margEnt - x * G.meanCost - G.survMass * Real.log (1 - Real.exp (-x)) := by
    have hE := E.prefixEntropy_eq G hPout hS
    have hM := E.prefixMean_eq G hPout hS
    have hSurv : G.survMass = E.surv N := hS
    rw [hSurv]
    linarith [congrArg (x * ·) hM]
  have hCprog : C.mutualInfo - x * C.mean ≤ psiObj q N x G := by
    change E.entropy - (∫ u, C.rowEntropy u ∂(C.auxiliaryLaw : Measure ℕ)) - x * E.mean ≤ _
    unfold psiObj CensoredFlow.mutualInfo
    linarith
  obtain ⟨H, hH, hmax⟩ := CensoredFlow.psiN_attains q N x
  obtain ⟨_, hmean, hMI⟩ := L.countableProfile_functionals hm hq0 hq1
  rw [← hmean, ← hMI, ← hH]
  exact hCprog.trans (hmax G)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``ClippedCausalLaw.lagrangian_le_program
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "ClippedCausalLaw.lagrangian_le_program depends on disallowed axioms: {extra}"
