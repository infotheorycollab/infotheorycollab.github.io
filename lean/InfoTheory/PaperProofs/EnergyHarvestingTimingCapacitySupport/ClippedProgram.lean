import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedRelaxation
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredLinearProgram
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredFlowPositiveApproximation

/-! The clipped concave objective attains its maximum over the finite unit flow polytope. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

variable {q : ℝ} {N : ℕ}

private def psiEval (q : ℝ) (N : ℕ) (x : ℝ) (v : Edge N → ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (N + 1), negMulLog (outputEval q N j v)) + objectiveEval q N v -
    x * (∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) * outputEval q N j v) -
    outputEval q N (N + 1) v * Real.log (1 - Real.exp (-x))

private theorem psiEval_coordinates (x : ℝ) (F : CensoredFlow q N) :
    psiEval q N x F.coordinates = psiObj q N x F := by
  simp only [psiEval, F.outputEval_coordinates, F.objectiveEval_coordinates, psiObj,
    CensoredFlow.mutualInfo, CensoredFlow.meanCost, CensoredFlow.survMass, CensoredFlow.margEnt, sub_eq_add_neg]

private theorem psiEval_continuous (q : ℝ) (N : ℕ) (x : ℝ) : Continuous (psiEval q N x) := by
  have hp (j : ℕ) : Continuous (outputEval q N j) := (outputEval q N j).continuous_of_finiteDimensional
  have he : Continuous (negMulLog : ℝ → ℝ) := by
    unfold negMulLog
    exact Real.continuous_mul_log.neg
  unfold psiEval
  exact (((continuous_finsetSum _ (fun j _ => he.comp (hp j))).add
      (objectiveEval q N).continuous_of_finiteDimensional).sub
      (continuous_const.mul (continuous_finsetSum _ (fun j _ => continuous_const.mul (hp j))))).sub
      ((hp _).mul continuous_const)

/-- Equation (clipped-prog) is a maximum over the finite unit flow polytope. -/
theorem psiN_attains (q : ℝ) (N : ℕ) (x : ℝ) :
    ∃ F : CensoredFlow q N, psiObj q N x F = PsiN q N x ∧
      ∀ G : CensoredFlow q N, psiObj q N x G ≤ psiObj q N x F := by
  let K : Set (Edge N → ℝ) := {v | (∀ e, 0 ≤ v e) ∧
    ∀ i : ℕ, i ≤ N → conservationEval N i v = if i = 0 then 1 else 0}
  have hK (G : CensoredFlow q N) : G.coordinates ∈ K :=
    ⟨fun e => G.nonneg e.1.1 e.1.2, G.conservationEval_coordinates⟩
  have hne : K.Nonempty := ⟨(waitAllClippedFlow q N).coordinates, hK _⟩
  have hClosed : IsClosed K := by
    have heq : K = (⋂ e : Edge N, {v : Edge N → ℝ | 0 ≤ v e}) ∩
        ⋂ i : {i : ℕ // i ≤ N}, {v : Edge N → ℝ |
          conservationEval N i v = if (i : ℕ) = 0 then 1 else 0} := by
      ext v
      simp [K]
    rw [heq]
    exact (isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))).inter
      (isClosed_iInter (fun i => isClosed_eq (conservationEval N i).continuous_of_finiteDimensional continuous_const))
  have hBox : K ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (2 ^ (N + 1))) := by
    intro v hv
    let G : CensoredFlow q N := ofCoordinates v hv.1 hv.2
    simpa only [G, coordinates_ofCoordinates] using G.coordinates_mem_box
  have hCompact := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hClosed hBox
  obtain ⟨v, hv, hmax⟩ := hCompact.exists_isMaxOn hne (psiEval_continuous q N x).continuousOn
  let F : CensoredFlow q N := ofCoordinates v hv.1 hv.2
  have hF : F.coordinates = v := coordinates_ofCoordinates v hv.1 hv.2
  have hle (G : CensoredFlow q N) : psiObj q N x G ≤ psiObj q N x F := by
    rw [← psiEval_coordinates x G, ← psiEval_coordinates x F, hF]
    exact hmax (hK G)
  have hBound : BddAbove {z : ℝ | ∃ G : CensoredFlow q N, z = psiObj q N x G} :=
    ⟨psiObj q N x F, fun _ ⟨G, hG⟩ => hG ▸ hle G⟩
  exact ⟨F, le_antisymm (le_csSup hBound ⟨F, rfl⟩)
    (csSup_le ⟨_, F, rfl⟩ (fun _ ⟨G, hG⟩ => hG ▸ hle G)), hle⟩

/-- The objective is concave under mixtures of feasible unit flows. -/
theorem psiObj_convexMix_ge (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ)
    (F G : CensoredFlow q N) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) * psiObj q N x F + δ * psiObj q N x G ≤
      psiObj q N x (F.convexMix G δ hδ0 hδ1) := by
  let M := F.convexMix G δ hδ0 hδ1
  have hp (j : ℕ) : M.outP j = (1 - δ) * F.outP j + δ * G.outP j :=
    F.convexMix_outP G δ hδ0 hδ1 j
  have hMean : M.meanCost = (1 - δ) * F.meanCost + δ * G.meanCost := by
    simp only [CensoredFlow.meanCost, hp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  have hEnt : (1 - δ) * F.margEnt + δ * G.margEnt ≤ M.margEnt := by
    simp only [CensoredFlow.margEnt, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [hp]
    change (1 - δ) * negMulLog (F.outP j) + δ * negMulLog (G.outP j) ≤ _
    simpa only [Real.negMulLog_eq_neg, negMulLog, smul_eq_mul] using
      Real.concaveOn_negMulLog.2 (F.outP_nonneg hq0 hq1 j) (G.outP_nonneg hq0 hq1 j)
        (sub_nonneg.mpr hδ1) hδ0 (by ring)
  have hSurv : M.survMass = (1 - δ) * F.survMass + δ * G.survMass := hp (N + 1)
  have hCond : M.condEnt = (1 - δ) * F.condEnt + δ * G.condEnt :=
    F.convexMix_condEnt G δ hδ0 hδ1
  change _ ≤ psiObj q N x M
  simp only [psiObj, CensoredFlow.mutualInfo, hMean, hCond, hSurv]
  linarith

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``CensoredFlow.psiN_attains, ``CensoredFlow.psiObj_convexMix_ge] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
