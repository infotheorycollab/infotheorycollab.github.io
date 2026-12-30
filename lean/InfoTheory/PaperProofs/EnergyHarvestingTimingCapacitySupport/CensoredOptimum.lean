import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredStrictOptimum
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredFlowPositiveApproximation

/-! Removing strict feasibility from the censored optimum and crossing penalty. -/

noncomputable section

open Classical Filter
open scoped Topology

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

variable {q : ℝ} {n : ℕ}

private theorem tendsto_edge_of_coords {S : ℕ → CensoredFlow q n} {F : CensoredFlow q n}
    (h : Tendsto (fun m => (S m).coordinates) atTop (𝓝 F.coordinates)) (i j : ℕ) :
    Tendsto (fun m => (S m).pi i j) atTop (𝓝 (F.pi i j)) := by
  have h' := (edgeEval n i j).continuous_of_finiteDimensional.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, edgeEval_coordinates] using h'

private theorem tendsto_condEnt_of_coords {S : ℕ → CensoredFlow q n} {F : CensoredFlow q n}
    (h : Tendsto (fun m => (S m).coordinates) atTop (𝓝 F.coordinates)) :
    Tendsto (fun m => (S m).condEnt) atTop (𝓝 F.condEnt) := by
  have h' := ((objectiveEval q n).continuous_of_finiteDimensional.continuousAt.tendsto.comp h).neg
  simpa only [Function.comp_def, objectiveEval_coordinates, neg_neg] using h'

/-- For an arbitrary prescribed output, every noncrossing censored flow
minimizes conditional entropy, and a competitor with a crossing pays the
same positive penalty obtained under strict feasibility. -/
theorem noncrossing_optimal_with_penalty (hq0 : 0 < q) (hq1 : q < 1)
    (F G : CensoredFlow q n) (hG : G.NonCrossing)
    (hFG : ∀ j, 1 ≤ j → j ≤ n + 1 → G.outP j = F.outP j) :
    G.condEnt ≤ F.condEnt ∧
    ∀ i h j k, i < h → h < j → j < k → k ≤ n + 1 →
      min (F.pi i k) (F.pi h j) * crossingPenalty
        (censoredGrid q n i) (censoredGrid q n h) (censoredGrid q n j) (censoredGrid q n k) ≤
          F.condEnt - G.condEnt := by
  let δ (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hδ (m : ℕ) : 0 < δ m := by unfold δ; positivity
  have hδ1 (m : ℕ) : δ m ≤ 1 := by
    unfold δ
    have h := (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U := uniformFuture q n
  let Fδ (m : ℕ) := F.convexMix U (δ m) (hδ m).le (hδ1 m)
  have hFδ (m i j : ℕ) (hij : i < j) (hj : j ≤ n + 1) : 0 < (Fδ m).pi i j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hδ1 m)) (F.nonneg i j))
      (mul_pos (hδ m) (uniformFuture_pos q n hij hj))
  choose H hHOut hHnc hHgap using fun m => (Fδ m).exists_noncrossing_optimum_of_positive hq0 hq1 (hFδ m)
  have hFδlim : Tendsto (fun m => (Fδ m).coordinates) atTop (𝓝 F.coordinates) := by
    apply tendsto_pi_nhds.2
    intro e
    change Tendsto (fun m => (1 - δ m) * F.coordinates e + δ m * U.coordinates e) atTop (𝓝 (F.coordinates e))
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hδlim).mul_const (F.coordinates e)).add
        (hδlim.mul_const (U.coordinates e))
  let B : Set (Edge n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 (2 ^ (n + 1)))
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨x, hxB, φ, hφ, hLim⟩ := hB.isSeqCompact (fun m => (H m).coordinates_mem_box)
  let A := constraintEval q n
  have hAc := A.continuous_of_finiteDimensional
  have hAseq (m : ℕ) : A (H (φ m)).coordinates = A (Fδ (φ m)).coordinates :=
    (H (φ m)).constraintEval_coords_eq (Fδ (φ m)) (hHOut (φ m))
  have hLA : Tendsto (fun m => A (H (φ m)).coordinates) atTop (𝓝 (A x)) := hAc.continuousAt.tendsto.comp hLim
  have hRA : Tendsto (fun m => A (Fδ (φ m)).coordinates) atTop (𝓝 (A F.coordinates)) :=
    hAc.continuousAt.tendsto.comp (hFδlim.comp hφ.tendsto_atTop)
  have hxA : A x = A F.coordinates := tendsto_nhds_unique hLA (by simpa only [hAseq] using hRA)
  obtain ⟨P, hP, hPOut⟩ := F.exists_coordinates_of_constraintEval x
    (fun e => (hxB e (Set.mem_univ e)).1) hxA
  have hPconv : Tendsto (fun m => (H (φ m)).coordinates) atTop (𝓝 P.coordinates) := hP.symm ▸ hLim
  have hPnc : P.NonCrossing := by
    intro i h j k hih hhj hjk hk
    have hProd := (tendsto_edge_of_coords hPconv i k).mul (tendsto_edge_of_coords hPconv h j)
    have hz (m : ℕ) : (H (φ m)).pi i k * (H (φ m)).pi h j = 0 := by
      rcases hHnc (φ m) i h j k hih hhj hjk hk with hl | hr
      · rw [hl, zero_mul]
      · rw [hr, mul_zero]
    change Tendsto (fun m => (H (φ m)).pi i k * (H (φ m)).pi h j) atTop (𝓝 (P.pi i k * P.pi h j)) at hProd
    simp_rw [hz] at hProd
    exact mul_eq_zero.mp (tendsto_nhds_unique hProd tendsto_const_nhds)
  have hEq (i j : ℕ) : P.pi i j = G.pi i j :=
    pi_eq_of_nonCrossing_of_outP_eq hq0 hq1 P G hPnc hG
      (fun j hj hjn => (hPOut j hj hjn).trans (hFG j hj hjn).symm) i j
  have hCond : P.condEnt = G.condEnt := by simp [CensoredFlow.condEnt, hEq]
  have hT := tendsto_condEnt_of_coords hPconv
  rw [hCond] at hT
  have hFconv := hFδlim.comp hφ.tendsto_atTop
  have hFT : Tendsto (fun m => (Fδ (φ m)).condEnt) atTop (𝓝 F.condEnt) :=
    tendsto_condEnt_of_coords hFconv
  have hEvent (m : ℕ) := hHgap (φ m) (Fδ (φ m)) (fun _ _ _ => rfl)
  refine ⟨le_of_tendsto_of_tendsto hT hFT (Eventually.of_forall (fun m => (hEvent m).1)), ?_⟩
  intro i h j k hih hhj hjk hk
  let D := crossingPenalty (censoredGrid q n i) (censoredGrid q n h) (censoredGrid q n j) (censoredGrid q n k)
  have hMinCont : Continuous (fun z : ℝ × ℝ => min z.1 z.2) := continuous_min
  have hMin := hMinCont.continuousAt.tendsto.comp
    ((tendsto_edge_of_coords hFconv i k).prodMk_nhds (tendsto_edge_of_coords hFconv h j))
  have hDelta : Tendsto (fun m => (Fδ (φ m)).condEnt - (H (φ m)).condEnt) atTop
      (𝓝 (F.condEnt - G.condEnt)) := hFT.sub hT
  exact le_of_tendsto_of_tendsto (hMin.mul_const D) hDelta
    (Eventually.of_forall (fun m => (hEvent m).2 i h j k hih hhj hjk hk))

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``CensoredFlow.noncrossing_optimal_with_penalty
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "CensoredFlow.noncrossing_optimal_with_penalty depends on disallowed axioms: {extra}"
