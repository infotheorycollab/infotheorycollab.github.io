import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalOutput

/-! The abstract strategy interface admits entropy data that cannot come
from a causal timing law. Its refinement hypothesis is therefore empty. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The abstract interface permits geometric output and mutual information
equal to output entropy. A finite-mean flow with the same geometric output
has strictly positive conditional entropy. -/
theorem generalTimingStrategy_counterexample :
    ∃ S : GeneralTimingStrategy (1 / 2 : ℝ),
      (∀ t, S.outDist.p t = geomPMF (1 / 2) t) ∧ S.mutualInfo = S.outDist.entropy ∧
      ∀ F : DAGFlow (1 / 2 : ℝ), F.FiniteMean →
        (∀ t, F.outP t = S.outDist.p t) → F.mutualInfo < S.mutualInfo := by
  let q : ℝ := 1 / 2
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  let F₀ := tailTestFlow q 1 le_rfl
  let w := F₀.toDistN hq0 hq1
  have hw (t : ℕ) : w.p t = geomPMF q t := by
    change (tailTestFlow q 1 le_rfl).outP t = _
    rw [tailTestFlow_outP (t := 1) le_rfl]
    by_cases ht : t = 1
    · subst t
      norm_num [xGrid, geomPMF, q]
    by_cases ht0 : t = 0
    · subst t
      simp [geomPMF]
    have ht1 : 1 < t := by omega
    simp [ht, ht0, ht1, xGrid, geomPMF]
  have hFeas : w.Feasible q := by
    intro t
    rw [w.surv_eq_one_sub_sum]
    simp_rw [hw]
    rw [geomPMF_sum_range]
    linarith
  let S : GeneralTimingStrategy q :=
    { outDist := w
      feasible := hFeas
      finiteMean := (tailTestFlow_props hq0 hq1 (t := 1) le_rfl).1
      mutualInfo := w.entropy
      mi_nonneg := tsum_nonneg (fun t => negMulLog_nonneg (w.nonneg t) (w.le_one t))
      mi_le_ent := le_rfl }
  refine ⟨S, hw, rfl, ?_⟩
  intro F hF hOut
  have hH : F.margEnt = w.entropy :=
    tsum_congr (fun t => congrArg negMulLog (hOut t))
  have hcond := F.condEnt_pos hq0 hq1 (F.condEnt_summable hq0 hq1 hF)
  change F.margEnt - F.condEnt < w.entropy
  linarith

/-- The original `kernel_refinement` field is impossible under the abstract
strategy interface. It must be restated for actual causal waiting functions. -/
theorem standardAnalysisInput_isEmpty : IsEmpty StandardAnalysisInput := by
  refine ⟨fun std => ?_⟩
  obtain ⟨S, _, _, hS⟩ := generalTimingStrategy_counterexample
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 : ℝ) / 2 < 1 := by norm_num
  obtain ⟨F, hF, hOut, hle⟩ := std.kernel_refinement hq0 hq1 S
  exact (not_lt_of_ge hle) (hS F hF hOut)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``generalTimingStrategy_counterexample, ``standardAnalysisInput_isEmpty] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
