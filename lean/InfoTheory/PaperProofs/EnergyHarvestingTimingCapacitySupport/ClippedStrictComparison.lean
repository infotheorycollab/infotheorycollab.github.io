import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedProgram
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedTailEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowAttainment

/-! Strict comparison between the finite program's root and the physical capacity. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The positive root selected by the finite program. -/
theorem clippedCapNats_spec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    0 < clippedCapNats q N ∧ PsiN q N (clippedCapNats q N) = 0 := by
  rw [clippedCapNats, dite_eq_left ⟨hq0, hq1, hN⟩]
  exact (Classical.choose_spec (theorem5_clipped_unique_zero hq0 hq1 hN)).1

/-- The printed dual recursion bounds the true finite maximum. A strictly
negative certificate puts the root strictly below the test point. -/
theorem clippedProgram_dual_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N)
    (u : ℕ → ℝ) (hu_pos : ∀ j ∈ Finset.Icc 1 (N + 1), 0 < u j)
    (hu_sum : ∑ j ∈ Finset.Icc 1 (N + 1), u j = 1) {x : ℝ} (hx : 0 < x) :
    PsiN q N x ≤ dualW q N u x 0 ∧ (dualW q N u x 0 < 0 → clippedCapNats q N < x) := by
  obtain ⟨F, hF, _⟩ := CensoredFlow.psiN_attains q N x
  have hle := hF ▸ theorem5_dual_certificate hq0 hq1 N u hu_pos hu_sum hx F
  refine ⟨hle, fun hneg => ?_⟩
  by_contra! hge
  obtain ⟨hb, hzero⟩ := clippedCapNats_spec hq0 hq1 hN
  have hmono := (psiN_properties hq0 hq1 hN).1
  have hle' : PsiN q N (clippedCapNats q N) ≤ PsiN q N x := hmono.antitoneOn hx hb hge
  rw [hzero] at hle'
  linarith

/-- The physical capacity is strictly below the finite program's root. The
optimizing physical law loses positive conditional entropy under censoring. -/
theorem capNats_lt_clippedProgram_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    capNats q < clippedCapNats q N := by
  obtain ⟨⟨hc, _⟩, F, hF, hopt, _, hFull, _⟩ :=
    proposition2_attainment_of_exists hq0 hq1 (capNats_attained_flow hq0 hq1)
  let P := F.toDistN hq0 hq1
  have hp : 0 < F.outP (N + 1) := hFull _ (by omega)
  have hs : 0 < P.surv N := by
    have h := P.surv_sub_succ N
    change P.surv N - P.surv (N + 1) = F.outP (N + 1) at h
    linarith [P.surv_nonneg (N + 1)]
  have hce := F.censor_condEnt_lt hq0 hq1 hF N hp
  have hm := F.margEnt_sub_cost_le_censor hF hq0 hq1 N hc hs
  have hpos : 0 < psiObj q N (capNats q) (F.censor N) := by
    unfold lagrangian DAGFlow.mutualInfo at hopt
    unfold psiObj CensoredFlow.mutualInfo
    linarith
  obtain ⟨G, hG, hMax⟩ := CensoredFlow.psiN_attains q N (capNats q)
  have hPsi : 0 < PsiN q N (capNats q) := hG ▸ hpos.trans_le (hMax (F.censor N))
  by_contra! hge
  obtain ⟨hb, hzero⟩ := clippedCapNats_spec hq0 hq1 hN
  have hmono := (psiN_properties hq0 hq1 hN).1
  have hle : PsiN q N (capNats q) ≤ PsiN q N (clippedCapNats q N) := hmono.antitoneOn hb hc hge
  rw [hzero] at hle
  linarith

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``clippedCapNats_spec, ``clippedProgram_dual_bound, ``capNats_lt_clippedProgram_zero] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
