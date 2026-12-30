import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBranchCount
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.MonomialBarrierArc

/-! A strict crossing of the unit circle by the actual upper arc. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Set

variable {P : Params3}

private lemma coeff_ratio_continuousOn (law : ArrivalLaw) {l r : ℝ}
    (hl : 0 < l) (hr : r ≤ 1) :
    ContinuousOn (fun y => P.coeffC law y / P.coeffA law y) (Icc l r) := by
  have hA : ContinuousOn (P.coeffA law) (Icc l r) := by
    cases law
    · change ContinuousOn (fun y : ℝ => P.lam2 * (1 - P.s2 + P.s3 * (y⁻¹ - 1))) (Icc l r)
      have hi : ContinuousOn (fun y : ℝ => y⁻¹) (Icc l r) :=
        continuousOn_id.inv₀ fun _ hy => (hl.trans_le hy.1).ne'
      exact continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul (hi.sub continuousOn_const)))
    · change ContinuousOn (fun y : ℝ => P.lam2 * (1 + P.lam3 * (1 - y))) (Icc l r)
      fun_prop
  have hC : ContinuousOn (P.coeffC law) (Icc l r) := by cases law <;> exact continuousOn_const
  exact hC.div hA (fun y hy => (P.coeffA_pos_of_mem_Ioc law (hl.trans_le hy.1) (hy.2.trans hr)).ne')

/-- If the left endpoint is in the unit disk and the right endpoint is
outside it, the upper arc crosses the unit circle at one parameter only.
The point is nonreal and the actual kernel vanishes there. -/
theorem lemma1_upper_arc_unique_unit_crossing (hB1 : P.Branch1) (law : ArrivalLaw)
    {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r ≤ 1)
    (hDl : P.discX law l = 0) (hDr : P.discX law r = 0)
    (hneg : ∀ y ∈ Ioo l r, P.discX law y < 0)
    (hxL : ‖P.xPlusCurve law l‖ < 1) (hxR : 1 < ‖P.xPlusCurve law r‖) :
    ∃! y : ℝ, y ∈ Ioo l r ∧ ‖P.xPlusCurve law y‖ = 1 ∧
      0 < (P.xPlusCurve law y).im ∧ kernelR P law (P.xPlusCurve law y) y = 0 := by
  let f : ℝ → ℝ := fun y => P.coeffC law y / P.coeffA law y
  have hon (y : ℝ) (hy : y ∈ Icc l r) : ‖P.xPlusCurve law y‖ ^ 2 = f y := by
    have hy0 := hl.trans_le hy.1
    have hyl := hy.2.trans hr
    have hD : P.discX law y ≤ 0 := by
      rcases eq_or_lt_of_le hy.1 with he | he
      · simpa [← he, hDl]
      rcases eq_or_lt_of_le hy.2 with he' | he'
      · simpa [he', hDr]
      exact (hneg y ⟨he, he'⟩).le
    rw [Complex.sq_norm]
    exact xPlusCurve_normSq law (P.coeffA_pos_of_mem_Ioc law hy0 hyl) hD
  have hleft : f l < 1 := by
    rw [← hon l ⟨le_rfl, hlr.le⟩]
    simpa using pow_lt_pow_left₀ hxL (norm_nonneg _) (show 2 ≠ 0 by decide)
  have hright : 1 < f r := by
    rw [← hon r ⟨hlr.le, le_rfl⟩]
    simpa using pow_lt_pow_left₀ hxR zero_le_one (show 2 ≠ 0 by decide)
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hlr.le (coeff_ratio_continuousOn (P := P) law hl hr)
    (show (1 : ℝ) ∈ Icc (f l) (f r) from ⟨hleft.le, hright.le⟩)
  change f y = 1 at hfy
  have hyI : y ∈ Ioo l r := by
    refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
    · intro he
      rw [he, hfy] at hleft
      exact (lt_irrefl _) hleft
    · intro he
      rw [← he, hfy] at hright
      exact (lt_irrefl _) hright
  have hxy : ‖P.xPlusCurve law y‖ = 1 := by
    have hs := (hon y hy).trans hfy
    nlinarith [norm_nonneg (P.xPlusCurve law y)]
  obtain ⟨him, hker, _⟩ := thm2_kernel_upper_arc hB1 law (hl.trans hyI.1) (hyI.2.trans_le hr) (hneg y hyI)
  refine ⟨y, ⟨hyI, hxy, him, hker⟩, ?_⟩
  intro z hz
  have hfz : f z = 1 := by
    rw [← hon z ⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1, one_pow]
  have hmono : StrictMonoOn f (Ioc 0 (1 : ℝ)) := lemma1_normSq_strictMono hB1 law
  exact hmono.injOn ⟨hl.trans hz.1.1, hz.1.2.le.trans hr⟩ ⟨hl.trans hyI.1, hyI.2.le.trans hr⟩
    (hfz.trans hfy.symm)

open Lean Elab Command in
run_cmd do
  let n := ``lemma1_upper_arc_unique_unit_crossing
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
