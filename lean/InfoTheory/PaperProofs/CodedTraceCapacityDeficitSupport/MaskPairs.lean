import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.MaskLaw

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge OAI.TraceReconstruction Filter Topology

/-- The quantitative hard-pair hypothesis, with the same complete-trace law
and the uniform quantifier over every admissible integer sample budget. -/
def QuantitativePairs : Prop :=
  ∀ c : ℝ, c ∈ Set.Ioo 0 (1 / (4 * Real.log 2)) →
  ∀ (n : ℕ → ℕ) (q : ℕ → ℝ) (hq : ∀ k, q k ∈ Set.Ioo 0 1),
    Tendsto n atTop atTop →
    Tendsto (fun k => (q k)^3 * Real.log (n k)) atTop atTop →
    ∀ᶠ k in atTop, ∃ u v : Fin (n k) → Bool, u ≠ v ∧ ∀ T : ℕ,
      (T:ℝ) ≤ (n k:ℝ) ^ (c * Real.log ((q k)^3 * Real.log (n k))) →
      let W := traceDMC (q k) (hq k).1.le (hq k).2.le T (n k)
      tvDistance (dmcRow W u) (dmcRow W v) ≤ 1/4

/-- Supply the hard-pair hypothesis from the formal mask-law construction.
Specialize its restored-word argument to one block and success parameter 1. -/
theorem quantitative_pairs : QuantitativePairs := by
  intro c hc n q hq hn hscale
  obtain ⟨B,hB,ζ,hζ,hα⟩ := exists_source_slope hc.2
  have hnr : Tendsto (fun k => (n k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  let r := fun t => workingDeletion (q t)
  have hr (t) : r t ∈ Set.Ioc 0 (1/2:ℝ) := workingDeletion_Ioc (hq t)
  have hsc := subdivided_working_scale hnr hq hscale (by norm_num : (0:ℝ)<1)
  simp only [div_one] at hsc
  have hpair := source_final_pair_eventually B ζ hB hζ hnr hr hsc.2.1
  have herr := source_final_error_eventually B ζ hB hζ hnr hr hsc.2.1
  have hmargin := source_restored_exponent_margin B ζ c 1 (1^2/(64*1))
    hB hζ hc.1 hα (by norm_num) (by norm_num) hnr hq hscale
  simp only [div_one] at hmargin
  filter_upwards [hpair,herr,hmargin,hnr.eventually_ge_atTop 2] with t hp he hm hn2
  obtain ⟨U⟩ := hp
  have hN2 : 1 < (n t:ℝ) := by linarith
  have hk := (sourceHalfMoment_bounds B
    (sourceDepth B ζ ((r t)^3*Real.log (n t:ℝ)))
    (sourceDepth B ζ ((r t)^3*Real.log (n t:ℝ))) hB hN2).1
  obtain ⟨x,y,hxy,hTV⟩ := U.restored_words (by linarith only [(hr t).2])
    ⟨(hq t).1.le,(hq t).2.le⟩ (workingDeletion_bounds (hq t)).2.2 hk (n t) le_rfl
  refine ⟨x,y,hxy,fun m h => ?_⟩
  have hh := sample_tv_small (by norm_num : (1:ℝ) ∈ Set.Ioc 0 1)
    (by norm_num : (0:ℝ)<1) hN2.le
    (by have hd := (totalScoreExponent_bounds B
          (sourceDepth B ζ ((r t)^3 * Real.log (n t:ℝ))) hB).1
        linarith only [hd])
    (Nat.cast_nonneg m) (he U) (h.trans hm)
  simp only [mul_one] at hh
  have ht := hTV m
  rw [mask_tv_eq] at ht
  exact ht.trans hh

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  let axioms ← collectAxioms ``quantitative_pairs
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "Nonstandard axioms in mask-pair transfer: {extra}"
