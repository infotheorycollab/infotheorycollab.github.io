import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaOrderedSlots
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Lean.Util.CollectAxioms

/-! Tightness and the one-slot order imply convergence of the full empty-start law. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The lower rectangle below the two exclusive coordinate bounds. -/
def alohaQueueBox (i j : ℕ) : Set (ℕ × ℕ) := Iio i ×ˢ Iio j

theorem aloha_queueBox_lower (i j : ℕ) : IsLowerSet (alohaQueueBox i j) :=
  fun _ _ hxy hz => ⟨lt_of_le_of_lt hxy.1 hz.1, lt_of_le_of_lt hxy.2 hz.2⟩

theorem aloha_queueBox_finite (i j : ℕ) : (alohaQueueBox i j).Finite :=
  (Set.finite_lt_nat i).prod (Set.finite_lt_nat j)

private theorem singleton_measureReal_as_rectangles (μ : Measure (ℕ × ℕ)) [IsFiniteMeasure μ]
    (i j : ℕ) :
    μ.real {(i,j)} =
      μ.real (alohaQueueBox (i+1) (j+1)) - μ.real (alohaQueueBox i (j+1))
        - μ.real (alohaQueueBox (i+1) j) + μ.real (alohaQueueBox i j) := by
  let R := alohaQueueBox (i+1) (j+1)
  let X := alohaQueueBox i (j+1)
  let Y := alohaQueueBox (i+1) j
  have hcap : X ∩ Y = alohaQueueBox i j := by
    ext q
    simp [X,Y,alohaQueueBox]
    omega
  have hsub : X ∪ Y ⊆ R := by
    intro q hq
    simp only [X,Y,R,alohaQueueBox,mem_union,mem_prod,mem_Iio] at hq ⊢
    omega
  have hdiff : R \ (X ∪ Y) = {(i,j)} := by
    ext q
    simp only [X,Y,R,alohaQueueBox,mem_diff,mem_union,mem_prod,mem_Iio,mem_singleton_iff,
      Prod.ext_iff]
    omega
  have h₁ := measureReal_sdiff (μ := μ) hsub MeasurableSet.of_discrete
  have h₂ := measureReal_union_add_inter (μ := μ) (s := X) (t := Y) MeasurableSet.of_discrete
  rw [hdiff] at h₁
  rw [hcap] at h₂
  change μ.real {(i,j)} = μ.real R - μ.real X - μ.real Y + μ.real (alohaQueueBox i j)
  linarith

/-- Tight ordered queue laws converge pointwise as PMFs. Tightness supplies
a probability subsequential limit, and monotonicity of lower rectangles
then fixes every singleton limit along the full sequence. -/
theorem aloha_tight_ordered_pointwise_limit (p : ℕ → PMF (ℕ × ℕ))
    (hord : ∀ n, alohaOrderedCoupling (p n) (p (n+1)))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ n, (p n).toMeasure (alohaQueueBox k k)ᶜ ≤ ε) :
    ∃ π : PMF (ℕ × ℕ), ∀ q, Tendsto (fun n => (p n q).toReal) atTop (𝓝 (π q).toReal) := by
  let ν (n : ℕ) : ProbabilityMeasure (ℕ × ℕ) := ⟨(p n).toMeasure, inferInstance⟩
  have hT : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ℕ × ℕ)) : Measure (ℕ × ℕ)) | μ ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨k,hk⟩ := htight ε hε
    refine ⟨alohaQueueBox k k, (aloha_queueBox_finite k k).isCompact, ?_⟩
    rintro μ ⟨_, ⟨n,rfl⟩, rfl⟩
    exact hk n
  have hcompact := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨ν₀, _, φ, hφ, hφlim⟩ :=
    hcompact.isSeqCompact (fun n => subset_closure (mem_range_self n))
  let μ₀ : Measure (ℕ × ℕ) := ν₀
  letI : IsProbabilityMeasure μ₀ := ν₀.prop
  let π := μ₀.toPMF
  have CDF (i j : ℕ) :
      Tendsto (fun n => (p n).toMeasure.real (alohaQueueBox i j)) atTop
        (𝓝 (μ₀.real (alohaQueueBox i j))) := by
    let R := alohaQueueBox i j
    let f (n : ℕ) := (p n).toMeasure.real R
    have ha : Antitone f := antitone_nat_of_succ_le fun n =>
      ENNReal.toReal_mono (measure_ne_top _ _) (aloha_ordered_coupling_lower _ _ (hord n) R
        (aloha_queueBox_lower i j))
    have hf : Tendsto f atTop (𝓝 (⨅ n, f n)) :=
      tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨n,rfl⟩; exact measureReal_nonneg⟩
    have hR : IsClopen R := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have hsub := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hφlim (E := R) (by simp [hR])
    have hsubR : Tendsto (f ∘ φ) atTop (𝓝 (μ₀.real R)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hsub
    have heq := tendsto_nhds_unique (hf.comp hφ.tendsto_atTop) hsubR
    simpa only [f,R,heq] using hf
  refine ⟨π, ?_⟩
  rintro ⟨i,j⟩
  have h := (((CDF (i+1) (j+1)).sub (CDF i (j+1))).sub (CDF (i+1) j)).add (CDF i j)
  simp only [← singleton_measureReal_as_rectangles] at h
  simpa only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    π, Measure.toPMF_apply] using h

open Lean Elab Command in
run_cmd do
  for n in [``alohaQueueBox, ``aloha_queueBox_lower, ``aloha_queueBox_finite,
      ``aloha_tight_ordered_pointwise_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
