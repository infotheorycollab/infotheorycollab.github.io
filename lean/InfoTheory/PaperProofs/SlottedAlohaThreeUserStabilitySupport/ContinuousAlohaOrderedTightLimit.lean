import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaKernel
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Lean.Util.CollectAxioms

/-! Tight, ordered laws converge on the finite-dimensional queue lattice. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_singleton_lower_cdf {X : Type*} [PartialOrder X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (q : X)
    (hIio : MeasurableSet (Iio q)) :
    μ.real {q} = μ.real (Iic q) - μ.real (Iio q) := by
  have hEq : Iic q \ Iio q = {q} := by
    ext x
    simp only [Set.mem_sdiff, mem_Iic, mem_Iio, mem_singleton_iff]
    exact ⟨fun h => eq_of_le_of_not_lt h.1 h.2, fun h => h ▸ ⟨le_rfl, lt_irrefl _⟩⟩
  rw [← hEq, measureReal_sdiff (fun x hx => le_of_lt hx) hIio]

/-- For tight laws whose lower-set probabilities are nonincreasing, a
weak subsequential limit determines the singleton limit of the whole sequence. -/
theorem aloha_ct_ordered_tight_pmf_limit {m : ℕ} (P : ℕ → PMF (AlohaCTState m))
    (hOrder : ∀ S : Set (AlohaCTState m), IsLowerSet S → Antitone (fun n => (P n).toMeasure.real S))
    (hTight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set (AlohaCTState m), S.Finite ∧
      ∀ n, (P n).toMeasure Sᶜ ≤ ε) :
    ∃ π : PMF (AlohaCTState m), ∀ q,
      Tendsto (fun n => (P n q).toReal) atTop (𝓝 (π q).toReal) := by
  let ν := fun n : ℕ => (⟨(P n).toMeasure, inferInstance⟩ : ProbabilityMeasure (AlohaCTState m))
  have hT : IsTightMeasureSet
      {((μ : ProbabilityMeasure (AlohaCTState m)) : Measure (AlohaCTState m)) | μ ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨S, hS, hTail⟩ := hTight ε hε
    refine ⟨S, hS.isCompact, ?_⟩
    rintro μ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hTail n
  have hcompact := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨ν₀, _, ns, hns, hlim⟩ := hcompact.isSeqCompact (fun n => subset_closure (mem_range_self n))
  let μ := (ν₀ : Measure (AlohaCTState m))
  have hCDF (S : Set (AlohaCTState m)) (hS : IsLowerSet S) :
      Tendsto (fun n => (P n).toMeasure.real S) atTop (𝓝 (μ.real S)) := by
    let a := fun n => (P n).toMeasure.real S
    have hA : Tendsto a atTop (𝓝 (⨅ n, a n)) :=
      tendsto_atTop_ciInf (hOrder S hS) ⟨0, by rintro _ ⟨n, rfl⟩; exact measureReal_nonneg⟩
    have hSub := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hlim (E := S) (by simp)
    have hSubReal : Tendsto (a ∘ ns) atTop (𝓝 (μ.real S)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hSub
    have hEq := tendsto_nhds_unique (hA.comp hns.tendsto_atTop) hSubReal
    simpa only [a, hEq] using hA
  refine ⟨μ.toPMF, fun q => ?_⟩
  have hClosed := hCDF (Iic q) (fun _ _ hxy hy => hxy.trans hy)
  have hOpen := hCDF (Iio q) (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)
  have h := hClosed.sub hOpen
  simp only [← ct_singleton_lower_cdf _ q (show MeasurableSet (Iio q) from .of_discrete)] at h
  simpa only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.toPMF_apply] using h

open Lean Elab Command in
run_cmd do
  let n := ``aloha_ct_ordered_tight_pmf_limit
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
