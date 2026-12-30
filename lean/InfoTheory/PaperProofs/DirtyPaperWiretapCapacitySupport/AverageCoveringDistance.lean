import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookBinLaw
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MeasurableCoveringDistance

/-! Expected discrepancy of a uniform message's randomly generated bin. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem finite_mass_sum {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (U : Measure M) [IsProbabilityMeasure U] :
    ∑ i, (U {i}).toReal = 1 := by
  have h : (∑ i, (1:ℝ≥0∞)*U {i}) = 1 := by
    rw [← lintegral_fintype]
    simp
  simpa only [one_mul, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun i _ => measure_ne_top U {i})] using congrArg ENNReal.toReal h

/-- The actual message-weighted distances for the whole iid book are
integrable and their average equals the particular-bin soft-covering bound. -/
theorem ensemble_coveredOutput_distance {M X Y : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Measure M) [IsProbabilityMeasure U] {m : ℕ} (hm : 0 < m)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (L : Y × X → ℝ) (hL : Measurable L) (hi : ∀ x, Integrable (fun y => L (y,x)) ν)
    (hn : ∀ y x, 0 ≤ L (y,x)) (h₁ : ∀ x, (∫ y, L (y,x) ∂ν) = 1) :
    let W := Measure.pi (fun _ : M × Fin m => μ)
    let f := fun w : M × Fin m → X =>
      ∑ j, (U {j}).toReal * (tvDist (coveredOutput ν L (fun i => w (j,i))) ν / 2)
    Integrable f W ∧ (∫ w, f w ∂W) = expectedTV μ ν m L := by
  intro W f
  let δ := fun w : Fin m → X => tvDist (coveredOutput ν L w) ν / 2
  have hδ : Measurable δ := (coveredOutput_distance_measurable ν L hL hi hn).div_const 2
  have hδi : Integrable δ (books μ m) :=
    coveredOutput_distance_integrable hm (books μ m) ν L hL hi hn h₁
  let bin := fun j (w : M × Fin m → X) => fun i : Fin m => w (j,i)
  have hB (j : M) : Measurable (bin j) := Measurable.of_eval fun i => measurable_pi_apply (j,i)
  have hLaw (j : M) : W.map (bin j) = books μ m := book_bin_law μ j
  have hI (j : M) : Integrable (δ ∘ bin j) W := by
    apply (integrable_map_measure hδ.aestronglyMeasurable (hB j).aemeasurable).mp
    rwa [hLaw]
  have hW : Integrable f W := integrable_finsetSum _ fun j _ => (hI j).const_mul _
  refine ⟨hW, ?_⟩
  have hE (j : M) : (∫ w, δ (bin j w) ∂W) = expectedTV μ ν m L := by
    rw [← integral_map (hB j).aemeasurable hδ.aestronglyMeasurable, hLaw,
      expectedTV_eq_coveredOutput_distance μ ν L hi hn]
  change (∫ w, ∑ j, (U {j}).toReal * (δ ∘ bin j) w ∂W) = _
  rw [integral_finsetSum _ (fun j _ => (hI j).const_mul (U {j}).toReal)]
  simp only [integral_const_mul, Function.comp_apply, hE, ← Finset.sum_mul,
    finite_mass_sum U, one_mul]

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``ensemble_coveredOutput_distance
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "ensemble_coveredOutput_distance depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
