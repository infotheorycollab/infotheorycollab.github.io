import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.TimeSharingEntropy
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.BlockEntropyCoarsening

/-! Time sharing with and without the time index in the conditioning variable. -/
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
open MimoIcConstantDof

variable {Ω Γ Δ Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  [MeasurableSpace Δ] [MeasurableSpace Y]

theorem coarsen_conditioning (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Γ) (y : Ω → Y) (hv : Measurable v) (hy : Measurable y)
    (Q : Measure Y) [IsProbabilityMeasure Q] (f : Γ → Δ) (hf : Measurable f)
    (hKL : conditionalReferenceKL (μ.map (fun p ↦ (v p, y p))) Q ≠ ⊤) :
    conditionalReferenceKL (μ.map (fun p ↦ (f (v p), y p))) Q ≠ ⊤ := by
  let P := μ.map (fun p ↦ (v p, y p))
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hv.prodMk hy).aemeasurable).mpr inferInstance
  have h := conditionalReferenceKL_coarsen P Q f hf
  unfold P at h
  rw [Measure.map_map (hf.prodMap measurable_id) (hv.prodMk hy)] at h
  exact ne_top_of_le_ne_top hKL h

theorem time_coarsening [StandardBorelSpace Γ] [Nonempty Γ]
    [StandardBorelSpace Y] [Nonempty Y] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Fin n → Ω → Γ) (y : Fin n → Ω → Y)
    (hv : ∀ i, Measurable (v i)) (hy : ∀ i, Measurable (y i))
    (Q : Measure Y) [IsProbabilityMeasure Q] (c : Y → ℝ) (hc : Measurable c)
    (hInt : ∀ i, Integrable (fun p ↦ c (y i p)) μ)
    (hKL : ∀ i, conditionalReferenceKL (μ.map (fun p ↦ (v i p, y i p))) Q ≠ ⊤) :
    let ν := (uniformFin hn).toMeasure.prod μ
    let P := ν.map (fun p ↦ (v p.1 p.2, y p.1 p.2))
    let avg := (∑ i, conditionalReferenceEntropy (μ.map (fun p ↦ (v i p, y i p))) Q c) / n
    conditionalReferenceKL P Q ≠ ⊤ ∧ avg ≤ conditionalReferenceEntropy P Q c ∧
      ∀ t : Γ → Fin n, Measurable t → (∀ i p, t (v i p) = i) →
        avg = conditionalReferenceEntropy P Q c := by
  intro ν P avg
  let F (p : Fin n × Ω) := ((p.1, v p.1 p.2), y p.1 p.2)
  let J := ν.map F
  have hF : Measurable F := (measurable_fst.prodMk (measurable_from_prod_countable_right hv)).prodMk
    (measurable_from_prod_countable_right hy)
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hJ : conditionalReferenceKL J Q ≠ ⊤ ∧ conditionalReferenceEntropy J Q c = avg := by
    unfold avg
    rw [div_eq_inv_mul]
    exact conditional_reference_entropy_time_average_finite hn μ v y hv hy Q c hc hInt hKL
  have hMap : J.map (Prod.map Prod.snd id) = P := by
    unfold J
    rw [Measure.map_map (measurable_snd.prodMap measurable_id) hF]
    rfl
  rw [← hMap, ← hJ.2]
  refine ⟨ne_top_of_le_ne_top hJ.1 (conditionalReferenceKL_coarsen J Q _ measurable_snd),
    conditionalReferenceEntropy_coarsen J Q c _ measurable_snd hJ.1, ?_⟩
  intro t ht hRecover
  refine conditional_reference_entropy_of_recovery J Q c Prod.snd (fun w ↦ (t w, w))
    measurable_snd (ht.prodMk measurable_id) ?_ hJ.1
  apply ae_map_iff hF.aemeasurable (by apply measurableSet_eq_fun <;> fun_prop) |>.mpr
  exact ae_of_all _ fun p ↦ Prod.ext (hRecover p.1 p.2) rfl

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
