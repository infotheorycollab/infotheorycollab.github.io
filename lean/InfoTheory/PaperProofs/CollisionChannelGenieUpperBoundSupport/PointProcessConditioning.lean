import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Poisson.Basic
import Lean.Util.CollectAxioms

/-! Conditional laws of the locations in finite Poisson cell configurations. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

/-- A finite configuration with an ordering of the points within its cell. -/
abbrev PoissonCellConfiguration (α : Type*) := Σ n : ℕ, Fin n → α

variable {α : Type*} [MeasurableSpace α]

private theorem measurable_configuration_mk (n : ℕ) :
    Measurable (Sigma.mk (β := fun k : ℕ => Fin k → α) n) := by
  intro B hB
  exact (MeasurableSpace.measurableSet_iInf.mp hB) n

theorem measurable_configuration_count :
    Measurable (fun x : PoissonCellConfiguration α => x.1) := by
  intro E hE
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun _ : Fin n → α => n) ⁻¹' E)
  exact measurable_const hE

/-- Configurations whose total number of points belongs to `E`. -/
def poissonCellCountEvent (α : Type*) (E : Set ℕ) : Set (PoissonCellConfiguration α) :=
  (fun x => x.1) ⁻¹' E

theorem measurableSet_poissonCellCountEvent (E : Set ℕ) :
    MeasurableSet (poissonCellCountEvent α E) :=
  (show MeasurableSet E from .of_discrete).preimage measurable_configuration_count

/-- Draw a Poisson count and then draw that many independent points of law `ν`. -/
def poissonConfigurationLaw (r : ℝ≥0) (ν : Measure α) : Measure (PoissonCellConfiguration α) :=
  Measure.sum fun n => (poissonMeasure r {n}) •
    (Measure.pi (fun _ : Fin n => ν)).map (Sigma.mk n)

private theorem poisson_configuration_slice (r : ℝ≥0) (ν : Measure α) (n : ℕ)
    {B : Set (PoissonCellConfiguration α)} (hB : MeasurableSet B) :
    poissonConfigurationLaw r ν (poissonCellCountEvent α {n} ∩ B) =
      poissonMeasure r {n} * ((Measure.pi (fun _ : Fin n => ν)).map (Sigma.mk n)) B := by
  have hSlice := (measurableSet_poissonCellCountEvent (α := α) {n}).inter hB
  rw [poissonConfigurationLaw, Measure.sum_apply _ hSlice, tsum_eq_single n]
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_configuration_mk n) hSlice,
      Measure.map_apply (measurable_configuration_mk n) hB]
    have hc : (Sigma.mk (β := fun k : ℕ => Fin k → α) n) ⁻¹'
        (poissonCellCountEvent α {n} ∩ B) = (Sigma.mk n) ⁻¹' B := by
      ext x
      simp [poissonCellCountEvent]
    rw [hc]
  · intro m hm
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_configuration_mk m) hSlice]
    have hc : (Sigma.mk (β := fun k : ℕ => Fin k → α) m) ⁻¹'
        (poissonCellCountEvent α {n} ∩ B) = ∅ := by
      ext x
      simp [poissonCellCountEvent, hm]
    rw [hc, measure_empty, mul_zero]

/-- The count under the spatial law has precisely the specified Poisson distribution. -/
theorem poisson_configuration_count_map (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] :
    (poissonConfigurationLaw r ν).map (fun x => x.1) = poissonMeasure r := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply measurable_configuration_count (measurableSet_singleton n)]
  change poissonConfigurationLaw r ν (poissonCellCountEvent α {n}) = _
  rw [← inter_univ (poissonCellCountEvent α {n}), poisson_configuration_slice r ν n MeasurableSet.univ,
    Measure.map_apply (measurable_configuration_mk n) MeasurableSet.univ, preimage_univ,
    measure_univ, mul_one]

private theorem poisson_configuration_count_event (r : ℝ≥0) (ν : Measure α)
    [IsProbabilityMeasure ν] (E : Set ℕ) :
    poissonConfigurationLaw r ν (poissonCellCountEvent α E) = poissonMeasure r E := by
  rw [← poisson_configuration_count_map r ν,
    Measure.map_apply measurable_configuration_count (show MeasurableSet E from .of_discrete)] <;> rfl

instance (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (poissonConfigurationLaw r ν) := by
  refine ⟨?_⟩
  rw [← preimage_univ (f := fun x : PoissonCellConfiguration α => x.1)]
  exact (poisson_configuration_count_event r ν univ).trans measure_univ

private theorem poisson_count_nonzero_of_mem {r : ℝ≥0} (hr : 0 < r) {n : ℕ} {E : Set ℕ}
    (hn : n ∈ E) : poissonMeasure r E ≠ 0 := by
  have hpos := poissonMeasure_real_singleton_pos n hr
  have hn₀ : poissonMeasure r {n} ≠ 0 := by
    intro h
    simp only [measureReal_def, h, ENNReal.toReal_zero, lt_self_iff_false] at hpos
  exact ne_of_gt ((pos_iff_ne_zero.mpr hn₀).trans_le (measure_mono (singleton_subset_iff.mpr hn)))

/-- The entire ordered configuration conditional on count `n` is the `n`-fold
product of the location law, embedded in the count-`n` configurations. -/
theorem poisson_configuration_given_count (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    (hr : 0 < r) (n : ℕ) :
    cond (poissonConfigurationLaw r ν) (poissonCellCountEvent α {n}) =
      (Measure.pi (fun _ : Fin n => ν)).map (Sigma.mk n) := by
  ext B hB
  rw [cond_apply (measurableSet_poissonCellCountEvent {n}), poisson_configuration_count_event,
    poisson_configuration_slice r ν n hB, ← mul_assoc,
    ENNReal.inv_mul_cancel (poisson_count_nonzero_of_mem hr (mem_singleton n)) (measure_ne_top _ _),
    one_mul]

/-- A finite spatial cell has the Poisson count of mean `μ C` and the location
law obtained by normalizing `μ.restrict C`. -/
def spatialPoissonCellLaw (μ : Measure α) (C : Set α) : Measure (PoissonCellConfiguration α) :=
  poissonConfigurationLaw (μ C).toNNReal (cond μ C)

/-- Conditional on a singleton cell, its actual point has the normalized
restriction of the spatial intensity. -/
theorem spatial_poisson_singleton_location (μ : Measure α) (C : Set α)
    (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞) :
    cond (spatialPoissonCellLaw μ C) (poissonCellCountEvent α {1}) =
      (cond μ C).map (fun x => ⟨1, fun _ => x⟩) := by
  let ν := cond μ C
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hC₀ hCfin
  have hmk : Measurable (fun x : α => fun _ : Fin 1 => x) :=
    measurable_pi_iff.mpr (fun _ => measurable_id)
  have hone : Measure.pi (fun _ : Fin 1 => ν) = ν.map (fun x => fun _ : Fin 1 => x) := by
    apply Measure.pi_eq
    intro B hB
    rw [Measure.map_apply hmk (MeasurableSet.univ_pi hB), Fin.prod_univ_one]
    congr 1
    ext x
    simp [Set.mem_pi, Fin.forall_fin_one]
  change cond (poissonConfigurationLaw (μ C).toNNReal ν) (poissonCellCountEvent α {1}) = _
  rw [poisson_configuration_given_count _ ν (ENNReal.toNNReal_pos hC₀ hCfin), hone,
    Measure.map_map (measurable_configuration_mk 1) hmk] <;> rfl

/-- Rectangular conditioning on finitely many cells preserves the product law
of the full random elements in the cells. -/
theorem conditional_pi_rectangle {ι : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (β i)) [∀ i, IsFiniteMeasure (μ i)]
    (E : ∀ i, Set (β i)) (hE : ∀ i, MeasurableSet (E i)) :
    cond (Measure.pi μ) (univ.pi E) = Measure.pi (fun i => cond (μ i) (E i)) := by
  classical
  have hinv (s : Finset ι) : (∏ i ∈ s, μ i (E i))⁻¹ = ∏ i ∈ s, (μ i (E i))⁻¹ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        ENNReal.mul_inv (Or.inr (ENNReal.prod_ne_top (fun j _ => measure_ne_top (μ j) (E j))))
          (Or.inl (measure_ne_top (μ i) (E i))), ih]
  refine (Measure.pi_eq (μ := fun i => cond (μ i) (E i)) fun B hB => ?_).symm
  rw [cond_apply (MeasurableSet.univ_pi hE), ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi,
    hinv, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => (cond_apply (hE i) (μ i) (B i)).symm)

/-- In the product spatial cell model, conditioning on nonempty sets of possible
counts has positive probability and leaves independent full configurations. -/
theorem spatial_poisson_cells_given_counts {ι : Type*} [Fintype ι] (μ : Measure α)
    (C : ι → Set α) (E : ι → Set ℕ) (hC₀ : ∀ i, μ (C i) ≠ 0)
    (hCfin : ∀ i, μ (C i) ≠ ∞) (hE : ∀ i, (E i).Nonempty) :
    let laws := fun i => spatialPoissonCellLaw μ (C i)
    let events := fun i => poissonCellCountEvent α (E i)
    0 < Measure.pi laws (univ.pi events) ∧
      cond (Measure.pi laws) (univ.pi events) = Measure.pi (fun i => cond (laws i) (events i)) := by
  let laws := fun i => spatialPoissonCellLaw μ (C i)
  let events := fun i => poissonCellCountEvent α (E i)
  letI (i : ι) : IsProbabilityMeasure (cond μ (C i)) :=
    cond_isProbabilityMeasure_of_finite (hC₀ i) (hCfin i)
  letI (i : ι) : IsProbabilityMeasure (laws i) :=
    inferInstanceAs (IsProbabilityMeasure (poissonConfigurationLaw (μ (C i)).toNNReal (cond μ (C i))))
  change 0 < Measure.pi laws (univ.pi events) ∧
    cond (Measure.pi laws) (univ.pi events) = Measure.pi (fun i => cond (laws i) (events i))
  refine ⟨?_, conditional_pi_rectangle laws events (fun i => measurableSet_poissonCellCountEvent (E i))⟩
  rw [Measure.pi_pi]
  apply pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _
  obtain ⟨n, hn⟩ := hE i
  change poissonConfigurationLaw (μ (C i)).toNNReal (cond μ (C i)) (poissonCellCountEvent α (E i)) ≠ 0
  rw [poisson_configuration_count_event]
  exact poisson_count_nonzero_of_mem (ENNReal.toNNReal_pos (hC₀ i) (hCfin i)) hn

open Lean Elab Command in
run_cmd do
  for n in [``poisson_configuration_count_map, ``poisson_configuration_given_count,
      ``spatial_poisson_singleton_location, ``conditional_pi_rectangle,
      ``spatial_poisson_cells_given_counts] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
