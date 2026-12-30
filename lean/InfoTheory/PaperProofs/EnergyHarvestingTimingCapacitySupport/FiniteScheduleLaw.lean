import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleLawOptimality

/-! Finite atomic schedule laws and the linear identities for their time
means, output masses, and conditional entropies. -/

noncomputable section

open scoped BigOperators ENNReal
open Classical MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

variable {ι : Type*} [Fintype ι]

/-- The probability law obtained by mixing finitely many schedules, with
each index contributing its weight even if schedules coincide. -/
def finiteScheduleLaw (a : ι → ℝ) (C : ι → Continuation 0) : Measure (Continuation 0) :=
  Measure.sum (fun i => ENNReal.ofReal (a i) • Measure.dirac (C i))

lemma finiteScheduleLaw_probability (a : ι → ℝ) (C : ι → Continuation 0)
    (ha : ∀ i, 0 ≤ a i) (ha_sum : (∑ i, a i) = 1) :
    IsProbabilityMeasure (finiteScheduleLaw a C) := by
  constructor
  rw [finiteScheduleLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), ha_sum, ENNReal.ofReal_one]

lemma finiteScheduleLaw_concentrated (a : ι → ℝ) (C : ι → Continuation 0) :
    finiteScheduleLaw a C (Set.range C)ᶜ = 0 := by
  classical
  have hS (D : Continuation 0) : MeasurableSet ({D} : Set (Continuation 0)) := by
    have heq : ({D} : Set (Continuation 0)) = ⋂ n : ℕ, {S : Continuation 0 | S.s n = D.s n} := by
      ext S
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
      refine ⟨fun h _ => by rw [h], fun h => ?_⟩
      cases S with
      | mk s hs hsm =>
        cases D with
        | mk d hd hdm =>
          change ∀ n, s n = d n at h
          cases funext h
          rfl
    rw [heq]
    exact MeasurableSet.iInter (fun n => measurable_schedule_coordinate n (measurableSet_singleton _))
  letI : MeasurableSingletonClass (Continuation 0) := ⟨hS⟩
  have hr : MeasurableSet (Set.range C) := (Set.finite_range C).measurableSet
  rw [finiteScheduleLaw, Measure.sum_apply _ hr.compl, tsum_fintype]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.smul_apply, Measure.dirac_apply' _ hr.compl, Set.indicator_of_notMem]
  · simp
  · exact fun h => h ⟨i, rfl⟩

private lemma finiteScheduleLaw_pi (q : ℝ) (a : ι → ℝ) (C : ι → Continuation 0)
    (ha : ∀ i, 0 ≤ a i) (ha_sum : (∑ i, a i) = 1) (i j : ℕ) :
    letI := finiteScheduleLaw_probability a C ha ha_sum
    (flowOfMeasure q (finiteScheduleLaw a C)).pi i j = ∑ k, a k * ((C k).pathFlow q).pi i j := by
  change (finiteScheduleLaw a C (traverses i j)).toReal = _
  rw [finiteScheduleLaw, Measure.sum_apply _ (measurableSet_traverses i j), tsum_fintype,
    ENNReal.toReal_sum (fun k _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha k),
    Measure.dirac_apply' _ (measurableSet_traverses i j), pathFlow_pi_indicator]
  by_cases h : C k ∈ traverses i j <;> simp [h]

private lemma finiteScheduleLaw_column (q : ℝ) (a : ι → ℝ) (C : ι → Continuation 0)
    (ha : ∀ i, 0 ≤ a i) (ha_sum : (∑ i, a i) = 1) (A : ℕ → ℕ → ℝ) (j : ℕ) :
    letI := finiteScheduleLaw_probability a C ha ha_sum
    (∑ i ∈ Finset.range j, (flowOfMeasure q (finiteScheduleLaw a C)).pi i j * A i j) =
      ∑ k, a k * (∑ i ∈ Finset.range j, ((C k).pathFlow q).pi i j * A i j) := by
  simp_rw [finiteScheduleLaw_pi q a C ha ha_sum, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  exact Finset.sum_comm

/-- Finite schedule mixtures reproduce the finite weighted sums of their
coordinates and their mean and entropy costs. -/
theorem finiteScheduleLaw_functionals {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : ι → ℝ) (C : ι → Continuation 0) (ha : ∀ i, 0 ≤ a i) (ha_sum : (∑ i, a i) = 1)
    (hC : ∀ i, ((C i).pathFlow q).FiniteMean) :
    letI := finiteScheduleLaw_probability a C ha ha_sum
    let F := flowOfMeasure q (finiteScheduleLaw a C)
    F.FiniteMean ∧
      (∀ j, F.outP j = ∑ k, a k * ((C k).pathFlow q).outP j) ∧
      F.mean = ∑ k, a k * ((C k).pathFlow q).mean ∧
      F.condEnt = ∑ k, a k * ((C k).pathFlow q).margEnt := by
  letI : IsProbabilityMeasure (finiteScheduleLaw a C) := finiteScheduleLaw_probability a C ha ha_sum
  intro F
  have hout (j : ℕ) : F.outP j = ∑ k, a k * ((C k).pathFlow q).outP j :=
    finiteScheduleLaw_column q a C ha ha_sum (edgeWeight q) j
  have hm (j : ℕ) : (j : ℝ) * F.outP j = ∑ k, a k * ((j : ℝ) * ((C k).pathFlow q).outP j) := by
    rw [hout, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hs (k : ι) : Summable (fun j : ℕ => a k * ((j : ℝ) * ((C k).pathFlow q).outP j)) :=
    (hC k).mul_left _
  refine ⟨?_, hout, ?_, ?_⟩
  · simp only [DAGFlow.FiniteMean, hm]
    exact summable_sum (fun k _ => hs k)
  · simp only [DAGFlow.mean, hm]
    rw [Summable.tsum_finsetSum (fun k _ => hs k)]
    simp only [tsum_mul_left]
  · let A (i j : ℕ) := negMulLog (edgeWeight q i j)
    have hcol (j : ℕ) : (∑ i ∈ Finset.range j, F.pi i j * A i j) =
        ∑ k, a k * (∑ i ∈ Finset.range j, ((C k).pathFlow q).pi i j * A i j) :=
      finiteScheduleLaw_column q a C ha ha_sum A j
    have hs (k : ι) : Summable (fun j => a k *
        (∑ i ∈ Finset.range j, ((C k).pathFlow q).pi i j * A i j)) :=
      (((C k).pathFlow q).condEnt_summable hq0 hq1 (hC k)).mul_left _
    have heq (k : ι) : ((C k).pathFlow q).margEnt = ((C k).pathFlow q).condEnt :=
      sub_eq_zero.mp ((C k).pathFlow_mutualInfo q)
    simp_rw [heq]
    change (∑' j, ∑ i ∈ Finset.range j, F.pi i j * A i j) = _
    simp_rw [hcol]
    rw [Summable.tsum_finsetSum (fun k _ => hs k)]
    simp only [tsum_mul_left, DAGFlow.condEnt, A]

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``Continuation.finiteScheduleLaw_functionals
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "Continuation.finiteScheduleLaw_functionals depends on disallowed axioms: {extra}"
