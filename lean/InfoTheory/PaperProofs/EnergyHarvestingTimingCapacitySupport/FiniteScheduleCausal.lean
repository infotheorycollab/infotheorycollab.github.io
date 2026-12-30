import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteScheduleLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCapacityFlow

/-! A finite weighted family of schedules is a finite-alphabet causal
timing strategy with the same rate as the corresponding schedule law. -/

noncomputable section

open scoped BigOperators
open Classical MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

variable {ι : Type*} [Fintype ι]

private def indexedWeight (a : ι → ℝ) (u : ℕ) : ℝ :=
  if hu : u < Fintype.card ι then a ((Fintype.equivFin ι).symm ⟨u, hu⟩) else 0

private def indexedSchedule (C : ι → Continuation 0) (u : ℕ) : Continuation 0 :=
  if hu : u < Fintype.card ι then C ((Fintype.equivFin ι).symm ⟨u, hu⟩) else unitStep 0

private lemma indexedWeight_zero (a : ι → ℝ) {u : ℕ} (hu : u ∉ Finset.range (Fintype.card ι)) :
    indexedWeight a u = 0 :=
  dite_eq_right (fun h => hu (Finset.mem_range.mpr h))

private lemma indexedWeight_tsum (a : ι → ℝ) (C : ι → Continuation 0)
    (f : Continuation 0 → ℝ) :
    (∑' u, indexedWeight a u * f (indexedSchedule C u)) = ∑ k, a k * f (C k) := by
  rw [tsum_eq_sum (s := Finset.range (Fintype.card ι))
    (fun u hu => by rw [indexedWeight_zero a hu, zero_mul]), ← Fin.sum_univ_eq_sum_range]
  simp only [indexedWeight, indexedSchedule, Fin.is_lt, dite_true]
  exact (Fintype.equivFin ι).symm.sum_comp (fun k => a k * f (C k))

/-- Apply the deterministic first attempt to each finite auxiliary index. -/
def finiteScheduleStrategy (q : ℝ) (a : ι → ℝ) (C : ι → Continuation 0) (ha : ∀ i, 0 ≤ a i)
    (ha_sum : (∑ i, a i) = 1) (hC : ∀ i, ((C i).pathFlow q).FiniteMean) : DiscreteStrategy q where
  prob := indexedWeight a
  prob_nonneg u := by
    unfold indexedWeight
    split_ifs
    · exact ha _
    · exact le_rfl
  prob_hasSum := by
    have hs : Summable (indexedWeight a) := summable_of_ne_finset_zero
      (s := Finset.range (Fintype.card ι)) (fun _ hu => indexedWeight_zero a hu)
    have heq := indexedWeight_tsum a C (fun _ => 1)
    simp only [mul_one, ha_sum] at heq
    simpa only [heq] using hs.hasSum
  wait u g := (indexedSchedule C u).firstAttempt g
  wait_ge u g _ := (indexedSchedule C u).firstAttempt_ge g
  condOut u j := ((indexedSchedule C u).pathFlow q).outP j
  condOut_def u j := (indexedSchedule C u).pathFlow_outP_eq_firstAttempt q j
  finiteMean := by
    have hp (j : ℕ) :
        (∑' u, indexedWeight a u * ((indexedSchedule C u).pathFlow q).outP j) =
          ∑ k, a k * ((C k).pathFlow q).outP j :=
      indexedWeight_tsum a C (fun S => (S.pathFlow q).outP j)
    simp_rw [hp, Finset.mul_sum]
    exact summable_sum (fun k _ => ((hC k).mul_left (a k)).congr (fun j => by ring))

theorem finiteScheduleStrategy_support (q : ℝ) (a : ι → ℝ) (C : ι → Continuation 0)
    (ha : ∀ i, 0 ≤ a i) (ha_sum : (∑ i, a i) = 1)
    (hC : ∀ i, ((C i).pathFlow q).FiniteMean) :
    (finiteScheduleStrategy q a C ha ha_sum hC).SupportLe (Fintype.card ι) :=
  ⟨Finset.range (Fintype.card ι), by simp, fun _ => indexedWeight_zero a⟩

/-- The operational objective of the finite causal strategy equals the
schedule-law objective, including the weighted conditional entropy. -/
theorem finiteScheduleStrategy_rate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : ι → ℝ) (C : ι → Continuation 0) (ha : ∀ i, 0 ≤ a i) (ha_sum : (∑ i, a i) = 1)
    (hC : ∀ i, ((C i).pathFlow q).FiniteMean) :
    (finiteScheduleStrategy q a C ha ha_sum hC).rate = scheduleLawRate q (finiteScheduleLaw a C) := by
  letI : IsProbabilityMeasure (finiteScheduleLaw a C) := finiteScheduleLaw_probability a C ha ha_sum
  let D := finiteScheduleStrategy q a C ha ha_sum hC
  let F := flowOfMeasure q (finiteScheduleLaw a C)
  obtain ⟨hF, hout, _, hH⟩ := finiteScheduleLaw_functionals hq0 hq1 a C ha ha_sum hC
  have heq (j : ℕ) : D.outP j = F.outP j := by
    change (∑' u, indexedWeight a u * ((indexedSchedule C u).pathFlow q).outP j) = _
    rw [indexedWeight_tsum a C (fun S => (S.pathFlow q).outP j), hout]
  have hμ : ScheduleLawFiniteMean q (finiteScheduleLaw a C) :=
    (scheduleLawFiniteMean_iff q _).mpr hF
  change D.rate = _
  rw [scheduleLawRate_eq_flow hq0 hq1 _ hμ]
  unfold DiscreteStrategy.rate DiscreteStrategy.meanT DiscreteStrategy.mutualInfo DAGFlow.rate DAGFlow.mean
    DAGFlow.mutualInfo DAGFlow.margEnt
  simp_rw [heq]
  congr 2
  change (∑' u, indexedWeight a u * ((indexedSchedule C u).pathFlow q).margEnt) = F.condEnt
  exact (indexedWeight_tsum a C (fun S => (S.pathFlow q).margEnt)).trans hH.symm

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``Continuation.finiteScheduleStrategy_rate
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "Continuation.finiteScheduleStrategy_rate depends on disallowed axioms: {extra}"
