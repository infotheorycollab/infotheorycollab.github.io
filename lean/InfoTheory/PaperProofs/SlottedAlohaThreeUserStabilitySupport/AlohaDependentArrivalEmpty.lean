import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDependentArrivalDrain
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A finite mean arrival rate below one forces a low-arrival block
with bounded initial workload. This works for dependent arrivals and
does not require a finite mean queue length. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

local instance : MeasurableSpace (List AlohaQueuePair) := ⊤
local instance : DiscreteMeasurableSpace (List AlohaQueuePair) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private theorem aloha_large_queue_box (π : PMF AlohaQueuePair) {r : ℝ} (hr : r < 1) :
    ∃ k : ℕ, r < π.toMeasure.real {q | alohaQueueTotal q ≤ k} := by
  let E := fun k : ℕ => {q : AlohaQueuePair | alohaQueueTotal q ≤ k}
  have hmon : Monotone E := fun _ _ hij _ hq => hq.trans hij
  have hU : (⋃ k, E k) = univ := by
    ext q
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨alohaQueueTotal q, (show alohaQueueTotal q ≤ alohaQueueTotal q from le_rfl)⟩
  have hlim : Tendsto (fun k => π.toMeasure (E k)) atTop (𝓝 1) := by
    change Tendsto (π.toMeasure ∘ E) atTop (𝓝 1)
    simpa only [hU, measure_univ] using tendsto_measure_iUnion_atTop (μ := π.toMeasure) hmon
  have hlimR : Tendsto (fun k => π.toMeasure.real (E k)) atTop (𝓝 (1 : ℝ)) := by
    change Tendsto (ENNReal.toReal ∘ (fun k => π.toMeasure (E k))) atTop (𝓝 (1 : ℝ))
    rw [← ENNReal.toReal_one]
    exact (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim
  exact (hlimR.eventually (Ioi_mem_nhds hr)).exists

/-- The empty state has positive stationary probability for any
exogenous block-arrival laws with common queue marginals and expected
total arrivals below one packet per slot. -/
theorem aloha_dependent_stationary_empty_mem_support (P : Params3) (π : PMF AlohaQueuePair)
    (r : ℝ) (_hr0 : 0 ≤ r) (hr1 : r < 1)
    (J : ℕ → PMF (AlohaQueuePair × List AlohaQueuePair))
    (hlen : ∀ n z, z ∈ (J n).support → z.2.length = n)
    (hstat : ∀ n k, k ≤ n →
      (J n).bind (fun z => (alohaAccessWord P n).map
        (fun B => alohaBlockState z.1 z.2 B k)) = π)
    (hqueue : ∀ n, (J n).map Prod.fst = π)
    (hInt : ∀ n, Integrable (fun z => ((z.2.map alohaQueueTotal).sum : ℝ)) (J n).toMeasure)
    (hmean : ∀ n, (∫ z, ((z.2.map alohaQueueTotal).sum : ℝ) ∂(J n).toMeasure) ≤ n * r) :
    (0, 0) ∈ π.support := by
  obtain ⟨K, hK⟩ := aloha_large_queue_box π hr1
  let E : Set AlohaQueuePair := {q | alohaQueueTotal q ≤ K}
  let m := π.toMeasure.real E
  change r < m at hK
  have hm0 := (sub_pos.mpr hK)
  obtain ⟨n, hn⟩ := exists_nat_gt ((K : ℝ) * m / (m - r))
  have hnlt : (n : ℝ) * r < ((n : ℝ) - K) * m := by
    have h := (div_lt_iff₀ hm0).mp hn
    nlinarith only [h]
  apply aloha_stationary_empty_of_low_arrival_block P π n (J n) (hstat n)
  by_contra! hbad
  let μ := (J n).toMeasure
  let A : Set (AlohaQueuePair × List AlohaQueuePair) := Prod.fst ⁻¹' E
  let f : (AlohaQueuePair × List AlohaQueuePair) → ℝ :=
    fun z => ((z.2.map alohaQueueTotal).sum : ℝ)
  have hMeas : MeasurableSet A := MeasurableSet.of_discrete
  have hmass : μ.real A = m := by
    have hMap : μ.map Prod.fst = π.toMeasure :=
      (PMF.toMeasure_map Prod.fst (J n) measurable_fst).trans (congrArg PMF.toMeasure (hqueue n))
    simpa only [m, measureReal_def, A] using
      congrArg ENNReal.toReal ((Measure.map_apply measurable_fst MeasurableSet.of_discrete).symm.trans
        (congrArg (fun ν : Measure AlohaQueuePair => ν E) hMap))
  have hSupport : ∀ᵐ z ∂μ, z ∈ (J n).support := by
    rw [ae_iff]
    exact ((J n).toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete).mpr disjoint_compl_right
  have hge : ∀ᵐ z ∂μ, A.indicator (fun _ => (n : ℝ) - K) z ≤ f z := by
    filter_upwards [hSupport] with z hz
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA]
      have hzK : alohaQueueTotal z.1 ≤ K := hzA
      have hb := hbad z hz (hlen n z hz)
      have hbR : (n : ℝ) ≤ (alohaQueueTotal z.1 : ℝ) + f z := by
        dsimp only [f]
        exact_mod_cast hb
      linarith [show (alohaQueueTotal z.1 : ℝ) ≤ K by exact_mod_cast hzK]
    · rw [indicator_of_notMem hzA]
      exact Nat.cast_nonneg _
  have hmean' := integral_mono_ae ((integrable_const _).indicator hMeas) (hInt n) hge
  rw [integral_indicator_const _ hMeas, hmass, smul_eq_mul, mul_comm m] at hmean'
  exact hnlt.not_ge (hmean'.trans (hmean n))

open Lean Elab Command in
run_cmd do
  let n := ``aloha_dependent_stationary_empty_mem_support
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
