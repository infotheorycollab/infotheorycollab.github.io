import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalInvariant
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalBatchMean
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaDirectFixedRate
import Mathlib.MeasureTheory.Integral.Prod
import Lean.Util.CollectAxioms

/-! The actual contention-epoch slot law of the physical continuous queue. -/

open MeasureTheory Filter Finset unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The incumbent queue and fresh interval batch at a contention epoch. -/
def alohaCTEpochQueueBatchLaw {m : ℕ} (rates : Fin m → ℝ≥0) (π : ProbabilityMeasure (AlohaCTState m)) :
    Measure (AlohaCTState m × AlohaCTState m) := (π : Measure (AlohaCTState m)).prod (alohaCTPhysicalBatchLaw rates).toMeasure

instance {m : ℕ} (rates : Fin m → ℝ≥0) (π : ProbabilityMeasure (AlohaCTState m)) :
    IsProbabilityMeasure (alohaCTEpochQueueBatchLaw rates π) := by unfold alohaCTEpochQueueBatchLaw; infer_instance

private theorem ct_slot_integrable {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound AEStronglyMeasurable.of_discrete B
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hf x)

private theorem ct_slot_iterate_abs {m : ℕ} (rates : Fin m → ℝ≥0) (f : AlohaCTState m → ℝ)
    {B : ℝ} (hf : ∀ x, |f x| ≤ B) (n : ℕ) (x : AlohaCTState m) :
    |(alohaCTArrivalStep rates)^[n] f x| ≤ B := by
  rw [← aloha_ct_fixed_batch_test rates f hf]
  calc
    _ ≤ ∫ a, |f (x + a)| ∂(alohaCTFixedCountBatch rates n).toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ _a, B ∂(alohaCTFixedCountBatch rates n).toMeasure := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _) (Eventually.of_forall fun a => hf (x + a))
    _ = _ := by simp only [integral_const, probReal_univ, one_smul]

/-- For a fixed incumbent queue, the actual independent contention
bits and interval batch realize the geometric epoch operator. -/
theorem aloha_ct_epoch_transition_test {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (f : AlohaCTState m → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) (q : AlohaCTState m) :
    (∫ z, f (alohaCTUpdate q (none, z.2) + z.1) ∂((alohaCTPhysicalBatchLaw rates).toMeasure.prod
      (generalAlohaBitLaw p₁ p))) =
      ∑' n, alohaCTBatchCountWeight (∑ i, (rates i : ℝ)) n *
        alohaCTContentionStep p₁ p ((alohaCTArrivalStep rates)^[n] f) q := by
  let μ := (alohaCTPhysicalBatchLaw rates).toMeasure
  let D := generalAlohaBitLaw p₁ p
  let U := fun b => alohaCTUpdate q (none, b)
  let F := fun (z : AlohaCTState m × (Bool × (Fin m → Bool))) => f (U z.2 + z.1)
  let L := ∑ i, (rates i : ℝ)
  let W := alohaCTBatchCountWeight L
  let w := fun b => (D.toPMF b).toReal
  let v := fun n b => (alohaCTArrivalStep rates)^[n] f (U b)
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (rates i).2
  have hR : 0 < 1 + L := by positivity
  have hW (n : ℕ) : 0 ≤ W n := by unfold W alohaCTBatchCountWeight; positivity
  have hsW : Summable W :=
    (summable_geometric_of_lt_one (div_nonneg hL hR.le) ((div_lt_one hR).mpr (by linarith))).div_const _
  have hsV (b : Bool × (Fin m → Bool)) : Summable (fun n => W n * v n b) := by
    refine (hsW.mul_right B).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW n)]
    exact mul_le_mul_of_nonneg_left (ct_slot_iterate_abs rates f hf n (U b)) (hW n)
  change (∫ z, F z ∂μ.prod D) = _
  rw [integral_prod_symm F (ct_slot_integrable (μ.prod D) (fun z => hf (U z.2 + z.1)))]
  change (∫ b, ∫ a, f (U b + a) ∂μ ∂D) = _
  have hBatch (b : Bool × (Fin m → Bool)) :
      (∫ a, f (U b + a) ∂μ) = ∑' n, W n * v n b := aloha_ct_physical_batch_test rates f hf (U b)
  rw [integral_congr_ae (Eventually.of_forall hBatch)]
  rw [← Measure.toPMF_toMeasure D, PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  change (∑ b, w b * ∑' n, W n * v n b) = _
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun b _ => (hsV b).mul_left (w b))]
  apply tsum_congr
  intro n
  change (∑ b, w b * (W n * v n b)) = W n * ∑ b, w b * v n b
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The actual departure-first slot with an independent physical interval
batch preserves the stationary physical queue law. -/
theorem aloha_ct_physical_slot_pushforward {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)) :
    (generalAlohaSlotMeasure (alohaCTEpochQueueBatchLaw rates π) p₁ p).map
      (generalAlohaNextQueues Prod.fst Prod.snd) = (π : Measure (AlohaCTState m)) := by
  let P := (π : Measure (AlohaCTState m))
  let μ := (alohaCTPhysicalBatchLaw rates).toMeasure
  let D := generalAlohaBitLaw p₁ p
  let next := generalAlohaNextQueues (Prod.fst : AlohaCTState m × AlohaCTState m → _) Prod.snd
  let e : (AlohaCTState m × AlohaCTState m) × (Bool × (Fin m → Bool)) ≃ᵐ
      AlohaCTState m × AlohaCTState m × (Bool × (Fin m → Bool)) := MeasurableEquiv.prodAssoc
  have he : ((P.prod μ).prod D).map e = P.prod (μ.prod D) := (measurePreserving_prodAssoc P μ D).map_eq
  have hn : Measurable next := Measurable.of_discrete
  change ((P.prod μ).prod D).map next = P
  ext S hS
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (((P.prod μ).prod D).map next).real S = P.real S
  let f := S.indicator (fun _ => (1 : ℝ))
  have hf (x : AlohaCTState m) : |f x| ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [f, Set.indicator, hx]
  let G := fun (z : AlohaCTState m × (AlohaCTState m × (Bool × (Fin m → Bool)))) =>
    f (alohaCTUpdate z.1 (none, z.2.2) + z.2.1)
  calc
    _ = ∫ x, f x ∂((P.prod μ).prod D).map next := (integral_indicator_one hS).symm
    _ = ∫ z, G (e z) ∂(P.prod μ).prod D := by
      rw [integral_map_of_stronglyMeasurable hn Measurable.of_discrete.stronglyMeasurable]
      rfl
    _ = ∫ z, G z ∂P.prod (μ.prod D) := by
      rw [← he, integral_map_of_stronglyMeasurable e.measurable Measurable.of_discrete.stronglyMeasurable]
    _ = ∫ q, ∫ z, G (q, z) ∂μ.prod D ∂P :=
      integral_prod G (ct_slot_integrable _ (fun z => hf (alohaCTUpdate z.1 (none, z.2.2) + z.2.1)))
    _ = ∫ q, (∑' n, alohaCTBatchCountWeight (∑ i, (rates i : ℝ)) n *
        alohaCTContentionStep p₁ p ((alohaCTArrivalStep rates)^[n] f) q) ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall fun q => aloha_ct_epoch_transition_test rates p₁ p f hf q
    _ = ∫ x, f x ∂P := aloha_ct_physical_contention_invariant rates p₁ p π hflux f hf
    _ = _ := integral_indicator_one hS

/-- The physical fixed-access inclusion follows from the canonical
empty-start stationary law, its generator balance and reachable class. -/
theorem aloha_ct_three_fixed_rate_of_physical_flux (rates : Fin 3 → ℝ≥0) (p : Fin 3 → I)
    (π : ProbabilityMeasure (AlohaCTState 3))
    (hstable : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p))
    (hclass : AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p)) :
    (fun i => (rates i : ℝ)) ∈ hatLambda (fun i => (p i : ℝ)) ∧
      (fun i => (rates i : ℝ)) ∈ regionM 3 := by
  let μ := alohaCTEpochQueueBatchLaw rates π
  let A := (alohaCTPhysicalBatchLaw rates).toMeasure
  have hQ : μ.map Prod.fst = (π : Measure (AlohaCTState 3)) := by
    unfold μ alohaCTEpochQueueBatchLaw
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hA : μ.map Prod.snd = A := by
    unfold μ alohaCTEpochQueueBatchLaw
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hints (i : Fin 3) : Integrable (fun a : AlohaCTState 3 => (a i : ℝ)) A :=
    (aloha_ct_physical_batch_coordinate_mean rates i).1
  have hslot : (generalAlohaSlotMeasure μ 0 p).map (generalAlohaNextQueues Prod.fst Prod.snd) = μ.map Prod.fst := by
    rw [hQ]
    exact aloha_ct_physical_slot_pushforward rates 0 p π hflux
  have hMean (i : Fin 3) : (∫ z : AlohaCTState 3 × AlohaCTState 3, (z.2 i : ℝ) ∂μ) = (rates i : ℝ) := by
    have hMap : (∫ a : AlohaCTState 3, (a i : ℝ) ∂μ.map Prod.snd) =
        ∫ z : AlohaCTState 3 × AlohaCTState 3, (z.2 i : ℝ) ∂μ :=
      integral_map_of_stronglyMeasurable measurable_snd Measurable.of_discrete.stronglyMeasurable
    rw [hA] at hMap
    exact hMap.symm.trans (aloha_ct_physical_batch_coordinate_mean rates i).2
  have hArr (i : Fin 3) : Integrable (fun z : AlohaCTState 3 × AlohaCTState 3 => (z.2 i : ℝ)) μ := by
    have hi := hints i
    rw [← hA] at hi
    exact hi.comp_measurable measurable_snd
  exact aloha_ct_three_fixed_rate_of_physical_stationarity μ rates p Prod.fst Prod.snd
    measurable_fst measurable_snd hslot hArr hMean
    π hQ.symm hstable hflux hclass

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_epoch_transition_test, ``aloha_ct_physical_slot_pushforward,
      ``aloha_ct_three_fixed_rate_of_physical_flux] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
