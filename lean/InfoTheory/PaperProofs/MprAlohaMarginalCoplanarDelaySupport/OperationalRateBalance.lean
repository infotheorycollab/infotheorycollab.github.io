import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQueueRateBalance
import Lean.Util.CollectAxioms

/-! Rate balance for a stationary MPR slot with no assumption on stationary queue moments. -/

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem integral_finite_event {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ι) (hX : Measurable X) (F : Finset ι) :
    (∫ z, ({z | X z ∈ F} : Set Ω).indicator (1 : Ω → ℝ) z ∂μ) =
      ∑ a ∈ F, μ.real {z | X z = a} := by
  classical
  have hm (a : ι) : MeasurableSet {z | X z = a} :=
    hX (MeasurableSet.singleton a)
  change (∫ z, (X ⁻¹' (F : Set ι)).indicator (1 : Ω → ℝ) z ∂μ) =
    ∑ a ∈ F, μ.real (X ⁻¹' {a})
  exact (integral_indicator_one (hX MeasurableSet.of_discrete)).trans
    (sum_measureReal_preimage_singleton F (fun a _ => hm a)).symm

/-- The finite law of the transmitting set is a probability vector. -/
theorem mpr_transmit_weights_sum {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Finset (Fin N)) (hS : Measurable S) :
    ∑ s : Finset (Fin N), μ.real {z | S z = s} = 1 := by
  rw [← integral_finite_event μ S hS Finset.univ]
  simp

/-- The expected departure indicator is the mixture of the published throughput vertices.
The joint atom law is the reception-kernel law conditioned on the transmitting set. -/
theorem mpr_expected_departures {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C : MprChannel N)
    (S R : Ω → Finset (Fin N)) (hS : Measurable S) (hR : Measurable R)
    (hreceive : ∀ s r, μ.real {z | S z = s ∧ R z = r} =
      μ.real {z | S z = s} * C.q s r)
    (i : Fin N) :
    (∫ z, ({z | i ∈ R z} : Set Ω).indicator (1 : Ω → ℝ) z ∂μ) =
      ∑ s : Finset (Fin N), μ.real {z | S z = s} * C.vertex s i := by
  classical
  let F : Finset (Finset (Fin N)) := Finset.univ.filter fun r => i ∈ r
  let Z := fun z => (S z, R z)
  have hZ : Measurable Z := hS.prodMk hR
  have hpre : {z | i ∈ R z} =
      {z | Z z ∈ (Finset.univ : Finset (Finset (Fin N))) ×ˢ F} := by
    ext z
    simp [Z, F]
  rw [hpre, integral_finite_event μ Z hZ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro s _
  have hatom (r : Finset (Fin N)) :
      {z | Z z = (s, r)} = {z | S z = s ∧ R z = r} := by
    ext z
    simp [Z, Prod.mk.injEq]
  simp_rw [hatom, hreceive, ← Finset.mul_sum, C.vertex_eq_marginal]
  congr 1
  symm
  apply Finset.sum_subset (s₁ := s.powerset.filter (fun r => i ∈ r))
  · exact fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩
  · intro r hr hn
    exact C.support s r fun h => hn (mem_filter.mpr
      ⟨mem_powerset.mpr h, (mem_filter.mp hr).2⟩)

/-- Operational stationary flow balance. The only integrability assumption is on arrivals. -/
theorem mpr_stationary_flow_balance {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C : MprChannel N)
    (S R : Ω → Finset (Fin N)) (Q A : Ω → Fin N → ℕ)
    (hS : Measurable S) (hR : Measurable R) (hQ : Measurable Q) (hA : Measurable A)
    (hreceive : ∀ s r, μ.real {z | S z = s ∧ R z = r} =
      μ.real {z | S z = s} * C.q s r)
    (hbusy : ∀ᵐ z ∂μ, ∀ i ∈ R z, 0 < Q z i)
    (hstat : μ.map (fun z => queueStep (Q z) (R z) (A z)) = μ.map Q)
    (harr : ∀ i, Integrable (fun z => (A z i : ℝ)) μ) :
    ∀ i : Fin N, (∫ z, (A z i : ℝ) ∂μ) =
      ∑ s : Finset (Fin N), μ.real {z | S z = s} * C.vertex s i := by
  intro i
  let next := fun z => queueStep (Q z) (R z) (A z)
  let dep := ({z | i ∈ R z} : Set Ω).indicator (1 : Ω → ℝ)
  have hnext : Measurable next :=
    (Measurable.of_discrete : Measurable
      (fun x : (Fin N → ℕ) × Finset (Fin N) × (Fin N → ℕ) =>
        queueStep x.1 x.2.1 x.2.2)).comp (hQ.prodMk (hR.prodMk hA))
  have hdep : Integrable dep μ :=
    (integrable_const (1 : ℝ)).indicator
      (hR (MeasurableSet.of_discrete : MeasurableSet {r : Finset (Fin N) | i ∈ r}))
  have hqi : Measurable (fun z => Q z i) := (measurable_pi_apply i).comp hQ
  have hni : Measurable (fun z => next z i) := (measurable_pi_apply i).comp hnext
  have hmap : μ.map (fun z => next z i) = μ.map (fun z => Q z i) := by
    change μ.map ((fun q => q i) ∘ next) = μ.map ((fun q => q i) ∘ Q)
    change μ.map next = μ.map Q at hstat
    rw [← Measure.map_map (measurable_pi_apply i) hnext,
      ← Measure.map_map (measurable_pi_apply i) hQ, hstat]
  have hupdate : ∀ᵐ z ∂μ, (next z i : ℝ) = (Q z i : ℝ) - dep z + (A z i : ℝ) := by
    filter_upwards [hbusy] with z hz
    by_cases hi : i ∈ R z
    · have hqi' : 1 ≤ Q z i := hz i hi
      simp [next, queueStep, dep, hi, Nat.cast_sub hqi']
    · simp [next, queueStep, dep, hi]
  have hbalance :=
    SlottedAlohaThreeUserStability.stationary_nat_queue_rate_balance μ
      (fun z => Q z i) (fun z => next z i) (fun z => (A z i : ℝ)) dep
      hqi hni hmap (harr i) hdep hupdate
  rw [← hbalance]
  exact mpr_expected_departures μ C S R hS hR hreceive i

/-- A stationary mean arrival vector lies in the convex hull of the transmission vertices. -/
theorem mpr_rate_mem_capacity {N : ℕ} (C : MprChannel N)
    (w : Finset (Fin N) → ℝ) (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1)
    (lam : Fin N → ℝ) (hbal : ∀ i, lam i = ∑ s, w s * C.vertex s i) :
    lam ∈ C.capacityRegion := by
  unfold MprChannel.capacityRegion
  refine mem_convexHull_of_exists_fintype w C.vertex hw hsum (fun s => ⟨s, rfl⟩) ?_
  ext i
  simpa using (hbal i).symm

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_transmit_weights_sum, ``mpr_expected_departures,
      ``mpr_stationary_flow_balance, ``mpr_rate_mem_capacity] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
