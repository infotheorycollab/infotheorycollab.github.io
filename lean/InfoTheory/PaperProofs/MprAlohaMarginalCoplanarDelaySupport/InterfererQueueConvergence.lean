import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererIterates
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoMarginalLaw
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaTightOrderedLimit
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaStationaryContinuity
import Lean.Util.CollectAxioms

/-! Actual convergence of the two interferers at subcritical marginal load. -/

open MeasureTheory Filter Set unitInterval
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

open SlottedAlohaThreeUserStability

noncomputable section

private def mprMarkedPairUpdate (q : ℕ × ℕ) (d a : Bool × Bool) : ℕ × ℕ :=
  (mprGeoGeoUpdate q.1 d.1 a.1, mprGeoGeoUpdate q.2 d.2 a.2)

private def mprInterfererCoupledStep (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (z : (ℕ × ℕ) × (ℕ × ℕ)) : PMF ((ℕ × ℕ) × (ℕ × ℕ)) :=
  D.bind fun d => (mprIndependentPair (mprBernoulli lam₂) (mprBernoulli lam₃)).map fun a =>
    (mprMarkedPairUpdate z.1 d a, mprMarkedPairUpdate z.2 d a)

private theorem mpr_marked_pair_order {q r : ℕ × ℕ} (h : q ≤ r) (d a : Bool × Bool) :
    mprMarkedPairUpdate q d a ≤ mprMarkedPairUpdate r d a :=
  ⟨Nat.add_le_add_right (Nat.sub_le_sub_right h.1 _) _,
    Nat.add_le_add_right (Nat.sub_le_sub_right h.2 _) _⟩

theorem mpr_interferer_ordered_step (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    {P Q : PMF (ℕ × ℕ)} (h : alohaOrderedCoupling P Q) :
    alohaOrderedCoupling (P.bind (mprInterfererKernel lam₂ lam₃ D))
      (Q.bind (mprInterfererKernel lam₂ lam₃ D)) := by
  obtain ⟨C, hP, hQ, hC⟩ := h
  refine ⟨C.bind (mprInterfererCoupledStep lam₂ lam₃ D), ?_, ?_, ?_⟩
  · rw [PMF.map_bind, ← hP, PMF.bind_map]
    congr 1
    funext z
    simp only [mprInterfererCoupledStep, PMF.map_bind, PMF.map_comp]
    rfl
  · rw [PMF.map_bind, ← hQ, PMF.bind_map]
    congr 1
    funext z
    simp only [mprInterfererCoupledStep, PMF.map_bind, PMF.map_comp]
    rfl
  · intro z hz
    obtain ⟨u, hu, hd⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    have hz' := (PMF.mem_support_bind_iff _ _ _).mp hd
    obtain ⟨d, _, ha⟩ := hz'
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    exact mpr_marked_pair_order (hC u hu) d a

private def mprInterfererEvolve (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (Q : PMF (ℕ × ℕ)) : ℕ → PMF (ℕ × ℕ)
  | 0 => Q
  | n+1 => (mprInterfererEvolve lam₂ lam₃ D Q n).bind (mprInterfererKernel lam₂ lam₃ D)

private theorem mpr_interferer_evolve_ordered (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (Q : PMF (ℕ × ℕ)) (n : ℕ) :
    alohaOrderedCoupling (mprInterfererIterate lam₂ lam₃ D n)
      (mprInterfererEvolve lam₂ lam₃ D Q n) := by
  induction n with
  | zero => exact aloha_empty_le_pmf Q
  | succ n ih => exact mpr_interferer_ordered_step lam₂ lam₃ D ih

private theorem mpr_interferer_empty_increasing (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (n : ℕ) :
    alohaOrderedCoupling (mprInterfererIterate lam₂ lam₃ D n)
      (mprInterfererIterate lam₂ lam₃ D (n+1)) := by
  induction n with
  | zero => exact aloha_empty_le_pmf _
  | succ n ih => exact mpr_interferer_ordered_step lam₂ lam₃ D ih

private theorem mpr_nat_tail_zero (ν : PMF ℕ) :
    Tendsto (fun k : ℕ => ν.toMeasure (Ici k)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hE : (⋂ k : ℕ, Ici k) = (∅ : Set ℕ) := by
    ext n
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false]
    intro hn
    exact (Nat.not_succ_le_self n) (hn (n+1))
  simpa only [hE, measure_empty, Function.comp_def] using
    tendsto_measure_iInter_atTop (μ := ν.toMeasure) (s := fun k : ℕ => Ici k)
      (fun _ => MeasurableSet.of_discrete.nullMeasurableSet)
      (fun _ _ h => Ici_subset_Ici.mpr h) ⟨0, measure_ne_top _ _⟩

private theorem mpr_same_margins_box_tail (P : ℕ → PMF (ℕ × ℕ)) (π₂ π₃ : PMF ℕ)
    (h₂ : ∀ n, (P n).map Prod.fst = π₂) (h₃ : ∀ n, (P n).map Prod.snd = π₃) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ n, (P n).toMeasure (alohaQueueBox k k)ᶜ ≤ ε := by
  intro ε hε
  have hh : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hg₂ := (mpr_nat_tail_zero π₂).eventually (Iio_mem_nhds hh)
  have hg₃ := (mpr_nat_tail_zero π₃).eventually (Iio_mem_nhds hh)
  obtain ⟨k, hk₂, hk₃⟩ := (hg₂.and hg₃).exists
  refine ⟨k, fun n => ?_⟩
  have hf : (P n).toMeasure (Prod.fst ⁻¹' Ici k) = π₂.toMeasure (Ici k) := by
    rw [← h₂ n, PMF.toMeasure_map_apply _ _ _ measurable_fst MeasurableSet.of_discrete]
  have hs : (P n).toMeasure (Prod.snd ⁻¹' Ici k) = π₃.toMeasure (Ici k) := by
    rw [← h₃ n, PMF.toMeasure_map_apply _ _ _ measurable_snd MeasurableSet.of_discrete]
  have hset : (alohaQueueBox k k)ᶜ = Prod.fst ⁻¹' Ici k ∪ Prod.snd ⁻¹' Ici k := by
    ext z
    change ¬ (z.1 < k ∧ z.2 < k) ↔ k ≤ z.1 ∨ k ≤ z.2
    omega
  rw [hset]
  apply (measure_union_le _ _).trans
  rw [hf, hs, ← ENNReal.add_halves ε]
  exact add_le_add hk₂.le hk₃.le

/-- Every subcritically loaded interferer pair has a proper stationary
empty-start limit, including when the two potential services are correlated. -/
theorem mpr_interferer_subcritical_limit (lam₂ lam₃ srv₂ srv₃ : I) (D : PMF (Bool × Bool))
    (hD₂ : D.map Prod.fst = mprBernoulli srv₂) (hD₃ : D.map Prod.snd = mprBernoulli srv₃)
    (h₂ : (lam₂ : ℝ) < srv₂) (h₃ : (lam₃ : ℝ) < srv₃) :
    ∃ π : PMF (ℕ × ℕ), π.bind (mprInterfererKernel lam₂ lam₃ D) = π ∧
      ∀ q, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n q).toReal)
        atTop (𝓝 (π q).toReal) := by
  let π₂ := mprGeoGeoStationary lam₂ srv₂ h₂
  let π₃ := mprGeoGeoStationary lam₃ srv₃ h₃
  let Q := mprIndependentPair π₂ π₃
  let upper := mprInterfererEvolve lam₂ lam₃ D Q
  have hf (n : ℕ) : (upper n).map Prod.fst = π₂ := by
    induction n with
    | zero => exact mpr_independent_pair_fst π₂ π₃
    | succ n ih =>
      simp only [upper, mprInterfererEvolve, PMF.map_bind,
        mpr_interferer_kernel_fst lam₂ lam₃ D srv₂ hD₂]
      change (upper n).bind (mprGeoGeoKernel lam₂ srv₂ ∘ Prod.fst) = π₂
      rw [← PMF.bind_map, ih]
      exact mpr_geo_stationary_invariant lam₂ srv₂ h₂
  have hs (n : ℕ) : (upper n).map Prod.snd = π₃ := by
    induction n with
    | zero => exact mpr_independent_pair_snd π₂ π₃
    | succ n ih =>
      simp only [upper, mprInterfererEvolve, PMF.map_bind,
        mpr_interferer_kernel_snd lam₂ lam₃ D srv₃ hD₃]
      change (upper n).bind (mprGeoGeoKernel lam₃ srv₃ ∘ Prod.snd) = π₃
      rw [← PMF.bind_map, ih]
      exact mpr_geo_stationary_invariant lam₃ srv₃ h₃
  have ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ n,
      (mprInterfererIterate lam₂ lam₃ D n).toMeasure (alohaQueueBox k k)ᶜ ≤ ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := mpr_same_margins_box_tail upper π₂ π₃ hf hs ε hε
    refine ⟨k, fun n => ?_⟩
    have hle := aloha_ordered_coupling_lower _ _ (mpr_interferer_evolve_ordered lam₂ lam₃ D Q n)
      (alohaQueueBox k k) (aloha_queueBox_lower k k)
    rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ]
    exact (tsub_le_tsub_left hle 1).trans
      (by simpa only [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ] using hk n)
  obtain ⟨π, hπ⟩ := aloha_tight_ordered_pointwise_limit
    (mprInterfererIterate lam₂ lam₃ D) (mpr_interferer_empty_increasing lam₂ lam₃ D) ht
  refine ⟨π, ?_, hπ⟩
  let K := mprInterfererKernel lam₂ lam₃ D
  ext q
  have hb := aloha_pmf_bind_tendsto_pointwise (mprInterfererIterate lam₂ lam₃ D) π
    (fun _ => K) K hπ (fun _ _ => tendsto_const_nhds) q
  have hsucc : Tendsto (fun n => ((mprInterfererIterate lam₂ lam₃ D n).bind K q).toReal)
      atTop (𝓝 (π q).toReal) := (hπ q).comp (tendsto_add_atTop_nat 1)
  exact (ENNReal.toReal_eq_toReal_iff' ((π.bind K).apply_ne_top q) (π.apply_ne_top q)).mp
    (tendsto_nhds_unique hb hsucc)

open Lean Elab Command in
run_cmd do
  for n in [``mpr_interferer_ordered_step, ``mpr_interferer_subcritical_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
