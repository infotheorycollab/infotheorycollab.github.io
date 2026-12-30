import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaTransientTightness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaSlotExchange
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaStationaryContinuity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlohaSlot
import Lean.Util.CollectAxioms

/-! Existence and total variation convergence for the actual two-queue slot law. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

theorem aloha_persistent_rectangle_branch_one (P : Params3)
    (h2 : P.lam2 < P.s2) (h3 : P.lam3 < P.s3) : P.Branch1 := by
  have h₂ : P.a2 < P.p2 * (1 - P.p3) := by
    unfold Params3.a2
    apply (div_lt_iff₀ P.q1_pos).2
    unfold Params3.s2 at h2
    nlinarith only [h2]
  have h₃ : P.a3 < P.p3 * (1 - P.p2) := by
    unfold Params3.a3
    apply (div_lt_iff₀ P.q1_pos).2
    unfold Params3.s3 at h3
    nlinarith only [h3]
  have h₂' : P.a2 / (1-P.p3) < P.p2 := (div_lt_iff₀ (sub_pos.mpr P.hp3_lt)).2 h₂
  have h₃' : P.a3 / P.p3 < 1-P.p2 := (div_lt_iff₀ P.hp3_pos).2 (by simpa only [mul_comm P.p3 (1-P.p2)] using h₃)
  exact ⟨h₂, by linarith only [h₂',h₃']⟩

theorem aloha_iterate_exchange (P : Params3) (A2 A3 : PMF ℕ) (p : PMF (ℕ × ℕ)) (n : ℕ) :
    (alohaQueueIterate P A2 A3 p n).map Prod.swap =
      alohaQueueIterate P.swap23 A3 A2 (p.map Prod.swap) n := by
  induction n with
  | zero => rfl
  | succ n hn =>
    simp only [alohaQueueIterate, ← hn, PMF.map_bind, PMF.bind_map]
    congr 1
    funext q
    exact aloha_access_bit_slot_exchange P A2 A3 q

/-- The equivalent departure-law recursion used by the symmetric
moment formulas is the same actual empty-start law at each slot. -/
theorem aloha_symmetric_iterate_eq (P : Params3) (A : PMF ℕ) (n : ℕ) :
    symmetricAlohaLaw P A n = alohaQueueIterate P A A (PMF.pure (0,0)) n := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [symmetricAlohaLaw, alohaQueueIterate, hn]
    congr 1
    funext q
    exact (aloha_access_bit_slot_eq P A A q).symm

/-- Every tight empty-start family of laws for this kernel converges to an
invariant PMF, in pointwise mass and in total variation. -/
theorem aloha_empty_limit_of_tight (P : Params3) (A2 A3 : PMF ℕ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ n,
      (alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n).toMeasure (alohaQueueBox k k)ᶜ ≤ ε) :
    ∃ π : PMF (ℕ × ℕ),
      π.bind (alohaAccessBitSlotLaw P A2 A3) = π ∧
      (∀ q, Tendsto (fun n => (alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n q).toReal)
        atTop (𝓝 (π q).toReal)) ∧
      Tendsto (fun n => ∑' q, |(alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n q).toReal - (π q).toReal|)
        atTop (𝓝 0) := by
  let p := alohaQueueIterate P A2 A3 (PMF.pure (0,0))
  let K := alohaAccessBitSlotLaw P A2 A3
  obtain ⟨π,hp⟩ := aloha_tight_ordered_pointwise_limit p (aloha_empty_iterate_increasing P A2 A3) htight
  refine ⟨π, ?_, hp, aloha_pmf_total_variation_of_pointwise p π hp⟩
  ext q
  have h₁ := aloha_pmf_bind_tendsto_pointwise p π (fun _ => K) K hp
    (fun _ _ => tendsto_const_nhds) q
  have h₂ : Tendsto (fun n => ((p n).bind K q).toReal) atTop (𝓝 (π q).toReal) := by
    exact (hp q).comp (tendsto_add_atTop_nat 1)
  have heq := tendsto_nhds_unique h₁ h₂
  exact (ENNReal.toReal_eq_toReal_iff' ((π.bind K).apply_ne_top q) (π.apply_ne_top q)).mp heq

/-- Empty-start laws are tight throughout the two strict branches. -/
theorem aloha_branch_empty_start_tight (P : Params3) (A2 A3 : PMF ℕ)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) (hB : P.Branch1 ∨ P.Branch2) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ n,
      (alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n).toMeasure (alohaQueueBox k k)ᶜ ≤ ε := by
  rcases hB with hB | hB
  · exact aloha_branch_one_empty_start_tight P A2 A3 hA2 hA3 hmean2 hmean3 hB
  · intro ε hε
    obtain ⟨k,hk⟩ := aloha_branch_one_empty_start_tight P.swap23 A3 A2 hA3 hA2
      hmean3 hmean2 (P.branch1_swap23.2 hB) ε hε
    refine ⟨k, fun n => ?_⟩
    have hpack : (PMF.pure ((0,0) : ℕ × ℕ)).map Prod.swap = PMF.pure (0,0) := by
      simp [PMF.pure_map]
    have hn := hk n
    rw [← hpack, ← aloha_iterate_exchange P A2 A3 (PMF.pure (0,0)) n,
      ← PMF.toMeasure_map Prod.swap _ measurable_swap,
      Measure.map_apply measurable_swap MeasurableSet.of_discrete] at hn
    have he : Prod.swap ⁻¹' (alohaQueueBox k k)ᶜ = (alohaQueueBox k k)ᶜ := by
      ext q
      simp [alohaQueueBox]
    simpa only [he] using hn

/-- For either strict stability branch, any independent arrival PMFs
with the stipulated means and finite third moments admit an invariant
law of the actual queue recursion, reached from empty in total variation. -/
theorem aloha_invariant_from_empty (P : Params3) (A2 A3 : PMF ℕ)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) (hB : P.Branch1 ∨ P.Branch2) :
    ∃ π : PMF (ℕ × ℕ),
      π.bind (alohaAccessBitSlotLaw P A2 A3) = π ∧
      (∀ q, Tendsto (fun n => (alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n q).toReal)
        atTop (𝓝 (π q).toReal)) ∧
      Tendsto (fun n => ∑' q, |(alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n q).toReal - (π q).toReal|)
        atTop (𝓝 0) := by
  exact aloha_empty_limit_of_tight P A2 A3
    (aloha_branch_empty_start_tight P A2 A3 hA2 hA3 hmean2 hmean3 hB)

/-- View a queue PMF as a probability measure with the weak topology. -/
def alohaQueueProbability (p : PMF (ℕ × ℕ)) : ProbabilityMeasure (ℕ × ℕ) :=
  ⟨p.toMeasure,inferInstance⟩

/-- A tight family of PMFs on the discrete queue space converges weakly
when all singleton masses converge to those of a PMF. -/
theorem aloha_tight_pointwise_weak (p : ℕ → PMF (ℕ × ℕ)) (π : PMF (ℕ × ℕ))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ n,
      (p n).toMeasure (alohaQueueBox k k)ᶜ ≤ ε)
    (hpoint : ∀ q, Tendsto (fun n => (p n q).toReal) atTop (𝓝 (π q).toReal)) :
    Tendsto (fun n => alohaQueueProbability (p n)) atTop (𝓝 (alohaQueueProbability π)) := by
  let ν (n : ℕ) := alohaQueueProbability (p n)
  let ν₀ := alohaQueueProbability π
  change Tendsto ν atTop (𝓝 ν₀)
  have hT : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ℕ × ℕ)) : Measure (ℕ × ℕ)) | μ ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨k,hk⟩ := htight ε hε
    refine ⟨alohaQueueBox k k, (aloha_queueBox_finite k k).isCompact, ?_⟩
    rintro μ ⟨_, ⟨n,rfl⟩, rfl⟩
    exact hk n
  have hcompact := isCompact_closure_of_isTightMeasureSet hT
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨η, _, ms, hms, hlim⟩ :=
    hcompact.isSeqCompact (fun n => subset_closure (mem_range_self (ns n)))
  have hη : η = ν₀ := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_singleton
    intro x
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hlim (E := {x}) (by simp)
    have hreal := (ENNReal.continuousAt_toReal (measure_ne_top (η : Measure (ℕ × ℕ)) {x})).tendsto.comp h
    have hreal₀ : Tendsto (fun n => ((ν (ns (ms n)) : Measure (ℕ × ℕ)) {x}).toReal)
        atTop (𝓝 (((ν₀ : Measure (ℕ × ℕ)) {x}).toReal)) := by
      simpa only [ν,ν₀,alohaQueueProbability,ProbabilityMeasure.coe_mk, Function.comp_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using
        (hpoint x).comp (hns.comp hms.tendsto_atTop)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (tendsto_nhds_unique hreal hreal₀)
  exact ⟨ms, hη ▸ hlim⟩

/-- The invariant law in the strict branches is a weak limit of
the actual empty-start queue-state distributions. -/
theorem aloha_invariant_from_empty_weak (P : Params3) (A2 A3 : PMF ℕ)
    (hA2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (hA3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hmean2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmean3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) (hB : P.Branch1 ∨ P.Branch2) :
    ∃ π : PMF (ℕ × ℕ),
      π.bind (alohaAccessBitSlotLaw P A2 A3) = π ∧
      Tendsto (fun n => alohaQueueProbability (alohaQueueIterate P A2 A3 (PMF.pure (0,0)) n))
        atTop (𝓝 (alohaQueueProbability π)) := by
  obtain ⟨π,hinv,hp,_⟩ := aloha_invariant_from_empty P A2 A3 hA2 hA3 hmean2 hmean3 hB
  exact ⟨π,hinv,aloha_tight_pointwise_weak _ π
    (aloha_branch_empty_start_tight P A2 A3 hA2 hA3 hmean2 hmean3 hB) hp⟩

open Lean Elab Command in
run_cmd do
  for n in [``aloha_persistent_rectangle_branch_one, ``aloha_iterate_exchange,
      ``aloha_symmetric_iterate_eq,
      ``aloha_empty_limit_of_tight, ``aloha_branch_empty_start_tight,
      ``aloha_invariant_from_empty, ``alohaQueueProbability, ``aloha_tight_pointwise_weak, ``aloha_invariant_from_empty_weak] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
