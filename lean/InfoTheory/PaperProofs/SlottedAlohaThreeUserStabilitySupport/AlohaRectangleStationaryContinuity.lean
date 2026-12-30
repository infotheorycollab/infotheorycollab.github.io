import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInvariantFromEmpty
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInvariantUniqueness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaStationaryUniformTightness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaSlotAtomContinuity
import Lean.Util.CollectAxioms

/-! Continuity of the invariant law throughout the persistent-service rectangle. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem weak_tendsto_queue_atoms {ι : Type*} {F : Filter ι}
    {π : ι → PMF (ℕ × ℕ)} {π₀ : PMF (ℕ × ℕ)}
    (h : Tendsto (fun i => alohaQueueProbability (π i)) F (𝓝 (alohaQueueProbability π₀)))
    (x : ℕ × ℕ) : Tendsto (fun i => (π i x).toReal) F (𝓝 (π₀ x).toReal) := by
  have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h (E := {x}) (by simp)
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top π₀.toMeasure {x})).tendsto.comp hmass
  simpa only [Function.comp_def, alohaQueueProbability, ProbabilityMeasure.coe_mk,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hr

/-- Invariant PMFs with a locally uniform queue-tail bound converge
to the unique invariant PMF of a pointwise limiting transition. -/
theorem aloha_invariant_family_tendsto_of_tail {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    (π : ι → PMF (ℕ × ℕ)) (π₀ : PMF (ℕ × ℕ))
    (K : ι → (ℕ × ℕ) → PMF (ℕ × ℕ)) (K₀ : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (hinv : ∀ i, (π i).bind (K i) = π i)
    (huniq : ∀ η : PMF (ℕ × ℕ), η.bind K₀ = η → η = π₀)
    (hK : ∀ x y, Tendsto (fun i => (K i x y).toReal) F (𝓝 (K₀ x y).toReal))
    {δ C : ℝ} (hδ : 0 < δ)
    (htail : ∀ᶠ i in F, ∀ k : ℕ,
      δ*((k : ℝ)*(π i).toMeasure.real (alohaQueueBox k k)ᶜ) ≤ C) :
    Tendsto (fun i => alohaQueueProbability (π i)) F (𝓝 (alohaQueueProbability π₀)) ∧
      Tendsto (fun i => ∑' x, |(π i x).toReal - (π₀ x).toReal|) F (𝓝 0) := by
  have hweak : Tendsto (fun i => alohaQueueProbability (π i)) F (𝓝 (alohaQueueProbability π₀)) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hns.eventually htail)
    let p (n : ℕ) := π (ns (n+N))
    let ν (n : ℕ) := alohaQueueProbability (p n)
    have ht : IsTightMeasureSet
        {((μ : ProbabilityMeasure (ℕ × ℕ)) : Measure (ℕ × ℕ)) | μ ∈ range ν} := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε hε
      have he : ∀ n (k : ℕ), δ*((k : ℝ)*(p n).toMeasure.real (alohaQueueBox k k)ᶜ) ≤ C :=
        fun n k => hN (n+N) (by omega) k
      obtain ⟨k,hk⟩ := aloha_queueBox_tight_of_uniform_tail p hδ he ε hε
      refine ⟨alohaQueueBox k k, (aloha_queueBox_finite k k).isCompact, ?_⟩
      rintro μ ⟨_, ⟨n,rfl⟩, rfl⟩
      exact hk n
    have hc := isCompact_closure_of_isTightMeasureSet ht
    obtain ⟨ν', _, ms, hms, hlim⟩ :=
      hc.isSeqCompact (fun n => subset_closure (mem_range_self n))
    let μ : Measure (ℕ × ℕ) := ν'
    letI : IsProbabilityMeasure μ := ν'.prop
    let π' := μ.toPMF
    have hν' : alohaQueueProbability π' = ν' := by
      apply ProbabilityMeasure.toMeasure_injective
      exact μ.toPMF_toMeasure
    have hi : Tendsto (fun n => ns (ms n+N)) atTop F := by
      simpa only [Function.comp_def] using hns.comp ((tendsto_add_atTop_nat N).comp hms.tendsto_atTop)
    have hpoint (x : ℕ × ℕ) :
        Tendsto (fun n => (π (ns (ms n+N)) x).toReal) atTop (𝓝 (π' x).toReal) := by
      apply weak_tendsto_queue_atoms (π₀ := π')
      simpa only [hν',p,ν,Function.comp_def] using hlim
    have hπ' : π'.bind K₀ = π' :=
      aloha_invariant_of_pointwise_limit (fun n => π (ns (ms n+N))) π'
        (fun n => K (ns (ms n+N))) K₀ hpoint
        (fun x y => by simpa only [Function.comp_def] using (hK x y).comp hi) (fun _ => hinv _)
    have hlimid : ν' = alohaQueueProbability π₀ := by
      rw [← hν', huniq π' hπ']
    exact ⟨fun n => ms n+N, by simpa only [hlimid,p,ν,Function.comp_def] using hlim⟩
  exact ⟨hweak, aloha_pmf_total_variation_of_pointwise π π₀ (weak_tendsto_queue_atoms hweak)⟩

/-- Within the strict persistent-service rectangle, the actual stationary
law is continuous in attempts, arrival means and arrival atoms when
the arrival second moments are locally bounded. -/
theorem aloha_rectangle_stationary_law_tendsto {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    (P : ι → Params3) (P₀ : Params3) (A2 A3 : ι → PMF ℕ) (A2₀ A3₀ : PMF ℕ)
    (π : ι → PMF (ℕ × ℕ)) (π₀ : PMF (ℕ × ℕ))
    (hinv : ∀ i, (π i).bind (alohaAccessBitSlotLaw (P i) (A2 i) (A3 i)) = π i)
    (hinv₀ : π₀.bind (alohaAccessBitSlotLaw P₀ A2₀ A3₀) = π₀)
    (hA2 : ∀ i, Integrable (fun n : ℕ => (n : ℝ)^3) (A2 i).toMeasure)
    (hA3 : ∀ i, Integrable (fun n : ℕ => (n : ℝ)^3) (A3 i).toMeasure)
    (hA2₀ : Integrable (fun n : ℕ => (n : ℝ)^3) A2₀.toMeasure)
    (hA3₀ : Integrable (fun n : ℕ => (n : ℝ)^3) A3₀.toMeasure)
    (hm2 : ∀ i, (∫ n : ℕ, (n : ℝ) ∂(A2 i).toMeasure) = (P i).lam2)
    (hm3 : ∀ i, (∫ n : ℕ, (n : ℝ) ∂(A3 i).toMeasure) = (P i).lam3)
    (hm2₀ : (∫ n : ℕ, (n : ℝ) ∂A2₀.toMeasure) = P₀.lam2)
    (hm3₀ : (∫ n : ℕ, (n : ℝ) ∂A3₀.toMeasure) = P₀.lam3)
    (hs2 : P₀.lam2 < P₀.s2) (hs3 : P₀.lam3 < P₀.s3)
    (hp1 : Tendsto (fun i => (P i).p1) F (𝓝 P₀.p1))
    (hp2 : Tendsto (fun i => (P i).p2) F (𝓝 P₀.p2))
    (hp3 : Tendsto (fun i => (P i).p3) F (𝓝 P₀.p3))
    (hl2 : Tendsto (fun i => (P i).lam2) F (𝓝 P₀.lam2))
    (hl3 : Tendsto (fun i => (P i).lam3) F (𝓝 P₀.lam3))
    (ha2 : ∀ n, Tendsto (fun i => (A2 i n).toReal) F (𝓝 (A2₀ n).toReal))
    (ha3 : ∀ n, Tendsto (fun i => (A3 i n).toReal) F (𝓝 (A3₀ n).toReal))
    {M : ℝ} (hM : ∀ᶠ i in F,
      (∫ n : ℕ, (n : ℝ)^2 ∂(A2 i).toMeasure) ≤ M ∧
      (∫ n : ℕ, (n : ℝ)^2 ∂(A3 i).toMeasure) ≤ M) :
    Tendsto (fun i => alohaQueueProbability (π i)) F (𝓝 (alohaQueueProbability π₀)) ∧
      Tendsto (fun i => ∑' x, |(π i x).toReal - (π₀ x).toReal|) F (𝓝 0) := by
  let δ := min ((P₀.s2-P₀.lam2)/2) ((P₀.s3-P₀.lam3)/2)
  have hδ : 0 < δ := lt_min (by linarith only [hs2]) (by linarith only [hs3])
  have hp0 : Tendsto (fun i => (P i).q1) F (𝓝 P₀.q1) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hp1
  have hs2lim : Tendsto (fun i => (P i).s2 - (P i).lam2) F (𝓝 (P₀.s2-P₀.lam2)) :=
    ((hp0.mul hp2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp3)).sub hl2
  have hs3lim : Tendsto (fun i => (P i).s3 - (P i).lam3) F (𝓝 (P₀.s3-P₀.lam3)) :=
    ((hp0.mul hp3).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp2)).sub hl3
  have hg2 : ∀ᶠ i in F, δ < (P i).s2 - (P i).lam2 := by
    have hh : δ < P₀.s2-P₀.lam2 := by
      have hhalf : δ ≤ (P₀.s2-P₀.lam2)/2 := min_le_left _ _
      linarith only [hhalf,hs2]
    exact hs2lim.eventually_mem (Ioi_mem_nhds hh)
  have hg3 : ∀ᶠ i in F, δ < (P i).s3 - (P i).lam3 := by
    have hh : δ < P₀.s3-P₀.lam3 := by
      have hhalf : δ ≤ (P₀.s3-P₀.lam3)/2 := min_le_right _ _
      linarith only [hhalf,hs3]
    exact hs3lim.eventually_mem (Ioi_mem_nhds hh)
  refine aloha_invariant_family_tendsto_of_tail π π₀
    (fun i => alohaAccessBitSlotLaw (P i) (A2 i) (A3 i)) (alohaAccessBitSlotLaw P₀ A2₀ A3₀)
    hinv ?_ (aloha_slot_atoms_tendsto P P₀ A2 A3 A2₀ A3₀ hp1 hp2 hp3 ha2 ha3) (C := M+1) hδ ?_
  · exact fun η hη => aloha_branch_invariant_unique P₀ A2₀ A3₀ hA2₀ hA3₀ hm2₀ hm3₀
      (Or.inl (aloha_persistent_rectangle_branch_one P₀ hs2 hs3)) η π₀ hη hinv₀
  · filter_upwards [hg2,hg3,hM] with i h2 h3 hMi
    exact aloha_stationary_rectangle_tail (P i) (π i) (A2 i) (A3 i)
      (hinv i) (hA2 i) (hA3 i) (hm2 i) (hm3 i) hδ h2.le h3.le hMi.1 hMi.2

open Lean Elab Command in
run_cmd do
  for n in [``aloha_invariant_family_tendsto_of_tail, ``aloha_rectangle_stationary_law_tendsto] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
