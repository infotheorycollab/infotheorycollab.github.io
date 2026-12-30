import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.GeneralCollisionIdentity
import Lean.Util.CollectAxioms

/-! Double unit-access deadlock for the departure-first discrete dominant model. -/

open MeasureTheory ProbabilityTheory Filter Finset Set unitInterval

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

theorem aloha_discrete_dominant_unit_attempt_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin 2 → I)
    (j : Fin 2) (hp : (p j : ℝ) = 1) :
    ∀ᵐ z ∂(generalAlohaSlotMeasure μ p₁ p), z.2.2 j = true := by
  have hunit : p j = 1 := Subtype.ext hp
  have hbase : ∀ᵐ b ∂(ordinaryAlohaBitLaw p), b j = true := by
    rw [ae_iff]
    change Measure.pi (fun i => bernoulliMeasure true false (p i))
      (Function.eval j ⁻¹' {b : Bool | b ≠ true}) = 0
    apply Measure.pi_eval_preimage_null
    rw [hunit, bernoulliMeasure_one, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  have hb : ∀ᵐ b ∂(generalAlohaBitLaw p₁ p), b.2 j = true :=
    (measurePreserving_snd (μ := bernoulliMeasure true false p₁)
      (ν := ordinaryAlohaBitLaw p)).quasiMeasurePreserving.ae hbase
  exact (measurePreserving_snd (μ := μ) (ν := generalAlohaBitLaw p₁ p)).quasiMeasurePreserving.ae hb

theorem aloha_discrete_dominant_next_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Q A : Ω → Fin 2 → ℕ) (hQ : Measurable Q) (hA : Measurable A) :
    Measurable (generalAlohaNextQueues Q A) := by
  let G : ((Fin 2 → ℕ) × (Fin 2 → ℕ)) × (Bool × (Fin 2 → Bool)) → Fin 2 → ℕ :=
    generalAlohaNextQueues Prod.fst Prod.snd
  exact (Measurable.of_discrete (f := G)).comp
    (((hQ.prodMk hA).comp measurable_fst).prodMk measurable_snd)

/-- Both unit attempts collide whenever both queues are occupied. -/
theorem aloha_discrete_dominant_two_unit_departure_zero {Ω : Type*} (Q : Ω → Fin 2 → ℕ)
    (z : GeneralAlohaSample Ω 2) (hb₀ : z.2.2 0 = true) (hb₁ : z.2.2 1 = true)
    (hq₀ : 0 < Q z.1 0) (hq₁ : 0 < Q z.1 1) (j : Fin 2) :
    generalAlohaDeparture Q j z = 0 := by
  have ha (i : Fin 2) : i ∈ ordinaryAlohaAttempts (Q z.1) z.2.2 := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    fin_cases i
    · exact ⟨hb₀, hq₀⟩
    · exact ⟨hb₁, hq₁⟩
  have hne : ordinaryAlohaAttempts (Q z.1) z.2.2 ≠ {j} := by
    intro he
    have h₀ : (0 : Fin 2) = j := Finset.mem_singleton.mp (he ▸ ha 0)
    have h₁ : (1 : Fin 2) = j := Finset.mem_singleton.mp (he ▸ ha 1)
    exact (by decide : (0 : Fin 2) ≠ 1) (h₀.trans h₁.symm)
  simp [generalAlohaDeparture, hne]

/-- Both unit-access queues preclude an invariant probability law as soon as
there is positive probability of a simultaneous positive arrival. The
queue/arrival state may be dependent and no mean queue length is assumed. -/
theorem aloha_discrete_dominant_two_unit_nonstationary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin 2 → I)
    (hp₀ : (p 0 : ℝ) = 1) (hp₁ : (p 1 : ℝ) = 1)
    (Q A : Ω → Fin 2 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hjoint : μ {ω | 0 < A ω 0 ∧ 0 < A ω 1} ≠ 0)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q) :
    False := by
  let E (k : ℕ) : Set Ω := {ω | (0 < A ω 0 ∧ 0 < A ω 1) ∧ Q ω 0 < k}
  have hUnion : (⋃ k, E k) = {ω | 0 < A ω 0 ∧ 0 < A ω 1} := by
    ext ω
    simp only [mem_iUnion, E, mem_ofPred_eq]
    exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ⟨Q ω 0 + 1, ha, Nat.lt_succ_self _⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, μ (E K) ≠ 0 := by
    by_contra! h
    exact hjoint (hUnion ▸ measure_iUnion_null h)
  let M := generalAlohaSlotMeasure μ p₁ p
  let _ : IsProbabilityMeasure M := by unfold M generalAlohaSlotMeasure; infer_instance
  let N := generalAlohaNextQueues Q A
  let F : (Fin 2 → ℕ) → ℝ := fun q =>
    if 0 < q 0 ∧ 0 < q 1 then (min (q 0) K : ℕ) else 0
  have hF (q : Fin 2 → ℕ) : 0 ≤ F q ∧ F q ≤ K := by
    unfold F
    split
    · exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (min_le_right _ _)⟩
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  have hFm : Measurable F := .of_discrete
  have hNm : Measurable N := aloha_discrete_dominant_next_measurable Q A hQ hA
  have hFst := measurePreserving_fst (μ := μ) (ν := generalAlohaBitLaw p₁ p)
  have hInt : (∫ z, F (N z) ∂M) = ∫ z, F (Q z.1) ∂M := by
    rw [← integral_map_of_stronglyMeasurable hNm hFm.stronglyMeasurable, hstat,
      integral_map_of_stronglyMeasurable hQ hFm.stronglyMeasurable,
      ← hFst.map_eq]
    exact integral_map_of_stronglyMeasurable measurable_fst
      (f := fun ω => F (Q ω)) (hFm.comp hQ).stronglyMeasurable
  have hint (U : GeneralAlohaSample Ω 2 → (Fin 2 → ℕ)) (hU : Measurable U) :
      Integrable (fun z => F (U z)) M := by
    apply Integrable.of_bound (hFm.comp hU).aestronglyMeasurable K
    exact Eventually.of_forall fun z => by
      change ‖F (U z)‖ ≤ K
      rw [Real.norm_eq_abs, abs_of_nonneg (hF (U z)).1]
      exact (hF (U z)).2
  have hb₀ := aloha_discrete_dominant_unit_attempt_ae μ p₁ p 0 hp₀
  have hb₁ := aloha_discrete_dominant_unit_attempt_ae μ p₁ p 1 hp₁
  have hN (z : GeneralAlohaSample Ω 2) (h₀ : z.2.2 0 = true) (h₁ : z.2.2 1 = true)
      (hq : 0 < Q z.1 0 ∧ 0 < Q z.1 1) (j : Fin 2) :
      N z j = Q z.1 j + A z.1 j := by
    change Q z.1 j - generalAlohaDeparture Q j z + A z.1 j = _
    rw [aloha_discrete_dominant_two_unit_departure_zero Q z h₀ h₁ hq.1 hq.2, Nat.sub_zero]
  have hbusy (z : GeneralAlohaSample Ω 2) (ha : 0 < A z.1 0 ∧ 0 < A z.1 1) :
       0 < N z 0 ∧ 0 < N z 1 := by
    exact ⟨ha.1.trans_le (Nat.le_add_left _ _), ha.2.trans_le (Nat.le_add_left _ _)⟩
  have hle : ∀ᵐ z ∂M, F (Q z.1) ≤ F (N z) := by
    filter_upwards [hb₀, hb₁] with z h₀ h₁
    by_cases hq : 0 < Q z.1 0 ∧ 0 < Q z.1 1
    · have hn : 0 < N z 0 ∧ 0 < N z 1 := by
        rw [hN z h₀ h₁ hq 0, hN z h₀ h₁ hq 1]
        exact ⟨hq.1.trans_le (Nat.le_add_right _ _), hq.2.trans_le (Nat.le_add_right _ _)⟩
      simp only [F, ite_eq_left hq, ite_eq_left hn, Nat.cast_le]
      exact min_le_min (by rw [hN z h₀ h₁ hq 0]; exact Nat.le_add_right _ _) le_rfl
    · simpa only [F, ite_eq_right hq] using (hF (N z)).1
  have heq : ∀ᵐ z ∂M, F (N z) - F (Q z.1) = 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun _ h => sub_nonneg.mpr h)
      ((hint N hNm).sub (hint (Q ∘ Prod.fst) (hQ.comp measurable_fst)))).mp
    have hiQ : Integrable (fun z : GeneralAlohaSample Ω 2 => F (Q z.1)) M :=
      hint (Q ∘ Prod.fst) (hQ.comp measurable_fst)
    rw [integral_sub (hint N hNm) hiQ, hInt, sub_self]
  have havoid : ∀ᵐ z ∂M, z.1 ∉ E K := by
    filter_upwards [hb₀, hb₁, heq] with z h₀ h₁ he hz
    obtain ⟨ha, hk⟩ := hz
    have hn := hbusy z ha
    have hlt : F (Q z.1) < F (N z) := by
      by_cases hq : 0 < Q z.1 0 ∧ 0 < Q z.1 1
      · simp only [F, ite_eq_left hq, ite_eq_left hn, Nat.cast_lt, min_eq_left hk.le]
        exact lt_min (by rw [hN z h₀ h₁ hq 0]; omega) hk
      · simp only [F, ite_eq_right hq, ite_eq_left hn, Nat.cast_pos]
        exact lt_min hn.1 (Nat.zero_le _ |>.trans_lt hk)
    exact (sub_pos.mpr hlt).ne' he
  have hem : MeasurableSet (E K) := by
    let B : Set ((Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
      {x | (0 < x.1 0 ∧ 0 < x.1 1) ∧ x.2 0 < K}
    exact (MeasurableSet.of_discrete : MeasurableSet B).preimage (hA.prodMk hQ)
  apply hK
  rw [← hFst.map_eq, Measure.map_apply measurable_fst hem]
  change M {z | z.1 ∈ E K} = 0
  simpa only [not_not] using ae_iff.mp havoid

open Lean Elab Command in
run_cmd do
  for n in [``aloha_discrete_dominant_unit_attempt_ae, ``aloha_discrete_dominant_next_measurable,
      ``aloha_discrete_dominant_two_unit_departure_zero,
      ``aloha_discrete_dominant_two_unit_nonstationary] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
