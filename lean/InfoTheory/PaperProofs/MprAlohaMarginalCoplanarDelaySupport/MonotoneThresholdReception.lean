import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PointwiseReceptionLaw
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Lean.Util.CollectAxioms

/-! Finite reception tables sampled from monotone marginal thresholds. -/

open MeasureTheory Set Finset unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private abbrev mprMonotoneTable (N : ℕ) :=
  {T : Finset (Fin N) → Finset (Fin N) // (∀ S, T S ⊆ S) ∧
    (∀ S S', S ⊆ S' → T S' ∩ S ⊆ T S)}

private def mprThresholdTable {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i) (U : Fin N → I) :
    mprMonotoneTable N := by
  classical
  refine ⟨fun S => S.filter (fun i => U i ≤ p S i), fun S => Finset.filter_subset _ _, ?_⟩
  intro S T hST i hi
  rcases Finset.mem_inter.mp hi with ⟨hT, hS⟩
  exact Finset.mem_filter.mpr ⟨hS, (Finset.mem_filter.mp hT).2.trans (hp S T hST i hS)⟩

private theorem mpr_threshold_table_measurable {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i) :
    Measurable (mprThresholdTable p hp) := by
  classical
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro S
  apply measurable_to_countable'
  intro R
  have hset : {U : Fin N → I | ((mprThresholdTable p hp U).val S) = R} =
      ⋂ i : Fin N, {U | (i ∈ S ∧ U i ≤ p S i) ↔ i ∈ R} := by
    ext U
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h i => by simp [← h, mprThresholdTable],
      fun h => Finset.ext (fun i => by simpa [mprThresholdTable] using h i)⟩
  change MeasurableSet {U : Fin N → I | (mprThresholdTable p hp U).val S = R}
  rw [hset]
  apply MeasurableSet.iInter
  intro i
  have hEval : Measurable (fun U : Fin N → I => U i) := measurable_pi_apply i
  by_cases hs : i ∈ S <;> by_cases hr : i ∈ R
  · have hEq : {U : Fin N → I | (i ∈ S ∧ U i ≤ p S i) ↔ i ∈ R} =
        (fun U => U i) ⁻¹' Set.Iic (p S i) := by
      ext U
      simp [hs, hr]
    rw [hEq]
    exact hEval measurableSet_Iic
  · have hEq : {U : Fin N → I | (i ∈ S ∧ U i ≤ p S i) ↔ i ∈ R} =
        (fun U => U i) ⁻¹' Set.Ioi (p S i) := by
      ext U
      simp [hs, hr]
    rw [hEq]
    exact hEval measurableSet_Ioi
  · simp [hs, hr]
  · simp [hs, hr]

/-- Sample an actual finite reception table using a probability law of user
threshold marks. Monotonicity holds for every table sampled this way. -/
def mprThresholdChannel {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (μ : Measure (Fin N → I)) [IsProbabilityMeasure μ] : MprChannel N := by
  classical
  let ν := μ.map (mprThresholdTable p hp)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map (mprThresholdTable p hp)))
  exact mprChannelOfMarks ν.toPMF (fun T S => T.val S) (fun T S => T.2.1 S)

theorem mpr_threshold_channel_full {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (μ : Measure (Fin N → I)) [IsProbabilityMeasure μ] :
    (mprThresholdChannel p hp μ).FullStochDom := by
  classical
  unfold mprThresholdChannel mprChannelOfMarks
  apply fullStochDom_of_pointwise
  exact fun T => T.2.2

/-- The channel marginal equals the probability that its coordinate
mark is below the prescribed threshold. -/
theorem mpr_threshold_channel_marginal {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (μ : Measure (Fin N → I)) [IsProbabilityMeasure μ]
    (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S)
    (hU : μ.map (Function.eval i) = volume) :
    (mprThresholdChannel p hp μ).marginal S i = p S i := by
  classical
  let ν := μ.map (mprThresholdTable p hp)
  have hm := mpr_threshold_table_measurable p hp
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map (mprThresholdTable p hp)))
  let P := ν.toPMF
  let E : Set (mprMonotoneTable N) := {T | i ∈ T.val S}
  calc
    _ = ∑ T ∈ Finset.univ.filter (fun T : mprMonotoneTable N => i ∈ T.val S), (P T).toReal := by
      unfold mprThresholdChannel mprChannelOfMarks
      exact mprOfPointwise_marginal _ _ _ _ _ S i
    _ = ν.real E := by
      rw [measureReal_def, ← Measure.toPMF_toMeasure ν, PMF.toMeasure_apply_eq_toOuterMeasure_apply
        _ MeasurableSet.of_discrete, PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun T _ => by
          by_cases h : T ∈ E <;> simp [Set.indicator, h, PMF.apply_ne_top]), Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : i ∈ T.val S <;> simp [Set.indicator, P, E, h]
    _ = (volume : Measure I).real (Iic (p S i)) := by
      have hEvent : (mprThresholdTable p hp) ⁻¹' E =
          (Function.eval i : (Fin N → I) → I) ⁻¹' Iic (p S i) := by
        ext U
        simp [E, mprThresholdTable, hi]
      simp only [measureReal_def, ν]
      rw [Measure.map_apply hm MeasurableSet.of_discrete,
        ← hU, Measure.map_apply (measurable_pi_apply i) measurableSet_Iic, hEvent]
    _ = _ := by rw [measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal (p S i).2.1]

theorem mpr_threshold_channel_reception {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (μ : Measure (Fin N → I)) [IsProbabilityMeasure μ] (S R : Finset (Fin N)) :
    (mprThresholdChannel p hp μ).q S R = μ.real {U | S.filter (fun i => U i ≤ p S i) = R} := by
  classical
  let ν := μ.map (mprThresholdTable p hp)
  have hm := mpr_threshold_table_measurable p hp
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map (mprThresholdTable p hp)))
  let P := ν.toPMF
  let E : Set (mprMonotoneTable N) := {T | T.val S = R}
  calc
    _ = ∑ T ∈ Finset.univ.filter (fun T : mprMonotoneTable N => T.val S = R), (P T).toReal := rfl
    _ = ν.real E := by
      rw [measureReal_def, ← Measure.toPMF_toMeasure ν, PMF.toMeasure_apply_eq_toOuterMeasure_apply
        _ MeasurableSet.of_discrete, PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun T _ => by
          by_cases h : T ∈ E <;> simp [Set.indicator, h, PMF.apply_ne_top]), Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : T.val S = R <;> simp [Set.indicator, P, E, h]
    _ = _ := by
      simp only [measureReal_def, ν]
      rw [Measure.map_apply hm MeasurableSet.of_discrete]
      rfl

/-- The threshold decoder pushes its mark measure to the actual reception law. -/
theorem mpr_threshold_reception_toMeasure {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (μ : Measure (Fin N → I)) [IsProbabilityMeasure μ] (S : Finset (Fin N)) :
    (mprReceptionPMF (mprThresholdChannel p hp μ) S).toMeasure =
      μ.map (fun U => S.filter (fun i => U i ≤ p S i)) := by
  classical
  have hm := mpr_threshold_table_measurable p hp
  have hEval : Measurable (fun T : mprMonotoneTable N => T.val S) :=
    (measurable_pi_apply S).comp measurable_subtype_coe
  unfold mprThresholdChannel
  rw [mpr_marked_reception_pmf, ← PMF.toMeasure_map _ _ hEval, Measure.toPMF_toMeasure,
    Measure.map_map hEval hm] <;> rfl

/-- A coordinate map commuting with decoding also commutes with the
realized reception PMFs. -/
theorem mpr_threshold_reception_map {M N : ℕ}
    (p : Finset (Fin N) → Fin N → I) (p₀ : Finset (Fin M) → Fin M → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (hp₀ : ∀ S T, S ⊆ T → ∀ i ∈ S, p₀ T i ≤ p₀ S i)
    (μ : Measure (Fin N → I)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin M → I)) [IsProbabilityMeasure ν]
    (e : (Fin N → I) → (Fin M → I)) (he : Measurable e) (hLaw : μ.map e = ν)
    (F : Finset (Fin N) → Finset (Fin M)) (S : Finset (Fin N))
    (hDecode : ∀ U, F (S.filter (fun i => U i ≤ p S i)) =
      (F S).filter (fun i => e U i ≤ p₀ (F S) i)) :
    (mprReceptionPMF (mprThresholdChannel p hp μ) S).map F =
      mprReceptionPMF (mprThresholdChannel p₀ hp₀ ν) (F S) := by
  classical
  have hMeas {K : ℕ} (r : Finset (Fin K) → Fin K → I)
      (hr : ∀ S T, S ⊆ T → ∀ i ∈ S, r T i ≤ r S i) (T : Finset (Fin K)) :
      Measurable (fun U : Fin K → I => T.filter (fun i => U i ≤ r T i)) :=
    (measurable_pi_apply T).comp (measurable_subtype_coe.comp (mpr_threshold_table_measurable r hr))
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete, mpr_threshold_reception_toMeasure,
    mpr_threshold_reception_toMeasure, Measure.map_map Measurable.of_discrete (hMeas p hp S),
    ← hLaw, Measure.map_map (hMeas p₀ hp₀ (F S)) he]
  exact congrArg (fun G : (Fin N → I) → Finset (Fin M) => μ.map G) (funext hDecode)

/-- Threshold decoding equals an operational finite-mark channel whenever
the decoder is determined by the given finite observation of the marks. -/
theorem mpr_threshold_channel_eq_finite_mark {N : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (μ : Measure (Fin N → I)) [IsProbabilityMeasure μ] (e : (Fin N → I) → Ω) (he : Measurable e)
    (f : Ω → Finset (Fin N) → Finset (Fin N)) (hf : ∀ w S, f w S ⊆ S)
    (hDecode : ∀ U S, S.filter (fun i => U i ≤ p S i) = f (e U) S) :
    letI : IsProbabilityMeasure (μ.map e) := inferInstance
    mprThresholdChannel p hp μ = mprChannelOfMarks (μ.map e).toPMF f hf := by
  letI : IsProbabilityMeasure (μ.map e) := inferInstance
  let C := mprThresholdChannel p hp μ
  let J := mprChannelOfMarks (μ.map e).toPMF f hf
  change C = J
  have hLaw (S : Finset (Fin N)) : mprReceptionPMF C S = mprReceptionPMF J S := by
    apply PMF.toMeasure_injective
    have hEval : Measurable (fun w => f w S) := .of_discrete
    dsimp only [C, J]
    rw [mpr_threshold_reception_toMeasure, mpr_marked_reception_pmf,
      ← PMF.toMeasure_map _ _ hEval, Measure.toPMF_toMeasure, Measure.map_map hEval he]
    exact congrArg (fun G : (Fin N → I) → Finset (Fin N) => μ.map G) (funext fun U => hDecode U S)
  have hMass : C.q = J.q := by
    funext S R
    have h := congrArg (fun P : PMF (Finset (Fin N)) => (P R).toReal) (hLaw S)
    simpa only [mprReceptionPMF_apply, ENNReal.toReal_ofReal (C.nonneg S R),
      ENNReal.toReal_ofReal (J.nonneg S R)] using h
  generalize hC : C = C' at hMass ⊢
  generalize hJ : J = J' at hMass ⊢
  cases C' with
  | mk q hq hsub hnorm =>
    cases J' with
    | mk q' hq' hsub' hnorm' =>
      change q = q' at hMass
      subst q'
      rfl

/-- Comparing two thresholds on the same marks gives a physical coupling
of both reception laws on the specified transmitting sets. -/
theorem mpr_threshold_channel_cross_coupling {N : ℕ} (p' p : Finset (Fin N) → Fin N → I)
    (hp' : ∀ S T, S ⊆ T → ∀ i ∈ S, p' T i ≤ p' S i)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (μ : Measure (Fin N → I)) [IsProbabilityMeasure μ]
    (T S : Finset (Fin N)) (hOrder : ∀ i ∈ S, p' T i ≤ p S i) :
    Nonempty (MonotoneOneStepCoupling (mprThresholdChannel p' hp' μ) (mprThresholdChannel p hp μ) T S) := by
  classical
  let f (U : Fin N → I) := (mprThresholdTable p' hp' U).val T
  let g (U : Fin N → I) := (mprThresholdTable p hp U).val S
  have hf : Measurable f := (measurable_pi_apply T).comp
    (measurable_subtype_coe.comp (mpr_threshold_table_measurable p' hp'))
  have hg : Measurable g := (measurable_pi_apply S).comp
    (measurable_subtype_coe.comp (mpr_threshold_table_measurable p hp))
  have hMarg (a b : (Fin N → I) → Finset (Fin N)) (ha : Measurable a) (hb : Measurable b)
      (V R : Finset (Fin N)) (hV : ∀ U, b U ⊆ V) :
      ∑ D ∈ V.powerset, μ.real {U | a U = R ∧ b U = D} = μ.real {U | a U = R} := by
    have hM (D : Finset (Fin N)) : MeasurableSet {U | a U = R ∧ b U = D} :=
      (ha (MeasurableSet.singleton R)).inter (hb (MeasurableSet.singleton D))
    have hDisj : Set.PairwiseDisjoint (↑V.powerset : Set (Finset (Fin N)))
        (fun D => {U | a U = R ∧ b U = D}) := by
      intro D _ D' _ hne
      change Disjoint {U | a U = R ∧ b U = D} {U | a U = R ∧ b U = D'}
      rw [Set.disjoint_left]
      exact fun _ h h' => hne (h.2.symm.trans h'.2)
    rw [← measureReal_biUnion_finset hDisj (fun D _ => hM D) (fun _ _ => measure_ne_top μ _)]
    congr 1
    ext U
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_powerset, Set.mem_setOf_eq]
    exact ⟨fun ⟨D, _, h, _⟩ => h, fun h => ⟨b U, hV U, h, rfl⟩⟩
  refine ⟨⟨fun R' R => μ.real {U | f U = R' ∧ g U = R}, fun _ _ => measureReal_nonneg, ?_, ?_, ?_⟩⟩
  · intro R' R hn
    have hEmpty : {U | f U = R' ∧ g U = R} = (∅ : Set (Fin N → I)) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro U ⟨hU₁, hU₂⟩
      rw [← hU₁, ← hU₂] at hn
      apply hn
      intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiT, hiS⟩
      exact Finset.mem_filter.mpr ⟨hiS, (Finset.mem_filter.mp hiT).2.trans (hOrder i hiS)⟩
    rw [hEmpty, measureReal_empty]
  · intro R' _
    rw [hMarg f g hf hg S R' (fun U => (mprThresholdTable p hp U).2.1 S),
      mpr_threshold_channel_reception] <;> rfl
  · intro R _
    have hFlip (R' : Finset (Fin N)) : {U | f U = R' ∧ g U = R} = {U | g U = R ∧ f U = R'} := by
      ext U
      exact and_comm
    simp_rw [hFlip]
    rw [hMarg g f hg hf T R (fun U => (mprThresholdTable p' hp' U).2.1 T),
      mpr_threshold_channel_reception] <;> rfl

open Lean Elab Command in
run_cmd do
  for n in [``mpr_threshold_channel_full, ``mpr_threshold_channel_marginal,
      ``mpr_threshold_channel_reception, ``mpr_threshold_reception_toMeasure,
      ``mpr_threshold_reception_map, ``mpr_threshold_channel_eq_finite_mark,
      ``mpr_threshold_channel_cross_coupling] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
