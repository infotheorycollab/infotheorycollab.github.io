import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.MonotoneThresholdReception
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueKernels
import Lean.Util.CollectAxioms

/-! Independent and shared threshold marks realize strictly positive MPR laws with common marginals. -/

open MeasureTheory Set Finset unitInterval
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private def mprIndependentThresholdMarks (N : ℕ) : Measure (Fin N → I) :=
  Measure.pi (fun _ => (volume : Measure I))

private instance (N : ℕ) : IsProbabilityMeasure (mprIndependentThresholdMarks N) := by
  unfold mprIndependentThresholdMarks
  infer_instance

private def mprShareMark {N : ℕ} (i j : Fin N) (U : Fin N → I) : Fin N → I :=
  fun k => if k = j then U i else U k

private theorem mpr_share_mark_measurable {N : ℕ} (i j : Fin N) :
    Measurable (mprShareMark i j) := by
  apply measurable_pi_lambda
  intro k
  by_cases h : k = j
  · simpa [mprShareMark, h] using (measurable_pi_apply i : Measurable (Function.eval i : (Fin N → I) → I))
  · simpa [mprShareMark, h] using (measurable_pi_apply k : Measurable (Function.eval k : (Fin N → I) → I))

private def mprSharedThresholdMarks {N : ℕ} (i j : Fin N) : Measure (Fin N → I) :=
  (mprIndependentThresholdMarks N).map (mprShareMark i j)

private instance {N : ℕ} (i j : Fin N) : IsProbabilityMeasure (mprSharedThresholdMarks i j) := by
  unfold mprSharedThresholdMarks
  infer_instance

private def mprMixedThresholdMarks {N : ℕ} (i j : Fin N) (γ : I) : Measure (Fin N → I) :=
  ENNReal.ofReal γ • mprIndependentThresholdMarks N +
    ENNReal.ofReal (1 - (γ : ℝ)) • mprSharedThresholdMarks i j

private instance {N : ℕ} (i j : Fin N) (γ : I) : IsProbabilityMeasure (mprMixedThresholdMarks i j γ) := by
  constructor
  rw [mprMixedThresholdMarks, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add γ.2.1 (sub_nonneg.mpr γ.2.2)]
  simp

private theorem mpr_independent_threshold_coordinate {N : ℕ} (k : Fin N) :
    (mprIndependentThresholdMarks N).map (Function.eval k) = volume := by
  simp [mprIndependentThresholdMarks, Measure.pi_map_eval]

private theorem mpr_shared_threshold_coordinate {N : ℕ} (i j k : Fin N) :
    (mprSharedThresholdMarks i j).map (Function.eval k) = volume := by
  rw [mprSharedThresholdMarks, Measure.map_map (measurable_pi_apply k) (mpr_share_mark_measurable i j)]
  by_cases h : k = j
  · simpa [Function.comp_def, mprShareMark, h] using mpr_independent_threshold_coordinate i
  · simpa [Function.comp_def, mprShareMark, h] using mpr_independent_threshold_coordinate k

private theorem mpr_mixed_threshold_coordinate {N : ℕ} (i j k : Fin N) (γ : I) :
    (mprMixedThresholdMarks i j γ).map (Function.eval k) = volume := by
  rw [mprMixedThresholdMarks, Measure.map_add _ _ (measurable_pi_apply k),
    Measure.map_smul _ (measurable_pi_apply k).aemeasurable,
    Measure.map_smul _ (measurable_pi_apply k).aemeasurable,
    mpr_independent_threshold_coordinate, mpr_shared_threshold_coordinate,
    ← add_smul, ← ENNReal.ofReal_add γ.2.1 (sub_nonneg.mpr γ.2.2)]
  simp

private theorem mpr_independent_threshold_marks_restrict {M N : ℕ} (f : Fin M ↪ Fin N) :
    (mprIndependentThresholdMarks N).map (fun U => U ∘ f) = mprIndependentThresholdMarks M := by
  classical
  unfold mprIndependentThresholdMarks
  symm
  apply Measure.pi_eq
  intro V hV
  have hf : Measurable (fun U : Fin N → I => U ∘ f) :=
    Measurable.of_eval (fun i => measurable_pi_apply (f i))
  let W (j : Fin N) : Set I := if h : j ∈ Set.range f then V (Classical.choose h) else Set.univ
  have hW (i : Fin M) : W (f i) = V i := by
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    simp only [W, dite_eq_left h]
    exact congrArg V (f.injective (Classical.choose_spec h))
  have hpre : (fun U : Fin N → I => U ∘ f) ⁻¹' Set.pi Set.univ V =
      ((Finset.univ.map f : Finset (Fin N)) : Set (Fin N)).pi W := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp_apply, Finset.mem_coe]
    constructor
    · intro h j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      simpa only [hW] using h i
    · intro h i
      simpa only [hW] using h (f i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hV), hpre, Measure.pi_pi_finset, Finset.prod_map]
  simp only [hW]

private theorem mpr_shared_threshold_marks_restrict {M N : ℕ} (f : Fin M ↪ Fin N) (i j : Fin M) :
    (mprSharedThresholdMarks (f i) (f j)).map (fun U => U ∘ f) = mprSharedThresholdMarks i j := by
  have hf : Measurable (fun U : Fin N → I => U ∘ f) :=
    Measurable.of_eval (fun k => measurable_pi_apply (f k))
  have he : (fun U : Fin N → I => U ∘ f) ∘ mprShareMark (f i) (f j) =
      mprShareMark i j ∘ (fun U : Fin N → I => U ∘ f) := by
    funext U k
    by_cases h : k = j
    · simp [mprShareMark, h]
    · simp [mprShareMark, h, fun h' : f k = f j => h (f.injective h')]
  unfold mprSharedThresholdMarks
  rw [Measure.map_map hf (mpr_share_mark_measurable (f i) (f j)), he,
    ← Measure.map_map (mpr_share_mark_measurable i j) hf, mpr_independent_threshold_marks_restrict]

private theorem mpr_mixed_threshold_marks_restrict {M N : ℕ} (f : Fin M ↪ Fin N)
    (i j : Fin M) (γ : I) :
    (mprMixedThresholdMarks (f i) (f j) γ).map (fun U => U ∘ f) = mprMixedThresholdMarks i j γ := by
  have hf : Measurable (fun U : Fin N → I => U ∘ f) :=
    Measurable.of_eval (fun k => measurable_pi_apply (f k))
  rw [mprMixedThresholdMarks, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, mpr_independent_threshold_marks_restrict,
    mpr_shared_threshold_marks_restrict] <;> rfl

/-- The mixed common and independent marks produce the stated two-queue
simultaneous-service probability at any common threshold. -/
theorem mpr_mixed_threshold_cohit {N : ℕ} (i j : Fin N) (hij : i ≠ j) (γ a : I) :
    (mprMixedThresholdMarks i j γ).real {U | U i ≤ a ∧ U j ≤ a} =
      (γ : ℝ) * ((a : ℝ) * a) + (1 - (γ : ℝ)) * a := by
  let E : Set (Fin N → I) := {U | U i ≤ a ∧ U j ≤ a}
  have hE : MeasurableSet E :=
    (measurable_pi_apply i measurableSet_Iic).inter (measurable_pi_apply j measurableSet_Iic)
  have hPi : E = (({i, j} : Finset (Fin N)) : Set (Fin N)).pi (fun _ => Iic a) := by
    ext U
    simp only [E, mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Set.mem_Iic]
    constructor
    · intro h k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact h.1
      · have hk' := Finset.mem_singleton.mp hk
        simpa only [hk'] using h.2
    · intro h
      exact ⟨h i (by simp), h j (by simp)⟩
  have hInd : mprIndependentThresholdMarks N E = ENNReal.ofReal (a : ℝ) * ENNReal.ofReal (a : ℝ) := by
    rw [hPi, mprIndependentThresholdMarks, Measure.pi_pi_finset, Finset.prod_pair hij,
      unitInterval.volume_Iic]
  have hShared : mprSharedThresholdMarks i j E = ENNReal.ofReal (a : ℝ) := by
    rw [mprSharedThresholdMarks, Measure.map_apply (mpr_share_mark_measurable i j) hE]
    have hpre : mprShareMark i j ⁻¹' E = Function.eval i ⁻¹' Iic a := by
      ext U
      simp [E, mprShareMark, hij]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic,
      mpr_independent_threshold_coordinate, unitInterval.volume_Iic]
  have hFirst : 0 ≤ (γ : ℝ) * ((a : ℝ) * a) := mul_nonneg γ.2.1 (mul_nonneg a.2.1 a.2.1)
  have hSecond : 0 ≤ (1 - (γ : ℝ)) * a := mul_nonneg (sub_nonneg.mpr γ.2.2) a.2.1
  change (mprMixedThresholdMarks i j γ).real E = _
  rw [measureReal_def, mprMixedThresholdMarks, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul, hInd, hShared,
    ← ENNReal.ofReal_mul a.2.1, ← ENNReal.ofReal_mul γ.2.1,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr γ.2.2), ← ENNReal.ofReal_add hFirst hSecond]
  exact ENNReal.toReal_ofReal (add_nonneg hFirst hSecond)

/-- A finite observation of the mixed threshold marks as an actual PMF. -/
def mprMixedThresholdObserve {N : ℕ} {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (i j : Fin N) (γ : I)
    (f : (Fin N → I) → X) (hf : Measurable f) : PMF X :=
  letI : IsProbabilityMeasure ((mprMixedThresholdMarks i j γ).map f) := inferInstance
  ((mprMixedThresholdMarks i j γ).map f).toPMF

def mprIndependentThresholdObserve {N : ℕ} {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : (Fin N → I) → X) (hf : Measurable f) : PMF X :=
  letI : IsProbabilityMeasure ((mprIndependentThresholdMarks N).map f) := inferInstance
  ((mprIndependentThresholdMarks N).map f).toPMF

theorem mpr_mixed_threshold_observe_map {N : ℕ} {X Y : Type*}
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (i j : Fin N) (γ : I) (f : (Fin N → I) → X) (g : X → Y)
    (hf : Measurable f) (hg : Measurable g) :
    (mprMixedThresholdObserve i j γ f hf).map g = mprMixedThresholdObserve i j γ (g ∘ f) (hg.comp hf) := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ hg, mprMixedThresholdObserve, mprMixedThresholdObserve,
    Measure.toPMF_toMeasure, Measure.toPMF_toMeasure, Measure.map_map hg hf]

/-- The indicator of being below a fixed threshold is a measurable bit. -/
def mprThresholdSuccessBit (a u : I) : Bool := decide (u ≤ a)

theorem mpr_threshold_success_bit_measurable (a : I) : Measurable (mprThresholdSuccessBit a) := by
  apply measurable_to_countable'
  intro b
  cases b
  · change MeasurableSet {u : I | mprThresholdSuccessBit a u = false}
    have h : {u : I | mprThresholdSuccessBit a u = false} = Ioi a := by
      ext u
      simp [mprThresholdSuccessBit, not_le]
    rw [h]
    exact measurableSet_Ioi
  · change MeasurableSet {u : I | mprThresholdSuccessBit a u = true}
    have h : {u : I | mprThresholdSuccessBit a u = true} = Iic a := by
      ext u
      simp [mprThresholdSuccessBit]
    rw [h]
    exact measurableSet_Iic

private theorem mpr_volume_threshold_bit (a : I) (b : Bool) :
    (volume : Measure I) (mprThresholdSuccessBit a ⁻¹' {b}) = mprBernoulli a b := by
  rw [mpr_bernoulli_apply]
  cases b
  · have h : mprThresholdSuccessBit a ⁻¹' {false} = Ioi a := by
      ext u
      simp [mprThresholdSuccessBit, not_le]
    rw [h] <;> simp
  · have h : mprThresholdSuccessBit a ⁻¹' {true} = Iic a := by
      ext u
      simp [mprThresholdSuccessBit]
    rw [h] <;> simp

theorem mpr_mixed_threshold_observe_bit {N : ℕ} (i j k : Fin N) (γ a : I) :
    mprMixedThresholdObserve i j γ (fun U => mprThresholdSuccessBit a (U k))
      ((mpr_threshold_success_bit_measurable a).comp (measurable_pi_apply k)) = mprBernoulli a := by
  ext b
  rw [mprMixedThresholdObserve, Measure.toPMF_apply]
  change ((mprMixedThresholdMarks i j γ).map
    (mprThresholdSuccessBit a ∘ (Function.eval k : (Fin N → I) → I))) {b} = _
  rw [← Measure.map_map (mpr_threshold_success_bit_measurable a) (measurable_pi_apply k),
    mpr_mixed_threshold_coordinate, Measure.map_apply (mpr_threshold_success_bit_measurable a)
      (MeasurableSet.singleton b), mpr_volume_threshold_bit]

def mprThresholdTriple (a : Fin 3 → I) (U : Fin 3 → I) : Bool × Bool × Bool :=
  (mprThresholdSuccessBit (a 0) (U 0), mprThresholdSuccessBit (a 1) (U 1), mprThresholdSuccessBit (a 2) (U 2))

theorem mpr_threshold_triple_measurable (a : Fin 3 → I) : Measurable (mprThresholdTriple a) :=
  ((mpr_threshold_success_bit_measurable (a 0)).comp (measurable_pi_apply 0)).prodMk
    (((mpr_threshold_success_bit_measurable (a 1)).comp (measurable_pi_apply 1)).prodMk
      ((mpr_threshold_success_bit_measurable (a 2)).comp (measurable_pi_apply 2)))

theorem mpr_independent_threshold_triple (a : Fin 3 → I) :
    mprIndependentThresholdObserve (mprThresholdTriple a) (mpr_threshold_triple_measurable a) =
      mprIndependentPair (mprBernoulli (a 0)) (mprIndependentPair (mprBernoulli (a 1)) (mprBernoulli (a 2))) := by
  ext z
  obtain ⟨b₀,b₁,b₂⟩ := z
  let W (i : Fin 3) := mprThresholdSuccessBit (a i) ⁻¹' {(![b₀,b₁,b₂] : Fin 3 → Bool) i}
  have hSet : mprThresholdTriple a ⁻¹' {(b₀,b₁,b₂)} = Set.pi Set.univ W := by
    ext U
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mprThresholdTriple, Prod.mk.injEq,
      Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      fin_cases i <;> simp [W, h.1, h.2.1, h.2.2]
    · intro h
      exact ⟨by simpa [W] using h 0, by simpa [W] using h 1, by simpa [W] using h 2⟩
  rw [mprIndependentThresholdObserve, Measure.toPMF_apply,
    Measure.map_apply (mpr_threshold_triple_measurable a) (MeasurableSet.singleton _), hSet,
    mprIndependentThresholdMarks, Measure.pi_pi, Fin.prod_univ_three,
    mpr_independent_pair_apply, mpr_independent_pair_apply]
  simp [W, mpr_volume_threshold_bit, mul_assoc]

theorem mpr_mixed_threshold_observe_both {N : ℕ} (i j : Fin N) (hij : i ≠ j) (γ a : I) :
    ((mprMixedThresholdObserve i j γ
      (fun U => (mprThresholdSuccessBit a (U i), mprThresholdSuccessBit a (U j)))
      (((mpr_threshold_success_bit_measurable a).comp (measurable_pi_apply i)).prodMk
        ((mpr_threshold_success_bit_measurable a).comp (measurable_pi_apply j)))) (true,true)).toReal =
      (γ : ℝ) * ((a : ℝ) * a) + (1 - (γ : ℝ)) * a := by
  let e (U : Fin N → I) := (mprThresholdSuccessBit a (U i), mprThresholdSuccessBit a (U j))
  have he : Measurable e := (((mpr_threshold_success_bit_measurable a).comp (measurable_pi_apply i)).prodMk
    ((mpr_threshold_success_bit_measurable a).comp (measurable_pi_apply j)))
  change ((mprMixedThresholdObserve i j γ e he) (true,true)).toReal = _
  rw [mprMixedThresholdObserve, Measure.toPMF_apply, Measure.map_apply he (MeasurableSet.singleton _)]
  have h : e ⁻¹' {(true,true)} = {U | U i ≤ a ∧ U j ≤ a} := by
    ext U
    simp [e, mprThresholdSuccessBit]
  rw [h]
  exact mpr_mixed_threshold_cohit i j hij γ a

def mprIndependentThresholdChannel {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i) : MprChannel N :=
  mprThresholdChannel p hp (mprIndependentThresholdMarks N)

theorem mpr_independent_threshold_channel_eq_observe {N : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (e : (Fin N → I) → Ω) (he : Measurable e)
    (f : Ω → Finset (Fin N) → Finset (Fin N)) (hf : ∀ w S, f w S ⊆ S)
    (hDecode : ∀ U S, S.filter (fun k => U k ≤ p S k) = f (e U) S) :
    mprIndependentThresholdChannel p hp = mprChannelOfMarks (mprIndependentThresholdObserve e he) f hf :=
  mpr_threshold_channel_eq_finite_mark p hp (mprIndependentThresholdMarks N) e he f hf hDecode

def mprMixedThresholdChannel {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i) (i j : Fin N) (γ : I) : MprChannel N :=
  mprThresholdChannel p hp (mprMixedThresholdMarks i j γ)

theorem mpr_mixed_threshold_channel_eq_observe {N : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i) (i j : Fin N) (γ : I)
    (e : (Fin N → I) → Ω) (he : Measurable e)
    (f : Ω → Finset (Fin N) → Finset (Fin N)) (hf : ∀ w S, f w S ⊆ S)
    (hDecode : ∀ U S, S.filter (fun k => U k ≤ p S k) = f (e U) S) :
    mprMixedThresholdChannel p hp i j γ = mprChannelOfMarks (mprMixedThresholdObserve i j γ e he) f hf :=
  mpr_threshold_channel_eq_finite_mark p hp (mprMixedThresholdMarks i j γ) e he f hf hDecode

private theorem mpr_threshold_decode_restrict {M N : ℕ} (f : Fin M ↪ Fin N)
    (F : Finset (Fin N) → Finset (Fin M)) (hF : ∀ T i, i ∈ F T ↔ f i ∈ T)
    (p : Finset (Fin N) → Fin N → I) (p₀ : Finset (Fin M) → Fin M → I)
    (S : Finset (Fin N)) (h : ∀ i ∈ F S, p S (f i) = p₀ (F S) i)
    (U : Fin N → I) :
    F (S.filter (fun i => U i ≤ p S i)) = (F S).filter (fun i => U (f i) ≤ p₀ (F S) i) := by
  ext i
  simp only [hF, Finset.mem_filter]
  exact and_congr_right fun hi => by rw [h i ((hF S i).mpr hi)]

/-- Independent threshold receptions project exactly onto any coordinate
subnetwork with the same retained thresholds. -/
theorem mpr_independent_threshold_reception_restrict {M N : ℕ} (f : Fin M ↪ Fin N)
    (F : Finset (Fin N) → Finset (Fin M)) (hF : ∀ T i, i ∈ F T ↔ f i ∈ T)
    (p : Finset (Fin N) → Fin N → I) (p₀ : Finset (Fin M) → Fin M → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (hp₀ : ∀ S T, S ⊆ T → ∀ i ∈ S, p₀ T i ≤ p₀ S i)
    (S : Finset (Fin N)) (h : ∀ i ∈ F S, p S (f i) = p₀ (F S) i) :
    (mprReceptionPMF (mprIndependentThresholdChannel p hp) S).map F =
      mprReceptionPMF (mprIndependentThresholdChannel p₀ hp₀) (F S) :=
  mpr_threshold_reception_map p p₀ hp hp₀ _ _ (fun U => U ∘ f)
    (Measurable.of_eval (fun i => measurable_pi_apply (f i))) (mpr_independent_threshold_marks_restrict f)
    F S (mpr_threshold_decode_restrict f F hF p p₀ S h)

/-- Mixed threshold receptions project exactly when both users sharing a
mark belong to the retained subnetwork. -/
theorem mpr_mixed_threshold_reception_restrict {M N : ℕ} (f : Fin M ↪ Fin N)
    (F : Finset (Fin N) → Finset (Fin M)) (hF : ∀ T i, i ∈ F T ↔ f i ∈ T)
    (p : Finset (Fin N) → Fin N → I) (p₀ : Finset (Fin M) → Fin M → I)
    (hp : ∀ S T, S ⊆ T → ∀ k ∈ S, p T k ≤ p S k)
    (hp₀ : ∀ S T, S ⊆ T → ∀ k ∈ S, p₀ T k ≤ p₀ S k)
    (i j : Fin M) (γ : I) (S : Finset (Fin N)) (h : ∀ k ∈ F S, p S (f k) = p₀ (F S) k) :
    (mprReceptionPMF (mprMixedThresholdChannel p hp (f i) (f j) γ) S).map F =
      mprReceptionPMF (mprMixedThresholdChannel p₀ hp₀ i j γ) (F S) :=
  mpr_threshold_reception_map p p₀ hp hp₀ _ _ (fun U => U ∘ f)
    (Measurable.of_eval (fun k => measurable_pi_apply (f k))) (mpr_mixed_threshold_marks_restrict f i j γ)
    F S (mpr_threshold_decode_restrict f F hF p p₀ S h)

theorem mpr_independent_threshold_cross_coupling {N : ℕ} (p' p : Finset (Fin N) → Fin N → I)
    (hp' : ∀ S T, S ⊆ T → ∀ i ∈ S, p' T i ≤ p' S i)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (T S : Finset (Fin N)) (hOrder : ∀ i ∈ S, p' T i ≤ p S i) :
    Nonempty (MonotoneOneStepCoupling (mprIndependentThresholdChannel p' hp')
      (mprIndependentThresholdChannel p hp) T S) :=
  mpr_threshold_channel_cross_coupling p' p hp' hp (mprIndependentThresholdMarks N) T S hOrder

theorem mpr_mixed_threshold_cross_coupling {N : ℕ} (p' p : Finset (Fin N) → Fin N → I)
    (hp' : ∀ S T, S ⊆ T → ∀ k ∈ S, p' T k ≤ p' S k)
    (hp : ∀ S T, S ⊆ T → ∀ k ∈ S, p T k ≤ p S k)
    (i j : Fin N) (γ : I) (T S : Finset (Fin N)) (hOrder : ∀ k ∈ S, p' T k ≤ p S k) :
    Nonempty (MonotoneOneStepCoupling (mprMixedThresholdChannel p' hp' i j γ)
      (mprMixedThresholdChannel p hp i j γ) T S) :=
  mpr_threshold_channel_cross_coupling p' p hp' hp (mprMixedThresholdMarks i j γ) T S hOrder

theorem mpr_mixed_threshold_same_marginals {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ k ∈ S, p T k ≤ p S k) (i j : Fin N) (γ : I) :
    (mprIndependentThresholdChannel p hp).FullStochDom ∧
    (mprMixedThresholdChannel p hp i j γ).FullStochDom ∧
    ∀ S k, (mprIndependentThresholdChannel p hp).marginal S k =
      (mprMixedThresholdChannel p hp i j γ).marginal S k := by
  refine ⟨mpr_threshold_channel_full _ _ _, mpr_threshold_channel_full _ _ _, ?_⟩
  intro S k
  by_cases hk : k ∈ S
  · exact (mpr_threshold_channel_marginal _ _ _ _ _ hk (mpr_independent_threshold_coordinate k)).trans
      (mpr_threshold_channel_marginal _ _ _ _ _ hk (mpr_mixed_threshold_coordinate i j k γ)).symm
  · rw [MprChannel.marginal_eq_zero_of_not_mem _ hk, MprChannel.marginal_eq_zero_of_not_mem _ hk]

/-- A positive independent component gives positive mass to every outcome
whose included thresholds all lie strictly between zero and one. -/
theorem mpr_mixed_threshold_joint_positive {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ k ∈ S, p T k ≤ p S k) (i j : Fin N) (γ : I)
    (hγ : 0 < (γ : ℝ)) (S R : Finset (Fin N)) (hRS : R ⊆ S)
    (hS : ∀ k ∈ S, 0 < (p S k : ℝ) ∧ (p S k : ℝ) < 1) :
    0 < (mprMixedThresholdChannel p hp i j γ).q S R := by
  let E : Set (Fin N → I) := {U | S.filter (fun k => U k ≤ p S k) = R}
  let V : Fin N → Set I := fun k => if k ∈ R then Iic (p S k) else Ioi (p S k)
  have hE : E = (S : Set (Fin N)).pi V := by
    ext U
    simp only [E, mem_setOf_eq, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h k hk
      by_cases hR : k ∈ R
      · have hfilter := Finset.mem_filter.mp (h.symm ▸ hR : k ∈ S.filter (fun k => U k ≤ p S k))
        simpa [V, hR] using hfilter.2
      · have hnot : ¬ U k ≤ p S k := fun hle => hR (h ▸ Finset.mem_filter.mpr ⟨hk, hle⟩)
        simpa [V, hR] using lt_of_not_ge hnot
    · intro h
      ext k
      by_cases hk : k ∈ S
      · have hU := h k hk
        by_cases hR : k ∈ R
        · have hle : U k ≤ p S k := by simpa [V, hR] using hU
          simp [hk,hR,hle]
        · have hlt : p S k < U k := by simpa [V, hR] using hU
          simp [hk,hR,hlt.not_ge]
      · have hnot : k ∉ R := fun hR => hk (hRS hR)
        simp [hk, hnot]
  have hμ : 0 < mprIndependentThresholdMarks N E := by
    rw [hE, mprIndependentThresholdMarks, Measure.pi_pi_finset]
    apply pos_iff_ne_zero.mpr
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    by_cases hR : k ∈ R
    · simpa [V, hR] using (ENNReal.ofReal_pos.mpr (hS k hk).1).ne'
    · simpa [V, hR] using (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hS k hk).2)).ne'
  rw [mprMixedThresholdChannel, mpr_threshold_channel_reception]
  change 0 < (mprMixedThresholdMarks i j γ).real E
  rw [measureReal_def]
  apply ENNReal.toReal_pos
  · rw [mprMixedThresholdMarks, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ne_of_gt ((pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hγ).ne' hμ.ne')).trans_le le_self_add)
  · exact measure_ne_top _ _

theorem mpr_independent_threshold_marginal {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ k ∈ S, p T k ≤ p S k)
    (S : Finset (Fin N)) (k : Fin N) (hk : k ∈ S) :
    (mprIndependentThresholdChannel p hp).marginal S k = p S k :=
  mpr_threshold_channel_marginal p hp _ S k hk (mpr_independent_threshold_coordinate k)

theorem mpr_independent_threshold_joint_positive {N : ℕ} (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ k ∈ S, p T k ≤ p S k) (i j : Fin N)
    (S R : Finset (Fin N)) (hRS : R ⊆ S)
    (hS : ∀ k ∈ S, 0 < (p S k : ℝ) ∧ (p S k : ℝ) < 1) :
    0 < (mprIndependentThresholdChannel p hp).q S R := by
  have hOne : mprMixedThresholdMarks i j (1 : I) = mprIndependentThresholdMarks N := by
    simp [mprMixedThresholdMarks]
  have h := mpr_mixed_threshold_joint_positive p hp i j (1 : I) (by norm_num) S R hRS hS
  unfold mprMixedThresholdChannel at h
  unfold mprIndependentThresholdChannel
  rw [mpr_threshold_channel_reception] at h ⊢
  simpa only [hOne] using h

open Lean Elab Command in
run_cmd do
  for n in [``mpr_mixed_threshold_cohit, ``mpr_independent_threshold_reception_restrict,
      ``mpr_mixed_threshold_reception_restrict, ``mpr_independent_threshold_cross_coupling,
      ``mpr_mixed_threshold_cross_coupling, ``mpr_mixed_threshold_observe_map,
      ``mpr_mixed_threshold_channel_eq_observe, ``mpr_independent_threshold_channel_eq_observe,
      ``mpr_independent_threshold_triple,
      ``mpr_threshold_success_bit_measurable, ``mpr_mixed_threshold_observe_bit,
      ``mpr_mixed_threshold_observe_both,
      ``mpr_mixed_threshold_same_marginals, ``mpr_mixed_threshold_joint_positive,
      ``mpr_independent_threshold_marginal, ``mpr_independent_threshold_joint_positive] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
