import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.NLetterModel

/-! Fresh-noise laws for the single-letter variables of the relay converse. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open InfoTheory

private theorem awgn_coordinate_indep_of_unchanged {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {n : ℕ} (i : Fin (n + 1)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω × (Fin (n + 1) → ℝ) → X) (hf : Measurable f)
    (hNoUse : ∀ (o : Ω) (z z' : Fin (n + 1) → ℝ),
      (∀ j, j ≠ i → z j = z' j) → f (o, z) = f (o, z')) :
    let η := μ.prod (awgnNoise (n + 1) 1)
    let z : Ω × (Fin (n + 1) → ℝ) → ℝ := fun p ↦ p.2 i
    IndepFun f z η ∧ η.map z = gaussianReal 0 1 := by
  let g : Ω × (Fin n → ℝ) → X := fun p ↦ f (p.1, Fin.insertNth i 0 p.2)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦ by
    cases j using Fin.succAboveCases i with
    | x => simpa only [Fin.insertNth_apply_same] using
        (measurable_const : Measurable fun _ : Ω × (Fin n → ℝ) ↦ (0 : ℝ))
    | p j =>
      simp_rw [Fin.insertNth_apply_succAbove]
      exact (measurable_pi_apply j).comp
        (measurable_snd : Measurable (Prod.snd : Ω × (Fin n → ℝ) → (Fin n → ℝ)))))
  have heq : (fun p : Ω × (Fin (n + 1) → ℝ) ↦ g (p.1, fun j ↦ p.2 (i.succAbove j))) = f := by
    funext p
    apply hNoUse
    intro j hj
    cases j using Fin.succAboveCases i with
    | x => exact (hj rfl).elim
    | p j =>
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i 0 (fun k ↦ p.2 (i.succAbove k)) j
  simpa only [heq] using awgn_coordinate_indep_of_remaining i μ g hg

private theorem indepFun_of_measurePreserving {Ω Ω' X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {e : Ω → Ω'} (he : MeasurePreserving e μ ν) {x : Ω' → X} {y : Ω' → Y}
    (hx : Measurable x) (hy : Measurable y) (h : IndepFun x y ν) :
    IndepFun (x ∘ e) (y ∘ e) μ := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (hx.comp he.measurable).aemeasurable
    (hy.comp he.measurable).aemeasurable).mpr
  change μ.map ((fun p ↦ (x p, y p)) ∘ e) = _
  rw [← Measure.map_map (hx.prodMk hy) he.measurable,
    ← Measure.map_map hx he.measurable, ← Measure.map_map hy he.measurable, he.map_eq]
  exact h.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable

namespace RelayCode

variable {n M : ℕ}

/-- Strict causality makes the relay input unchanged by changes at or after the selected time. -/
theorem relayInput_congr_history (code : RelayCode n M) (a : ℝ) (m : Fin M)
    (i : Fin n) (z z' : Fin n → ℝ) (h : ∀ j, j < i → z j = z' j) :
    code.relayInput a m z i = code.relayInput a m z' i := by
  unfold relayInput relayOutput
  congr 1
  funext j
  rw [h ⟨j.val, j.isLt.trans i.isLt⟩ j.isLt]

private theorem sampled_destination_noise_without_relay_input (code : RelayCode n M)
    (hn : 0 < n) (hM : 0 < M) (a b : ℝ) :
    let ν := samplingLaw hn hM
    let z : SamplingSpace n M → ℝ := fun p ↦ p.2.2.2 p.1
    let other : SamplingSpace n M → ℝ × ℝ × RelayAuxiliary n :=
      fun p ↦ (code.source p.2.1 p.1, p.2.2.1 p.1, code.sampleAuxiliary a b p)
    IndepFun other z ν ∧ ν.map z = gaussianReal 0 1 := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    let ξ := (uniformFin hM).toMeasure
    let W := awgnNoise (n + 1) 1
    let η := ξ.prod (W.prod W)
    let e : (Fin M × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ≃ᵐ
        (Fin M × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ) := MeasurableEquiv.prodAssoc.symm
    have he : MeasurePreserving e η ((ξ.prod W).prod W) := (measurePreserving_prodAssoc ξ W W).symm
    let f (i : Fin (n + 1)) (p : (Fin M × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ)) :=
      (code.source p.1.1 i, p.1.2 i, code.sampleAuxiliary a b (i, p.1.1, p.1.2, p.2))
    let z (i : Fin (n + 1)) (p : (Fin M × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ)) := p.2 i
    have hf (i : Fin (n + 1)) : Measurable (f i) := by
      exact ((measurable_of_countable (fun m ↦ code.source m i)).comp
        (measurable_fst.comp measurable_fst)).prodMk
          (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
            ((code.measurable_sampleAuxiliary a b).comp (by fun_prop)))
    have hz (i : Fin (n + 1)) : Measurable (z i) := (measurable_pi_apply i).comp measurable_snd
    have hFixed (i : Fin (n + 1)) : IndepFun ((f i) ∘ e) ((z i) ∘ e) η ∧
        η.map ((z i) ∘ e) = gaussianReal 0 1 := by
      obtain ⟨hInd, hLaw⟩ := awgn_coordinate_indep_of_unchanged i (ξ.prod W) (f i) (hf i)
        (fun p z₁ z₂ h ↦ by
          unfold f sampleAuxiliary
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
          funext j
          dsimp only
          by_cases hj : i < j
          · simp only [hj, ite_true, destinationOutput, h j (ne_of_gt hj)]
          · simp only [hj, ite_false])
      refine ⟨indepFun_of_measurePreserving he (hf i) (hz i) hInd, ?_⟩
      rw [← Measure.map_map (hz i) he.measurable, he.map_eq]
      exact hLaw
    exact sampled_indep_of_common_marginal hn η (gaussianReal 0 1)
      (fun i ↦ f i ∘ e) (fun i ↦ z i ∘ e) (fun i ↦ (hf i).comp he.measurable)
      (fun i ↦ (hz i).comp he.measurable) (fun i ↦ (hFixed i).1) (fun i ↦ (hFixed i).2)

/-- The sampled destination noise is standard Gaussian and independent of both current inputs,
the relay noise and the entire mixed-history auxiliary. -/
theorem sampled_destination_noise (code : RelayCode n M) (hn : 0 < n) (hM : 0 < M) (a b : ℝ) :
    let ν := samplingLaw hn hM
    let z : SamplingSpace n M → ℝ := fun p ↦ p.2.2.2 p.1
    let other : SamplingSpace n M → ℝ × ℝ × ℝ × RelayAuxiliary n :=
      fun p ↦ (code.source p.2.1 p.1, code.relayInput a p.2.1 p.2.2.1 p.1,
        p.2.2.1 p.1, code.sampleAuxiliary a b p)
    IndepFun other z ν ∧ ν.map z = gaussianReal 0 1 := by
  obtain ⟨hInd, hLaw⟩ := code.sampled_destination_noise_without_relay_input hn hM a b
  let read : ℝ × ℝ × RelayAuxiliary n → ℝ × ℝ × ℝ × RelayAuxiliary n :=
    fun p ↦ (p.1, code.relayInputFromAuxiliary p.2.2, p.2.1, p.2.2)
  have hread : Measurable read := measurable_fst.prodMk
    ((code.measurable_relayInputFromAuxiliary.comp (measurable_snd.comp measurable_snd)).prodMk
      measurable_snd)
  refine ⟨?_, hLaw⟩
  have h := hInd.comp hread measurable_id
  exact h.congr (ae_of_all _ fun p ↦ by
    rw [Function.comp_apply]
    change (_, code.relayInputFromAuxiliary (code.sampleAuxiliary a b p), _, _) = _
    rw [← code.relay_input_eq_of_auxiliary a b p]) (ae_of_all _ fun _ ↦ rfl)

/-- The sampled relay noise is standard Gaussian and independent of both current inputs. -/
theorem sampled_relay_noise (code : RelayCode n M) (hn : 0 < n) (hM : 0 < M) (a : ℝ) :
    let ν := samplingLaw hn hM
    let zr : SamplingSpace n M → ℝ := fun p ↦ p.2.2.1 p.1
    let inputs : SamplingSpace n M → ℝ × ℝ :=
      fun p ↦ (code.source p.2.1 p.1, code.relayInput a p.2.1 p.2.2.1 p.1)
    IndepFun inputs zr ν ∧ ν.map zr = gaussianReal 0 1 := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    let ξ := (uniformFin hM).toMeasure
    let W := awgnNoise (n + 1) 1
    let η := ξ.prod (W.prod W)
    let e : (Fin M × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) →
        (Fin M × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ) :=
      fun p ↦ ((p.1, p.2.2), p.2.1)
    have he : MeasurePreserving e η ((ξ.prod W).prod W) :=
      (measurePreserving_prodAssoc ξ W W).symm.comp
        ((MeasurePreserving.id ξ).prod Measure.measurePreserving_swap)
    let f (i : Fin (n + 1)) (p : (Fin M × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ)) :=
      (code.source p.1.1 i, code.relayInput a p.1.1 p.2 i)
    let z (i : Fin (n + 1)) (p : (Fin M × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ)) := p.2 i
    have hf (i : Fin (n + 1)) : Measurable (f i) := by
      have h : Measurable (fun p : Fin M × (Fin (n + 1) → ℝ) ↦
          (code.source p.1 i, code.relayInput a p.1 p.2 i)) :=
        measurable_from_prod_countable_right fun m ↦
          (measurable_const : Measurable (fun _ : Fin (n + 1) → ℝ ↦ code.source m i)).prodMk
            (code.measurable_relayInput a m i)
      exact h.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hz (i : Fin (n + 1)) : Measurable (z i) := (measurable_pi_apply i).comp measurable_snd
    have hFixed (i : Fin (n + 1)) : IndepFun ((f i) ∘ e) ((z i) ∘ e) η ∧
        η.map ((z i) ∘ e) = gaussianReal 0 1 := by
      obtain ⟨hInd, hLaw⟩ := awgn_coordinate_indep_of_unchanged i (ξ.prod W) (f i) (hf i)
        (fun p z₁ z₂ h ↦ Prod.ext rfl (code.relayInput_congr_history a p.1 i z₁ z₂
          (fun j hj ↦ h j hj.ne)))
      refine ⟨indepFun_of_measurePreserving he (hf i) (hz i) hInd, ?_⟩
      rw [← Measure.map_map (hz i) he.measurable, he.map_eq]
      exact hLaw
    exact sampled_indep_of_common_marginal hn η (gaussianReal 0 1)
      (fun i ↦ f i ∘ e) (fun i ↦ z i ∘ e) (fun i ↦ (hf i).comp he.measurable)
      (fun i ↦ (hz i).comp he.measurable) (fun i ↦ (hFixed i).1) (fun i ↦ (hFixed i).2)

end RelayCode

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
