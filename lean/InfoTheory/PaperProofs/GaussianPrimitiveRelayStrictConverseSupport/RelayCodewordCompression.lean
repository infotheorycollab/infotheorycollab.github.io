import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordPinning

/-! Removing repeated codewords by pushing the input prior forward. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
/-- Conditional distributions depend only on the observation–output joint law,
so mapping the sample space before evaluating both variables gives the same kernel. -/
theorem condDistrib_pushforward_sample {Ω Ω' O E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace O] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → Ω'} (hf : Measurable f)
    {X : Ω' → O} (hX : Measurable X) {Y : Ω' → E} (hY : Measurable Y) :
    condDistrib Y X (μ.map f) = condDistrib (Y ∘ f) (X ∘ f) μ := by
  let C (p : {ν : Measure (O × E) // IsFiniteMeasure ν}) : Kernel O E :=
    letI := p.2
    p.1.condKernel
  have h : (μ.map f).map (fun a => (X a, Y a)) =
      μ.map (fun a => ((X ∘ f) a, (Y ∘ f) a)) := Measure.map_map (hX.prodMk hY) hf
  let p : {ν : Measure (O × E) // IsFiniteMeasure ν} :=
    ⟨(μ.map f).map (fun a => (X a, Y a)), inferInstance⟩
  let q : {ν : Measure (O × E) // IsFiniteMeasure ν} :=
    ⟨μ.map (fun a => ((X ∘ f) a, (Y ∘ f) a)), inferInstance⟩
  change C p = C q
  exact congrArg C (Subtype.ext h)

/-- Finite conditional entropy is preserved by mapping the sample space and
pulling back both variables. -/
theorem condEnt_pushforward_sample {Ω Ω' O I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace O] [Fintype I] [Nonempty I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → Ω'} (hf : Measurable f)
    {X : Ω' → O} (hX : Measurable X) {Y : Ω' → I} (hY : Measurable Y) :
    condEnt (μ.map f) Y X = condEnt μ (Y ∘ f) (X ∘ f) := by
  have hg : Measurable (fun p => Real.log (post (μ.map f) Y X (Y p) (X p))) := by
    apply Measurable.log
    exact measurable_eval_finite (fun y =>
      (Kernel.measurable_coe (condDistrib Y X (μ.map f)) (measurableSet_singleton y)).ennreal_toReal)
      hY hX
  unfold condEnt
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
  simp only [post, condDistrib_pushforward_sample μ hf hX hY, Function.comp_apply]

private theorem mi_congr_measure {Ω O I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace O] [Fintype I] [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ = ν) (Y : Ω → I) (X : Ω → O) :
    mi μ Y X = mi ν Y X := by
  subst ν
  rfl

private theorem mi_pushforward_sample {Ω Ω' O I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace O] [Fintype I] [Nonempty I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → Ω'} (hf : Measurable f)
    {X : Ω' → O} (hX : Measurable X) {Y : Ω' → I} (hY : Measurable Y) :
    mi (μ.map f) Y X = mi μ (Y ∘ f) (X ∘ f) := by
  unfold mi
  exact congrArg₂ (· - ·) (condEnt_pushforward_sample μ hf measurable_const hY)
    (condEnt_pushforward_sample μ hf hX hY)

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The transmitted vector viewed as a value in the finite codebook support. -/
def codewordLabel (i : Fin M) : Set.range c.x := ⟨c.x i, ⟨i, rfl⟩⟩

/-- Index the actual codeword without repeats. -/
noncomputable def compressedLabel (i : Fin M) : Fin (Fintype.card (Set.range c.x)) :=
  Fintype.equivFin (Set.range c.x) (c.codewordLabel i)

/-- A codebook of distinct transmitted vectors with the original relay map. The
destination decoder is immaterial to the law of the observables. -/
noncomputable def compressed [NeZero M] :
    RelayCode n (Fintype.card (Set.range c.x)) K where
  x i := ((Fintype.equivFin (Set.range c.x)).symm i).1
  hpow i := by
    obtain ⟨j, hj⟩ := ((Fintype.equivFin (Set.range c.x)).symm i).2
    rw [← hj]
    exact c.hpow j
  f := c.f
  hf := c.hf
  dec := fun _ => ⟨0, Fintype.card_pos⟩
  hdec := measurable_const

instance [NeZero M] : NeZero (Fintype.card (Set.range c.x)) :=
  ⟨Nat.ne_of_gt Fintype.card_pos⟩

theorem compressed_injective [NeZero M] : Function.Injective c.compressed.x :=
  Subtype.val_injective.comp (Fintype.equivFin (Set.range c.x)).symm.injective

@[simp] theorem compressed_x_label [NeZero M] (i : Fin M) :
    c.compressed.x (c.compressedLabel i) = c.x i := by
  simp [compressed, compressedLabel, codewordLabel]

/-- The map of the original experiment into its compressed representation keeps
both Gaussian noises. -/
noncomputable def compressedSample (p : Fin M × V n × V n) :
    Fin (Fintype.card (Set.range c.x)) × V n × V n :=
  (c.compressedLabel p.1, p.2)

theorem measurable_compressedSample : Measurable c.compressedSample :=
  ((measurable_of_finite c.compressedLabel).comp measurable_fst).prodMk measurable_snd

instance compressedPrior_isProbabilityMeasure (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (π.map c.compressedLabel) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_of_finite c.compressedLabel).aemeasurable).2 inferInstance

theorem compressed_priorLaw (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    (priorLaw n π).map c.compressedSample = priorLaw n (π.map c.compressedLabel) := by
  let N := (gam n 1).prod (gam n 1)
  change (π.prod N).map (Prod.map c.compressedLabel id) = (π.map c.compressedLabel).prod N
  rw [← Measure.map_prod_map _ _ (measurable_of_finite c.compressedLabel) measurable_id,
    Measure.map_id]

@[simp] theorem compressed_Z [NeZero M] (S : ℝ) (p : Fin M × V n × V n) :
    c.compressed.Z S (c.compressedSample p) = c.Z S p := by
  simp [Z, compressedSample]

@[simp] theorem compressed_Y [NeZero M] (S : ℝ) (p : Fin M × V n × V n) :
    c.compressed.Y S (c.compressedSample p) = c.Y S p := by
  simp [Y, compressedSample]

@[simp] theorem compressed_J [NeZero M] (S : ℝ) (p : Fin M × V n × V n) :
    c.compressed.J S (c.compressedSample p) = c.J S p := by
  change c.f (c.compressed.Z S (c.compressedSample p)) = c.f (c.Z S p)
  rw [c.compressed_Z]

@[simp] theorem compressed_relayProbe [NeZero M] (S t : ℝ) (p : Fin M × V n × V n) :
    c.compressed.relayProbe S t (c.compressedSample p) = c.relayProbe S t p := by
  change Real.sqrt t • c.compressed.Z S (c.compressedSample p) + p.2.2 = _
  rw [c.compressed_Z] <;> rfl

/-- Every code and every finite input prior has an injective representation whose
joint law preserves the actual codeword, relay index, relay output, probe, and
destination observation. -/
theorem compressed_relay_observable_law [NeZero M] (S S' t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    (priorLaw n (π.map c.compressedLabel)).map
      (fun p => (c.compressed.x p.1, c.compressed.J S p, c.compressed.Z S p,
        c.compressed.relayProbe S t p, c.compressed.Y S' p)) =
      (priorLaw n π).map
        (fun p => (c.x p.1, c.J S p, c.Z S p, c.relayProbe S t p, c.Y S' p)) := by
  let T (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) :=
    (c.compressed.x p.1, c.compressed.J S p, c.compressed.Z S p,
      c.compressed.relayProbe S t p, c.compressed.Y S' p)
  have hProbe : Measurable (c.compressed.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.compressed.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hT : Measurable T := ((measurable_of_finite c.compressed.x).comp measurable_fst).prodMk
    ((c.compressed.measurable_J S).prodMk ((c.compressed.measurable_Z S).prodMk
      (hProbe.prodMk (c.compressed.measurable_Y S'))))
  change (priorLaw n (π.map c.compressedLabel)).map T = _
  rw [← c.compressed_priorLaw π, Measure.map_map hT c.measurable_compressedSample]
  congr 1
  funext p
  change (c.compressed.x (c.compressedLabel p.1), c.compressed.J S (c.compressedSample p),
    c.compressed.Z S (c.compressedSample p), c.compressed.relayProbe S t (c.compressedSample p),
    c.compressed.Y S' (c.compressedSample p)) = _
  rw [c.compressed_x_label, c.compressed_J, c.compressed_Z,
    c.compressed_relayProbe, c.compressed_Y]

/-- The same observable-law equality holds on the product extension where the
probe noise is fresh and independent of the actual destination noise. -/
theorem compressed_relay_freshProbe_law [NeZero M] (S S' t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    ((priorLaw n (π.map c.compressedLabel)).prod (gam n 1)).map
      (fun p => (c.compressed.x p.1.1, c.compressed.J S p.1, c.compressed.Z S p.1,
        c.compressed.relayProbe S t (p.1.1, p.1.2.1, p.2), c.compressed.Y S' p.1)) =
      ((priorLaw n π).prod (gam n 1)).map
        (fun p => (c.x p.1.1, c.J S p.1, c.Z S p.1,
          c.relayProbe S t (p.1.1, p.1.2.1, p.2), c.Y S' p.1)) := by
  let Ω' := Fin (Fintype.card (Set.range c.x)) × V n × V n
  let Sₘ := Prod.map c.compressedSample (id : V n → V n)
  let T (p : Ω' × V n) :=
    (c.compressed.x p.1.1, c.compressed.J S p.1, c.compressed.Z S p.1,
      c.compressed.relayProbe S t (p.1.1, p.1.2.1, p.2), c.compressed.Y S' p.1)
  have hSₘ : Measurable Sₘ :=
    (c.measurable_compressedSample.comp measurable_fst).prodMk measurable_snd
  have hProbe : Measurable (fun p : Ω' × V n =>
      c.compressed.relayProbe S t (p.1.1, p.1.2.1, p.2)) := by
    change Measurable (fun p : Ω' × V n => Real.sqrt t • c.compressed.Z S p.1 + p.2)
    exact ((measurable_const (a := Real.sqrt t)).smul
      ((c.compressed.measurable_Z S).comp measurable_fst)).add measurable_snd
  have hT : Measurable T :=
    ((measurable_of_finite c.compressed.x).comp (measurable_fst.comp measurable_fst)).prodMk
      (((c.compressed.measurable_J S).comp measurable_fst).prodMk
        (((c.compressed.measurable_Z S).comp measurable_fst).prodMk
          (hProbe.prodMk ((c.compressed.measurable_Y S').comp measurable_fst))))
  have hMap :
      ((priorLaw n π).prod (gam n 1)).map Sₘ =
        (priorLaw n (π.map c.compressedLabel)).prod (gam n 1) := by
    rw [← Measure.map_prod_map _ _ c.measurable_compressedSample measurable_id,
      c.compressed_priorLaw π, Measure.map_id]
  change ((priorLaw n (π.map c.compressedLabel)).prod (gam n 1)).map T = _
  rw [← hMap, Measure.map_map hT hSₘ]
  congr 1
  funext p
  let q := c.compressedSample p.1
  have hProbeEq :
      c.compressed.relayProbe S t (q.1, q.2.1, p.2) =
        c.relayProbe S t (p.1.1, p.1.2.1, p.2) := by
    change Real.sqrt t • c.compressed.Z S (c.compressedSample p.1) + p.2 =
      Real.sqrt t • c.Z S p.1 + p.2
    rw [c.compressed_Z]
  change (c.compressed.x (c.compressedLabel p.1.1), c.compressed.J S (c.compressedSample p.1),
    c.compressed.Z S (c.compressedSample p.1), c.compressed.relayProbe S t (q.1, q.2.1, p.2),
    c.compressed.Y S' (c.compressedSample p.1)) = _
  rw [c.compressed_x_label, c.compressed_J, c.compressed_Z, hProbeEq, c.compressed_Y]

/-- Deduplicating messages leaves each relay slice law unchanged because the
conditional relay noise and partition depend on the transmitted vector alone. -/
theorem compressed_relaySlice [NeZero M] (S : ℝ) (i : Fin M) (j : Fin K) :
    c.compressed.relaySliceKernel S (c.compressedLabel i, j) = c.relaySliceKernel S (i, j) := by
  change volume.withDensity (fun z => ENNReal.ofReal
      (c.compressed.relaySliceDensity S (c.compressedLabel i) j z)) =
    volume.withDensity (fun z => ENNReal.ofReal (c.relaySliceDensity S i j z))
  simp only [relaySliceDensity, relayIndexMass, compressed_x_label]
  rfl

/-- The compressed-label normalized information is the original information
between the actual codeword and destination observation. -/
theorem compressed_priorRateMI [NeZero M] (S S' : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    c.compressed.priorRateMI (π.map c.compressedLabel) S S' =
      (1 / (n : ℝ)) * mi (priorLaw n π) (c.codewordLabel ∘ Prod.fst)
        (fun p => (c.Y S' p, c.J S p)) := by
  let E := (Fintype.equivFin (Set.range c.x)).symm
  let U (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) := E p.1
  let O (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) :=
    (c.compressed.Y S' p, c.compressed.J S p)
  let μ := priorLaw n π
  let μ' := priorLaw n (π.map c.compressedLabel)
  have hU : Measurable U := (measurable_of_finite E).comp measurable_fst
  have hO : Measurable O := (c.compressed.measurable_Y S').prodMk (c.compressed.measurable_J S)
  have hEq : U ∘ c.compressedSample = c.codewordLabel ∘ Prod.fst := by
    funext p
    simp [U, E, compressedSample, compressedLabel]
  have hEqO : O ∘ c.compressedSample = fun p => (c.Y S' p, c.J S p) := by
    funext p
    simp [O]
  have hI : mi μ' Prod.fst O = mi μ' U O := by
    change (condEnt μ' Prod.fst (fun _ => ()) - condEnt μ' Prod.fst O) =
      (condEnt μ' (E ∘ Prod.fst) (fun _ => ()) - condEnt μ' (E ∘ Prod.fst) O)
    rw [condEnt_equiv_finite measurable_fst measurable_const E,
      condEnt_equiv_finite measurable_fst hO E]
  have hTransfer : mi μ' U O = mi μ (c.codewordLabel ∘ Prod.fst)
      (fun p => (c.Y S' p, c.J S p)) := by
    have hLaw : μ' = μ.map c.compressedSample := (c.compressed_priorLaw π).symm
    have hMap := mi_pushforward_sample μ c.measurable_compressedSample hO hU
    rw [hEq, hEqO] at hMap
    exact (mi_congr_measure hLaw U O).trans hMap
  change (1 / (n : ℝ)) * mi μ' Prod.fst O = _
  rw [hI, hTransfer]

/-- The injective code labels are exactly the original transmitted codewords. -/
noncomputable def compressedCodewordEquiv :
    Fin (Fintype.card (Set.range c.x)) ≃ᵐ Set.range c.x where
  toEquiv := (Fintype.equivFin (Set.range c.x)).symm
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

/-- The real relay state is the actual transmitted vector and relay index. -/
noncomputable def actualCodewordState (S : ℝ) (p : Fin M × V n × V n) :
    Set.range c.x × Fin K :=
  (c.codewordLabel p.1, c.J S p)

theorem measurable_actualCodewordState (S : ℝ) : Measurable (c.actualCodewordState S) :=
  ((measurable_of_finite c.codewordLabel).comp measurable_fst).prodMk (c.measurable_J S)

/-- Relabelling a sample preserves the actual codeword and relay index pointwise. -/
theorem compressed_state_label [NeZero M] (S : ℝ) (p : Fin M × V n × V n) :
    (c.compressedCodewordEquiv.prodCongr (MeasurableEquiv.refl (Fin K)))
      ((c.compressedSample p).1, c.compressed.J S (c.compressedSample p)) =
      c.actualCodewordState S p := by
  change ((Fintype.equivFin (Set.range c.x)).symm (c.compressedLabel p.1),
    c.compressed.J S (c.compressedSample p)) = (c.codewordLabel p.1, c.J S p)
  rw [c.compressed_J]
  simp [compressedLabel]

/-- The finite relay-slice kernel on the actual codeword state. -/
noncomputable def actualCodewordSlice [NeZero M] (S : ℝ) :
    Kernel (Set.range c.x × Fin K) (V n) :=
  let E := c.compressedCodewordEquiv.prodCongr (MeasurableEquiv.refl (Fin K))
  (c.compressed.relaySliceKernel S).comap E.symm E.symm.measurable

instance [NeZero M] (S : ℝ) : IsMarkovKernel (c.actualCodewordSlice S) := by
  unfold actualCodewordSlice
  infer_instance

/-- The canonical finite-codeword conditioning kernel disintegrates the original
law of the actual codeword, relay index, and relay output. -/
theorem actualCodewordSlice_jointLaw [NeZero M] [NeZero K] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    (priorLaw n π).map (fun p => (c.actualCodewordState S p, c.Z S p)) =
      ((priorLaw n π).map (c.actualCodewordState S)) ⊗ₘ c.actualCodewordSlice S := by
  let E := c.compressedCodewordEquiv.prodCongr (MeasurableEquiv.refl (Fin K))
  let F := E.prodCongr (MeasurableEquiv.refl (V n))
  let μ := priorLaw n π
  let μ' := priorLaw n (π.map c.compressedLabel)
  let U (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) :=
    (p.1, c.compressed.J S p)
  let Z := c.compressed.Z S
  have hU : Measurable U := measurable_fst.prodMk (c.compressed.measurable_J S)
  have hZ : Measurable Z := c.compressed.measurable_Z S
  let W (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) := (U p, Z p)
  have hW : Measurable W := hU.prodMk hZ
  have hState : E ∘ U ∘ c.compressedSample = c.actualCodewordState S :=
    funext (c.compressed_state_label S)
  have hJoint : F ∘ W ∘ c.compressedSample = fun p => (c.actualCodewordState S p, c.Z S p) := by
    funext p
    change ((E ∘ U ∘ c.compressedSample) p, c.compressed.Z S (c.compressedSample p)) = _
    rw [hState, c.compressed_Z]
  have hStateMap : (μ'.map U).map E = μ.map (c.actualCodewordState S) := by
    change ((priorLaw n (π.map c.compressedLabel)).map U).map E = _
    rw [← c.compressed_priorLaw π, Measure.map_map hU c.measurable_compressedSample,
      Measure.map_map E.measurable (hU.comp c.measurable_compressedSample), hState]
  have hJointMap : (μ'.map W).map F = μ.map (fun p => (c.actualCodewordState S p, c.Z S p)) := by
    change ((priorLaw n (π.map c.compressedLabel)).map W).map F = _
    rw [← c.compressed_priorLaw π, Measure.map_map hW c.measurable_compressedSample,
      Measure.map_map F.measurable (hW.comp c.measurable_compressedSample), hJoint]
  haveI : IsProbabilityMeasure (μ'.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  rw [← hJointMap, c.compressed.relaySlice_jointLaw_prior S (π.map c.compressedLabel),
    ← compProd_map_measurableEquiv (μ'.map U) (c.compressed.relaySliceKernel S) E,
    hStateMap] <;> rfl

/-- The law of the distinct relay labels, mapped to their actual codeword
state, is the original relay-state law. -/
theorem compressed_actualCodewordState_map [NeZero M] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let E := c.compressedCodewordEquiv.prodCongr (MeasurableEquiv.refl (Fin K))
    ((priorLaw n (π.map c.compressedLabel)).map (fun p => (p.1, c.compressed.J S p))).map E =
      (priorLaw n π).map (c.actualCodewordState S) := by
  let E := c.compressedCodewordEquiv.prodCongr (MeasurableEquiv.refl (Fin K))
  let U (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) := (p.1, c.compressed.J S p)
  have hU : Measurable U := measurable_fst.prodMk (c.compressed.measurable_J S)
  have hState : E ∘ U ∘ c.compressedSample = c.actualCodewordState S :=
    funext (c.compressed_state_label S)
  change ((priorLaw n (π.map c.compressedLabel)).map U).map E = _
  rw [← c.compressed_priorLaw π, Measure.map_map hU c.measurable_compressedSample,
    Measure.map_map E.measurable (hU.comp c.measurable_compressedSample), hState]

/-- The Gaussian correlations on the actual codeword state are exactly those
computed on the distinct-label representation. -/
theorem actualCodewordCorrelations_eq [NeZero M] [NeZero K] (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    stateGaussianJointCorrelations ((priorLaw n π).map (c.actualCodewordState S))
      (c.actualCodewordSlice S) = c.compressed.relayPriorCorrelations S (π.map c.compressedLabel) := by
  let E := c.compressedCodewordEquiv.prodCongr (MeasurableEquiv.refl (Fin K))
  let μ := priorLaw n π
  let μ' := priorLaw n (π.map c.compressedLabel)
  let U (p : Fin (Fintype.card (Set.range c.x)) × V n × V n) := (p.1, c.compressed.J S p)
  have hU : Measurable U := measurable_fst.prodMk (c.compressed.measurable_J S)
  have hMap : (μ'.map U).map E = μ.map (c.actualCodewordState S) :=
    c.compressed_actualCodewordState_map S π
  haveI : IsProbabilityMeasure (μ'.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (μ.map (c.actualCodewordState S)) :=
    (Measure.isProbabilityMeasure_map_iff (c.measurable_actualCodewordState S).aemeasurable).2
      inferInstance
  rw [stateGaussianJointCorrelations_eq, ← hMap]
  exact stateGaussianCorrelations_relabel (μ'.map U) (c.compressed.relaySliceKernel S) E

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
