import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalSeed

/-! # The physical source seed satisfies all metadata guards and alias conditions -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters SourceRationalTemplate
open ReducerEntropyLayout (constant localAt probability sum)

variable {k l : ℕ}

@[local simp] private theorem inputFields_get (f : ReducerSourcePrecision.Field) :
    inputFields f = (inputAddress f : Register k l) := rfl

@[local simp] private theorem widthFields_get (f : ReducerNormalizedLog.WidthField) :
    widthFields f = (widthAddress f : Register k l) := rfl

@[local simp] private theorem thresholdFields_get (f : ReducerThresholds.Register) :
    thresholdFields f = (thresholdAddress f : Register k l) := rfl

private def precisionWrites : List (Register k l) :=
  [inputFields .height, inputFields .work, inputFields .ratio, inputFields .difference, inputFields .precision,
    inputFields .termCount, widthFields .termBound, widthFields .factor, widthFields .part]

private theorem stable {f : Register k l} (h : f ∉ precisionWrites) :
    ReducerCutSetPreparation.StableField inputFields widthFields f := by
  have avoid (g : Register k l) (hg : g ∈ precisionWrites) : f ≠ g :=
    fun e => h (e.symm ▸ hg)
  refine ⟨?_, avoid _ (by simp [precisionWrites]),
    avoid _ (by simp [precisionWrites]),
    avoid _ (by simp [precisionWrites]),
    avoid _ (by simp [precisionWrites]), ?_⟩
  · intro i hi
    simp only [ReducerSourcePrecision.instructions, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> apply avoid <;> simp [precisionWrites]
  · intro i hi
    simp only [ReducerNormalizedLog.widthInstructions, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply avoid <;> simp [precisionWrites]

private theorem stable_original (i : RationalField k l) :
    ReducerCutSetPreparation.StableField inputFields widthFields (original i) :=
  stable (by simp [precisionWrites, original, inputAddress, widthAddress])

private theorem stable_entropyWork (r : ReducerEntropyLayout.Register k l) :
    ReducerCutSetPreparation.StableField inputFields widthFields (entropyWork r) :=
  stable (by simp [precisionWrites, inputAddress, widthAddress])

private theorem stable_extra (i : Fin 9) : ReducerCutSetPreparation.StableField inputFields widthFields (extra i : Register k l) :=
  stable (by simp [precisionWrites, inputAddress, widthAddress])

private theorem stable_threshold (f : ReducerThresholds.Register) :
    ReducerCutSetPreparation.StableField inputFields widthFields (thresholdFields (k := k) (l := l) f) := by
  cases f
  all_goals first | exact stable_original _ | exact stable (by simp [precisionWrites, thresholdAddress, inputAddress, widthAddress])

private theorem widthSeed {q : ℚ} (I : RationalTwoWayInput) (f : ReducerNormalizedLog.WidthField)
    (h : f ≠ .height) (h' : f ≠ .terms) (hv : literal I.k I.l (widthWork f) = q) :
    (ReducerCutSetPreparation.withTerms inputFields (seed I) I).bank (widthFields f) = q := by
  have hf : widthFields f = (widthWork f : Register I.k I.l) := by
    cases f <;> first | exact False.elim (h rfl) | exact False.elim (h' rfl) | rfl
  rw [ReducerCutSetPreparation.withTerms_preserves]
  · exact (seed_width I f h h').trans hv
  · intro i hi
    rw [hf]
    simp only [ReducerSourcePrecision.instructions, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> intro e <;> cases e
  · rw [hf]; intro e; cases e
  · rw [hf]; intro e; cases e
  · rw [hf]; intro e; cases e
  · rw [hf]; intro e; cases e

/-- All cut-set data come from the canonical source and dimension-fixed literals. -/
theorem cutSetLoaded (I : RationalTwoWayInput) : ReducerCutSetPreparation.LoadedSource I cutSet (seed I) := by
  refine ⟨seed_tolerance I, seed_length I, rfl, rfl, rfl, rfl, rfl, rfl,
    fun z => ⟨seed_probability I z, stable_original _⟩,
    ⟨rfl, stable_entropyWork _⟩, ⟨rfl, stable_entropyWork _⟩,
    ⟨rfl, stable_entropyWork _⟩, ⟨rfl, stable_entropyWork _⟩,
    widthSeed I .one (by decide) (by decide) rfl, widthSeed I .two (by decide) (by decide) rfl,
    widthSeed I .three (by decide) (by decide) rfl, widthSeed I .four (by decide) (by decide) rfl,
    widthSeed I .five (by decide) (by decide) rfl, widthSeed I .eight (by decide) (by decide) rfl,
    widthSeed I .twelve (by decide) (by decide) rfl, ?_, ?_⟩
  · exact fun i => ⟨rfl, stable_entropyWork _⟩
  · exact fun q _ f => ⟨rfl, stable_entropyWork _⟩

private theorem cutoffReadOnly {f : Register k l}
    (hs : ReducerCutSetPreparation.StableField inputFields widthFields f)
    (out : f ≠ widthWork .termBound) (work : ∀ r, f ≠ entropyWork r) :
    ReducerSourceMetadata.CutSetReadOnly layout f := by
  refine ⟨hs, ?_⟩
  intro r hr
  refine ⟨fun e => ?_, fun q _ => ⟨fun e => ?_, fun j e => ?_⟩⟩
  · subst r
    exact out hr.symm
  · subst r
    exact work _ hr.symm
  · subst r
    exact work _ hr.symm

private theorem originalSafe (i : RationalField k l) :
    ReducerSourceMetadata.BeforeThresholdReadOnly layout (original i) := by
  refine ⟨cutoffReadOnly (stable_original i) (by intro h; cases h) (by intro r h; cases h), ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h

private theorem extraSafe (i : Fin 9) (h₁ : i ≠ 4) (h₂ : i ≠ 5) :
    ReducerSourceMetadata.BeforeThresholdReadOnly (layout (k := k) (l := l)) (extra i) := by
  refine ⟨cutoffReadOnly (stable_extra i) (by intro h; cases h) (by intro r h; cases h), ?_, ?_⟩
  · exact fun h => h₁ (Sum.inl.inj (Sum.inr.inj h))
  · exact fun h => h₂ (Sum.inl.inj (Sum.inr.inj h))

private theorem thresholdSafe (r : ReducerThresholds.Register) :
    ReducerSourceMetadata.BeforeThresholdReadOnly (layout (k := k) (l := l)) (thresholdFields r) := by
  cases r
  all_goals
    first
    | exact originalSafe _
    | refine ⟨cutoffReadOnly (stable_threshold _) (by intro h; cases h)
        (by intro r h; cases h), ?_, ?_⟩ <;> intro h <;> cases h

private theorem tableSlot {indices : List (RationalField k l)} {f : Register k l}
    {r : ReducerThresholds.Register} {hr : r ≠ .tolerance}
    (h : f ∈ (minSources indices r hr).map Subtype.val) : ∃ i, original i = f := by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp h
  change x ∈ indices.map _ at hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨i, e⟩

private theorem readSlotSafe {f : Register k l} (h : ReducerThresholdPreamble.ReadSlot threshold f) :
    ReducerSourceMetadata.BeforeThresholdReadOnly layout f := by
  rcases h with h | ⟨r, rfl⟩ | h
  · change f ∈ [one, thresholdFields .sourceMinimum, thresholdFields .distortionMinimum,
      firstTarget, secondTarget] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact extraSafe 7 (by decide) (by decide)
    · exact thresholdSafe .sourceMinimum
    · exact thresholdSafe .distortionMinimum
    · exact extraSafe 1 (by decide) (by decide)
    · exact extraSafe 2 (by decide) (by decide)
  · exact thresholdSafe r
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨i, rfl⟩ := tableSlot (indices := probabilitySlots k l)
        (r := .sourceMinimum) (hr := by decide) h
      exact originalSafe i
    · obtain ⟨i, rfl⟩ := tableSlot (indices := ReducerSourceMaximum.firstTableSlots k l)
        (r := .distortionMinimum) (hr := by decide) h
      exact originalSafe i
    · obtain ⟨i, rfl⟩ := tableSlot (indices := ReducerSourceMaximum.secondTableSlots k l)
        (r := .distortionMinimum) (hr := by decide) h
      exact originalSafe i

private theorem minSourceValues (I : RationalTwoWayInput) (indices : List (RationalField I.k I.l))
    (best : ReducerThresholds.Register) (hBest : best ≠ .tolerance) :
    (minSources indices best hBest).map (fun f => (seed I).bank f.val) = indices.map (fieldValue I) := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
    change fieldValue I i :: (minSources tail best hBest).map (fun f => (seed I).bank f.val) = _
    rw [ih]
    rfl

private theorem seedMinima (I : RationalTwoWayInput) : ReducerPositiveMinimum.LoadedMinima minima (seed I) I := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [minima, minSourceValues]
    simp only [probabilitySlots, rationalTableEntries, List.map_flatten, List.map_ofFn, Function.comp_def,
      SourceCanonicalFields.probability_value, Equiv.symm_apply_apply]
  · rw [minima, minSourceValues]
    exact ReducerSourceMaximum.firstTableSlots_values I
  · rw [minima, minSourceValues]
    exact ReducerSourceMaximum.secondTableSlots_values I
  · intro h; cases h
  · constructor <;> intro h <;> cases h
  · refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  · intro f hf
    obtain ⟨i, hi⟩ := tableSlot (indices := ReducerSourceMaximum.firstTableSlots I.k I.l)
      (r := .distortionMinimum) (hr := by decide) (List.mem_map_of_mem (f := Subtype.val) hf)
    exact fun e => by cases hi.trans e
  · intro f hf
    obtain ⟨i, hi⟩ := tableSlot (indices := ReducerSourceMaximum.secondTableSlots I.k I.l)
      (r := .distortionMinimum) (hr := by decide) (List.mem_map_of_mem (f := Subtype.val) hf)
    exact fun e => by cases hi.trans e

private theorem seedThresholds (I : RationalTwoWayInput) (h₁ : 0 ≤ I.D.1) (h₂ : 0 ≤ I.D.2) :
    ReducerThresholdPreamble.LoadedInput threshold (seed I) I := by
  refine ⟨seedMinima I, rfl, h₁, h₂, ?_⟩
  intro f hp hd hc hn
  change (seed I).bank (thresholdFields f) = _
  rw [seed_thresholds]
  cases f <;> first
    | exact False.elim (hp rfl)
    | exact False.elim (hd rfl)
    | exact False.elim (hc rfl)
    | exact False.elim (hn rfl)
    | rfl

private theorem thresholdWrites_exact :
    ReducerSourceMetadata.thresholdWrites (layout (k := k) (l := l)) =
      [thresholdWork .sourceMinimum, thresholdWork .distortionMinimum, minimumScratch, thresholdWork .cap,
        thresholdWork .zeroCount, firstTarget, secondTarget, thresholdWork .powerWork,
        thresholdWork .denominatorWork, thresholdWork .candidate] := rfl

/-- The shared bank's seed is accepted by the complete source metadata machine. -/
theorem loaded (I : RationalTwoWayInput) (h₁ : 0 ≤ I.D.1) (h₂ : 0 ≤ I.D.2) :
    ReducerSourceMetadata.Loaded I layout (seed I) := by
  refine ⟨cutSetLoaded I, seedThresholds I h₁ h₂, ?_, seed_original I, seed_maximum I,
    cutoffReadOnly (stable_extra 4) (by intro h; cases h) (by intro r h; cases h), fun _ h => readSlotSafe h,
    ?_, ?_, ?_, seed_cutoff I, seed_tolerance I, ?_, ?_⟩
  · intro i
    refine ⟨originalSafe i, ?_⟩
    change original i ∉ ReducerSourceMetadata.thresholdWrites (layout (k := I.k) (l := I.l))
    simp [thresholdWrites_exact, original]
  · constructor <;> intro h <;> cases h
  · change widthWork .termBound ∉ ReducerSourceMetadata.thresholdWrites (layout (k := I.k) (l := I.l))
    simp [thresholdWrites_exact]
  · change maximum ∉ ReducerSourceMetadata.thresholdWrites (layout (k := I.k) (l := I.l))
    simp [thresholdWrites_exact]
  · refine ⟨extraSafe 6 (by decide) (by decide), ?_⟩
    change cutoff ∉ ReducerSourceMetadata.thresholdWrites (layout (k := I.k) (l := I.l))
    simp [thresholdWrites_exact]
  · refine ⟨originalSafe _, ?_⟩
    change tolerance ∉ ReducerSourceMetadata.thresholdWrites (layout (k := I.k) (l := I.l))
    simp [thresholdWrites_exact]

theorem lengthReadOnly (k l : ℕ) :
    ReducerSourceMetadata.ReadOnly (layout (k := k) (l := l)) inputLength :=
  ⟨extraSafe 0 (by decide) (by decide), by simp [thresholdWrites_exact]⟩

theorem sixteenReadOnly (k l : ℕ) :
    ReducerSourceMetadata.ReadOnly (layout (k := k) (l := l)) sixteen :=
  ⟨extraSafe 8 (by decide) (by decide), by simp [thresholdWrites_exact]⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
