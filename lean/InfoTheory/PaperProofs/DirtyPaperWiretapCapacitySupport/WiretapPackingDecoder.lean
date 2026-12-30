import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapIdealPacking

/-! The measurable threshold decoder for the Gaussian packing experiment. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {U V M J : Type*} [MeasurableSpace U] [MeasurableSpace V]

private def packingPass (f : V × U → ℝ) (t : ℝ) (p : V × (M × J → U)) (m : M) : Prop :=
  ∃ j : J, t < f (p.1, p.2 (m,j))

/-- Success requires a unique message with any bin above the threshold. -/
noncomputable def packingDecoder (f : V × U → ℝ) (t : ℝ)
    (p : V × (M × J → U)) : Option M := by
  classical
  exact if h : ∃! m, packingPass f t p m then some h.exists.choose else none

private theorem packingDecoder_some (f : V × U → ℝ) (t : ℝ)
    (p : V × (M × J → U)) (m : M) :
    packingDecoder f t p = some m ↔
      packingPass f t p m ∧ ∀ l, packingPass f t p l → l = m := by
  classical
  unfold packingDecoder
  split
  · rename_i h
    constructor
    · intro hm
      have he := Option.some.inj hm
      subst m
      exact ⟨h.exists.choose_spec, fun l hl => h.unique hl h.exists.choose_spec⟩
    · intro hm
      exact congrArg some (hm.2 _ h.exists.choose_spec)
  · rename_i h
    constructor
    · intro hm
      cases hm
    · exact fun hm => (h ⟨m, hm.1, hm.2⟩).elim

/-- The decoder's failure event is precisely the event in the packing
estimate, including observations with zero or multiple passing messages. -/
theorem packingDecoder_error (f : V × U → ℝ) (t : ℝ) (i : M × J) :
    {p | packingDecoder f t p ≠ some i.1} = packingError f i t := by
  ext p
  simp only [mem_ofPred_eq, ne_eq, packingDecoder_some, packingError]
  apply not_congr
  unfold packingPass
  constructor
  · rintro ⟨h, hl⟩
    exact ⟨h, fun l ht => hl l.1 ⟨l.2, ht⟩⟩
  · rintro ⟨h, hl⟩
    exact ⟨h, fun l ⟨j, ht⟩ => hl (l,j) ht⟩

/-- Measurability holds jointly in the observation and the random book. -/
theorem packingDecoder_measurable [Fintype M] [Fintype J] [MeasurableSpace (Option M)]
    {f : V × U → ℝ} (hf : Measurable f) (t : ℝ) : Measurable (packingDecoder (M := M) (J := J) f t) := by
  classical
  let S : M → Set (V × (M × J → U)) := fun m => {p | packingPass f t p m}
  have hs (m : M) : MeasurableSet (S m) := by
    have he : S m = ⋃ j : J, {p | t < f (p.1, p.2 (m,j))} := by
      ext p
      simp [S, packingPass]
    rw [he]
    refine MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ?_
    exact hf.comp (measurable_fst.prodMk ((measurable_pi_apply (m,j)).comp measurable_snd))
  have hsome (m : M) : MeasurableSet {p : V × (M × J → U) | packingDecoder f t p = some m} := by
    have he : {p | packingDecoder f t p = some m} = S m \ (⋃ l : {l : M // l ≠ m}, S l) := by
      ext p
      simp only [mem_ofPred_eq, packingDecoder_some, mem_diff, mem_iUnion, S]
      constructor
      · rintro ⟨hp, hu⟩
        exact ⟨hp, fun ⟨l, hl⟩ => l.property (hu l hl)⟩
      · rintro ⟨hp, hu⟩
        exact ⟨hp, fun l hl => Classical.byContradiction fun hn => hu ⟨⟨l,hn⟩,hl⟩⟩
    rw [he]
    exact (hs m).diff (MeasurableSet.iUnion fun l : {l : M // l ≠ m} => hs l)
  apply measurable_to_countable'
  intro o
  cases o with
  | none =>
    have he : packingDecoder (M := M) (J := J) f t ⁻¹' {none} = (⋃ m : M, {p | packingDecoder f t p = some m})ᶜ := by
      ext p
      cases hp : packingDecoder f t p <;> simp [hp]
    rw [he]
    exact (MeasurableSet.iUnion hsome).compl
  | some m => exact hsome m

open Lean in
run_cmd do
  for result in #[``packingDecoder_error, ``packingDecoder_measurable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
