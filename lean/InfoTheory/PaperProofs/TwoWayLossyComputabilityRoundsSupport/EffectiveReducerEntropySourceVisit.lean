import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMetadata
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropySeed
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyVisitBound
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceEncodedHeight

/-! # Execute one exact cut-set contribution from the original source register file -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout

open RationalRegisters
open scoped BigOperators
open ReducerEntropyQueries (Query)
open ReducerEntropyMassVisit (RoundField)

abbrev truncationBits (I : RationalTwoWayInput) := binaryPrecision (I.tolerance / 32)

/-- These six words are installed by the counted input and precision stages.
The source table remains in its original row-major order. -/
structure SourceWords (I : RationalTwoWayInput) (s : RegisterState (Register I.k I.l)) : Prop where
  probabilityWord : ∀ z, s.bank (probability z) = I.p z
  zeroWord : s.bank (constant 0) = 0
  oneWord : s.bank (constant 1) = 1
  twoWord : s.bank (constant 2) = 2
  alphabetWord : s.bank (constant 3) = (I.k * I.l : ℕ)
  termsWord : s.bank (constant 4) = (truncationBits I + 2 : ℕ)
  heightWord : s.bank (constant 5) = (ReducerRawLog.rawHeight (2 * I.cutSetWordHeight + 1) (truncationBits I + 2) : ℕ)

theorem source_separate {k l : ℕ} (q : Query k l) (i : Fin 3) (upper : Bool) :
    ∀ f ∈ (queryLayout q i upper).source, f ≠ (queryLayout q i upper).weight .mass := by
  intro f hf
  change f ∈ List.map probability (ReducerEntropyQueries.cells q) at hf
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
  rintro ⟨⟩

theorem scale_separate {k l : ℕ} (q : Query k l) (i : Fin 3) (upper : Bool) :
    (queryLayout q i upper).scale ≠ (queryLayout q i upper).weight .mass := by
  rintro ⟨⟩

/-- One finite source operation consists of the five physical settings copies
and the actual normalized-log and weighted-addition stage. -/
def sourceRoutine (solver : KhachiyanBinarySolver) {k l : ℕ} (q : Query k l) (i : Fin 3) (upper : Bool) :
    Routine (Alphabet solver (Register k l)) :=
  (routine solver (seedInstructions q)).followedBy
    (ReducerEntropyMassVisit.routine solver (queryLayout q i upper) upper)

noncomputable def sourceResult (I : RationalTwoWayInput) (q : Query I.k I.l) (i : Fin 3) (upper : Bool)
    (s : RegisterState (Register I.k I.l)) : RegisterState (Register I.k I.l) :=
  ReducerEntropyMassVisit.result (queryLayout q i upper) (seeded q s) I.cutSetWordHeight (truncationBits I) upper

def sourceTime (solver : KhachiyanBinarySolver) {k l : ℕ} (q : Query k l) (C H bits : ℕ) : ℕ :=
  5 * stepBudget solver (32 * (C + 1)) + 1 +
    ReducerEntropyMassVisit.queryTime solver (32 * (C + 1)) H bits (ReducerEntropyQueries.cells q).length

def sourceWidth {k l : ℕ} (q : Query k l) (C H bits : ℕ) : ℕ :=
  ReducerEntropyMassVisit.finalWidth (32 * (C + 1)) (ReducerEntropyQueries.cells q).length H bits

private theorem source_mass (I : RationalTwoWayInput) (q : Query I.k I.l) (i : Fin 3) (upper : Bool)
    (s : RegisterState (Register I.k I.l)) (loaded : SourceWords I s) :
    ReducerEntropyMassVisit.mass (queryLayout q i upper) (seeded q s) = ReducerEntropyQueries.normalized I.p q := by
  have hP (z : Fin I.k × Fin I.l) : (seeded q s).bank (probability z) = I.p z :=
    (seeded_other q s (by intro f; rintro ⟨⟩)).trans (loaded.probabilityWord z)
  have hScale := (seeded_constant q s 3).trans loaded.alphabetWord
  have hMap : List.map (fun z => (seeded q s).bank (Sum.inl (Sum.inl z))) (ReducerEntropyQueries.cells q) =
      List.map I.p (ReducerEntropyQueries.cells q) :=
    List.map_congr_left (fun z _ => hP z)
  simp [ReducerEntropyMassVisit.mass, queryLayout, layout, ReducerEntropyQueries.normalized, Function.comp_def, hMap, hScale]

private theorem normalized_source_bounds (I : RationalTwoWayInput) (q : Query I.k I.l)
    (hk : 0 < I.k) (hl : 0 < I.l) (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    let m := ReducerEntropyQueries.normalized I.p q
    BernsteinRatHeight m I.cutSetWordHeight ∧ (0 ≤ m ∧ m ≤ 1) := by
  have hW := I.cutSetMassHeight hk hl
  have hP := I.normalizedEntropyWords hk hl hP0 hP1
  rw [ReducerEntropyQueries.normalized_eq]
  cases q with
  | joint z => exact ⟨hW.1 z.1 z.2, hP.1 z.1 z.2⟩
  | col y => exact ⟨hW.2.2 y, hP.2.2 y⟩
  | row x => exact ⟨hW.2.1 x, hP.2.1 x⟩

/-- The exact result, deadline and output width for a physically seeded query. -/
noncomputable def sourceInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (q : Query I.k I.l) (i : Fin 3) (upper : Bool) (s : RegisterState (Register I.k I.l)) {C : ℕ}
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (loaded : SourceWords I s) (fit : BankFits C s)
    (fresh : ∀ f : RoundField, s.bank (localAt q (.inr (.inl f))) = 0) :
    (sourceRoutine solver q i upper).Runs (memory solver s) (memory solver (sourceResult I q i upper s))
      (sourceTime solver q C I.cutSetWordHeight (truncationBits I)) ×
    PLift (BankFits (sourceWidth q C I.cutSetWordHeight (truncationBits I)) (sourceResult I q i upper s)) := by
  let r := queryLayout q i upper
  let init := seeded q s
  let H := I.cutSetWordHeight
  let bits := truncationBits I
  have hH : 1 ≤ H := by dsimp [H, RationalTwoWayInput.cutSetWordHeight]; omega
  have hTerms : bits + 2 ≤ H := I.cutSetTerms_le hγ
  have h0 : init.bank (r.weight .zero) = 0 := (seeded_constant q s 0).trans loaded.zeroWord
  have ws : ReducerEntropyMassVisit.Wiring r upper := layout_wiring q i upper _
  have ss : ReducerEntropyMassVisit.Settings r init H bits :=
    seeded_settings q i upper s _ H bits loaded.zeroWord loaded.oneWord loaded.twoWord loaded.termsWord loaded.heightWord fresh
  have hBounds := normalized_source_bounds I q hk hl hP0 hP1
  have hMass := source_mass I q i upper s loaded
  have hWidth : BernsteinRatHeight (ReducerEntropyMassVisit.mass r init) H := by rw [hMass]; exact hBounds.1
  have hPositive : 0 ≤ ReducerEntropyMassVisit.mass r init := by rw [hMass]; exact hBounds.2.1
  have hReady := ReducerEntropyMassVisit.prepared_ready r init ws ss (source_separate q i upper)
    (scale_separate q i upper) h0 hWidth
  have hPrepared : BernsteinRatHeight ((ReducerEntropyMassVisit.prepared r init).bank (r.weight .mass)) H :=
    (ReducerEntropyMassVisit.prepared_mass r init (source_separate q i upper) (scale_separate q i upper) h0
      ws.weightMass).symm ▸ hWidth
  have ht := ReducerEntropyMassVisit.inTimeWithBounds solver r init hH hTerms (seeded_bank_width q s fit) ws ss
    h0 (source_separate q i upper) (scale_separate q i upper) hWidth hPositive
  have hw := ReducerEntropyMassVisit.result_fits r init (seeded_bank_width q s fit) hPrepared hReady
  have hLen : r.source.length = (ReducerEntropyQueries.cells q).length := by simp [r, queryLayout, layout]
  rw [hLen] at ht hw
  exact ⟨Routine.followedByInTime _ _ (seedInTime solver q s fit) ht, ⟨hw⟩⟩

/-- Read the exact accumulator after a seeded visit. The interpreted contribution
is the same outward-rounded finite entropy term used in the paper estimator. -/
theorem source_value (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (q : Query I.k I.l) (i : Fin 3) (upper : Bool) (s : RegisterState (Register I.k I.l))
    (hk : 0 < I.k) (hl : 0 < I.l) (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (loaded : SourceWords I s) (fresh : ∀ f : RoundField, s.bank (localAt q (.inr (.inl f))) = 0) :
    (sourceResult I q i upper s).bank (sum i) =
      s.bank (sum i) + ReducerEntropyQueries.contribution I.p (truncationBits I) upper q := by
  let r := queryLayout q i upper
  let init := seeded q s
  let H := I.cutSetWordHeight
  let bits := truncationBits I
  have h0 : init.bank (r.weight .zero) = 0 := (seeded_constant q s 0).trans loaded.zeroWord
  have ws : ReducerEntropyMassVisit.Wiring r upper := layout_wiring q i upper _
  have ss : ReducerEntropyMassVisit.Settings r init H bits :=
    seeded_settings q i upper s _ H bits loaded.zeroWord loaded.oneWord loaded.twoWord loaded.termsWord loaded.heightWord fresh
  have hm := source_mass I q i upper s loaded
  have hBounds := normalized_source_bounds I q hk hl hP0 hP1
  have hWidth : BernsteinRatHeight (ReducerEntropyMassVisit.mass r init) H := by rw [hm]; exact hBounds.1
  have hOne : ReducerEntropyMassVisit.mass r init ≤ 1 := by rw [hm]; exact hBounds.2.2
  have hReady := ReducerEntropyMassVisit.prepared_ready r init ws ss (source_separate q i upper)
    (scale_separate q i upper) h0 hWidth
  have hOut : r.round (.inl DyadicRounding.output) = r.weight .logarithm := by
    change rounding q upper (.inl DyadicRounding.output) = _
    have hne : (Sum.inl DyadicRounding.output : RoundField) ≠ .inl DyadicRounding.input := by decide
    exact rounding_other q upper _ hne
  have hLog : ∀ f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] : List ReducerEntropyAccumulate.Field),
      ¬ ∃ t, r.log t = r.weight f := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rintro ⟨_, ⟨⟩⟩
  have hRound : ∀ f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] : List ReducerEntropyAccumulate.Field),
      ¬ ∃ t, r.round t = r.weight f := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rintro ⟨t, he⟩ <;>
      change (if t = .inl DyadicRounding.input then logarithm q (ReducerRoundedLog.endpointField (!upper))
        else localAt q (.inr (.inl t))) = _ at he <;> split at he <;> cases he
  have h := ReducerEntropyMassVisit.result_sum solver r init bits upper (source_separate q i upper)
    (scale_separate q i upper) h0 hWidth hOne hOut hLog hRound hReady
  change (ReducerEntropyMassVisit.result r init H bits upper).bank (r.weight .sum) = _
  have hSum : init.bank (r.weight .sum) = s.bank (sum i) :=
    seeded_other q s (by intro f; rintro ⟨⟩)
  rw [h, hSum, hm]
  rfl

theorem source_other (I : RationalTwoWayInput) (q : Query I.k I.l) (i : Fin 3) (upper : Bool)
    (s : RegisterState (Register I.k I.l)) {r : Register I.k I.l}
    (hSum : r ≠ sum i) (hLocal : ∀ f, r ≠ localAt q f) :
    (sourceResult I q i upper s).bank r = s.bank r :=
  (visit_other q i upper (seeded q s) I.cutSetWordHeight (truncationBits I) hSum hLocal).trans
    (seeded_other q s (fun f => hLocal (.inr (.inl f))))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout
