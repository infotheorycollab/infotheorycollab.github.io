import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropySourceFold

/-! # One entropy contribution of the unnormalized Bernstein likelihood table -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalEntropy

open ReducerEntropyLayout
open ReducerEntropyQueries (Query)
open ReducerEntropyMassVisit (RoundField)

variable {k l : ℕ}

def mass (w : Fin k → Fin l → ℚ) : Query k l → ℚ
  | .joint p => rationalJoint w p
  | .col j => rationalCol w j
  | .row i => rationalRow w i

def contribution (w : Fin k → Fin l → ℚ) (bits : ℕ) (q : Query k l) : ℚ :=
  if outward q then entropyTermUpper bits (mass w q) else entropyTermLower bits (mass w q)

structure Inputs (w : Fin k → Fin l → ℚ) (s : RegisterState (Register k l)) (H bits : ℕ) : Prop where
  table : ∀ p, s.bank (probability p) = w p.1 p.2
  zero : s.bank (constant 0) = 0
  one : s.bank (constant 1) = 1
  two : s.bank (constant 2) = 2
  scale : s.bank (constant 3) = 1
  precision : s.bank (constant 4) = (bits + 2 : ℕ)
  logWidth : s.bank (constant 5) = (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2) : ℕ)

noncomputable def result (q : Query k l) (s : RegisterState (Register k l)) (H bits : ℕ) :
    RegisterState (Register k l) :=
  ReducerEntropyMassVisit.result (queryLayout q (sumIndex q) (outward q)) (seeded q s) H bits (outward q)

private theorem seeded_mass (w : Fin k → Fin l → ℚ) (q : Query k l)
    (s : RegisterState (Register k l)) {H bits : ℕ} (load : Inputs w s H bits) :
    ReducerEntropyMassVisit.mass (queryLayout q (sumIndex q) (outward q)) (seeded q s) = mass w q := by
  have hP (p : Fin k × Fin l) : (seeded q s).bank (probability p) = w p.1 p.2 :=
    (seeded_other q s (by intro f; rintro ⟨⟩)).trans (load.table p)
  have hScale := (seeded_constant q s 3).trans load.scale
  have hMap : ((ReducerEntropyQueries.cells q).map probability).map (seeded q s).bank =
      (ReducerEntropyQueries.cells q).map (fun p => w p.1 p.2) := by
    rw [List.map_map]
    exact List.map_congr_left (fun p _ => hP p)
  simp only [ReducerEntropyMassVisit.mass, queryLayout, layout, hMap, hScale, div_one]
  cases q <;> simp [ReducerEntropyQueries.cells, mass, rationalJoint, rationalRow, rationalCol, List.map_ofFn,
    Function.comp_def, List.sum_ofFn]

theorem result_other (q : Query k l) (s : RegisterState (Register k l)) (H bits : ℕ)
    {r : Register k l} (hSum : r ≠ sum (sumIndex q)) (hLocal : ∀ f, r ≠ localAt q f) :
    (result q s H bits).bank r = s.bank r :=
  (visit_other q (sumIndex q) (outward q) (seeded q s) H bits hSum hLocal).trans
    (seeded_other q s (fun f => hLocal (.inr (.inl f))))

theorem result_inputs (q : Query k l) (s : RegisterState (Register k l)) (w : Fin k → Fin l → ℚ)
    {H bits : ℕ} (load : Inputs w s H bits) : Inputs w (result q s H bits) H bits := by
  have constantValue (i : Fin 6) := result_other q s H bits (r := constant i)
    (by rintro ⟨⟩) (by intro f; rintro ⟨⟩)
  exact ⟨fun p => (result_other q s H bits (r := probability p)
      (by rintro ⟨⟩) (by intro f; rintro ⟨⟩)).trans (load.table p),
    (constantValue 0).trans load.zero, (constantValue 1).trans load.one, (constantValue 2).trans load.two,
    (constantValue 3).trans load.scale, (constantValue 4).trans load.precision,
    (constantValue 5).trans load.logWidth⟩

structure Execution (solver : KhachiyanBinarySolver) (q : Query k l) (w : Fin k → Fin l → ℚ)
    (s : RegisterState (Register k l)) (C H bits : ℕ) where
  run : (sourceRoutine solver q (sumIndex q) (outward q)).Runs
    (memory solver s) (memory solver (result q s H bits)) (sourceTime solver q C H bits)
  fits : BankFits (sourceWidth q C H bits) (result q s H bits)
  value : (result q s H bits).bank (sum (sumIndex q)) = s.bank (sum (sumIndex q)) + contribution w bits q

/-- The cut-set machine is used with unit divisor, so no normalization of the
terminal likelihood weights occurs. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (q : Query k l)
    (w : Fin k → Fin l → ℚ) (s : RegisterState (Register k l)) {C H bits : ℕ}
    (load : Inputs w s H bits) (fit : BankFits C s) (hTerms : bits + 2 ≤ H)
    (height : BernsteinRatHeight (mass w q) H) (hNonneg : 0 ≤ mass w q) (hOne : mass w q ≤ 1)
    (fresh : ∀ f : RoundField, s.bank (localAt q (.inr (.inl f))) = 0) :
    Execution solver q w s C H bits := by
  let i := sumIndex q
  let upper := outward q
  let r := queryLayout q i upper
  let init := seeded q s
  have ht : 1 ≤ H := by omega
  have h0 : init.bank (r.weight .zero) = 0 := (seeded_constant q s 0).trans load.zero
  have wiring : ReducerEntropyMassVisit.Wiring r upper := layout_wiring q i upper _
  have setup : ReducerEntropyMassVisit.Settings r init H bits :=
    seeded_settings q i upper s _ H bits load.zero load.one load.two load.precision load.logWidth fresh
  have hSource := source_separate q i upper
  have hDivisor := scale_separate q i upper
  have hm : ReducerEntropyMassVisit.mass r init = mass w q := seeded_mass w q s load
  have hHeight : BernsteinRatHeight (ReducerEntropyMassVisit.mass r init) H := hm.symm ▸ height
  have hPos : 0 ≤ ReducerEntropyMassVisit.mass r init := hm.symm ▸ hNonneg
  have hReady := ReducerEntropyMassVisit.prepared_ready r init wiring setup hSource hDivisor h0 hHeight
  have hPrep : BernsteinRatHeight ((ReducerEntropyMassVisit.prepared r init).bank (r.weight .mass)) H :=
    (ReducerEntropyMassVisit.prepared_mass r init hSource hDivisor h0 wiring.weightMass).symm ▸ hHeight
  have seededFits := seeded_bank_width q s fit
  have run := ReducerEntropyMassVisit.inTimeWithBounds solver r init ht hTerms seededFits wiring setup h0 hSource
    hDivisor hHeight hPos
  have finalFit := ReducerEntropyMassVisit.result_fits r init seededFits hPrep hReady
  have hLen : r.source.length = (ReducerEntropyQueries.cells q).length := by simp [r, queryLayout, layout]
  rw [hLen] at run finalFit
  refine ⟨Routine.followedByInTime _ _ (seedInTime solver q s fit) run, finalFit, ?_⟩
  have hUpper : ReducerEntropyMassVisit.mass r init ≤ 1 := hm.symm ▸ hOne
  have hOut : r.round (.inl DyadicRounding.output) = r.weight .logarithm := by
    change rounding q upper (.inl DyadicRounding.output) = _
    exact rounding_other q upper _ (by decide)
  have hLog : ∀ f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] :
      List ReducerEntropyAccumulate.Field), ¬ ∃ t, r.log t = r.weight f := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rintro ⟨_, ⟨⟩⟩
  have hRound : ∀ f ∈ ([ReducerEntropyAccumulate.Field.mass, .zero, .sum] :
      List ReducerEntropyAccumulate.Field), ¬ ∃ t, r.round t = r.weight f := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rintro ⟨t, he⟩ <;>
      change (if t = .inl DyadicRounding.input then logarithm q (ReducerRoundedLog.endpointField (!upper))
        else localAt q (.inr (.inl t))) = _ at he <;> split at he <;> cases he
  have h := ReducerEntropyMassVisit.result_sum solver r init bits upper hSource
    hDivisor h0 hHeight hUpper hOut hLog hRound hReady
  have hSum : init.bank (r.weight .sum) = s.bank (sum i) :=
    seeded_other q s (by intro f; rintro ⟨⟩)
  change (ReducerEntropyMassVisit.result r init H bits upper).bank (r.weight .sum) = _
  rw [h, hSum, hm]
  rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalEntropy
