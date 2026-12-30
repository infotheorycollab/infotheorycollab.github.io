import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinComputedFieldSetup
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldLiterals
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldReady

/-! # Match the physical prefix, terminal data, and workspace setup to the matrix evaluator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Register Persistent Workspace dimension persistent uniform dimensionsView)
open BernsteinFieldBank.Prefix
open BernsteinFields (readView)

variable {R : Type} {k l n N J B Q : ℕ} [DecidableEq R] [Fintype R]

/-- The header and fixed literals are independent of the dynamic workspace heights. -/
structure HeaderWords (e : Bank k l ↪ R) (s : RegisterState R) (n N J : ℕ) (M : ℚ) : Prop where
  radices : BernsteinLPDimensions.Radices (readView (dimensionsView (core e)) s) k l n N J
  columns : s.bank (persistent (core e) .columnCount) = (((n + 1) ^ dimension k l : ℕ) : ℚ)
  rows : s.bank (persistent (core e) .constraintCount) = (paddedBernsteinRowCount k l n N J : ℚ)
  zero : s.bank (persistent (core e) .zero) = 0
  three : s.bank (persistent (core e) .three) = 3
  point : ∀ i, s.bank (uniform (core e) i) = bernsteinUniformPoint k l i
  upper : s.bank (persistent (core e) .rewardUpper) = M
  denom : s.bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1)

private def literalAddress : Register k l → Prop
  | .persistent .curvatureDenominator | .uniform _ => True
  | _ => False

private theorem literal_preserves_prefix (L : Layout k l R) (s : RegisterState R) (A M ε : ℚ) {f : Register k l}
    (h : literalAddress f) : (bank L s A M ε).bank (L.core f) = s.bank (L.core f) := by
  have hit : f = .persistent .curvatureDenominator ∨ ∃ i, f = .uniform i := by
    cases f with
    | persistent p => cases p <;> simp_all [literalAddress]
    | uniform i => exact Or.inr ⟨i, rfl⟩
    | _ => exact h.elim
  rcases hit with rfl | ⟨i, rfl⟩ <;> apply bank_preserves
  all_goals first
    | exact mesh_ne_core L (by simp)
    | simp [constantsWrites, L.core.injective.eq_iff] <;> done
    | rintro ⟨r, eq⟩; have bad := L.core.injective eq; cases r <;> cases bad

/-- With the fixed literals placed on the shared core, the mesh and header program
writes all radix and count words used by the later Bernstein visit. -/
theorem headerWords_after_prefix (e : Bank k l ↪ R) (L : Layout k l R) (layout : L.core = core e)
    (s : RegisterState R) (A M ε : ℚ) :
    let seed := fieldLiterals e s
    let t := bank L seed A M ε
    let mesh := straightLineBernsteinMeshes k l A M ε
    HeaderWords e t mesh.n mesh.N mesh.J M := by
  intro seed t mesh
  have rad := bank_radices L seed A M ε
  have counts := bank_counts L seed A M ε
  have lits := bank_literals L seed A M ε
  have coeff := bank_scalars L seed A M ε
  have keeps (f : Register k l) (h : literalAddress f) : t.bank (core e f) = seed.bank (core e f) := by
    rw [← layout]
    exact literal_preserves_prefix L seed A M ε h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [layout] using rad
  · simpa only [layout] using counts.1
  · simpa only [layout] using counts.2
  · simpa only [layout] using lits.1
  · simpa only [layout] using lits.2.2.2.1
  · exact fun i => (keeps (.uniform i) trivial).trans (fieldLiterals_uniform e s i)
  · simpa only [layout] using coeff.2.1
  · exact (keeps (.persistent .curvatureDenominator) trivial).trans (fieldLiterals_denominator e s)

/-- Transport the prepared header through a stage that preserves its actual taps. -/
theorem HeaderWords.transport {e : Bank k l ↪ R} {s t : RegisterState R} {M : ℚ}
    (before : HeaderWords e s n N J M)
    (dimensions : ∀ r, t.bank (dimensionsView (core e) r) = s.bank (dimensionsView (core e) r))
    (zero : t.bank (persistent (core e) .zero) = s.bank (persistent (core e) .zero))
    (three : t.bank (persistent (core e) .three) = s.bank (persistent (core e) .three))
    (point : ∀ i, t.bank (uniform (core e) i) = s.bank (uniform (core e) i))
    (upper : t.bank (persistent (core e) .rewardUpper) = s.bank (persistent (core e) .rewardUpper))
    (denom : t.bank (persistent (core e) .curvatureDenominator) = s.bank (persistent (core e) .curvatureDenominator)) :
    HeaderWords e t n N J M := by
  have rad : BernsteinLPDimensions.Radices (readView (dimensionsView (core e)) t) k l n N J :=
    ⟨(dimensions _).trans before.radices.degree, (dimensions _).trans before.radices.grid,
      (dimensions _).trans before.radices.directions, (dimensions _).trans before.radices.one, (dimensions _).trans before.radices.two,
      (dimensions _).trans before.radices.columnBase, (dimensions _).trans before.radices.simplexBase,
      (dimensions _).trans before.radices.directionBase, (dimensions _).trans before.radices.simplexPoints,
      (dimensions _).trans before.radices.leftDirections, (dimensions _).trans before.radices.rightDirections,
      (dimensions _).trans before.radices.directionsPerPoint⟩
  exact ⟨rad, (dimensions .variables).trans before.columns, (dimensions .constraints).trans before.rows,
    zero.trans before.zero, three.trans before.three, fun i => (point i).trans (before.point i),
    upper.trans before.upper, denom.trans before.denom⟩

set_option maxHeartbeats 800000 in
/-- Install the computed common height and assemble the exact `FixedWords` used by
the flat, row, simplex, direction and column decoders. -/
theorem fixedWords_computedSetup {e : Bank k l ↪ R} {L : ComputedSetupLayout k l R} {s : RegisterState R} {M : ℚ}
    (layout : L.core = core e) (h : FieldHeightWords L.height s B n N J)
    (before : HeaderWords e s n N J M) (terminalSteps extraSteps : ℕ) :
    let steps := BernsteinFieldBank.columnEnvelopeSteps (BernsteinFieldBank.rowView (core e))
    let H := computedFieldHeight k l terminalSteps extraSteps steps B (n + N + J)
    FixedWords e (computedSetupResult L terminalSteps extraSteps steps s) n N J H := by
  intro steps H
  generalize hState : computedSetupResult L terminalSteps extraSteps steps s = t
  have one := before.radices.one
  have two := before.radices.two
  change s.bank (dimensionsView (core e) .one) = 1 at one
  change s.bank (dimensionsView (core e) .two) = 2 at two
  rw [show dimensionsView (core e) .one = persistent (core e) .one from rfl] at one
  rw [show dimensionsView (core e) .two = persistent (core e) .two from rfl] at two
  have constants : SetupConstants L s := by
    exact ⟨by simpa only [layout] using before.zero, by simpa only [layout] using one,
      by simpa only [layout] using two⟩
  have outsideHeight (f : Register k l) : core e f ∉ fieldHeightWrites L.height := fun written =>
    L.heightWrites_outside_core _ written ⟨f, by rw [layout]⟩
  have stable (p : Persistent) (hp : p ∉ [.validationZero, .validationOne, .validationTwo]) :
      t.bank (persistent (core e) p) = s.bank (persistent (core e) p) := by
    rw [← hState]
    apply computedSetup_preserves
    · exact outsideHeight (.persistent p)
    · rw [layout]
      exact BernsteinFieldBank.persistent_outside_setup (core e) hp
  have dimensionAddress (r : BernsteinLPDimensions.Register) :
      ∃ p : Persistent, dimensionsView (core e) r = persistent (core e) p ∧
        p ∉ [.validationZero, .validationOne, .validationTwo] := by
    cases r <;> exact ⟨_, rfl, by decide⟩
  have dims (r : BernsteinLPDimensions.Register) :
      t.bank (dimensionsView (core e) r) = s.bank (dimensionsView (core e) r) := by
    obtain ⟨p, atPersistent, inScope⟩ := dimensionAddress r
    rw [atPersistent]
    exact stable p inScope
  have point (i : Fin (dimension k l)) : t.bank (uniform (core e) i) = s.bank (uniform (core e) i) := by
    rw [← hState]
    apply computedSetup_preserves
    · exact outsideHeight (.uniform i)
    · rw [layout]
      exact BernsteinFieldBank.uniform_outside_setup _ i
  have after := before.transport dims (stable .zero (by decide)) (stable .three (by decide)) point
    (stable .rewardUpper (by decide)) (stable .curvatureDenominator (by decide))
  have valid : t.bank (persistent (core e) .validationZero) = 0 ∧
      t.bank (persistent (core e) .validationOne) = 1 ∧ t.bank (persistent (core e) .validationTwo) = 2 := by
    rw [← hState, ← layout]
    exact computedSetup_validation h constants terminalSteps extraSteps steps
  have work (w : Workspace) : BernsteinFieldBank.WorkspaceWords (core e) w t
      (BernsteinFieldBank.evaluateWidth (BernsteinFieldBank.widthStages steps w) H) := by
    rw [← hState, ← layout]
    exact computedSetup_workspace_words h constants terminalSteps extraSteps steps w
  refine ⟨after.zero, after.radices.one, after.radices.two, after.three, after.radices.degree, after.radices.grid,
    after.radices.directions, after.radices.columnBase, after.radices.simplexBase, after.radices.directionBase,
    after.columns, after.radices.leftDirections, after.radices.directionsPerPoint, valid.1, valid.2.1, valid.2.2, after.point,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [BernsteinFieldBank.evaluateWidth_eq] using work .flat
  · simpa only [BernsteinFieldBank.evaluateWidth_eq] using work .row
  · simpa only [BernsteinFieldBank.evaluateWidth_eq] using work .simplex
  · simpa only [BernsteinFieldBank.evaluateWidth_eq] using work .direction
  · simpa only [BernsteinFieldBank.evaluateWidth_eq, dispatchColumnWidth, steps] using work .column

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
