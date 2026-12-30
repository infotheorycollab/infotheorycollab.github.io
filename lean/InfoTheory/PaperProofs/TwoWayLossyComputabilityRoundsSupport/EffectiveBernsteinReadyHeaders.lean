import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPhysicalLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldLiterals

/-! # Preserve the loaded source words while emitting the physical LP headers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Persistent persistent)
open BernsteinFieldBank.Prefix
open BernsteinTerminal (sourceSlot terminalSlot distortionLeft distortionRight)
open LPFieldProducer

variable {k l B : ℕ}

/-- These are exactly the source words needed by the common matrix producer
before the mesh and header arithmetic has run. -/
structure LoadedSource (s : RegisterState (PhysicalBank k l)) (p : Fin k × Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ) (B : ℕ) : Prop where
  penalty₁ : s.bank (persistent (core (physicalFields k l)) .penalty₁) = penalty.1
  penalty₂ : s.bank (persistent (core (physicalFields k l)) .penalty₂) = penalty.2
  measured : s.bank (BernsteinTerminalSetup.sourceHeight (physicalTerminal k l)) = (B : ℚ)
  probabilities : ∀ z, s.bank (BernsteinTerminalSetup.majorant (physicalTerminal k l) (sourceSlot z)) = p z
  left : ∀ i j, s.bank (BernsteinTerminalSetup.majorant (physicalTerminal k l) (terminalSlot (distortionLeft (i, j)))) = dx i j
  right : ∀ i j, s.bank (BernsteinTerminalSetup.majorant (physicalTerminal k l) (terminalSlot (distortionRight (i, j)))) = dy i j

noncomputable def readyHeaderRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) :
    Routine (StreamAlphabet solver (PhysicalBank k l)) :=
  (withStream solver (fieldLiteralsRoutine solver (physicalFields k l))).followedBy
    (streamRoutine solver (physicalPrefix k l))

noncomputable def readyHeaderState (s : RegisterState (PhysicalBank k l)) (A M ε : ℚ) : RegisterState (PhysicalBank k l) :=
  bank (physicalPrefix k l) (fieldLiterals (physicalFields k l) s) A M ε

private theorem readyHeader_external (s : RegisterState (PhysicalBank k l)) (A M ε : ℚ)
    {f : PhysicalBank k l} (outside : f ∉ Set.range (core (physicalFields k l)))
    (outsideMesh : f ∉ Set.range (physicalPrefix k l).meshScratch) :
    (readyHeaderState s A M ε).bank f = s.bank f := by
  have lit := fieldLiterals_preserves (physicalFields k l) s (r := f) (by
    rintro hit
    obtain ⟨g, _, eq⟩ := List.mem_map.mp hit
    exact outside ⟨g, eq⟩)
  exact (bank_preserves_external (physicalPrefix k l) _ A M ε outside outsideMesh).trans lit

private theorem readyHeader_penalty (s : RegisterState (PhysicalBank k l)) (A M ε : ℚ) {p : Persistent}
    (h : p = .penalty₁ ∨ p = .penalty₂) :
    (readyHeaderState s A M ε).bank (persistent (core (physicalFields k l)) p) =
      s.bank (persistent (core (physicalFields k l)) p) := by
  let e := physicalFields k l
  let L := physicalPrefix k l
  have lit := fieldLiterals_preserves e s (r := persistent (core e) p) (by
    rintro hit
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp hit
    have a : g = .persistent p := (core e).injective eq
    subst g
    rcases h with rfl | rfl <;> simp [literalKeys] at hg)
  refine (bank_preserves L _ A M ε ?_ ?_ ?_).trans lit
  · exact mesh_ne_core L (by rcases h with rfl | rfl <;> simp)
  · change persistent L.core p ∉ constantsWrites L
    intro written
    simp only [constantsWrites, List.mem_cons, List.not_mem_nil, or_false] at written
    rcases written with eq | eq | eq | eq <;>
      have bad := L.core.injective eq <;>
      rcases h with rfl | rfl <;> cases bad
  · rintro ⟨v, eq⟩
    have bad := L.core.injective eq
    rcases h with rfl | rfl <;> cases v <;> cases bad

/-- The exact parsed numerical inputs and an empty stream suffice to form the
computed mesh and the reversed solver header without changing source words. -/
noncomputable def readyHeaderInTime (solver : KhachiyanBinarySolver)
    (s : RegisterState (PhysicalBank k l)) {A M ε : ℚ} {p : Fin k × Fin l → ℚ}
    {dx : Fin k → Fin k → ℚ} {dy : Fin l → Fin l → ℚ} {penalty : ℚ × ℚ}
    (inputs : Inputs (physicalPrefix k l) (fieldLiterals (physicalFields k l) s) A M ε)
    (source : LoadedSource s p dx dy penalty B) (fit : BankFits B s) (hLit : fieldLiteralWidth k l ≤ B)
    (lp : EncodedRationalLP) (spec : HeaderSpec k l A M ε lp) :
    let r := straightLineBernsteinMeshes k l A M ε
    let S := r.n + r.N + r.J
    let t := readyHeaderState s A M ε
    (readyHeaderRoutine solver k l).Runs (store solver s []) (store solver t (LPStreamAppend.headerBuffer lp))
      (fieldLiteralsTime k l B + streamBudget solver k l B S) ×
    PLift (HeaderWords (physicalFields k l) t r.n r.N r.J M ∧
      BernsteinTerminalSetup.SourceWords (physicalTerminal k l) t p dx dy penalty ε r.N B ∧
      BankFits (height k l B S) t) := by
  intro r S t
  let e := physicalFields k l
  let L := physicalPrefix k l
  let lit := fieldLiterals e s
  have litFit := fieldLiterals_fits e s fit le_rfl hLit
  have cap : Caps k l A M ε S := caps_mesh_sum _ _ _ _ _
  have hh := streamInTime solver L lit lp [] inputs litFit cap spec
  have run := Routine.followedByInTime _ _ (withStreamInTime solver _ s lit [] (fieldLiteralsInTime solver e s fit)) hh
  refine ⟨?_, ⟨headerWords_after_prefix e L rfl s A M ε, ?_, bank_fits L lit inputs litFit cap⟩⟩
  · change ((withStream solver (fieldLiteralsRoutine solver e)).followedBy (streamRoutine solver L)).Runs
      (store solver s []) (store solver (bank L lit A M ε) (LPStreamAppend.headerBuffer lp))
      (fieldLiteralsTime k l B + streamBudget solver k l B S)
    simpa only [List.append_nil] using run
  have constants := bank_literals L lit A M ε
  have scalars := bank_scalars L lit A M ε
  have radices := bank_radices L lit A M ε
  refine ⟨constants.1, constants.2.1, constants.2.2.1, constants.2.2.2.1, constants.2.2.2.2,
    scalars.2.2.1, radices.grid, (readyHeader_penalty s A M ε (Or.inl rfl)).trans source.penalty₁,
    (readyHeader_penalty s A M ε (Or.inr rfl)).trans source.penalty₂, ?_, ?_, ?_, ?_⟩
  · exact (readyHeader_external s A M ε (by rintro ⟨f, eq⟩; cases eq)
      (by rintro ⟨f, eq⟩; cases eq)).trans source.measured
  · intro z
    exact (readyHeader_external s A M ε (by rintro ⟨f, eq⟩; cases eq)
      (by rintro ⟨f, eq⟩; cases eq)).trans (source.probabilities z)
  · intro i j
    exact (readyHeader_external s A M ε (by rintro ⟨f, eq⟩; cases eq)
      (by rintro ⟨f, eq⟩; cases eq)).trans (source.left i j)
  · intro i j
    exact (readyHeader_external s A M ε (by rintro ⟨f, eq⟩; cases eq)
      (by rintro ⟨f, eq⟩; cases eq)).trans (source.right i j)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
