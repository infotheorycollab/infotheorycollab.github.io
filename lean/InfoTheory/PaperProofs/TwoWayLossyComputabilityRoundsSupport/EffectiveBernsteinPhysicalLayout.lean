import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinHeaderToSolver

/-! # The finite shared bank for the Bernstein header, terminal preparation, and LP client -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Persistent persistent)
open BernsteinFieldBank.Prefix
open BernsteinMeshRegisters (Cell)

/-- The matrix read/write bank is shared. Mesh, terminal precision and height
arithmetic use separate finite extensions of it. -/
abbrev PhysicalBank (k l : ℕ) := Bank k l ⊕ (Cell ⊕ (BernsteinTerminalSetup.Extra ⊕ Fin 6))

private def curvatureWorkspaceDecidableEq (d b : ℕ) : DecidableEq (BernsteinCurvatureBank.Workspace d b) := by
  letI : DecidableEq Unit := fun x y => isTrue (Subsingleton.elim x y)
  letI : DecidableEq (Fin b × Fin b × Fin d) := inferInstance
  letI : DecidableEq (Fin b ⊕ (Fin b × Fin b × Fin d)) := instDecidableEqSum
  letI : DecidableEq ((Fin b ⊕ (Fin b × Fin b × Fin d)) ⊕ Unit) := instDecidableEqSum
  letI : DecidableEq BernsteinStencilWeight.Register := inferInstance
  exact @instDecidableEqSum (Fin d ⊕ Fin b) _ inferInstance instDecidableEqSum

instance physicalBankDecidableEq (k l : ℕ) : DecidableEq (PhysicalBank k l) := by
  letI : DecidableEq (BernsteinTerminal.Register k l) := inferInstance
  letI : DecidableEq (BernsteinTerminal.MajorantExtra k l) := instDecidableEqSum
  letI := curvatureWorkspaceDecidableEq (BernsteinFieldBank.dimension k l) (k - 1)
  letI := curvatureWorkspaceDecidableEq (BernsteinFieldBank.dimension k l) (l - 1)
  letI : DecidableEq (BernsteinCurvatureBank.Scratch k l) := instDecidableEqSum
  letI : DecidableEq (Extra k l) := instDecidableEqSum
  letI : DecidableEq (Bank k l) := instDecidableEqSum
  exact instDecidableEqSum

def physicalFields (k l : ℕ) : Bank k l ↪ PhysicalBank k l := Function.Embedding.inl

def physicalPrefix (k l : ℕ) : Layout k l (PhysicalBank k l) where
  core := core (physicalFields k l)
  meshScratch := Function.Embedding.inl.trans Function.Embedding.inr
  separate := fun _ _ => Sum.inr_ne_inl

private def terminalExtra (k l : ℕ) : BernsteinTerminalSetup.Extra ↪ PhysicalBank k l :=
  Function.Embedding.inl.trans (Function.Embedding.inr.trans Function.Embedding.inr)

def physicalTerminal (k l : ℕ) : BernsteinTerminalSetup.Bank k l ↪ PhysicalBank k l where
  toFun := Sum.elim (majorant (physicalFields k l)) (terminalExtra k l)
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl ((majorant (physicalFields k l)).injective h)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr ((terminalExtra k l).injective h)

def physicalLink (k l : ℕ) : TerminalLink (physicalFields k l) where
  terminal := physicalTerminal k l
  majorant_eq := by ext a; rfl
  extra_outside := fun _ ⟨_, eq⟩ => Sum.inl_ne_inr eq

private def heightTemp (k l : ℕ) (i : Fin 6) : PhysicalBank k l := .inr (.inr (.inr i))

private def heightSlot (k l : ℕ) : BernsteinAffineHeight.Field → PhysicalBank k l
  | .left => BernsteinTerminalSetup.sourceHeight (physicalTerminal k l)
  | .one => persistent (core (physicalFields k l)) .one
  | .right => heightTemp k l 0
  | .leftScale => heightTemp k l 1
  | .rightScale => heightTemp k l 2
  | .offset => heightTemp k l 3
  | .work => heightTemp k l 4
  | .output => heightTemp k l 5

private def heightAddress (k l : ℕ) : BernsteinAffineHeight.Field ↪ PhysicalBank k l :=
  ⟨heightSlot k l, by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h⟩

private def meshSlot (k l : ℕ) (i : Fin 3) : PhysicalBank k l :=
  persistent (core (physicalFields k l)) (![Persistent.degree, .grid, .directions] i)

private def meshAddress (k l : ℕ) : Fin 3 ↪ PhysicalBank k l :=
  ⟨meshSlot k l, by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | cases h⟩

def physicalHeight (k l : ℕ) : HeightLayout (PhysicalBank k l) where
  arithmetic := heightAddress k l
  mesh := meshAddress k l
  cap_outside_mesh := by
    rintro ⟨i, eq⟩
    fin_cases i <;> cases eq

private theorem heightWrites_shape (k l : ℕ) {r : PhysicalBank k l}
    (written : r ∈ fieldHeightWrites (physicalHeight k l)) : ∃ i : Fin 6, r = heightTemp k l i := by
  simp only [fieldHeightWrites, physicalHeight, BernsteinAffineHeight.destinations, BernsteinAffineHeight.literalDestinations,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at written
  rcases written with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem heightWrites_outside_terminal (k l : ℕ) {r : PhysicalBank k l}
    (written : r ∈ fieldHeightWrites (physicalHeight k l)) : r ∉ Set.range (physicalTerminal k l) := by
  obtain ⟨i, rfl⟩ := heightWrites_shape k l written
  rintro ⟨a | a, eq⟩ <;> cases eq

private theorem terminal_protected_range (k l : ℕ) {r : PhysicalBank k l}
    (hProtected : BernsteinTerminalSetup.Protected (physicalTerminal k l) r) : r ∈ Set.range (physicalTerminal k l) := by
  cases hProtected with
  | core f _ => exact ⟨.inl (.inl (.persistent f)), rfl⟩
  | sourceHeight => exact ⟨.inr (.inr .source), rfl⟩
  | probability z => exact ⟨.inl (BernsteinTerminal.sourceSlot z), rfl⟩
  | left i j => exact ⟨.inl (BernsteinTerminal.terminalSlot (BernsteinTerminal.distortionLeft (i, j))), rfl⟩
  | right i j => exact ⟨.inl (BernsteinTerminal.terminalSlot (BernsteinTerminal.distortionRight (i, j))), rfl⟩
  | massHeight => exact ⟨BernsteinTerminalSetup.precisionAddress .massHeight, rfl⟩
  | entropy j => exact ⟨.inl (BernsteinTerminal.terminalSlot (.inl (ReducerEntropyLayout.constant j))), rfl⟩

private theorem terminal_protected_outside_setup (k l : ℕ) {r : PhysicalBank k l}
    (hProtected : BernsteinTerminalSetup.Protected (physicalTerminal k l) r) :
    r ∉ BernsteinFieldBank.setupWrites (core (physicalFields k l)) := by
  classical
  cases hProtected with
  | core f h =>
    apply BernsteinFieldBank.persistent_outside_setup
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  | _ =>
    apply BernsteinFieldBank.outside_core_outside_setup
    rintro ⟨f, eq⟩
    cases eq

def physicalMatrixSetup (k l : ℕ) : MatrixSetup (physicalFields k l) where
  link := physicalLink k l
  workspace :=
    { core := core (physicalFields k l)
      height := physicalHeight k l
      heightWrites_outside_core := by
        intro r h
        obtain ⟨i, rfl⟩ := heightWrites_shape k l h
        rintro ⟨f, eq⟩
        cases eq }
  core_eq := rfl
  one := rfl
  degree := rfl
  grid := rfl
  directions := rfl
  width_kept := by
    exact BernsteinTerminalSetup.sourceHeight_outside_writes (physicalTerminal k l)
  terminal_kept := fun _ h =>
    ⟨fun written => heightWrites_outside_terminal k l written (terminal_protected_range k l h),
      terminal_protected_outside_setup k l h⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
