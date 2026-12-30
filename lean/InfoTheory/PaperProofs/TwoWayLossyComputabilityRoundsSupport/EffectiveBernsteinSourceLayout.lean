import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPhysicalLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceCanonicalSlots

/-! # Load rational source payloads directly into the shared Bernstein bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Persistent persistent)
open BernsteinTerminal (MajorantBank sourceSlot terminalSlot distortionLeft distortionRight)
open SourceRationalTemplate (RationalField payloadCount)

private abbrev SourceSlot (k l : ℕ) := ((Fin (k * l) ⊕ Fin (k * k)) ⊕ Fin (l * l)) ⊕ Fin 3

private def sourceIndex (k l : ℕ) : SourceSlot k l ≃ RationalField k l :=
  ((Equiv.sumCongr (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)) (Equiv.refl _)).trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).trans finSumFinEquiv

private def scalarSlot (i : Fin 3) : Persistent := ![.penalty₁, .penalty₂, .tolerance] i

private theorem scalarSlot_injective : Function.Injective scalarSlot := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

private def sourceDestination (k l : ℕ) : SourceSlot k l → MajorantBank k l
  | .inl (.inl (.inl u)) => sourceSlot (finProdFinEquiv.symm u)
  | .inl (.inl (.inr u)) => terminalSlot (distortionLeft (finProdFinEquiv.symm u))
  | .inl (.inr u) => terminalSlot (distortionRight (finProdFinEquiv.symm u))
  | .inr u => .inl (.persistent (scalarSlot u))

private theorem sourceDestination_injective (k l : ℕ) : Function.Injective (sourceDestination k l) := by
  rintro (((a | a) | a) | a) (((b | b) | b) | b) h <;>
    simp_all [sourceDestination, sourceSlot, terminalSlot, distortionLeft, distortionRight, scalarSlot_injective.eq_iff]
  · exact (finProdFinEquiv (m := k) (n := l)).symm.injective (Prod.ext h.1 h.2)
  · exact (finProdFinEquiv (m := k) (n := k)).symm.injective (Prod.ext h.1 h.2)
  · exact (finProdFinEquiv (m := l) (n := l)).symm.injective (Prod.ext h.1 h.2)

/-- The canonical source loader targets a probability, distortion, or penalty
word on the exact same bank read by the LP field routine. -/
def sourceAddress (k l : ℕ) : RationalField k l ↪ PhysicalBank k l :=
  (sourceIndex k l).symm.toEmbedding.trans
    ((⟨sourceDestination k l, sourceDestination_injective k l⟩ : SourceSlot k l ↪ MajorantBank k l).trans
      (majorant (physicalFields k l)))

private theorem sourceAddress_at (k l : ℕ) (slot : SourceSlot k l) :
    sourceAddress k l (sourceIndex k l slot) = majorant (physicalFields k l) (sourceDestination k l slot) := by
  simp [sourceAddress]

private theorem probability_index {k l : ℕ} (i : Fin (k * l)) :
    sourceIndex k l (.inl (.inl (.inl i))) = SourceCanonicalFields.probability i :=
  Fin.ext rfl

private theorem left_index {k l : ℕ} (i : Fin (k * k)) :
    sourceIndex k l (.inl (.inl (.inr i))) = SourceSlopeLP.firstDistortion (l := l) i :=
  Fin.ext rfl

private theorem right_index {k l : ℕ} (i : Fin (l * l)) :
    sourceIndex k l (.inl (.inr i)) = SourceSlopeLP.secondDistortion (k := k) i :=
  Fin.ext rfl

private theorem scalar_index (k l : ℕ) (i : Fin 3) :
    sourceIndex k l (.inr i) = SourceCanonicalFields.scalar i :=
  Fin.ext rfl

@[simp] theorem sourceAddress_probability {k l : ℕ} (i : Fin (k * l)) :
    sourceAddress k l (SourceCanonicalFields.probability i) =
      BernsteinTerminalSetup.majorant (physicalTerminal k l) (sourceSlot (finProdFinEquiv.symm i)) := by
  rw [← probability_index, sourceAddress_at]
  rfl

@[simp] theorem sourceAddress_left {k l : ℕ} (i : Fin (k * k)) :
    sourceAddress k l (SourceSlopeLP.firstDistortion i) =
      BernsteinTerminalSetup.majorant (physicalTerminal k l) (terminalSlot (distortionLeft (finProdFinEquiv.symm i))) := by
  rw [← left_index, sourceAddress_at]
  rfl

@[simp] theorem sourceAddress_right {k l : ℕ} (i : Fin (l * l)) :
    sourceAddress k l (SourceSlopeLP.secondDistortion i) =
      BernsteinTerminalSetup.majorant (physicalTerminal k l) (terminalSlot (distortionRight (finProdFinEquiv.symm i))) := by
  rw [← right_index, sourceAddress_at]
  rfl

@[simp] theorem sourceAddress_scalar (k l : ℕ) (i : Fin 3) :
    sourceAddress k l (SourceCanonicalFields.scalar i) = persistent (core (physicalFields k l)) (scalarSlot i) := by
  rw [← scalar_index, sourceAddress_at]
  rfl

theorem constant_outside_sourceAddress (k l : ℕ) (key : Persistent)
    (outside : key ∉ [.penalty₁, .penalty₂, .tolerance]) (i : RationalField k l) :
    sourceAddress k l i ≠ persistent (core (physicalFields k l)) key := by
  obtain ⟨address, rfl⟩ := (sourceIndex k l).surjective i
  intro h
  have eq : sourceDestination k l address = .inl (.persistent key) := by
    rw [sourceAddress_at] at h
    exact (majorant (physicalFields k l)).injective h
  rcases address with (((i | i) | i) | i)
  · cases eq
  · cases eq
  · cases eq
  · have label : scalarSlot i = key := BernsteinFieldBank.Register.persistent.inj (Sum.inl.inj eq)
    apply outside
    rw [← label]
    fin_cases i <;> decide

theorem slope_outside_sourceAddress (k l : ℕ) (i : RationalField k l) :
    sourceAddress k l i ≠ persistent (core (physicalFields k l)) .slope :=
  constant_outside_sourceAddress k l .slope (by decide) i

theorem sourceAddress_terminal_input (k l : ℕ) (i : RationalField k l) :
    BernsteinTerminalSetup.Protected (physicalTerminal k l) (sourceAddress k l i) := by
  obtain ⟨slot, rfl⟩ := (sourceIndex k l).surjective i
  rcases slot with (((i | i) | i) | i)
  · rw [probability_index, sourceAddress_probability]
    exact .probability _
  · rw [left_index, sourceAddress_left]
    exact .left _ _
  · rw [right_index, sourceAddress_right]
    exact .right _ _
  · rw [scalar_index, sourceAddress_scalar]
    fin_cases i <;> exact .core _ (by decide)

theorem sourceAddress_neq_length (k l : ℕ) (i : RationalField k l) :
    sourceAddress k l i ≠ BernsteinTerminalSetup.sourceHeight (physicalTerminal k l) := by
  intro eq
  change Sum.inl _ = Sum.inr _ at eq
  cases eq

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
