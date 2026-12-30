import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalEntropyFold
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBayesLossRegisters

/-! # Share likelihood inputs across both Bayes computations and the entropy traversal -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal

abbrev SideBank (a : ℕ) := (Fin a × Fin a) ⊕ (Bool ⊕ ((Fin a ⊕ Bool) ⊕ Unit))
abbrev Register (k l : ℕ) := ReducerEntropyLayout.Register k l ⊕ (SideBank k ⊕ SideBank l)

abbrev entropy {k l : ℕ} : ReducerEntropyLayout.Register k l ↪ Register k l := Function.Embedding.inl
abbrev likelihood {k l : ℕ} (p : Fin k × Fin l) : Register k l := entropy (ReducerEntropyLayout.probability p)
abbrev distortionLeft {k l : ℕ} (p : Fin k × Fin k) : Register k l := .inr (.inl (.inl p))
abbrev distortionRight {k l : ℕ} (p : Fin l × Fin l) : Register k l := .inr (.inr (.inl p))
abbrev lossLeft {k l : ℕ} : Register k l := .inr (.inl (.inr (.inr (.inr ()))))
abbrev lossRight {k l : ℕ} : Register k l := .inr (.inr (.inr (.inr (.inr ()))))

private def leftSlot {k l : ℕ} : BayesLoss.Register l k k → Register k l
  | .inl (.inl (.inl (.inl (j, i)))) => likelihood (i, j)
  | .inl (.inl (.inl (.inr p))) => distortionLeft p
  | .inl (.inl (.inr arithmetic)) => .inr (.inl (.inr (.inl arithmetic)))
  | .inl (.inr score) => .inr (.inl (.inr (.inr (.inl score))))
  | .inr () => lossLeft

private def rightSlot {k l : ℕ} : BayesLoss.Register k l l → Register k l
  | .inl (.inl (.inl (.inl p))) => likelihood p
  | .inl (.inl (.inl (.inr p))) => distortionRight p
  | .inl (.inl (.inr arithmetic)) => .inr (.inr (.inr (.inl arithmetic)))
  | .inl (.inr score) => .inr (.inr (.inr (.inr (.inl score))))
  | .inr () => lossRight

def leftView {k l : ℕ} : BayesLoss.Register l k k ↪ Register k l :=
  ⟨leftSlot, by
    rintro ((((⟨j, i⟩ | d) | a) | s) | ⟨⟩) ((((⟨q, p⟩ | e) | b) | t) | ⟨⟩) h <;>
      simp_all [leftSlot, likelihood, entropy, ReducerEntropyLayout.probability]⟩

def rightView {k l : ℕ} : BayesLoss.Register k l l ↪ Register k l :=
  ⟨rightSlot, by
    rintro ((((p | d) | a) | s) | ⟨⟩) ((((q | e) | b) | t) | ⟨⟩) h <;>
      simp_all [rightSlot, likelihood, entropy, ReducerEntropyLayout.probability]⟩

theorem left_result_slot (k l : ℕ) : (leftView (k := k) (l := l)) BayesLoss.total = lossLeft := rfl
theorem right_result_slot (k l : ℕ) : (rightView (k := k) (l := l)) BayesLoss.total = lossRight := rfl

theorem left_weight {k l : ℕ} (i : Fin k) (j : Fin l) :
    leftView (.inl (.inl (BayesScoreRegisters.mass (j, i)))) = likelihood (i, j) := rfl

theorem right_weight {k l : ℕ} (i : Fin k) (j : Fin l) :
    rightView (.inl (.inl (BayesScoreRegisters.mass (i, j)))) = likelihood (i, j) := rfl

theorem left_distortion {k l : ℕ} (p : Fin k × Fin k) :
    (leftView (l := l)) (.inl (.inl (BayesScoreRegisters.distortion p))) = distortionLeft p := rfl

theorem right_distortion {k l : ℕ} (p : Fin l × Fin l) :
    (rightView (k := k)) (.inl (.inl (BayesScoreRegisters.distortion p))) = distortionRight p := rfl

theorem left_keeps_right {k l : ℕ} (r : SideBank l) :
    (.inr (.inr r) : Register k l) ∉ Set.range leftView := by
  rintro ⟨((((⟨j, i⟩ | d) | a) | s) | ⟨⟩), h⟩ <;> cases h

theorem right_keeps_left {k l : ℕ} (r : SideBank k) :
    (.inr (.inl r) : Register k l) ∉ Set.range rightView := by
  rintro ⟨((((p | d) | a) | s) | ⟨⟩), h⟩ <;> cases h

theorem left_keeps_entropy {k l : ℕ} (j : Fin 3) :
    entropy (k := k) (l := l) (ReducerEntropyLayout.sum j) ∉ Set.range leftView := by
  rintro ⟨((((⟨u, v⟩ | d) | a) | s) | ⟨⟩), h⟩ <;> cases h

theorem right_keeps_entropy {k l : ℕ} (j : Fin 3) :
    entropy (k := k) (l := l) (ReducerEntropyLayout.sum j) ∉ Set.range rightView := by
  rintro ⟨((((p | d) | a) | s) | ⟨⟩), h⟩ <;> cases h

private def sideDecidableEq (a : ℕ) : DecidableEq (SideBank a) :=
  @instDecidableEqSum (Fin a × Fin a) (Bool ⊕ ((Fin a ⊕ Bool) ⊕ Unit))
    inferInstance (@instDecidableEqSum Bool ((Fin a ⊕ Bool) ⊕ Unit) inferInstance
      (@instDecidableEqSum (Fin a ⊕ Bool) Unit inferInstance (fun x y => isTrue (Subsingleton.elim x y))))

instance (k l : ℕ) : DecidableEq (Register k l) :=
  @instDecidableEqSum (ReducerEntropyLayout.Register k l) (SideBank k ⊕ SideBank l)
    inferInstance (@instDecidableEqSum (SideBank k) (SideBank l) (sideDecidableEq k) (sideDecidableEq l))

instance (k l : ℕ) : Fintype (Register k l) := by
  unfold Register SideBank
  infer_instance

instance (solver : KhachiyanBinarySolver) (k l : ℕ) : DecidableEq (Stack solver (Register k l)) :=
  RegisterEmbedding.stackDecidableEq solver

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal
