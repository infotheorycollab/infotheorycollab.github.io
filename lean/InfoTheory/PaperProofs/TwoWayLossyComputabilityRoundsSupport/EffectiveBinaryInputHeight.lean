import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryInput
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTM2OutputBound

/-! # The encoding length bounds all rational input heights -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private theorem flatMap_length_ge_of_mem {α β : Type} (f : α → List β) (l : List α)
    {a : α} (ha : a ∈ l) : (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_add_right _ _
    · exact (ih ha).trans (Nat.le_add_left _ _)

private abbrev tableBits {k l : ℕ} (f : Fin k × Fin l → ℚ) : List Bool :=
  (List.ofFn (f ∘ finProdFinEquiv.symm)).flatMap encodeRational

private theorem tableBits_length_ge {k l : ℕ} (f : Fin k × Fin l → ℚ) (z : Fin k × Fin l) :
    (encodeRational (f z)).length ≤ (tableBits f).length :=
  flatMap_length_ge_of_mem _ _ (List.mem_ofFn.mpr ⟨finProdFinEquiv z, by simp⟩)

theorem RationalTwoWayInput.binaryInput_heights (I : RationalTwoWayInput) :
    let B := I.binaryEncoding.length
    (∀ z, BernsteinRatHeight (I.p z) B) ∧
      (∀ x x', BernsteinRatHeight (I.d₁ x x') B) ∧
      (∀ y y', BernsteinRatHeight (I.d₂ y y') B) ∧
      BernsteinRatHeight I.D.1 B ∧ BernsteinRatHeight I.D.2 B ∧
      BernsteinRatHeight I.tolerance B := by
  let p := tableBits I.p
  let a := tableBits (fun z => I.d₁ z.1 z.2)
  let b := tableBits (fun z => I.d₂ z.1 z.2)
  let c := encodeRational I.D.1
  let d := encodeRational I.D.2
  let g := encodeRational I.tolerance
  have hg : I.binaryEncoding.length =
      (encodeSizedNat I.k).length + (encodeSizedNat I.l).length + p.length + a.length +
        b.length + c.length + d.length + g.length := by
    change (encodeSizedNat I.k ++ encodeSizedNat I.l ++ p ++ a ++ b ++ c ++ d ++ g).length = _
    simp only [List.length_append]
  refine ⟨fun z => ?_, fun x x' => ?_, fun y y' => ?_, ?_, ?_, ?_⟩
  · exact bernsteinRatHeight_of_binary_length
      ((tableBits_length_ge I.p z).trans (by change p.length ≤ _; rw [hg]; omega))
  · exact bernsteinRatHeight_of_binary_length
      ((tableBits_length_ge (fun z => I.d₁ z.1 z.2) (x, x')).trans (by change a.length ≤ _; rw [hg]; omega))
  · exact bernsteinRatHeight_of_binary_length
      ((tableBits_length_ge (fun z => I.d₂ z.1 z.2) (y, y')).trans (by change b.length ≤ _; rw [hg]; omega))
  · apply bernsteinRatHeight_of_binary_length
    change c.length ≤ _
    rw [hg]
    omega
  · apply bernsteinRatHeight_of_binary_length
    change d.length ≤ _
    rw [hg]
    omega
  · apply bernsteinRatHeight_of_binary_length
    change g.length ≤ _
    rw [hg]
    omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
