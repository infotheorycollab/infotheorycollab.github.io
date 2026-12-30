import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RepetitionLaw

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

abbrev blockSlot {N k : ℕ} (t : Fin N) (i : Fin k) : Fin (N * k) :=
  finProdFinEquiv (t, i)

abbrev slotBlock {N k : ℕ} (i : Fin (N * k)) : Fin N :=
  (finProdFinEquiv.symm i : Fin N × Fin k).1

abbrev slotCopy {N k : ℕ} (i : Fin (N * k)) : Fin k :=
  (finProdFinEquiv.symm i : Fin N × Fin k).2

@[simp] theorem blockSlot_index {N k : ℕ} (i : Fin (N * k)) :
    blockSlot (slotBlock (N := N) (k := k) i) (slotCopy i) = i :=
  finProdFinEquiv.apply_symm_apply i

@[simp] theorem slotBlock_blockSlot {N k : ℕ} (t : Fin N) (i : Fin k) :
    slotBlock (blockSlot t i) = t :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (t, i))

theorem blockSlot_before {N k : ℕ} (i : Fin (N * k)) (t : Fin N) (l : Fin k)
    (hlt : t < slotBlock i) : blockSlot t l < i := by
  rw [← blockSlot_index i]
  change l.val + k * t.val < (slotCopy i).val + k * (slotBlock i).val
  calc
    l.val + k * t.val < k * (t.val + 1) := by
      rw [Nat.mul_succ]
      omega
    _ ≤ k * (slotBlock i).val := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
    _ ≤ (slotCopy i).val + k * (slotBlock i).val := by omega

/-- Recover a bit from any received copy. On real repetition histories all
received copies agree. -/
noncomputable def readCopies {k : ℕ} (discard : Bool) (copies : Fin k → Option Bool) : Option Bool := by
  classical
  exact if discard then none
    else if ∃ l, copies l = some true then some true
    else if ∃ l, copies l = some false then some false
    else none

@[simp] theorem readCopies_none {k : ℕ} (d : Bool) :
    readCopies (k := k) d (fun _ => none) = none := by
  cases d <;> simp [readCopies]

theorem readCopies_repeated {k : ℕ} (d bit : Bool) (e : Fin k → Bool) :
    readCopies d (fun l => if e l then none else some bit) =
      if allErased e || d then none else some bit := by
  classical
  by_cases h : ∀ l, e l = true
  · simp [allErased, h, readCopies_none]
  · have ha : ∃ l, e l = false := by
      push_neg at h
      obtain ⟨l, hl⟩ := h
      exact ⟨l, Bool.eq_false_iff.mpr hl⟩
    cases d <;> cases bit <;> simp [readCopies, allErased, h, ha]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
