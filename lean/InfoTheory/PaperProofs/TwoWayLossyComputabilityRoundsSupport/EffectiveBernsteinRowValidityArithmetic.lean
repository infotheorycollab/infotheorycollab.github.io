import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Straight-line arithmetic for padded row validity -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowValidity

open RationalRegisters

variable {R : Type} [DecidableEq R]

theorem result_other (code : List (Instruction R)) (s : RegisterState R) (r : R)
    (h : ∀ i ∈ code, r ≠ i.destination) :
    (sequenceResult code s).bank r = s.bank r := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change (sequenceResult tail (s.next i)).bank r = s.bank r
    rw [ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    exact i.execute_other s.bank (h i (List.mem_cons_self ..))

theorem result_append (left right : List (Instruction R)) (s : RegisterState R) :
    sequenceResult (left ++ right) s = sequenceResult right (sequenceResult left s) := by
  simp only [sequenceResult, List.foldl_append]

/-- Add all raw simplex digits of one block to its designated accumulator. -/
def sumCode (total : R) (digits : List R) : List (Instruction R) :=
  digits.map fun r => ⟨.add, total, r, total⟩

theorem sumCode_other (total : R) (digits : List R) (s : RegisterState R) (r : R) (h : r ≠ total) :
    (sequenceResult (sumCode total digits) s).bank r = s.bank r := by
  apply result_other
  intro i hi
  obtain ⟨digit, _, rfl⟩ := List.mem_map.mp hi
  exact h

theorem sumCode_value (total : R) (digits : List R) (s : RegisterState R)
    (h : ∀ r ∈ digits, r ≠ total) :
    (sequenceResult (sumCode total digits) s).bank total = s.bank total + (digits.map s.bank).sum := by
  induction digits generalizing s with
  | nil => simp [sumCode, sequenceResult]
  | cons digit tail ih =>
    let instruction : Instruction R := ⟨.add, total, digit, total⟩
    let next := s.next instruction
    change (sequenceResult (sumCode total tail) next).bank total =
      s.bank total + (s.bank digit + (tail.map s.bank).sum)
    have htotal : next.bank total = s.bank total + s.bank digit := instruction.execute_destination s.bank
    have htail : tail.map next.bank = tail.map s.bank := by
      apply List.map_congr_left
      intro r hr
      exact instruction.execute_other s.bank (h r (List.mem_cons_of_mem _ hr))
    rw [ih next (fun r hr => h r (List.mem_cons_of_mem _ hr)), htotal, htail, add_assoc]

/-- A factor is zero exactly when the raw direction digit is either endpoint. -/
def endpointFactor (maxDigit digit : ℚ) : ℚ := digit * (digit - maxDigit)

/-- Multiply the endpoint factors using just two scratch registers for factor and product. -/
def productCode (maxDigit factor total : R) (digits : List R) : List (Instruction R) :=
  digits.flatMap fun r =>
    [⟨.sub, r, maxDigit, factor⟩, ⟨.mul, r, factor, factor⟩, ⟨.mul, total, factor, total⟩]

theorem productCode_other (maxDigit factor total : R) (digits : List R) (s : RegisterState R) (r : R)
    (hf : r ≠ factor) (ht : r ≠ total) :
    (sequenceResult (productCode maxDigit factor total digits) s).bank r = s.bank r := by
  apply result_other
  intro i hi
  obtain ⟨digit, _, hm⟩ := List.mem_flatMap.mp hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hf
  · exact hf
  · exact ht

theorem productCode_value (maxDigit factor total : R) (digits : List R) (s : RegisterState R)
    (hmf : maxDigit ≠ factor) (hmt : maxDigit ≠ total) (htf : total ≠ factor)
    (h : ∀ r ∈ digits, r ≠ factor ∧ r ≠ total) :
    (sequenceResult (productCode maxDigit factor total digits) s).bank total =
      s.bank total * (digits.map fun r => endpointFactor (s.bank maxDigit) (s.bank r)).prod := by
  induction digits generalizing s with
  | nil => simp [productCode, sequenceResult]
  | cons digit tail ih =>
    let difference : Instruction R := ⟨.sub, digit, maxDigit, factor⟩
    let multiply : Instruction R := ⟨.mul, digit, factor, factor⟩
    let accumulate : Instruction R := ⟨.mul, total, factor, total⟩
    let next := ((s.next difference).next multiply).next accumulate
    change (sequenceResult (productCode maxDigit factor total tail) next).bank total =
      s.bank total * (endpointFactor (s.bank maxDigit) (s.bank digit) *
        (tail.map fun r => endpointFactor (s.bank maxDigit) (s.bank r)).prod)
    have hkeep (r : R) (hf : r ≠ factor) (ht : r ≠ total) : next.bank r = s.bank r :=
      (accumulate.execute_other _ ht).trans ((multiply.execute_other _ hf).trans (difference.execute_other _ hf))
    have hdigit := (h digit (List.mem_cons_self ..)).1
    have hfactor : ((s.next difference).next multiply).bank factor = endpointFactor (s.bank maxDigit) (s.bank digit) := by
      have hdiff : (s.next difference).bank factor = s.bank digit - s.bank maxDigit :=
        difference.execute_destination s.bank
      have hdigit' : (s.next difference).bank digit = s.bank digit := difference.execute_other s.bank hdigit
      rw [show ((s.next difference).next multiply).bank factor =
        (s.next difference).bank digit * (s.next difference).bank factor from
          multiply.execute_destination ((s.next difference).bank), hdigit', hdiff]
      rfl
    have htotal : next.bank total = s.bank total * endpointFactor (s.bank maxDigit) (s.bank digit) := by
      rw [show next.bank total = ((s.next difference).next multiply).bank total *
        ((s.next difference).next multiply).bank factor from accumulate.execute_destination _, hfactor]
      have htotal' : ((s.next difference).next multiply).bank total = s.bank total :=
        (multiply.execute_other _ htf).trans (difference.execute_other _ htf)
      rw [htotal']
    have htail : (tail.map fun r => endpointFactor (next.bank maxDigit) (next.bank r)) =
        (tail.map fun r => endpointFactor (s.bank maxDigit) (s.bank r)) := by
      apply List.map_congr_left
      intro r hr
      obtain ⟨hf, ht⟩ := h r (List.mem_cons_of_mem _ hr)
      rw [hkeep maxDigit hmf hmt, hkeep r hf ht]
    rw [ih next (fun r hr => h r (List.mem_cons_of_mem _ hr)), htotal, htail, mul_assoc]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowValidity
