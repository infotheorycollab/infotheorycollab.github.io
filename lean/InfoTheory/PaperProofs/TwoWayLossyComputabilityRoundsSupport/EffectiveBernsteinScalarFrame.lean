import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinScalarWeight

/-! # Preservation of input registers during scalar Bernstein evaluation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

namespace BernsteinInstruction

variable {R : Type} [DecidableEq R] [Fintype R]

def written : BernsteinInstruction R → Finset R
  | .arithmetic i => {i.destination}
  | .power slot | .factorial slot => {slot .counter, slot .accumulator}

theorem execute_preserves {op : BernsteinInstruction R} {s : RegisterState R} {limit : ℕ}
    (valid : ValidControl limit op s) {r : R} (hr : r ∉ written op) : (execute op s).bank r = s.bank r := by
  cases op with
  | arithmetic i => exact i.execute_other s.bank (by simpa [written] using hr)
  | power slot =>
    obtain ⟨n, _, count, acc, unit⟩ := valid
    have ⟨hc, ha⟩ : r ≠ slot .counter ∧ r ≠ slot .accumulator := by simpa [written] using hr
    rw [execute_power_bank slot s n count acc unit]
    exact ProductTrace.bank_other slot s.bank 0 _ hc ha
  | factorial slot =>
    obtain ⟨n, _, count, acc, unit⟩ := valid
    have ⟨hc, ha⟩ : r ≠ slot .counter ∧ r ≠ slot .accumulator := by simpa [written] using hr
    rw [execute_factorial_bank slot s n count acc unit]
    exact ProductTrace.bank_other slot s.bank 0 _ hc ha

theorem sequence_preserves (ops : List (BernsteinInstruction R)) (s : RegisterState R) {limit : ℕ}
    (valid : Routine.validTrace execute (ValidControl limit) ops s) (r : R)
    (unused : ∀ op ∈ ops, r ∉ written op) :
    (ops.foldl (fun state op => execute op state) s).bank r = s.bank r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    have hRest : ∀ k ∈ rest, r ∉ written k := fun k hk => unused k (List.mem_cons_of_mem _ hk)
    exact (ih (execute op s) valid.2 hRest).trans (execute_preserves valid.1 (unused op (by simp)))

end BernsteinInstruction

namespace BernsteinWeight

private theorem code_preserves_degree : ∀ op ∈ code, Register.degree ∉ BernsteinInstruction.written op := by
  have h : code.all (fun op => decide (Register.degree ∉ BernsteinInstruction.written op)) = true := by decide
  exact fun op hm => of_decide_eq_true (List.all_eq_true.mp h op hm)

private theorem code_preserves_one : ∀ op ∈ code, Register.one ∉ BernsteinInstruction.written op := by
  have h : code.all (fun op => decide (Register.one ∉ BernsteinInstruction.written op)) = true := by decide
  exact fun op hm => of_decide_eq_true (List.all_eq_true.mp h op hm)

theorem inputs_preserved (s : RegisterState Register) {limit : ℕ}
    (trace : Routine.validTrace BernsteinInstruction.execute (BernsteinInstruction.ValidControl limit) code s) :
    let finish := code.foldl (fun state op => BernsteinInstruction.execute op state) s
    finish.bank .degree = s.bank .degree ∧ finish.bank .one = s.bank .one :=
  ⟨BernsteinInstruction.sequence_preserves code s trace .degree code_preserves_degree,
   BernsteinInstruction.sequence_preserves code s trace .one code_preserves_one⟩

end BernsteinWeight

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
