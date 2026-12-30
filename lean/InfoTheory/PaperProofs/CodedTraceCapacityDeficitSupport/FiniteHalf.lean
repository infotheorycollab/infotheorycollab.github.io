import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Inputs2
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Inputs3
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Inputs4

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- The three stated capacity bounds and the strict single-trace comparison. -/
theorem certified_capacities :
    let C := traceCapacity (1/2) (by norm_num) (by norm_num)
    C 2 ≤ 415518/1000000 ∧ C 3 ≤ 575443/1000000 ∧ C 4 ≤ 703948/1000000 ∧ C 2 < 1/2 := by
  intro C
  have h₂ := certified_half_2.1.trans certified_half_2.2.1
  exact ⟨h₂,certified_half_3.1.trans certified_half_3.2.1,
    certified_half_4.1.trans certified_half_4.2.1,h₂.trans_lt (by norm_num)⟩

def AtErasureCeiling (T m : ℕ) (E : ℝ) : Prop :=
  ∀ n : ℕ, m ≤ n → ∀ (M : Type) [Fintype M] [Nonempty M]
    (e : M ↪ (Fin n → Bool)) (D : DMC (Fin T → Trace n) M),
    1 - 1/(2:ℝ)^T ≤ log2 (Fintype.card M) / n →
    1 - decoderError (halfChannel n T) e D ≤ (2:ℝ)^((m:ℝ) - E*n)

/-- Theorem 3(c) for the decoder success probability at or above each
simultaneous-erasure threshold rate. The additive constant in the exponent
is the finite genie block length. -/
theorem certified_exponents :
    AtErasureCeiling 2 7 (493/10000) ∧ AtErasureCeiling 3 5 (377/10000) ∧
    AtErasureCeiling 4 4 (277/10000) :=
  ⟨certified_half_2.2.2.2,certified_half_3.2.2.2,certified_half_4.2.2.2⟩

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``certified_capacities,``certified_exponents] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
