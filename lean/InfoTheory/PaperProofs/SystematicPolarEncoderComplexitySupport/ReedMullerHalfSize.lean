import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerParitySymmetry
import Mathlib.Logic.Equiv.Sum

/-! The cardinality of the information set in the self-dual code. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Complementation exchanges the retained and omitted words of odd depth. -/
theorem selfDualRMInfo_card_power (q : ℕ) :
    Fintype.card (SelfDualRMInfo q) = 2 ^ (2 * q) := by
  classical
  let p : Word (2 * q + 1) → Prop := fun w => wordWeight w ≤ q
  have hsplit := Fintype.card_congr (Equiv.sumCompl p)
  have hcomp := Fintype.card_congr (complementaryRowEquiv q)
  have hwords : Fintype.card (Word (2 * q + 1)) = 2 ^ (2 * q + 1) := by simp
  simp only [Fintype.card_sum] at hsplit
  change Fintype.card (SelfDualRMInfo q) +
    Fintype.card {w : Word (2 * q + 1) // ¬wordWeight w ≤ q} = _ at hsplit
  rw [hwords, ← hcomp, pow_succ] at hsplit
  omega

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
