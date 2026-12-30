import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinLPDimensions
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFieldProducer
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamAssembly

/-! # From preloaded Bernstein mesh dimensions to the exact solver header -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinLPDimensions

open LPFieldProducer

/-- Compute both dimensions and write their self-delimiting natural headers in solver order. -/
def headersRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (StreamAlphabet solver Register) :=
  (withStream solver (routine solver (code k l))).followedBy
    ((headerAt solver .variables).followedBy (headerAt solver .constraints))

/-- The timed stream prefix is exactly the prefix used by `EncodedRationalLP.encode`. -/
def headersInTime (solver : KhachiyanBinarySolver) (k l n N J : ℕ) (lp : EncodedRationalLP)
    (initial : RegisterState Register) {B : ℕ}
    (hn : initial.bank .degree = (n : ℚ)) (hN : initial.bank .grid = (N : ℚ))
    (hJ : initial.bank .directions = (J : ℚ)) (hOne : initial.bank .one = 1)
    (hTwo : initial.bank .two = 2) (hFits : BankFits B initial)
    (hVar : lp.numVariables = (n + 1) ^ ((k - 1) + (l - 1)))
    (hRows : lp.numConstraints = paddedBernsteinRowCount k l n N J) :
    (headersRoutine solver k l).Runs (store solver initial [])
      (store solver (sequenceResult (code k l) initial) (LPStreamAppend.headerBuffer lp))
      ((code k l).length * stepBudget solver (listHeight (code k l).length B) + 1 +
        ((2 * (encodeSizedNat lp.numVariables).length + 10) + (2 * (encodeSizedNat lp.numConstraints).length + 10))) := by
  let ready := sequenceResult (code k l) initial
  have hCounts := counts_exact k l n N J initial hn hN hJ hOne hTwo
  have hVariables : ready.bank .variables = (lp.numVariables : ℚ) := by rw [hVar]; exact hCounts.1
  have hConstraints : ready.bank .constraints = (lp.numConstraints : ℚ) := by rw [hRows]; exact hCounts.2
  have hCompute := withStreamInTime solver (routine solver (code k l)) initial ready [] (countsInTime solver k l initial hFits)
  have hFirst := headerAtInTime solver .variables ready lp.numVariables [] hVariables
  simp only [List.append_nil] at hFirst
  have hSecond := headerAtInTime solver .constraints ready lp.numConstraints
    (encodeSizedNat lp.numVariables).reverse hConstraints
  exact Routine.followedByInTime _ _ hCompute (Routine.followedByInTime _ _ hFirst hSecond)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinLPDimensions
