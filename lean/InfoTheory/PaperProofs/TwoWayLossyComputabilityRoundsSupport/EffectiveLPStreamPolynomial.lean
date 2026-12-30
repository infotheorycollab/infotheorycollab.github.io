import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamAssembly
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Polynomial bounds for counted serialization of a variable-size LP -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPStreamAppend

abbrev Poly := MvPolynomial (Fin 4) ℕ

noncomputable def entryCount (V R : Poly) : Poly := V + R * (V + 1)

theorem entryCount_eval (values : Fin 4 → ℕ) (V R : Poly) :
    MvPolynomial.eval values (entryCount V R) =
      MvPolynomial.eval values V + MvPolynomial.eval values R * (MvPolynomial.eval values V + 1) := by
  simp [entryCount]

/-- The polynomial for stream construction, using the number of columns and
rows, a maximum canonical word length, and a per-visit computation bound. -/
noncomputable def streamCost (V R W visit : Poly) : Poly :=
  let entries := entryCount V R
  entries * (visit + 2) + 2 + (4 * (2 * (V + R) + 2 + entries * W) + 2 * entries + 22)

theorem streamCost_eval (lp : EncodedRationalLP) {V R W visit : ℕ}
    (hV : lp.numVariables ≤ V) (hR : lp.numConstraints ≤ R) (hW : lp.maxBitLength ≤ W) :
    lp.entries.length * (visit + 2) + 2 + transferBudget lp ≤
      MvPolynomial.eval ![V, R, W, visit]
        (streamCost (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)) := by
  have hEntries : lp.entries.length ≤ V + R * (V + 1) := by
    rw [EncodedRationalLP.entries_length]
    gcongr
  have bound := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right (visit + 2) hEntries) 2)
    (transferBudget_le lp hV hR hW)
  simpa [streamCost, entryCount_eval] using bound

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPStreamAppend
