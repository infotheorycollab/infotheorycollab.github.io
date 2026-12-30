import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPrefixBank
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFieldProducer
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamAssembly

/-! # Physical Bernstein prefix and exact reversed solver header -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

open StateTransition Turing TimedTransducer LPFieldProducer BernsteinMeshRegisters

variable {k l : ℕ} {R : Type} [DecidableEq R] [Fintype R]

/-- The interface needs only the target header counts, so it is independent of
the coefficient evaluator and can also prefix an existing framed stream. -/
structure HeaderSpec (k l : ℕ) (A M ε : ℚ) (lp : EncodedRationalLP) : Prop where
  variables_eq : let mesh := straightLineBernsteinMeshes k l A M ε
    lp.numVariables = (mesh.n + 1) ^ dimension k l
  constraints_eq : let mesh := straightLineBernsteinMeshes k l A M ε
    lp.numConstraints = paddedBernsteinRowCount k l mesh.n mesh.N mesh.J

def streamRoutine (solver : KhachiyanBinarySolver) (L : Layout k l R) :
    Routine (StreamAlphabet solver R) :=
  (withStream solver (routine solver L)).followedBy
    ((headerAt solver (persistent L.core .columnCount)).followedBy
      (headerAt solver (persistent L.core .constraintCount)))

def streamBudget (solver : KhachiyanBinarySolver) (k l B S : ℕ) : ℕ :=
  budget solver k l B S + (16 * height k l B S + 48)

omit [DecidableEq R] [Fintype R] in
private theorem header_length_le {n B : ℕ} (h : BernsteinRatHeight (n : ℚ) B) :
    (encodeSizedNat n).length ≤ 4 * B + 7 := by
  have hEncoded : (encodeRational (n : ℚ)).length ≤ 4 * B + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using h.bitLength_le
  have hPart : (encodeSizedNat n).length ≤ (encodeRational (n : ℚ)).length := by
    simp only [encodeRational, Rat.num_natCast, Int.natAbs_natCast, List.length_cons, List.length_append]
    omega
  exact hPart.trans hEncoded

noncomputable def streamInTime (solver : KhachiyanBinarySolver) (L : Layout k l R)
    (s : RegisterState R) (lp : EncodedRationalLP) (reversed : List Bool) {A M ε : ℚ} {B S : ℕ}
    (input : Inputs L s A M ε) (fit : BankFits B s) (caps : Caps k l A M ε S)
    (spec : HeaderSpec k l A M ε lp) :
    (streamRoutine solver L).Runs (store solver s reversed)
      (store solver (bank L s A M ε) (LPStreamAppend.headerBuffer lp ++ reversed))
      (streamBudget solver k l B S) := by
  let t := bank L s A M ε
  have hBank := bank_counts L s A M ε
  have vars : t.bank (persistent L.core .columnCount) = (lp.numVariables : ℚ) := by
    rw [spec.variables_eq]
    exact hBank.1
  have rows : t.bank (persistent L.core .constraintCount) = (lp.numConstraints : ℚ) := by
    rw [spec.constraints_eq]
    exact hBank.2
  have bankRun := withStreamInTime solver (routine solver L) s t reversed (inTime solver L s input fit caps)
  have varRun := headerAtInTime solver (persistent L.core .columnCount) t lp.numVariables reversed vars
  have rowRun := headerAtInTime solver (persistent L.core .constraintCount) t lp.numConstraints
    ((encodeSizedNat lp.numVariables).reverse ++ reversed) rows
  have out := Routine.followedByInTime _ _ bankRun (Routine.followedByInTime _ _ varRun rowRun)
  have expected := bank_fits L s input fit caps
  have hv := header_length_le (vars ▸ expected.values (persistent L.core .columnCount))
  have hr := header_length_le (rows ▸ expected.values (persistent L.core .constraintCount))
  have hTime : budget solver k l B S +
      ((2 * (encodeSizedNat lp.numVariables).length + 10) + (2 * (encodeSizedNat lp.numConstraints).length + 10))
      ≤ streamBudget solver k l B S :=
    Nat.add_le_add_left (by omega) (budget solver k l B S)
  simpa [streamRoutine, LPStreamAppend.headerBuffer, List.append_assoc] using enlargeTime out hTime

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
