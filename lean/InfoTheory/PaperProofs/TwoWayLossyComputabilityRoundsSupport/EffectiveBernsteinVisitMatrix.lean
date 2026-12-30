import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinReadyHeaders
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitInputs
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCounterCapacity

/-! # Run an exact dual-grid LP on the common physical matrix visit bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank.Prefix
open LPFieldProducer
open scoped BigOperators

noncomputable def visitMatrixRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) :
    Routine (StreamAlphabet solver (PhysicalBank k l)) :=
  (readyHeaderRoutine solver k l).followedBy (headerToSolverRoutine solver (physicalMatrixSetup k l) ix iy)

noncomputable def visitMatrixTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (p : ℚ × ℚ) (B : ℕ) (ix : Fin I.k) (iy : Fin I.l) : ℕ :=
  let e := physicalFields I.k I.l
  let a := physicalMatrixSetup I.k I.l
  let r := visitMesh I p
  let S := r.n + r.N + r.J
  let H := computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps B S
  let L := BernsteinTerminalSetup.massHeight I.k I.l B r.N
  let bits := binaryPrecision (I.envelopeTolerance / 64)
  (fieldLiteralsTime I.k I.l B + streamBudget solver I.k I.l B S) +
    (BernsteinTerminalSetup.time solver a.link.terminal (height I.k I.l B S) +
      (computedSetupTime solver a.workspace a.terminalSteps 0 a.columnSteps B S +
        (clearFieldTime solver e H + (startMatrixTime solver H +
          solveMatrixTime solver (visit e) (I.programAt p)
            (fieldWidth solver e ix iy r.n H L bits) (fieldTime solver e ix iy r.n H L bits)))))

/-- The matrix call starts with the physically loaded source and penalty words,
and sends the exact grid program to the cited LP solver. -/
noncomputable def visitMatrixInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ₁ : I.tolerance ≤ 1)
    (hp : ∀ z, 0 ≤ I.p z) (hp₁ : ∑ z, I.p z = 1)
    (hx : ∀ x y, 0 ≤ I.d₁ x y) (hy : ∀ x y, 0 ≤ I.d₂ x y)
    (hdiagx : ∀ x, I.d₁ x x = 0) (hdiagy : ∀ y, I.d₂ y y = 0)
    (inGrid : p ∈ I.penaltyGrid) (s : RegisterState (PhysicalBank I.k I.l)) {B : ℕ}
    (input : Inputs (physicalPrefix I.k I.l) (fieldLiterals (physicalFields I.k I.l) s)
      (I.penaltySlope p) I.penaltyCutoff I.envelopeTolerance)
    (source : LoadedSource s I.p I.d₁ I.d₂ p B) (fit : BankFits B s)
    (hLit : fieldLiteralWidth I.k I.l ≤ B) (hpWidth : ∀ z, BernsteinRatHeight (I.p z) B)
    (hεWidth : BernsteinRatHeight I.envelopeTolerance B) :
    Σ finish : RegisterState (PhysicalBank I.k I.l),
      (visitMatrixRoutine solver I.k I.l ix iy).Runs (store solver s []) (withReply solver finish (I.programAt p))
        (visitMatrixTime solver I p B ix iy) := by
  let hk := Nat.zero_lt_of_lt ix.isLt
  let hl := Nat.zero_lt_of_lt iy.isLt
  let a := physicalMatrixSetup I.k I.l
  let e := physicalFields I.k I.l
  let r := visitMesh I p
  let ε := I.envelopeTolerance
  let M := I.penaltyCutoff
  obtain ⟨left, right⟩ := Finset.mem_product.mp inGrid
  obtain ⟨pos₁, pos₂⟩ := I.interiorBudget_pos hk hl hD hγ
  have cutoff := zero_le_one.trans (RateEnvelopeInput.cutoff_ge_one I)
  have p₁ : 0 ≤ p.1 := Rat.cast_nonneg.mp (rationalDualGrid_nonneg cutoff pos₁ left)
  have p₂ : 0 ≤ p.2 := Rat.cast_nonneg.mp (rationalDualGrid_nonneg cutoff pos₂ right)
  have meshEq : r = I.meshesAt p := visitMesh_eq I p hk hl hd p₁ p₂ hγ hγ₁
  have hn : 2 ≤ r.n := (congrArg RationalBernsteinMeshes.n meshEq).symm ▸ I.meshesAt_degree p
  have hN : 0 < r.N := by
    rw [congrArg RationalBernsteinMeshes.N meshEq]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let lp := (bernsteinComputedMatrix r.n r.N r.J hn M ε I.p I.d₁ I.d₂ p).toEncoded
  have same : lp = I.programAt p := visitMatrix_eq I p meshEq hn
  obtain ⟨feasible, bounded, _⟩ := I.programAt_correct solver hk hl hd hp hp₁ hx hy hdiagx hdiagy hD hγ hγ₁ p inGrid
  rw [← same] at feasible bounded
  have spec : HeaderSpec I.k I.l (I.penaltySlope p) M ε lp := ⟨rfl, rfl⟩
  let headerRun := readyHeaderInTime solver s input source fit hLit lp spec
  obtain ⟨header, terminal, bankFit⟩ := headerRun.2.down
  let initial := readyHeaderState s (I.penaltySlope p) M ε
  have width : initial.bank (heightSource a.workspace.height) = (B : ℚ) := terminal.height
  have count := counter_capacity_of_header e initial header bankFit a.terminalSteps a.columnSteps
  have length : lp.entries.length ≤ 2 ^ computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps B (r.n + r.N + r.J) := by
    rw [EncodedRationalLP.entries_length, spec.variables_eq, spec.constraints_eq]
    exact count.2
  have hε : 0 < ε := (RateEnvelopeInput.epsilon_bounds I hk hl hγ hγ₁).1
  have call := headerToSolverInTime solver e a ix iy hn M ε I.p I.d₁ I.d₂ p initial header terminal width bankFit
    hN hε hp hp₁ hpWidth hεWidth count.1 length feasible bounded
  have full := Routine.followedByInTime _ _ headerRun.1 call
  change (visitMatrixRoutine solver I.k I.l ix iy).Runs _ (withReply solver _ lp) _ at full
  unfold visitMatrixTime
  rw [← same]
  exact ⟨_, full⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
