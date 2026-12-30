import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshRegisters

/-! # Timed execution of the three exact Bernstein mesh ceilings -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshRegisters

open Turing TimedTransducer RationalRegisters

private def rounded (cells : MeshCeiling.Cells Cell) (s : RegisterState Cell) : RegisterState Cell :=
  MeshCeiling.trajectory cells s (Nat.ceil (s.bank cells.residual))

private theorem rounded_value (cells : MeshCeiling.Cells Cell) (s : RegisterState Cell)
    (hZero : s.bank cells.candidate = 0) (hOne : s.bank cells.one = 1) :
    (rounded cells s).bank cells.candidate = ((Nat.ceil (s.bank cells.residual) : ℕ) : ℚ) :=
  (MeshCeiling.trajectory_values cells s hZero hOne _).1

private theorem rounded_other (cells : MeshCeiling.Cells Cell) (s : RegisterState Cell) {r : Cell}
    (hc : r ≠ cells.candidate) (hr : r ≠ cells.residual) :
    (rounded cells s).bank r = s.bank r :=
  MeshCeiling.trajectory_preserves cells s hc hr _

structure Stages where
  degreeInput : RegisterState Cell
  degreeOutput : RegisterState Cell
  gridInput : RegisterState Cell
  gridOutput : RegisterState Cell
  finalBank : RegisterState Cell

/-- The two fixed arithmetic blocks and the three exact roundings. -/
def stages (s : RegisterState Cell) : Stages :=
  let degreeInput := sequenceResult degreeBlock s
  let degreeOutput := rounded degreeCells degreeInput
  let gridInput := sequenceResult gridBlock degreeOutput
  let gridOutput := rounded gridCells gridInput
  ⟨degreeInput, degreeOutput, gridInput, gridOutput, rounded directionsCells gridOutput⟩

private def CeilingReady (cells : MeshCeiling.Cells Cell) (s : RegisterState Cell) (q : ℚ) : Prop :=
  s.bank cells.residual = q ∧ s.bank cells.candidate = 0 ∧ s.bank cells.one = 1

/-- The ready configurations carry the exact rational ceiling arguments. -/
structure StagesCorrect (t : Stages) (scales : BernsteinMeshScales) (targets : ℚ × ℚ)
    (mesh : RationalBernsteinMeshes) : Prop where
  degreeReady : CeilingReady degreeCells t.degreeInput scales.degreeTarget
  gridReady : CeilingReady gridCells t.gridInput targets.1
  directionsReady : CeilingReady directionsCells t.gridOutput targets.2
  eta : t.finalBank.bank .eta = mesh.eta
  degree : t.finalBank.bank .degree = (mesh.n : ℚ)
  grid : t.finalBank.bank .grid = (mesh.N : ℚ)
  directions : t.finalBank.bank .directions = (mesh.J : ℚ)

set_option maxHeartbeats 600000 in
theorem stages_correct (k l : ℕ) (A M ε : ℚ) :
    let s := RegisterState.loaded (initialBank k l A M ε)
    let scales := straightLineMeshScales k l A M ε
    let targets := straightLineMeshTargets k l M scales.alpha (Nat.ceil scales.degreeTarget)
    StagesCorrect (stages s) scales targets (straightLineBernsteinMeshes k l A M ε) := by
  dsimp only
  let s := RegisterState.loaded (initialBank k l A M ε)
  let t := stages s
  let scales := straightLineMeshScales k l A M ε
  let targets := straightLineMeshTargets k l M scales.alpha (Nat.ceil scales.degreeTarget)
  have h₁ := degreeBlock_values k l A M ε
  have keepFirst (r : Cell) (h : r ∉ [.temporary, .eta, .alpha, .rho, .degreeTarget]) :
      t.degreeInput.bank r = initialBank k l A M ε r :=
    degreeBlock_preserves s r h
  have keepDegree (r : Cell) (hc : r ≠ degreeCells.candidate) (hr : r ≠ degreeCells.residual) :
      t.degreeOutput.bank r = t.degreeInput.bank r :=
    rounded_other degreeCells _ hc hr
  have keepBeforeGrid (r : Cell) (h : r ∉ [.common, .degreeSquare, .degreeCube, .gridTarget, .directionsTarget]) :
      t.gridInput.bank r = t.degreeOutput.bank r := gridBlock_preserves t.degreeOutput r h
  have keepGrid (r : Cell) (hc : r ≠ gridCells.candidate) (hr : r ≠ gridCells.residual) :
      t.gridOutput.bank r = t.gridInput.bank r :=
    rounded_other gridCells _ hc hr
  have keepDirections (r : Cell) (hc : r ≠ directionsCells.candidate) (hr : r ≠ directionsCells.residual) :
      t.finalBank.bank r = t.gridOutput.bank r :=
    rounded_other directionsCells _ hc hr
  have hDegreeReady : CeilingReady degreeCells t.degreeInput scales.degreeTarget :=
    ⟨h₁.2.2, keepFirst .degree (by decide), keepFirst .one (by decide)⟩
  have hDegree : t.degreeOutput.bank .degree = ((Nat.ceil scales.degreeTarget : ℕ) : ℚ) := by
    have h := rounded_value degreeCells t.degreeInput hDegreeReady.2.1 hDegreeReady.2.2
    rw [hDegreeReady.1] at h
    exact h
  have hReward : t.degreeOutput.bank .reward = M :=
    (keepDegree .reward (by decide) (by decide)).trans (keepFirst .reward (by decide))
  have hOne : t.degreeOutput.bank .one = 1 :=
    (keepDegree .one (by decide) (by decide)).trans (keepFirst .one (by decide))
  have hAlpha : t.degreeOutput.bank .alpha = scales.alpha :=
    (keepDegree .alpha (by decide) (by decide)).trans h₁.2.1
  have hFactor : t.degreeOutput.bank .gridFactor = 32 :=
    (keepDegree .gridFactor (by decide) (by decide)).trans (keepFirst .gridFactor (by decide))
  have hSquare : t.degreeOutput.bank .dimensionSquared = initialBank k l A M ε .dimensionSquared :=
    (keepDegree .dimensionSquared (by decide) (by decide)).trans (keepFirst .dimensionSquared (by decide))
  have hCube : t.degreeOutput.bank .dimensionCubed = initialBank k l A M ε .dimensionCubed :=
    (keepDegree .dimensionCubed (by decide) (by decide)).trans (keepFirst .dimensionCubed (by decide))
  have hTargets := gridBlock_values t.degreeOutput
  have hGridTarget : t.gridInput.bank .gridTarget = targets.1 := by
    change (sequenceResult gridBlock t.degreeOutput).bank .gridTarget =
      32 * (M + 1) * (Nat.ceil scales.degreeTarget : ℚ) ^ 3 * (((k - 1) + (l - 1) : ℕ) : ℚ) ^ 3 / scales.alpha
    simpa only [hReward, hOne, hAlpha, hFactor, hCube, hDegree, initialBank] using hTargets.1
  have hDirectionsTarget : t.gridInput.bank .directionsTarget = targets.2 := by
    change (sequenceResult gridBlock t.degreeOutput).bank .directionsTarget =
      32 * (M + 1) * (Nat.ceil scales.degreeTarget : ℚ) ^ 2 * (((k - 1) + (l - 1) : ℕ) : ℚ) ^ 2 / scales.alpha
    simpa only [hReward, hOne, hAlpha, hFactor, hSquare, hDegree, initialBank] using hTargets.2
  have hGridReady : CeilingReady gridCells t.gridInput targets.1 :=
    ⟨hGridTarget,
      (keepBeforeGrid .grid (by decide)).trans
        ((keepDegree .grid (by decide) (by decide)).trans (keepFirst .grid (by decide))),
      (keepBeforeGrid .one (by decide)).trans hOne⟩
  have hDirectionsReady : CeilingReady directionsCells t.gridOutput targets.2 :=
    ⟨(keepGrid .directionsTarget (by decide) (by decide)).trans hDirectionsTarget,
      (keepGrid .directions (by decide) (by decide)).trans ((keepBeforeGrid .directions (by decide)).trans
        ((keepDegree .directions (by decide) (by decide)).trans (keepFirst .directions (by decide)))),
      (keepGrid .one (by decide) (by decide)).trans hGridReady.2.2⟩
  have hGrid : t.gridOutput.bank .grid = ((Nat.ceil targets.1 : ℕ) : ℚ) := by
    have h := rounded_value gridCells t.gridInput hGridReady.2.1 hGridReady.2.2
    rw [hGridReady.1] at h
    exact h
  have hDirections : t.finalBank.bank .directions = ((Nat.ceil targets.2 : ℕ) : ℚ) := by
    have h := rounded_value directionsCells t.gridOutput hDirectionsReady.2.1 hDirectionsReady.2.2
    rw [hDirectionsReady.1] at h
    exact h
  refine ⟨hDegreeReady, hGridReady, hDirectionsReady, ?_, ?_, ?_, hDirections⟩
  · exact (keepDirections .eta (by decide) (by decide)).trans
      ((keepGrid .eta (by decide) (by decide)).trans ((keepBeforeGrid .eta (by decide)).trans
        ((keepDegree .eta (by decide) (by decide)).trans h₁.1)))
  · exact (keepDirections .degree (by decide) (by decide)).trans
      ((keepGrid .degree (by decide) (by decide)).trans ((keepBeforeGrid .degree (by decide)).trans hDegree))
  · exact (keepDirections .grid (by decide) (by decide)).trans hGrid

private theorem roundFits (cells : MeshCeiling.Cells Cell) (s : RegisterState Cell) {B S : ℕ} {q : ℚ}
    (h : BankFits B s) (ready : CeilingReady cells s q) (hBound : Nat.ceil q ≤ S) :
    BankFits (B + S + 1) (rounded cells s) := by
  have hi : Nat.ceil (s.bank cells.residual) ≤ S := by simpa only [ready.1] using hBound
  exact ⟨MeshCeiling.trajectory_height cells s ready.2.1 ready.2.2 hi h.values,
    MeshCeiling.trajectory_held_lengths cells s ready.2.1 ready.2.2 hi (h.values cells.residual)
      (fun side => (h.held side).trans (by omega))⟩

private def ceilingCost (solver : KhachiyanBinarySolver) (B S : ℕ) : ℕ :=
  S * (2 + 2 * stepBudget solver (B + S + 1)) + 2

private def roundInTime (solver : KhachiyanBinarySolver) (cells : MeshCeiling.Cells Cell)
    (s : RegisterState Cell) {B S : ℕ} {q : ℚ} (h : BankFits B s) (ready : CeilingReady cells s q)
    (hBound : Nat.ceil q ≤ S) :
    (MeshCeiling.routine solver cells).Runs (memory solver s) (memory solver (rounded cells s))
      (ceilingCost solver B S) := by
  have hi : Nat.ceil (s.bank cells.residual) ≤ S := by simpa only [ready.1] using hBound
  exact MeshCeiling.inTime solver cells s ready.2.1 ready.2.2 (h.values cells.residual) hi
    (fun side => (h.held side).trans (by omega))

/-- Fixed finite control for the full mesh stage on preloaded canonical registers. -/
def meshRoutine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Cell) :=
  (RationalRegisters.routine solver degreeBlock).followedBy
    ((MeshCeiling.routine solver degreeCells).followedBy
      ((RationalRegisters.routine solver gridBlock).followedBy
        ((MeshCeiling.routine solver gridCells).followedBy (MeshCeiling.routine solver directionsCells))))

def meshStepBound (solver : KhachiyanBinarySolver) (B S : ℕ) : ℕ :=
  let B₁ := listHeight degreeBlock.length B
  let B₂ := B₁ + S + 1
  let B₃ := listHeight gridBlock.length B₂
  let B₄ := B₃ + S + 1
  (degreeBlock.length * stepBudget solver B₁ + 1) +
    (ceilingCost solver B₁ S + ((gridBlock.length * stepBudget solver B₃ + 1) +
      (ceilingCost solver B₃ S + ceilingCost solver B₄ S)))

private def fiveVisitsInTime {K : Type} [DecidableEq K] {Γ : K → Type}
    (a b c d e : Routine Γ) (s₀ s₁ s₂ s₃ s₄ s₅ : ∀ k, List (Γ k))
    (t₁ t₂ t₃ t₄ t₅ : ℕ) (ra : a.Runs s₀ s₁ t₁) (rb : b.Runs s₁ s₂ t₂)
    (rc : c.Runs s₂ s₃ t₃) (rd : d.Runs s₃ s₄ t₄) (re : e.Runs s₄ s₅ t₅) :
    (a.followedBy (b.followedBy (c.followedBy (d.followedBy e)))).Runs
      s₀ s₅ (t₁ + (t₂ + (t₃ + (t₄ + t₅)))) :=
  Routine.followedByInTime a _ ra (Routine.followedByInTime b _ rb
    (Routine.followedByInTime c _ rc (Routine.followedByInTime d e rd re)))

set_option maxHeartbeats 2600000 in
/-- Run all three mesh ceilings in polynomial time in the register height and
the numeric upper bound on the mesh parameters. -/
def meshInTime (solver : KhachiyanBinarySolver) (k l : ℕ) (A M ε : ℚ) {B S : ℕ}
    (h : BankFits B (RegisterState.loaded (initialBank k l A M ε)))
    (hMesh : let mesh := straightLineBernsteinMeshes k l A M ε
      mesh.n ≤ S ∧ mesh.N ≤ S ∧ mesh.J ≤ S) :
    let s := RegisterState.loaded (initialBank k l A M ε)
    (meshRoutine solver).Runs (memory solver s) (memory solver (stages s).finalBank)
      (meshStepBound solver B S) := by
  let s := RegisterState.loaded (initialBank k l A M ε)
  let s₁ := sequenceResult degreeBlock s
  let s₂ := rounded degreeCells s₁
  let s₃ := sequenceResult gridBlock s₂
  let s₄ := rounded gridCells s₃
  let s₅ := rounded directionsCells s₄
  let B₁ := listHeight degreeBlock.length B
  let B₂ := B₁ + S + 1
  let B₃ := listHeight gridBlock.length B₂
  let B₄ := B₃ + S + 1
  let scales := straightLineMeshScales k l A M ε
  let targets := straightLineMeshTargets k l M scales.alpha (Nat.ceil scales.degreeTarget)
  have hSpec := stages_correct k l A M ε
  have readyDegree : CeilingReady degreeCells s₁ scales.degreeTarget := hSpec.degreeReady
  have readyGrid : CeilingReady gridCells s₃ targets.1 := hSpec.gridReady
  have readyDirections : CeilingReady directionsCells s₄ targets.2 := hSpec.directionsReady
  have capDegree : Nat.ceil scales.degreeTarget ≤ S := hMesh.1
  have capGrid : Nat.ceil targets.1 ≤ S := hMesh.2.1
  have capDirections : Nat.ceil targets.2 ≤ S := hMesh.2.2
  have h₁ : BankFits B₁ s₁ := (fixedList_bounds degreeBlock s h).2
  have h₂ : BankFits B₂ s₂ := roundFits degreeCells s₁ h₁ readyDegree capDegree
  have h₃ : BankFits B₃ s₃ := (fixedList_bounds gridBlock s₂ h₂).2
  have h₄ : BankFits B₄ s₄ := roundFits gridCells s₃ h₃ readyGrid capGrid
  let a := RationalRegisters.routine solver degreeBlock
  let b := MeshCeiling.routine solver degreeCells
  let c := RationalRegisters.routine solver gridBlock
  let d := MeshCeiling.routine solver gridCells
  let e := MeshCeiling.routine solver directionsCells
  have r₁ : a.Runs (memory solver s) (memory solver s₁)
      (degreeBlock.length * stepBudget solver B₁ + 1) := fixedListInTime solver degreeBlock s h
  have r₂ : b.Runs (memory solver s₁) (memory solver s₂) (ceilingCost solver B₁ S) :=
    roundInTime solver degreeCells s₁ h₁ readyDegree capDegree
  have r₃ : c.Runs (memory solver s₂) (memory solver s₃)
      (gridBlock.length * stepBudget solver B₃ + 1) := fixedListInTime solver gridBlock s₂ h₂
  have r₄ : d.Runs (memory solver s₃) (memory solver s₄) (ceilingCost solver B₃ S) :=
    roundInTime solver gridCells s₃ h₃ readyGrid capGrid
  have r₅ : e.Runs (memory solver s₄) (memory solver s₅) (ceilingCost solver B₄ S) :=
    roundInTime solver directionsCells s₄ h₄ readyDirections capDirections
  change (a.followedBy (b.followedBy (c.followedBy (d.followedBy e)))).Runs
    (memory solver s) (memory solver s₅) (meshStepBound solver B S)
  exact fiveVisitsInTime a b c d e (memory solver s) (memory solver s₁) (memory solver s₂)
    (memory solver s₃) (memory solver s₄) (memory solver s₅) _ _ _ _ _ r₁ r₂ r₃ r₄ r₅

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshRegisters
