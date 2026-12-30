import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshFormula
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshCeiling
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Straight-line rational register blocks for Bernstein meshes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshRegisters

open RationalRegisters

inductive Cell where
  | slope | reward | tolerance | one | slopeShift | etaFactor | alphaFactor | rhoFactor
  | rewardFactor | tauFactor | degreeFactor | dimensionPlusOne | gridFactor | dimensionSquared
  | dimensionCubed
  | temporary | eta | alpha | rho | degreeTarget | degree | degreeSquare | degreeCube
  | common | gridTarget | directionsTarget | grid | directions
  deriving DecidableEq

def Cell.all : List Cell :=
  [.slope, .reward, .tolerance, .one, .slopeShift, .etaFactor, .alphaFactor, .rhoFactor,
    .rewardFactor, .tauFactor, .degreeFactor, .dimensionPlusOne, .gridFactor, .dimensionSquared, .dimensionCubed,
    .temporary, .eta, .alpha, .rho, .degreeTarget, .degree, .degreeSquare, .degreeCube,
    .common, .gridTarget, .directionsTarget, .grid, .directions]

theorem Cell.all_nodup : Cell.all.Nodup := by decide

theorem Cell.mem_all (r : Cell) : r ∈ Cell.all := by
  cases r <;> decide

instance : Fintype Cell where
  elems := Cell.all.toFinset
  complete r := List.mem_toFinset.mpr (Cell.mem_all r)

/-- Only the slope, the tolerance, and the reward bound are supplied as data.
The remaining initialized values are fixed at the alphabet sizes. -/
def initialBank (k l : ℕ) (A M ε : ℚ) : Cell → ℚ
  | .slope => A
  | .reward => M
  | .tolerance => ε
  | .one => 1
  | .slopeShift => 8
  | .etaFactor => 1024 * ((k + l : ℕ) : ℚ)
  | .alphaFactor => 16 * ((((k - 1) + (l - 1) : ℕ) : ℚ) + 1)
  | .rhoFactor => 4 * ((((k - 1) + (l - 1) : ℕ) : ℚ) + 1) ^ 2
  | .rewardFactor => (46 : ℚ) ^ 3
  | .tauFactor => 2 * (((k - 1) + (l - 1) : ℕ) : ℚ)
  | .degreeFactor => 3
  | .dimensionPlusOne => (((k - 1) + (l - 1) : ℕ) : ℚ) + 1
  | .gridFactor => 32
  | .dimensionSquared => (((k - 1) + (l - 1) : ℕ) : ℚ) ^ 2
  | .dimensionCubed => (((k - 1) + (l - 1) : ℕ) : ℚ) ^ 3
  | _ => 0

/-- Produce eta, alpha, and the argument of the first ceiling. -/
def degreeBlock : List (Instruction Cell) :=
  [⟨.add, .slope, .slopeShift, .temporary⟩,
   ⟨.mul, .temporary, .temporary, .temporary⟩,
   ⟨.mul, .etaFactor, .temporary, .temporary⟩,
   ⟨.mul, .tolerance, .tolerance, .eta⟩,
   ⟨.div, .eta, .temporary, .eta⟩,
   ⟨.div, .tolerance, .alphaFactor, .alpha⟩,
   ⟨.div, .eta, .rhoFactor, .rho⟩,
   ⟨.mul, .rho, .rho, .temporary⟩,
   ⟨.mul, .temporary, .rho, .rho⟩,
   ⟨.mul, .reward, .rewardFactor, .degreeTarget⟩,
   ⟨.div, .degreeTarget, .rho, .degreeTarget⟩,
   ⟨.div, .alpha, .tauFactor, .temporary⟩,
   ⟨.mul, .degreeFactor, .degreeTarget, .degreeTarget⟩,
   ⟨.mul, .degreeTarget, .dimensionPlusOne, .degreeTarget⟩,
   ⟨.div, .degreeTarget, .temporary, .degreeTarget⟩,
   ⟨.mul, .degreeTarget, .degreeTarget, .degreeTarget⟩]

/-- Once the first ceiling is available, compute the two remaining arguments. -/
def gridBlock : List (Instruction Cell) :=
  [⟨.add, .reward, .one, .common⟩,
   ⟨.mul, .gridFactor, .common, .common⟩,
   ⟨.mul, .degree, .degree, .degreeSquare⟩,
   ⟨.mul, .degreeSquare, .degree, .degreeCube⟩,
   ⟨.mul, .common, .degreeCube, .gridTarget⟩,
   ⟨.mul, .gridTarget, .dimensionCubed, .gridTarget⟩,
   ⟨.div, .gridTarget, .alpha, .gridTarget⟩,
   ⟨.mul, .common, .degreeSquare, .directionsTarget⟩,
   ⟨.mul, .directionsTarget, .dimensionSquared, .directionsTarget⟩,
   ⟨.div, .directionsTarget, .alpha, .directionsTarget⟩]

def degreeCells : MeshCeiling.Cells Cell :=
  ⟨.degree, .degreeTarget, .one, by decide, by decide, by decide⟩

def gridCells : MeshCeiling.Cells Cell :=
  ⟨.grid, .gridTarget, .one, by decide, by decide, by decide⟩

def directionsCells : MeshCeiling.Cells Cell :=
  ⟨.directions, .directionsTarget, .one, by decide, by decide, by decide⟩

private theorem rat_cube (q : ℚ) : q ^ 3 = q * q * q := by ring

set_option maxHeartbeats 600000 in
theorem degreeBlock_values (k l : ℕ) (A M ε : ℚ) :
    let s := sequenceResult degreeBlock (RegisterState.loaded (initialBank k l A M ε))
    let scales := straightLineMeshScales k l A M ε
    s.bank .eta = scales.eta ∧ s.bank .alpha = scales.alpha ∧ s.bank .degreeTarget = scales.degreeTarget := by
  simp [sequenceResult_bank, degreeBlock, RegisterState.loaded, Instruction.execute, AtanhOperation.eval,
    initialBank, straightLineMeshScales, pow_two, rat_cube, zpow_neg, div_eq_mul_inv]

theorem degreeBlock_preserves (s : RegisterState Cell) (r : Cell)
    (h : r ∉ [.temporary, .eta, .alpha, .rho, .degreeTarget]) :
    (sequenceResult degreeBlock s).bank r = s.bank r := by
  cases r <;> simp [sequenceResult_bank, degreeBlock, Instruction.execute] at h ⊢

set_option maxHeartbeats 500000 in
theorem gridBlock_values (s : RegisterState Cell) :
    let out := sequenceResult gridBlock s
    let common := s.bank .gridFactor * (s.bank .reward + s.bank .one)
    out.bank .gridTarget = common * (s.bank .degree) ^ 3 * s.bank .dimensionCubed / s.bank .alpha ∧
      out.bank .directionsTarget = common * (s.bank .degree) ^ 2 * s.bank .dimensionSquared / s.bank .alpha := by
  simp [sequenceResult_bank, gridBlock, Instruction.execute, AtanhOperation.eval, pow_succ, mul_assoc]

theorem gridBlock_preserves (s : RegisterState Cell) (r : Cell)
    (h : r ∉ [.common, .degreeSquare, .degreeCube, .gridTarget, .directionsTarget]) :
    (sequenceResult gridBlock s).bank r = s.bank r := by
  cases r <;> simp [sequenceResult_bank, gridBlock, Instruction.execute] at h ⊢

/-- The size of the fixed alphabet literals, independent of the binary source. -/
def literalHeight (k l : ℕ) : ℕ :=
  (Finset.univ : Finset Cell).sup fun r =>
    max ((initialBank k l 0 0 0 r).num.natAbs) (initialBank k l 0 0 0 r).den

theorem initialBank_fits {k l B : ℕ} {A M ε : ℚ}
    (hA : BernsteinRatHeight A B) (hM : BernsteinRatHeight M B) (hε : BernsteinRatHeight ε B) :
    BankFits (B + literalHeight k l) (RegisterState.loaded (initialBank k l A M ε)) := by
  apply BankFits.loaded
  intro r
  have hLiteral : BernsteinRatHeight (initialBank k l 0 0 0 r) (B + literalHeight k l) := by
    have hx : max ((initialBank k l 0 0 0 r).num.natAbs) (initialBank k l 0 0 0 r).den ≤ literalHeight k l :=
      Finset.le_sup (f := fun r =>
        max ((initialBank k l 0 0 0 r).num.natAbs) (initialBank k l 0 0 0 r).den) (Finset.mem_univ r)
    have hBound : literalHeight k l ≤ 2 ^ (B + literalHeight k l) :=
      (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self (n := B + literalHeight k l)).le
    exact ⟨(le_max_left _ _).trans (hx.trans hBound), (le_max_right _ _).trans (hx.trans hBound)⟩
  cases r <;> first
    | exact hA.mono (Nat.le_add_right _ _)
    | exact hM.mono (Nat.le_add_right _ _)
    | exact hε.mono (Nat.le_add_right _ _)
    | exact hLiteral

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshRegisters
