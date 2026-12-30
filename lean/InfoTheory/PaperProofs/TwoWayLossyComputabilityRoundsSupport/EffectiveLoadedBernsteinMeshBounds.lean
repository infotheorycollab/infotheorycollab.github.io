import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # Height and time bounds for the common mesh routine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshRegisters

open RationalRegisters

def loadedMeshHeight (B S : ℕ) : ℕ :=
  let afterDegree := listHeight degreeBlock.length B + S + 1
  listHeight gridBlock.length afterDegree + S + 1 + S + 1

private theorem ceil_fits (c : MeshCeiling.Cells Cell) (s : RegisterState Cell) {B S : ℕ}
    (fits : BankFits B s) (candidate : s.bank c.candidate = 0) (one : s.bank c.one = 1)
    (cap : Nat.ceil (s.bank c.residual) ≤ S) : BankFits (B + S + 1)
      (MeshCeiling.trajectory c s (Nat.ceil (s.bank c.residual))) :=
  ⟨MeshCeiling.trajectory_height c s candidate one cap fits.values,
    MeshCeiling.trajectory_held_lengths c s candidate one cap (fits.values c.residual)
      (fun side => (fits.held side).trans (by omega))⟩

theorem loadedMesh_fits (k l : ℕ) (A M ε : ℚ) {B S : ℕ}
    (fit : BankFits B (RegisterState.loaded (initialBank k l A M ε)))
    (caps : let mesh := straightLineBernsteinMeshes k l A M ε; mesh.n ≤ S ∧ mesh.N ≤ S ∧ mesh.J ≤ S) :
    BankFits (loadedMeshHeight B S) (stages (RegisterState.loaded (initialBank k l A M ε))).finalBank := by
  let s := RegisterState.loaded (initialBank k l A M ε)
  let t := stages s
  have spec := stages_correct k l A M ε
  have boundsDegree : Nat.ceil (t.degreeInput.bank degreeCells.residual) ≤ S :=
    (congrArg Nat.ceil spec.degreeReady.1).le.trans caps.1
  have boundsGrid : Nat.ceil (t.gridInput.bank gridCells.residual) ≤ S :=
    (congrArg Nat.ceil spec.gridReady.1).le.trans caps.2.1
  have boundsDirections : Nat.ceil (t.gridOutput.bank directionsCells.residual) ≤ S :=
    (congrArg Nat.ceil spec.directionsReady.1).le.trans caps.2.2
  have degreeFit := (fixedList_bounds degreeBlock s fit).2
  have ceilDegree := ceil_fits degreeCells t.degreeInput degreeFit spec.degreeReady.2.1 spec.degreeReady.2.2 boundsDegree
  have gridFit := (fixedList_bounds gridBlock t.degreeOutput ceilDegree).2
  have ceilGrid := ceil_fits gridCells t.gridInput gridFit spec.gridReady.2.1 spec.gridReady.2.2 boundsGrid
  exact ceil_fits directionsCells t.gridOutput ceilGrid spec.directionsReady.2.1 spec.directionsReady.2.2 boundsDirections

private def afterDegreeWrites : List Cell :=
  [.degree, .degreeTarget, .common, .degreeSquare, .degreeCube, .gridTarget, .directionsTarget, .grid, .directions]

/-- The three ceilings and the second arithmetic block preserve the first-stage
scale and all three original scalar inputs. -/
theorem final_preserves_degreeInput (s : RegisterState Cell) (r : Cell) (h : r ∉ afterDegreeWrites) :
    (stages s).finalBank.bank r = (stages s).degreeInput.bank r := by
  let t := stages s
  have keep (p : Cell) (hp : p ∈ afterDegreeWrites) : r ≠ p := fun he => h (he ▸ hp)
  have hDegree : t.degreeOutput.bank r = t.degreeInput.bank r :=
    MeshCeiling.trajectory_preserves degreeCells t.degreeInput
      (keep _ (by decide)) (keep _ (by decide)) _
  have hGridInput : t.gridInput.bank r = t.degreeOutput.bank r :=
    gridBlock_preserves t.degreeOutput r (by
      intro hm
      exact h (List.Sublist.mem hm (by decide : [.common, .degreeSquare, .degreeCube, .gridTarget,
        .directionsTarget].Sublist afterDegreeWrites)))
  have hGrid : t.gridOutput.bank r = t.gridInput.bank r :=
    MeshCeiling.trajectory_preserves gridCells t.gridInput
      (keep _ (by decide)) (keep _ (by decide)) _
  have hDirections : t.finalBank.bank r = t.gridOutput.bank r :=
    MeshCeiling.trajectory_preserves directionsCells t.gridOutput
      (keep _ (by decide)) (keep _ (by decide)) _
  exact hDirections.trans (hGrid.trans (hGridInput.trans hDegree))

private theorem final_preserves_initial (s : RegisterState Cell) (r : Cell)
    (h₁ : r ∉ [.temporary, .eta, .alpha, .rho, .degreeTarget]) (h₂ : r ∉ afterDegreeWrites) :
    (stages s).finalBank.bank r = s.bank r :=
  (final_preserves_degreeInput s r h₂).trans (degreeBlock_preserves s r h₁)

theorem final_slope (s : RegisterState Cell) : (stages s).finalBank.bank .slope = s.bank .slope :=
  final_preserves_initial s _ (by decide) (by decide)

theorem final_reward (s : RegisterState Cell) : (stages s).finalBank.bank .reward = s.bank .reward :=
  final_preserves_initial s _ (by decide) (by decide)

theorem final_tolerance (s : RegisterState Cell) : (stages s).finalBank.bank .tolerance = s.bank .tolerance :=
  final_preserves_initial s _ (by decide) (by decide)

theorem final_unit (s : RegisterState Cell) : (stages s).finalBank.bank .one = s.bank .one :=
  final_preserves_initial s _ (by decide) (by decide)

theorem final_alpha (k l : ℕ) (A M ε : ℚ) :
    (stages (RegisterState.loaded (initialBank k l A M ε))).finalBank.bank .alpha =
      (straightLineMeshScales k l A M ε).alpha :=
  (final_preserves_degreeInput _ _ (by decide)).trans (degreeBlock_values k l A M ε).2.1

open BernsteinTiming (Poly)

private noncomputable def heightPolynomial (count : ℕ) (H : Poly) : Poly :=
  MvPolynomial.C (2 ^ count) * (H + 1)

private theorem heightPolynomial_eval (inputs : Fin 2 → ℕ) (count : ℕ) (H : Poly) :
    MvPolynomial.eval inputs (heightPolynomial count H) = listHeight count (MvPolynomial.eval inputs H) := by
  simp [heightPolynomial, listHeight]

noncomputable def loadedMeshHeightPolynomial (H N : Poly) : Poly :=
  let afterDegree := heightPolynomial degreeBlock.length H + N + 1
  heightPolynomial gridBlock.length afterDegree + N + 1 + N + 1

theorem loadedMeshHeightPolynomial_eval (inputs : Fin 2 → ℕ) (H N : Poly) :
    MvPolynomial.eval inputs (loadedMeshHeightPolynomial H N) =
      loadedMeshHeight (MvPolynomial.eval inputs H) (MvPolynomial.eval inputs N) := by
  simp [loadedMeshHeightPolynomial, loadedMeshHeight, heightPolynomial_eval]

private noncomputable def ceilingPolynomial (solver : KhachiyanBinarySolver) (H N : Poly) : Poly :=
  N * (2 + 2 * BernsteinTiming.step solver (H + N + 1)) + 2

/-- For fixed alphabets, the three numeric ceilings contribute only a polynomial
in their common numeric cap and in the earlier operand width. -/
noncomputable def loadedMeshTimePolynomial (solver : KhachiyanBinarySolver) (H N : Poly) : Poly :=
  let H₁ := heightPolynomial degreeBlock.length H
  let H₂ := H₁ + N + 1
  let H₃ := heightPolynomial gridBlock.length H₂
  let H₄ := H₃ + N + 1
  (MvPolynomial.C degreeBlock.length * BernsteinTiming.step solver H₁ + 1) +
    (ceilingPolynomial solver H₁ N +
      ((MvPolynomial.C gridBlock.length * BernsteinTiming.step solver H₃ + 1) +
        (ceilingPolynomial solver H₃ N + ceilingPolynomial solver H₄ N)))

theorem loadedMeshTimePolynomial_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (H N : Poly) :
    MvPolynomial.eval inputs (loadedMeshTimePolynomial solver H N) =
      meshStepBound solver (MvPolynomial.eval inputs H) (MvPolynomial.eval inputs N) := by
  simp only [loadedMeshTimePolynomial, ceilingPolynomial, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, map_ofNat, map_one, heightPolynomial_eval, BernsteinTiming.step_eval]
  rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshRegisters
