import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinaryCoordinateDual
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorTransposition

/-! The exact transpose cost for the systematic encoders of actual binary codes. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem coordinateRead_single_inside {I : Type*} [DecidableEq I]
    (p : I → Prop) (i : {j // p j}) :
    coordinateRead p (Pi.single i.val (1 : ZMod 2)) = Pi.single i 1 := by
  classical
  funext j
  change (Pi.single i.val 1 : I → ZMod 2) j.val =
    (Pi.single i 1 : {k // p k} → ZMod 2) j
  by_cases hj : j = i
  · subst j; simp
  · have hv : j.val ≠ i.val := fun h => hj (Subtype.ext h)
    rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hj]

private theorem coordinateRead_single_outside {I : Type*} [DecidableEq I]
    (p : I → Prop) {i : I} (hi : ¬p i) :
    coordinateRead p (Pi.single i (1 : ZMod 2)) = 0 := by
  classical
  funext j
  change (Pi.single i 1 : I → ZMod 2) j.val = 0
  have hne : j.val ≠ i := fun h => hi (h ▸ j.property)
  exact Pi.single_eq_of_ne hne _

private theorem coordinateBlocks_ext {I : Type*} (p : I → Prop) {u v : I → ZMod 2}
    (hInfo : coordinateRead p u = coordinateRead p v)
    (hParity : coordinateRead (fun i => ¬p i) u = coordinateRead (fun i => ¬p i) v) : u = v := by
  funext i
  by_cases hi : p i
  · exact congrFun hInfo ⟨i,hi⟩
  · exact congrFun hParity ⟨i,hi⟩

private theorem systematicParity_eq_encoded_read {I : Type*}
    (C : Submodule (ZMod 2) (I → ZMod 2)) (p : I → Prop)
    (hP : Function.Bijective ((coordinateRead p).comp C.subtype)) (u : {i // p i} → ZMod 2) :
    parityCoordinateMap C p hP u = coordinateRead (fun i => ¬p i)
      ((LinearEquiv.ofBijective ((coordinateRead p).comp C.subtype) hP).symm u).val := by
  classical
  have hPad : coordinateRead p (fun i => if h : p i then u ⟨i,h⟩ else 0) = u := by
    funext i
    change (if h : p i.val then u ⟨i,h⟩ else 0) = u i
    rw [dite_eq_left i.property]
  funext j
  simp only [parityCoordinateMap, coordinateSystematicProjection, LinearMap.comp_apply, hPad]
  rfl

/-- If neither the primal nor the dual contains a single-coordinate word,
    the minimum actual systematic encoder costs differ by N minus 2k. -/
theorem binaryCoordinateDual_exact_cost {I : Type*} [Fintype I] [DecidableEq I]
    (C : Submodule (ZMod 2) (I → ZMod 2)) (p : I → Prop)
    (hP : Function.Bijective ((coordinateRead p).comp C.subtype))
    (hSingle : ∀ i, Pi.single i (1 : ZMod 2) ∉ C)
    (hDualSingle : ∀ i, Pi.single i (1 : ZMod 2) ∉ binaryCoordinateDual C) :
    (by
      classical
      let D := binaryCoordinateDual C
      let q := fun i => ¬p i
      let hD := binaryCoordinateDual_information C p hP
      let P := systematicParityMatrix C p hP
      exact (xorGateComplexity (parityCoordinateMap D q hD) : ℤ) =
        xorGateComplexity (fun y => Pᵀ *ᵥ y) ∧
        (xorGateComplexity (parityCoordinateMap D q hD) : ℤ) =
          (xorGateComplexity (parityCoordinateMap C p hP) : ℤ) + Fintype.card I -
            2 * Fintype.card {i // p i}) := by
  classical
  dsimp only
  let D := binaryCoordinateDual C
  let q := fun i => ¬p i
  let hD := binaryCoordinateDual_information C p hP
  let P := systematicParityMatrix C p hP
  let e := LinearEquiv.ofBijective ((coordinateRead p).comp C.subtype) hP
  let eD := LinearEquiv.ofBijective ((coordinateRead q).comp D.subtype) hD
  have hColumns (i : {j // p j}) : ∃ j : {j // q j}, P j i ≠ 0 := by
    by_contra! hi
    let x := e.symm (Pi.single i 1)
    have hRead : coordinateRead p x.val = Pi.single i 1 := e.apply_symm_apply _
    have hParity : coordinateRead q x.val = 0 := by
      rw [← systematicParity_eq_encoded_read C p hP, ← systematicParityMatrix_mulVec C p hP]
      funext j
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hi j
    have heq : x.val = Pi.single i.val 1 := coordinateBlocks_ext p
      (hRead.trans (coordinateRead_single_inside p i).symm)
      (hParity.trans (coordinateRead_single_outside q (fun h => h i.property)).symm)
    exact hSingle i.val (heq ▸ x.property)
  have hRows (i : {j // q j}) : ∃ j : {j // p j}, P i j ≠ 0 := by
    by_contra! hi
    have hRead : coordinateRead p (Pi.single i.val (1 : ZMod 2)) = 0 :=
      coordinateRead_single_outside p i.property
    have hParity : coordinateRead q (Pi.single i.val (1 : ZMod 2)) = Pi.single i 1 :=
      coordinateRead_single_inside q i
    apply hDualSingle i.val
    apply (binaryCoordinateDual_graph C p hP _).mpr
    change coordinateRead p (Pi.single i.val (1 : ZMod 2)) =
      Pᵀ *ᵥ coordinateRead q (Pi.single i.val (1 : ZMod 2))
    rw [hRead,hParity,Matrix.mulVec_single_one]
    funext j
    simpa [Matrix.col_apply, Matrix.transpose_apply] using (hi j).symm
  let eOut : {j // ¬q j} ≃ {j // p j} := Equiv.subtypeEquivRight (fun _ => Classical.not_not)
  have hEval : parityCoordinateMap D q hD = fun y j => (Pᵀ *ᵥ y) (eOut j) := by
    funext y j
    let z := eD.symm y
    have hRead : coordinateRead q z.val = y := eD.apply_symm_apply y
    have hz := (binaryCoordinateDual_graph C p hP z.val).mp z.property
    rw [hRead] at hz
    rw [systematicParity_eq_encoded_read D q hD]
    exact congrFun hz (eOut j)
  have heq : xorGateComplexity (parityCoordinateMap D q hD) = xorGateComplexity (fun y => Pᵀ *ᵥ y) := by
    rw [hEval]
    simpa using xorGateComplexity_reindex (fun y => Pᵀ *ᵥ y) (Equiv.refl _) eOut
  have hSize := Fintype.card_congr (Equiv.sumCompl p)
  rw [Fintype.card_sum] at hSize
  have hSize' : (Fintype.card {i // p i} : ℤ) + Fintype.card {i // q i} = Fintype.card I := by
    exact_mod_cast hSize
  have hTrans := xorGateComplexity_transpose_eq P hColumns hRows
  refine ⟨by exact_mod_cast heq, ?_⟩
  rw [heq, hTrans]
  have hPmap : (fun x => P *ᵥ x) = parityCoordinateMap C p hP :=
    funext (systematicParityMatrix_mulVec C p hP)
  rw [hPmap, ← hSize']
  ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
