import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorCircuit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SystematicProjectionRank
import Mathlib.Algebra.Field.ZMod

/-! Transport of systematic information sets and their minimum XOR complexity by automorphisms. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The image predicate of a coordinate information set. -/
def imageCoordinates {I : Type*} (σ : I ≃ I) (selected : I → Prop) : I → Prop :=
  fun i => selected (σ.symm i)

def imageCoordinatesEquiv {I : Type*} (σ : I ≃ I) (selected : I → Prop) :
    {i // selected i} ≃ {i // imageCoordinates σ selected i} :=
  σ.subtypeEquiv fun i => by simp [imageCoordinates]

/-- A coordinate permutation preserving a code in both directions carries
each information set to a valid information set of the same code. -/
theorem informationSet_image_bijective {K I : Type*} [Field K] (C : Submodule K (I → K))
    (σ : I ≃ I) (selected : I → Prop)
    (hσ : ∀ x ∈ C, x ∘ σ ∈ C ∧ x ∘ σ.symm ∈ C)
    (hinfo : Function.Bijective ((coordinateRead selected).comp C.subtype)) :
    Function.Bijective ((coordinateRead (imageCoordinates σ selected)).comp C.subtype) := by
  let e := imageCoordinatesEquiv σ selected
  constructor
  · intro x y h
    let x' : C := ⟨x.val ∘ σ, (hσ x.val x.property).1⟩
    let y' : C := ⟨y.val ∘ σ, (hσ y.val y.property).1⟩
    have h' : (coordinateRead selected).comp C.subtype x' = (coordinateRead selected).comp C.subtype y' := by
      funext i
      exact congrFun h (e i)
    apply Subtype.ext
    funext i
    have hh := congrFun (congrArg Subtype.val (hinfo.injective h')) (σ.symm i)
    simpa [x', y'] using hh
  · intro u
    obtain ⟨x, hx⟩ := hinfo.surjective (u ∘ e)
    refine ⟨⟨x.val ∘ σ.symm, (hσ x.val x.property).2⟩, ?_⟩
    funext j
    change x.val (σ.symm j.val) = u j
    have hh := congrFun hx (e.symm j)
    change x.val (σ.symm j.val) = u (e (e.symm j)) at hh
    simpa using hh

/-- The two actual systematic projections are conjugate by the coordinate permutation. -/
theorem coordinateSystematicProjection_image {K I : Type*} [Field K] (C : Submodule K (I → K))
    (σ : I ≃ I) (selected : I → Prop)
    (hσ : ∀ x ∈ C, x ∘ σ ∈ C ∧ x ∘ σ.symm ∈ C)
    (hinfo : Function.Bijective ((coordinateRead selected).comp C.subtype))
    (x : I → K) :
    coordinateSystematicProjection C (imageCoordinates σ selected)
      (informationSet_image_bijective C σ selected hσ hinfo) x =
      (coordinateSystematicProjection C selected hinfo (x ∘ σ)) ∘ σ.symm := by
  let e := LinearEquiv.ofBijective ((coordinateRead selected).comp C.subtype) hinfo
  let e' := LinearEquiv.ofBijective ((coordinateRead (imageCoordinates σ selected)).comp C.subtype)
    (informationSet_image_bijective C σ selected hσ hinfo)
  let y := e.symm (coordinateRead selected (x ∘ σ))
  let y' : C := ⟨y.val ∘ σ.symm, (hσ y.val y.property).2⟩
  have hy' : e'.symm (coordinateRead (imageCoordinates σ selected) x) = y' := by
    apply e'.injective
    rw [e'.apply_symm_apply]
    funext i
    let j : {v // selected v} := ⟨σ.symm i.val, i.property⟩
    have hh := congrFun (e.apply_symm_apply (coordinateRead selected (x ∘ σ))) j
    change y.val (σ.symm i.val) = x (σ (σ.symm i.val)) at hh
    change x i.val = y.val (σ.symm i.val)
    simpa only [Equiv.apply_symm_apply] using hh.symm
  exact congrArg Subtype.val hy'

/-- Encode the selected values and read the complementary coordinates. -/
noncomputable def parityCoordinateMap {I : Type*} (C : Submodule (ZMod 2) (I → ZMod 2))
    (selected : I → Prop) (hinfo : Function.Bijective ((coordinateRead selected).comp C.subtype))
    (u : {i // selected i} → ZMod 2) (j : {i // ¬selected i}) : ZMod 2 := by
  classical
  exact coordinateSystematicProjection C selected hinfo (fun i => if h : selected i then u ⟨i,h⟩ else 0) j.val

/-- Every coordinate automorphism preserves the minimum XOR complexity of
the systematic parity map at the transported information set. -/
theorem parityCoordinateMap_xorGateComplexity_image {I : Type*} (C : Submodule (ZMod 2) (I → ZMod 2))
    (σ : I ≃ I) (selected : I → Prop)
    (hσ : ∀ x ∈ C, x ∘ σ ∈ C ∧ x ∘ σ.symm ∈ C)
    (hinfo : Function.Bijective ((coordinateRead selected).comp C.subtype)) :
    xorGateComplexity (parityCoordinateMap C (imageCoordinates σ selected)
      (informationSet_image_bijective C σ selected hσ hinfo)) =
      xorGateComplexity (parityCoordinateMap C selected hinfo) := by
  classical
  let e := imageCoordinatesEquiv σ selected
  let d := imageCoordinatesEquiv σ (fun i => ¬selected i)
  have hparity : parityCoordinateMap C (imageCoordinates σ selected)
      (informationSet_image_bijective C σ selected hσ hinfo) =
      fun u i => parityCoordinateMap C selected hinfo (u ∘ e) (d.symm i) := by
    funext u i
    unfold parityCoordinateMap
    rw [coordinateSystematicProjection_image C σ selected hσ hinfo]
    change coordinateSystematicProjection C selected hinfo
      ((fun i => if h : imageCoordinates σ selected i then u ⟨i,h⟩ else 0) ∘ σ) (σ.symm i.val) = _
    have houtput : (d.symm i).val = σ.symm i.val := rfl
    rw [houtput]
    apply congrArg (fun z => coordinateSystematicProjection C selected hinfo z (σ.symm i.val))
    funext j
    change (if h : imageCoordinates σ selected (σ j) then u ⟨σ j,h⟩ else 0) =
      (if h : selected j then (u ∘ e) ⟨j,h⟩ else 0)
    by_cases hj : selected j
    · rw [dif_pos (by simpa [imageCoordinates] using hj), dif_pos hj]
      rfl
    · rw [dif_neg (by simpa [imageCoordinates] using hj), dif_neg hj]
  rw [hparity]
  exact xorGateComplexity_reindex (parityCoordinateMap C selected hinfo) e.symm d.symm

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
