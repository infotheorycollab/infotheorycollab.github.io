import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrimalDualParity
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PermutationSystematicEncoder
import Mathlib.Logic.Equiv.Sum

/-! The parity graph of the orthogonal complement of an actual coordinate code. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The binary dual for the ordinary coordinate dot product. -/
def binaryCoordinateDual {I : Type*} [Fintype I]
    (C : Submodule (ZMod 2) (I → ZMod 2)) : Submodule (ZMod 2) (I → ZMod 2) where
  carrier := {x | ∀ c : C, x ⬝ᵥ c.val = 0}
  zero_mem' c := zero_dotProduct _
  add_mem' hx hy c := by rw [add_dotProduct, hx c, hy c, add_zero]
  smul_mem' a x hx c := by rw [smul_dotProduct, hx c, smul_zero]

private noncomputable def systematicParityLinear {I : Type*}
    (C : Submodule (ZMod 2) (I → ZMod 2)) (p : I → Prop)
    (hRead : Function.Bijective ((coordinateRead p).comp C.subtype)) :
    ({i // p i} → ZMod 2) →ₗ[ZMod 2] ({i // ¬p i} → ZMod 2) :=
  (coordinateRead (fun i => ¬p i)).comp
    (C.subtype.comp (LinearEquiv.ofBijective ((coordinateRead p).comp C.subtype) hRead).symm.toLinearMap)

/-- Matrix of the actual coordinate-systematic parity encoder. -/
noncomputable def systematicParityMatrix {I : Type*} [Fintype I]
    (C : Submodule (ZMod 2) (I → ZMod 2)) (p : I → Prop)
    (hRead : Function.Bijective ((coordinateRead p).comp C.subtype)) :
    Matrix {i // ¬p i} {i // p i} (ZMod 2) := by
  classical
  exact LinearMap.toMatrix' (systematicParityLinear C p hRead)

theorem systematicParityMatrix_mulVec {I : Type*} [Fintype I]
    (C : Submodule (ZMod 2) (I → ZMod 2)) (p : I → Prop)
    (hRead : Function.Bijective ((coordinateRead p).comp C.subtype))
    (u : {i // p i} → ZMod 2) :
    (by classical exact systematicParityMatrix C p hRead *ᵥ u = parityCoordinateMap C p hRead u) := by
  classical
  have hPad : coordinateRead p (fun i => if h : p i then u ⟨i,h⟩ else 0) = u := by
    funext i
    change (if h : p i.val then u ⟨i.val,h⟩ else 0) = u i
    rw [dite_eq_left i.property]
  rw [systematicParityMatrix, LinearMap.toMatrix'_mulVec]
  funext j
  simp only [parityCoordinateMap, coordinateSystematicProjection, LinearMap.comp_apply, hPad]
  rfl

private theorem dotProduct_coordinateBlocks {I : Type*} [Fintype I]
    (p : I → Prop) (x y : I → ZMod 2) :
    (by
      classical
      exact x ⬝ᵥ y = (coordinateRead p x) ⬝ᵥ (coordinateRead p y) +
        (coordinateRead (fun i => ¬p i) x) ⬝ᵥ (coordinateRead (fun i => ¬p i) y)) := by
  classical
  unfold dotProduct
  rw [← (Equiv.sumCompl p).sum_comp, Fintype.sum_sum_type]
  rfl

/-- The orthogonal complement of a coordinate code has the transpose parity
    rule when its information coordinates are the primal parity coordinates. -/
theorem binaryCoordinateDual_graph {I : Type*} [Fintype I]
    (C : Submodule (ZMod 2) (I → ZMod 2)) (p : I → Prop)
    (hRead : Function.Bijective ((coordinateRead p).comp C.subtype)) (x : I → ZMod 2) :
    (by
      classical
      exact x ∈ binaryCoordinateDual C ↔ coordinateRead p x =
        (systematicParityMatrix C p hRead)ᵀ *ᵥ coordinateRead (fun i => ¬p i) x) := by
  classical
  let e := LinearEquiv.ofBijective ((coordinateRead p).comp C.subtype) hRead
  let P := systematicParityMatrix C p hRead
  have hEncode (u : {i // p i} → ZMod 2) : coordinateRead p (e.symm u).val = u := e.apply_symm_apply u
  have hParity (u : {i // p i} → ZMod 2) : coordinateRead (fun i => ¬p i) (e.symm u).val = P *ᵥ u := by
    change systematicParityLinear C p hRead u = P *ᵥ u
    exact (LinearMap.toMatrix'_mulVec (systematicParityLinear C p hRead) u).symm
  have hPair (u : {i // p i} → ZMod 2) :
      x ⬝ᵥ (e.symm u).val = (coordinateRead p x) ⬝ᵥ u +
        (coordinateRead (fun i => ¬p i) x) ⬝ᵥ (P *ᵥ u) := by
    rw [dotProduct_coordinateBlocks p, hEncode, hParity]
  rw [← systematicDual_parity_transpose]
  change (∀ y : C, x ⬝ᵥ y.val = 0) ↔ _
  constructor
  · intro h u
    rw [← hPair]
    exact h (e.symm u)
  · intro h y
    rw [← e.symm_apply_apply y, hPair]
    exact h (e y)

/-- The coordinates complementary to the original information set actually
    form an information set of its orthogonal code. -/
theorem binaryCoordinateDual_information {I : Type*} [Fintype I]
    (C : Submodule (ZMod 2) (I → ZMod 2)) (p : I → Prop)
    (hRead : Function.Bijective ((coordinateRead p).comp C.subtype)) :
    Function.Bijective ((coordinateRead (fun i => ¬p i)).comp (binaryCoordinateDual C).subtype) := by
  classical
  let q (i : I) := ¬p i
  let P := systematicParityMatrix C p hRead
  constructor
  · intro x y hq
    have hx := (binaryCoordinateDual_graph C p hRead x.val).mp x.property
    have hy := (binaryCoordinateDual_graph C p hRead y.val).mp y.property
    change coordinateRead q x.val = coordinateRead q y.val at hq
    have hp : coordinateRead p x.val = coordinateRead p y.val := by rw [hx,hy,hq]
    apply Subtype.ext
    funext i
    by_cases hi : p i
    · exact congrFun hp ⟨i,hi⟩
    · exact congrFun hq ⟨i,hi⟩
  · intro v
    let u := Pᵀ *ᵥ v
    let x (i : I) := if h : p i then u ⟨i,h⟩ else v ⟨i,h⟩
    have hp : coordinateRead p x = u := by
      funext i
      change x i.val = u i
      simp [x, i.property]
    have hq : coordinateRead q x = v := by
      funext i
      change (if h : p i.val then u ⟨i.val,h⟩ else v ⟨i.val,h⟩) = v i
      rw [dite_eq_right (show ¬p i.val from i.property)]
    refine ⟨⟨x, (binaryCoordinateDual_graph C p hRead x).mpr ?_⟩, hq⟩
    change coordinateRead p x = Pᵀ *ᵥ coordinateRead q x
    rw [hp,hq]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
