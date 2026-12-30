import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberParityComplexity
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiniteLinearMapXor
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarFiberComparison

/-! A uniform complexity estimate for all systematic information sets of the truncated product code. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def coordinatePadLinear {R : Type*} (selected : R → Prop) :
    ({r // selected r} → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2) := by
  classical
  exact {
    toFun x r := if h : selected r then x ⟨r,h⟩ else 0
    map_add' x y := by
      funext r
      by_cases hr : selected r <;> simp [hr]
    map_smul' a x := by
      funext r
      by_cases hr : selected r <;> simp [hr]
  }

private noncomputable def coordinateParityLinear {R : Type*}
    (D : Submodule (ZMod 2) (R → ZMod 2)) (selected : R → Prop)
    (hread : Function.Bijective ((coordinateRead selected).comp D.subtype)) :
    ({r // selected r} → ZMod 2) →ₗ[ZMod 2] ({r // ¬selected r} → ZMod 2) :=
  (coordinateRead (fun r => ¬selected r)).comp
    ((coordinateSystematicProjection D selected hread).comp (coordinatePadLinear selected))

private theorem coordinateParityLinear_apply {R : Type*}
    (D : Submodule (ZMod 2) (R → ZMod 2)) (selected : R → Prop)
    (hread : Function.Bijective ((coordinateRead selected).comp D.subtype)) :
    (coordinateParityLinear D selected hread : _ → _) = parityCoordinateMap D selected hread := rfl

/-- Every valid information set of the product has the claimed subadditive
cost. At sufficiently large outer block depth, the sum of costs is at most
the product of (2^s / s) and the blocklength. -/
theorem productFiber_parityComplexity_bound {s t : ℕ}
    (D : Submodule (ZMod 2) (Word s → ZMod 2)) (selected : Word t → Word s → Prop)
    (hselected : Function.Bijective ((coordinateRead (fun w : Word s × Word t => selected w.2 w.1)).comp
      (productFiberCode D).subtype)) :
    let hread u := productFiber_restriction_each_bijective D selected hselected u
    let f := parityCoordinateMap (productFiberCode D) (fun w => selected w.2 w.1) hselected
    let costs := ∑ u : Word t, xorGateComplexity (parityCoordinateMap D (selected u) (hread u))
    xorGateComplexity f ≤ costs ∧
      (12 ≤ s → (costs : ℝ) ≤ (2 : ℝ) ^ s * 2 ^ (s + t) / (s : ℝ)) := by
  classical
  dsimp only
  let hread u := productFiber_restriction_each_bijective D selected hselected u
  let lin (u : Word t) := coordinateParityLinear D (selected u) (hread u)
  have hLin (u : Word t) : (lin u : _ → _) = parityCoordinateMap D (selected u) (hread u) :=
    coordinateParityLinear_apply D (selected u) (hread u)
  have hRun (u : Word t) :
      ∃ n, ∃ c : LinearXorCircuit {r // selected u r} {r // ¬selected u r} n,
        ∀ x, c.evaluate x = parityCoordinateMap D (selected u) (hread u) x := by
    rw [← hLin u]
    exact finiteLinearMap_xorCircuit_exists (lin u)
  refine ⟨productFiber_parityComplexity_le D selected hread hRun, ?_⟩
  intro hs
  have hSize (u : Word t) :
      Fintype.card {r : Word s // ¬selected u r} + Fintype.card {r : Word s // selected u r} = 2 ^ s := by
    have h := Fintype.card_congr (Equiv.sumCompl (selected u))
    simpa [Fintype.card_sum, add_comm] using h
  have hBound (u : Word t) :
      (xorGateComplexity (parityCoordinateMap D (selected u) (hread u)) : ℝ) ≤
        ((2 : ℝ) ^ s) ^ 2 / s := by
    rw [← hLin u]
    exact finiteLinearMap_xorGateComplexity_le_fiber (lin u) hs (hSize u)
  push_cast
  calc
    _ ≤ ∑ _u : Word t, ((2 : ℝ) ^ s) ^ 2 / s := Finset.sum_le_sum fun u _ => hBound u
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_add]
      ring

/-- The actual truncated polar code has a block-diagonal projection at every
valid information set, with the printed direct-sum parity complexity bound. -/
theorem truncatedPolar_systematic_fiber_complexity {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred (goodPrefix p)] [DecidablePred (truncatedInformation p)]
    (S : Word s × Word t → Prop)
    (hS : Function.Bijective ((coordinateRead S).comp
      (polarCodeInFiberCoordinates (truncatedInformation p)).subtype)) :
    let C := polarCodeInFiberCoordinates (truncatedInformation p)
    let D := LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin
    let selected (u : Word t) (r : Word s) := S (r,u)
    ∃ hRead : ∀ u, Function.Bijective ((coordinateRead (selected u)).comp D.subtype),
      (∀ x i, coordinateSystematicProjection C S hS x i =
        coordinateSystematicProjection D (selected i.2) (hRead i.2)
          (fun r => x (r,i.2)) i.1) ∧
      (let costs := ∑ u : Word t, xorGateComplexity (parityCoordinateMap D (selected u) (hRead u))
       xorGateComplexity (parityCoordinateMap C S hS) ≤ costs ∧
         (12 ≤ s → (costs : ℝ) ≤ (2 : ℝ) ^ s * 2 ^ (s + t) / (s : ℝ))) := by
  classical
  generalize hC : polarCodeInFiberCoordinates (truncatedInformation p) = C at hS ⊢
  rw [← truncated_productFiber_submodule_eq p] at hC
  subst C
  let D := LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin
  let selected (u : Word t) (r : Word s) := S (r,u)
  let hFiber : Function.Bijective ((coordinateRead (fun w : Word s × Word t => selected w.2 w.1)).comp
      (productFiberCode D).subtype) := hS
  let hRead := productFiber_restriction_each_bijective D selected hFiber
  exact ⟨hRead, productFiber_systematic_projection D selected hRead,
    productFiber_parityComplexity_bound D selected hFiber⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
