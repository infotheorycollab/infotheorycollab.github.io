import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberSystematicProjection
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberXorSubadditivity
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PermutationSystematicEncoder

/-! The actual systematic parity map of a fiber product is a direct sum of parity maps. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def fiberCoordinateEquiv {R T : Type*} (selected : T → R → Prop) :
    {w : R × T // selected w.2 w.1} ≃ (Σ t, {r : R // selected t r}) where
  toFun w := ⟨w.val.2, ⟨w.val.1, w.property⟩⟩
  invFun w := ⟨(w.2.val,w.1), w.2.property⟩
  left_inv w := by cases w; rfl
  right_inv w := by cases w; rfl

/-- The product code's minimum systematic XOR count is at most the sum of
the minima for its individual fiber parity maps. -/
theorem productFiber_parityComplexity_le {R T : Type*} [Fintype T]
    (D : Submodule (ZMod 2) (R → ZMod 2)) (selected : T → R → Prop)
    (hread : ∀ t, Function.Bijective ((coordinateRead (selected t)).comp D.subtype))
    (hCircuit : ∀ t, ∃ n,
      ∃ c : LinearXorCircuit {r // selected t r} {r // ¬selected t r} n,
        ∀ x, c.evaluate x = parityCoordinateMap D (selected t) (hread t) x) :
    xorGateComplexity
      (parityCoordinateMap (productFiberCode D) (fun j => selected j.2 j.1)
        (productFiber_restriction_bijective D selected hread)) ≤
      ∑ t, xorGateComplexity (parityCoordinateMap D (selected t) (hread t)) := by
  classical
  let S (j : R × T) := selected j.2 j.1
  let e := fiberCoordinateEquiv selected
  let g := fiberCoordinateEquiv (fun t r => ¬selected t r)
  let f := parityCoordinateMap (productFiberCode D) S (productFiber_restriction_bijective D selected hread)
  have hreindex := xorGateComplexity_reindex f e.symm g.symm
  change xorGateComplexity f ≤ _
  rw [← hreindex]
  have hblock :
      (fun x j => f (x ∘ e.symm.symm) (g.symm j)) =
        fun (x : (Σ t, {r : R // selected t r}) → ZMod 2) (j : Σ t, {r : R // ¬selected t r}) =>
          parityCoordinateMap D (selected j.1) (hread j.1) (fun i => x ⟨j.1,i⟩) j.2 := by
    funext x j
    change parityCoordinateMap (productFiberCode D) S
      (productFiber_restriction_bijective D selected hread) (x ∘ e) (g.symm j) = _
    unfold parityCoordinateMap
    rw [productFiber_systematic_projection D selected hread]
    rfl
  rw [hblock]
  exact xorGateComplexity_fiber_le (fun t => parityCoordinateMap D (selected t) (hread t)) hCircuit

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
