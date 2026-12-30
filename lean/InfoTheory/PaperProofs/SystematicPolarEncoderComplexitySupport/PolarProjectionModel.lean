import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarCanonicalInformation
import Mathlib.Algebra.Field.ZMod

/-! Equivalence of the polar matrix projector and the coordinate-systematic codeword projection. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem canonicalProjection_mulVec_read {m : ℕ} (M : Matrix (Word m) (Word m) (ZMod 2))
    (p : Word m → Prop) [DecidablePred p] (x : Word m → ZMod 2) :
    canonicalProjection M p *ᵥ x = systematicGenerator M p *ᵥ coordinateRead p x := by
  classical
  funext i
  let term : Word m → ZMod 2 := fun w => canonicalProjection M p i w * x w
  change (∑ w, term w) = ∑ w : {w // p w}, systematicGenerator M p i w * x w.val
  calc
    _ = ∑ w ∈ Finset.univ.filter p, term w := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : p w <;> simp [term, canonicalProjection, hw]
    _ = ∑ w : {w // p w}, term w.val := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      simp [term, canonicalProjection, w.property]

/-- Both descriptions of the canonical projection give exactly the same
ambient codeword on every input. -/
theorem polarCanonical_projection_eq {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (upward : ∀ x y : Word m, x ≤ y → p x → p y) (x : Word m → ZMod 2) :
    coordinateSystematicProjection (LinearMap.range (polarGenerator p).mulVecLin) p
      (polarCanonical_information_bijective p upward) x = canonicalProjection (upper m) p *ᵥ x := by
  classical
  let G := polarGenerator p
  let A := (upper m).toBlock p p
  let C := LinearMap.range G.mulVecLin
  let e := LinearEquiv.ofBijective ((coordinateRead p).comp C.subtype)
    (polarCanonical_information_bijective p upward)
  have hA : A * A = 1 :=
    selectedBlock_involutive (upper m) p (upper_involutive m) (upper_zero_outside upward)
  let coeff := A *ᵥ coordinateRead p x
  let word : C := ⟨G *ᵥ coeff, ⟨coeff, rfl⟩⟩
  have hword : e.symm (coordinateRead p x) = word := by
    apply e.injective
    rw [e.apply_symm_apply]
    change coordinateRead p x = A *ᵥ (A *ᵥ coordinateRead p x)
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  calc
    _ = G *ᵥ (A *ᵥ coordinateRead p x) := congrArg Subtype.val hword
    _ = systematicGenerator (upper m) p *ᵥ coordinateRead p x := by
      rw [Matrix.mulVec_mulVec]
      unfold systematicGenerator
      change _ = (G * A⁻¹) *ᵥ coordinateRead p x
      rw [Matrix.inv_eq_right_inv hA]
    _ = _ := (canonicalProjection_mulVec_read _ p x).symm

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
