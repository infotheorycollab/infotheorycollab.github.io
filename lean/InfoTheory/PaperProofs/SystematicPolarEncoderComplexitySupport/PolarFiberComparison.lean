import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedProductFiber
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberMixedDimension

/-! The low-rank comparison of the original and product-fiber polar projections. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The original polar code, indexed by prefix and suffix coordinates. -/
noncomputable def polarCodeInFiberCoordinates {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] :
    Submodule (ZMod 2) (Word s × Word t → ZMod 2) :=
  LinearMap.range ((polarGenerator p).submatrix (joinWords s t) id).mulVecLin

/-- The truncated polar code is the product of its independent outer fibers. -/
theorem truncated_productFiber_submodule_eq {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred (goodPrefix p)] [DecidablePred (truncatedInformation p)] :
    productFiberCode (T := Word t) (LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin) =
      polarCodeInFiberCoordinates (truncatedInformation p) := by
  classical
  let e := truncatedColumns p
  have ht := truncatedCode_eq_productFibers p
  change Set.range (((polarGenerator (truncatedInformation p)).submatrix (joinWords s t) e).mulVec) = _ at ht
  apply SetLike.coe_injective
  rw [← ht]
  ext x
  constructor
  · rintro ⟨a, ha⟩
    rw [Matrix.submatrix_mulVec_equiv] at ha
    refine ⟨a ∘ e.symm, ?_⟩
    change ((polarGenerator (truncatedInformation p)).submatrix (joinWords s t) (Equiv.refl _)) *ᵥ
      (a ∘ e.symm) = x
    rw [Matrix.submatrix_mulVec_equiv]
    exact ha
  · rintro ⟨a, ha⟩
    refine ⟨a ∘ e, ?_⟩
    rw [Matrix.submatrix_mulVec_equiv]
    change ((polarGenerator (truncatedInformation p)).submatrix (joinWords s t) (Equiv.refl _)) *ᵥ a = x at ha
    rw [Matrix.submatrix_mulVec_equiv] at ha
    simpa [Function.comp_def] using ha

private theorem polarCodeInFiberCoordinates_mono {s t : ℕ} (p q : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ w, p w → q w) :
    polarCodeInFiberCoordinates p ≤ polarCodeInFiberCoordinates q := by
  rintro x ⟨a, ha⟩
  change ((polarGenerator p).submatrix (joinWords s t) (Equiv.refl _)) *ᵥ a = x at ha
  rw [Matrix.submatrix_mulVec_equiv] at ha
  have hx := polarGenerator_range_mono hpq (show (polarGenerator p) *ᵥ a ∈ Set.range (polarGenerator p).mulVec from ⟨a,rfl⟩)
  obtain ⟨b, hb⟩ := hx
  refine ⟨b, ?_⟩
  change ((polarGenerator q).submatrix (joinWords s t) (Equiv.refl _)) *ᵥ b = x
  rw [Matrix.submatrix_mulVec_equiv]
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, hb] using ha

private theorem polarCodeInFiberCoordinates_finrank {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] :
    Module.finrank (ZMod 2) (polarCodeInFiberCoordinates p) =
      Module.finrank (ZMod 2) (LinearMap.range (polarGenerator p).mulVecLin) := by
  exact Matrix.rank_submatrix (polarGenerator p) (joinWords s t) (Equiv.refl _)

/-- In the paper's coordinate convention the lost dimension is precisely
that of the span of the omitted generator columns, the printed mixed subspace. -/
theorem polarFiber_mixedSpan_dimension {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (goodPrefix p)] :
    (by
      classical
      exact Module.finrank (ZMod 2) (polarCodeInFiberCoordinates p) -
        Module.finrank (ZMod 2) (productFiberCode (T := Word t)
          (LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin)) =
        Module.finrank (ZMod 2) (polarCodeInFiberCoordinates
          (fun w => p w ∧ ¬truncatedInformation p w))) := by
  classical
  rw [truncated_productFiber_submodule_eq p, polarCodeInFiberCoordinates_finrank,
    polarCodeInFiberCoordinates_finrank, polarCodeInFiberCoordinates_finrank]
  exact truncation_finrank_loss_eq_omitted p

/-- The exact rank comparison of the actual original projection against
the independent systematic projection on the selected outer fibers. -/
theorem polarFiber_projection_rank_bound {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (goodPrefix p)] (S : Word s × Word t → Prop)
    (selected : Word t → Word s → Prop)
    (hselected : ∀ u, Function.Bijective ((coordinateRead (selected u)).comp
      (LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin).subtype))
    (hsub : ∀ w, selected w.2 w.1 → S w)
    (hS : Function.Bijective ((coordinateRead S).comp (polarCodeInFiberCoordinates p).subtype)) :
    let outer := LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin
    let P := coordinateSystematicProjection (polarCodeInFiberCoordinates p) S hS
    let T := fun w : Word s × Word t => selected w.2 w.1
    let B := coordinateSystematicProjection (productFiberCode outer) T
      (productFiber_restriction_bijective outer selected hselected)
    let loss := Module.finrank (ZMod 2) (polarCodeInFiberCoordinates p) -
      Module.finrank (ZMod 2) (productFiberCode (T := Word t) outer)
    Module.finrank (ZMod 2) (LinearMap.range (P - B)) ≤ loss ∧ loss ≤ mixedCount p s * 2 ^ t := by
  classical
  let C := polarCodeInFiberCoordinates p
  let D := productFiberCode (T := Word t) (LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin)
  let T := fun w : Word s × Word t => selected w.2 w.1
  have hD : D = polarCodeInFiberCoordinates (truncatedInformation p) := truncated_productFiber_submodule_eq p
  have hDC : D ≤ C := by
    rw [hD]
    exact polarCodeInFiberCoordinates_mono (truncatedInformation p) p (fun _ => truncatedInformation_subset)
  have h := nested_systematic_projection_rank_le C D S T hDC hsub hS
    (productFiber_restriction_bijective _ selected hselected)
  refine ⟨h, ?_⟩
  change Module.finrank (ZMod 2) (polarCodeInFiberCoordinates p) -
    Module.finrank (ZMod 2) D ≤ _
  rw [hD, polarCodeInFiberCoordinates_finrank, polarCodeInFiberCoordinates_finrank]
  exact truncation_finrank_loss_le p

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
