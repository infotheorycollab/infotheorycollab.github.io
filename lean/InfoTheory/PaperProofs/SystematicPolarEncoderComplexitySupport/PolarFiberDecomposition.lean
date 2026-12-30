import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarFiberComparison
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberCoordinateBasis

/-! Select the actual retained rows inside any original polar information set. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Every information set contains the printed number of coordinates
that form independent information sets in the retained outer fibers. -/
theorem polarFiber_actual_selection {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (goodPrefix p)] (S : Word s × Word t → Prop)
    (hS : Function.Bijective ((coordinateRead S).comp (polarCodeInFiberCoordinates p).subtype)) :
    (by
      classical
      exact ∃ selected : Word t → Word s → Prop,
        (∀ w, selected w.2 w.1 → S w) ∧
        (∀ u, Function.Bijective ((coordinateRead (selected u)).comp
          (LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin).subtype)) ∧
        Nat.card {w : Word s × Word t // selected w.2 w.1} =
          Fintype.card {w // goodPrefix p w} * 2 ^ t) := by
  classical
  let sel (w : Word (s + t)) := S ((joinWords s t).symm w)
  let C := polarCodeInFiberCoordinates p
  let e := joinWords s t
  have hComp (x : Word (s + t) → ZMod 2) (hx : x ∈ Set.range (polarGenerator p).mulVec) : x ∘ e ∈ C := by
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, ?_⟩
    change ((polarGenerator p).submatrix e (Equiv.refl _)) *ᵥ a = x ∘ e
    rw [Matrix.submatrix_mulVec_equiv]
    simp only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, ha]
  have hInfo : ∀ a ∈ Set.range (polarGenerator p).mulVec, ∀ b ∈ Set.range (polarGenerator p).mulVec,
      (∀ w, sel w → a w = b w) → a = b := by
    intro a ha b hb h
    let A : C := ⟨a ∘ e, hComp a ha⟩
    let B : C := ⟨b ∘ e, hComp b hb⟩
    have hRead : (coordinateRead S).comp C.subtype A = (coordinateRead S).comp C.subtype B := by
      funext w
      change a (e w.val) = b (e w.val)
      apply h
      simpa only [sel, e, Equiv.symm_apply_apply] using w.property
    have hEq := congrArg Subtype.val (hS.injective hRead)
    funext w
    obtain ⟨z,rfl⟩ := e.surjective w
    exact congrFun hEq z
  choose rows hRows using fun u => polar_fiber_information_basis p sel hInfo u
  let row (u : Word t) : Fin (Fintype.card {w // goodPrefix p w}) ↪ Word s :=
    (rows u).trans (Function.Embedding.subtype _)
  let selected (u : Word t) (r : Word s) := r ∈ Set.range (row u)
  refine ⟨selected, ?_, ?_, ?_⟩
  · rintro ⟨r,u⟩ ⟨i,hi⟩
    change row u i = r at hi
    rw [← hi]
    change S ((rows u i).val, u)
    simpa only [sel, Equiv.symm_apply_apply] using (rows u i).property
  · intro u
    exact matrix_row_basis_informationSet (polarGenerator (goodPrefix p)) (row u) (hRows u)
  · let eS : {w : Word s × Word t // selected w.2 w.1} ≃
        (Σ u : Word t, {r : Word s // selected u r}) := {
      toFun w := ⟨w.val.2,⟨w.val.1,w.property⟩⟩
      invFun w := ⟨(w.2.val,w.1),w.2.property⟩
      left_inv w := by cases w; rfl
      right_inv w := by cases w; rfl
    }
    have hSize (u : Word t) : Fintype.card {r : Word s // selected u r} =
        Fintype.card {w // goodPrefix p w} := by
      have he := Fintype.card_congr (Equiv.ofInjective (row u) (row u).injective).symm
      simpa only [Fintype.card_fin] using he
    have hSigma : Fintype.card (Σ u : Word t, {r : Word s // selected u r}) =
        Fintype.card {w // goodPrefix p w} * 2 ^ t := by
      rw [Fintype.card_sigma]
      simp only [hSize, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, mul_comm, Nat.cast_id]
    rw [Nat.card_congr eS, Nat.card_eq_fintype_card]
    exact hSigma

/-- Multiplying the printed mixed-prefix density by the blocklength
recovers the exact number of coordinates in mixed prefixes. -/
theorem polarFiber_mixedDensity_coordinate_count {s t : ℕ} (p : Word (s + t) → Prop) :
    (mixedCount p s : ℚ) * 2 ^ t = mixedDensity p s * 2 ^ (s + t) := by
  rw [mixedDensity, pow_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ s ≠ 0)]

/-- Parts (b)(1) and (b)(2) for the same coordinates selected from the
original information set. The comparison tracks both codimension bounds
and the action of the block-diagonal map on all ambient inputs. -/
theorem polarFiber_actual_decomposition {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (goodPrefix p)] (S : Word s × Word t → Prop)
    (hS : Function.Bijective ((coordinateRead S).comp (polarCodeInFiberCoordinates p).subtype)) :
    (by
      classical
      exact
        let outer := LinearMap.range (polarGenerator (goodPrefix p)).mulVecLin
        let P := coordinateSystematicProjection (polarCodeInFiberCoordinates p) S hS
        ∃ selected : Word t → Word s → Prop,
          ∃ hRead : ∀ u, Function.Bijective ((coordinateRead (selected u)).comp outer.subtype),
            let T (w : Word s × Word t) := selected w.2 w.1
            let B := coordinateSystematicProjection (productFiberCode outer) T
              (productFiber_restriction_bijective outer selected hRead)
            let loss := Module.finrank (ZMod 2) (polarCodeInFiberCoordinates
              (fun w => p w ∧ ¬truncatedInformation p w))
            (∀ w, T w → S w) ∧
            Nat.card {w // T w} = Fintype.card {w // goodPrefix p w} * 2 ^ t ∧
            (∀ x i, B x i = coordinateSystematicProjection outer (selected i.2) (hRead i.2)
              (fun r => x (r,i.2)) i.1) ∧
            Module.finrank (ZMod 2) (LinearMap.range (P - B)) ≤ loss ∧
            (loss : ℚ) ≤ mixedDensity p s * 2 ^ (s + t)) := by
  classical
  obtain ⟨selected,hSub,hRead,hSize⟩ := polarFiber_actual_selection p S hS
  refine ⟨selected,hRead,hSub,hSize,?_,?_,?_⟩
  · exact productFiber_systematic_projection _ selected hRead
  · rw [← polarFiber_mixedSpan_dimension p]
    exact (polarFiber_projection_rank_bound p S selected hRead hSub hS).1
  · rw [← polarFiber_mixedDensity_coordinate_count, ← polarFiber_mixedSpan_dimension p]
    exact_mod_cast (polarFiber_projection_rank_bound p S selected hRead hSub hS).2

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
