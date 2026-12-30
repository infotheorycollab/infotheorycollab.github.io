import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrefixSplit

/-! The finite tensor factorization of a truncated-prefix systematic encoder. -/

open Matrix
open scoped Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The depth-s Rate-1 prefixes. -/
def goodPrefix {s t : ℕ} (p : Word (s + t) → Prop) (w : Word s) : Prop :=
  ∀ u : Word t, p (joinWords s t (w, u))

/-- The subcode freezes all coordinates except suffixes of Rate-1 prefixes. -/
def truncatedInformation {s t : ℕ} (p : Word (s + t) → Prop) (v : Word (s + t)) : Prop :=
  goodPrefix p ((joinWords s t).symm v).1

theorem goodPrefix_upward {s t : ℕ} {p : Word (s + t) → Prop}
    (closed : ∀ x y : Word (s + t), x ≤ y → p x → p y) :
    ∀ w w' : Word s, w ≤ w' → goodPrefix p w → goodPrefix p w' := by
  intro w w' hw h u
  apply closed _ _ _ (h u)
  intro i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simpa [joinWords] using hw k
  · simp [joinWords]

theorem truncatedInformation_subset {s t : ℕ} {p : Word (s + t) → Prop}
    {v : Word (s + t)} (hv : truncatedInformation p v) : p v := by
  simpa using hv ((joinWords s t).symm v).2

theorem truncatedInformation_upward {s t : ℕ} {p : Word (s + t) → Prop}
    (closed : ∀ x y : Word (s + t), x ≤ y → p x → p y) :
    ∀ x y : Word (s + t), x ≤ y → truncatedInformation p x → truncatedInformation p y := by
  intro x y hxy hx
  exact goodPrefix_upward closed _ _ (fun i => hxy (Fin.castAdd t i)) hx

/-- Index every retained generator column by its Rate-1 prefix and its suffix. -/
def truncatedColumns {s t : ℕ} (p : Word (s + t) → Prop) :
    ({w : Word s // goodPrefix p w} × Word t) ≃ {v : Word (s + t) // truncatedInformation p v} where
  toFun u := ⟨joinWords s t (u.1.val,u.2), by
    simpa [truncatedInformation] using u.1.property⟩
  invFun v := (⟨((joinWords s t).symm v.val).1, v.property⟩, ((joinWords s t).symm v.val).2)
  left_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp
  right_inv v := by
    apply Subtype.ext
    simp

theorem truncatedGenerator_tensor {s t : ℕ} (p : Word (s + t) → Prop) :
    (upper (s + t)).submatrix (joinWords s t)
        (fun u => (truncatedColumns p u).val) =
      ((upper s).submatrix id (Subtype.val : {w : Word s // goodPrefix p w} → Word s)) ⊗ₖ upper t := by
  ext x y
  exact congrFun (congrFun (upper_split s t) x) (y.1.val,y.2)

private theorem tensor_range_suffix_full {α β : Type*} [Fintype β] {t : ℕ}
    (A : Matrix α β (ZMod 2)) :
    Set.range ((A ⊗ₖ upper t).mulVec) =
      Set.range ((A ⊗ₖ (1 : Matrix (Word t) (Word t) (ZMod 2))).mulVec) := by
  classical
  let L := A ⊗ₖ (1 : Matrix (Word t) (Word t) (ZMod 2))
  let R := (1 : Matrix β β (ZMod 2)) ⊗ₖ upper t
  have h := show L * R = A ⊗ₖ upper t by
    simp [L, R, ← Matrix.mul_kronecker_mul]
  have hR : R * R = 1 := by
    simp [R, ← Matrix.mul_kronecker_mul, upper_involutive]
  rw [← h]
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨R *ᵥ x, Matrix.mulVec_mulVec _ _ _⟩
  · rintro ⟨x,rfl⟩
    refine ⟨R *ᵥ x, ?_⟩
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x R R, hR, Matrix.one_mulVec]

/-- The actual truncated generator column space is the tensor product of
the outer polar code with the full suffix space. -/
theorem truncatedCode_tensor_full {s t : ℕ} (p : Word (s + t) → Prop) [DecidablePred (goodPrefix p)] :
    Set.range (fun x => ((upper (s + t)).submatrix (joinWords s t)
        (fun u => (truncatedColumns p u).val)) *ᵥ x) =
      Set.range (fun x => (((upper s).submatrix id
          (Subtype.val : {w : Word s // goodPrefix p w} → Word s)) ⊗ₖ
        (1 : Matrix (Word t) (Word t) (ZMod 2))) *ᵥ x) := by
  rw [truncatedGenerator_tensor, tensor_range_suffix_full]

/-- The canonical projection in Theorem 3(a), in the prefix-suffix coordinates
of Proposition 1. The suffix wires need no gates after truncation. -/
theorem truncatedInformation_projection {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred (goodPrefix p)] [DecidablePred (truncatedInformation p)]
    (closed : ∀ x y : Word (s + t), x ≤ y → p x → p y) :
    (canonicalProjection (upper (s + t)) (truncatedInformation p)).submatrix
        (joinWords s t) (joinWords s t) =
      canonicalProjection (upper s) (goodPrefix p) ⊗ₖ
        (1 : Matrix (Word t) (Word t) (ZMod 2)) := by
  classical
  rw [canonicalProjection_prefix_split _ (truncatedInformation_upward closed),
    upper_canonicalProjection _ (goodPrefix_upward closed)]
  have hdiag : prefixDiagonal (fun w =>
      upper t * indicatorDiagonal (suffixSlice (truncatedInformation p) w) * upper t) =
      indicatorDiagonal (goodPrefix p) ⊗ₖ (1 : Matrix (Word t) (Word t) (ZMod 2)) := by
    ext x y
    rw [prefixDiagonal_entry]
    change _ = indicatorDiagonal (goodPrefix p) x.1 y.1 *
      (1 : Matrix (Word t) (Word t) (ZMod 2)) x.2 y.2
    by_cases h : x.1 = y.1
    · by_cases hg : goodPrefix p x.1
      · rw [pure_prefix_identity (truncatedInformation p) x.1 (fun u => by
          simpa [suffixSlice, truncatedInformation] using hg)]
        simp [indicatorDiagonal, h, h ▸ hg]
      · rw [pure_prefix_zero (truncatedInformation p) x.1 (fun u => by
          simpa [suffixSlice, truncatedInformation] using hg)]
        simp [indicatorDiagonal, h, h ▸ hg]
    · simp [indicatorDiagonal, h]
  rw [hdiag, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
