import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.Canonical

/-! Kronecker splitting of the systematic transform along an arbitrary prefix. -/

open Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Prefix and suffix coordinates enumerate exactly the words of the split length. -/
def joinWords (s t : ℕ) : Word s × Word t ≃ Word (s + t) where
  toFun a := Fin.append a.1 a.2
  invFun w := (fun i => w (Fin.castAdd t i), fun i => w (Fin.natAdd s i))
  left_inv a := by
    apply Prod.ext <;> funext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv w := Fin.append_castAdd_natAdd

theorem upper_split (s t : ℕ) :
    (upper (s + t)).submatrix (joinWords s t) (joinWords s t) = upper s ⊗ₖ upper t := by
  classical
  ext x y
  have order : joinWords s t x ≤ joinWords s t y ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2 := by
    constructor
    · intro h
      exact ⟨fun i => by simpa [joinWords] using h (Fin.castAdd t i),
        fun i => by simpa [joinWords] using h (Fin.natAdd s i)⟩
    · rintro ⟨hl, hr⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [joinWords] using hl j
      · simpa [joinWords] using hr j
  simp [Matrix.submatrix_apply, upper_entry, order]
  by_cases h₁ : x.1 ≤ y.1 <;> by_cases h₂ : x.2 ≤ y.2 <;> simp [h₁, h₂]

section Blocks

variable {A B : Type*} [DecidableEq A]

/-- A block diagonal matrix whose first coordinate specifies the block. -/
def prefixDiagonal (C : A → Matrix B B (ZMod 2)) : Matrix (A × B) (A × B) (ZMod 2) :=
  reindex (Equiv.prodComm B A) (Equiv.prodComm B A) (Matrix.blockDiagonal C)

theorem prefixDiagonal_entry (C : A → Matrix B B (ZMod 2)) (x y : A × B) :
    prefixDiagonal C x y = if x.1 = y.1 then C x.1 x.2 y.2 else 0 := rfl

theorem prefixDiagonal_mul [Fintype A] [Fintype B] (C D : A → Matrix B B (ZMod 2)) :
    prefixDiagonal C * prefixDiagonal D = prefixDiagonal (fun a => C a * D a) := by
  simp only [prefixDiagonal, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal_mul]

theorem prefixDiagonal_const (C : Matrix B B (ZMod 2)) :
    prefixDiagonal (fun _ : A => C) = (1 : Matrix A A (ZMod 2)) ⊗ₖ C := by
  exact (Matrix.one_kronecker _).symm

theorem prefixConjugation [Fintype A] [Fintype B] [DecidableEq B] (U : Matrix A A (ZMod 2))
    (V : Matrix B B (ZMod 2)) (D : A → Matrix B B (ZMod 2)) :
    (U ⊗ₖ V) * prefixDiagonal D * (U ⊗ₖ V) =
      (U ⊗ₖ (1 : Matrix B B (ZMod 2))) *
        prefixDiagonal (fun a => V * D a * V) *
        (U ⊗ₖ (1 : Matrix B B (ZMod 2))) := by
  let outer := U ⊗ₖ (1 : Matrix B B (ZMod 2))
  let inner := (1 : Matrix A A (ZMod 2)) ⊗ₖ V
  have h₁ : outer * inner = U ⊗ₖ V := by
    simp [outer, inner, ← Matrix.mul_kronecker_mul]
  have h₂ : inner * outer = U ⊗ₖ V := by
    simp [outer, inner, ← Matrix.mul_kronecker_mul]
  have hmid : inner * prefixDiagonal D * inner =
      prefixDiagonal (fun a => V * D a * V) := by
    simp only [inner, ← prefixDiagonal_const, prefixDiagonal_mul]
  calc
    (U ⊗ₖ V) * prefixDiagonal D * (U ⊗ₖ V) =
        (outer * inner) * prefixDiagonal D * (inner * outer) := by rw [h₁, h₂]
    _ = outer * (inner * prefixDiagonal D * inner) * outer := by
      simp only [Matrix.mul_assoc]
    _ = outer * prefixDiagonal (fun a => V * D a * V) * outer := by rw [hmid]

end Blocks

/-- Restrict the information coordinates to the fixed prefix. -/
def suffixSlice {s t : ℕ} (p : Word (s + t) → Prop) (w : Word s) (u : Word t) : Prop :=
  p (joinWords s t (w, u))

instance suffixSliceDecidable {s t : ℕ} (p : Word (s + t) → Prop) [DecidablePred p]
    (w : Word s) : DecidablePred (suffixSlice p w) := fun u => ‹DecidablePred p› _

theorem indicatorDiagonal_split {s t : ℕ} (p : Word (s + t) → Prop) [DecidablePred p] :
    (indicatorDiagonal p).submatrix (joinWords s t) (joinWords s t) =
      prefixDiagonal (fun w => indicatorDiagonal (suffixSlice p w)) := by
  classical
  ext x y
  rw [Matrix.submatrix_apply, prefixDiagonal_entry]
  by_cases hx : x.1 = y.1 <;> by_cases hy : x.2 = y.2
  · have he : x = y := Prod.ext hx hy
    subst y
    simp [indicatorDiagonal, suffixSlice]
  all_goals
    have he : x ≠ y := by intro h; subst y; contradiction
    have hj : joinWords s t x ≠ joinWords s t y := (joinWords s t).injective.ne he
    simp [indicatorDiagonal, Matrix.diagonal_apply_ne, hj, hx, hy]

/-- Proposition 1(b) in the prefix-suffix enumeration of the row and column indices. -/
theorem canonicalProjection_prefix_split {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] (closed : ∀ x y : Word (s + t), x ≤ y → p x → p y) :
    (canonicalProjection (upper (s + t)) p).submatrix (joinWords s t) (joinWords s t) =
      (upper s ⊗ₖ (1 : Matrix (Word t) (Word t) (ZMod 2))) *
        prefixDiagonal (fun w => upper t * indicatorDiagonal (suffixSlice p w) * upper t) *
        (upper s ⊗ₖ (1 : Matrix (Word t) (Word t) (ZMod 2))) := by
  rw [upper_canonicalProjection p closed, ← Matrix.submatrix_mul_equiv _ _ _ (joinWords s t) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (joinWords s t) _, upper_split, indicatorDiagonal_split]
  exact prefixConjugation _ _ _

theorem pure_prefix_identity {s t : ℕ} (p : Word (s + t) → Prop) [DecidablePred p]
    (w : Word s) (h : ∀ u, suffixSlice p w u) :
    upper t * indicatorDiagonal (suffixSlice p w) * upper t = 1 := by
  have hi : indicatorDiagonal (suffixSlice p w) = 1 := by
    simp [indicatorDiagonal, h, Matrix.diagonal_one]
  rw [hi, mul_one, upper_involutive]

theorem pure_prefix_zero {s t : ℕ} (p : Word (s + t) → Prop) [DecidablePred p]
    (w : Word s) (h : ∀ u, ¬suffixSlice p w u) :
    upper t * indicatorDiagonal (suffixSlice p w) * upper t = 0 := by
  have hi : indicatorDiagonal (suffixSlice p w) = 0 := by
    simp [indicatorDiagonal, h]
  rw [hi, mul_zero, zero_mul]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
