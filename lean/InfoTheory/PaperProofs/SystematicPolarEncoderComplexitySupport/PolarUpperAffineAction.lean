import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarAffineCode
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.UpperAffineDecomposition

/-! The action of all upper-affine permutations on the polar generator code. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private def boolBinaryEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by
    have h : x = 0 ∨ x = 1 := by
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases h with rfl | rfl <;> decide

private def wordBinaryEquiv (m : ℕ) : Word m ≃ (Fin m → ZMod 2) :=
  Equiv.piCongrRight fun _ => boolBinaryEquiv

/-- The actual word permutation induced by a binary upper-affine map. -/
noncomputable def upperAffineWordPerm {m : ℕ} (A : UpperAffineParameters m) : Word m ≃ Word m :=
  (wordBinaryEquiv m).trans ((Equiv.ofBijective (upperAffineEvaluation A)
    (upperAffineEvaluation_bijective A)).trans (wordBinaryEquiv m).symm)

private def wordMove {m : ℕ} : UpperAffineMove m → Word m → Word m
  | .identity => id
  | .translate i => translatePolarBit i
  | .transvect i j _ => transvectPolarBit i j

private theorem boolBinaryEquiv_not (b : Bool) :
    boolBinaryEquiv (!b) = boolBinaryEquiv b + 1 := by cases b <;> decide

private theorem wordTranslate_binary {m : ℕ} (i : Fin m) (w : Word m) :
    (UpperAffineMove.translate i).apply (wordBinaryEquiv m w) =
      wordBinaryEquiv m (translatePolarBit i w) := by
  funext k
  by_cases hk : k = i
  · subst k
    change Function.update (wordBinaryEquiv m w) i ((wordBinaryEquiv m w) i + 1) i =
      boolBinaryEquiv (translatePolarBit i w i)
    simp only [Function.update_self, translatePolarBit, boolBinaryEquiv_not]
    rfl
  · change Function.update (wordBinaryEquiv m w) i ((wordBinaryEquiv m w) i + 1) k =
      boolBinaryEquiv (translatePolarBit i w k)
    rw [Function.update_of_ne hk, translatePolarBit, Function.update_of_ne hk]
    rfl

private theorem wordMove_binary {m : ℕ} (op : UpperAffineMove m) (w : Word m) :
    op.apply (wordBinaryEquiv m w) = wordBinaryEquiv m (wordMove op w) := by
  cases op with
  | identity => rfl
  | translate i => exact wordTranslate_binary i w
  | transvect i j hij =>
    funext k
    cases hj : w j
    · change Function.update (wordBinaryEquiv m w) i
        ((wordBinaryEquiv m w) i + boolBinaryEquiv (w j)) k =
        boolBinaryEquiv (transvectPolarBit i j w k)
      have hb : boolBinaryEquiv (w j) = 0 := by rw [hj]; rfl
      have hv : transvectPolarBit i j w = w := by simp [transvectPolarBit, hj]
      rw [hb, add_zero, hv]
      change Function.update (wordBinaryEquiv m w) i
        ((wordBinaryEquiv m w) i) k = (wordBinaryEquiv m w) k
      rw [Function.update_eq_self]
    · have hb : boolBinaryEquiv (w j) = 1 := by rw [hj]; rfl
      have hp := congrFun (wordTranslate_binary i w) k
      change Function.update (wordBinaryEquiv m w) i ((wordBinaryEquiv m w) i + 1) k =
        boolBinaryEquiv (translatePolarBit i w k) at hp
      change Function.update (wordBinaryEquiv m w) i
        ((wordBinaryEquiv m w) i + boolBinaryEquiv (w j)) k =
        boolBinaryEquiv (transvectPolarBit i j w k)
      have hv : transvectPolarBit i j w = translatePolarBit i w := by simp [transvectPolarBit, hj]
      rw [hb, hv]
      exact hp

private theorem fold_wordMove_binary {m : ℕ} (l : List (UpperAffineMove m)) (w : Word m) :
    l.foldl (fun x op => op.apply x) (wordBinaryEquiv m w) =
      wordBinaryEquiv m (l.foldl (fun x op => wordMove op x) w) := by
  induction l generalizing w with
  | nil => rfl
  | cons op l ih =>
    simp only [List.foldl_cons, wordMove_binary]
    exact ih (wordMove op w)

private theorem pullback_fold_wordMove {m : ℕ} {p : Word m → Prop} [DecidablePred p]
    (upward : ∀ v w : Word m, v ≤ w → p v → p w)
    (shift : ∀ (v : Word m) (i j : Fin m), i < j → v i = false → v j = true →
      p v → p (Function.update (Function.update v i true) j false))
    (l : List (UpperAffineMove m)) {x : Word m → ZMod 2}
    (hx : x ∈ LinearMap.range (polarGenerator p).mulVecLin) :
    (fun w => x (l.foldl (fun z op => wordMove op z) w)) ∈ LinearMap.range (polarGenerator p).mulVecLin := by
  induction l with
  | nil => exact hx
  | cons op l ih =>
    change (fun w => x (l.foldl (fun z op => wordMove op z) (wordMove op w))) ∈
      LinearMap.range (polarGenerator p).mulVecLin
    cases op with
    | identity => exact ih
    | translate i => exact polarCode_translate upward i ih
    | transvect i j hij => exact polarCode_transvect upward shift i j hij ih

/-- The full upper-affine permutation and its inverse are code automorphisms
when the information set has the coordinate and rightward-shift closure. -/
theorem polarCode_upperAffine_invariant {m : ℕ} {p : Word m → Prop} [DecidablePred p]
    (upward : ∀ v w : Word m, v ≤ w → p v → p w)
    (shift : ∀ (v : Word m) (i j : Fin m), i < j → v i = false → v j = true →
      p v → p (Function.update (Function.update v i true) j false))
    (A : UpperAffineParameters m) (x : Word m → ZMod 2)
    (hx : x ∈ LinearMap.range (polarGenerator p).mulVecLin) :
    x ∘ upperAffineWordPerm A ∈ LinearMap.range (polarGenerator p).mulVecLin ∧
      x ∘ (upperAffineWordPerm A).symm ∈ LinearMap.range (polarGenerator p).mulVecLin := by
  classical
  let σ := upperAffineWordPerm A
  let C := LinearMap.range (polarGenerator p).mulVecLin
  obtain ⟨l, hl⟩ := upperAffineEvaluation_decomposition A
  have hs (w : Word m) : σ w = l.foldl (fun z op => wordMove op z) w := by
    apply (wordBinaryEquiv m).injective
    change (wordBinaryEquiv m) ((wordBinaryEquiv m).symm (upperAffineEvaluation A (wordBinaryEquiv m w))) = _
    rw [Equiv.apply_symm_apply, ← hl, fold_wordMove_binary]
  have hp (u : Word m → ZMod 2) (hu : u ∈ C) : u ∘ σ ∈ C := by
    simpa only [Function.comp_def, hs] using pullback_fold_wordMove upward shift l hu
  refine ⟨hp x hx, ?_⟩
  let perm (u : C) : C := ⟨u.val ∘ σ, hp u.val u.property⟩
  have hinj : Function.Injective perm := by
    intro u v h
    apply Subtype.ext
    funext w
    simpa [perm] using congrFun (congrArg Subtype.val h) (σ.symm w)
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj (⟨x,hx⟩ : C)
  have hword : x ∘ σ.symm = y.val := by
    funext w
    simpa [perm] using (congrFun (congrArg Subtype.val hy) (σ.symm w)).symm
  exact hword.symm ▸ y.property

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
