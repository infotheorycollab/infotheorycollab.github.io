import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelCoordinateTail

/-! Dimensions and nesting of coordinate-supported subspaces and kernel row tails. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem kernelCoordinateSpace_le_iff {F I : Type*} [Field F] {S T : Finset I} :
    kernelCoordinateSpace (F := F) id S ≤ kernelCoordinateSpace id T ↔ S ⊆ T := by
  classical
  constructor
  · intro h i hi
    let v (j : I) : F := if j = i then 1 else 0
    have hIn : v ∈ kernelCoordinateSpace (F := F) id S := by
      intro j hj
      have hne : j ≠ i := fun he => hj (he.symm ▸ hi)
      exact ite_eq_right hne
    by_contra hNot
    have hZero := h hIn i hNot
    simp [v] at hZero
  · intro h v hv j hj
    exact hv j (fun hS => hj (h hS))

theorem kernelCoordinateSpace_rank {F I : Type*} [Field F] (S : Finset I) :
    Module.finrank F (kernelCoordinateSpace (F := F) id S) = S.card := by
  classical
  let f : kernelCoordinateSpace (F := F) id S →ₗ[F] (↥S → F) :=
    { toFun := fun v j => v.val j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hI : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ S
    · exact congrFun h (⟨j, hj⟩ : ↥S)
    · exact (v.property j hj).trans (w.property j hj).symm
  have hS : Function.Surjective f := by
    intro y
    let v (j : I) : F := if hj : j ∈ S then y ⟨j, hj⟩ else 0
    have hMem : v ∈ kernelCoordinateSpace (F := F) id S := by
      intro j hj
      exact dite_eq_right hj
    refine ⟨⟨v, hMem⟩, funext fun j => ?_⟩
    change v j.val = y j
    simp [v, j.property]
  rw [(LinearEquiv.ofBijective f ⟨hI, hS⟩).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem kernelCoordinateSpace_empty {F I : Type*} [Field F] :
    kernelCoordinateSpace (F := F) id (∅ : Finset I) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  funext j
  exact hv j (Finset.notMem_empty j)

theorem kernelFullTailReceive_range_span {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : ℕ) :
    (kernelFullTailReceive G i).range =
      Submodule.span F (Set.range fun r : KernelTailCoordinates l i => fun j => G r.val j) := by
  rw [kernelFullTailReceive, Matrix.range_mulVecLin]
  rfl

theorem kernelFullTailReceive_range_succ {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : Fin l) :
    (kernelFullTailReceive G i.val).range =
      (kernelFullTailReceive G (i.val + 1)).range ⊔ Submodule.span F {G i} := by
  rw [kernelFullTailReceive_range_span, kernelFullTailReceive_range_span]
  have he : (Set.range fun r : KernelTailCoordinates l i.val => fun j => G r.val j) =
      insert (G i) (Set.range fun r : KernelTailCoordinates l (i.val + 1) => fun j => G r.val j) := by
    ext v
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r.val = i
      · exact Or.inl (congrArg (fun j : Fin l => G j) hr)
      · have h : i.val + 1 ≤ r.val.val := by
          have hn : r.val.val ≠ i.val := fun he => hr (Fin.ext he)
          have := r.property
          omega
        exact Or.inr ⟨⟨r.val, h⟩, rfl⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨⟨i, le_rfl⟩, rfl⟩
      · exact ⟨⟨r.val, (Nat.le_succ _).trans r.property⟩, rfl⟩
  rw [he, Submodule.span_insert, sup_comm]

theorem kernelFullTailReceive_range_antitone {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) : Antitone (fun i => (kernelFullTailReceive G i).range) := by
  intro i j hij
  change (kernelFullTailReceive G j).range ≤ (kernelFullTailReceive G i).range
  simp only [kernelFullTailReceive, Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨r, rfl⟩
  exact ⟨⟨r.val, hij.trans r.property⟩, rfl⟩

private theorem kernelFullTailReceive_injective {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (i : ℕ) :
    Function.Injective (kernelFullTailReceive G i) := by
  classical
  let pad (x : KernelTailCoordinates l i → F) (j : Fin l) := if h : i ≤ j.val then x ⟨j, h⟩ else 0
  have hEval (x : KernelTailCoordinates l i → F) : G.transpose *ᵥ pad x = kernelFullTailReceive G i x := by
    funext j
    change (∑ r : Fin l, G r j * pad x r) = ∑ r : KernelTailCoordinates l i, G r.val j * x r
    calc
      _ = ∑ r ∈ Finset.univ.filter (fun r : Fin l => i ≤ r.val), G r j * pad x r := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _
        by_cases h : i ≤ r.val <;> simp [pad, h]
      _ = ∑ r : KernelTailCoordinates l i, G r.val j * pad x r.val := by
        rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        simp [pad, r.property]
  have hFull : Function.Injective G.transpose.mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  intro x y h
  have hPad : pad x = pad y := hFull (by rw [hEval, hEval, h])
  funext r
  simpa [pad, r.property] using congrFun hPad r.val

theorem kernelFullTailReceive_rank {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (i : ℕ) :
    Module.finrank F (kernelFullTailReceive G i).range = l - i := by
  rw [LinearMap.finrank_range_of_inj (kernelFullTailReceive_injective G hG i),
    Module.finrank_fintype_fun_eq_card, kernelTailCoordinates_card]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
