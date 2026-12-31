module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Elliptic
public import Mathlib.Algebra.Ring.Fin

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Elliptic
open Finset Module Relative
variable {F K E : Type*} [Field F] [Field K] [AddCommGroup E] {n : ℕ} [NeZero n]

abbrev Pair (n : ℕ) := Fin n ⊕ Fin n
def systematic (A : Fin n → Fin n → F) : Code F (Pair n) :=
  Submodule.span F (Set.range (sysRow A))

omit [NeZero n] in
theorem sys_mem (A : Fin n → Fin n → F) (i : Fin n) :
    sysRow A i ∈ systematic A := Submodule.subset_span ⟨i,rfl⟩

omit [NeZero n] in
theorem sys_exists (C : Code F (Pair n)) (hd : finrank F C = n) (hm : IsMDS C) :
    ∃ A, C = systematic A := by
  let T := univ.image (Sum.inl : Fin n → Pair n)
  have ht : T.card = finrank F C := by
    unfold T
    rw [card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_fin,hd]
  have hh : ∀ i : Fin n, ∃ x ∈ C, ∀ j, x (Sum.inl j) = (Pi.single i 1 : Fin n → F) j := by
    intro i
    obtain ⟨x,hx,he⟩ := hm.extend T ht (Sum.elim (Pi.single i 1) 0)
    exact ⟨x,hx,fun j => he _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩
  choose x hx he using hh
  let A := fun i j => x i (Sum.inr j)
  have ha : ∀ i, sysRow A i ∈ C := by
    intro i
    have h : sysRow A i = x i := by
      ext j
      cases j with
      | inl j => exact (he i j).symm
      | inr j => rfl
    rw [h];exact hx i
  have hsub : systematic A ≤ C := Submodule.span_le.mpr (Set.range_subset_iff.mpr ha)
  refine ⟨A,le_antisymm ?_ hsub⟩
  intro y hy
  let z := ∑ i, y (Sum.inl i) • sysRow A i
  have hz : z ∈ systematic A :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (sys_mem _ _)
  have heq : y-z = 0 := by
    by_contra hn
    apply (hm _ (C.sub_mem hy (hsub hz)) hn T ?_).ne ht
    intro t ht'
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht'
    simp [z,Finset.sum_apply,sysRow,Pi.single_apply]
  rwa [sub_eq_zero.mp heq]

omit [NeZero n] in
theorem scale_sys (A : Fin n → Fin n → F) (r s : Fin n → F)
    (hr : ∀ i, r i ≠ 0) (hs : ∀ j, s j ≠ 0) :
    ∃ w : Pair n → F, ∃ hw : ∀ i, w i ≠ 0,
      (systematic A).map (mono (Equiv.refl _) w hw).toLinearMap =
        systematic (fun i j => r i*A i j*s j) := by
  let w : Pair n → F := Sum.elim (fun i => (r i)⁻¹) s
  have hw : ∀ i, w i ≠ 0 := by
    rintro (i|j)
    · exact inv_ne_zero (hr i)
    · exact hs j
  let L := (mono (Equiv.refl _) w hw).toLinearMap
  let B := fun i j => r i*A i j*s j
  have he : ∀ i, r i • L (sysRow A i) = sysRow B i := by
    intro i
    ext j
    change r i * (w j * sysRow A i j) = _
    cases j with
    | inl j =>
      by_cases h : j = i
      · subst j;simp [sysRow,w,hr]
      simp [sysRow,w,h]
    | inr j =>
      change r i * (s j*A i j) = r i*A i j*s j
      ring
  refine ⟨w,hw,?_⟩
  change (systematic A).map L = systematic B
  unfold systematic
  rw [Submodule.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := (systematic B).smul_mem (r i)⁻¹ (sys_mem B i)
    rw [← he,inv_smul_smul₀ (hr i)] at h
    exact h
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem scaled_commuting (A : Fin n → Fin n → F) (r s : ℕ → F)
    (hr : ∀ i, r i ≠ 0) (hs : ∀ j, s j ≠ 0) (γ : F)
    (he : Commutes n γ (fun i j => r i * matrixFn A i j * s j)) :
    ∃ w : Pair n → F, ∃ hw : ∀ i, w i ≠ 0, ∃ B : Fin n → Fin n → F,
      (systematic A).map (mono (Equiv.refl _) w hw).toLinearMap = systematic B ∧
      Commutes n γ (matrixFn B) := by
  obtain ⟨w,hw,hh⟩ := scale_sys A (fun i => r i.val) (fun j => s j.val)
    (fun _ => hr _) (fun _ => hs _)
  refine ⟨w,hw,_,hh,?_⟩
  have h : ∀ i, i < n → (idx n i).val = i := fun _ hi => Nat.mod_eq_of_lt hi
  unfold matrixFn
  refine ⟨fun i j hi hj => ?_,fun i hi => ?_,fun j hj => ?_,?_⟩
  · simp only [h _ hi,h _ hj,h i (by omega),h j (by omega)]
    exact he.1 i j hi hj
  · simp only [h _ hi,h i (by omega),h 0 (by omega),h (n-1) (by omega)]
    exact he.2.1 i hi
  · simp only [h _ hj,h j (by omega),h 0 (by omega),h (n-1) (by omega)]
    exact he.2.2.1 j hj
  · have := NeZero.pos n
    simp only [h 0 (by omega),h (n-1) (by omega)]
    exact he.2.2.2

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Elliptic
