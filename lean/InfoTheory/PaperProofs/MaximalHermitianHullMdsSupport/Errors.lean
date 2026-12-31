module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Obstruction
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Hull

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
variable {c : ℕ} {α β : I → F} {i : I} {R : Finset I} {π : Equiv.Perm I}

/-- A single error with all common zeros recorded. -/
def Fits (α β : I → F) (c : ℕ) (i : I) (R : Finset I) (π : Equiv.Perm I) : Prop :=
  ∃ P Q : F[X], P.natDegree + R.card < c ∧ Q.natDegree + R.card < c ∧
    ∀ j, j ≠ i → j ∉ R → Q.eval (β j) ≠ 0 ∧ P.eval (β j) = α (π j) * Q.eval (β j)

omit [DecidableEq I] [Fintype I] in
theorem divide_nodes (hb : Function.Injective β) {P : F[X]} (hz : ∀ j ∈ R, P.eval (β j) = 0) :
    Lagrange.nodal R β ∣ P := by
  classical
  by_cases he : P = 0
  · rw [he]; exact dvd_zero _
  let S := R.image β
  have hd : Lagrange.nodal S id ∣ P := by
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots he S.val).mpr
    apply (Multiset.le_iff_subset S.nodup).mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show x ∈ S from hx)
    rw [mem_roots he,IsRoot]
    exact hz j hj
  simpa [S,Lagrange.nodal,prod_image hb.injOn] using hd

omit [DecidableEq I] in
theorem extract_fits (ha : Function.Injective α) (hb : Function.Injective β)
    (hn : 2*c+1 ≤ Fintype.card I) (hc : 2 ≤ c)
    (P Q : F[X]) (hd : P.natDegree < c) (hd' : Q.natDegree < c)
    (h : ∀ j, j ≠ i → P.eval (β j) = α (π j) * Q.eval (β j))
    (hi : P.eval (β i) ≠ α (π i) * Q.eval (β i)) :
    ∃ R : Finset I, i ∉ R ∧ R.card ≤ c-2 ∧ Fits α β c i R π := by
  classical
  have hQ : Q ≠ 0 := by
    intro h0
    have hP : P = 0 := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (ι := ↥(univ.erase i))
        (f := fun j => β j.val) (hb.comp Subtype.val_injective) _
        (by rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,natDegree_zero];omega)
      intro j
      rw [h j.val (mem_erase.mp j.prop).1,h0,eval_zero,mul_zero]
    exact hi (by rw [hP,h0,eval_zero,mul_zero])
  let R := (univ.erase i).filter fun j => Q.eval (β j) = 0
  have hir : i ∉ R := by simp [R]
  obtain ⟨Q',hq⟩ := divide_nodes (R := R) hb (P := Q) (fun _ h => (mem_filter.mp h).2)
  obtain ⟨P',hp⟩ := divide_nodes (R := R) hb (P := P) (by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    rw [h j (mem_erase.mp hj).1,hj',mul_zero])
  have hq' : Q' ≠ 0 := fun hz => hQ (hq.trans (by rw [hz,mul_zero]))
  have hnd : Lagrange.nodal R β ≠ 0 := Lagrange.nodal_monic.ne_zero
  have hqdeg : Q'.natDegree + R.card < c := by
    rw [hq,natDegree_mul hnd hq',Lagrange.natDegree_nodal] at hd'
    omega
  have hpdeg : P'.natDegree + R.card < c := by
    by_cases h0 : P' = 0
    · rw [h0,natDegree_zero];omega
    rw [hp,natDegree_mul hnd h0,Lagrange.natDegree_nodal] at hd
    omega
  have hh : ∀ j, j ≠ i → j ∉ R → Q'.eval (β j) ≠ 0 ∧
      P'.eval (β j) = α (π j) * Q'.eval (β j) := by
    intro j hji hj
    have hne : Q.eval (β j) ≠ 0 := fun h0 => hj (mem_filter.mpr
      ⟨mem_erase.mpr ⟨hji,mem_univ _⟩,h0⟩)
    rw [hq,eval_mul] at hne
    have he := h j hji
    rw [hp,hq,eval_mul,eval_mul,mul_left_comm (α (π j))] at he
    exact ⟨right_ne_zero_of_mul hne,mul_left_cancel₀ (left_ne_zero_of_mul hne) he⟩
  refine ⟨R,hir,?_,P',Q',hpdeg,hqdeg,hh⟩
  by_contra! hr
  have hc1 := eq_C_of_natDegree_eq_zero (show P'.natDegree = 0 by omega)
  have hc2 := eq_C_of_natDegree_eq_zero (show Q'.natDegree = 0 by omega)
  let T := univ \ insert i R
  have hcard : 1 < T.card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_insert_of_notMem hir]
    omega
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp hcard
  have hT : ∀ j ∈ T, Q'.coeff 0 ≠ 0 ∧ P'.coeff 0 = α (π j) * Q'.coeff 0 := by
    intro j hj
    have hj' := (mem_sdiff.mp hj).2
    have hz := hh j (fun e => hj' (mem_insert.mpr (.inl e))) (fun h => hj' (mem_insert_of_mem h))
    rw [hc1,hc2,eval_C,eval_C] at hz
    exact hz
  exact hjk (π.injective (ha (mul_right_cancel₀ (hT j hj).1 ((hT j hj).2.symm.trans (hT k hk).2))))

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
