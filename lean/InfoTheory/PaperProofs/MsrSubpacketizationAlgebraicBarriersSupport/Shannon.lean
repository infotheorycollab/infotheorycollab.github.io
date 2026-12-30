module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

/-! Normalized entropy of a punctured code as a polymatroid on the node
and transmission labels. No assumption of linearity. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Shannon
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k s : ℕ}

abbrev Labels (ι : Type) := Finset (ι ⊕ (ι × ι))
abbrev node (i : ι) : Labels ι := {Sum.inl i}
abbrev msg (i j : ι) : Labels ι := {Sum.inr (i,j)}
def nodes (K : Finset ι) : Labels ι := K.image Sum.inl
def out (T : Finset ι) (j : ι) : Labels ι := T.image fun i => Sum.inr (i,j)
def incoming (i : ι) (R : Finset ι) : Labels ι := R.image fun j => Sum.inr (i,j)

/-- Entropies normalized by the node size. -/
structure Code (ι : Type) [Fintype ι] [DecidableEq ι] (k s : ℕ) where
  size : Fintype.card ι = k+s
  hk : 1 ≤ k
  hs : 2 ≤ s
  H : Labels ι → ℝ
  zero : H ∅ = 0
  mono : Monotone H
  submod : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B
  mds : ∀ K : Finset ι, K.card ≤ k → H (nodes K) = K.card
  bandwidth : ∀ i j, i ≠ j → H (msg i j) ≤ 1 / (s:ℝ)
  functional : ∀ i j, i ≠ j → H (node j ∪ msg i j) = H (node j)
  repair : ∀ i, H (incoming i (univ.erase i) ∪ node i) = H (incoming i (univ.erase i))

namespace Code
variable (C : Code ι k s) {A B D : Labels ι} {i j : ι} {T K R : Finset ι}

def Determines (A B : Labels ι) : Prop := C.H (A ∪ B) = C.H A

theorem sub (A B : Labels ι) : C.H (A ∪ B) ≤ C.H A + C.H B := by
  have h : 0 ≤ C.H (A ∩ B) := C.zero ▸ C.mono (empty_subset _)
  linarith [C.submod A B]

theorem inc (h : A ⊆ B) (D : Labels ι) :
    C.H (B ∪ D) - C.H B ≤ C.H (A ∪ D) - C.H A := by
  have h1 : B ∪ D ⊆ B ∪ (A ∪ D) := by grind
  have h2 : A ⊆ B ∩ (A ∪ D) := by grind
  linarith [C.submod B (A ∪ D), C.mono h1,C.mono h2]

theorem lift (h : C.Determines A D) (g : A ⊆ B) : C.Determines B D := by
  unfold Determines at *
  exact le_antisymm (by linarith [C.inc g D]) (C.mono subset_union_left)

theorem det_of_subset (h : B ⊆ A) : C.Determines A B := by
  unfold Determines
  rw [union_eq_left.mpr h]

theorem combine (h : C.Determines A B) (g : C.Determines A D) :
    C.Determines A (B ∪ D) := by
  unfold Determines
  rw [← union_assoc,show C.H ((A ∪ B) ∪ D) = _ from C.lift g (subset_union_left : A ⊆ A ∪ B)]
  exact h

theorem weaken (h : C.Determines A B) (g : D ⊆ B) : C.Determines A D := by
  exact le_antisymm ((C.mono (union_subset_union (Subset.refl A) g)).trans h.le)
    (C.mono subset_union_left)

theorem via (h : C.Determines A B) (g : C.Determines B D) :
    C.Determines A D := by
  exact C.weaken (C.combine h (show C.Determines A D by
    have he := C.lift g (subset_union_right : B ⊆ A ∪ B)
    unfold Determines at he h ⊢
    exact le_antisymm ((C.mono (by grind : A ∪ D ⊆ A ∪ B ∪ D)).trans (he.trans h).le)
      (C.mono subset_union_left))) subset_union_right

theorem charge {B : ι → Labels ι} (h : ∀ j ∈ R, C.Determines A (B j)) :
    C.H (A ∪ incoming i R) - C.H A ≤
      ∑ j ∈ R, (C.H (B j ∪ msg i j) - C.H (B j)) := by
  induction R using Finset.induction_on with
  | empty => simp [incoming]
  | @insert j R hj ih =>
    have hg := h j (mem_insert_self _ _)
    have he := C.lift hg (subset_union_left : A ⊆ A ∪ incoming i R)
    have hh := C.inc (subset_union_right : B j ⊆ (A ∪ incoming i R) ∪ B j) (msg i j)
    have hm := C.mono (show A ∪ incoming i (insert j R) ⊆
        (A ∪ incoming i R) ∪ B j ∪ msg i j by
      simp only [incoming,image_insert,msg]; grind)
    unfold Determines at he
    rw [sum_insert hj]
    linarith only [he,hh,hm,ih (fun l hl => h l (mem_insert_of_mem hl))]

theorem budget (hn : i ∉ R) (hr : R.card = s) (A : Labels ι) :
    C.H (A ∪ incoming i R) ≤ C.H A + 1 := by
  have hp : 0 < (s : ℝ) := by exact_mod_cast (by have := C.hs;omega : 0 < s)
  have hh := C.charge (i := i) (R := R) (B := fun _ => ∅) (A := A)
    (fun _ _ => C.det_of_subset (empty_subset _))
  simp only [empty_union,C.zero,sub_zero] at hh
  have he : (∑ j ∈ R, C.H (msg i j)) ≤ ∑ _j ∈ R, 1/(s:ℝ) :=
    sum_le_sum fun j hj => C.bandwidth i j (by grind)
  rw [sum_const,hr,nsmul_eq_mul,mul_one_div,div_self hp.ne'] at he
  linarith

theorem out_det (hn : i ∉ T) : C.Determines (node i) (out T i) := by
  induction T using Finset.induction_on with
  | empty => simp [Determines,out]
  | @insert f T hf ih =>
    rw [show out (insert f T) i = msg f i ∪ out T i by simp [out,msg]]
    exact C.combine (C.functional f i (by grind)) (ih (by grind))

theorem incoming_det (h : ∀ j ∈ R, C.Determines A (msg i j)) :
    C.Determines A (incoming i R) := by
  induction R using Finset.induction_on with
  | empty => simp [Determines,incoming]
  | @insert j R hj ih =>
    rw [show incoming i (insert j R) = msg i j ∪ incoming i R by simp [incoming,msg]]
    exact C.combine (h j (by simp)) (ih (by grind))

theorem independent (hk : K.card < k) (hi : i ∉ K) (hd : C.Determines (node i) D) :
    C.H (nodes K ∪ D) = K.card + C.H D := by
  have hm := C.mds (insert i K) (by rw [card_insert_of_notMem hi];omega)
  rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
    show nodes (insert i K) = nodes K ∪ node i by simp [nodes,node]] at hm
  have hi' : C.H (node i) = 1 := by
    simpa [nodes,node] using C.mds {i} (by simpa using C.hk)
  have hl : C.H (nodes K ∪ D) ≤ K.card + C.H D := by
    rw [← C.mds K hk.le];exact C.sub _ _
  have he := C.lift hd (subset_union_right : node i ⊆ nodes K ∪ node i)
  have hh := C.inc (subset_union_right : D ⊆ nodes K ∪ D) (node i)
  unfold Determines at hd he
  rw [union_comm D (node i),hd,show nodes K ∪ D ∪ node i = nodes K ∪ node i ∪ D by grind] at hh
  exact hl.antisymm (by linarith)

theorem recover (h : ∀ j, j ≠ i → j ∉ R → C.Determines A (msg i j)) :
    C.Determines (A ∪ incoming i R) (node i) := by
  apply C.via _ (C.repair i)
  apply C.incoming_det
  intro j hj
  have hji := (mem_erase.mp hj).1
  by_cases hr : j ∈ R
  · apply C.det_of_subset
    exact singleton_subset_iff.mpr (mem_union_right _ (mem_image.mpr ⟨j,hr,rfl⟩))
  exact C.lift (h j hji hr) subset_union_left

def rest (K : Finset ι) (i : ι) := (insert i K)ᶜ

include C in
theorem rest_size (hk : K.card+1 = k) (hi : i ∉ K) : (rest K i).card = s := by
  unfold rest
  rw [card_compl,card_insert_of_notMem hi,hk,C.size,Nat.add_sub_cancel_left]

theorem determination (hk : K.card+1 = k) (hi : i ∉ K) (ht : T ⊆ K)
    (hj : j ∈ rest K i) : C.Determines (nodes K ∪ out T i) (out T j) := by
  have hR := C.rest_size hk hi
  have each (f : ι) (hf : f ∈ T) : C.Determines (nodes K ∪ out T i) (msg f j) := by
    have hfk := ht hf
    have hfi : f ≠ i := by grind
    have hfR : f ∉ rest K i := by simp [rest,hfk]
    let A := nodes (K.erase f) ∪ msg f i
    have h1 := C.independent (K := K.erase f) (i := i) (by rw [card_erase_of_mem hfk];omega)
      (by simp [hi]) (C.functional f i hfi)
    have h2 := C.independent (K := K) (i := i) (by omega) hi (C.functional f i hfi)
    have h3 : A ∪ node f = nodes K ∪ msg f i := by
      have he : nodes K = node f ∪ nodes (K.erase f) := by
        calc nodes K = nodes (insert f (K.erase f)) := by rw [insert_erase hfk]
             _ = _ := by simp only [nodes,node,image_insert,singleton_union]
      rw [he]
      unfold A
      grind
    have h4 : C.Determines (A ∪ incoming f (rest K i)) (node f) := by
      apply C.recover
      intro l hlf hl
      by_cases e : l = i
      · subst l; exact C.det_of_subset subset_union_right
      have hlk : l ∈ K := by simpa [rest,e] using hl
      apply C.lift (C.functional f l (Ne.symm hlf))
      exact singleton_subset_iff.mpr (mem_union_left _ (mem_image.mpr
        ⟨l,mem_erase.mpr ⟨hlf,hlk⟩,rfl⟩))
    have h5 := C.budget hfR hR A
    have h6 : C.H A + 1 = C.H (A ∪ node f) := by
      rw [h3,h2]
      unfold A
      rw [h1,card_erase_of_mem hfk,Nat.cast_sub (card_pos.mpr ⟨f,hfk⟩),Nat.cast_one]
      ring
    have h7 : C.Determines (A ∪ node f) (incoming f (rest K i)) := by
      unfold Determines at h4 ⊢
      rw [show A ∪ node f ∪ incoming f (rest K i) = A ∪ incoming f (rest K i) ∪ node f by grind,h4]
      refine le_antisymm (by linarith) ?_
      rw [← h4]
      exact C.mono (by grind)
    rw [h3] at h7
    apply C.lift (C.weaken h7 (D := msg f j) (singleton_subset_iff.mpr (mem_image.mpr ⟨j,hj,rfl⟩)))
    exact union_subset_union (Subset.refl _) (singleton_subset_iff.mpr (mem_image.mpr ⟨f,hf,rfl⟩))
  have all (D : Finset ι) (hd : D ⊆ T) : C.Determines (nodes K ∪ out T i) (out D j) := by
    induction D using Finset.induction_on with
    | empty => simp [Determines,out]
    | @insert f D hf ih =>
      rw [show out (insert f D) j = msg f j ∪ out D j by simp [out,msg]]
      exact C.combine (each f (hd (mem_insert_self _ _))) (ih (by grind))
  exact all T (Subset.refl _)

def h (T : Finset ι) (j : ι) := C.H (out T j)

theorem local_step (hk : K.card+1 = k) (hi : i ∉ K) (ht : T ⊆ K) :
    1 - C.h T i ≤ ∑ j ∈ rest K i, (C.h (insert i T) j - C.h T j) := by
  let A := nodes K ∪ out T i
  have he : C.H A = K.card + C.h T i := C.independent (by omega) hi (C.out_det (by grind))
  have h1 := C.charge (i := i) (R := rest K i) (B := out T) (fun _ => C.determination hk hi ht)
  have h2 : C.Determines (A ∪ incoming i (rest K i)) (node i) := by
    apply C.recover
    intro l hl hl'
    have hlk : l ∈ K := by simpa [rest,hl] using hl'
    apply C.lift (C.functional i l (Ne.symm hl))
    exact singleton_subset_iff.mpr (mem_union_left _ (mem_image.mpr ⟨l,hlk,rfl⟩))
  have h3 := C.mds (insert i K) (by rw [card_insert_of_notMem hi,hk])
  rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at h3
  have h4 : nodes (insert i K) ⊆ A ∪ incoming i (rest K i) ∪ node i := by
    rw [show nodes (insert i K) = node i ∪ nodes K by simp [nodes,node]]
    unfold A
    grind
  have h5 := C.mono h4
  unfold Determines at h2
  rw [h3,h2] at h5
  have hh (j : ι) : C.h (insert i T) j = C.H (out T j ∪ msg i j) := by
    simp [h,out,msg,union_comm]
  simp_rw [hh]
  apply le_trans _ h1
  change 1 - C.h T i ≤ C.H (A ∪ incoming i (rest K i)) - C.H A
  linarith

include C in
theorem pad (ht : T.card < k) (hi : i ∉ T) (hj : j ∉ T) :
    ∃ K : Finset ι, K.card + 1 = k ∧ T ⊆ K ∧ i ∉ K ∧ j ∉ K := by
  let D := (univ.erase i).erase j
  have h1 : T ⊆ D := by unfold D; simp only [subset_iff,mem_erase,mem_univ];grind
  have h2 : k-1 ≤ D.card := by
    have h := C.hs
    unfold D
    have hh := pred_card_le_card_erase (s := univ.erase i) (a := j)
    rw [card_erase_of_mem (mem_univ i),card_univ,C.size] at hh
    omega
  obtain ⟨K,hk,hk',he⟩ := exists_subsuperset_card_eq h1 (show T.card ≤ k-1 by omega) h2
  exact ⟨K,by omega,hk,fun h => (mem_erase.mp (mem_erase.mp (hk' h)).2).1 rfl,
    fun h => (mem_erase.mp (hk' h)).1 rfl⟩

theorem helper_le (ht : T.card < k) (hi : i ∉ T) (hj : j ∉ T) : C.h T j ≤ C.h T i := by
  by_cases he : i = j
  · rw [he]
  obtain ⟨K,hk,hk',hi',hj'⟩ := C.pad ht hi hj
  have h1 := C.independent (K := K) (by omega) hi' (C.out_det hi)
  have h2 := C.independent (K := K) (by omega) hj' (C.out_det hj)
  have h3 := C.determination hk hi' hk' (j := j) (by simp [rest,hj',Ne.symm he])
  have h4 := C.mono (show nodes K ∪ out T j ⊆ nodes K ∪ out T i ∪ out T j by grind)
  unfold Determines at h3
  unfold h
  linarith

theorem helper_eq (ht : T.card < k) (hi : i ∉ T) (hj : j ∉ T) : C.h T i = C.h T j :=
  le_antisymm (C.helper_le ht hj hi) (C.helper_le ht hi hj)

theorem pointwise_step (ht : T.card+1 < k) (hi : i ∉ T) (hj : j ∉ insert i T) :
    1 ≤ (s:ℝ) * C.h (insert i T) j - (s-1:ℝ)*C.h T j := by
  obtain ⟨K,hk,hk',hi',hj'⟩ := C.pad (by omega : T.card < k) hi (show j ∉ T by grind)
  have he (l : ι) (hl : l ∈ rest K i) :
      C.h (insert i T) l - C.h T l = C.h (insert i T) j - C.h T j := by
    have hn : l ∉ insert i T := fun h => mem_compl.mp hl (insert_subset_insert i hk' h)
    rw [C.helper_eq (by rw [card_insert_of_notMem hi];omega) hn hj,
      C.helper_eq (by omega : T.card < k) (show l ∉ T by grind) (show j ∉ T by grind)]
  have hp := C.local_step hk hi' hk'
  rw [sum_congr rfl he,sum_const,C.rest_size hk hi',nsmul_eq_mul,
    C.helper_eq (by omega : T.card < k) hi (show j ∉ T by grind)] at hp
  linarith

theorem decay_step (hs : 2 ≤ s) {x y : ℝ} {n : ℕ}
    (hh : 1 ≤ (s:ℝ)*y - (s-1:ℝ)*x)
    (h : 1-((s-1:ℝ)/s)^n ≤ x) : 1-((s-1:ℝ)/s)^(n+1) ≤ y := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0:ℝ) < s := by linarith
  have hh' : (s:ℝ)*(1-((s-1:ℝ)/s)^(n+1)) =
      1 + (s-1:ℝ)*(1-((s-1:ℝ)/s)^n) := by rw [pow_succ];field_simp;ring
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,hh',mul_le_mul_of_nonneg_left h (show 0 ≤ (s:ℝ)-1 by linarith)]

theorem pointwise (ht : T.card < k) (hj : j ∉ T) :
    1-((s-1:ℝ)/s)^T.card ≤ C.h T j := by
  induction T using Finset.induction_on with
  | empty => simp [h,out,C.zero]
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at ht ⊢
    exact decay_step C.hs (C.pointwise_step ht hi hj) (ih (by omega) (by grind))

theorem h_upper (hj : j ∉ T) : C.h T j ≤ T.card / (s:ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp [h,out,C.zero]
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_div,
      show C.h (insert i T) j = C.H (out T j ∪ msg i j) by simp [h,out,msg,union_comm]]
    exact (C.sub _ _).trans (add_le_add (ih (by grind)) (C.bandwidth i j (by grind)))

theorem h_mono {T U : Finset ι} (hu : T ⊆ U) (j : ι) : C.h T j ≤ C.h U j :=
  C.mono (image_mono _ hu)

theorem h_submod (T : Finset ι) (i l j : ι) :
    C.h (insert i (insert l T)) j + C.h T j ≤ C.h (insert i T) j + C.h (insert l T) j := by
  have h := C.submod (out (insert i T) j) (out (insert l T) j)
  have e : out (insert i T) j ∪ out (insert l T) j = out (insert i (insert l T)) j := by
    simp only [out,image_insert];grind
  rw [e] at h
  exact le_trans (add_le_add le_rfl (C.mono (subset_inter
    (image_mono _ (subset_insert i T)) (image_mono _ (subset_insert l T))))) h

end Code
end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Shannon

