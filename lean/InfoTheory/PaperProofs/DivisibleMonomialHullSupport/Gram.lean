module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Singularity
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {F I J : Type*} [Field F] [Fintype I] [Fintype J] {e : ℕ} {C : Submodule F (I → F)}

/-- The m-fold sumset, retaining roots of each summand. -/
def InW (e m : ℕ) (z : F) : Prop := ∃ v : Fin m → Fˣ, ∑ i, (v i : F)^(1+e) = z

def Covers (F : Type*) [Field F] (e m : ℕ) (K : Subfield F) : Prop :=
  ∀ z ∈ K, InW e m z

def Powers (e : ℕ) (K : Subfield F) : Prop :=
  ∀ z ∈ K, z ≠ 0 → ∃ u : Fˣ, (u : F)^(1+e) = z

structure Classes (C : Submodule F (I → F)) (J : Type*) where
  π : I → J
  rep : J → C → F
  coeff : I → Fˣ
  eval : ∀ (x : C) i, x.val i = (coeff i : F) * rep (π i) x
  effective : ∀ j, ∃ x, rep j x ≠ 0
  onto : Function.Surjective π

namespace Classes

def mult (D : Classes C J) (j : J) := Fintype.card {i // D.π i = j}
def col (D : Classes C J) (e : ℕ) (j : J) (x y : C) := D.rep j x * D.rep j y ^ e

end Classes

theorem cover_mono {K : Subfield F} {m n : ℕ} (h : Covers F e m K) (hm : m ≤ n) :
    Covers F e n K := by
  induction n,hm using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    intro z hz
    obtain ⟨v,hv⟩ := ih (z-1) (K.sub_mem hz K.one_mem)
    refine ⟨Fin.cons 1 v,?_⟩
    rw [Fin.sum_univ_succ]
    simp [hv]

theorem InW.index {z : F} (h : InW e (Fintype.card I) z) :
    ∃ v : I → Fˣ, ∑ i, (v i : F)^(1+e) = z := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v ∘ Fintype.equivFin I,(Equiv.sum_comp (Fintype.equivFin I)
    (fun j => (v j : F)^(1+e))).trans hv⟩

theorem InW.transfer {L : Type*} [Field L] {m : ℕ} {z : L}
    (h : InW e m z) (φ : L ≃+* F) : InW e m (φ z) := by
  obtain ⟨v,rfl⟩ := h
  refine ⟨fun i => Units.mk0 (φ (v i)) ((map_ne_zero _).mpr (v i).ne_zero),?_⟩
  simp

theorem InW.mk {m : ℕ} {z : F} (v : Fin m → F) (hv : ∀ i, v i ≠ 0)
    (h : ∑ i, (v i)^(1+e) = z) : InW e m z := ⟨fun i => Units.mk0 _ (hv i),h⟩

variable [Fintype F]

theorem cover_two {K : Subfield F} (hp : Powers e K)
    (hq : 3 ≤ Nat.card K) {m : ℕ} (hm : 2 ≤ m) : Covers F e m K := by
  apply cover_mono _ hm
  intro z hz
  let a : K := ⟨z,hz⟩
  have hc : ({0,a} : Finset K).card < (univ : Finset K).card := by
    rw [card_univ,← Nat.card_eq_fintype_card]
    have := card_insert_le (0 : K) {a}
    simp only [card_singleton] at this
    omega
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_insert,mem_singleton,not_or] at hb
  obtain ⟨u,hu⟩ := hp b b.property (fun h => hb.1 (Subtype.ext h))
  obtain ⟨v,hv⟩ := hp (z-b) (K.sub_mem hz b.property)
    (sub_ne_zero.mpr (fun h => hb.2 (Subtype.ext h.symm)))
  refine ⟨![u,v],?_⟩
  simp [Fin.sum_univ_succ,hu,hv]

theorem cover_five (hq : Fintype.card F = 5) {m : ℕ} (hm : 4 ≤ m) :
    Covers F 1 m ⊤ := by
  apply cover_mono _ hm
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro z _
  let φ := ZMod.ringEquivOfPrime F (by decide : Nat.Prime 5) hq
  obtain ⟨x,rfl⟩ := φ.surjective z
  refine InW.transfer (z := x) ?_ φ
  fin_cases x
  · exact InW.mk ![1, 1, 2, 2] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![2, 2, 2, 2] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![1, 1, 1, 2] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![1, 2, 2, 2] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![1, 1, 1, 1] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)

theorem cover_seven (hq : Fintype.card F = 7) {m : ℕ} (hm : 3 ≤ m) :
    Covers F 1 m ⊤ := by
  apply cover_mono _ hm
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro z _
  let φ := ZMod.ringEquivOfPrime F (by decide : Nat.Prime 7) hq
  obtain ⟨x,rfl⟩ := φ.surjective z
  refine InW.transfer (z := x) ?_ φ
  fin_cases x
  · exact InW.mk ![1, 2, 3] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![2, 3, 3] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![1, 2, 2] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![1, 1, 1] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![1, 1, 3] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![1, 3, 3] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)
  · exact InW.mk ![1, 1, 2] (by decide) (by simp [Fin.sum_univ_succ]; apply ZMod.val_injective; decide)

variable [DecidableEq F]

theorem classes_hull (D : Classes C J) (a : J → F)
    (ha : ∀ j, InW e (D.mult j) (a j)) (hzero : ∑ j, a j • D.col e j = 0) :
    hMax e C = finrank F C := by
  choose u hu using fun j => InW.index (I := {i // D.π i = j}) (ha j)
  let v : I → Fˣ := fun i => u (D.π i) ⟨i,rfl⟩ / D.coeff i
  apply (hMax_eq_iff e C).mpr
  refine ⟨v,fun x hx y hy => ?_⟩
  have h := congrFun (congrFun hzero ⟨x,hx⟩) ⟨y,hy⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  unfold form
  rw [← Fintype.sum_fiberwise D.π]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) h
  rw [← hu j,sum_mul]
  apply sum_congr rfl
  rintro ⟨i,hi⟩ _
  subst j
  change (v i : F)^(1+e)*x i*y i^e = _
  have hx' : x i = (D.coeff i : F) * D.rep (D.π i) ⟨x,hx⟩ := D.eval ⟨x,hx⟩ i
  have hy' : y i = (D.coeff i : F) * D.rep (D.π i) ⟨y,hy⟩ := D.eval ⟨y,hy⟩ i
  rw [hx',hy']
  simp only [v,Units.val_div_eq_div_val,div_pow,Classes.col,pow_add,pow_one,mul_pow]
  field_simp

theorem freeBasis (D : Classes C J) (K : Subfield F)
    (hs : Submodule.span K (D.col e '' {j | Covers F e (D.mult j) K}) =
      Submodule.span K (Set.range (D.col e))) :
    hMax e C = finrank F C := by
  let S : Finset J := univ.filter fun j => Covers F e (D.mult j) K
  let a : J → K := fun j => D.mult j
  have h : -(∑ j ∈ Sᶜ, a j • D.col e j) ∈ Submodule.span K (D.col e '' ↑S) := by
    rw [show (↑S : Set J) = {j | Covers F e (D.mult j) K} by ext; simp [S],hs]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    exact fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨b,hb⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp h
  let c : J → K := fun j => if j ∈ S then b j else a j
  apply classes_hull D (fun j => (c j : F))
  · intro j
    by_cases hj : j ∈ S
    · exact (mem_filter.mp hj).2 _ (c j).property
    refine ⟨fun _ => 1,?_⟩
    simp [c,hj,a]
  change ∑ j, c j • D.col e j = 0
  rw [← sum_add_sum_compl S]
  have h1 : (∑ j ∈ S, c j • D.col e j) = ∑ j ∈ S, b j • D.col e j :=
    sum_congr rfl fun j hj => by simp [c,hj]
  have h2 : (∑ j ∈ Sᶜ, c j • D.col e j) = ∑ j ∈ Sᶜ, a j • D.col e j :=
    sum_congr rfl fun j hj => by simp [c,mem_compl.mp hj]
  rw [h1,h2,hb,neg_add_cancel]

/-- The inverse-power vector is already defined over the coefficient field, so
no extension of linear functionals from Hermitian matrices is needed. -/
theorem classes_relation {p l : ℕ} [CharP F p] [ExpChar F p]
    (hd : DivisibleBy C (delta p l)) (he : 1+p^l < Fintype.card F-1)
    (D : Classes C J) (c : C) :
    ∑ j, ((D.mult j : F) * (D.rep j c)⁻¹^(1+p^l)) • D.col (p^l) j = 0 := by
  ext x y
  have h := (oneWord_full hd he c.property x.property y.property).1
  rw [← pairing_support] at h
  unfold pairing at h
  rw [← Fintype.sum_fiberwise D.π] at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) h
  rw [mul_assoc,← nsmul_eq_mul,Classes.mult,← card_univ,← sum_const]
  refine sum_congr rfl fun i _ => ?_
  simp only [D.eval x,D.eval c,D.eval y,i.property, mul_div_mul_left _ _ (D.coeff i.val).ne_zero]
  simp only [Classes.col, div_eq_mul_inv,pow_add,pow_one,mul_pow]
  ring

omit [Fintype F] [DecidableEq F] in
theorem relation_span {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (v : J → M) (a : J → K) (P : J) (hP : a P ≠ 0) (h : ∑ j, a j • v j = 0) :
    v P ∈ Submodule.span K (v '' {j | j ≠ P}) := by
  rw [← sum_erase_add _ _ (mem_univ P),add_comm,add_eq_zero_iff_eq_neg] at h
  rw [← Submodule.smul_mem_iff _ hP,h]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  exact fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,(mem_erase.mp hj).1,rfl⟩)

theorem nonColoop_subfield {p l : ℕ} [CharP F p] [ExpChar F p]
    (hd : DivisibleBy C (delta p l)) (he : 1+p^l < Fintype.card F-1)
    (K : Subfield F) (hk : ∀ z : F, z^(1+p^l) ∈ K)
    (D : Classes C J) (P : J) (hm : ¬p ∣ D.mult P) :
    D.col (p^l) P ∈ Submodule.span K (D.col (p^l) '' {j | j ≠ P}) := by
  obtain ⟨c,hc⟩ := D.effective P
  let a : J → K := fun j => ⟨(D.mult j : F) * (D.rep j c)⁻¹^(1+p^l),
    K.mul_mem (by simp) (hk _)⟩
  refine relation_span _ a P ?_ (classes_relation hd he D c)
  intro h
  exact mul_ne_zero (mt (CharP.cast_eq_zero_iff F p _).mp hm)
    (pow_ne_zero _ (inv_ne_zero hc)) (congrArg Subtype.val h)

theorem nonColoop {p l : ℕ} [CharP F p] [ExpChar F p] (hd : DivisibleBy C (delta p l))
    (he : 1+p^l < Fintype.card F-1) (D : Classes C J) (P : J) (hm : ¬p ∣ D.mult P) :
    D.col (p^l) P ∈ Submodule.span F (D.col (p^l) '' {j | j ≠ P}) := by
  obtain ⟨c,hc⟩ := D.effective P
  exact relation_span _ _ P (mul_ne_zero (mt (CharP.cast_eq_zero_iff F p _).mp hm)
    (pow_ne_zero _ (inv_ne_zero hc))) (classes_relation hd he D c)

theorem nonColoopHermitian {p l : ℕ} [CharP F p] [ExpChar F p]
    (hd : DivisibleBy C (delta p l)) (he : 1+p^l < Fintype.card F-1)
    (hq : Fintype.card F = (p^l)^2) (D : Classes C J) (P : J) (hm : ¬p ∣ D.mult P) :
    D.col (p^l) P ∈ Submodule.span (fixed (hermitian hq).σ) (D.col (p^l) '' {j | j ≠ P}) := by
  refine nonColoop_subfield hd he _ ?_ D P hm
  intro z
  change (hermitian hq).σ (z^(1+p^l)) = z^(1+p^l)
  rw [pow_add,pow_one,map_mul,← (hermitian hq).pow,(hermitian hq).inv,mul_comm]

/-- Repair a zero coordinate using a relation supported on that coordinate
and an independent set. At most one scalar per basis column is forbidden. -/
theorem fullSupportRelation {K M : Type*} [Field K] [Fintype K] [AddCommGroup M] [Module K M]
    (v : J → M) (hn : ∀ i, v i ∈ Submodule.span K (v '' {j | j ≠ i}))
    (hd : ∀ S : Set J, LinearIndepOn K v S → Nat.card S + 2 ≤ Fintype.card K) :
    ∃ a : J → K, (∀ i, a i ≠ 0) ∧ ∑ i, a i • v i = 0 := by
  classical
  have H (s : Finset J) : ∃ a : J → K, (∀ i ∈ s, a i ≠ 0) ∧ ∑ i, a i • v i = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨w,hw,hw0⟩ := ih
      by_cases hwi : w i ≠ 0
      · exact ⟨w,by simpa using And.intro hwi hw,hw0⟩
      obtain ⟨S,hS,_,hsp,hli⟩ := exists_linearIndepOn_extension
        (linearIndepOn_empty K v) (Set.empty_subset {j | j ≠ i})
      have hm : v i ∈ Submodule.span K (v '' S) :=
        (Submodule.span_le.mpr hsp) (hn i)
      let T := S.toFinset
      have hT : (↑T : Set J) = S := Set.coe_toFinset _
      rw [← hT] at hm
      obtain ⟨b,hb⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp hm
      let bad := insert (0 : K) (T.image fun j => w j / b j)
      have hbad : bad.card < (univ : Finset K).card := by
        have h := hd S hli
        have ht : T.card = Nat.card S := by simp [T,Nat.card_eq_fintype_card]
        have h1 := card_insert_le (0 : K) (T.image fun j => w j / b j)
        have h2 := card_image_le (s := T) (f := fun j => w j / b j)
        unfold bad
        rw [card_univ]
        omega
      obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hbad
      simp only [bad,mem_insert,not_or,mem_image] at ht
      let a : J → K := fun j => w j + (if j = i then t else 0) -
        (if j ∈ T then t*b j else 0)
      refine ⟨a,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · have hnot : j ∉ T := fun h => hS (hT ▸ (show j ∈ (↑T : Set J) from h)) rfl
          simp [a,hnot,not_not.mp hwi,ht.1]
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        by_cases h : j ∈ T
        · simp only [a,ite_eq_right hji, ite_eq_left h,add_zero,ne_eq,sub_eq_zero]
          intro hwj
          have hb' : b j ≠ 0 := fun h0 => hw j hj (by rw [hwj,h0,mul_zero])
          exact ht.2 ⟨j,h,(div_eq_iff hb').mpr hwj⟩
        simp [a,hji,h,hw j hj]
      · simp only [a,sub_smul,add_smul,ite_smul,zero_smul,mul_smul,sum_sub_distrib,
          sum_add_distrib,hw0,zero_add,sum_ite_eq',mem_univ,ite_true]
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,← Finset.smul_sum,hb,sub_self]
  obtain ⟨a,h,hz⟩ := H univ
  exact ⟨a,fun i => h i (mem_univ _),hz⟩

/-- Testing on a generator basis suffices, even when the Frobenius is not an involution. -/
def gramColumn (e : ℕ) (b : Basis J F C) (i : I) (jk : J × J) :=
  (b jk.1).val i * (b jk.2).val i ^ e

omit [Fintype F] [DecidableEq F] in
theorem expand_left (b : Basis J F C) (w : I → F) (x y : C) :
    form e w x y = ∑ j, b.equivFun x j * form e w (b j) y := by
  have h (i : I) : x.val i = ∑ j, b.equivFun x j * (b j).val i := by
    have := congrArg (fun u : C => u.val i) (b.sum_equivFun x)
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul] using this.symm
  simp only [form,h,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gram_full {σ : F ≃+* F} (hp : ∀ z, σ z = z^e) (b : Basis J F C)
    {w : I → F} (hw : Good e w) (hz : ∑ i, w i • gramColumn e b i = 0) :
    hMax e C = finrank F C := by
  choose u hu using hw
  refine (hMax_eq_iff _ _).mpr ⟨u,?_⟩
  intro x hx y hy
  simp_rw [hu]
  rw [expand_left b w ⟨x,hx⟩ ⟨y,hy⟩]
  refine sum_eq_zero fun j _ => ?_
  rw [expand_right hp b w (b j) ⟨y,hy⟩]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,gramColumn,form,
    mul_assoc] using congrFun hz (j,k)

omit [Fintype J] in
theorem gram_relation {p l : ℕ} [CharP F p] [ExpChar F p] (hd : DivisibleBy C (delta p l))
    (he : 1+p^l < Fintype.card F-1) (b : Basis J F C) {x : I → F} (hx : x ∈ C) :
    ∑ i, (x i)⁻¹^(1+p^l) • gramColumn (p^l) b i = 0 := by
  ext jk
  have h := (oneWord_full hd he hx (b jk.1).property (b jk.2).property).1
  rw [sum_filter] at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,gramColumn]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  by_cases hi : x i = 0
  · simp [hi,zero_pow (by omega : 1+p^l ≠ 0)]
  simp [hi,mul_assoc]

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J] [Fintype F] [DecidableEq F]
  {p m l k : ℕ} {C : Submodule F (I → F)}

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem gram_dim {e : ℕ} (b : Basis J F C) (S : Set I) [Fintype S]
    (h : LinearIndepOn F (gramColumn e b) S) : Nat.card S ≤ (Fintype.card J)^2 := by
  have H := LinearIndependent.fintype_card_le_finrank h
  rw [finrank_pi,Fintype.card_prod] at H
  rwa [Nat.card_eq_fintype_card,sq]

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem gram_dim_sym (b : Basis J F C) (S : Set I) [Fintype S]
    (h : LinearIndepOn F (gramColumn 1 b) S) :
    Nat.card S ≤ Nat.choose (Fintype.card J + 1) 2 := by
  let v : S → Sym2 J → F := fun i =>
    Sym2.lift ⟨fun j k => (b j).val i * (b k).val i,fun _ _ => mul_comm _ _⟩
  have hli : LinearIndependent F v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply (Fintype.linearIndependent_iff.mp h) a
    ext jk
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,v,Sym2.lift_mk,gramColumn,
      pow_one] using congrFun ha s(jk.1,jk.2)
  simpa only [finrank_pi,Sym2.card,Nat.card_eq_fintype_card] using hli.fintype_card_le_finrank

omit [Fintype F] [DecidableEq F] [Fintype I] in
theorem gram_dim_herm {e : ℕ} (R : ReflexivePower F e) (b : Basis J F C) (S : Set I)
    [Fintype S] (h : LinearIndepOn (fixed R.σ) (gramColumn e b) S) :
    Nat.card S ≤ (Fintype.card J)^2 := by
  apply gram_dim b S
  apply descent h
  intro s a ha
  ext jk
  have hh := congrArg R.σ (congrFun ha (jk.2,jk.1))
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,gramColumn,Pi.zero_apply,
    map_sum,map_mul,← R.pow,R.inv,map_zero] at hh ⊢
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hh
  rw [mul_comm (R.σ _ : F) ((b jk.1).val i)]

theorem gram_criterion [CharP F p] [ExpChar F p] (hC : Effective C)
    (hd : DivisibleBy C (delta p l)) (he : 1+p^l < Fintype.card F-1)
    (b : Basis J F C)
    (hpow : ∀ z : F, z ≠ 0 → ∃ u : Fˣ, (u : F)^(1+p^l) = z)
    (hbound : ∀ S, LinearIndepOn F (gramColumn (p^l) b) S →
      Nat.card S + 2 ≤ Fintype.card F) : hMax (p^l) C = finrank F C := by
  have hn (i : I) : gramColumn (p^l) b i ∈
      Submodule.span F (gramColumn (p^l) b '' {j | j ≠ i}) := by
    obtain ⟨x,hx,hi⟩ := hC i
    exact relation_span _ (fun j => (x j)⁻¹^(1+p^l)) i (pow_ne_zero _ (inv_ne_zero hi))
      (gram_relation hd he b hx)
  obtain ⟨a,ha,hz⟩ := fullSupportRelation _ hn hbound
  exact gram_full (σ := iterateFrobeniusEquiv F p l) (fun _ => rfl) b
    (fun i => hpow (a i) (ha i)) hz

theorem converse_euclidean [CharP F 2] (hq : 4 ≤ Fintype.card F)
    (hk : Nat.choose (k+1) 2 ≤ Fintype.card F - 2) : muStar F 2 0 k = k := by
  refine le_antisymm (muStar_le _ _) (muStar_ge ?_)
  intro n C hC hd hdim
  let b := Module.finBasis F C
  rw [gram_criterion hC hd (by simp; omega) b _ _,hdim]
  · exact fun z hz => (charTwoPower hq).root _ hz rfl
  intro S hl
  have H := gram_dim_sym b S hl
  rw [Fintype.card_fin,hdim] at H
  omega

omit [DecidableEq F] in
theorem subfield_size {d : ℕ} (K : Subfield F) [Fintype K]
    (he : ∀ z : F, z^d ∈ K) :
    Fintype.card F-1 ≤ d*(Fintype.card K-1) ∨ d = 0 := by
  by_cases h : d = 0
  · exact Or.inr h
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  left
  apply Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
  apply (FiniteField.forall_pow_eq_one_iff _ _).mp
  intro u
  let x : K := ⟨(u : F)^d,he _⟩
  have hx : x ≠ 0 := fun heq => pow_ne_zero d u.ne_zero (congrArg Subtype.val heq)
  have hp := congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one x hx)
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,pow_mul,Units.val_one]
  simpa [x] using hp

theorem converse_hermitian [CharP F p] [ExpChar F p] (hq : Fintype.card F = (p^l)^2)
    (hq0 : 3 ≤ p^l) (hk : k^2 ≤ p^l - 2) : muStar F p l k = k := by
  let R := hermitian hq
  let K := fixed R.σ
  have hpow (z : F) : z^(1+p^l) ∈ K := by
    change R.σ (z^(1+p^l)) = z^(1+p^l)
    rw [pow_add,pow_one,map_mul,← R.pow,R.inv,mul_comm]
  have hsize : p^l ≤ Fintype.card K := by
    have h := (subfield_size K hpow).resolve_right (by omega)
    have hc : 1 < Fintype.card K := Fintype.one_lt_card
    rw [hq,show (p^l)^2 - 1 = (1+p^l)*(p^l-1) by
      rw [Nat.mul_sub,add_mul,one_mul,mul_one,sq]; omega] at h
    have := Nat.le_of_mul_le_mul_left h (by omega)
    omega
  have he : 1+p^l < Fintype.card F-1 := by
    have : 1+p^l+1 < (p^l)^2 := by nlinarith
    omega
  refine le_antisymm (muStar_le _ _) (muStar_ge ?_)
  intro n C hC hd hdim
  let b := Module.finBasis F C
  have hn (i : Fin n) : gramColumn (p^l) b i ∈
      Submodule.span K (gramColumn (p^l) b '' {j | j ≠ i}) := by
    obtain ⟨x,hx,hi⟩ := hC i
    let a : Fin n → K := fun j => ⟨(x j)⁻¹^(1+p^l),hpow _⟩
    exact relation_span _ a i (fun h => pow_ne_zero _ (inv_ne_zero hi)
      (congrArg Subtype.val h)) (gram_relation hd he b hx)
  have hb (S : Set (Fin n)) (hli : LinearIndepOn K (gramColumn (p^l) b) S) :
      Nat.card S + 2 ≤ Fintype.card K := by
    have H := gram_dim_herm R b S hli
    rw [Fintype.card_fin,hdim] at H
    omega
  obtain ⟨a,ha,hz⟩ := fullSupportRelation _ hn hb
  have hw : Good (p^l) (fun i => (a i : F)) := fun i =>
    norm_root hq (by omega) _ (fun h => ha i (Subtype.ext h)) (a i).property
  rw [gram_full R.pow b hw hz,hdim]

omit [DecidableEq F] in
theorem odd_period_power [CharP F 2] (hq : Fintype.card F = 2^m)
    (hs : Odd (m / Nat.gcd m l)) (z : F) (hz : z ≠ 0) :
    ∃ u : Fˣ, (u : F)^(1+2^l) = z := by
  have periodic (x : F) : x^((2^l)^(m / Nat.gcd m l)) = x := by
    have hd : m ∣ l*(m / Nat.gcd m l) := by
      obtain ⟨a,ha⟩ := Nat.gcd_dvd_right m l
      refine ⟨a,?_⟩
      calc
        _ = (Nat.gcd m l * a)*(m / Nat.gcd m l) := congrArg (· * (m / Nat.gcd m l)) ha
        _ = _ := by
          rw [mul_right_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    obtain ⟨a,ha⟩ := hd
    rw [← pow_mul,ha,pow_mul,← hq]
    clear ha
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, pow_mul,ih,FiniteField.pow_card]
  have hone (u : Fˣ) (hu : u^(1+2^l) = 1) : u = 1 := by
    have h : u^(2^l) = u⁻¹ := by
      rw [pow_add,pow_one] at hu
      exact mul_left_cancel (hu.trans (mul_inv_cancel u).symm)
    have h2 (n : ℕ) : u^((2^l)^(2*n)) = u := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ,pow_add,pow_mul,ih,sq,pow_mul,h,inv_pow,h,inv_inv]
    have hi : u = u⁻¹ := by
      have hp : u^((2^l)^(m / Nat.gcd m l)) = u :=
        Units.ext (by rw [Units.val_pow_eq_pow_val,periodic])
      obtain ⟨a,ha⟩ := hs
      rw [ha,pow_succ,pow_mul,h2,h] at hp
      exact hp.symm
    apply Units.ext
    apply (frobeniusEquiv F 2).injective
    change (u : F)^2 = (1 : F)^2
    rw [← Units.val_pow_eq_pow_val,sq u,show u*u = 1 from
      (congrArg (u * ·) hi).trans (mul_inv_cancel u),Units.val_one,one_pow]
  have hinj : Function.Injective (fun u : Fˣ => u^(1+2^l)) := by
    intro a b hab
    change a^(1+2^l) = b^(1+2^l) at hab
    exact div_eq_one.mp (hone (a/b) (by rw [div_pow,div_eq_one]; exact hab))
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hinj (Units.mk0 z hz)
  change u^(1+2^l) = Units.mk0 z hz at hu
  exact ⟨u,by rw [← Units.val_pow_eq_pow_val,hu,Units.val_mk0]⟩

theorem converse_odd [CharP F 2] (hq : Fintype.card F = 2^m)
    (hl : 1 ≤ l) (hlm : l < m) (hs : Odd (m / Nat.gcd m l))
    (hk : k^2 ≤ Fintype.card F - 2) : muStar F 2 l k = k := by
  have he : 1+2^l < Fintype.card F-1 := by
    by_cases h2 : 2 < 2^l
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hlm
      rw [pow_succ] at this
      omega
    have hl' : l = 1 := by
      by_contra h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ l)
      omega
    have hm : 3 ≤ m := by
      by_contra h
      have hm : m = 2 := by omega
      rw [hm,hl'] at hs
      exact (by decide : ¬ Odd (2 / Nat.gcd 2 1)) hs
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    omega
  refine le_antisymm (muStar_le _ _) (muStar_ge ?_)
  intro n C hC hd hdim
  let b := Module.finBasis F C
  rw [gram_criterion hC hd he b (odd_period_power hq hs) _,hdim]
  intro S hl'
  have H := gram_dim b S hl'
  rw [Fintype.card_fin,hdim] at H
  have : 0 ≤ (2:ℕ)^l := Nat.zero_le _
  omega

end
end InfoTheory.PaperProofs.DivisibleMonomialHull
