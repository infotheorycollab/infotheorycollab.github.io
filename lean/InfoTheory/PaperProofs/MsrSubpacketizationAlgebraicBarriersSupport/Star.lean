module
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Geometry
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Cycle

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Family
open Module Submodule Finset
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {J : Type} (C : Family F V J 2 3)

theorem triple_zero (i j k : J) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (C.H i) (C.H j ⊓ C.H k) := by
  classical
  have h := C.intersection_bound {i,j,k}
  rw [disjoint_iff,← Submodule.finrank_eq_zero (R := F)]
  simpa [hij,hik,hjk,C.ambient] using h

theorem pair_sum (i j : J) (h : finrank F ↥(C.H i ⊓ C.H j) = 1) :
    finrank F ↥(C.H i ⊔ C.H j) = 5 := by
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (C.H i) (C.H j)
  rw [h,C.dimH,C.dimH] at hr
  omega

theorem triple_full (i j k : J) (hij : i ≠ j) (hik : i ≠ k)
    (h : finrank F ↥(C.H j ⊓ C.H k) = 1) :
    C.H i ⊔ (C.H j ⊔ C.H k) = ⊤ := by
  have hs : C.Stable i (C.H j ⊔ C.H k) := fun t => by
    rw [Submodule.map_sup,C.fix _ _ hij,C.fix _ _ hik]
  have he := C.codim_contraction hs
  have hf := Submodule.finrank_le (C.H i ⊔ (C.H j ⊔ C.H k) : Submodule F V)
  apply Submodule.eq_top_of_finrank_eq
  have ha := C.ambient
  rw [C.pair_sum _ _ h] at he
  omega

theorem wedge (i j k : J) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : finrank F ↥(C.H i ⊓ C.H j) = 1) (h' : finrank F ↥(C.H i ⊓ C.H k) = 1) :
    finrank F ↥((C.H i ⊓ C.H j) ⊔ (C.H i ⊓ C.H k)) = 2 := by
  have hd : Disjoint (C.H i ⊓ C.H j) (C.H i ⊓ C.H k) :=
    (C.triple_zero j i k hij.symm hjk hik).mono_left inf_le_right
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (C.H i ⊓ C.H j) (C.H i ⊓ C.H k)
  rw [hd.eq_bot,finrank_bot,h,h'] at hr
  omega

theorem star (i j k l : J) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a : finrank F ↥(C.H i ⊓ C.H j) = 1) (b : finrank F ↥(C.H i ⊓ C.H k) = 1)
    (c : finrank F ↥(C.H i ⊓ C.H l) = 1) (d : finrank F ↥(C.H j ⊓ C.H k) = 1)
    (e : finrank F ↥(C.H j ⊓ C.H l) = 1) (f : finrank F ↥(C.H k ⊓ C.H l) = 1) :
    (C.H i ⊓ C.H j) ⊔ (C.H i ⊓ C.H k) ⊔ (C.H i ⊓ C.H l) = C.H i := by
  let L := fun x => C.H i ⊓ C.H x
  let U := L j ⊔ L k ⊔ L l
  have hr := C.wedge i j k hij hik hjk a b
  have ht : U ≤ C.H i := sup_le (sup_le inf_le_left inf_le_left) inf_le_left
  by_contra hh
  have hu := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ht hh)
  rw [C.dimH] at hu
  have hm := Submodule.finrank_mono (show (L j ⊔ L k) ≤ U from le_sup_left)
  have h2 : finrank F U = 2 := by unfold L at hm;omega
  have hp (x y : J) (hx : i ≠ x) (hy : i ≠ y) (hxy : x ≠ y) (px : L x ≤ U) (py : L y ≤ U)
      (rx : finrank F (L x) = 1) (ry : finrank F (L y) = 1) : U ≤ C.H x ⊔ C.H y := by
    have he := Submodule.eq_of_le_of_finrank_eq (sup_le px py)
      ((C.wedge _ _ _ hx hy hxy rx ry).trans h2.symm)
    rw [← he]
    exact sup_le_sup inf_le_right inf_le_right
  let R := (C.H j ⊔ C.H k) ⊓ (C.H j ⊔ C.H l)
  let P := R ⊓ (C.H k ⊔ C.H l)
  have pu : U ≤ P :=
    le_inf (le_inf (hp j k hij hik hjk (le_sup_left.trans le_sup_left)
      (le_sup_right.trans le_sup_left) a b) (hp j l hij hil hjl
      (le_sup_left.trans le_sup_left) le_sup_right a c))
      (hp k l hik hil hkl (le_sup_right.trans le_sup_left) le_sup_right b c)
  have hr4 : finrank F R = 4 := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq (C.H j ⊔ C.H k) (C.H j ⊔ C.H l)
    rw [C.pair_sum _ _ d,C.pair_sum _ _ e,
      show (C.H j ⊔ C.H k) ⊔ (C.H j ⊔ C.H l) = C.H j ⊔ (C.H k ⊔ C.H l) by
        simp [sup_assoc,sup_left_comm],C.triple_full j k l hjk hjl f,finrank_top,C.ambient] at he
    unfold R;omega
  have hlt : P < R := by
    refine lt_of_le_of_ne inf_le_left fun he => ?_
    have ht' := C.triple_full j k l hjk hjl f
    rw [sup_eq_right.mpr ((show C.H j ≤ R from le_inf le_sup_left le_sup_left).trans
      (inf_eq_left.mp he))] at ht'
    have he' := C.pair_sum k l f
    rw [ht',finrank_top,C.ambient] at he'
    contradiction
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hgen (x : J) (hx : i ≠ x) : C.Generated {i}ᶜ (C.H x) := .basic x hx.symm
  have hg : C.Generated {i}ᶜ P := .inf (.inf (.sup (hgen j hij) (hgen k hik))
    (.sup (hgen j hij) (hgen l hil))) (.sup (hgen k hik) (hgen l hil))
  have hc := C.contraction (C.generated_stable (i := i) (by simp) hg)
  have hv := Submodule.finrank_mono (le_inf ht pu)
  omega

structure Four (C : Family F V J 2 3) where
  S : Finset J
  size : S.card = 4
  line : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → finrank F ↥(C.H i ⊓ C.H j) = 1

variable {C}
namespace Four
variable (D : C.Four)

def P (i : J) : Submodule F V :=
  ⨆ j ∈ D.S, ⨆ (_ : j ≠ i), ⨆ k ∈ D.S, ⨆ (_ : k ≠ i), ⨆ (_ : j ≠ k), C.H j ⊓ C.H k

theorem edge {i j k : J} (hj : j ∈ D.S) (hk : k ∈ D.S) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : C.H j ⊓ C.H k ≤ D.P i :=
  le_iSup₂_of_le j hj (le_iSup_of_le hij.symm (le_iSup₂_of_le k hk
    (le_iSup_of_le hik.symm (le_iSup_of_le hjk le_rfl))))

theorem order (i : J) (hi : i ∈ D.S) :
    ∃ j k l, j ∈ D.S ∧ k ∈ D.S ∧ l ∈ D.S ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
      j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ ∀ x ∈ D.S, x ≠ i → x = j ∨ x = k ∨ x = l := by
  classical
  obtain ⟨j,k,l,hjk,hjl,hkl,h⟩ := card_eq_three.mp
    (show (D.S.erase i).card = 3 by rw [card_erase_of_mem hi,D.size])
  have he (x : J) : x ≠ i ∧ x ∈ D.S ↔ x = j ∨ x = k ∨ x = l := by
    rw [← mem_erase,h];simp
  exact ⟨j,k,l,((he j).mpr (by simp)).2,((he k).mpr (by simp)).2,((he l).mpr (by simp)).2,
    ((he j).mpr (by simp)).1.symm,((he k).mpr (by simp)).1.symm,((he l).mpr (by simp)).1.symm,
    hjk,hjl,hkl,fun x hx hxi => (he x).mp ⟨hxi,hx⟩⟩

theorem generated (i : J) (hi : i ∈ D.S) {U : Submodule F V}
    (h : ∀ j ∈ D.S, i ≠ j → C.H i ⊓ C.H j ≤ U) : C.H i ≤ U := by
  obtain ⟨j,k,l,hj,hk,hl,hij,hik,hil,hjk,hjl,hkl,_⟩ := D.order i hi
  rw [← C.star i j k l hij hik hil hjk hjl hkl (D.line _ hi _ hj hij) (D.line _ hi _ hk hik)
    (D.line _ hi _ hl hil) (D.line _ hj _ hk hjk) (D.line _ hj _ hl hjl) (D.line _ hk _ hl hkl)]
  exact sup_le (sup_le (h _ hj hij) (h _ hk hik)) (h _ hl hil)

theorem cover (i : J) (_hi : i ∈ D.S) (j : J) (hj : j ∈ D.S) (hne : i ≠ j) :
    C.H j ≤ (C.H i ⊓ C.H j) ⊔ D.P i := by
  apply D.generated _ hj
  intro k hk hjk
  by_cases he : i = k
  · subst k;rw [inf_comm];exact le_sup_left
  exact (D.edge hj hk hne he hjk).trans le_sup_right

theorem complement (i : J) (hi : i ∈ D.S) :
    IsCompl (C.H i) (D.P i) ∧ finrank F (D.P i) = 3 := by
  obtain ⟨j,k,l,hj,hk,hl,hij,hik,hil,hjk,hjl,hkl,ho⟩ := D.order i hi
  have h (x : J) (hx : x ∈ D.S) (hix : i ≠ x) : C.H x ≤ C.H i ⊔ D.P i :=
    (D.cover i hi x hx hix).trans (sup_le_sup_right inf_le_left _)
  have ht : C.H i ⊔ D.P i = ⊤ := top_unique
    ((C.triple_full j k l hjk hjl (D.line _ hk _ hl hkl)).symm.le.trans
      (sup_le (h j hj hij) (sup_le (h k hk hik) (h l hl hil))))
  let W := (C.H j ⊓ C.H k) ⊔ (C.H j ⊓ C.H l)
  have he : D.P i ≤ W ⊔ (C.H k ⊓ C.H l) := by
    unfold P
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun hxi =>
      iSup_le fun y => iSup_le fun hy => iSup_le fun hyi => iSup_le fun hxy => ?_
    rcases ho x hx hxi with h | h | h <;> rcases ho y hy hyi with g | g | g <;> subst x <;> subst y
    · contradiction
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
    · rw [inf_comm];exact le_sup_left.trans le_sup_left
    · contradiction
    · exact le_sup_right
    · rw [inf_comm];exact le_sup_right.trans le_sup_left
    · rw [inf_comm];exact le_sup_right
    contradiction
  have hr := (Submodule.finrank_mono he).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hw : finrank F W = 2 := C.wedge j k l hjk hjl hkl (D.line _ hj _ hk hjk) (D.line _ hj _ hl hjl)
  rw [hw,D.line _ hk _ hl hkl] at hr
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (C.H i) (D.P i)
  rw [ht,finrank_top,C.ambient,C.dimH] at hs
  exact ⟨⟨disjoint_iff.mpr ((Submodule.finrank_eq_zero (R := F)).mp (by omega)),
    codisjoint_iff.mpr ht⟩,by omega⟩

theorem common {u i j : J} (hu : u ∉ D.S) (hi : i ∈ D.S) (hj : j ∈ D.S) (hij : i ≠ j) :
    Disjoint (C.H u) (D.P i ⊓ D.P j) := by
  classical
  obtain ⟨k,l,hkl,he⟩ := card_eq_two.mp
    (show ((D.S.erase i).erase j).card = 2 by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),card_erase_of_mem hi,D.size])
  have haux (x : J) : x ≠ j ∧ x ≠ i ∧ x ∈ D.S ↔ x = k ∨ x = l := by
    rw [← mem_erase,← mem_erase,he];simp
  have hk := (haux k).mpr (by simp)
  have hl := (haux l).mpr (by simp)
  have hp : D.P j ≤ C.H i ⊔ (C.H k ⊓ C.H l) := by
    unfold P
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun hxj =>
      iSup_le fun y => iSup_le fun hy => iSup_le fun hyj => iSup_le fun hxy => ?_
    by_cases hxi : x = i
    · subst x;exact inf_le_left.trans le_sup_left
    by_cases hyi : y = i
    · subst y;exact inf_le_right.trans le_sup_left
    rcases (haux x).mp ⟨hxj,hxi,hx⟩ with hx' | hx' <;>
      rcases (haux y).mp ⟨hyj,hyi,hy⟩ with hy' | hy' <;> subst x <;> subst y
    · contradiction
    · exact le_sup_right
    · rw [inf_comm];exact le_sup_right
    contradiction
  have hpi := D.edge hk.2.2 hl.2.2 hk.2.1.symm hl.2.1.symm hkl
  apply (C.triple_zero u k l (fun h => hu (h.symm ▸ hk.2.2)) (fun h => hu (h.symm ▸ hl.2.2)) hkl).mono_right
  intro x hx
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (hp hx.2)
  have hy0 := Submodule.disjoint_def.mp (D.complement i hi).1.disjoint y hy
    (by rw [eq_sub_of_add_eq he];exact (D.P i).sub_mem hx.1 (hpi hz))
  rw [hy0,zero_add] at he
  exact he ▸ hz

theorem coordinates (i j k l : J) (hi : i ∈ D.S) (hj : j ∈ D.S) (hk : k ∈ D.S) (hl : l ∈ D.S)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ B : Basis (Fin 6) F V, ∀ t, Submodule.span F {B t} =
      ![C.H i ⊓ C.H j,C.H i ⊓ C.H k,C.H i ⊓ C.H l,C.H j ⊓ C.H k,C.H j ⊓ C.H l,C.H k ⊓ C.H l] t := by
  let L : Fin 6 → Submodule F V :=
    ![C.H i ⊓ C.H j,C.H i ⊓ C.H k,C.H i ⊓ C.H l,C.H j ⊓ C.H k,C.H j ⊓ C.H l,C.H k ⊓ C.H l]
  have a := D.line _ hi _ hj hij
  have b := D.line _ hi _ hk hik
  have c := D.line _ hi _ hl hil
  have d := D.line _ hj _ hk hjk
  have e := D.line _ hj _ hl hjl
  have f := D.line _ hk _ hl hkl
  have hr (t : Fin 6) : finrank F (L t) = 1 := by
    fin_cases t
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    exact f
  have hx (t : Fin 6) : ∃ x : V, Submodule.span F {x} = L t := by
    have : Nontrivial (L t) := Module.finrank_pos_iff.mp (show 0 < finrank F (L t) by rw [hr];decide)
    obtain ⟨x,hx⟩ := exists_ne (0 : L t)
    exact ⟨x.val,Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr x.property)
      ((finrank_span_singleton (K := F) (show x.val ≠ 0 from fun h => hx (Subtype.ext h))).trans
        (hr t).symm)⟩
  choose v hv using hx
  let W := Submodule.span F (Set.range v)
  have hw (t : Fin 6) : L t ≤ W := by
    rw [← hv];exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  have hr' (x y : J) (h : finrank F ↥(C.H x ⊓ C.H y) = 1) : finrank F ↥(C.H y ⊓ C.H x) = 1 :=
    by rw [inf_comm];exact h
  have h1 : C.H i ≤ W := by
    rw [← C.star _ _ _ _ hij hik hil hjk hjl hkl a b c d e f]
    exact sup_le (sup_le (hw 0) (hw 1)) (hw 2)
  have h2 : C.H j ≤ W := by
    rw [← C.star _ _ _ _ hij.symm hjk hjl hik hil hkl (hr' _ _ a) d e b c f, inf_comm (C.H j) (C.H i)]
    exact sup_le (sup_le (hw 0) (hw 3)) (hw 4)
  have h3 : C.H k ≤ W := by
    rw [← C.star _ _ _ _ hik.symm hjk.symm hkl hij hil hjl (hr' _ _ b) (hr' _ _ d) f a c e,
      inf_comm (C.H k) (C.H i),inf_comm (C.H k) (C.H j)]
    exact sup_le (sup_le (hw 1) (hw 3)) (hw 5)
  have ht : ⊤ ≤ W := (C.triple_full i j k hij hik d).symm.le.trans (sup_le h1 (sup_le h2 h3))
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v ht (by rw [Fintype.card_fin,C.ambient]),?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact hv

