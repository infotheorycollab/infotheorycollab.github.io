module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Star
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Triple
open Module Submodule Finset
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]

abbrev I := Fin 3

theorem complete (h : finrank F V = 3) (S : Set I) (v : S → V) (hv : LinearIndependent F v) :
    ∃ b : Basis I F V, ∀ i : S, b i.val = v i := by
  classical
  let T := hv.linearIndepOn_id.extend (Set.subset_univ _)
  let b : Basis T F V := Basis.extend hv.linearIndepOn_id
  let : Fintype T := FiniteDimensional.fintypeBasisIndex b
  let e : T ≃ I := Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis b,h];rfl)
  let f := fun i : S => (⟨v i,hv.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩ : T)
  have hf : Function.Injective f := fun _ _ he => hv.injective (congrArg Subtype.val he)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (e ∘ f) (fun i : S => i.val)
    (e.injective.comp hf) Subtype.val_injective
  refine ⟨b.reindex (e.trans π),fun i => ?_⟩
  rw [Basis.reindex_apply,show (e.trans π).symm i.val = f i from by rw [← show (e.trans π) (f i) = i.val from hπ i,Equiv.symm_apply_apply]]
  exact Basis.extend_apply_self _ _

structure Arrangement (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] where
  H : I → Submodule F V
  dim : finrank F V = 6
  rank : ∀ i, finrank F (H i) = 3
  full : H 0 ⊔ (H 1 ⊔ H 2) = ⊤
  zero : Disjoint (H 0) (H 1 ⊓ H 2)
  pair : ∀ i j, i ≠ j → finrank F ↥(H i ⊓ H j) ≤ 1

namespace Arrangement
variable (D : Arrangement F V)
abbrev Whole := ∀ i, D.H i

def total : D.Whole →ₗ[F] V where
  toFun x := ∑ i, (x i).val
  map_add' := by intros;simp [sum_add_distrib]
  map_smul' := by intros;simp [smul_sum]

theorem onto : LinearMap.range D.total = ⊤ := by
  apply top_unique
  have h (i : I) : D.H i ≤ LinearMap.range D.total := by
    intro x hx
    refine ⟨Pi.single i ⟨x,hx⟩,?_⟩
    unfold total
    simp only [LinearMap.coe_mk,AddHom.coe_mk]
    rw [sum_eq_single i]
    · simp
    · intro j _ hj;rw [Pi.single_eq_of_ne hj];rfl
    simp
  exact D.full.symm.le.trans (sup_le (h 0) (sup_le (h 1) (h 2)))

abbrev K := LinearMap.ker D.total
theorem dimK : finrank F D.K = 3 := by
  have hr := D.total.finrank_range_add_finrank_ker
  rw [D.onto,finrank_top,D.dim] at hr
  have hd : finrank F D.Whole = 9 := by simp [Whole,Module.finrank_pi_fintype,D.rank,I]
  unfold K
  omega

def component (i : I) : D.K →ₗ[F] D.H i where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def L (i : I) := LinearMap.ker (D.component i)
theorem rankL (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank F (D.L i) = finrank F ↥(D.H j ⊓ D.H k) := by
  have hu : ({i,j,k} : Finset I) = univ := eq_univ_of_card _ (by simp [hij,hik,hjk,I])
  have h0 (x : D.L i) : (x.val.val j).val + (x.val.val k).val = 0 := by
    have h : ∑ t, (x.val.val t).val = 0 := x.val.property
    rw [← hu,sum_insert (by simp [hij,hik]),sum_pair hjk,
      show x.val.val i = 0 from x.property,Submodule.coe_zero,zero_add] at h
    exact h
  let f : D.L i →ₗ[F] ↥(D.H j ⊓ D.H k) :=
    { toFun := fun x => ⟨(x.val.val j).val,(x.val.val j).property,by
        rw [eq_neg_of_add_eq_zero_left (h0 x)]
        exact (D.H k).neg_mem (x.val.val k).property⟩
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      have hz : (x.val.val j).val = 0 := congrArg Subtype.val hx
      have hk := h0 x
      rw [hz,zero_add] at hk
      apply Subtype.ext;apply Subtype.ext;funext t
      have ht : t = i ∨ t = j ∨ t = k := by simpa using (show t ∈ ({i,j,k} : Finset I) from hu.symm ▸ mem_univ _)
      rcases ht with rfl|rfl|rfl
      · exact x.property
      · exact Subtype.ext hz
      exact Subtype.ext hk
    intro x
    let y : D.Whole := Pi.single j ⟨x.val,x.property.1⟩ - Pi.single k ⟨x.val,x.property.2⟩
    have he : D.total y = 0 := by
      change ∑ t, (y t).val = 0
      rw [← hu,sum_insert (by simp [hij,hik]),sum_pair hjk]
      simp [y,hij,hik,hjk,hjk.symm]
    refine ⟨⟨⟨y,he⟩,?_⟩,?_⟩
    · change y i = 0
      simp [y,hij,hik]
    apply Subtype.ext
    change (y j).val = x.val
    simp [y,hjk]
  exact (LinearEquiv.ofBijective f hf).finrank_eq

theorem relation (x : D.K) :
    (x.val 0).val + (x.val 1).val + (x.val 2).val = 0 := by
  have h : ∑ t, (x.val t).val = 0 := x.property
  rw [Fin.sum_univ_three] at h
  exact h

theorem direct (x y z : D.K) (hx : x ∈ D.L 0) (hy : y ∈ D.L 1) (hz : z ∈ D.L 2)
    (h : x+y+z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h0 := D.relation x
  have h1 := D.relation y
  have h2 := D.relation z
  rw [show x.val 0 = 0 from hx,Submodule.coe_zero,zero_add] at h0
  rw [show y.val 1 = 0 from hy,Submodule.coe_zero,add_zero] at h1
  rw [show z.val 2 = 0 from hz,Submodule.coe_zero,add_zero] at h2
  have he (t : I) : (x.val t).val + (y.val t).val + (z.val t).val = 0 :=
    congrArg (fun w : D.K => (w.val t).val) h
  have e0 := he 0
  rw [show x.val 0 = 0 from hx,Submodule.coe_zero,zero_add] at e0
  have yy : (y.val 0).val = 0 := by
    apply Submodule.disjoint_def.mp D.zero _ (y.val 0).property
    refine ⟨?_,?_⟩
    · rw [eq_neg_of_add_eq_zero_left e0,eq_neg_of_add_eq_zero_left h2,neg_neg]
      exact (z.val 1).property
    rw [eq_neg_of_add_eq_zero_left h1]
    exact (D.H 2).neg_mem (y.val 2).property
  rw [yy,zero_add] at h1 e0
  rw [e0,zero_add] at h2
  have hy' : y = 0 := by
    apply Subtype.ext;funext t;fin_cases t
    · exact Subtype.ext yy
    · exact hy
    exact Subtype.ext h1
  have hz' : z = 0 := by
    apply Subtype.ext;funext t;fin_cases t
    · exact Subtype.ext e0
    · exact Subtype.ext h2
    exact hz
  rw [hy',hz',add_zero,add_zero] at h
  exact ⟨h,hy',hz'⟩

theorem independent : iSupIndep D.L := by
  rw [iSupIndep_iff_supIndep_univ,Finset.supIndep_iff_disjoint_erase]
  intro i _
  fin_cases i
  · erw [show (univ : Finset I).erase 0 = {1,2} by decide,Finset.sup_insert,Finset.sup_singleton]
    refine Submodule.disjoint_def.mpr ?_
    intro x hx h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    exact (D.direct _ _ _ hx ((D.L 1).neg_mem hy) ((D.L 2).neg_mem hz) (by abel)).1
  · erw [show (univ : Finset I).erase 1 = {0,2} by decide,Finset.sup_insert,Finset.sup_singleton]
    refine Submodule.disjoint_def.mpr ?_
    intro x hx h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    exact (D.direct _ _ _ ((D.L 0).neg_mem hy) hx ((D.L 2).neg_mem hz) (by abel)).2.1
  erw [show (univ : Finset I).erase 2 = {0,1} by decide,Finset.sup_insert,Finset.sup_singleton]
  refine Submodule.disjoint_def.mpr ?_
  intro x hx h
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  exact (D.direct _ _ _ ((D.L 0).neg_mem hy) ((D.L 1).neg_mem hz) hx (by abel)).2.2

theorem small (i : I) : finrank F (D.L i) ≤ 1 := by
  fin_cases i
  · exact (D.rankL 0 1 2 (by decide) (by decide) (by decide)).le.trans (D.pair 1 2 (by decide))
  · exact (D.rankL 1 0 2 (by decide) (by decide) (by decide)).le.trans (D.pair 0 2 (by decide))
  exact (D.rankL 2 0 1 (by decide) (by decide) (by decide)).le.trans (D.pair 0 1 (by decide))

def mask := {i | D.L i ≠ ⊥}

theorem adapted : ∃ b : Basis I F D.K, ∀ i ∈ D.mask, D.L i = Submodule.span F {b i} := by
  have hv (i : D.mask) : ∃ x ∈ D.L i.val, x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot i.property
  choose v hm hn using hv
  have hi : LinearIndependent F v :=
    (D.independent.comp (show Function.Injective (fun i : D.mask => i.val) from Subtype.val_injective)).linearIndependent _ hm hn
  obtain ⟨b,hb⟩ := complete D.dimK _ v hi
  refine ⟨b,fun i h => ?_⟩
  rw [show b i = v ⟨i,h⟩ from hb ⟨i,h⟩]
  symm
  apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr (hm _))
  rw [finrank_span_singleton (hn _)]
  exact le_antisymm (Submodule.one_le_finrank_iff.mpr h) (D.small i)

def active (i : I) : Set I := {t | ¬ (t = i ∧ i ∈ D.mask)}

theorem projected (b : Basis I F D.K) (hb : ∀ i ∈ D.mask, D.L i = Submodule.span F {b i})
    (i : I) : ∃ e : Basis I F (D.H i), ∀ t ∈ D.active i, e t = D.component i (b t) := by
  let f := fun t : D.active i => b t.val
  have h : Disjoint (Submodule.span F (Set.range f)) (LinearMap.ker (D.component i)) := by
    change Disjoint _ (D.L i)
    by_cases hi : i ∈ D.mask
    · have hd := b.linearIndependent.disjoint_span_image
        (show Disjoint (D.active i) ({i} : Set I) from
          Set.disjoint_singleton_right.mpr (fun h => h ⟨rfl,hi⟩))
      rw [Set.image_singleton] at hd
      rw [hb _ hi]
      exact hd.mono_left (Submodule.span_mono (by rintro _ ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩))
    have hz : D.L i = ⊥ := by by_contra h;exact hi h
    rw [hz];exact disjoint_bot_right
  have hi : LinearIndependent F f := b.linearIndependent.comp _ Subtype.val_injective
  obtain ⟨e,he⟩ := complete (D.rank i) _ _ (hi.map h)
  exact ⟨e,fun t ht => he ⟨t,ht⟩⟩

open scoped Classical in
def col (e : ∀ i, Basis I F (D.H i)) (t : I) : D.Whole :=
  fun i => if t ∈ D.active i then e i t else 0

structure Chart where
  b : Basis I F D.K
  e : ∀ i, Basis I F (D.H i)
  ok : ∀ t, (b t).val = D.col e t

theorem chart : Nonempty D.Chart := by
  classical
  obtain ⟨b,hb⟩ := D.adapted
  choose e he using D.projected b hb
  refine ⟨⟨b,e,fun t => ?_⟩⟩
  funext i
  unfold col
  split_ifs with h
  · exact (he i t h).symm
  obtain ⟨rfl,hi⟩ := not_not.mp (show ¬¬(t = i ∧ i ∈ D.mask) from h)
  change b _ ∈ D.L _
  rw [hb _ hi]
  exact Submodule.subset_span (Set.mem_singleton _)

