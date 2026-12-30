module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.LeftIdeal

@[expose] public section
noncomputable section

/-! Five two-planes in six-space. Relations have dimension four, and
their coordinate kernels are two-planes. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Relations
open Module Submodule Finset
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {J : Type} [Fintype J] [DecidableEq J]

structure Config (F V J : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype J] [DecidableEq J] where
  size : Fintype.card J = 5
  dim : finrank F V = 6
  H : J → Submodule F V
  rank : ∀ i, finrank F (H i) = 2
  avoid : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ¬H i ≤ H j ⊔ H l
  pair : ∀ i j, i ≠ j → Disjoint (H i) (H j)
  span4 : ∀ i, (univ.erase i).sup H = ⊤
  frame : ∀ i, ∃ j, i ≠ j ∧ ((univ.erase i).erase j).sup H = ⊤

namespace Config
variable (D : Config F V J)

abbrev Whole := ∀ i, D.H i
def total : D.Whole →ₗ[F] V where
  toFun x := ∑ i, (x i).val
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [smul_sum]

abbrev Rel := LinearMap.ker D.total

def component (i : J) : D.Rel →ₗ[F] D.H i where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def G (i : J) := LinearMap.ker (D.component i)

theorem supported (S : Finset J) (x : D.Whole) (h : ∀ i ∉ S, x i = 0) :
    D.total x ∈ S.sup D.H := by
  change ∑ i, (x i).val ∈ S.sup D.H
  rw [← sum_subset (subset_univ S) (fun i _ hi => by rw [h i hi];rfl)]
  exact Submodule.sum_mem _ (fun i hi => (Finset.le_sup (f := D.H) hi) (x i).property)

theorem represent (S : Finset J) (v : V) (hv : v ∈ S.sup D.H) :
    ∃ x : D.Whole, D.total x = v ∧ ∀ i ∉ S, x i = 0 := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.sup_empty,Submodule.mem_bot] at hv
    exact ⟨0,(map_zero _).trans hv.symm,fun _ _ => rfl⟩
  | @insert i S hi ih =>
    rw [Finset.sup_insert] at hv
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨x,hx,he⟩ := ih _ hb
    let y : D.Whole := Pi.single i ⟨a,ha⟩
    have hy : D.total y = a := by
      change ∑ j, (y j).val = a
      rw [sum_eq_single i]
      · simp [y]
      · intro j _ hj;rw [show y j = 0 from Pi.single_eq_of_ne hj _];rfl
      · simp
    refine ⟨y+x,by rw [map_add,hx,hy],?_⟩
    intro j hj
    simp [y,show j ≠ i by grind,he j (by grind)]

theorem relation_dim : finrank F D.Rel = 4 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by rw [D.size];omega)
  have hs : Function.Surjective D.total := by
    intro v
    obtain ⟨x,hx,_⟩ := D.represent (univ.erase i) v (by rw [D.span4];exact mem_top)
    exact ⟨x,hx⟩
  have he := D.total.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,D.dim] at he
  have hd : finrank F D.Whole = 10 := by
    simp [Whole,Module.finrank_pi_fintype,D.rank,D.size]
  change 6 + finrank F D.Rel = _ at he
  omega

theorem component_onto (i : J) : Function.Surjective (D.component i) := by
  intro v
  let y : D.Whole := Pi.single i v
  obtain ⟨x,hx,he⟩ := D.represent (univ.erase i) (D.total y) (by rw [D.span4];exact mem_top)
  refine ⟨⟨y-x,LinearMap.mem_ker.mpr (by rw [map_sub,hx,sub_self])⟩,?_⟩
  change y i - x i = v
  rw [he i (notMem_erase _ _),sub_zero]
  exact Pi.single_eq_same i _

theorem G_dim (i : J) : finrank F (D.G i) = 2 := by
  have h := (D.component i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (D.component_onto i),finrank_top,D.rank,D.relation_dim] at h
  unfold G
  omega

theorem square {W U : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (f : W →ₗ[F] U) (h : finrank F W = finrank F U) :
    Function.Injective f ↔ Function.Surjective f :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank h

theorem disjoint_near (i : J) : ∃ j, i ≠ j ∧ Disjoint (D.G i) (D.G j) := by
  obtain ⟨j,hij,hj⟩ := D.frame i
  have hs : Function.Surjective ((D.component j).comp (D.G i).subtype) := by
    intro v
    let y : D.Whole := Pi.single j v
    obtain ⟨x,hx,he⟩ := D.represent ((univ.erase i).erase j) (D.total y) (by rw [hj];exact mem_top)
    let z : D.Rel := ⟨y-x,LinearMap.mem_ker.mpr (by rw [map_sub,hx,sub_self])⟩
    have hz : z ∈ D.G i := by
      change y i - x i = 0
      rw [he i (by simp),show y i = 0 from Pi.single_eq_of_ne hij _,sub_zero]
    refine ⟨⟨z,hz⟩,?_⟩
    change y j - x j = v
    rw [he j (by simp),sub_zero]
    exact Pi.single_eq_same j _
  have hi : Function.Injective ((D.component j).comp (D.G i).subtype) :=
    (square (W := D.G i) (U := D.H j) (F := F) ((D.component j).comp (D.G i).subtype) ((D.G_dim i).trans (D.rank j).symm)).mpr hs
  refine ⟨j,hij,Submodule.disjoint_def.mpr ?_⟩
  intro x hx hy
  have he : (⟨x,hx⟩ : D.G i) = 0 := hi (by rw [map_zero]; exact hy)
  exact congrArg Subtype.val he

theorem triple (i j l : J) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (x : D.Rel) (hi : x ∈ D.G i) (hj : x ∈ D.G j) (hl : x ∈ D.G l) : x = 0 := by
  let S : Finset J := {i,j,l}
  have hc : Sᶜ.card = 2 := by rw [card_compl,D.size];simp [S,hij,hil,hjl]
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hc
  have hz (a : J) (ha : a ∉ ({p,q} : Finset J)) : x.val a = 0 := by
    rw [← he,notMem_compl] at ha
    have ha' : a = i ∨ a = j ∨ a = l := by simpa [S] using ha
    rcases ha' with rfl | rfl | rfl <;> assumption
  have h : ∑ a, (x.val a).val = 0 := x.property
  rw [← sum_subset (subset_univ ({p,q} : Finset J)) (fun a _ ha => by rw [hz a ha];rfl),
    sum_pair hpq] at h
  have hp := Submodule.disjoint_def.mp (D.pair p q hpq) _ (x.val p).property
    (by rw [eq_neg_of_add_eq_zero_left h];exact (D.H q).neg_mem (x.val q).property)
  rw [hp,zero_add] at h
  apply Subtype.ext
  funext a
  by_cases ha : a ∈ ({p,q} : Finset J)
  · simp at ha
    rcases ha with rfl|rfl
    · exact Subtype.ext hp
    exact Subtype.ext h
  exact hz a ha

theorem G_ne (i j : J) (hi : i ≠ j) : D.G i ≠ D.G j := by
  intro h
  let S := ((univ : Finset J).erase i).erase j
  have hc : S.card = 3 := by
    unfold S
    rw [card_erase_of_mem (by simp [hi.symm]),card_erase_of_mem (mem_univ _),card_univ,D.size]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hc
  have ha : a ≠ i ∧ a ≠ j := by
    have : a ∈ S := he.symm ▸ (show a ∈ ({a,b,c} : Finset J) by simp)
    simp [S] at this
    grind
  have hf : Function.Injective ((D.component a).comp (D.G i).subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (D.triple i j a hi ha.1.symm ha.2.symm _ x.property (h ▸ x.property) hx)
  have hs : Function.Surjective ((D.component a).comp (D.G i).subtype) :=
    (square (W := D.G i) (U := D.H a) (F := F) ((D.component a).comp (D.G i).subtype) ((D.G_dim i).trans (D.rank a).symm)).mp hf
  apply D.avoid a b c hab hac hbc
  intro v hv
  obtain ⟨x,hx⟩ := hs ⟨v,hv⟩
  have hz (p : J) (hp : p ∉ ({a,b,c} : Finset J)) : x.val.val p = 0 := by
    rw [← he] at hp
    simp [S] at hp
    have hh : p = i ∨ p = j := by grind
    rcases hh with hh | hh <;> subst p
    · exact x.property
    · exact (show x.val ∈ D.G j from h ▸ x.property)
  have ht : ∑ p, (x.val.val p).val = 0 := x.val.property
  rw [← sum_subset (subset_univ ({a,b,c} : Finset J)) (fun p _ hp => by rw [hz p hp];rfl),
    sum_insert (by simp [hab,hac]),sum_pair hbc] at ht
  rw [← show (x.val.val a).val = v from congrArg Subtype.val hx,eq_neg_of_add_eq_zero_left ht]
  exact Submodule.neg_mem _ (Submodule.mem_sup.mpr
    ⟨_,(x.val.val b).property,_,(x.val.val c).property,rfl⟩)

theorem component_mem (i j : J) (h : Disjoint (D.G i) (D.G j)) :
    ∀ v ∈ D.H j, ∃ x ∈ D.G i, (x.val j).val = v := by
  have hf : Function.Injective ((D.component j).comp (D.G i).subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp h _ x.property hx)
  have hs : Function.Surjective ((D.component j).comp (D.G i).subtype) :=
    (square (W := D.G i) (U := D.H j) (F := F) ((D.component j).comp (D.G i).subtype) ((D.G_dim i).trans (D.rank j).symm)).mp hf
  intro v hv
  obtain ⟨x,hx⟩ := hs ⟨v,hv⟩
  exact ⟨x.val,x.property,congrArg Subtype.val hx⟩

def Stab (S : Finset J) : Submodule F (Module.End F V) :=
  S.inf (fun i => sends (D.H i) (D.H i))

theorem preserves {S : Finset J} (M : D.Stab S) (i : J) (hi : i ∈ S) :
    ∀ v ∈ D.H i, M.val v ∈ D.H i :=
  (show M.val ∈ sends (D.H i) (D.H i) from
    (Finset.inf_le (f := fun j => sends (D.H j) (D.H j)) hi) M.property)

def move (M : Module.End F V) (x : D.Rel)
    (h : ∀ i, M (x.val i).val ∈ D.H i) : D.Rel :=
  ⟨fun i => ⟨_,h i⟩, LinearMap.mem_ker.mpr (by
    change (∑ i, M (x.val i).val) = 0
    rw [← map_sum, show ∑ i, (x.val i).val = 0 from x.property,map_zero])⟩

def act : D.Stab univ →ₗ[F] Module.End F D.Rel where
  toFun M :=
    { toFun := fun x => D.move M.val x fun i => D.preserves M i (mem_univ _) _ (x.val i).property
      map_add' := by
        intro x y
        apply Subtype.ext;funext i;apply Subtype.ext
        exact map_add M.val _ _
      map_smul' := by
        intro a x
        apply Subtype.ext;funext i;apply Subtype.ext
        exact map_smul M.val _ _ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem act_preserves (M : D.Stab univ) (i : J) (x : D.Rel) (hx : x ∈ D.G i) :
    D.act M x ∈ D.G i := by
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change M.val (x.val i).val = 0
  rw [show x.val i = 0 from hx]
  exact map_zero M.val

theorem act_injective : Function.Injective D.act := by
  apply (injective_iff_map_eq_zero _).mpr
  intro M hM
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by rw [D.size];omega)
  have he : (univ.erase i).sup D.H ≤ LinearMap.ker M.val := by
    apply Finset.sup_le
    intro j _ v hv
    obtain ⟨x,hx⟩ := D.component_onto j ⟨v,hv⟩
    rw [← show (x.val j).val = v from congrArg Subtype.val hx]
    exact congrArg (fun z : D.Rel => (z.val j).val) (LinearMap.congr_fun hM x)
  rw [D.span4] at he
  exact Subtype.ext (LinearMap.ker_eq_top.mp (top_unique he))

abbrev Four (i : J) := D.Stab (univ.erase i)

def turn (i : J) : D.Four i →ₗ[F] Module.End F (D.G i) where
  toFun M :=
    { toFun := fun x =>
        let h : ∀ j, M.val (x.val.val j).val ∈ D.H j := by
          intro j
          by_cases hj : j = i
          · subst j
            rw [show x.val.val i = 0 from x.property]
            exact (map_zero M.val).symm ▸ (D.H i).zero_mem
          exact D.preserves M j (mem_erase.mpr ⟨hj,mem_univ _⟩) _ (x.val.val j).property
        ⟨D.move M.val x.val h, by
          apply LinearMap.mem_ker.mpr;apply Subtype.ext
          change M.val (x.val.val i).val = 0
          rw [show x.val.val i = 0 from x.property]
          exact map_zero M.val⟩
      map_add' := by
        intro x y
        apply Subtype.ext;apply Subtype.ext;funext j;apply Subtype.ext
        exact map_add M.val _ _
      map_smul' := by
        intro a x
        apply Subtype.ext;apply Subtype.ext;funext j;apply Subtype.ext
        exact map_smul M.val _ _ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem turn_preserves (i : J) (M : D.Four i) (j : J) (x : D.G i) (hx : x.val ∈ D.G j) :
    (D.turn i M x).val ∈ D.G j := by
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change M.val (x.val.val j).val = 0
  rw [show x.val.val j = 0 from hx]
  exact map_zero M.val

