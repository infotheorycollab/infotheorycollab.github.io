module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Growth

/-! Fiber merging, linear obstructions and the universal subdivided shift construction. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Merging

variable {k r t b m l : ℕ} {A Y : Type}

section Fibers

variable {V : Type} [Fintype Y] {B : V → V → Prop} {f : V → Y} {i z : Y}

def nearGraph (B : V → V → Prop) (f : V → Y) (u v : V) :=
  B u v ∧ f u ≠ f v

def observed (f : V → Y) (P : V → Prop) :=
  univ.filter fun y => ∃ u, P u ∧ f u = y

theorem mem_observed {P : V → Prop} :
    i ∈ observed f P ↔ ∃ u, P u ∧ f u = i := by simp [observed]

def visible (B : V → V → Prop) (f : V → Y) (i : Y) :=
  observed f (fun v => ∃ u, f u = i ∧ B u v)

def collapse (i z y : Y) := if y = i then z else y

def Bounded (B : V → V → Prop) (f : V → Y) (l : ℕ) :=
  ∀ v, (observed f (B v)).card ≤ l

theorem observed_comp (P : V → Prop) (g : Y → Y) :
    observed (g ∘ f) P = (observed f P).image g := by
  ext y
  rw [mem_observed,mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,mem_observed.mpr ⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨v,hv,rfl⟩ := mem_observed.mp ha
    exact ⟨v,hv,rfl⟩

theorem collapse_local (h : Bounded B f l) (i z : Y) : Bounded B (collapse i z ∘ f) l := by
  intro u
  rw [observed_comp]
  exact card_image_le.trans (h u)

theorem collapse_graph (hs : ∀ u v, B u v → B v u)
    (hz : z ∉ visible B f i) : nearGraph B (collapse i z ∘ f) = nearGraph B f := by
  have h (u v) (hv : B u v) (hi : f u = i) : f v ≠ z := by
    intro he
    exact hz (mem_observed.mpr ⟨v,⟨u,hi,hv⟩,he⟩)
  funext u v; apply propext
  refine ⟨fun ⟨hv,he⟩ => ⟨hv,mt (congrArg (collapse i z)) he⟩,?_⟩
  rintro ⟨hv,he⟩
  refine ⟨hv,?_⟩
  simp only [Function.comp_apply,collapse]
  split_ifs with h1 h2 h3
  · exact (he (h1.trans h2.symm)).elim
  · exact (h u v hv h1).symm
  · exact h v u (hs u v hv) h3
  · exact he

def used (f : V → Y) := observed f (fun _ => True)

theorem collapse_count (hi : i ∈ used f) (hz : z ∈ used f) (hne : z ≠ i) :
    (used (collapse i z ∘ f)).card + 1 = (used f).card := by
  have h : used (collapse i z ∘ f) = (used f).erase i := by
    unfold used
    ext y
    rw [observed_comp,mem_image,mem_erase]
    constructor
    · rintro ⟨a,ha,rfl⟩
      unfold collapse
      split
      · exact ⟨hne,hz⟩
      · exact ⟨by assumption,ha⟩
    · rintro ⟨h,hy⟩
      exact ⟨y,hy,by simp [collapse,h]⟩
  rw [h,card_erase_add_one hi]

/-- Only a fiber alleged to be too small must be finite. The graph may be infinite. -/
theorem visible_count (hr : ∀ v, B v v) (h : Bounded B f l) (i : Y)
    (S : Finset V) (hS : ∀ v, v ∈ S ↔ f v = i) :
    (visible B f i).card ≤ 1+S.card*(l-1) := by
  let D (u : V) := (observed f (B u)).erase i
  have h1 : visible B f i ⊆ insert i (S.biUnion D) := by
    intro y hy
    obtain ⟨v,⟨u,hu,hv⟩,he⟩ := mem_observed.mp hy
    by_cases e : y = i
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨u,(hS u).mpr hu,
      mem_erase.mpr ⟨e,mem_observed.mpr ⟨v,hv,he⟩⟩⟩))
  have h2 (u) (hu : u ∈ S) : (D u).card ≤ l-1 := by
    have hi : i ∈ observed f (B u) := mem_observed.mpr ⟨u,hr u,(hS u).mp hu⟩
    unfold D
    rw [card_erase_of_mem hi]
    exact Nat.sub_le_sub_right (h u) 1
  have h3 := card_biUnion_le.trans (sum_le_sum h2)
  rw [sum_const,smul_eq_mul] at h3
  exact (card_le_card h1).trans ((card_insert_le _ _).trans (by omega))

theorem merge_exists (hr : ∀ v, B v v) (hs : ∀ u v, B u v → B v u)
    (h : Bounded B f l) (hi : i ∈ used f)
    (hsmall : (visible B f i).card < (used f).card) :
    ∃ g : V → Y, Bounded B g l ∧ nearGraph B g = nearGraph B f ∧
      (used g).card + 1 = (used f).card := by
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have hne : z ≠ i := by
    rintro rfl
    obtain ⟨v,_,hv⟩ := mem_observed.mp hz
    exact hn (mem_observed.mpr ⟨v,⟨v,hv,hr v⟩,hv⟩)
  exact ⟨_,collapse_local h i z,collapse_graph hs hn,collapse_count hi hz hne⟩

theorem minimal_fiber (hr : ∀ v, B v v) (hs : ∀ u v, B u v → B v u)
    (h : Bounded B f l) (hi : i ∈ used f)
    (hm : ∀ g : V → Y, Bounded B g l → nearGraph B g = nearGraph B f →
      (used f).card ≤ (used g).card)
    (S : Finset V) (hS : ∀ v, v ∈ S ↔ f v = i) :
    (used f).card - 1 ≤ S.card*(l-1) := by
  by_contra! hn
  have h1 := visible_count hr h i S hS
  obtain ⟨g,hg,he,h2⟩ := merge_exists hr hs h hi (by omega)
  have := hm g hg he
  omega

end Fibers

section Cosets

theorem greedy {G : Y → Y → Prop} (hs : ∀ x y, G x y → G y x)
    (hn : ∀ x, ¬ G x x) (S : Finset Y) (hl : 1 ≤ l)
    (N : Y → Finset Y) (hN : ∀ x ∈ S, (N x).card < l)
    (hc : ∀ x y, G x y → y ∈ N x) :
    ∃ c : Y → Fin l, ∀ x ∈ S, ∀ y ∈ S, G x y → c x ≠ c y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hl⟩,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,h⟩ := ih (fun x hx => hN _ (mem_insert_of_mem hx))
    have h1 : ((N a).image c).card < (univ : Finset (Fin l)).card := by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le (hN a (mem_insert_self _ _))
    obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card h1
    have h2 (y) (hy : y ∈ S) (he : G a y) : Function.update c a d a ≠ Function.update c a d y := by
      have hne : y ≠ a := by rintro rfl; exact ha hy
      rw [Function.update_self,Function.update_of_ne hne]
      exact fun e => hd (mem_image.mpr ⟨y,hc _ _ he,e.symm⟩)
    refine ⟨Function.update c a d,?_⟩
    intro x hx y hy he
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · exact (hn _ he).elim
    · exact h2 _ hy' he
    · exact (h2 _ hx' (hs _ _ he)).symm
    · have hx1 : x ≠ a := by rintro rfl; exact ha hx'
      have hy1 : y ≠ a := by rintro rfl; exact ha hy'
      rw [Function.update_of_ne hx1,Function.update_of_ne hy1]
      exact h _ hx' _ hy' he

variable [Fintype A] {f : (Fin k → A) → Y}

def adjacentLabels (f : (Fin k → A) → Y) (b t : ℕ) (y : Y) :=
  (((univ.filter fun u => f u = y).biUnion fun u => (ball u b (2*t)).image f)).erase y

theorem label_edge {x y} :
    y ∈ adjacentLabels f b t x ↔ ∃ u v, f u = x ∧ f v = y ∧ conflict f b (2*t) u v := by
  rw [adjacentLabels,mem_erase]
  constructor
  · rintro ⟨hne,h⟩
    obtain ⟨u,hu,hv⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,e⟩ := mem_image.mp hv
    have e' := (mem_filter.mp hu).2
    exact ⟨u,v,e',e,by rw [e',e];exact hne.symm,(mem_filter.mp hv).2⟩
  · rintro ⟨u,v,rfl,rfl,hne,h⟩
    exact ⟨hne.symm,mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩

theorem quotient_upper (hl : 1 ≤ l)
    (h : ∀ u, (adjacentLabels f b t (f u)).card ≤ l-1) : chi f b t ≤ l := by
  let N := adjacentLabels f b t
  let G (x y : Y) := y ∈ N x
  have hs (x y) (he : G x y) : G y x := by
    obtain ⟨u,v,rfl,rfl,h1,h2⟩ := label_edge.mp he
    exact label_edge.mpr ⟨v,u,rfl,rfl,h1.symm,(dist_symm _ _ _).trans_le h2⟩
  have hn (x) : ¬ G x x := fun h => (mem_erase.mp h).1 rfl
  have hd (x) (hx : x ∈ univ.image f) : (N x).card < l := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact lt_of_le_of_lt (h u) (by omega)
  obtain ⟨c,hc⟩ := greedy hs hn _ hl N hd (fun _ _ h => h)
  refine (chrom_le (c ∘ f) ?_).trans_eq (Fintype.card_fin _)
  intro u v he
  exact hc _ (mem_image_of_mem _ (mem_univ u)) _ (mem_image_of_mem _ (mem_univ v))
    (label_edge.mpr ⟨u,v,rfl,rfl,he⟩)

theorem coset_obstruction [AddCommGroup A] (K : AddSubgroup (Fin k → A))
    (hK : ∀ x y, f x = f y ↔ x-y ∈ K) (hf : Local f b t l) (hl : 2 ≤ l) :
    (∀ x, (adjacentLabels f b t (f x)).card ≤ l-1) ∧ chi f b t ≤ l := by
  suffices h : ∀ x, (adjacentLabels f b t (f x)).card ≤ l-1 from
    ⟨h,quotient_upper (by omega) h⟩
  intro x
  have he : adjacentLabels f b t (f x) ⊆ ((ball x b (2*t)).image f).erase (f x) := by
    intro y hy
    obtain ⟨u,v,h1,rfl,h2,h3⟩ := label_edge.mp hy
    let w := v + (x-u)
    have h4 : f w = f v := by
      rw [hK,show w-v = x-u by unfold w; abel]
      exact (hK _ _).mp h1.symm
    have h5 : neqAt x w = neqAt u v := by
      ext i
      have h6 (a : Fin k) : x a = w a ↔ u a = v a := by
        unfold w
        simp only [Pi.add_apply,Pi.sub_apply]
        rw [← sub_eq_iff_eq_add,sub_sub_cancel]
      simp [neqAt,h6]
    refine mem_erase.mpr ⟨by rwa [← h1,ne_comm],mem_image.mpr ⟨w,?_,h4⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,by unfold dist; rw [h5]; exact h3⟩
  have hx : f x ∈ (ball x b (2*t)).image f :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,by simp [refl_dist]⟩)
  refine (card_le_card he).trans ?_
  rw [card_erase_of_mem hx]
  exact Nat.sub_le_sub_right (hf x) 1

theorem background (hf : Local f b t 3) (z : Y)
    (hz : ∀ u, z ∈ (ball u b (2*t)).image f) : chi f b t ≤ 3 := by
  let T := univ.image f
  let rank (u : Fin k → A) := Fintype.equivFin ↥T ⟨f u,mem_image_of_mem _ (mem_univ _)⟩
  let P (u : Fin k → A) := ∃ v, conflict f b (2*t) u v ∧ f v ≠ z ∧ rank u < rank v
  let c (u) := if f u = z then (none : Option Bool) else some (decide (P u))
  have h0 (u v) (he : conflict f b (2*t) u v) (hu : f u ≠ z) (hv : f v ≠ z)
      (hr : rank u < rank v) : c u ≠ c v := by
    have hp : P u := ⟨v,he,hv,hr⟩
    have hn : ¬ P v := by
      rintro ⟨w,hw,hz',hr'⟩
      let D := ((ball v b (2*t)).image f).erase z
      have h1 : f v ∈ D := mem_erase.mpr ⟨hv,
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,by simp [refl_dist]⟩)⟩
      have h2 : (D.erase (f v)).card ≤ 1 := by
        rw [card_erase_of_mem h1]
        unfold D
        rw [card_erase_of_mem (hz _)]
        have := hf v
        omega
      have h3 : f u ∈ D.erase (f v) := mem_erase.mpr ⟨he.1,mem_erase.mpr ⟨hu,
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(dist_symm _ _ _).trans_le he.2⟩)⟩⟩
      have h4 : f w ∈ D.erase (f v) := mem_erase.mpr ⟨hw.1.symm,mem_erase.mpr ⟨hz',
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hw.2⟩)⟩⟩
      have e : rank u = rank w := by simpa [rank] using card_le_one.mp h2 _ h3 _ h4
      exact (hr.trans hr').ne e
    simp [c,hu,hv,hp,hn]
  refine (chrom_le c ?_).trans (by simp)
  intro u v he
  by_cases hu : f u = z
  · have hv : f v ≠ z := hu ▸ he.1.symm
    simp [c,hu,hv]
  by_cases hv : f v = z
  · simp [c,hu,hv]
  have hne : rank u ≠ rank v := by simpa [rank] using he.1
  rcases lt_or_gt_of_ne hne with h|h
  · exact h0 u v he hu hv h
  · exact (h0 v u ⟨he.1.symm,(dist_symm _ _ _).trans_le he.2⟩ hv hu h).symm

end Cosets

end Merging

section Universal

variable {k r t b m l : ℕ} {A Y : Type}

variable {V : Type} {M : ℕ} {B G : V → V → Prop}

/-- Common point of the two closed one-neighborhoods, equivalently distance ≤ 2. -/
def squareGraph (B : V → V → Prop) (x y : V) := ∃ v, B x v ∧ B y v

structure Node (M : ℕ) where
  a : Fin M
  S : Finset (Fin M)
  T : Finset (Fin M)
  own : a ∈ S
  contained : S ⊆ T
  small : T.card ≤ 3

def adjacent (x y : Node M) :=
  x.a ≠ y.a ∧ x.a ∈ y.T ∧ y.a ∈ x.T ∧
    (x.S ∩ y.S).Nonempty ∧ (x.S ∪ y.S).card ≤ 3

def nodeOf {f : V → Fin M} (hr : ∀ u, B u u) (hs : ∀ u v, B u v → B v u)
    (h : Bounded (squareGraph B) f 3) (x : V) : Node M where
  a := f x
  S := observed f (B x)
  T := observed f (squareGraph B x)
  own := mem_observed.mpr ⟨x,hr x,rfl⟩
  contained := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_observed.mp hi
    exact mem_observed.mpr ⟨v,⟨x,hr x,hs _ _ hv⟩,rfl⟩
  small := h x

theorem node_hom {f : V → Fin M} (hr : ∀ u, B u u) (hs : ∀ u v, B u v → B v u)
    (h : Bounded (squareGraph B) f 3) {x y : V} (he : nearGraph (squareGraph B) f x y) :
    adjacent (nodeOf hr hs h x) (nodeOf hr hs h y) := by
  obtain ⟨⟨v,hx,hy⟩,hne⟩ := he
  refine ⟨hne,mem_observed.mpr ⟨x,⟨v,hy,hx⟩,rfl⟩,mem_observed.mpr ⟨y,⟨v,hx,hy⟩,rfl⟩,
    ⟨f v,mem_inter.mpr ⟨mem_observed.mpr ⟨v,hx,rfl⟩,mem_observed.mpr ⟨v,hy,rfl⟩⟩⟩,?_⟩
  have aux (u : V) (hu : B u v) : observed f (B u) ⊆ observed f (squareGraph B v) := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_observed.mp hi
    exact mem_observed.mpr ⟨w,⟨u,hs _ _ hu,hs _ _ hw⟩,rfl⟩
  exact (card_le_card (union_subset (aux x hx) (aux y hy))).trans (h v)

/-- Orient each edge once. An edge e gives one midpoint in the subdivision. -/
abbrev Edge (G : V → V → Prop) := {e : V × V // G e.1 e.2}
abbrev Subdiv (G : V → V → Prop) := V ⊕ Edge G
def incident (x : V) (e : Edge G) := x = e.val.1 ∨ x = e.val.2

def oneStep (G : V → V → Prop) : Subdiv G → Subdiv G → Prop
  | .inl x,.inl y => x = y
  | .inl x,.inr e => incident x e
  | .inr e,.inl x => incident x e
  | .inr e,.inr d => e = d

def halfLabel (g : V → Node M) (hg : ∀ x y, G x y → adjacent (g x) (g y)) (e : Edge G) :=
  (hg _ _ e.property).2.2.2.1.choose

def splitLabel (g : V → Node M) (hg : ∀ x y, G x y → adjacent (g x) (g y)) :
    Subdiv G → Fin M := Sum.elim (fun x => (g x).a) (halfLabel g hg)

theorem half_mem (g : V → Node M) (hg : ∀ x y, G x y → adjacent (g x) (g y)) (e : Edge G)
    (x : V) (hx : incident x e) : halfLabel g hg e ∈ (g x).S := by
  have h := mem_inter.mp (hg _ _ e.property).2.2.2.1.choose_spec
  rcases hx with rfl|rfl
  · exact h.1
  · exact h.2

theorem near_left (g : V → Node M) (hg : ∀ x y, G x y → adjacent (g x) (g y)) (x : V)
    {v : Subdiv G} (hv : oneStep G v (.inl x)) : splitLabel g hg v ∈ (g x).S := by
  cases v with
  | inl y => change y = x at hv; subst y; exact (g x).own
  | inr e => exact half_mem g hg e x hv

theorem near_right (g : V → Node M) (hg : ∀ x y, G x y → adjacent (g x) (g y)) (e : Edge G)
    {v : Subdiv G} (hv : oneStep G v (.inr e)) (x : V) (hx : incident x e) :
    splitLabel g hg v ∈ (g x).T := by
  cases v with
  | inl y =>
    have h := hg _ _ e.property
    change incident y e at hv
    rcases hx with rfl|rfl <;> rcases hv with rfl|rfl
    · exact (g _).contained (g _).own
    · exact h.2.2.1
    · exact h.2.1
    · exact (g _).contained (g _).own
  | inr d =>
    change d = e at hv
    subst d
    exact (g x).contained (half_mem g hg e x hx)

theorem split_local (g : V → Node M) (hg : ∀ x y, G x y → adjacent (g x) (g y)) :
    Bounded (squareGraph (oneStep G)) (splitLabel g hg) 3 := by
  rintro (x|e)
  · refine le_trans (card_le_card ?_) (g x).small
    intro i hi
    obtain ⟨v,⟨m,hx,hv⟩,rfl⟩ := mem_observed.mp hi
    cases m with
    | inl y =>
      change x = y at hx
      subst y
      exact (g x).contained (near_left g hg x hv)
    | inr e => exact near_right g hg e hv x hx
  · refine le_trans (card_le_card ?_) (hg _ _ e.property).2.2.2.2
    intro i hi
    obtain ⟨v,⟨m,he,hv⟩,rfl⟩ := mem_observed.mp hi
    cases m with
    | inl y =>
      change incident y e at he
      rcases he with rfl|rfl
      · exact mem_union_left _ (near_left g hg _ hv)
      · exact mem_union_right _ (near_left g hg _ hv)
    | inr d =>
      change e = d at he
      subst d
      cases v with
      | inl y =>
        change incident y e at hv
        rcases hv with rfl|rfl
        · exact mem_union_left _ (g _).own
        · exact mem_union_right _ (g _).own
      | inr d =>
        change d = e at hv
        subst d
        exact mem_union_left _ (half_mem g hg e _ (Or.inl rfl))

theorem split_edge (g : V → Node M) (hg : ∀ x y, G x y → adjacent (g x) (g y)) {x y : V}
    (h : G x y) : nearGraph (squareGraph (oneStep G)) (splitLabel g hg) (.inl x) (.inl y) :=
  ⟨⟨.inr ⟨(x,y),h⟩,Or.inl rfl,Or.inr rfl⟩,(hg x y h).1⟩

def shiftNode (x : Tup 3 M) : Node M where
  a := x.val 1
  S := {x.val 0,x.val 1}
  T := {x.val 0,x.val 1,x.val 2}
  own := by simp
  contained := by intro y hy; simp at hy ⊢; tauto
  small := card_le_three

theorem shift_universal (x y : Tup 3 M) (h : Shift x y) :
    adjacent (shiftNode x) (shiftNode y) := by
  have h1 := h.2 1 0 rfl
  have h2 := h.2 2 1 rfl
  refine ⟨(h.1 1).ne,by simp [shiftNode,h1],by simp [shiftNode,h2],
    ⟨x.val 1,by simp [shiftNode,h1]⟩,?_⟩
  refine le_trans (card_le_card ?_)
    (card_le_three (a := x.val 0) (b := y.val 0) (c := y.val 1))
  intro z hz
  simp [shiftNode,h1] at hz ⊢
  tauto

theorem split_chromatic [Fintype V] (g : V → Node M)
    (hg : ∀ x y, G x y → adjacent (g x) (g y)) :
    chrom G ≤ chrom (nearGraph (squareGraph (oneStep G)) (splitLabel g hg)) := by
  let H := nearGraph (squareGraph (oneStep G)) (splitLabel g hg)
  obtain ⟨c,hc⟩ := chrom_attain (R := H) (fun _ h => h.2 rfl)
  refine (chrom_le (fun x => c (.inl x)) ?_).trans_eq (Fintype.card_fin _)
  exact fun _ _ h => hc _ _ (split_edge g hg h)

theorem subdivided_shift (M : ℕ) :
    ∃ f : Subdiv (@Shift 3 M) → Fin M,
      Bounded (squareGraph (oneStep (@Shift 3 M))) f 3 ∧
      (∀ x y, Shift x y → nearGraph (squareGraph (oneStep (@Shift 3 M))) f (.inl x) (.inl y)) ∧
      shiftChi 3 M ≤ chrom (nearGraph (squareGraph (oneStep (@Shift 3 M))) f) :=
  ⟨_,split_local shiftNode shift_universal,fun _ _ h => split_edge shiftNode shift_universal h,
    split_chromatic shiftNode shift_universal⟩

abbrev Family (C : ℕ) := Finset (Finset (Fin C))
def downsets (C : ℕ) := univ.filter fun D : Family C => ∀ s ∈ D, ∀ t ⊆ s, t ∈ D

def tripleOf (a b c : Fin M) (ha : a < b) (hb : b < c) : Tup 3 M :=
  ⟨fun i => if i = 0 then a else if i = 1 then b else c,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega⟩

theorem triple_edge {a b c d : Fin M} (ha : a < b) (hb : b < c) (hc : c < d) :
    Shift (tripleOf a b c ha hb) (tripleOf b c d hb hc) := by
  constructor
  · intro i
    fin_cases i <;> simp [tripleOf] <;> omega
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [tripleOf] at h ⊢

theorem downset_bound {C : ℕ} (h : shiftChi 3 M ≤ C) : M ≤ (downsets C).card := by
  obtain ⟨c,hc⟩ := chrom_attain (R := @Shift 3 M) (shift_irrefl (by decide))
  let p := Fin.castLE h ∘ c
  let g (a b : Fin M) := univ.filter fun i : Fin C =>
    ∃ (x : Fin M) (hx : x < a) (ha : a < b), p (tripleOf x a b hx ha) = i
  let D (b : Fin M) := univ.filter fun s : Finset (Fin C) => ∃ a < b, s ⊆ g a b
  have hd (b : Fin M) : D b ∈ downsets C := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro s hs t ht
    obtain ⟨a,ha,hsub⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_univ _,a,ha,ht.trans hsub⟩
  have hne (b d : Fin M) (hb : b < d) : D b ≠ D d := by
    intro e
    have h1 : g b d ∈ D b := e.symm ▸ (show g b d ∈ D d from
      mem_filter.mpr ⟨mem_univ _,b,hb,Subset.rfl⟩)
    obtain ⟨a,ha,hsub⟩ := (mem_filter.mp h1).2
    have h2 : p (tripleOf a b d ha hb) ∈ g b d := mem_filter.mpr ⟨mem_univ _,a,ha,hb,rfl⟩
    obtain ⟨x,hx,ha',he⟩ := (mem_filter.mp (hsub h2)).2
    exact hc _ _ (triple_edge hx ha hb) (Fin.castLE_injective h he)
  have hi : Function.Injective D := by
    intro a b e
    rcases lt_trichotomy a b with h'|h'|h'
    · exact (hne a b h' e).elim
    · exact h'
    · exact (hne b a h' e.symm).elim
  have hh : (univ.image D).card ≤ (downsets C).card := card_le_card (by
    intro z hz; obtain ⟨b,_,rfl⟩ := mem_image.mp hz; exact hd b)
  rwa [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hh

theorem triple_diverges :
    Filter.Tendsto (shiftChi 3) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro C
  filter_upwards [Filter.eventually_gt_atTop (downsets C).card] with M hM
  exact le_of_not_ge fun h => hM.not_ge (downset_bound h)

end Universal

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
