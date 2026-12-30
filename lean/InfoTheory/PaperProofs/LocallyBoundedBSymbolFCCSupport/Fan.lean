module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Merging

/-! Fan splitting with optimal local palettes and a two-color obstruction. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Fan

variable {k r t b m l : ℕ} {A Y : Type}

namespace Fan

variable {V : Type} {n s M : ℕ} {G : V → V → Prop} {e : V ≃ Fin n}

def Simple (G : V → V → Prop) := (∀ x, ¬G x x) ∧ (∀ x y, G x y → G y x)

def localColor [Fintype V] (G : V → V → Prop) (s : ℕ) (f : V → Y) :=
  (∀ x y, G x y → f x ≠ f y) ∧
  ∀ x, ((insert x (univ.filter (G x))).image f).card ≤ s

def degreeBound [Fintype V] (G : V → V → Prop) (d : ℕ) :=
  ∀ x, (univ.filter (G x)).card ≤ d

def localNumber [Fintype V] (G : V → V → Prop) :=
  sInf {s | ∃ (Y : Type) (f : V → Y), localColor G s f}

theorem local_le [Fintype V] {f : V → Y} (h : localColor G s f) : localNumber G ≤ s :=
  Nat.sInf_le ⟨Y,f,h⟩

theorem local_min [Fintype V] (h : Simple G) {m : ℕ}
    (H : ∀ (Y : Type) (f : V → Y), localColor G (localNumber G) f → m ≤ localNumber G) :
    m ≤ localNumber G := by
  have h1 : localNumber G ∈ {s | ∃ (Y : Type) (f : V → Y), localColor G s f} := by
    apply Nat.sInf_mem
    exact ⟨Fintype.card V,V,id,fun x y hx he => h.1 x (by rwa [← (show x = y from he)] at hx),
      fun _ => card_le_univ _⟩
  obtain ⟨Y,f,hf⟩ := h1
  exact H Y f hf

theorem local_clique [Fintype V] (h : Simple G) {C : Type} [Fintype C] [Nonempty C]
    (v : C → V) (hv : ∀ x y, x ≠ y → G (v x) (v y)) : Fintype.card C ≤ localNumber G := by
  apply local_min h
  intro Y f hf
  obtain ⟨a⟩ := (inferInstance : Nonempty C)
  have hi : Function.Injective (f ∘ v) := by
    intro x y he
    by_contra hne
    exact hf.1 _ _ (hv x y hne) he
  rw [← card_univ,← card_image_of_injective _ hi]
  apply le_trans _ (hf.2 (v a))
  apply card_le_card
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  apply mem_image_of_mem
  by_cases e : a = j
  · subst j; exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hv a j e⟩)

/-- One external port per possible neighbor. The two junction ports attach to adjacent cliques. -/
abbrev Role (n s : ℕ) := (Fin n × Fin s) ⊕ (Fin n ⊕ Fin (n+1))
abbrev Point (V : Type) (n s : ℕ) := V × Role n s

def core (v : V) (i : Fin n) (a : Fin s) : Point V n s := (v,.inl (i,a))
def port (v : V) (i : Fin n) : Point V n s := (v,.inr (.inl i))
def joint (v : V) (i : Fin (n+1)) : Point V n s := (v,.inr (.inr i))

def linked (i : Fin n) (p : Fin n ⊕ Fin (n+1)) : Prop :=
  match p with
  | .inl j => i = j
  | .inr j => j = i.castSucc ∨ j = i.succ

def Edge (s : ℕ) (e : V ≃ Fin n) (G : V → V → Prop)
    (x y : Point V n s) : Prop :=
  match x.2,y.2 with
  | .inl (i,a), .inl (j,b) => x.1 = y.1 ∧ i = j ∧ a ≠ b
  | .inl (i,_), .inr p => x.1 = y.1 ∧ linked i p
  | .inr p, .inl (i,_) => x.1 = y.1 ∧ linked i p
  | .inr (.inl i),.inr (.inl j) => G x.1 y.1 ∧ i = e y.1 ∧ j = e x.1
  | _,_ => False

theorem simple (h : Simple G) (s : ℕ) (e : V ≃ Fin n) : Simple (Edge s e G) := by
  constructor
  · rintro ⟨v,⟨i,a⟩|i|j⟩ <;> simp [Edge,h.1]
  rintro ⟨v,⟨i,a⟩|i|j⟩ ⟨w,⟨p,b⟩|p|q⟩ <;> simp only [Edge] <;> first
    | exact fun he => ⟨he.1.symm,he.2.1.symm,he.2.2.symm⟩
    | exact fun he => ⟨he.1.symm,he.2⟩
    | exact fun he => ⟨h.2 _ _ he.1,he.2.2,he.2.1⟩
    | exact id

theorem link_bound (p : Fin n ⊕ Fin (n+1)) :
    (univ.filter (fun i : Fin n => linked i p)).card ≤ 2 := by
  cases p with
  | inl j => refine le_trans (card_le_card (t := {j}) ?_) (by simp); intro x hx; exact mem_singleton.mpr (mem_filter.mp hx).2
  | inr j =>
    let f (i : Fin n) := decide (j = i.castSucc)
    apply le_trans _ (show (univ : Finset Bool).card ≤ 2 by simp)
    refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
    intro a ha b hb he
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    simp [f] at he
    simp [linked] at h1 h2
    by_cases hh : j = a.castSucc
    · exact Fin.castSucc_injective _ (hh.symm.trans (he.mp hh))
    exact Fin.succ_injective _ ((h1.resolve_left hh).symm.trans (h2.resolve_left (mt he.mpr hh)))

variable [Fintype V]

theorem degree (hs : 2 ≤ s) (e : V ≃ Fin n) (G : V → V → Prop) :
    degreeBound (Edge s e G) (2*s) := by
  rintro ⟨v,⟨i,a⟩|p⟩
  · let S := (univ.erase a).image (core v i)
    let T : Finset (Point V n s) := {port v i,joint v i.castSucc,joint v i.succ}
    have h1 : S.card ≤ s-1 := card_image_le.trans (by simp)
    have h2 : T.card ≤ 3 := card_le_three
    refine le_trans (card_le_card (t := S ∪ T) ?_) ((card_union_le _ _).trans (by omega))
    rintro ⟨w,⟨j,b⟩|j|j⟩ hy
    · obtain ⟨_,rfl,rfl,h⟩ := mem_filter.mp hy
      exact mem_union_left _ (mem_image.mpr ⟨b,mem_erase.mpr ⟨h.symm,mem_univ _⟩,rfl⟩)
    · obtain ⟨_,rfl,rfl⟩ := mem_filter.mp hy
      exact mem_union_right _ (mem_insert_self _ _)
    · obtain ⟨_,rfl,hj⟩ := mem_filter.mp hy
      rcases hj with rfl|rfl <;> simp [T,joint]
  let S := univ.filter fun i : Fin n => linked i p
  let T := S.biUnion (fun i => univ.image (core (s := s) v i))
  have h1 : T.card ≤ S.card*s :=
    card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le)).trans (by simp))
  cases p with
  | inl i =>
    have h2 : S.card ≤ 1 := by
      refine le_trans (card_le_card (t := {i}) ?_) (by simp); intro x hx; exact mem_singleton.mpr (mem_filter.mp hx).2
    have h3 : T.card ≤ s := h1.trans ((Nat.mul_le_mul_right s h2).trans_eq (one_mul s))
    refine le_trans (card_le_card (t := insert (port (s := s) (e.symm i) (e v)) T) ?_)
      ((card_insert_le _ _).trans (by omega))
    rintro ⟨w,⟨j,b⟩|j|j⟩ hy
    · obtain ⟨_,rfl,hj⟩ := mem_filter.mp hy
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,
        mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩)
    · obtain ⟨_,_,he,rfl⟩ := mem_filter.mp hy
      exact mem_insert.mpr (Or.inl (by rw [he,Equiv.symm_apply_apply];rfl))
    exact ((mem_filter.mp hy).2 : False).elim
  | inr j =>
    apply le_trans _ (h1.trans (Nat.mul_le_mul_right s (link_bound _)))
    apply card_le_card
    rintro ⟨w,⟨i,b⟩|i|i⟩ hy
    · obtain ⟨_,rfl,hj⟩ := mem_filter.mp hy
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩
    · exact ((mem_filter.mp hy).2 : False).elim
    exact ((mem_filter.mp hy).2 : False).elim

end Fan

end Fan

section FanColor

variable {k r t b m l : ℕ} {A Y : Type}

namespace Fan

variable {V : Type} {n s M : ℕ} {G : V → V → Prop} {e : V ≃ Fin n}

def localMap (a : V → Y) (p : V → Fin s → Y) (x : Point V n s) :=
  match x.2 with
  | .inl (_,i) => p x.1 i
  | .inr _ => a x.1

theorem local_proper (a : V → Y) (p : V → Fin s → Y)
    (hi : ∀ v, Function.Injective (p v)) (hn : ∀ v j, a v ≠ p v j)
    (h : ∀ v w, G v w → a v ≠ a w) :
    ∀ x y, Edge s e G x y → localMap a p x ≠ localMap a p y := by
  rintro ⟨v,⟨i,b⟩|i|i⟩ ⟨w,⟨j,c⟩|j|j⟩ <;> simp only [Edge,localMap]
  · rintro ⟨rfl,rfl,hne⟩;exact (hi _).ne hne
  · rintro ⟨rfl,_⟩;exact (hn _ _).symm
  · rintro ⟨rfl,_⟩;exact (hn _ _).symm
  · rintro ⟨rfl,_⟩;exact hn _ _
  · exact fun h1 => h _ _ h1.1
  · simp
  · rintro ⟨rfl,_⟩;exact hn _ _
  · simp
  · simp

theorem local_cover (a : V → Y) (p : V → Fin s → Y)
    (h : ∀ v w, G v w → ∃ j, a w = p v j)
    (x y : Point V n s) (he : Edge s e G x y ∨ x = y) :
    localMap a p y ∈ insert (a x.1) (univ.image (p x.1)) := by
  rcases x with ⟨v,u⟩
  rcases y with ⟨w,z⟩
  by_cases hw : v = w
  · subst w
    rcases z with ⟨j,c⟩|p
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ c))
    exact mem_insert_self _ _
  have h1 := he.resolve_right (fun e => hw (congrArg Prod.fst e))
  rcases u with ⟨i,b⟩|i|i <;> rcases z with ⟨j,c⟩|j|j <;> simp [Edge,hw] at h1
  obtain ⟨j,hj⟩ := h _ _ h1.1
  exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,hj.symm⟩)

variable [Fintype V]

theorem local_upper (a : V → Y) (p : V → Fin s → Y)
    (hi : ∀ v, Function.Injective (p v)) (hn : ∀ v j, a v ≠ p v j)
    (h : ∀ v w, G v w → a v ≠ a w)
    (hg : ∀ v w, G v w → ∃ j, a w = p v j) :
    localNumber (Edge s e G) ≤ s+1 := by
  apply local_le (f := localMap a p)
  refine ⟨local_proper a p hi hn h,fun x => ?_⟩
  apply le_trans _ (card_insert_le (a x.1) (univ.image (p x.1)) |>.trans
    (Nat.add_le_add_right (card_image_le.trans (by simp)) 1))
  apply card_le_card
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  apply local_cover a p hg
  rcases (@mem_insert _ (fun a b => Classical.propDecidable (a=b)) _ _ _).mp hy with rfl|hy
  · exact Or.inr rfl
  exact Or.inl (mem_filter.mp hy).2

theorem local_lower (h : Simple G) (v : V) (i : Fin n) :
    s+1 ≤ localNumber (Edge s e G) := by
  let f : Option (Fin s) → Point V n s
    | none => port v i
    | some a => core v i a
  have h1 (x y : Option (Fin s)) (hne : x ≠ y) : Edge s e G (f x) (f y) := by
    cases x <;> cases y <;> simp_all [Edge,f,core,port,linked]
  simpa using local_clique (simple h s e) f h1

def two (s : ℕ) (e : V ≃ Fin n) (x : Point V n s) : Fin s ⊕ Bool :=
  match x.2 with
  | .inl (_,b) => .inl b
  | .inr (.inl i) => .inr (decide (e x.1 < i))
  | .inr (.inr _) => .inr false

omit [Fintype V] in
theorem upper (h : Simple G) (s : ℕ) (e : V ≃ Fin n) : chrom (Edge s e G) ≤ s+2 := by
  refine (chrom_le (two s e) ?_).trans (by simp)
  rintro ⟨v,⟨i,b⟩|i|i⟩ ⟨w,⟨j,c⟩|j|j⟩ <;> simp [Edge,two]
  intro hvw hi hj
  have hne : e v ≠ e w := e.injective.ne (fun he => h.1 w (he ▸ hvw))
  omega

omit [Fintype V] in
theorem same (s : ℕ) (e : V ≃ Fin n) (f : Point V n s → Fin (s+1))
    (hf : ∀ x y, Edge s e G x y → f x ≠ f y) (v : V) (i : Fin n)
    (x y : Point V n s) (hx : ∀ j, Edge s e G (core v i j) x)
    (hy : ∀ j, Edge s e G (core v i j) y) : f x = f y := by
  by_contra hne
  let g : Fin s ⊕ Bool → Fin (s+1)
    | .inl j => f (core v i j)
    | .inr true => f x
    | .inr false => f y
  have hi : Function.Injective g := by
    rintro (a|_|_) (b|_|_) he <;> simp only [g] at he
    · by_cases h : a = b
      · rw [h]
      exact (hf _ _ (show Edge s e G (core v i a) (core v i b) from ⟨rfl,rfl,h⟩) he).elim
    · exact (hf _ _ (hy a) he).elim
    · exact (hf _ _ (hx a) he).elim
    · exact (hf _ _ (hy b) he.symm).elim
    · rfl
    · exact (hne he.symm).elim
    · exact (hf _ _ (hx b) he.symm).elim
    · exact (hne he).elim
    · rfl
  have h1 := Fintype.card_le_of_injective _ hi
  simp at h1

omit [Fintype V] in
theorem all_ports (s : ℕ) (e : V ≃ Fin n) (f : Point V n s → Fin (s+1))
    (hf : ∀ x y, Edge s e G x y → f x ≠ f y) (v : V) (i : Fin n) :
    f (port v i) = f (joint v 0) := by
  have hj (j : Fin (n+1)) : f (joint v j) = f (joint v 0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      refine Eq.trans ?_ ih
      exact same s e f hf v j _ _ (fun _ => ⟨rfl,Or.inr rfl⟩) (fun _ => ⟨rfl,Or.inl rfl⟩)
  exact (same s e f hf v i (port v i) (joint v i.castSucc) (fun _ => ⟨rfl,rfl⟩)
    (fun _ => ⟨rfl,Or.inl rfl⟩)).trans (hj _)

theorem exact_chrom (s : ℕ) (e : V ≃ Fin n) (h : Simple G) (hc : s+1 < chrom G) :
    chrom (Edge s e G) = s+2 := by
  apply le_antisymm (upper h s e)
  by_contra! h'
  obtain ⟨f,hf⟩ := chrom_attain (simple h s e).1
  let g := Fin.castLE (show chrom (Edge s e G) ≤ s+1 by omega) ∘ f
  have hg : ∀ x y, Edge s e G x y → g x ≠ g y :=
    fun x y h => (Fin.castLE_injective _).ne (hf x y h)
  have h1 : chrom G ≤ s+1 := by
    refine (chrom_le (fun v => g (joint v 0)) ?_).trans (Fintype.card_fin _).le
    intro v w h
    rw [← all_ports s e g hg v (e w),← all_ports s e g hg w (e v)]
    exact hg _ _ ⟨h,rfl,rfl⟩
  exact hc.not_ge h1

end Fan

end FanColor

section FanShift

variable {k r t b m l : ℕ} {A Y : Type}

namespace Fan

variable {V : Type} {n s M : ℕ} {G : V → V → Prop} {e : V ≃ Fin n}

def both (x y : Tup 3 M) := Shift x y ∨ Shift y x

theorem both_simple (M : ℕ) : Simple (@both M) := by
  refine ⟨fun x h => ?_,fun x y h => h.symm⟩
  rcases h with h|h <;> exact (lt_irrefl _ (h.1 0))

theorem both_chrom (M : ℕ) : shiftChi 3 M ≤ chrom (@both M) := by
  obtain ⟨f,hf⟩ := chrom_attain (both_simple M).1
  exact (chrom_le f (fun x y h => hf x y (Or.inl h))).trans_eq (Fintype.card_fin _)

def center (s : ℕ) (x : Tup 3 M) : Fin M ⊕ Fin s := .inl (x.val 1)

def sides (x : Tup 3 M) (i : Fin s) : Fin M ⊕ Fin s :=
  if i.val = 0 then .inl (x.val 0) else if i.val = 1 then .inl (x.val 2) else .inr i

theorem side_inj (x : Tup 3 M) : Function.Injective (sides (s := s) x) := by
  intro i j h
  have he := (x.property (by decide : (0:Fin 3) < 2)).ne
  unfold sides at h
  split_ifs at h <;> simp_all [he.symm] <;> omega

theorem center_ne (x : Tup 3 M) (i : Fin s) : center s x ≠ sides x i := by
  have h1 := (x.property (by decide : (0:Fin 3) < 1)).ne
  have h2 := (x.property (by decide : (1:Fin 3) < 2)).ne
  unfold sides center
  split_ifs <;> simp [h1.symm,h2]

theorem centers_proper (s : ℕ) (x y : Tup 3 M) (h : both x y) : center s x ≠ center s y := by
  rcases h with h|h
  · exact fun e => (h.1 1).ne (Sum.inl.inj e)
  exact fun e => (h.1 1).ne (Sum.inl.inj e.symm)

theorem sides_cover (hs : 2 ≤ s) (x y : Tup 3 M) (h : both x y) :
    ∃ j, center s y = sides x j := by
  rcases h with h|h
  · exact ⟨⟨1,by omega⟩,by simp [center,sides,h.2 2 1 rfl]⟩
  exact ⟨⟨0,by omega⟩,by simp [center,sides,h.2 1 0 rfl]⟩

theorem fan_split (hl : 3 ≤ l) :
    ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop), Simple G ∧ localNumber G = l ∧
    chrom G = l+1 ∧ degreeBound G (2*l-2) := by
  let s := l-1
  have hs : 2 ≤ s := by omega
  let M := (downsets l).card+3
  have hm : 3 ≤ M := by unfold M;omega
  have hc : s+1 < chrom (@both M) := by
    by_contra! h
    have h1 := downset_bound (show shiftChi 3 M ≤ l from (both_chrom M).trans (by omega))
    unfold M at h1;omega
  let v : Tup 3 M := tripleOf ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
    (by rw [Fin.lt_def]; exact Nat.zero_lt_one) (by rw [Fin.lt_def]; exact Nat.lt_succ_self 1)
  let e := Fintype.equivFin (Tup 3 M)
  refine ⟨_,inferInstance,Edge s e both,simple (both_simple M) s e,?_,?_,?_⟩
  · rw [show l = s+1 by omega]
    exact le_antisymm (local_upper (center s) sides side_inj center_ne
      (centers_proper _) (sides_cover hs)) (local_lower (both_simple M) v (e v))
  · rw [exact_chrom _ _ (both_simple M) hc];omega
  rw [show 2*l-2 = 2*s by omega]
  exact degree hs _ _

variable [Fintype V]

theorem local_two (h : Simple G) (hf : localNumber G ≤ 2) : chrom G ≤ 2 := by
  have hex : ∃ (Y : Type) (f : V → Y), localColor G (localNumber G) f := by
    apply Nat.sInf_mem (s := {s | ∃ (Y : Type) (f : V → Y), localColor G s f})
    exact ⟨Fintype.card V,V,id,fun x y hx he => h.1 x (by rwa [← (show x = y from he)] at hx),
      fun _ => card_le_univ _⟩
  obtain ⟨Y,f,h1,h2⟩ := hex
  let S := univ.image f
  let c (x : V) := Fintype.equivFin ↥S ⟨f x,mem_image_of_mem _ (mem_univ x)⟩
  have hi (x y : V) (he : G x y) : c x ≠ c y := fun e =>
    h1 _ _ he (congrArg Subtype.val ((Fintype.equivFin ↥S).injective e))
  have hu (x y z : V) (he : G x y) (he' : G x z) : c y = c z := by
    have h3 := (h2 x).trans hf
    by_cases hh : f y = f z
    · exact congrArg (Fintype.equivFin ↥S) (Subtype.ext hh)
    have hsub : {f x,f y,f z} ⊆ (insert x (univ.filter (G x))).image f := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_image_of_mem _ (mem_insert_self _ _),
        mem_image_of_mem _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,he⟩)),
        mem_image_of_mem _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,he'⟩))⟩
    have h4 := (card_le_card hsub).trans h3
    simp [h1 x y he,h1 x z he',hh] at h4
  let g (x : V) := decide (∃ y, G x y ∧ c x < c y)
  refine (chrom_le g ?_).trans (by simp)
  intro x y he hxy
  simp [g] at hxy
  rcases lt_or_gt_of_ne (hi x y he) with h'|h'
  · obtain ⟨z,hz,hz'⟩ := hxy.mp ⟨y,he,h'⟩
    rw [hu y z x hz (h.2 _ _ he)] at hz'
    exact h'.not_ge hz'.le
  obtain ⟨z,hz,hz'⟩ := hxy.mpr ⟨x,h.2 _ _ he,h'⟩
  rw [hu x z y hz he] at hz'
  exact h'.not_ge hz'.le

end Fan

end FanShift

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
