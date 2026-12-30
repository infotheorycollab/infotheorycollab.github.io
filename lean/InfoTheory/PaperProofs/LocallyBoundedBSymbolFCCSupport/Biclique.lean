module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Projective
public import Mathlib.Logic.Equiv.Fintype

/-! Distance-two rigidity, equality examples, and binary pair coupling. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Biclique

variable {k r t b m l : ℕ} {A Y : Type}

variable {n : ℕ}
def dif (x y : Fin k → A) := univ.filter fun i => x i ≠ y i

theorem mem_dif {x y : Fin k → A} {i : Fin k} : i ∈ dif x y ↔ x i ≠ y i := by simp [dif]

theorem hdif (x y : Fin k → A) : (dif x y).card = dist 1 x y := (ham_card x y).symm

theorem project_dist (e : Fin n ↪ Fin k) (x y : Fin k → A) :
    dist 1 (x ∘ e) (y ∘ e) ≤ dist 1 x y := by
  rw [← hdif,← hdif]
  exact card_le_card_of_injOn e (fun _ hi => mem_dif.mpr ((mem_dif (x := x ∘ e) (y := y ∘ e)).mp hi)) e.injective.injOn

theorem project_unique (e : Fin n ↪ Fin k) {x y z : Fin k → A}
    (hy : dist 1 x y ≤ 2) (hz : dist 1 x z ≤ 2) (he : y ∘ e = z ∘ e)
    (h : 2 ≤ dist 1 (x ∘ e) (y ∘ e)) : y = z := by
  let S := (dif (x ∘ e) (y ∘ e)).image e
  have hs : 2 ≤ S.card := by unfold S; rwa [card_image_of_injective _ e.injective,hdif]
  have h1 (w : Fin k → A) (hw : dist 1 x w ≤ 2) (he' : y ∘ e = w ∘ e) : S = dif x w := by
    refine eq_of_subset_of_card_le ?_ (by rw [hdif]; omega)
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rw [he'] at ha
    exact mem_dif.mpr ((mem_dif (x := x ∘ e) (y := w ∘ e)).mp ha)
  funext i
  by_cases hi : i ∈ S
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact congrFun he a
  · have h2 : i ∉ dif x y := by rwa [← h1 y hy rfl]
    have h3 : i ∉ dif x z := by rwa [← h1 z hz he]
    simp only [mem_dif,not_not] at h2 h3
    exact h2.symm.trans h3

def thresholdH (q : ℕ) := if q = 2 then 5 else max (q^2+1) (6*q-5)

variable [Fintype A] [Nontrivial A]
def Cross (U W : Finset (Fin k → A)) :=
  ∀ u ∈ U, ∀ w ∈ W, dist 1 u w ≤ 2

variable {U W : Finset (Fin k → A)}

omit [Fintype A] [Nontrivial A] in
theorem Cross.flip (h : Cross U W) : Cross W U :=
  fun _ hw _ hu => (dist_symm _ _ _).trans_le (h _ hu _ hw)

def far (x : Fin 3 → A) := univ.filter fun y : Fin 3 → A => ∀ i, x i ≠ y i

omit [Nontrivial A] in
theorem far_card (x : Fin 3 → A) : (far x).card = (Fintype.card A-1)^3 := by
  have he : far x = Fintype.piFinset (fun j => univ.erase (x j)) := by
    ext y; simp [far,Fintype.mem_piFinset,ne_comm]
  rw [he,Fintype.card_piFinset]
  simp [card_erase_of_mem]

omit [Nontrivial A] in
theorem far_inter {x y : Fin 3 → A} (h : ∀ i, x i ≠ y i) :
    (far x ∩ far y).card = (Fintype.card A-2)^3 := by
  have he : far x ∩ far y = Fintype.piFinset (fun j => (univ.erase (x j)).erase (y j)) := by
    ext z; simp [far,Fintype.mem_piFinset,ne_comm,forall_and,and_comm]
  have he' (j) : ((univ.erase (x j)).erase (y j)).card = Fintype.card A-2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨(h j).symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ]
    omega
  rw [he,Fintype.card_piFinset]
  simp [he']

omit [Nontrivial A] in
theorem far_dist {x y : Fin 3 → A} (h : y ∈ far x) : dist 1 x y = 3 := by
  rw [← hdif,show dif x y = univ by
    ext i; simp [mem_dif,(mem_filter.mp h).2 i],card_univ,Fintype.card_fin]

theorem cross_three {x y : Fin 3 → A} (h : ∀ i, x i ≠ y i)
    (T : Finset (Fin 3 → A)) (ht : ∀ w ∈ T, dist 1 x w ≤ 2 ∧ dist 1 y w ≤ 2) :
    T.card ≤ 6*Fintype.card A-6 := by
  have hd : Disjoint T (far x ∪ far y) := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨h1,h2⟩ := ht w hw
    rcases mem_union.mp hw' with he|he
    · rw [far_dist he] at h1; omega
    · rw [far_dist he] at h2; omega
  have h1 := card_le_univ (T ∪ (far x ∪ far y))
  have h2 := card_union_add_card_inter (far x) (far y)
  rw [card_union_of_disjoint hd,Fintype.card_fun,Fintype.card_fin] at h1
  rw [far_inter h,far_card,far_card] at h2
  have hq : 2 ≤ Fintype.card A := Fintype.one_lt_card
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hq
  rw [hm] at h1 h2 ⊢
  rw [show 2+m-1 = m+1 by omega,show 2+m-2=m by omega] at h2
  ring_nf at h1 h2 ⊢
  omega

omit [Nontrivial A] in
theorem binary_three {U W : Finset (Fin 3 → A)} (hq : Fintype.card A = 2) (h : Cross U W) :
    U.card + W.card ≤ 8 := by
  let e := Fintype.equivFinOfCardEq hq
  let f (a : A) := e.symm (Fin.rev (e a))
  have hn (a) : a ≠ f a := by
    intro he
    have h' := congrArg e he
    simp only [f,Equiv.apply_symm_apply] at h'
    have := congrArg Fin.val h'
    simp [Fin.val_rev] at this
    omega
  have hi : Function.Injective (fun u : Fin 3 → A => f ∘ u) := by
    intro u v he; funext i
    have hh : f (u i) = f (v i) := congrFun he i
    exact e.injective (Fin.rev_injective (e.symm.injective hh))
  have hd : Disjoint (U.image fun u => f ∘ u) W := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have h1 := h u hu _ hx'
    rw [far_dist (y := f ∘ u) (mem_filter.mpr ⟨mem_univ _,fun i => hn (u i)⟩)] at h1
    omega
  have h2 := card_le_univ ((U.image fun u => f ∘ u) ∪ W)
  rw [card_union_of_disjoint hd,card_image_of_injective _ hi] at h2
  simpa [hq] using h2

/-- Three disagreement coordinates separate the opposite side of a cross-family.
A projected word has distance at least two to one endpoint, fixing the omitted coordinates. -/
theorem cross_diameter (hu : thresholdH (Fintype.card A) ≤ U.card)
    (hw : thresholdH (Fintype.card A) ≤ W.card) (h : Cross U W) : Cross U U := by
  intro x hx y hy
  by_contra! hxy
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card ↥(dif x y) by simpa [hdif])
  let e : Fin 3 ↪ Fin k := ⟨fun i => (g i).val,Subtype.val_injective.comp g.injective⟩
  let π (u : Fin k → A) := u ∘ e
  have he (i) : π x i ≠ π y i := (mem_dif (x := x) (y := y)).mp (g i).property
  have h3 : dist 1 (π x) (π y) = 3 := far_dist (mem_filter.mpr ⟨mem_univ _,he⟩)
  have hi : Set.InjOn π ↑W := by
    intro a ha c hc eq
    have hd := dist_triangle 1 (π x) (π a) (π y)
    rw [dist_symm 1 (π a) (π y)] at hd
    rcases (by omega : 2 ≤ dist 1 (π x) (π a) ∨ 2 ≤ dist 1 (π y) (π a)) with h1|h1
    · exact project_unique e (h _ hx _ ha) (h _ hx _ hc) eq h1
    · exact project_unique e (h _ hy _ ha) (h _ hy _ hc) eq h1
  have hπ : Cross (U.image π) (W.image π) := by
    intro a ha c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    exact (project_dist e _ _).trans (h u hu w hw)
  by_cases hq : Fintype.card A = 2
  · have hw5 : 5 ≤ W.card := by simpa [thresholdH,hq] using hw
    have hu5 : 5 ≤ U.card := by simpa [thresholdH,hq] using hu
    have hj : Set.InjOn π ↑U := by
      intro a ha c hc eq
      have h4 : ∃ w ∈ W, 2 ≤ dist 1 (π w) (π a) := by
        by_contra! hf
        have hs : W.image π ⊆ ball (π a) 1 1 := by
          intro z hz
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
          exact mem_filter.mpr ⟨mem_univ _,by rw [dist_symm]; exact Nat.le_of_lt_succ (hf w hw)⟩
        have h5 := card_le_card hs
        rw [card_image_of_injOn hi,radius_one,hq] at h5
        omega
      obtain ⟨w,hw,h4⟩ := h4
      exact project_unique e (h.flip _ hw _ ha) (h.flip _ hw _ hc) eq h4
    have h5 := binary_three hq hπ
    rw [card_image_of_injOn hi,card_image_of_injOn hj] at h5
    omega
  · have h4 := cross_three he (W.image π) fun w hmem =>
      ⟨hπ _ (mem_image_of_mem _ hx) w hmem,hπ _ (mem_image_of_mem _ hy) w hmem⟩
    rw [card_image_of_injOn hi] at h4
    rw [thresholdH,ite_eq_right hq] at hw
    have hq' : 2 ≤ Fintype.card A := Fintype.one_lt_card
    omega

end Biclique

section Arms

variable {k r t b m l : ℕ} {A Y : Type}

variable {x y z w u : Fin k → A} {i j p : Fin k} {T : Finset (Fin k → A)}

theorem two_disagreements (h : dist 1 x y ≤ 2) (hi : x i ≠ y i) (hj : x j ≠ y j)
    (hne : i ≠ j) {p} (hpi : p ≠ i) (hpj : p ≠ j) : x p = y p := by
  have hs : ({i,j} : Finset _) = dif x y :=
    eq_of_subset_of_card_le (insert_subset (mem_dif.mpr hi) (singleton_subset_iff.mpr (mem_dif.mpr hj)))
      (by rw [hdif]; simpa [hne])
  by_contra e
  have : p ∈ dif x y := mem_dif.mpr e
  rw [← hs] at this
  simp [hpi,hpj] at this

theorem one_disagreement (h : dist 1 x y ≤ 1) (hi : x i ≠ y i)
    (hp : p ≠ i) : x p = y p := by
  rw [← hdif] at h
  by_contra e
  exact hp (card_le_one.mp h p (mem_dif.mpr e) i (mem_dif.mpr hi))

structure Arm (z x : Fin k → A) (i : Fin k) : Prop where
  diff : z i ≠ x i
  same : ∀ j, j ≠ i → z j = x j

theorem Arm.close (h : Arm z x i) : dist 1 z x ≤ 1 := by
  rw [← hdif,← card_singleton i]
  apply card_le_card
  intro p hp
  exact mem_singleton.mpr (by by_contra e; exact mem_dif.mp hp (h.same p e))

theorem Arm.hit (h : Arm z x i) (hw : 2 ≤ dist 1 z w) (hwx : dist 1 x w ≤ 2) :
    z i ≠ w i := by
  intro e
  have hs : insert i (dif z w) ⊆ dif x w := by
    intro p hp0
    rw [mem_dif]
    rcases mem_insert.mp hp0 with rfl|hp
    · exact fun hh => h.diff (e.trans hh.symm)
    have hpi : p ≠ i := by rintro rfl; exact (mem_dif.mp hp) e
    rw [← h.same p hpi]
    exact mem_dif.mp hp
  have hcard := card_le_card hs
  rw [card_insert_of_notMem (by simp [mem_dif,e]),hdif,hdif] at hcard
  omega

theorem three_arms (hxy : i ≠ j) (hxw : i ≠ p) (hyw : j ≠ p)
    (hx : Arm z x i) (hy : Arm z y j) (hu : Arm z u p)
    (hw : 2 ≤ dist 1 z w) (hwx : dist 1 x w ≤ 2) (hwy : dist 1 y w ≤ 2)
    (hwu : dist 1 u w ≤ 2) :
    w i = x i ∧ w j = y j ∧ w p = u p ∧ (∀ a, a ≠ i → a ≠ j → a ≠ p → w a = z a) := by
  have h1 := hx.hit hw hwx
  have h2 := hy.hit hw hwy
  have h3 := hu.hit hw hwu
  have ha {a} (haj : a ≠ j) (hap : a ≠ p) : x a = w a :=
    two_disagreements hwx (by rwa [← hx.same _ hxy.symm] : x j ≠ w j)
      (by rwa [← hx.same _ hxw.symm] : x p ≠ w p) hyw haj hap
  have hb {a} (hai : a ≠ i) (hap : a ≠ p) : y a = w a :=
    two_disagreements hwy (by rwa [← hy.same _ hxy] : y i ≠ w i)
      (by rwa [← hy.same _ hyw.symm] : y p ≠ w p) hxw hai hap
  have hc {a} (hai : a ≠ i) (haj : a ≠ j) : u a = w a :=
    two_disagreements hwu (by rwa [← hu.same _ hxw] : u i ≠ w i)
      (by rwa [← hu.same _ hyw] : u j ≠ w j) hxy hai haj
  exact ⟨(ha hxy hxw).symm,(hb hxy.symm hyw).symm,(hc hxw.symm hyw.symm).symm,
    fun a hai haj hap => (ha haj hap).symm.trans (hx.same _ hai).symm⟩

theorem arms_center (hxy : i ≠ j) (hxw : i ≠ p) (hyw : j ≠ p)
    (hx : Arm z x i) (hy : Arm z y j) (hu : Arm z u p)
    (hxT : x ∈ T) (hyT : y ∈ T) (huT : u ∈ T) (h : Cross T T) (ht : 5 ≤ T.card) :
    ∀ w ∈ T, dist 1 z w ≤ 1 := by
  intro w hwT
  by_contra! hw
  have hx' := h _ hxT _ hwT
  have hy' := h _ hyT _ hwT
  have hu' := h _ huT _ hwT
  obtain ⟨hi,hj,hp,hout⟩ := three_arms hxy hxw hyw hx hy hu hw hx' hy' hu'
  have hsub : T ⊆ {x,y,u,w} := by
    intro v hv
    simp only [mem_insert,mem_singleton]
    by_cases hf : 2 ≤ dist 1 z v
    · obtain ⟨hi',hj',hp',hout'⟩ := three_arms hxy hxw hyw hx hy hu hf
        (h _ hxT _ hv) (h _ hyT _ hv) (h _ huT _ hv)
      right; right; right
      funext a
      by_cases hai : a = i
      · rw [hai,hi,hi']
      by_cases haj : a = j
      · rw [haj,hj,hj']
      by_cases hap : a = p
      · rw [hap,hp,hp']
      rw [hout a hai haj hap,hout' a hai haj hap]
    have hn : dist 1 z v ≤ 1 := by omega
    have hit {a} (ha : z a ≠ v a) {b c} (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
        (hb : z b ≠ w b) (hc : z c ≠ w c) : v a = w a := by
      exact two_disagreements (h _ hv _ hwT) (by rwa [← one_disagreement hn ha hba] : v b ≠ w b)
        (by rwa [← one_disagreement hn ha hca] : v c ≠ w c) hbc hba.symm hca.symm
    have eq {a} (ha : z a ≠ v a) {q} (hq : Arm z q a) (he : v a = q a) : v = q := by
      funext b
      by_cases hba : b = a
      · rwa [hba]
      rw [← one_disagreement hn ha hba,hq.same _ hba]
    have h1 := hx.hit hw hx'
    have h2 := hy.hit hw hy'
    have h3 := hu.hit hw hu'
    by_cases hvi : z i = v i
    case neg => exact Or.inl (eq hvi hx ((hit hvi hxy.symm hxw.symm hyw h2 h3).trans hi))
    by_cases hvj : z j = v j
    case neg => exact Or.inr (Or.inl (eq hvj hy ((hit hvj hxy hyw.symm hxw h1 h3).trans hj)))
    by_cases hvp : z p = v p
    case neg => exact Or.inr (Or.inr (Or.inl (eq hvp hu ((hit hvp hxw hyw hxy h1 h2).trans hp))))
    exact (h3 (hvp.trans (two_disagreements (h _ hv _ hwT)
      (by rwa [← hvi] : v i ≠ w i) (by rwa [← hvj] : v j ≠ w j) hxy hxw.symm hyw.symm))).elim
  have hcard := (card_le_card hsub).trans card_le_four
  omega

theorem produce_center (hxT : x ∈ T) (hyT : y ∈ T) (huT : u ∈ T)
    (h : Cross T T) (ht : 5 ≤ T.card)
    (hxy : i ≠ j) (hxw : i ≠ p) (hyw : j ≠ p)
    (hi : x i ≠ y i) (hj : x j ≠ y j) (hp : x p ≠ u p) (hui : x i ≠ u i) :
    ∃ z, ∀ w ∈ T, dist 1 z w ≤ 1 := by
  have e (a) (hai : a ≠ i) (haj : a ≠ j) := two_disagreements (h _ hxT _ hyT) hi hj hxy hai haj
  have e' (a) (hai : a ≠ i) (hap : a ≠ p) := two_disagreements (h _ hxT _ huT) hui hp hxw hai hap
  have hi' : y i = u i := two_disagreements (h _ hyT _ huT)
    (by rw [← e' j hxy.symm hyw]; exact hj.symm : y j ≠ u j)
    (by rwa [← e p hxw.symm hyw.symm] : y p ≠ u p) hyw hxy hxw
  let z := Function.update x i (y i)
  have h1 : Arm z x i := ⟨by simp [z,hi.symm],fun a ha => by simp [z,ha]⟩
  have h2 : Arm z y j := by
    refine ⟨by simpa [z,hxy.symm] using hj,?_⟩
    intro a ha
    by_cases hai : a = i
    · simp [z,hai]
    simpa [z,hai] using e a hai ha
  have h3 : Arm z u p := by
    refine ⟨by simpa [z,hxw.symm] using hp,?_⟩
    intro a ha
    by_cases hai : a = i
    · simpa [z,hai] using hi'
    simpa [z,hai] using e' a hai ha
  exact ⟨z,arms_center hxy hxw hyw h1 h2 h3 hxT hyT huT h ht⟩

variable [Fintype A] [Nontrivial A]

theorem threshold_bounds (A : Type) [Fintype A] [Nontrivial A] :
    5 ≤ thresholdH (Fintype.card A) ∧ Fintype.card A^2 < thresholdH (Fintype.card A) := by
  have hq : 2 ≤ Fintype.card A := Fintype.one_lt_card
  unfold thresholdH
  split
  · rename_i h; rw [h]; decide
  · omega

theorem diameter_center (ht : thresholdH (Fintype.card A) ≤ T.card)
    (h : Cross T T) : ∃ z, ∀ w ∈ T, dist 1 z w ≤ 1 := by
  obtain ⟨h1,h2⟩ := threshold_bounds A
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < T.card)
  by_cases h0 : ∀ w ∈ T, dist 1 x w ≤ 1
  · exact ⟨x,h0⟩
  push Not at h0
  obtain ⟨y,hy,hxy⟩ := h0
  have he : (dif x y).card = 2 := by rw [hdif]; have := h _ hx _ hy; omega
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp he
  have hi : x i ≠ y i := mem_dif.mp (by rw [he]; simp)
  have hj : x j ≠ y j := mem_dif.mp (by rw [he]; simp)
  have hs : ∃ u ∈ T, ∃ p, i ≠ p ∧ j ≠ p ∧ x p ≠ u p := by
    by_contra! hn
    let f (u : Fin k → A) := (u i,u j)
    have hinj : Set.InjOn f ↑T := by
      intro u hu v hv e
      funext p
      by_cases hi : i = p
      · subst p; exact (Prod.mk.inj e).1
      by_cases hj : j = p
      · subst p; exact (Prod.mk.inj e).2
      rw [← hn u hu p hi hj,← hn v hv p hi hj]
    have hc := card_le_univ (T.image f)
    rw [card_image_of_injOn hinj,Fintype.card_prod,← sq] at hc
    omega
  obtain ⟨u,hu,p,hip,hjp,hp⟩ := hs
  by_cases hui : x i = u i
  · have e := two_disagreements (h _ hx _ hy) hi hj hij hip.symm hjp.symm
    have huj : x j ≠ u j := by
      rw [two_disagreements (h _ hy _ hu) (by rw [← hui]; exact hi.symm : y i ≠ u i)
        (by rwa [← e] : y p ≠ u p) hip hij.symm hjp |>.symm]
      exact hj
    exact produce_center hx hy hu h (h1.trans ht) hij.symm hjp hip hj hi hp huj
  exact produce_center hx hy hu h (h1.trans ht) hij hip hjp hi hj hp hui

theorem unique_center (ht : thresholdH (Fintype.card A) ≤ T.card)
    (h1 : ∀ w ∈ T, dist 1 x w ≤ 1) (h2 : ∀ w ∈ T, dist 1 y w ≤ 1) : x = y := by
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let f (u : Fin k → A) := u i
  have hinj : Set.InjOn f ↑T := by
    intro u hu v hv e
    have h : u i = v i := e
    funext p
    by_cases hp : p = i
    · subst p; exact h
    by_cases he : x i = u i
    · have hne : y i ≠ u i := by rw [← he]; exact hi.symm
      rw [← one_disagreement (h2 _ hu) hne hp,
        ← one_disagreement (h2 _ hv) (show y i ≠ v i by rwa [← h]) hp]
    rw [← one_disagreement (h1 _ hu) he hp,← one_disagreement (h1 _ hv) (show x i ≠ v i by rwa [← h]) hp]
  have hc := card_le_univ (T.image f)
  rw [card_image_of_injOn hinj] at hc
  have hq : 2 ≤ Fintype.card A := Fintype.one_lt_card
  exact (threshold_bounds A).2.not_ge
    (ht.trans (hc.trans (Nat.le_self_pow (by decide) _)))

theorem biclique {U W : Finset (Fin k → A)}
    (hu : thresholdH (Fintype.card A) ≤ U.card)
    (hw : thresholdH (Fintype.card A) ≤ W.card) (h : Cross U W) :
    ∃! z, U ∪ W ⊆ ball z 1 1 := by
  have h1 := cross_diameter hu hw h
  have h2 := cross_diameter hw hu h.flip
  have h3 : Cross (U ∪ W) (U ∪ W) := by
    intro a ha c hc
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hc with hc|hc
    · exact h1 _ ha _ hc
    · exact h _ ha _ hc
    · exact h.flip _ ha _ hc
    · exact h2 _ ha _ hc
  have h4 := hu.trans (card_le_card (show U ⊆ U ∪ W from subset_union_left))
  obtain ⟨z,hz⟩ := diameter_center h4 h3
  refine ⟨z,fun w hw => mem_filter.mpr ⟨mem_univ _,hz w hw⟩,?_⟩
  exact fun y hy => unique_center h4 (fun w hw => (mem_filter.mp (hy hw)).2) hz

omit [Nontrivial A] in
theorem binary_sharp (hq : Fintype.card A = 2) :
    let U := (univ : Finset (Fin 2 → A))
    U.card = 4 ∧ Cross U U ∧ ¬∃ z, U ⊆ ball z 1 1 := by
  intro U
  have h : U.card = 4 := by simp [U,hq]
  refine ⟨h,fun x _ y _ => dist_le _ _ _,?_⟩
  rintro ⟨z,hz⟩
  have := card_le_card hz
  rw [radius_one,hq] at this
  omega

end Arms

section Pair

variable {k r t b m l : ℕ} {A Y : Type}

abbrev Cube (k : ℕ) := Fin k → Bool
def off (i : Fin k) (x y : Cube k) := ((dif x y).erase i).card
def toggle (i : Fin k) (x : Cube k) := Function.update x i (!(x i))
def coupling (i : Fin k) (x y z : Cube k) :=
  if off i y z < off i x z then toggle i z else z
def nearest (x y z : Cube k) := min (dist 1 x z) (dist 1 y z)
def outside (x y : Cube k) (t : ℕ) := univ.filter (fun z => 2*t < nearest x y z)

theorem off_formula (i : Fin k) (x y : Cube k) :
    dist 1 x y = off i x y + if x i = y i then 0 else 1 := by
  rw [← hdif,off]
  split
  · rename_i h; rw [erase_eq_of_notMem (by simpa [mem_dif]),add_zero]
  · rename_i h; rw [card_erase_add_one (mem_dif.mpr h)]

theorem off_left (i : Fin k) (x y : Cube k) : off i (toggle i x) y = off i x y := by
  unfold off
  congr 1
  ext j
  by_cases hj : j = i <;> simp [mem_dif,toggle,hj]

theorem off_right (i : Fin k) (x y : Cube k) : off i x (toggle i y) = off i x y := by
  unfold off
  congr 1
  ext j
  by_cases hj : j = i <;> simp [mem_dif,toggle,hj]

theorem toggle_twice (i : Fin k) (x : Cube k) : toggle i (toggle i x) = x := by
  funext j
  by_cases hj : j = i <;> simp [toggle,hj]

theorem coupled_twice (i : Fin k) (x y : Cube k) : Function.Involutive (coupling i x y) := by
  intro z
  by_cases h : off i y z < off i x z
  · simp [coupling,h,off_right,toggle_twice]
  simp [coupling,h]

theorem pair_parity (x y z : Cube k) :
    dist 1 x z + dist 1 y z = dist 1 x y + 2*((dif x z ∩ dif y z).card) := by
  have he : dif x y ∪ (dif x z ∩ dif y z) = dif x z ∪ dif y z := by
    ext i; simp only [mem_union,mem_inter,mem_dif]
    cases x i <;> cases y i <;> cases z i <;> decide
  have hd : Disjoint (dif x y) (dif x z ∩ dif y z) := by
    apply disjoint_left.mpr
    intro i
    simp only [mem_inter,mem_dif]
    cases x i <;> cases y i <;> cases z i <;> decide
  have h := card_union_add_card_inter (dif x z) (dif y z)
  rw [← he,card_union_of_disjoint hd,hdif,hdif,hdif] at h
  omega

theorem nearest_coupling (i : Fin k) (x y z : Cube k) (hi : x i = y i) :
    nearest x (toggle i y) z ≤ nearest x y (coupling i x y z) ∧
    (Odd (dist 1 x y) → nearest x y (coupling i x y z) ≤ nearest x (toggle i y) z) := by
  have h := pair_parity x y z
  rw [off_formula i x z,off_formula i y z,hi] at h
  unfold nearest coupling
  have htoggle (w) : toggle i w i = !(w i) := by simp [toggle]
  split
  · simp only [off_formula i x z,off_formula i (toggle i y) z,off_formula i x (toggle i z),
      off_formula i y (toggle i z),off_right,off_left,htoggle,hi]
    cases hy : y i <;> cases hz : z i <;> simp <;> omega
  · simp only [off_formula i x z,off_formula i (toggle i y) z,off_formula i y z,
      off_left,htoggle,hi]
    constructor
    · cases hy : y i <;> cases hz : z i <;> simp <;> omega
    rintro ⟨n,hn⟩
    cases hy : y i <;> cases hz : z i <;> simp [hy,hz] at h ⊢ <;> omega

theorem pair_step (i : Fin k) (x y : Cube k) (hi : x i = y i) (t : ℕ) :
    (outside x (toggle i y) t).card ≤ (outside x y t).card ∧
    (Odd (dist 1 x y) → (outside x (toggle i y) t).card = (outside x y t).card) := by
  have h := coupled_twice i x y
  have h1 : (outside x (toggle i y) t).card ≤ (outside x y t).card := by
    refine card_le_card_of_injOn _ ?_ h.injective.injOn
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hz).2 (nearest_coupling i x y z hi).1⟩
  refine ⟨h1,fun ho => le_antisymm h1 ?_⟩
  refine card_le_card_of_injOn _ ?_ h.injective.injOn
  intro z hz
  have h2 := (nearest_coupling i x y (coupling i x y z) hi).2 ho
  rw [h z] at h2
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hz).2 h2⟩

theorem permutation_dist (e : Equiv.Perm (Fin k)) (x y : Cube k) :
    dist 1 (x ∘ e) (y ∘ e) = dist 1 x y := by
  refine le_antisymm (project_dist e.toEmbedding x y) ?_
  simpa [Function.comp_def] using project_dist e.symm.toEmbedding (x ∘ e) (y ∘ e)

theorem outside_bound (e : Equiv.Perm (Fin k)) (x y : Cube k) (t : ℕ) :
    (outside x y t).card ≤ (outside (x ∘ e) (y ∘ e) t).card := by
  have h : Function.Injective (fun z : Cube k => z ∘ e) := by
    intro z w eq; funext i
    simpa using congrFun eq (e.symm i)
  refine card_le_card_of_injOn _ ?_ h.injOn
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,by simpa [nearest,permutation_dist] using (mem_filter.mp hz).2⟩

def white (k : ℕ) : Cube k := fun _ => false

theorem outside_same (x y : Cube k) (t : ℕ)
    (h : dist 1 (white k) x = dist 1 (white k) y) :
    (outside (white k) x t).card = (outside (white k) y t).card := by
  let e : ↥(dif (white k) y) ≃ ↥(dif (white k) x) := Fintype.equivOfCardEq (by simp [hdif,h])
  have he : x ∘ e.extendSubtype = y := by
    funext i
    change x (e.extendSubtype i) = y i
    by_cases hi : i ∈ dif (white k) y
    · have h1 := e.extendSubtype_mem i hi
      simp [mem_dif,white] at h1 hi
      exact h1.trans hi.symm
    have h1 := e.extendSubtype_not_mem i hi
    simp [mem_dif,white] at h1 hi
    exact h1.trans hi.symm
  have he' : y ∘ e.extendSubtype.symm = x := by
    funext i
    simpa [Function.comp_apply] using (congrFun he (e.extendSubtype.symm i)).symm
  refine le_antisymm ?_ ?_
  · have h1 := outside_bound e.extendSubtype (white k) x t
    rw [he] at h1
    exact h1
  have h1 := outside_bound e.extendSubtype.symm (white k) y t
  rw [he'] at h1
  exact h1

theorem pair_monotone (x y : Cube k) (t : ℕ)
    (h : dist 1 (white k) y = dist 1 (white k) x + 1) :
    (outside (white k) y t).card ≤ (outside (white k) x t).card ∧
    (Odd (dist 1 (white k) x) → (outside (white k) y t).card = (outside (white k) x t).card) := by
  have hex : ∃ i, white k i = x i := by
    by_contra! hn
    have e : dif (white k) x = univ := by ext i; simp [mem_dif,hn]
    have hh := dist_le 1 (white k) y
    rw [← hdif (white k) x,e,card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨i,hi⟩ := hex
  have he : dist 1 (white k) y = dist 1 (white k) (toggle i x) := by
    rw [h,off_formula i (white k) x,off_formula i (white k) (toggle i x),off_right]
    simp [hi,toggle]
  rw [outside_same y (toggle i x) t he]
  exact pair_step i _ x hi t

theorem outside_value (x y : Cube k) (t : ℕ) :
    (outside x y t).card = 2^k - (ball x 1 (2*t) ∪ ball y 1 (2*t)).card := by
  have he : outside x y t = univ \ (ball x 1 (2*t) ∪ ball y 1 (2*t)) := by
    ext i; simp [outside,nearest,ball,lt_min_iff]
  rw [he,card_sdiff_of_subset (subset_univ _),card_univ]
  simp

end Pair

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
