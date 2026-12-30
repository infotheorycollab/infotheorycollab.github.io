module

public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Incidence
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import InfoTheory.PaperProofs.DivisibleMonomialHullSupport.Classification

@[expose] public section

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical

theorem sparse_dual {K V J : Type*} [Field K] [AddCommGroup V] [Module K V] [Nonempty J]
    {S : Set J} {v : J → V} (h : LinearIndepOn K v S) {x : V} (hx : x ≠ 0) :
    ∃ (L : Module.Dual K V) (i : J), L x ≠ 0 ∧ ∀ j ∈ S, j ≠ i → L (v j) = 0 := by
  have h' := h.linearIndependent.linearIndepOn_id
  let B := Basis.extend h'
  have H : ∃ a, B.repr x a ≠ 0 := by
    by_contra! hn
    exact hx (B.repr.injective (by ext a; simp [hn]))
  obtain ⟨a,ha⟩ := H
  have ht (j : S) : v j ∈ h'.extend (Set.subset_univ _) :=
    Basis.subset_extend h' (Set.mem_range_self j)
  have he (j : S) (hj : v j ≠ a.val) : B.coord a (v j) = 0 := by
    let b := (⟨v j,ht j⟩ : h'.extend (Set.subset_univ _))
    have hn : b ≠ a := fun h => hj (congrArg Subtype.val h)
    have hB : B b = v j := Basis.extend_apply_self h' b
    rw [← hB,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_of_ne hn.symm]
  by_cases h0 : ∃ j : S, v j = a.val
  · obtain ⟨i,hi⟩ := h0
    refine ⟨B.coord a,i.val,ha,fun j hj hne => he ⟨j,hj⟩ fun hh => hne ?_⟩
    exact congrArg Subtype.val (h.injective (show (S.domRestrict v) ⟨j,hj⟩ = (S.domRestrict v) i
      from hh.trans hi.symm))
  exact ⟨B.coord a,Classical.arbitrary J,ha,fun j hj _ => he ⟨j,hj⟩ fun hh => h0 ⟨_,hh⟩⟩

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J] [Fintype F]
   {C : Submodule F (I → F)} (D : Classes C J) (K : Subfield F) {e : ℕ}

def chart {e : ℕ} (c : C) (j : J) : C → C → F :=
  fun x y => (D.rep j x / D.rep j c)*(D.rep j y / D.rep j c)^e

omit [Fintype I] [Fintype J] [Fintype F] in
theorem chart_eq (c : C) (j : J) :
    chart (e := e) D c j = (D.rep j c)⁻¹^(1+e) • D.col e j := by
  ext x y
  simp only [chart,Classes.col,div_eq_mul_inv,mul_pow,Pi.smul_apply,smul_eq_mul,pow_add,pow_one]
  ring

omit [Fintype J] in
theorem level_chart (c : C) (L : Module.Dual K (C → C → F)) :
    (fun j => (L (chart (e := e) D c j) : F)) ∈ level D c 2 := by
  let kv (x y : C) (z : F) := (Pi.single x (Pi.single y z) : C → C → F)
  have h (x y : C) :
      (fun j => (L (kv x y (chart (e := e) D c j x y)) : F)) ∈ level D c 2 := by
    refine Submodule.subset_span ⟨Fin.cons x (Fin.cons y 0),
      fun t => (L (kv x y (t 0*(t 1)^e)) : F),?_⟩
    intro j
    rfl
  have hs (v : C → C → F) : v = ∑ x, ∑ y, kv x y (v x y) := by
    ext x y
    simp only [kv,Finset.sum_apply,Pi.single_apply,ite_apply,Pi.zero_apply]
    simp
  have hh := Submodule.sum_mem (level D c 2) (t := univ)
    fun x _ => Submodule.sum_mem _ (t := univ) fun y _ => h x y
  convert hh using 1
  ext j
  rw [hs (chart (e := e) D c j)]
  simp [Finset.sum_apply]

omit [Fintype I] [Fintype F] [Fintype J] in
theorem level_prod (c : C) {r d : ℕ} (f : Fin r → J → F)
    (hf : ∀ k, f k ∈ level D c d) :
    (∏ k, f k) ∈ level D c (r*d) := by
  induction r with
  | zero => simpa using level_one D c 0
  | succ r ih =>
    rw [Fin.prod_univ_succ,Nat.succ_mul,add_comm]
    exact level_mul D c (hf 0) (ih _ (fun i => hf i.succ))

omit [Fintype I] [Fintype F] [Fintype J] in
theorem separators (hs : Separated D) (i : J) {r n : ℕ} (hr : r ≤ n+1) (a : Fin r → J) :
    ∃ (c : C) (x : Fin n → C), D.rep i c ≠ 0 ∧ (∀ k, D.rep i (x k) ≠ 0) ∧
      ∀ k, a k ≠ i → D.rep (a k) c = 0 ∨ ∃ l, D.rep (a k) (x l) = 0 := by
  let b (k : Fin (n+1)) := if h : k.val < r then a ⟨k.val,h⟩ else i
  have H (k : Fin (n+1)) : ∃ x, D.rep i x ≠ 0 ∧ (b k ≠ i → D.rep (b k) x = 0) := by
    by_cases h : b k = i
    · obtain ⟨x,hx⟩ := D.effective i
      exact ⟨x,hx,fun hn => (hn h).elim⟩
    obtain ⟨x,hx,hi⟩ := hs (b k) i h
    exact ⟨x,hi,fun _ => hx⟩
  choose y hy using H
  refine ⟨y 0,fun k => y k.succ,(hy 0).1,fun k => (hy k.succ).1,?_⟩
  intro k hk
  let l := Fin.castLE hr k
  have hl : b l = a k := by simp [b,l]
  have he := (hy l).2 (by rwa [hl])
  rw [hl] at he
  generalize l = l₀ at he
  cases l₀ using Fin.cases with
  | zero => exact Or.inl he
  | succ j => exact Or.inr ⟨j,he⟩

omit [Fintype I] [Fintype J] [Fintype F] in
theorem chart_test (hk : ∀ z : F, z^(1+e) ∈ K) (c : C)
    (L : Module.Dual K (C → C → F)) (j : J) (hj : D.rep j c ≠ 0) :
    (L (chart (e := e) D c j) : F) = 0 ↔ L (D.col e j) = 0 := by
  let w : K := ⟨(D.rep j c)⁻¹^(1+e),hk _⟩
  have hw : w ≠ 0 := fun h => pow_ne_zero (1+e) (inv_ne_zero hj) (congrArg Subtype.val h)
  rw [chart_eq]
  change (L (w • D.col e j) : F) = 0 ↔ _
  rw [map_smul,smul_eq_mul]
  simp [hw]

variable [DecidableEq F] {m p t r : ℕ} [CharP F p]

def active (p : ℕ) := {j | ¬p ∣ D.mult j}

theorem no_sparse (hq : Fintype.card F = p^m) (ht : 2 ≤ t)
    (hd : DivisibleBy C (p^(1+m*(3*t-2)))) (hs : Separated D)
    (hk : ∀ z : F, z^(1+e) ∈ K) (hr : r < t)
    (i : J) (hi : i ∈ active D p) (a : Fin r → J)
    (L : Fin (r+1) → Module.Dual K (C → C → F))
    (hl : ∀ k, L k (D.col e i) ≠ 0)
    (hz : ∀ j ∈ active D p, j ≠ i → (∀ k, a k ≠ j) → ∃ k, L k (D.col e j) = 0) :
    False := by
  obtain ⟨c,x,hc,hx,ha⟩ := separators D hs i (n := t-2) (by omega) a
  let f (k : Fin (r+1)) (j : J) := (L k (chart (e := e) D c j) : F)
  let g (k : Fin (t-2)) (j : J) := D.rep j (x k) / D.rep j c
  have hf (k) : f k ∈ level D c 2 := level_chart D K c (L k)
  have hg (k) : g k ∈ level D c 1 :=
    Submodule.subset_span ⟨fun _ => x k,fun v => v 0,fun _ => rfl⟩
  have hm := level_mul D c (level_prod D c f hf) (level_prod D c g hg)
  have H := vanishing D c hq hd (level_mono D c (by omega) hm)
  simp only [Pi.mul_apply,Finset.prod_apply] at H
  rw [sum_eq_single i] at H
  · rw [ite_eq_right hc] at H
    apply mul_ne_zero (mt (CharP.cast_eq_zero_iff F p _).mp hi) _ H
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun k _ => ?_) (prod_ne_zero_iff.mpr fun k _ => ?_)
    · exact mt (chart_test D K hk c (L k) i hc).mp (hl k)
    exact div_ne_zero (hx k) hc
  · intro j _ hj
    by_cases hj' : j ∈ active D p
    · by_cases h : D.rep j c = 0
      · simp [h]
      rw [ite_eq_right h]
      by_cases h' : ∀ k, a k ≠ j
      · obtain ⟨k,hk'⟩ := hz j hj' hj h'
        have h0 : f k j = 0 := (chart_test D K hk c (L k) j h).mpr hk'
        rw [prod_eq_zero (mem_univ k) h0,zero_mul,mul_zero]
      push Not at h'
      obtain ⟨k,rfl⟩ := h'
      obtain ⟨l,hl'⟩ := (ha k hj).resolve_left h
      have h0 : g l (a k) = 0 := by simp [g,hl']
      rw [prod_eq_zero (mem_univ l) h0,mul_zero,mul_zero]
    rw [(CharP.cast_eq_zero_iff F p _).mpr (of_not_not hj'),zero_mul]
  · simp

theorem available (hq : Fintype.card F = p^m) (ht : 2 ≤ t)
    (hd : DivisibleBy C (p^(1+m*(3*t-2)))) (hs : Separated D)
    (hk : ∀ z : F, z^(1+e) ∈ K) (hr : r < t)
    (B : Fin r → Set J) (hb : ∀ k, LinearIndepOn K (D.col e) (B k)) :
    D.col e '' active D p ⊆ Submodule.span K (D.col e '' (active D p \ ⋃ k, B k)) := by
  rintro _ ⟨i,hi,rfl⟩
  by_contra h
  have : Nonempty J := ⟨i⟩
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have h0 : D.col e i ≠ 0 := fun he => hf (by rw [he,map_zero])
  choose L a hL ha using fun k => sparse_dual (hb k) h0
  apply no_sparse D K hq ht hd hs hk hr i hi a (Fin.cons f L)
  · intro k
    cases k using Fin.cases with
    | zero => exact hf
    | succ j => exact hL j
  intro j hj _ hn
  by_cases h' : j ∈ ⋃ k, B k
  · obtain ⟨k,hk'⟩ := Set.mem_iUnion.mp h'
    exact ⟨k.succ,ha k j hk' (hn k).symm⟩
  refine ⟨0,?_⟩
  change f (D.col e j) = 0
  change f (D.col e j) ∈ (⊥ : Submodule K K)
  rw [← hz]
  exact ⟨D.col e j,Submodule.subset_span ⟨j,⟨hj,h'⟩,rfl⟩,rfl⟩

open scoped Function
theorem packed (hq : Fintype.card F = p^m) (ht : 2 ≤ t)
    (hd : DivisibleBy C (p^(1+m*(3*t-2)))) (hs : Separated D)
    (hk : ∀ z : F, z^(1+e) ∈ K) (hr : r ≤ t) :
    ∃ B : Fin r → Set J, Pairwise (Disjoint on B) ∧
      ∀ k, B k ⊆ active D p ∧ LinearIndepOn K (D.col e) (B k) ∧
        D.col e '' active D p ⊆ Submodule.span K (D.col e '' B k) := by
  induction r with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun k => k.elim0⟩
  | succ r ih =>
    obtain ⟨B,hB,h⟩ := ih (by omega)
    have hsp := available D K hq ht hd hs hk hr B fun k => (h k).2.1
    obtain ⟨S,hS,_,hS',hli⟩ := exists_linearIndepOn_extension
      (linearIndepOn_empty K (D.col e)) (Set.empty_subset (active D p \ ⋃ k, B k))
    have hdis (k) : Disjoint S (B k) :=
      Set.disjoint_left.mpr fun _ hj h' => (hS hj).2 (Set.mem_iUnion.mpr ⟨k,h'⟩)
    refine ⟨Fin.cons S B,?_,?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => exact hdis j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (hdis i).symm
        | succ j => exact hB (fun h => hij (congrArg Fin.succ h))
    intro k
    cases k using Fin.cases with
    | zero =>
      exact ⟨fun _ hj => (hS hj).1,hli,fun _ hj => Submodule.span_le.mpr hS' (hsp hj)⟩
    | succ j => exact h j

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical
variable {P J R V : Type*} [Field P] [AddCommGroup V] [Module P V]
  (A : J → R → V) (W : Submodule P V)

def aug (s : Finset J) := W ⊔ Submodule.span P {x | ∃ j ∈ s, ∃ r, A j r = x}

theorem aug_le {s : Finset J} {U : Submodule P V}
    (hw : W ≤ U) (h : ∀ j ∈ s, ∀ r, A j r ∈ U) : aug A W s ≤ U := by
  refine sup_le hw (Submodule.span_le.mpr ?_)
  rintro _ ⟨j,hj,r,rfl⟩
  exact h j hj r

theorem mem_aug {s : Finset J} {j : J} (h : j ∈ s) (r : R) : A j r ∈ aug A W s :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨j,h,r,rfl⟩)

theorem aug_mono {s t : Finset J} (h : s ⊆ t) : aug A W s ≤ aug A W t :=
  aug_le A W le_sup_left fun _ hj => mem_aug A W (h hj)

variable [FiniteDimensional P V]

theorem tight_union {s t u : Finset J}
    (h : ∀ a ⊆ s, finrank P W + a.card ≤ finrank P (aug A W a))
    (ht : t ⊆ s) (hu : u ⊆ s)
    (ht' : finrank P (aug A W t) = finrank P W + t.card)
    (hu' : finrank P (aug A W u) = finrank P W + u.card) :
    finrank P (aug A W (t ∪ u)) = finrank P W + (t ∪ u).card := by
  have h1 : aug A W (t ∪ u) ≤ aug A W t ⊔ aug A W u := by
    apply aug_le _ _ (le_trans le_sup_left le_sup_left)
    intro j hj r
    rcases mem_union.mp hj with hj|hj
    · exact Submodule.mem_sup_left (mem_aug A W hj r)
    exact Submodule.mem_sup_right (mem_aug A W hj r)
  have h2 : aug A W (t ∩ u) ≤ aug A W t ⊓ aug A W u := le_inf (aug_mono A W inter_subset_left)
    (aug_mono A W inter_subset_right)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (aug A W t) (aug A W u)
  have h4 := Submodule.finrank_mono h1
  have h5 := (h (t ∩ u) (Subset.trans inter_subset_left ht)).trans (Submodule.finrank_mono h2)
  have h6 := h _ (union_subset ht hu)
  have h7 := card_union_add_card_inter t u
  omega

theorem transversal [Nonempty R] (s : Finset J)
    (h : ∀ t ⊆ s, finrank P W + t.card ≤ finrank P (aug A W t)) :
    ∃ u : J → R, finrank P W + s.card ≤
      finrank P (W ⊔ Submodule.span P ((fun j => A j (u j)) '' ↑s) : Submodule P V) := by
  induction s using Finset.induction_on generalizing W with
  | empty => exact ⟨fun _ => Classical.arbitrary R,by rw [card_empty,add_zero]; exact Submodule.finrank_mono le_sup_left⟩
  | @insert i s hi ih =>
    let T := s.powerset.filter fun t =>
      finrank P (aug A W t) = finrank P W + t.card
    have hT : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
      have hh : aug A W ∅ = W := le_antisymm (aug_le _ _ le_rfl fun j hj => (notMem_empty j hj).elim) le_sup_left
      rw [hh,card_empty,add_zero]⟩⟩
    obtain ⟨t,ht,hmax⟩ := T.exists_max_image Finset.card hT
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    have ht' := mem_powerset.mp ht
    have htight (u : Finset J) (hu : u ⊆ s)
        (he' : finrank P (aug A W u) = finrank P W + u.card) : u ⊆ t := by
      have hh := tight_union A W (s := s)
        (fun a ha => h a (Subset.trans ha (subset_insert _ _))) ht' hu he he'
      have hle := hmax (t ∪ u) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset ht' hu),hh⟩)
      exact union_eq_left.mp (eq_of_subset_of_card_le (subset_union_left (s₂ := u)) hle).symm
    have hx : ∃ r, A i r ∉ aug A W t := by
      by_contra! hn
      have hs : aug A W (insert i t) ≤ aug A W t := by
        apply aug_le _ _ le_sup_left
        intro j hj r
        rcases mem_insert.mp hj with rfl | hj
        · exact hn r
        exact mem_aug A W hj r
      have hp := (h _ (insert_subset_insert i ht')).trans (Submodule.finrank_mono hs)
      rw [card_insert_of_notMem (fun hh => hi (ht' hh))] at hp
      omega
    obtain ⟨r,hr⟩ := hx
    let U := W ⊔ Submodule.span P {A i r}
    have hu : finrank P U = finrank P W + 1 :=
      Submodule.finrank_sup_span_singleton (fun hx => hr (Submodule.mem_sup_left hx))
    have H (a : Finset J) (ha : a ⊆ s) :
        finrank P U + a.card ≤ finrank P (aug A U a) := by
      have h0 := h a (Subset.trans ha (subset_insert _ _))
      have h1 : aug A W a ≤ aug A U a :=
        sup_le_sup_right (show W ≤ U from le_sup_left) _
      have h2 := Submodule.finrank_mono h1
      by_cases he' : finrank P (aug A W a) = finrank P W + a.card
      · have hx : A i r ∉ aug A W a := fun hn => hr (aug_mono A W (htight a ha he') hn)
        have h3 : aug A W a ⊔ Submodule.span P {A i r} ≤ aug A U a :=
          sup_le h1 (le_trans (show Submodule.span P {A i r} ≤ U from le_sup_right) le_sup_left)
        have h4 := Submodule.finrank_mono h3
        rw [Submodule.finrank_sup_span_singleton hx] at h4
        omega
      omega
    obtain ⟨u,hu'⟩ := ih U H
    refine ⟨Function.update u i r,?_⟩
    rw [card_insert_of_notMem hi]
    have hsub : U ⊔ Submodule.span P ((fun j => A j (u j)) '' ↑s) ≤
        W ⊔ Submodule.span P ((fun j => A j (Function.update u i r j)) '' ↑(insert i s : Finset J)) := by
      apply sup_le
      · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
        rintro _ rfl
        exact Submodule.mem_sup_right (Submodule.subset_span
          ⟨i,mem_insert_self i s,by simp⟩)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,hj,rfl⟩
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨j,mem_insert_of_mem hj,by simp only [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]⟩)
    exact le_trans (by omega) (hu'.trans (Submodule.finrank_mono hsub))


section
variable {K : Type*} [Field K] [Algebra P K] [Module K V] [IsScalarTower P K V]
  (P) (v : J → V) (u : J → R → K)

omit [FiniteDimensional P V] in
theorem list_span (hu : ∀ j, Submodule.span P (Set.range (u j)) = ⊤) (s : Finset J) :
    (Submodule.span K (v '' ↑s)).restrictScalars P ≤
      aug (fun j r => u j r • v j) (⊥ : Submodule P V) s := by
  intro x hx
  change x ∈ Submodule.span K (v '' ↑s) at hx
  obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp hx
  rw [← ha]
  apply Submodule.sum_mem
  intro j hj
  have H : a j ∈ Submodule.span P (Set.range (u j)) := by rw [hu]; trivial
  generalize a j = z at H ⊢
  induction H using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r,rfl⟩ := hz
    exact mem_aug _ _ hj r
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [smul_assoc]; exact Submodule.smul_mem _ _ hx

omit [Module P V] [FiniteDimensional P V] [IsScalarTower P K V] [Algebra P K] in
theorem independent_count (K : Type*) [Field K] [Module K V] (t : Finset J)
    (ht : LinearIndepOn K v ↑t) : finrank K (Submodule.span K (v '' ↑t)) = t.card := by
  have he : v '' ↑t = Set.range (fun j : (↑t : Set J) => v j) := by
    ext x; simp
  rw [he,finrank_span_eq_card ht.linearIndependent]
  simp

open scoped Function
variable [FiniteDimensional K V] [Fintype J]

theorem select_group [Nonempty R] (hu : ∀ j, Submodule.span P (Set.range (u j)) = ⊤)
    {b : ℕ} (hb : b = finrank P K)
    (U : Submodule K V) (B : Fin b → Set J) (hB : Pairwise (Disjoint on B))
    (hli : ∀ i, LinearIndepOn K v (B i))
    (hsp : ∀ i, Submodule.span K (v '' B i) = U) :
    ∃ w : J → R, Submodule.span P ((fun j => u j (w j) • v j) '' (⋃ i, B i)) =
      U.restrictScalars P := by
  let s := (⋃ i, B i).toFinset
  let t (a : Finset J) (i : Fin b) := a.filter (· ∈ B i)
  have hcard (a : Finset J) (ha : a ⊆ s) : a.card = ∑ i, (t a i).card := by
    have he : a = univ.biUnion (t a) := by
      ext j
      simp only [mem_biUnion,mem_univ,true_and,t,mem_filter]
      constructor
      · intro hj
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Set.mem_toFinset.mp (ha hj))
        exact ⟨i,hj,hi⟩
      rintro ⟨_,hj,_⟩; exact hj
    refine Eq.trans (congrArg card he) (card_biUnion ?_)
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (hB hij) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hsub (a : Finset J) (i) : (↑(t a i) : Set J) ⊆ B i :=
    fun _ hj => (mem_filter.mp hj).2
  have hdim (a : Finset J) (i) :=
    independent_count v K (t a i) ((hli i).mono (hsub a i))
  have hsize : s.card = finrank P (U.restrictScalars P) := by
    rw [hcard s (Subset.refl _)]
    have he (i : Fin b) : (t s i).card = finrank K U := by
      have hh : (↑(t s i) : Set J) = B i := Set.Subset.antisymm (hsub s i) (fun _ hj =>
        mem_filter.mpr ⟨Set.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i,hj⟩),hj⟩)
      rw [← hdim s i,hh,hsp]
    simp only [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hb]
    exact Module.finrank_mul_finrank P K U
  have hall (a : Finset J) (ha : a ⊆ s) :
      finrank P (⊥ : Submodule P V) + a.card ≤
        finrank P (aug (fun j r => u j r • v j) (⊥ : Submodule P V) a) := by
    rw [finrank_bot,zero_add,hcard a ha]
    apply le_trans _ (Submodule.finrank_mono (list_span P v u hu a))
    let M := Submodule.span K (v '' ↑a)
    calc
      _ ≤ ∑ _ : Fin b, finrank K M := by
        refine sum_le_sum fun i _ => ?_
        rw [← hdim]
        exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono
          (show (↑(t a i) : Set J) ⊆ ↑a from fun _ hj => (mem_filter.mp hj).1)))
      _ = _ := by
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hb]
        exact Module.finrank_mul_finrank P K M
  obtain ⟨w,hw⟩ := transversal _ _ s hall
  have hs : (↑s : Set J) = ⋃ i, B i := Set.coe_toFinset _
  rw [finrank_bot,zero_add,bot_sup_eq,hs,hsize] at hw
  refine ⟨w,Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) hw⟩
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hj
  change u j (w j) • v j ∈ U
  apply U.smul_mem
  rw [← hsp i]
  exact Submodule.subset_span ⟨j,hi,rfl⟩

end
end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical Function

/-- Subset-sum form. Spanning families can be trimmed to bases. -/
def AdditiveBases (P V J : Type*) [Field P] [AddCommGroup V] [Module P V] (g : ℕ) :=
  ∀ (W : Submodule P V) (A : Fin g → Set J) (v : J → V),
    Pairwise (Disjoint on A) → (∀ i, Submodule.span P (v '' A i) = W) →
    ∀ x ∈ W, ∃ s : Finset J, (↑s : Set J) ⊆ ⋃ i, A i ∧ ∑ j ∈ s, v j = x

variable {P K V J R : Type*} [Field P] [Field K] [AddCommGroup V] [Module P V] [Fintype J]

theorem binary_additive (hp : Nat.card P = 2) : AdditiveBases P V J 1 := by
  have hf : Finite P := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite P
  have he (z : P) : z = 0 ∨ z = 1 := by
    have h : ({0,1} : Finset P) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [← Nat.card_eq_fintype_card,hp])
    simpa using (show z ∈ ({0,1} : Finset P) from h.symm ▸ mem_univ z)
  intro W A v _ hv x hx
  let S := (A 0).toFinset
  have h : x ∈ Submodule.span P (v '' ↑S) := by
    rw [show (↑S : Set J) = A 0 from Set.coe_toFinset _,hv]; exact hx
  obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' P).mp h
  refine ⟨S.filter (fun j => a j = 1),fun j hj =>
    Set.mem_iUnion.mpr ⟨0,Set.mem_toFinset.mp (mem_filter.mp hj).1⟩,?_⟩
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) ha
  rcases he (a j) with h|h <;> simp [h]

variable [Algebra P K] [Module K V] [IsScalarTower P K V]
  [FiniteDimensional P V] [FiniteDimensional K V]

theorem select_weights (P : Type*) [Field P] [Algebra P K] [Module P V]
    [IsScalarTower P K V] [FiniteDimensional P V] [Nonempty R] (v : J → V) (u : J → R → K)
    (hu : ∀ j, Submodule.span P (Set.range (u j)) = ⊤)
    {b g : ℕ} (hb : b = finrank P K)
    (U : Submodule K V) (B : Fin (g*b) → Set J) (hB : Pairwise (Disjoint on B))
    (hli : ∀ i, LinearIndepOn K v (B i))
    (hsp : ∀ i, Submodule.span K (v '' B i) = U) :
    ∃ (w : J → R) (A : Fin g → Set J), Pairwise (Disjoint on A) ∧
      (⋃ k, A k) ⊆ (⋃ i, B i) ∧
      ∀ k, Submodule.span P ((fun j => u j (w j) • v j) '' A k) = U.restrictScalars P := by
  let E : Fin g × Fin b ≃ Fin (g*b) := finProdFinEquiv
  let A (k : Fin g) := ⋃ i : Fin b, B (E (k,i))
  have hd : Pairwise (Disjoint on A) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hj
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hj'
    exact Set.disjoint_left.mp (hB (show E (k,i) ≠ E (l,t) from
      fun h => hkl (congrArg Prod.fst (E.injective h)))) hi ht
  have hr (k : Fin g) : ∃ w : J → R,
      Submodule.span P ((fun j => u j (w j) • v j) '' A k) = U.restrictScalars P :=
    select_group P v u hu hb U (fun i => B (E (k,i)))
      (fun _ _ h => hB (fun he => h (congrArg Prod.snd (E.injective he))))
      (fun _ => hli _) (fun _ => hsp _)
  choose w hw using hr
  have h (j : J) : ∃ z : R, ∀ k, j ∈ A k → z = w k j := by
    by_cases h : ∃ k, j ∈ A k
    · obtain ⟨k,hk⟩ := h
      refine ⟨w k j,fun l hl => ?_⟩
      have he : k = l := Classical.byContradiction fun hn => Set.disjoint_left.mp (hd hn) hk hl
      rw [he]
    exact ⟨Classical.arbitrary R,fun k hk => (h ⟨k,hk⟩).elim⟩
  choose z hz using h
  refine ⟨z,A,hd,?_,?_⟩
  · intro j hj
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hj
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨_,hi⟩
  intro k
  rw [← hw k]
  exact congrArg (Submodule.span P) (Set.EqOn.image_eq (fun j hj => by simp [hz j k hj]))

variable {F : Type*} [Field F] {e : ℕ}

def powerField (F : Type*) [Field F] (e : ℕ) : Subfield F :=
  Subfield.closure (Set.range fun z : F => z^(1+e))

def powerIn (e : ℕ) (z : F) : powerField F e :=
  ⟨z^(1+e),Subfield.subset_closure (Set.mem_range_self z)⟩

def differences (a : powerField F e) (r : Fˣ × Fˣ) : powerField F e :=
  a * (powerIn e (r.2:F) - powerIn e (r.1:F))

theorem differences_stable (a : powerField F e) (L : Subfield (powerField F e)) (z : Fˣ)
    (x : powerField F e) (hx : x ∈ Submodule.span L (Set.range (differences a))) :
    powerIn e (z:F) * x ∈ Submodule.span L (Set.range (differences a)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,v⟩,rfl⟩ := hx
    refine Submodule.subset_span ⟨(z*u,z*v),?_⟩
    apply Subtype.ext
    simp only [differences,powerIn,Subfield.coe_mul,Subfield.coe_sub,Units.val_mul,mul_pow]
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

variable [Fintype F]

theorem stable_mul (a : powerField F e) (L : Subfield (powerField F e)) (z : powerField F e) :
    ∀ x ∈ Submodule.span L (Set.range (differences a)),
      z * x ∈ Submodule.span L (Set.range (differences a)) := by
  let S := Submodule.span L (Set.range (differences a))
  let T (z : powerField F e) := ∀ x ∈ S, z * x ∈ S
  change T z
  obtain ⟨z,hz⟩ := z
  induction hz using Subfield.closure_induction with
  | mem z hz =>
    obtain ⟨v,rfl⟩ := hz
    by_cases h : v = 0
    · subst v
      intro x _
      have h0 : powerIn e (0:F) = 0 := Subtype.ext (zero_pow (by omega))
      change powerIn e (0:F)*x ∈ S
      rw [h0,zero_mul]; exact S.zero_mem
    exact differences_stable a L (Units.mk0 _ h)
  | one => intro x hx; change (1 : powerField F e)*x ∈ S; rwa [one_mul]
  | add x y hx hy ih jh =>
    intro v hv
    change ((⟨x,hx⟩ : powerField F e) + ⟨y,hy⟩)*v ∈ S
    rw [add_mul]; exact S.add_mem (ih v hv) (jh v hv)
  | neg x hx ih =>
    intro v hv
    change -(⟨x,hx⟩ : powerField F e)*v ∈ S
    rw [neg_mul]; exact S.neg_mem (ih v hv)
  | mul x y hx hy ih jh =>
    intro v hv
    change (⟨x,hx⟩ : powerField F e) * ⟨y,hy⟩ * v ∈ S
    rw [mul_assoc]; exact ih _ (jh v hv)
  | inv x hx ih =>
    let w : powerField F e := ⟨x,hx⟩
    intro v hv
    change w⁻¹ * v ∈ S
    by_cases h : w = 0
    · rw [h,inv_zero,zero_mul]; exact S.zero_mem
    let f (y : S) : S := ⟨w*y.val,ih _ y.property⟩
    have hf : Function.Injective f := fun _ _ he =>
      Subtype.ext (mul_left_cancel₀ h (congrArg Subtype.val he))
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective hf ⟨v,hv⟩
    have he : w*u.val = v := congrArg Subtype.val hu
    rw [← he,inv_mul_cancel_left₀ h]
    exact u.property

theorem differences_full (he : 1+e < Fintype.card F-1) {a : powerField F e} (ha : a ≠ 0)
    (L : Subfield (powerField F e)) : Submodule.span L (Set.range (differences a)) = ⊤ := by
  have hh : ∃ z : Fˣ, (z:F)^(1+e) ≠ 1 := by
    by_contra! hn
    have h := (FiniteField.forall_pow_eq_one_iff F (1+e)).mp
      (fun u => Units.ext (by rw [Units.val_pow_eq_pow_val,hn,Units.val_one]))
    exact (Nat.not_le_of_gt he) (Nat.le_of_dvd (by omega) h)
  obtain ⟨z,hz⟩ := hh
  let b := differences a (1,z)
  have hb : b ≠ 0 := by
    apply mul_ne_zero ha
    exact sub_ne_zero.mpr fun h => hz (by simpa [powerIn] using congrArg Subtype.val h)
  apply top_unique
  intro x _
  have h := stable_mul a L (x/b) b (Submodule.subset_span (Set.mem_range_self (1,z)))
  rwa [div_mul_cancel₀ _ hb] at h

end
end InfoTheory.PaperProofs.DivisibleMonomialHull

namespace InfoTheory.PaperProofs.DivisibleMonomialHull
open Finset Module
noncomputable section
open scoped Classical Function
universe u v
variable {F : Type u} {I : Type v} {J : Type (max u v)} [Field F] [Fintype I]
   [Fintype J] [Fintype F] [DecidableEq F] {C : Submodule F (I → F)}
   {p m l e b g : ℕ} [CharP F p]

abbrev primeBase (K : Type*) [Field K] := (⊥ : Subfield K)

def degree (F : Type*) [Field F] (e : ℕ) :=
  finrank (primeBase (powerField F e)) (powerField F e)

theorem threshold (hq : Fintype.card F = p^m) (he : 1+e < Fintype.card F-1)
    (D : Classes C J) (hs : Separated D)
    (ht : 2 ≤ g * degree F e)
    (hd : DivisibleBy C (p^(1+m*(3*(g * degree F e)-2))))
    (hab : AdditiveBases (primeBase (powerField F e)) (C → C → F) J g) :
    hMax e C = finrank F C := by
  let K := powerField F e
  let P := primeBase K
  let U := Submodule.span K (D.col e '' active D p)
  have hk (z : F) : z^(1+e) ∈ K := (powerIn e z).property
  obtain ⟨B,hB,h⟩ := packed D K hq ht hd hs hk le_rfl
  have hsp (i) : Submodule.span K (D.col e '' B i) = U :=
    le_antisymm (Submodule.span_mono (Set.image_mono (h i).1)) (Submodule.span_le.mpr (h i).2.2)
  let a (j : J) : K := if (D.mult j : K) = 0 then 1 else D.mult j
  have ha (j) : a j ≠ 0 := by unfold a; split; exact one_ne_zero; assumption
  have hu (j) : Submodule.span P (Set.range (differences (a j))) = ⊤ :=
    differences_full he (ha j) P
  obtain ⟨w,A,hA,hsub,hs'⟩ := select_weights P (D.col e) _ hu
    (b := degree F e) (g := g) rfl U B hB (fun i => (h i).2.1) hsp
  let base (j : J) : K := (D.mult j : K) * powerIn e ((w j).1 : F)
  have hbase : -(∑ j, base j • D.col e j) ∈ U.restrictScalars P := by
    apply U.neg_mem
    apply U.sum_mem
    intro j _
    by_cases hj : j ∈ active D p
    · exact U.smul_mem _ (Submodule.subset_span ⟨j,hj,rfl⟩)
    have hz : (D.mult j : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr (of_not_not hj)
    simp [base,hz]
  obtain ⟨s,hs,hz⟩ := hab (U.restrictScalars P) A _ hA hs' _ hbase
  let root (j : J) := if j ∈ s then (w j).2 else (w j).1
  let c (j : J) : K := (D.mult j : K) * powerIn e (root j : F)
  apply classes_hull D (fun j => (c j : F))
  · intro j
    refine ⟨fun _ => root j,?_⟩
    simp [c,powerIn]
  change ∑ j, c j • D.col e j = 0
  have hsum (j : J) : c j • D.col e j = base j • D.col e j +
      if j ∈ s then differences (a j) (w j) • D.col e j else 0 := by
    by_cases hj : j ∈ s
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hsub (hs hj))
      have hn := mt (CharP.cast_eq_zero_iff K p _).mp ((h i).1 hi)
      simp only [c,root,hj,ite_true,a,ite_eq_right hn,differences,mul_sub,base,sub_smul]
      abel
    simp [c,root,hj,base]
  simp_rw [hsum]
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,hz,add_neg_cancel]


omit [DecidableEq F] in
theorem degree_card (e : ℕ) : Fintype.card (powerField F e) = p^degree F e := by
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have h := Module.natCard_eq_pow_finrank (K := primeBase (powerField F e))
    (V := powerField F e)
  rw [Nat.card_eq_fintype_card,primeBase,Subfield.card_bot _ p] at h
  exact h

def baseDegree (m l : ℕ) := if m = 2*l then l else m

omit [DecidableEq F] in
theorem degree_le (hq : Fintype.card F = p^m) (hl : l < m) :
    degree F (p^l) ≤ baseDegree m l := by
  let K := powerField F (p^l)
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hp := (CharP.char_is_prime F p).one_lt
  suffices h : Fintype.card K ≤ p^baseDegree m l by
    by_contra! hh
    have h' := Nat.pow_lt_pow_right hp hh
    rw [← degree_card (F := F)] at h'
    exact h'.not_ge h
  unfold baseDegree
  split
  next hm =>
    have hq' : Fintype.card F = (p^l)^2 := by rw [hq,hm,mul_comm,pow_mul]
    let R := hermitian hq'
    have hf : K ≤ fixed R.σ := by
      apply Subfield.closure_le.mpr
      rintro _ ⟨z,rfl⟩
      change R.σ (z^(1+p^l)) = z^(1+p^l)
      rw [pow_add,pow_one,map_mul,← R.pow,R.inv,mul_comm]
    have hpos : 1 < p^l := Nat.one_lt_pow (by omega) hp
    have h : Fintype.card K - 1 ∣ p^l - 1 := by
      apply (FiniteField.forall_pow_eq_one_iff K _).mp
      intro u
      have hu : (u:K)^(p^l) = (u:K) :=
        Subtype.ext (show ((u:K):F)^(p^l) = ((u:K):F) from hf (u:K).property)
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_one]
      apply mul_right_cancel₀ u.ne_zero
      rw [← pow_succ,Nat.sub_add_cancel (by omega),hu,one_mul]
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [← hq]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem threshold_char_two [CharP F 2] (hq : Fintype.card F = 2^m) (hl : l < m)
    (hq' : 3 < 2^m) (ha : 2^m = 4 → l = 0) (hc : Effective C)
    (hd : DivisibleBy C (2^(1+m*(3*baseDegree m l-2)))) :
    hMax (2^l) C = finrank F C := by
  have he : 1+2^l < Fintype.card F-1 := hq.symm ▸ strict_degree Nat.prime_two hl hq' ha
  obtain ⟨J,_,D,hs⟩ := partition hc
  have ht : 2 ≤ degree F (2^l) := by
    have hh := (subfield_size (d := 1+2^l) (powerField F (2^l)) fun z =>
      (powerIn (2^l) z).property).resolve_right (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _))
    rw [degree_card (p := 2)] at hh
    by_contra! h
    interval_cases degree F (2^l) <;> simp at hh <;> omega
  have hb := degree_le hq hl
  apply threshold (g := 1) hq he D hs (by omega)
  · rw [one_mul]
    exact fun x hx => (pow_dvd_pow _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 hb) _)) _)).trans (hd x hx)
  apply binary_additive
  exact Subfield.card_bot _ 2

/-- The only external additive-basis hypothesis in the odd branch. -/
def Keevash (p : ℕ) : Prop :=
  ∀ (P : Type u) (_ : Field P) (_ : Fintype P) (_ : Fintype.card P = p)
    (V J : Type (max u v)) (_ : AddCommGroup V) (_ : Module P V)
    (_ : FiniteDimensional P V) (_ : Fintype J), AdditiveBases P V J (2*(p-1))

theorem threshold_odd (hp : Odd p) (hq : Fintype.card F = p^m) (hl : l < m)
    (hq' : 3 < p^m) (hc : Effective C)
    (hd : DivisibleBy C (p^(1+m*(6*baseDegree m l*(p-1)-2))))
    (hK : Keevash.{u,v} p) : hMax (p^l) C = finrank F C := by
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hp' := CharP.char_is_prime F p
  have he : 1+p^l < Fintype.card F-1 := by
    rw [hq]
    exact strict_degree hp' hl hq' (fun h => (show Odd 4 from h ▸ hp.pow).elim
      (by intro k hk; omega))
  obtain ⟨J,_,D,hs⟩ := partition hc
  have ht : 2 ≤ 2*(p-1)*degree F (p^l) := by
    have hd' : 0 < degree F (p^l) := Module.finrank_pos
    have := hp'.two_le
    exact (show 2 ≤ 2*(p-1) by omega).trans (Nat.le_mul_of_pos_right _ hd')
  apply threshold hq he D hs ht
  · rw [show 3 * (2 * (p-1) * degree F (p^l)) = 6 * degree F (p^l) * (p-1) by ring]
    have h := Nat.mul_le_mul_right (p-1) (Nat.mul_le_mul_left 6 (degree_le hq hl))
    exact fun x hx => (pow_dvd_pow _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)) _)).trans (hd x hx)
  apply hK <;> try infer_instance
  rw [← Nat.card_eq_fintype_card]
  exact Subfield.card_bot _ p

end
end InfoTheory.PaperProofs.DivisibleMonomialHull
