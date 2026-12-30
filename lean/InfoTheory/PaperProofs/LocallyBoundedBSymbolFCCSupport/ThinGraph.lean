module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Sampler
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Fan

/-! Supersaturation, sparse triple shifts and the consequences of the cited Brooks theorem. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Transversal

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

def pick (f : Fin m → Fin n) (i : Fin m) : Fin (m*n) := finProdFinEquiv (i,f i)

theorem pick_strict (f : Fin m → Fin n) : StrictMono (pick f) := by
  intro i j h
  change (f i).val+n*i.val < (f j).val+n*j.val
  have hh := Nat.mul_le_mul_left n (show i.val+1 ≤ j.val from h)
  rw [Nat.mul_succ] at hh
  omega

def through (A : Finset (Fin (m*n))) :=
  univ.filter fun f : Fin m → Fin n => A ⊆ univ.image (pick f)

theorem through_count (A : Finset (Fin (m*n))) (ha : A.card = 4) :
    (through A).card*n^4 ≤ n^m := by
  rcases (through A).eq_empty_or_nonempty with he|⟨f,hf⟩
  · simp [he]
  let B := univ.filter fun i => pick f i ∈ A
  have he : B.image (pick f) = A := by
    ext x
    constructor
    · intro h;obtain ⟨y,hy,rfl⟩ := mem_image.mp h;exact (mem_filter.mp hy).2
    intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ((mem_filter.mp hf).2 hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  have hb : B.card = 4 := by rw [← card_image_of_injective _ (pick_strict f).injective,he,ha]
  let Q := Fintype.piFinset fun i => if i ∈ B then {f i} else univ
  have h : through A ⊆ Q := by
    intro g hg
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ B
    · obtain ⟨j,_,hj⟩ := mem_image.mp ((mem_filter.mp hg).2 (mem_filter.mp hi).2)
      obtain ⟨rfl,heq⟩ := Prod.mk.inj (finProdFinEquiv.injective hj)
      simp [hi,heq]
    simp [hi]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card h)) ?_
  have hh (i) : (if i ∈ B then ({f i} : Finset _) else univ).card =
      if i ∉ B then n else 1 := by split_ifs <;> simp_all
  rw [Fintype.card_piFinset,prod_congr rfl (fun i _ => hh i),← prod_filter,
    show univ.filter (fun i => i ∉ B) = univ \ B by ext;simp,prod_const,← pow_add,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,← hb,
    Nat.sub_add_cancel (by simpa using card_le_univ B)]

def expand (f : Fin m → Fin n) (x : Tup 3 m) : Tup 3 (m*n) :=
  ⟨pick f ∘ x.val,(pick_strict f).comp x.property⟩

theorem forced (hm : (downsets C).card < m) (f : Fin m → Fin n)
    (g : Tup 3 (m*n) → Fin C) :
    ∃ x y, Shift x y ∧ g (expand f x) = g (expand f y) := by
  by_contra! hn
  apply hm.not_ge
  apply downset_bound
  exact (chrom_le (R := @Shift 3 m) (g ∘ expand f) hn).trans (by simp)

def incoming (g : Tup 3 M → Fin C) (u : Pairs M) (a : Fin M) : Fin (C+2) :=
  if h : a < u.1 ∧ u.1 < u.2 then (g (tripleOf a u.1 u.2 h.1 h.2)).succ.succ else 0

def outgoing (g : Tup 3 M → Fin C) (u : Pairs M) (a : Fin M) : Fin (C+2) :=
  if h : u.1 < u.2 ∧ u.2 < a then (g (tripleOf u.1 u.2 a h.1 h.2)).succ.succ else 1

def test (g : Tup 3 M → Fin C) (u : Pairs M) : Test M (C+2) :=
  (incoming g u,outgoing g u)

theorem match_iff (g : Tup 3 M → Fin C) (a b c d : Fin M) :
    (a,d) ∈ equalPairs (test g (b,c)) ↔
      ∃ (ha : a < b) (hb : b < c) (hc : c < d),
        g (tripleOf a b c ha hb) = g (tripleOf b c d hb hc) := by
  simp only [equalPairs,mem_filter,mem_univ,true_and,test,incoming,outgoing]
  split_ifs with h1 h2 h3
  · simp [h1.1,h1.2,h2.2]
  · constructor
    · intro h;have he := congrArg Fin.val h;simp at he
    rintro ⟨_,h,h',_⟩;exact (h2 ⟨h,h'⟩).elim
  · constructor
    · intro h;have he := congrArg Fin.val h;simp at he
    rintro ⟨h,h',_,_⟩;exact (h1 ⟨h,h'⟩).elim
  · constructor
    · intro h;have he := congrArg Fin.val h;simp at he
    rintro ⟨h,h',_,_⟩;exact (h1 ⟨h,h'⟩).elim

def four (x y : Pairs M) : Finset (Fin M) := {y.1,x.1,x.2,y.2}

theorem four_size (g : Tup 3 M → Fin C) (u v : Pairs M) (h : v ∈ equalPairs (test g u)) :
    (four u v).card = 4 := by
  rcases u with ⟨b,c⟩
  rcases v with ⟨a,d⟩
  obtain ⟨ha,hb,hc,_⟩ := (match_iff _ _ _ _ _).mp h
  simp [four,ha.ne,hb.ne,hc.ne,(ha.trans hb).ne,(hb.trans hc).ne,((ha.trans hb).trans hc).ne]

end Thin

end Transversal

section Saturation

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

def covers (g : Tup 3 (m*n) → Fin C) (x : Pairs (m*n)) :=
  (equalPairs (test g x)).biUnion fun y => through (four x y)

theorem as_triple (x : Tup 3 M) : x = tripleOf (x.val 0) (x.val 1) (x.val 2)
    (x.property (by decide)) (x.property (by decide)) := by
  apply Subtype.ext;funext i;fin_cases i <;> rfl

theorem expand_shift (f : Fin m → Fin n) {x y : Tup 3 m} (h : Shift x y) :
    Shift (expand f x) (expand f y) :=
  ⟨fun i => pick_strict f (h.1 i),fun i j e => congrArg (pick f) (h.2 i j e)⟩

theorem shift_as_match (g : Tup 3 M → Fin C) {x y : Tup 3 M} (h : Shift x y)
    (hg : g x = g y) :
    (x.val 0,y.val 2) ∈ equalPairs (test g (x.val 1,x.val 2)) := by
  have h1 : x.val 1 = y.val 0 := h.2 1 0 rfl
  have h2 : x.val 2 = y.val 1 := h.2 2 1 rfl
  refine (match_iff _ _ _ _ _).mpr ⟨x.property (by decide),x.property (by decide),h.1 2,?_⟩
  rw [← as_triple x,hg]
  congr 1
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [tripleOf,h1,h2]

theorem cover_all (hm : (downsets C).card < m) (g : Tup 3 (m*n) → Fin C) :
    univ ⊆ univ.biUnion (covers g) := by
  intro f _
  obtain ⟨x,y,h,hg⟩ := forced hm f g
  have e := shift_as_match g (expand_shift f h) hg
  refine mem_biUnion.mpr ⟨_,mem_univ _,mem_biUnion.mpr ⟨_,e,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  simp only [four,insert_subset_iff,singleton_subset_iff]
  exact ⟨mem_image_of_mem _ (mem_univ (x.val 0)),mem_image_of_mem _ (mem_univ (x.val 1)),
    mem_image_of_mem _ (mem_univ (x.val 2)),mem_image_of_mem _ (mem_univ (y.val 2))⟩

theorem supersaturate (hm : (downsets C).card < m) (hn : 0 < n)
    (g : Tup 3 (m*n) → Fin C) :
    ∃ x, n^2 ≤ m^2 * (equalPairs (test g x)).card := by
  have hm' := Nat.zero_lt_of_lt hm
  have h (x) : (covers g x).card*n^4 ≤ (equalPairs (test g x)).card*n^m := by
    unfold covers
    refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
    rw [sum_mul]
    refine (sum_le_sum (fun y hy => through_count (four x y) (four_size g x y hy))).trans ?_
    simp
  have h1 := (card_le_card (cover_all hm g)).trans card_biUnion_le
  have h2 := Nat.mul_le_mul_right (n^4) h1
  rw [sum_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h2
  have h3 := h2.trans (sum_le_sum (fun x _ => h x))
  rw [← sum_mul,mul_comm (n^m)] at h3
  have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos hn)
  let _ : NeZero (m*n) := ⟨(Nat.mul_pos hm' hn).ne'⟩
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => (equalPairs (test g x)).card) univ_nonempty
  have h5 := h4.trans (sum_le_sum hx)
  rw [sum_const,smul_eq_mul,card_univ,show Fintype.card (Pairs (m*n)) = m^2*n^2 by
    simp [Pairs];ring] at h5
  refine ⟨x, Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n:=2) hn)⟩
  convert h5 using 1 <;> ring

end Thin

end Saturation

section NoCycles

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

open Fan

def arrow (S : Board M) (x y : Tup 3 M) := Shift x y ∧ (x.val 0,y.val 2) ∈ S
def graph (S : Board M) (x y : Tup 3 M) := arrow S x y ∨ arrow S y x

theorem graph_simple (S : Board M) : Simple (graph S) := by
  constructor
  · intro x h; rcases h with h|h <;> exact shift_irrefl (by decide) x h.1
  exact fun _ _ h => Or.symm h

theorem sub_shift (S : Board M) {x y : Tup 3 M} (h : graph S x y) : both x y :=
  h.imp And.left And.left

variable {S : Board M} {x y z w : Tup 3 M}

theorem mid_increases (h : arrow S x y) : x.val 1 < y.val 1 := h.1.1 1

theorem no_triangle (h : graph S x y) (h' : graph S y z) (h'' : graph S z x) : False := by
  have he (a b c) (ha : arrow S a b) (hb : arrow S b c) (hc : graph S a c) : False := by
    rcases hc with hc|hc
    · have hh : b.val 0 = c.val 0 := (ha.1.2 1 0 rfl).symm.trans (hc.1.2 1 0 rfl)
      exact (hb.1.1 0).ne hh
    exact (lt_trans (mid_increases ha) (mid_increases hb)).not_ge (mid_increases hc).le
  have hs := (graph_simple S).2
  rcases h with h|h <;> rcases h' with h'|h' <;> rcases h'' with h''|h'' <;>
    first | exact he _ _ _ h h' (Or.inr h'') | exact he _ _ _ h h' (Or.inl h'')
          | exact he _ _ _ h' h (Or.inr h'') | exact he _ _ _ h' h (Or.inl h'')
          | exact he _ _ _ h h'' (Or.inl h') | exact he _ _ _ h'' h (Or.inl h')
          | exact he _ _ _ h' h'' (Or.inl h) | exact he _ _ _ h'' h' (Or.inl h)

theorem middle_unique (h : arrow S x y) (h' : arrow S y z)
    (hw : graph S x w) (hw' : graph S w z) : y = w := by
  have h1 := mid_increases h
  have h2 := mid_increases h'
  rcases hw with hw|hw <;> rcases hw' with hw'|hw'
  · apply Subtype.ext
    funext i
    fin_cases i
    · exact (h.1.2 1 0 rfl).symm.trans (hw.1.2 1 0 rfl)
    · exact (h.1.2 2 1 rfl).symm.trans (hw.1.2 2 1 rfl)
    exact (h'.1.2 2 1 rfl).trans (hw'.1.2 2 1 rfl).symm
  · exact ((h1.trans h2).ne ((hw.1.2 1 0 rfl).trans (hw'.1.2 1 0 rfl).symm)).elim
  · exact ((h1.trans h2).ne ((hw.1.2 2 1 rfl).symm.trans (hw'.1.2 2 1 rfl))).elim
  exact ((h1.trans h2).not_ge ((mid_increases hw').trans (mid_increases hw)).le).elim

theorem left_same (h : arrow S x y) (h' : arrow S z y) (he : x.val 0 = z.val 0) :
    x = z := by
  apply Subtype.ext;funext i;fin_cases i
  · exact he
  · exact (h.1.2 1 0 rfl).trans (h'.1.2 1 0 rfl).symm
  exact (h.1.2 2 1 rfl).trans (h'.1.2 2 1 rfl).symm

theorem right_same (h : arrow S x y) (h' : arrow S x w) (he : y.val 2 = w.val 2) :
    y = w := by
  apply Subtype.ext;funext i;fin_cases i
  · exact (h.1.2 1 0 rfl).symm.trans (h'.1.2 1 0 rfl)
  · exact (h.1.2 2 1 rfl).symm.trans (h'.1.2 2 1 rfl)
  exact he

theorem oriented_free (hs : NoSquare S) (h : arrow S x y) (h' : graph S y z)
    (h'' : graph S z w) (h''' : graph S w x) : x = z ∨ y = w := by
  have sym := (graph_simple S).2
  rcases h' with h'|h'
  · exact Or.inr (middle_unique h h' (sym _ _ h''') (sym _ _ h''))
  rcases h''' with h'''|h'''
  · exact Or.inl (middle_unique h''' h (sym _ _ h'') (Or.inl h'))
  rcases h'' with h''|h''
  · exact (hs _ _ _ _ h.2 h'''.2 h'.2 h''.2).imp (left_same h h') (right_same h h''')
  exact Or.inr (middle_unique h''' h'' (Or.inl h) (Or.inr h')).symm

theorem graph_free (hs : NoSquare S) (h : graph S x y) (h' : graph S y z)
    (h'' : graph S z w) (h''' : graph S w x) : x = z ∨ y = w := by
  rcases h with h|h
  · exact oriented_free hs h h' h'' h'''
  have sym := (graph_simple S).2
  exact (oriented_free hs h (sym _ _ h''') (sym _ _ h'') (sym _ _ h')).symm

end Thin

end NoCycles

section ThinGraph

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

open Fan

theorem degree_bound {S : Board M} (h : BoundedBoard d S) :
    degreeBound (graph S) (6*d) := by
  intro x
  let L := univ.filter fun y => arrow S y x
  let R := univ.filter fun y => arrow S x y
  have hl : L.card ≤ 3*d := by
    apply le_trans _ (h (x.val 2)).2
    refine card_le_card_of_injOn (fun y => (y.val 0,x.val 2)) ?_ ?_
    · intro y hy
      exact mem_inter.mpr ⟨(mem_filter.mp hy).2.2,by simp [cols]⟩
    intro y hy z hz he
    exact left_same (mem_filter.mp hy).2 (mem_filter.mp hz).2 (Prod.mk.inj he).1
  have hr : R.card ≤ 3*d := by
    apply le_trans _ (h (x.val 0)).1
    refine card_le_card_of_injOn (fun y => (x.val 0,y.val 2)) ?_ ?_
    · intro y hy
      exact mem_inter.mpr ⟨(mem_filter.mp hy).2.2,by simp [rows]⟩
    intro y hy z hz he
    exact right_same (mem_filter.mp hy).2 (mem_filter.mp hz).2 (Prod.mk.inj he).2
  have e : univ.filter (graph S x) = R ∪ L := by ext;simp [R,L,graph]
  rw [e]
  exact (card_union_le _ _).trans (by omega)

theorem local_upper (S : Board M) : localNumber (graph S) ≤ 3 := by
  refine local_le (f := center 2) ⟨fun _ _ h => centers_proper 2 _ _ (sub_shift _ h),?_⟩
  intro x
  let _ : DecidableEq (Fin M ⊕ Fin 2) := fun a b => Classical.propDecidable (a=b)
  let _ : DecidableEq (Tup 3 M) := fun a b => Classical.propDecidable (a=b)
  let T := insert (center 2 x) (univ.image (sides (s:=2) x))
  have h : T.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)
  refine le_trans (card_le_card ?_) h
  intro c hc
  rw [mem_image] at hc
  obtain ⟨y,hy,rfl⟩ := hc
  rw [mem_insert] at hy
  rcases hy with rfl|hy
  · exact mem_insert_self _ _
  obtain ⟨j,hj⟩ := sides_cover (by decide : 2 ≤ 2) x y (sub_shift S (mem_filter.mp hy).2)
  exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,hj.symm⟩)

theorem high_chrom (hm : (downsets C).card < m) (hn : 0 < n) {S : Board (m*(m*n))}
    (h : Hits (C+2) (n^2) S) : C < chrom (graph S) := by
  by_contra! hc
  obtain ⟨c,hc'⟩ := chrom_attain (graph_simple S).1
  let g := fun x => Fin.castLE hc (c x)
  have hp (x y) (he : graph S x y) : g x ≠ g y :=
    fun e => hc' x y he (Fin.ext (congrArg (Fin.val (n:=C)) e))
  have hm' := Nat.zero_lt_of_lt hm
  obtain ⟨u,hu⟩ := supersaturate hm (Nat.mul_pos hm' hn) g
  rw [mul_pow] at hu
  obtain ⟨⟨a,d⟩,hs,hg⟩ := not_disjoint_iff.mp
    (h (test g u) (Nat.le_of_mul_le_mul_left hu (Nat.pow_pos hm')))
  rcases u with ⟨b,c⟩
  obtain ⟨ha,hb,hc'',he⟩ := (match_iff _ _ _ _ _).mp hg
  exact hp _ _ (Or.inl ⟨triple_edge ha hb hc'',hs⟩) he

def Adequate (C M d : ℕ) (S : Board M) :=
  NoSquare S ∧ degreeBound (graph S) (6*d) ∧ localNumber (graph S) = 3 ∧ C < chrom (graph S)

theorem obtain_graph (hc : 3 ≤ C) (hm : (downsets C).card < m)
    (hd : 2*(16+2*Real.log (C+2:ℕ))*m^4 ≤ (d:ℝ)) (hd' : 0 < d) :
    ∃ M, ∃ S : Board M, Adequate C M d S := by
  have hm' := Nat.zero_lt_of_lt hm
  let n := d^4
  let M := m*(m*n)
  have hn : 0 < n := Nat.pow_pos hd'
  have hM : d^4 ≤ M := le_trans (Nat.le_mul_of_pos_left n hm') (Nat.le_mul_of_pos_left _ hm')
  have h : (16+2*Real.log (C+2:ℕ))*(M:ℝ) ≤ ((d:ℝ)/M)/2*(n^2:ℕ) := by
    unfold M
    push_cast at hd ⊢
    field_simp
    nlinarith only [hd]
  obtain ⟨S,hS,hf,hg⟩ := sampler (by omega : 0 < C+2) hd' hM h
  have hχ := high_chrom hm hn hg
  refine ⟨M,S,hf,degree_bound hS,le_antisymm (local_upper S) ?_,hχ⟩
  by_contra! hle
  have := local_two (graph_simple S) (show localNumber (graph S) ≤ 2 by omega)
  omega

end Thin

end ThinGraph

section ThinDegree

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

open Fan Real

def delta {V : Type} [Fintype V] (G : V → V → Prop) :=
  univ.sup fun x => (univ.filter (G x)).card

theorem degree_lower {V : Type} [Fintype V] {G : V → V → Prop} (h : Simple G) :
    localNumber G ≤ delta G + 1 := by
  refine local_le (f := (id : V → V)) ⟨fun x y he e => h.1 y ((show x = y from e) ▸ he),?_⟩
  intro x
  apply card_image_le.trans
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (le_sup (f := fun y => (univ.filter (G y)).card) (mem_univ x)) 1

theorem ds_bound (C : ℕ) :
    1 ≤ (downsets C).card ∧ (downsets C).card ≤ 2^(2^C) := by
  refine ⟨card_pos.mpr ⟨∅,by simp [downsets]⟩,?_⟩
  simpa [Family] using card_le_univ (downsets C)

def price (C : ℕ) := ⌈2*(16+2*log (C+2:ℕ))*((downsets C).card+1:ℝ)^4⌉₊

theorem priced (hc : 3 ≤ C) :
    ∃ M, ∃ S : Board M, Adequate C M (price C) S ∧
      2 ≤ delta (graph S) ∧ delta (graph S) ≤ 6*price C := by
  have h : 0 < price C := by
    have hl := log_nonneg (show (1:ℝ) ≤ ((C+2:ℕ):ℝ) by exact_mod_cast (show 1 ≤ C+2 by omega))
    apply Nat.ceil_pos.mpr
    positivity
  obtain ⟨M,S,hS⟩ := obtain_graph (d := price C) hc (Nat.lt_succ_self (downsets C).card)
    (by rw [Nat.cast_succ (downsets C).card];unfold price; exact Nat.le_ceil _) h
  have h1 := degree_lower (graph_simple S)
  rw [hS.2.2.1] at h1
  exact ⟨M,S,hS,by omega,Finset.sup_le fun x _ => hS.2.1 x⟩

theorem price_upper (hc : 3 ≤ C) :
    6*(price C:ℝ) ≤ 96*(33+8*log C)*((downsets C).card:ℝ)^4 := by
  have h1 : (3:ℝ) ≤ C := by exact_mod_cast hc
  have hz := log_nonneg (show (1:ℝ) ≤ C by linarith)
  have hl : log (C+2:ℕ) ≤ 2*log (C:ℝ) := by
    have he := log_pow (C:ℝ) 2
    push_cast at he
    rw [← he]
    apply log_le_log (by positivity)
    push_cast; nlinarith
  have hd : (1:ℝ) ≤ (downsets C).card := by exact_mod_cast (ds_bound C).1
  have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤
      2*(16+2*log (C+2:ℕ))*((downsets C).card+1:ℝ)^4 by
    have := log_nonneg (show (1:ℝ) ≤ ((C+2:ℕ):ℝ) by exact_mod_cast (show 1 ≤ C+2 by omega))
    positivity)
  have h3 := pow_le_pow_left₀ (show (0:ℝ) ≤ (downsets C).card+1 by positivity)
    (show ((downsets C).card+1:ℝ) ≤ 2*(downsets C).card by linarith) 4
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 32+8*log C by positivity)
  have h5 := mul_le_mul_of_nonneg_right hl
    (show (0:ℝ) ≤ ((downsets C).card+1:ℝ)^4 by positivity)
  have h6 := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hd 4
  unfold price
  nlinarith only [h2,h4,h5,h6]

theorem price_log (hc : 3 ≤ C) :
    6*(price C:ℝ) ≤ (96*(33/log 3 + 8))*((downsets C).card:ℝ)^4*log C := by
  have h := log_le_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ) ≤ C by exact_mod_cast hc)
  have hl := log_pos (by norm_num : (1:ℝ) < 3)
  have h1 : (33:ℝ) ≤ 33/log 3 * log C := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl];linarith
  apply (price_upper hc).trans
  nlinarith only [mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ ((downsets C).card:ℝ)^4 by positivity)]

theorem price_loglog (hc : 3 ≤ C) {z : ℕ} (hz : 2 ≤ z) (hz' : z ≤ 6*price C) :
    log (log z) ≤ 110*(C:ℝ) := by
  have h1 : (3:ℝ) ≤ C := by exact_mod_cast hc
  have h2 : (1:ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have h3 : ((downsets C).card:ℝ) ≤ (2:ℝ)^(2^C) := by exact_mod_cast (ds_bound C).2
  have h4 : (z:ℝ) ≤ 96*(33+8*C)*((2:ℝ)^(2^C))^4 := by
    have he : (z:ℝ) ≤ 6*(price C:ℝ) := by exact_mod_cast hz'
    apply (he.trans (price_upper hc)).trans
    apply mul_le_mul _ (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _) (by positivity) (by positivity)
    linarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < C)]
  have h5 := log_le_log (by positivity : (0:ℝ) < z) h4
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h5
  push_cast at h5
  have h6 : (C:ℝ) ≤ (2:ℝ)^C := by exact_mod_cast (Nat.lt_two_pow_self (n := C)).le
  have h7 : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h8 : log z ≤ 1000*(2:ℝ)^C := by
    rw [log_mul (by norm_num) (by positivity)] at h5
    nlinarith only [h1,h5,h6,mul_le_mul_of_nonneg_left h7 (show (0:ℝ) ≤ 2^C by positivity),
      log_le_sub_one_of_pos (by positivity : (0:ℝ) < 33+8*C),log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 96)]
  have h9 := log_le_log (log_pos h2) h8
  rw [log_mul (by norm_num) (by positivity),log_pow] at h9
  have h10 : log (1000:ℝ) ≤ 10 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 10
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  nlinarith

end Thin

end ThinDegree

section Brooks

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

open Fan

variable {V : Type} [Fintype V] {G : V → V → Prop}

/-- The cited Brooks theorem in the form needed here, for d ≥ 3. -/
def Brooks (d : ℕ) :=
  ∀ (V : Type) [Fintype V] (G : V → V → Prop), Simple G → degreeBound G d →
    d < chrom G → ∃ e : Fin (d+1) → V, ∀ i j, i ≠ j → G (e i) (e j)

theorem brooks_upper (hb : Brooks d) (hd : 3 ≤ d)
    (h : Simple G) (hD : degreeBound G d) (hl : localNumber G ≤ 3) :
    chrom G ≤ d := by
  by_contra! hn
  obtain ⟨e,he⟩ := hb V G h hD hn
  have h1 := (local_clique h e he).trans hl
  rw [Fintype.card_fin] at h1
  omega

theorem three_example : ∃ (G : Fin 3 → Fin 3 → Prop),
    Simple G ∧ degreeBound G 3 ∧ localNumber G = 3 ∧ chrom G = 3 := by
  let G : Fin 3 → Fin 3 → Prop := (· ≠ ·)
  have h : Simple G := ⟨fun _ => not_not_intro rfl,fun _ _ e => Ne.symm e⟩
  have he : ∀ x y : Fin 3, x ≠ y → G (id x) (id y) := fun _ _ => id
  refine ⟨G,h,fun x => (card_le_univ _).trans (by simp),?_,?_⟩
  · apply le_antisymm
    · exact local_le (f := (id : Fin 3 → Fin 3)) ⟨he,fun x => (card_le_univ _).trans (by simp)⟩
    simpa using local_clique h id he
  exact le_antisymm ((chrom_le id he).trans (by simp)) (by simpa using chrom_clique h.1 id he)

end Thin

end Brooks

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
