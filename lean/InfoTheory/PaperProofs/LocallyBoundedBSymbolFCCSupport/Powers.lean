module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Blocks
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Varshamov

/-! Power bases, systematic check maps, and sparse projective insertion. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Powers

variable {k r t b m l : ℕ} {A Y : Type}

open IntermediateField

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n q : ℕ}

/-- A full-period element with independent initial powers. -/
structure FullPeriod (F : Type) [Field F] [Algebra F E] [Fintype F] (m : ℕ) (α : E) : Prop where
  nz : α ≠ 0
  order : orderOf α = Fintype.card F^m - 1
  basis : LinearIndependent F (fun i : Fin m => α^i.val)
  degree : (minpoly F α).natDegree = m

variable [Fintype F] [Fintype E]

theorem period_exists (F E : Type) [Field F] [Field E] [Algebra F E]
    [Fintype F] [Fintype E] (h : Module.finrank F E = m) : ∃ α : E, FullPeriod F m α := by
  obtain ⟨α,hα⟩ := @IsCyclic.exists_generator Eˣ _ _
  have ht : F⟮(α:E)⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    obtain ⟨n,hn⟩ := Set.mem_range.mp (hα (Units.mk0 x hx))
    rw [show x = (α:E)^n by norm_cast;rw [hn,Units.val_mk0]]
    exact zpow_mem (mem_adjoin_simple_self F (E := E) (α:E)) n
  refine ⟨α,α.ne_zero,?_,?_,((Field.primitive_element_iff_minpoly_natDegree_eq F (α:E)).mp ht).trans h⟩
  · rw [orderOf_units,orderOf_eq_card_of_forall_mem_zpowers hα,Nat.card_units,
      Module.natCard_eq_pow_finrank (K := F),h,Nat.card_eq_fintype_card]
  have hd := ((Field.primitive_element_iff_minpoly_natDegree_eq F (α:E)).mp ht).trans h
  rw [← hd]
  exact linearIndependent_pow (α:E)

theorem extension_data (F : Type) [Field F] [Fintype F] (hm : 0 < m) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Fintype.card E = Fintype.card F^m ∧ ∃ α : E, FullPeriod F m α := by
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero m := ⟨hm.ne'⟩
  let E := FiniteField.Extension F p m
  let _ := Fintype.ofFinite E
  refine ⟨E,inferInstance,inferInstance,inferInstance,?_,
    period_exists F E (FiniteField.finrank_extension F p m)⟩
  simpa only [Nat.card_eq_fintype_card] using FiniteField.natCard_extension F p m

theorem power_period (h : FullPeriod F m α) (he : Fintype.card E = Fintype.card F^m) :
    ∃ u : F, u ≠ 0 ∧ α^(projectivePoints (Fintype.card F) m) = algebraMap F E u := by
  have ee : algebraMap F E (Algebra.norm F α) = α^projectivePoints (Fintype.card F) m := by
    rw [FiniteField.algebraMap_norm_eq_pow,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      he,projectivePoints]
  refine ⟨_,?_,ee.symm⟩
  intro hn
  rw [hn,map_zero] at ee
  exact pow_ne_zero _ h.nz ee.symm

omit [Fintype E] in
theorem power_distinct (h : FullPeriod F m α) {i j : ℕ} (hij : i < j)
    (hj : j < projectivePoints (Fintype.card F) m) (u : F) :
    α^j ≠ u • α^i := by
  intro he
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hn : u ≠ 0 := by
    intro e;rw [e,zero_smul] at he;exact pow_ne_zero _ h.nz he
  have h1 : α^(j-i) = algebraMap F E u := by
    apply mul_right_cancel₀ (pow_ne_zero i h.nz)
    rw [← pow_add,Nat.sub_add_cancel hij.le]
    rw [Algebra.smul_def] at he
    exact he
  have h2 : α^((j-i)*(Fintype.card F-1)) = 1 := by
    rw [pow_mul,h1,← map_pow,FiniteField.pow_card_sub_one_eq_one _ hn,map_one]
  have h3 := orderOf_le_of_pow_eq_one (Nat.mul_pos (Nat.sub_pos_of_lt hij) (by omega)) h2
  rw [h.order] at h3
  have h4 := Nat.mul_lt_mul_of_pos_left (show j-i < projectivePoints (Fintype.card F) m by omega)
    (show 0 < Fintype.card F-1 by omega)
  rw [mul_comm (j-i)] at h3
  have := geometric_points hq m
  omega

end Powers

section Syndrome

variable {k r t b m l : ℕ} {A Y : Type}

namespace Singer

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n q : ℕ} {x : Fin n → F} {w : Fin n → E}

def support (x : Fin n → F) := univ.filter fun i => x i ≠ 0

theorem mem_support {i : Fin n} : i ∈ support x ↔ x i ≠ 0 := by simp [support]

theorem supp_eq (x : Fin n → F) : supp n (neqAt 0 x) = (support x).image Fin.val := by
  ext i
  simp only [supp,mem_filter,mem_range,neqAt,mem_image,mem_support,Pi.zero_apply]
  constructor
  · rintro ⟨h,h',he⟩; exact ⟨⟨i,h⟩,he.symm,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨a.isLt,a.isLt,ha.symm⟩

def syndrome (w : Fin n → E) (x : Fin n → F) := ∑ i, x i • w i

theorem syndrome_sub (w : Fin n → E) (x y : Fin n → F) :
    syndrome w (x-y) = syndrome w x - syndrome w y := by simp [syndrome,sub_smul,sum_sub_distrib]

theorem syndrome_sparse (w : Fin n → E) (x : Fin n → F) :
    syndrome w x = ∑ i : ↥(support x), x i.val • w i.val := by
  unfold syndrome
  rw [← sum_subset (subset_univ (support x)) (by
    intro i _ hi
    simp only [mem_support,not_not] at hi
    rw [hi,zero_smul])]
  exact (support x).sum_subtype (p := (· ∈ support x)) (by simp) _

theorem no_short [Fintype F] (h : FullPeriod F m α)
    (f : ↥(support x) → Fin m) (hf : Function.Injective f)
    (z : E) (hz : z ≠ 0)
    (hs : ∀ i : ↥(support x), ∃ a : F, a ≠ 0 ∧ w i.val = z*(a • α^(f i).val))
    (hw : syndrome w x = 0) : x = 0 := by
  choose a ha hv using hs
  let c (i : ↥(support x)) := x i.val * a i
  have h0 : ∑ i, c i • α^(f i).val = 0 := by
    apply (mul_eq_zero.mp (show z * (∑ i, c i • α^(f i).val) = 0 by
      rw [mul_sum,← hw,syndrome_sparse]
      exact sum_congr rfl fun i _ => by rw [hv]; simp [c,Algebra.smul_def];ring)).resolve_left hz
  have h1 := Fintype.linearIndependent_iff.mp (h.basis.comp f hf) c h0
  funext i
  by_contra hn
  let j : ↥(support x) := ⟨i,mem_support.mpr hn⟩
  exact mul_ne_zero hn (ha j) (h1 j)

def admissible (n t r : ℕ) (S : Finset (Fin n)) :=
  S.card ≤ 2 ∨ (∃ a : Fin n, ∀ i ∈ S, offset n a.val i.val ≤ t) ∨
    ∀ i ∈ S, n-r ≤ i.val

theorem narrow_support (ht : 1 ≤ t) (hn : 2*t < n) (hd : dist t 0 x ≤ 2*t)
    (r : ℕ) : admissible n t r (support x) := by
  by_cases h : (support x).card ≤ 2
  · exact Or.inl h
  let D := supp n (neqAt 0 x)
  let S := cuts n t D
  have hD : D ⊆ range n := filter_subset _ _
  have he : D.card = (support x).card := by unfold D; rw [supp_eq,card_image_of_injective _ Fin.val_injective]
  have hn' : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := burst_decomposition n t (2*t) (neqAt 0 x) ht hn' hn hd
  change S.card*t + ∑ j ∈ S, ((piece n D S j).card-1) = dist t 0 x at h6
  change 1 ≤ S.card at h1
  have hs : S.card = 1 := by
    by_contra hne
    have h7 := Nat.mul_le_mul_right t (show 2 ≤ S.card by omega)
    have h8 : D.card ≤ S.card + ∑ j ∈ S, ((piece n D S j).card-1) := by
      apply (card_le_card h4).trans
      apply card_biUnion_le.trans
      have h1 : S.card = ∑ _j ∈ S, (1:ℕ) := by simp
      rw [h1,← sum_add_distrib]
      exact sum_le_sum fun j _ => by unfold S D; omega
    have h9 : S.card ≤ 2 := by
      change S.card ≤ 2*t/t at h2
      rwa [Nat.mul_div_cancel _ ht] at h2
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp hs
  have ha' : a ∈ S := by simp [ha]
  have haD : a ∈ D := (mem_filter.mp ha').1
  have han := mem_range.mp (hD haD)
  have h7 := gap_sum (show S ⊆ range n from (filter_subset _ _).trans hD) ⟨a,ha'⟩
  have h8 := piece_card hD (show S ⊆ D from filter_subset _ _) ha'
  rw [hs,one_mul,ha,sum_singleton] at h6
  rw [ha,sum_singleton] at h7
  rw [ha] at h8
  right;left
  refine ⟨⟨a,han⟩,fun i hi => ?_⟩
  have hi' : i.val ∈ D := by unfold D;rw [supp_eq]; exact mem_image_of_mem _ hi
  have h9 := gap_le n a hi'
  dsimp only
  unfold step at h9
  unfold offset
  split_ifs at * <;> omega

def Good (F : Type) [Field F] [Algebra F E] (r t : ℕ) (w : Fin n → E) :=
  ∀ x : Fin n → F, admissible n t r (support x) → syndrome w x = 0 → x = 0

theorem code_of_check [Fintype F] [Fintype E] (ht : 1 ≤ t) (hn : 2*t < k+r)
    (he : Fintype.card E = Fintype.card F^r)
    {w : Fin (k+r) → E} (h : Good F r t w) (l : ℕ) : R F k t t l ≤ r := by
  have aux (u : Fin k → F) : Function.Injective (fun p : Fin r → F => syndrome w (cat u p)) := by
    intro p q eq
    have h0 : syndrome w (cat u p - cat u q) = 0 := by dsimp only at eq; rw [syndrome_sub,eq,sub_self]
    have h1 : cat u p = cat u q := by
      apply sub_eq_zero.mp (h _ (Or.inr (Or.inr ?_)) h0)
      intro i hi
      by_contra! hlt
      apply mem_support.mp hi
      simp [cat,show i.val < k by omega]
    simpa [suffix_cat] using congrArg (suffixVec k r) h1
  have hex (u : Fin k → F) : ∃ p : Fin r → F, syndrome w (cat u p) = 0 :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨aux u,by simp [he]⟩).2 0
  choose p hp using hex
  refine R_le fun _ f _ => red_le (p := p) ?_
  intro u v huv
  by_contra! hlt
  have hd : dist t 0 (cat u (p u)-cat v (p v)) ≤ 2*t := by rw [dist_sub];omega
  have h0 := sub_eq_zero.mp (h _ (narrow_support ht hn hd r) (by rw [syndrome_sub,hp,hp,sub_self]))
  apply huv
  apply congrArg f
  simpa [prefix_cat] using congrArg (prefixVec k r) h0

end Singer

end Syndrome

section Forbidden

variable {k r t b m l : ℕ} {A Y : Type}

namespace Singer

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n q : ℕ} {x : Fin n → F} {w : Fin n → E}

variable [Fintype F] [Fintype E]

def banned (F : Type) [Field F] [Fintype F] [Algebra F E] (w : Fin n → E)
    (T : Finset (Fin n)) :=
  (univ.image (fun u : ↥T → F => ∑ i : ↥T, u i • w i.val)).erase 0

omit [Fintype E] in
theorem banned_bound (F : Type) [Field F] [Fintype F] [Algebra F E] (w : Fin n → E)
    (T : Finset (Fin n)) : (banned F w T).card ≤ Fintype.card F^T.card-1 := by
  unfold banned
  rw [card_erase_of_mem]
  · refine Nat.sub_le_sub_right (card_image_le.trans ?_) _
    simp
  exact mem_image.mpr ⟨fun _ => 0,mem_univ _,by simp⟩

def arc (t : ℕ) (a : Fin n) := univ.filter fun i : Fin n => offset n a.val i.val ≤ t

theorem arc_bound (ht : t+1 < n) (a : Fin n) : (arc t a).card ≤ t+1 := by
  apply le_trans _ (forward_count ht a)
  exact card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_le (mem_filter.mp hi).2⟩⟩

def forbidden (F : Type) [Field F] [Fintype F] [Algebra F E] (w : Fin n → E)
    (t : ℕ) (S : Finset (Fin n)) (i : Fin n) :=
  insert (0:E) ((S.biUnion fun j => banned F w {j}) ∪
    ((smear (t+1) i).biUnion fun a => banned F w ((arc t a).erase i)))

omit [Fintype E] in
theorem forbidden_count (F : Type) [Field F] [Fintype F] [Algebra F E] (w : Fin n → E)
    (ht : t+1 < n) (S : Finset (Fin n)) (i : Fin n) :
    (forbidden F w t S i).card ≤ S.card*(Fintype.card F-1) +
      (t+1)*(Fintype.card F^t-1)+1 := by
  have h1 (j : Fin n) : (banned F w {j}).card ≤ Fintype.card F-1 := by
    simpa using banned_bound F w {j}
  have h2 (a) (ha : a ∈ smear (t+1) i) :
      (banned F w ((arc t a).erase i)).card ≤ Fintype.card F^t-1 := by
    refine (banned_bound F w _).trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right Fintype.card_pos ?_) _)
    rw [card_erase_of_mem (show i ∈ arc t a from mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ (mem_filter.mp ha).2⟩)]
    have := arc_bound ht a; omega
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact card_biUnion_le.trans ((sum_le_sum (fun j _ => h1 j)).trans (by simp))
  exact card_biUnion_le.trans ((sum_le_sum h2).trans (by
    rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ (smear_count ht i)))

omit [Fintype E] in
theorem forced {v : E} {i : Fin n} {T : Finset (Fin n)}
    (hv : v ≠ 0) (hi : i ∈ support x) (hn : i ∉ T)
    (ht : (support x).erase i ⊆ T)
    (hs : syndrome (Function.update w i v) x = 0) : v ∈ banned F w T := by
  have he : x i • v + ∑ j ∈ T, x j • w j = 0 := by
    unfold syndrome at hs
    rw [← sum_subset (subset_univ (insert i T)) (by
      intro j _ hj
      have h0 : x j = 0 := by
        by_contra h1
        by_cases e : j = i
        · exact hj (mem_insert.mpr (Or.inl e))
        exact hj (mem_insert.mpr (Or.inr (ht (mem_erase.mpr ⟨e,mem_support.mpr h1⟩))))
      simp [h0]),sum_insert hn,Function.update_self] at hs
    rw [← hs]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i from fun e => hn (e ▸ hj))]
  refine mem_erase.mpr ⟨hv,mem_image.mpr ⟨fun j => -(x i)⁻¹ * x j.val,mem_univ _,?_⟩⟩
  simp only [mul_smul,← smul_sum]
  rw [← T.sum_subtype (p := (· ∈ T)) (by simp) (fun j => x j • w j),
    eq_neg_of_add_eq_zero_right he,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ (mem_support.mp hi)]

def Safe (F : Type) [Field F] [Algebra F E] (r t : ℕ)
    (S : Finset (Fin n)) (w : Fin n → E) :=
  ∀ x : Fin n → F, support x ⊆ S → admissible n t r (support x) → syndrome w x = 0 → x = 0

omit [Fintype E] in
theorem safe_insert {v : E} {i : Fin n} {S : Finset (Fin n)} (hi : i.val < n-r)
    (h : Safe F r t S w) (hv : v ∉ forbidden F w t S i) :
    Safe F r t (insert i S) (Function.update w i v) := by
  intro x hx ha hs
  have hsub : (support x).erase i ⊆ S := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact (mem_insert.mp (hx hj)).resolve_left hne
  by_cases h1 : i ∈ support x
  case neg =>
    rw [erase_eq_of_notMem h1] at hsub
    refine h x hsub ha (Eq.trans ?_ hs)
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst j
      simp only [mem_support,not_not] at h1
      simp [h1]
    rw [Function.update_of_ne hj]
  exfalso
  have hn : v ≠ 0 := fun e => hv (mem_insert.mpr (Or.inl e))
  apply hv
  apply mem_insert_of_mem
  rcases ha with ha|⟨a,ha⟩|ha
  · have h2 := card_erase_add_one h1
    by_cases hz : (support x).erase i = ∅
    · have h3 := forced hn h1 (notMem_empty i) hz.subset hs
      simp [banned] at h3
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hz
    have h4 : (support x).erase i = {j} := eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun k hk => card_le_one.mp (by omega : ((support x).erase i).card ≤ 1) _ hk _ hj⟩
    exact mem_union_left _ (mem_biUnion.mpr ⟨j,hsub hj,forced hn h1
      (by simp [(mem_erase.mp hj).1.symm]) h4.subset hs⟩)
  · refine mem_union_right _ (mem_biUnion.mpr ⟨a,mem_filter.mpr
      ⟨mem_univ _,Nat.lt_succ_of_le (ha i h1)⟩,forced hn h1 (notMem_erase _ _) ?_ hs⟩)
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,ha j hj⟩⟩
  exact (hi.not_ge (ha i h1)).elim

end Singer

end Forbidden

section Ordering

variable {k r t b m l : ℕ} {A Y : Type}

namespace Singer

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n q : ℕ} {x : Fin n → F} {w : Fin n → E}

variable [Fintype F] [Fintype E]

theorem sparse_order (h : FullPeriod F r α) (he : Fintype.card E = Fintype.card F^r)
    (hr : 0 < r) (ht : t+1 < n) (hfit : n + (t+1)*projectivePoints (Fintype.card F) t ≤
        projectivePoints (Fintype.card F) r) :
    ∃ w : Fin n → E, Good F r t w := by
  let P := univ.filter fun i : Fin n => n-r ≤ i.val
  have aux (T : Finset (Fin n)) (hT : ∀ i ∈ T, i.val < n-r) :
      ∃ w : Fin n → E, Safe F r t (T ∪ P) w := by
    induction T using Finset.induction_on with
    | empty =>
      rw [empty_union]
      refine ⟨fun i => α^(i.val-(n-r)),fun x hx _ hs => ?_⟩
      let f (i : ↥(support x)) : Fin r := ⟨i.val.val-(n-r),by omega⟩
      have hf : Function.Injective f := by
        intro i j eq
        have h1 := (mem_filter.mp (hx i.property)).2
        have h2 := (mem_filter.mp (hx j.property)).2
        have h3 := congrArg Fin.val eq
        dsimp only [f] at h3
        apply Subtype.ext;apply Fin.ext;omega
      exact no_short h f hf 1 one_ne_zero (fun i => ⟨1,one_ne_zero,by simp [f]⟩) hs
    | @insert i T hi ih =>
      obtain ⟨w,hw⟩ := ih (fun j hj => hT j (mem_insert_of_mem hj))
      have hi' := hT i (mem_insert_self _ _)
      let S := T ∪ P
      have hs : S.card < n := by
        have his : i ∉ S := by simp [S,hi,P];omega
        have h1 := card_le_univ (insert i S)
        rw [card_insert_of_notMem his,Fintype.card_fin] at h1
        exact h1
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have h1 : (forbidden F w t S i).card < (univ : Finset E).card := by
        apply (forbidden_count F w ht S i).trans_lt
        rw [card_univ,he,← geometric_points hq r,← geometric_points hq t,Nat.add_sub_cancel_left]
        have h2 := Nat.mul_lt_mul_of_pos_left (show S.card+(t+1)*projectivePoints (Fintype.card F) t <
          projectivePoints (Fintype.card F) r by omega) (show 0 < Fintype.card F-1 by omega)
        nlinarith only [h2]
      obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card h1
      rw [insert_union]
      exact ⟨_,safe_insert hi' hw hv⟩
  obtain ⟨w,hw⟩ := aux (univ.filter fun i => i.val < n-r) (fun i hi => (mem_filter.mp hi).2)
  refine ⟨w,fun x hx hs => hw _ ?_ hx hs⟩
  intro i _
  simp [P];omega

variable {D : ℕ}

/-- Insert D missing positions before successive blocks of t survivors. -/
def index (D t i : ℕ) := i + min D (i/t+1)

theorem index_strict (D t : ℕ) : StrictMono (index D t) := by
  intro i j h
  have h1 := Nat.div_le_div_right h.le (c := t)
  unfold index;omega

theorem index_lt {i : ℕ} (hi : i < n) : index D t i < n+D := by unfold index;omega

theorem index_tail {i : ℕ} (h : D*t ≤ n-r) (ht : 0 < t) (hi : n-r ≤ i) :
    index D t i = i+D := by
  have h1 := (Nat.le_div_iff_mul_le ht).mpr (h.trans hi)
  unfold index;omega

theorem index_close {i j : ℕ} (ht : 0 < t) (hij : j ≤ i+t) : index D t j ≤ index D t i + t+1 := by
  have h1 : j/t < i/t+2 := by
    rw [Nat.div_lt_iff_lt_mul ht,Nat.add_mul]
    have h2 := Nat.div_add_mod i t
    rw [Nat.mul_comm t] at h2
    have := Nat.mod_lt i (by omega : 0 < t)
    omega
  unfold index
  omega

theorem index_arc (h : D*t ≤ n-r) (ht : 0 < t) (hr : t+2 ≤ r) {i j : Fin n}
    (hij : offset n i.val j.val ≤ t) :
    offset (n+D) (index D t i.val) (index D t j.val) ≤ t+1 := by
  unfold offset at *
  split at hij
  · rename_i hi
    rw [ite_eq_left ((index_strict D t).monotone hi)]
    have := index_close (D := D) (t := t) (i := i.val) (j := j.val) ht (by omega)
    omega
  rename_i hi
  rw [ite_eq_right ((index_strict D t) (by omega : j.val < i.val)).not_ge,
    index_tail h ht (by omega : n-r ≤ i.val)]
  have h1 : j.val < t := by omega
  have h2 : j.val/t = 0 := Nat.div_eq_of_lt (by omega)
  unfold index
  omega

end Singer

end Ordering

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
