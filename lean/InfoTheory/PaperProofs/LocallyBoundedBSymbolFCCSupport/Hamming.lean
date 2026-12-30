module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Boundary
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-! Hamming reductions, width comparisons and the extended polynomial evaluation construction. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Hamming

variable {k r t b m l : ℕ} {A Y : Type}

theorem one_starts (k : ℕ) (P : ℕ → Prop) : starts k 1 P = supp k P := by
  ext i
  rw [mem_starts,supp,mem_filter,mem_range]
  constructor
  · rintro ⟨hi,j,hj,hp,hw⟩
    exact ⟨hi,by rwa [show i = j by omega]⟩
  · exact fun h => ⟨h.1,i,h.1,h.2,Or.inl ⟨le_rfl,by omega⟩⟩

theorem hcat (u v : Fin k → A) (p q : Fin r → A) :
    dist 1 (cat u p) (cat v q) = dist 1 u v + dist 1 p q := by
  have h : supp (k+r) (neqAt (cat u p) (cat v q)) =
      supp k (neqAt u v) ∪ (supp r (neqAt p q)).image (k+·) := by
    ext i
    simp only [supp,mem_filter,mem_range,mem_union,mem_image]
    constructor
    · rintro ⟨hi,⟨_,he⟩⟩
      by_cases hik : i < k
      · exact Or.inl ⟨hik,hik,by simpa [cat,hik] using he⟩
      · exact Or.inr ⟨i-k,⟨by omega,by omega,by simpa [cat,hik] using he⟩,by omega⟩
    · rintro (⟨hi,he⟩ | ⟨j,⟨hj,⟨_,he⟩⟩,rfl⟩)
      · exact ⟨by omega,preserve i hi he⟩
      · exact ⟨by omega,by omega,by simpa [cat,show ¬ k+j < k by omega] using he⟩
  have hd : Disjoint (supp k (neqAt u v)) ((supp r (neqAt p q)).image (k+·)) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    have := mem_range.mp (mem_filter.mp hi).1
    omega
  unfold dist
  rw [one_starts,one_starts,one_starts,h,card_union_of_disjoint hd,
    card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)]

theorem hrep (x y : A) (k : ℕ) : dist 1 (fun _ : Fin k => x) (fun _ => y) =
    if x = y then 0 else k := by
  unfold dist
  rw [one_starts]
  by_cases he : x = y
  · simp [supp,neqAt,he]
  · rw [ite_eq_right he]
    refine Eq.trans ?_ (card_range k)
    congr 1
    ext i
    simp [supp,neqAt,he]

theorem htriple [Fintype A] (hq : Fintype.card A = 2) (u v w : Fin k → A) :
    dist 1 u v + dist 1 u w + dist 1 v w ≤ 2*k := by
  let e := Fintype.equivFinOfCardEq hq
  unfold dist
  simp only [one_starts,supp,card_filter,← sum_add_distrib]
  refine le_trans (sum_le_sum (g := fun _ => 2) ?_) (by simp [Nat.mul_comm])
  intro i hi
  have hi' := mem_range.mp hi
  let a : Fin k := ⟨i,hi'⟩
  have h : u a = v a ∨ u a = w a ∨ v a = w a := by
    suffices e (u a) = e (v a) ∨ e (u a) = e (w a) ∨ e (v a) = e (w a) by simpa using this
    omega
  unfold a at h
  rcases h with h|h|h <;> simp [neqAt,hi',h] <;> split_ifs <;> omega

theorem N_binary [Fintype A] (hq : Fintype.card A = 2)
    (ht : 1 ≤ t) (hm : 3 ≤ m) (hm' : m ≤ 4) : N A m 1 (2*t) = 3*t := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m) ≤ Fintype.card (Bool × Bool) by simpa)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card Bool ≤ Fintype.card A by simp [hq])
    let block (a : Bool) (_ : Fin t) := g a
    let c (x : Fin m) := cat (block (e x).1)
      (cat (block (e x).2) (block ((e x).1 ^^ (e x).2)))
    change separated A m 1 (2*t) (3*t)
    rw [show 3*t = t + (t+t) by omega]
    refine ⟨by omega,c,?_⟩
    intro i j hij
    have he := e.injective.ne hij
    unfold c block
    rw [hcat,hcat,hrep,hrep,hrep]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    revert he
    generalize e i = a
    generalize e j = z
    rcases a with ⟨_|_,_|_⟩ <;> rcases z with ⟨_|_,_|_⟩ <;> simp <;> omega
  · obtain ⟨_,c,h⟩ := N_attain (A := A) m (by decide : 1 ≤ 1) (2*t)
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    let a : Fin m := ⟨2,by omega⟩
    have := h i j (by simp [i,j])
    have := h i a (by simp [i,a])
    have := h j a (by simp [j,a])
    have := htriple hq (c i) (c j) (c a)
    omega

def headWord (k : ℕ) {n : ℕ} (h : k ≤ n) (x : Fin n → A) : Fin k → A :=
  fun i => x ⟨i.val,by omega⟩

theorem head_cat (u : Fin k → A) (p : Fin r → A) :
    headWord k (by omega) (cat u p) = u := by
  funext i; simp [headWord,cat]

theorem head_local [Fintype A] {f : (Fin k → A) → Y} {n : ℕ}
    (h : k ≤ n) (hf : Local f 1 t l) : Local (f ∘ headWord k h) 1 t l := by
  intro u
  refine le_trans (card_le_card ?_) (hf (headWord k h u))
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨headWord k h v,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  refine le_trans ?_ (mem_filter.mp hv).2
  unfold dist
  rw [one_starts,one_starts]
  apply card_le_card
  intro i hi
  obtain ⟨hi,⟨hj,hd⟩⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨range_mono h hi,⟨by omega,hd⟩⟩

theorem refl_dist (u : Fin k → A) (b : ℕ) : dist b u u = 0 := by
  simp [dist,starts,neqAt]

theorem hamming_mono [Fintype A] [Nonempty A] {n : ℕ} (h : k ≤ n) (t l : ℕ) :
    X A k 1 t l ≤ X A n 1 t l ∧ R A k 1 t l ≤ R A n 1 t l := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a⟩ := ‹Nonempty A›
  let z (_ : Fin r) := a
  constructor
  · refine X_le fun _ f hf => le_trans ?_ (chi_le_X (head_local h hf))
    obtain ⟨c,hc⟩ := chi_attain (f ∘ headWord k h) 1 t
    refine le_trans (chrom_le (fun u => c (cat u z)) ?_) (Fintype.card_fin _).le
    intro u v he
    apply hc
    · simpa only [Function.comp_apply,head_cat] using he.1
    · simpa [hcat,refl_dist] using he.2
  · refine R_le fun _ f hf => le_trans ?_ (red_le_R (by decide) (head_local h hf))
    obtain ⟨p,hp⟩ := red_attain (by decide : 1 ≤ 1) (f ∘ headWord k h) t
    refine red_le (p := fun u => p (cat u z)) ?_
    intro u v he
    have H := hp (cat u z) (cat v z) (by simpa only [Function.comp_apply,head_cat] using he)
    simpa [hcat,refl_dist] using H

theorem binary_lower [Fintype A] (hq : Fintype.card A = 2) (hk : 2 ≤ k) (hl : 3 ≤ l)
    (t : ℕ) : 3*t ≤ R A k 1 t l := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_trans ?_ (hamming_mono hk t l).2
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  let u := cat (fun _ : Fin 1 => a) (fun _ : Fin 1 => a)
  let v := cat (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
  let w := cat (fun _ : Fin 1 => b) (fun _ : Fin 1 => a)
  have huv : u ≠ v := fun h => hab (by simpa [u,v,cat] using congrFun h ⟨1,by decide⟩)
  have huw : u ≠ w := fun h => hab (by simpa [u,w,cat] using congrFun h ⟨0,by decide⟩)
  have hvw : v ≠ w := fun h => hab (by simpa [v,w,cat] using congrFun h ⟨0,by decide⟩)
  let f (x : Fin (1+1) → A) : Fin 3 := if x = u then 0 else if x = v then 1 else 2
  refine le_trans ?_ (red_le_R (by decide) (local_of_card f 1 t (l := l) (by simpa)))
  obtain ⟨p,hp⟩ := red_attain (by decide : 1 ≤ 1) f t
  have h1 := hp u v (by simp [f,Ne.symm huv])
  have h2 := hp u w (by simp [f,Ne.symm huw,Ne.symm hvw])
  have h3 := hp v w (by simp [f,Ne.symm huv,Ne.symm huw,Ne.symm hvw])
  have h4 := htriple hq (p u) (p v) (p w)
  simp only [hcat] at h1 h2 h3
  have d1 : dist 1 u v = 1 := by simp [u,v,hcat,hrep,hab]
  have d2 : dist 1 u w = 1 := by simp [u,w,hcat,hrep,hab]
  have d3 : dist 1 v w ≤ 2 := dist_le 1 v w
  omega

theorem N_mono [Nontrivial A] (hm : m ≤ l) (hb : 1 ≤ b) (d : ℕ) : N A m b d ≤ N A l b d := by
  obtain ⟨h,c,hc⟩ := N_attain (A := A) l hb d
  exact Nat.sInf_le ⟨h,c ∘ Fin.castLE hm,fun _ _ he => hc _ _ ((Fin.castLE_injective hm).ne he)⟩

theorem binary_exact [Fintype A] (hq : Fintype.card A = 2) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hl : 3 ≤ l) (hl' : l ≤ 4) (h : X A k 1 t l ≤ 4) :
    R A k 1 t l = 3*t ∧ N A l 1 (2*t) = 3*t := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨le_antisymm ?_ (binary_lower hq hk hl t), N_binary hq ht hl hl'⟩
  refine R_le fun _ f hf => (color_bound (by decide) (by omega) t).trans ?_
  exact (N_mono ((chi_le_X hf).trans h) (by decide) _).trans_eq
    (N_binary hq ht (by decide) (by decide))

theorem binary_small [Fintype A] (hq : Fintype.card A = 2) (hk : 2 ≤ k) (ht : k ≤ 2*t)
    (hl : 3 ≤ l) (hl' : l ≤ 4) :
    R A k 1 t l = 3*t ∧ N A l 1 (2*t) = 3*t := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact binary_exact hq hk (by omega) hl hl' (X_le fun _ _ hf => (small_chi hf ht).trans hl')

end Hamming

section Small

variable {k r t b m l : ℕ} {A Y : Type}

theorem dist_mono (hb : b ≤ m) (u v : Fin k → A) : dist b u v ≤ dist m u v := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,j,hj,he,hw⟩ := mem_starts.mp hi
  exact mem_starts.mpr ⟨hi,j,hj,he,by omega⟩

theorem red_mono (hb : 1 ≤ b) (hm : b ≤ m) (t : ℕ) (f : (Fin k → A) → Y) :
    red f m t ≤ red f b t := by
  obtain ⟨p,hp⟩ := red_attain hb f t
  exact red_le (p := p) (fun u v h => (hp u v h).trans (dist_mono hm _ _))

theorem small_mono [Fintype A] (hb : 1 ≤ b) (hm : b ≤ m) (hk : k ≤ 2*t) (l : ℕ) :
    R A k m t l ≤ R A k b t l := by
  refine R_le fun _ f hf => (red_mono hb hm t f).trans (red_le_R hb ?_)
  intro u
  refine le_trans (card_le_card (image_mono f ?_)) (hf u)
  intro v _
  exact mem_filter.mpr ⟨mem_univ _,(dist_le _ u v).trans hk⟩

theorem small_drop [Fintype A] [Nontrivial A] (hb : 1 ≤ b) (hb' : b+1 ≤ k)
    (hk : k ≤ 2*t) (hl : 2 ≤ l) (hq : l ≤ Fintype.card A) :
    R A k b t l = R A k (b+1) t l + 1 := by
  rw [(small_exact hb (by omega) hk hl hq).1,
    (small_exact (by omega) hb' hk hl hq).1]; omega

theorem small_comparison [Fintype A] [Nontrivial A] (hb : 1 ≤ b) (hb' : b ≤ k)
    (hk : k ≤ 2*t) (hl : 2 ≤ l) (hq : l ≤ Fintype.card A) :
    (b = 1 → R A k b t l = N A l b (2*t)) ∧
    (2 ≤ b → R A k b t l < N A l b (2*t)) := by
  obtain ⟨h1,h2⟩ := small_exact hb hb' hk hl hq
  omega

end Small

section MDS

variable {k r t b m l : ℕ} {A Y : Type}

variable {n : ℕ}

theorem ham_card (x y : Fin n → A) :
    dist 1 x y = (univ.filter (fun i => x i ≠ y i)).card := by
  have h : (univ.filter (fun i => x i ≠ y i)).image Fin.val = supp n (neqAt x y) := by
    ext a
    simp only [mem_image,mem_filter,mem_univ,true_and,supp,mem_range]
    constructor
    · rintro ⟨i,h,rfl⟩; exact ⟨i.isLt,i.isLt,h⟩
    · rintro ⟨hi,⟨_,h⟩⟩; exact ⟨⟨a,hi⟩,h,rfl⟩
  unfold dist
  rw [one_starts,← h,card_image_of_injective _ Fin.val_injective]

theorem ham_short (x y : Fin n → A) (hxy : x ≠ y) (hb : 1 ≤ b)
    (hd : dist b x y < n) : dist 1 x y + b - 1 ≤ dist b x y := by
  let D := supp n (neqAt x y)
  obtain ⟨i,hi,he⟩ := distinct_support hxy
  have hD : D.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he⟩⟩
  have hs : D ⊆ range n := filter_subset _ _
  have H := burst_decomposition n b _ (neqAt x y) hb hD hd le_rfl
  obtain ⟨j,hj⟩ := card_pos.mp H.1
  have hJ : j ∈ D := (mem_filter.mp hj).1
  have hg : b ≤ gap n D j := (mem_filter.mp hj).2
  have h1 : ∑ _i ∈ D.erase j, (1:ℕ) ≤ ∑ i ∈ D.erase j, min (gap n D i) b :=
    sum_le_sum (fun i hi => le_min (gap_bounds hs (mem_erase.mp hi).2).1 hb)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_erase_of_mem hJ] at h1
  unfold dist
  rw [one_starts,spacing,← add_sum_erase D _ hJ,min_eq_right hg]
  unfold D at *
  omega

variable [Field A] [Fintype A]

/-- Evaluation at the q field elements and the leading coefficient.
Same extension as the MdsConjecture certificate, with no linear-code infrastructure. -/
def extended (k : ℕ) (p : Polynomial.degreeLT A k) (i : Fin (Fintype.card A+1)) :=
  if h : i.val < Fintype.card A then p.val.eval ((Fintype.equivFin A).symm ⟨i.val,h⟩)
  else p.val.coeff (k-1)

theorem extended_zero (hk : 1 ≤ k) (p : Polynomial.degreeLT A k) (hp : p.val ≠ 0) :
    (univ.filter fun i => extended k p i = 0).card ≤ k-1 := by
  let e := (Fintype.equivFin A).symm
  have h1 : (univ.filter fun i => p.val.eval (e i) = 0).card ≤ p.val.natDegree := by
    rw [← card_image_of_injective _ e.injective]
    apply Polynomial.card_le_degree_of_subset_roots
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_val.mp ha)
    exact (Polynomial.mem_roots hp).mpr (mem_filter.mp hi).2
  have hdeg := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (Polynomial.mem_degreeLT.mp p.property)
  rw [card_filter, Fin.sum_univ_castSucc]
  simp only [extended,Fin.val_castSucc,Fin.isLt,Fin.eta,dite_true,Fin.val_last,lt_self_iff_false,dite_false]
  rw [← card_filter]
  unfold e at h1
  split
  · rename_i hc
    have hne : p.val.natDegree ≠ k-1 := by
      intro he
      apply hp
      rw [← Polynomial.leadingCoeff_eq_zero,Polynomial.leadingCoeff,he,hc]
    omega
  · omega

theorem extended_agreement (hk : 1 ≤ k) (h : n ≤ Fintype.card A+1)
    {p q : Polynomial.degreeLT A k} (hne : p ≠ q) :
    (univ.filter fun i : Fin n => extended k p (Fin.castLE h i) = extended k q (Fin.castLE h i)).card ≤ k-1 := by
  refine le_trans ?_ (extended_zero hk (p-q) (fun e => hne (sub_eq_zero.mp (Subtype.ext e))))
  refine card_le_card_of_injOn (Fin.castLE h) ?_ (Fin.castLE_injective h).injOn
  intro i hi
  have he := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold extended at *
  split_ifs at * <;> simp [sub_eq_zero,he]; exact he

theorem extended_systematic (hk : 1 ≤ k) (h : k ≤ Fintype.card A+1) :
    ∀ u : Fin k → A, ∃ p : Polynomial.degreeLT A k,
      ∀ i, extended k p (Fin.castLE h i) = u i := by
  let e := Polynomial.degreeLTEquiv A k
  let c (x : Fin k → A) (i : Fin k) := extended k (e.symm x) (Fin.castLE h i)
  have hc : Function.Injective c := by
    intro x y he
    by_contra hxy
    have H := extended_agreement hk h (e.symm.injective.ne hxy)
    have h1 : (univ : Finset (Fin k)).filter
        (fun i => extended k (e.symm x) (Fin.castLE h i) = extended k (e.symm y) (Fin.castLE h i)) = univ :=
      filter_true_of_mem (fun i _ => congrFun he i)
    rw [h1,card_univ,Fintype.card_fin] at H
    omega
  intro u
  obtain ⟨x,hx⟩ := (Fintype.bijective_iff_injective_and_card c).mpr ⟨hc,rfl⟩ |>.2 u
  exact ⟨e.symm x,fun i => congrFun hx i⟩

theorem mds_bound (hb : 1 ≤ b) (ht : b ≤ 2*t) (hk : b ≤ k) (hq : k+2*t-b ≤ Fintype.card A)
    (f : (Fin k → A) → Y) : red f b t ≤ 2*t+1-b := by
  let s := 2*t+1-b
  have hn : k+s ≤ Fintype.card A+1 := by unfold s; omega
  have hc : k ≤ Fintype.card A+1 := by omega
  choose p hp using extended_systematic (by omega : 1 ≤ k) hc
  let c (u : Fin k → A) (i : Fin s) := extended k (p u) ⟨k+i.val,by omega⟩
  have he (u : Fin k → A) (i : Fin (k+s)) :
      cat u (c u) i = extended k (p u) (Fin.castLE hn i) := by
    unfold cat; split
    · rename_i hi
      exact (hp u ⟨i.val,hi⟩).symm
    · rename_i hi
      unfold c
      congr 1
      ext; simp; omega
  refine red_le (p := c) ?_
  intro u v hf
  have huv : p u ≠ p v := by
    intro e
    apply hf; apply congrArg f; funext i
    rw [← hp u i,← hp v i,e]
  have hx : cat u (c u) ≠ cat v (c v) := by
    intro e; apply hf; apply congrArg f
    simpa only [head_cat] using congrArg (headWord k (by omega : k ≤ k+s)) e
  by_contra h
  have hs : 2*t < k+s := by unfold s; omega
  have H := ham_short _ _ hx hb (show dist b (cat u (c u)) (cat v (c v)) < k+s by omega)
  have h1 := extended_agreement (by omega : 1 ≤ k) hn huv
  rw [ham_card] at H
  have H' := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k+s))))
    (fun i => extended k (p u) (Fin.castLE hn i) = extended k (p v) (Fin.castLE hn i))
  rw [card_univ,Fintype.card_fin] at H'
  simp only [he,ne_eq] at H
  unfold s at *
  omega

theorem mds_exact (hb : 1 ≤ b) (ht : b ≤ 2*t) (hk : b ≤ k) (hq : k+2*t-b ≤ Fintype.card A)
    (hl : 2 ≤ l) : R A k b t l = 2*t+1-b :=
  le_antisymm (R_le fun _ f _ => mds_bound hb ht hk hq f) (universal_lower hb hk hl t)

theorem mds_drop (hb : 1 ≤ b) (ht : b < 2*t) (hk : b+1 ≤ k) (hq : k+2*t-b ≤ Fintype.card A)
    (hl : 2 ≤ l) : R A k b t l = R A k (b+1) t l + 1 := by
  rw [mds_exact hb ht.le (by omega) hq hl,mds_exact (by omega) ht hk (by omega) hl]; omega

end MDS

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
