module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Windows
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Cyclic spacings, bursts, concatenation, and chromatic converses. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Spacing

variable {k r t b m l : ℕ} {A Y : Type}

variable {n i j p : ℕ} {D S : Finset ℕ}

def supp (n : ℕ) (D : ℕ → Prop) := (range n).filter D

/-- Forward displacement, with a full turn on the diagonal. -/
def step (n i j : ℕ) := if i < j then j-i else n-i+j

/-- Forward displacement, with zero displacement on the diagonal. -/
def offset (n i j : ℕ) := if i ≤ j then j-i else n-i+j

def gap (n : ℕ) (D : Finset ℕ) (j : ℕ) :=
  let T := D.image (fun i => step n i j)
  if h : T.Nonempty then T.min' h else n

theorem gap_le (n j : ℕ) (hi : i ∈ D) : gap n D j ≤ step n i j := by
  unfold gap
  dsimp only
  split
  · exact min'_le _ _ (mem_image_of_mem _ hi)
  · rename_i h
    exact (h (image_nonempty.mpr ⟨i,hi⟩)).elim

theorem gap_eq (n j : ℕ) (h : D.Nonempty) : ∃ i ∈ D, step n i j = gap n D j := by
  unfold gap
  dsimp only
  split
  · exact mem_image.mp (min'_mem _ _)
  · rename_i hn; exact (hn (image_nonempty.mpr h)).elim

theorem step_bounds (hi : i < n) (hj : j < n) : 1 ≤ step n i j ∧ step n i j ≤ n := by
  unfold step; split <;> omega

theorem gap_bounds (hD : D ⊆ range n) (hj : j ∈ D) : 1 ≤ gap n D j ∧ gap n D j ≤ n := by
  obtain ⟨i,hi,e⟩ := gap_eq n j ⟨_,hj⟩
  rw [← e]
  exact step_bounds (mem_range.mp (hD hi)) (mem_range.mp (hD hj))

/-- Distances measured from i parametrize the circle without repetition. -/
theorem offset_lt_iff (hi : i < n) (_hj : j < n) :
    offset n i j < b ↔ (i ≤ j ∧ j < i+b) ∨ n+j < i+b := by
  unfold offset; split <;> omega

theorem offset_order (hi : i < n) (hj : j < n) (hp : p < n) (hne : p ≠ j)
    (h : offset n i p ≤ offset n i j) : step n p j ≤ offset n i j := by
  unfold offset at h ⊢
  unfold step
  split_ifs at * <;> omega

theorem offset_card (hj : j < n) (hl : l ≤ n) :
    ((range n).filter fun i => offset n i j < l).card = l := by
  have e : ((range n).filter fun i => offset n i j < l).image (fun i => offset n i j) = range l := by
    ext a
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro h
      by_cases h' : a ≤ j
      · refine ⟨j-a,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩ <;>
          unfold offset <;> split <;> omega
      · refine ⟨n+j-a,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩ <;>
          unfold offset <;> split <;> omega
  refine Eq.trans ?_ (card_range l)
  rw [← e,card_image_of_injOn]
  intro a ha c hc he
  have ha' := mem_range.mp (mem_filter.mp ha).1
  have hc' := mem_range.mp (mem_filter.mp hc).1
  change offset n a j = offset n c j at he
  unfold offset at he
  split_ifs at he <;> omega

def basin (n b : ℕ) (D : Finset ℕ) (j : ℕ) :=
  (range n).filter fun i => offset n i j < min (gap n D j) b

theorem basin_disjoint (hD : D ⊆ range n) (b : ℕ) :
    (D : Set ℕ).PairwiseDisjoint (basin n b D) := by
  intro j hj p hp hne
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  have hi' := (mem_filter.mp hi').2
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp (hD hj)
  have h₃ := mem_range.mp (hD hp)
  rcases le_total (offset n i j) (offset n i p) with h | h
  · exact (not_lt_of_ge ((gap_le n p hj).trans (offset_order h₁ h₃ h₂ hne h)))
      (lt_min_iff.mp hi').1
  · exact (not_lt_of_ge ((gap_le n j hp).trans (offset_order h₁ h₂ h₃ hne.symm h)))
      (lt_min_iff.mp hd).1

theorem basin_union (n b : ℕ) (P : ℕ → Prop) :
    starts n b P = (supp n P).biUnion (basin n b (supp n P)) := by
  ext i
  rw [mem_starts,mem_biUnion]
  constructor
  · rintro ⟨hi,j,hj,hp,hw⟩
    have hj' : j ∈ supp n P := mem_filter.mpr ⟨mem_range.mpr hj,hp⟩
    obtain ⟨p,hp,hmin⟩ := exists_min_image (supp n P) (offset n i) ⟨j,hj'⟩
    refine ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr hi,lt_min ?_
      ((hmin j hj').trans_lt ((offset_lt_iff hi hj).mpr hw))⟩⟩
    obtain ⟨a,ha,hg⟩ := gap_eq n p ⟨_,hp⟩
    have h1 := mem_range.mp (mem_filter.mp hp).1
    have h2 := mem_range.mp (mem_filter.mp ha).1
    have h3 := hmin a ha
    rw [← hg]
    unfold offset at h3 ⊢
    unfold step
    split_ifs at * <;> omega
  · rintro ⟨j,hj,hi⟩
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    exact ⟨mem_range.mp hi,j,mem_range.mp hj,hp,(offset_lt_iff (mem_range.mp hi)
      (mem_range.mp hj)).mp (lt_min_iff.mp hd).2⟩

theorem spacing (n b : ℕ) (P : ℕ → Prop) :
    (starts n b P).card = ∑ j ∈ supp n P, min (gap n (supp n P) j) b := by
  have hs : supp n P ⊆ range n := filter_subset _ _
  rw [basin_union, card_biUnion (basin_disjoint hs b)]
  exact sum_congr rfl fun j hj => offset_card (mem_range.mp (hs hj))
    ((min_le_left _ _).trans (gap_bounds hs hj).2)

end Spacing

section Bursts

variable {k r t b m l : ℕ} {A Y : Type}

variable {n i j p ρ : ℕ} {D S : Finset ℕ}

theorem gap_sum (hD : D ⊆ range n) (hd : D.Nonempty) : ∑ j ∈ D, gap n D j = n := by
  have h1 : supp n (· ∈ D) = D := by
    ext; simp [supp, and_iff_right_of_imp (fun h => mem_range.mp (hD h))]
  have h2 : starts n n (· ∈ D) = range n := by
    obtain ⟨j,hj⟩ := hd
    have hj' := mem_range.mp (hD hj)
    ext i
    rw [mem_starts, mem_range]
    exact ⟨fun h => h.1,fun hi => ⟨hi,j,hj',hj,by omega⟩⟩
  have h := spacing n n (· ∈ D)
  rw [h1,h2,card_range] at h
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun j hj => (min_eq_left (gap_bounds hD hj).2).symm

theorem gap_mono (h : S ⊆ D) (hj : j ∈ S) : gap n D j ≤ gap n S j := by
  obtain ⟨p,hp,e⟩ := gap_eq n j ⟨_,hj⟩
  exact (gap_le n j (h hp)).trans_eq e

/-- Cut just before each j in S. In backward coordinates from j the
preceding burst occupies [gap D j, gap S j], both endpoints included. -/
def piece (n : ℕ) (D S : Finset ℕ) (j : ℕ) :=
  (range n).filter fun i => step n i j ∈ Icc (gap n D j) (gap n S j)

theorem piece_card (hD : D ⊆ range n) (h : S ⊆ D) (hj : j ∈ S) :
    (piece n D S j).card = gap n S j + 1 - gap n D j := by
  have hj' := mem_range.mp (hD (h hj))
  have hg := (gap_bounds hD (h hj)).1
  have hG := (gap_bounds (h.trans hD) hj).2
  have e : (piece n D S j).image (fun i => step n i j) = Icc (gap n D j) (gap n S j) := by
    ext a
    rw [mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact (mem_filter.mp hi).2
    · intro ha
      obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
      have : ∃ i < n, step n i j = a := by
        by_cases h' : a ≤ j
        · refine ⟨j-a,by omega,?_⟩
          unfold step; split <;> omega
        · refine ⟨n+j-a,by omega,?_⟩
          unfold step; split <;> omega
      obtain ⟨i,hi,rfl⟩ := this
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,ha⟩,rfl⟩
  refine Eq.trans ?_ (Nat.card_Icc _ _)
  rw [← e,card_image_of_injOn]
  intro a ha c hc he
  have ha' := mem_range.mp (mem_filter.mp ha).1
  have hc' := mem_range.mp (mem_filter.mp hc).1
  change step n a j = step n c j at he
  unfold step at he
  split_ifs at he <;> omega

theorem pieces_disjoint (hs : S ⊆ range n) (D : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (piece n D S) := by
  intro j hj p hp hne
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  have h2 := (mem_Icc.mp (mem_filter.mp hi').2).2.trans (gap_le n p hj)
  have h3 := (mem_Icc.mp h1).2.trans (gap_le n j hp)
  have ha := mem_range.mp hi
  have hb := mem_range.mp (hs hj)
  have hc := mem_range.mp (hs hp)
  unfold step at h2 h3
  split_ifs at h2 h3 <;> omega

theorem pieces_cover (hD : D ⊆ range n) (h : S ⊆ D) (hs : S.Nonempty) :
    D ⊆ S.biUnion (piece n D S) := by
  intro i hi
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (step n i) hs
  refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hD hi,mem_Icc.mpr ⟨gap_le n j hi,?_⟩⟩⟩
  obtain ⟨p,hp,e⟩ := gap_eq n j hs
  have h1 := hmin p hp
  have h2 := mem_range.mp (hD hi)
  have h3 := mem_range.mp (hD (h hj))
  have h4 := mem_range.mp (hD (h hp))
  rw [← e]
  unfold step at h1 ⊢
  split_ifs at h1 ⊢ <;> omega

def cuts (n b : ℕ) (D : Finset ℕ) := D.filter fun j => b ≤ gap n D j

theorem cuts_weight (n b : ℕ) (P : ℕ → Prop) :
    let D := supp n P
    let S := cuts n b D
    (starts n b P).card + ∑ j ∈ S, gap n D j = S.card*b + ∑ j ∈ D, gap n D j := by
  intro D S
  rw [spacing]
  change (∑ j ∈ D, min (gap n D j) b) + _ = _
  have e : S.card*b = ∑ _j ∈ S, b := by simp
  rw [e]
  unfold S cuts
  rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  split <;> omega

theorem burst_decomposition (n b ρ : ℕ) (P : ℕ → Prop) (hb : 1 ≤ b)
    (hd : (supp n P).Nonempty) (hr : ρ < n) (hw : (starts n b P).card ≤ ρ) :
    let D := supp n P
    let S := cuts n b D
    1 ≤ S.card ∧ S.card ≤ ρ/b ∧
    (S : Set ℕ).PairwiseDisjoint (piece n D S) ∧ D ⊆ S.biUnion (piece n D S) ∧
    (∀ j ∈ S, 1 ≤ (piece n D S j).card ∧ b ≤ gap n D j ∧
       (∃ a ∈ D, step n a j = gap n D j ∧ a ∈ piece n D S j) ∧
       (∃ a ∈ S, step n a j = gap n S j ∧ a ∈ piece n D S j)) ∧
    S.card*b + ∑ j ∈ S, ((piece n D S j).card-1) = (starts n b P).card := by
  intro D S
  have hD : D ⊆ range n := filter_subset _ _
  have h : S ⊆ D := filter_subset _ _
  have H : (starts n b P).card + ∑ j ∈ S, gap n D j = S.card*b + ∑ j ∈ D, gap n D j :=
    cuts_weight n b P
  rw [gap_sum hD hd] at H
  have hs : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at H
    simp at H
    omega
  have hG := gap_sum (h.trans hD) hs
  have he : (∑ j ∈ S, ((piece n D S j).card-1)) + ∑ j ∈ S, gap n D j = n := by
    refine Eq.trans ?_ hG
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [piece_card hD h hj]
    have := gap_mono (n := n) h hj
    omega
  refine ⟨card_pos.mpr hs,(Nat.le_div_iff_mul_le hb).mpr (by omega),
    pieces_disjoint (h.trans hD) D,pieces_cover hD h hs,?_,by omega⟩
  intro j hj
  have hm := gap_mono (n := n) h hj
  obtain ⟨a,ha,ea⟩ := gap_eq n j hd
  obtain ⟨c,hc,ec⟩ := gap_eq n j hs
  refine ⟨?_,(mem_filter.mp hj).2,⟨a,ha,ea,mem_filter.mpr ⟨hD ha,?_⟩⟩,
    ⟨c,hc,ec,mem_filter.mpr ⟨hD (h hc),?_⟩⟩⟩
  · rw [piece_card hD h hj]; omega
  · exact mem_Icc.mpr (by unfold D at *; omega)
  · exact mem_Icc.mpr (by unfold D at *; omega)

end Bursts

section Concat

variable {k r t b m l : ℕ} {A Y : Type}

variable {n : ℕ} {P Q E : ℕ → Prop}

theorem support_lower (hk : b ≤ k) (hd : ∃ j < k, P j) :
    b ≤ (starts k b P).card := by
  obtain ⟨j,hj,hp⟩ := hd
  let D := supp k P
  have hD : D ⊆ range k := filter_subset _ _
  have hj' : j ∈ D := mem_filter.mpr ⟨mem_range.mpr hj,hp⟩
  rw [spacing]
  by_cases h : ∃ j ∈ D, b ≤ gap k D j
  · obtain ⟨i,hi,hg⟩ := h
    refine le_trans ?_ (single_le_sum (f := fun a => min (gap k D a) b)
      (fun _ _ => Nat.zero_le _) hi)
    omega
  · refine hk.trans_eq ?_
    refine Eq.trans (gap_sum hD ⟨_,hj'⟩).symm ?_
    exact sum_congr rfl fun i hi => (min_eq_left (le_of_not_ge fun he => h ⟨i,hi,he⟩)).symm

theorem distinct_support {u v : Fin k → A} (h : u ≠ v) : ∃ j < k, neqAt u v j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact ⟨i.val,i.isLt,i.isLt,hi⟩

theorem dist_lower (hk : b ≤ k) {u v : Fin k → A} (h : u ≠ v) :
    b ≤ dist b u v := support_lower hk (distinct_support h)

def place (Q : ℕ → Prop) (k r i : ℕ) :=
  if ∃ j, i ≤ j ∧ j < r ∧ Q j then k+i else k+i-r

theorem place_mem (hk : b ≤ k) (h : ∀ j < r, Q j → E (k+j)) {i : ℕ} (hi : i ∈ starts r b Q) :
    place Q k r i ∈ starts (k+r) b E ∧ k-b < place Q k r i := by
  obtain ⟨hi,j,hj,hq,hw⟩ := mem_starts.mp hi
  rw [mem_starts]
  unfold place
  split
  · rename_i hex
    refine ⟨⟨by omega,?_⟩,by omega⟩
    rcases hw with hw|hw
    · exact ⟨k+j,by omega,h j hj hq,Or.inl (by omega)⟩
    · obtain ⟨a,ha,hr,hh⟩ := hex
      exact ⟨k+a,by omega,h a hr hh,Or.inl (by omega)⟩
  · rename_i hn
    have : ¬ i ≤ j := fun he => hn ⟨j,he,hj,hq⟩
    exact ⟨⟨by omega,k+j,by omega,h j hj hq,Or.inl (by omega)⟩,by omega⟩

theorem concat_lower (hb : 1 ≤ b) (hk : b ≤ k) (h : ∀ j < k, P j → E j)
    (g : ∀ j < r, Q j → E (k+j)) :
    (starts k b P).card + (starts r b Q).card ≤ (starts (k+r) b E).card + (b-1) := by
  let X := (starts k b P).filter fun i => i ≤ k-b
  let Y := (starts r b Q).image (place Q k r)
  have hs : starts k b P ⊆ X ∪ Ico (k-b+1) k := by
    intro i hi
    have := (mem_starts.mp hi).1
    rw [mem_union,mem_filter,mem_Ico]
    by_cases h : i ≤ k-b
    · exact Or.inl ⟨hi,h⟩
    · exact Or.inr (by omega)
  have hx := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hx
  have hy : Y.card = (starts r b Q).card := by
    apply card_image_of_injOn
    intro i hi j hj he
    have h1 := (mem_starts.mp hi).1
    have h2 := (mem_starts.mp hj).1
    have h3 := (place_mem hk g hi).2
    have h4 := (place_mem hk g hj).2
    unfold place at he h3 h4
    split_ifs at he h3 h4 <;> omega
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,hj0,rfl⟩ := mem_image.mp hj
    exact (not_lt_of_ge (mem_filter.mp hi).2) (place_mem hk g hj0).2
  have hs' : X ∪ Y ⊆ starts (k+r) b E := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨_,j,hj,hp,hw⟩ := mem_starts.mp hi
      exact mem_starts.mpr ⟨by omega,j,by omega,h j hj hp,Or.inl (by omega)⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (place_mem hk g hj).1
  have H := card_le_card hs'
  rw [card_union_of_disjoint hd] at H
  omega

theorem concat_dist (hb : 1 ≤ b) (hk : b ≤ k) {u v : Fin k → A} (h : u ≠ v)
    (p q : Fin r → A) :
    dist b u v + dist b p q - (b-1) ≤ dist b (cat u p) (cat v q) ∧
    dist b p q + 1 ≤ dist b u v + dist b p q - (b-1) := by
  refine ⟨Nat.sub_le_iff_le_add.mpr (concat_lower hb hk preserve ?_),?_⟩
  · rintro j hj ⟨_,hd⟩
    exact ⟨by omega,by simpa [cat,show ¬ k+j < k by omega] using hd⟩
  · have := dist_lower hk h
    omega

theorem color_bound [Fintype A] [Nontrivial A] {f : (Fin k → A) → Y}
    (hb : 1 ≤ b) (hk : b ≤ k) (t : ℕ) : red f b t ≤ N A (chi f b t) b (2*t) := by
  obtain ⟨c,hc⟩ := chi_attain f b t
  obtain ⟨_,p,hp⟩ := N_attain (A := A) (chi f b t) hb (2*t)
  refine red_le (p := p ∘ c) ?_
  intro u v hf
  by_cases hd : dist b u v ≤ 2*t
  · have h := concat_dist hb hk (show u ≠ v from fun e => hf (congrArg f e)) (p (c u)) (p (c v))
    exact (Nat.succ_le_succ (hp _ _ (hc u v hf hd))).trans (h.2.trans h.1)
  · exact (Nat.lt_of_not_ge hd).trans_le (seam_lower preserve)

end Concat

section Boundary

variable {k r t b m l : ℕ} {A Y : Type}

variable {n i j : ℕ} {D : Finset ℕ}

def wrap (n : ℕ) (D : Finset ℕ) :=
  if h : D.Nonempty then gap n D (D.min' h) else n

theorem wrap_eq (hs : D ⊆ range n) (hd : D.Nonempty) :
    wrap n D = n-D.max' hd + D.min' hd := by
  rw [wrap,dite_eq_left hd]
  have hM := mem_range.mp (hs (max'_mem _ hd))
  have hm := min'_le D _ (max'_mem _ hd)
  have h1 := gap_le n (D.min' hd) (max'_mem _ hd)
  obtain ⟨j,hj,h2⟩ := gap_eq n (D.min' hd) hd
  have hj1 := min'_le D _ hj
  have hj2 := le_max' D _ hj
  unfold step at h1 h2
  split_ifs at h1 h2 <;> omega

theorem gap_internal (hs : D ⊆ range n) (hd : D.Nonempty) (hj : j ∈ D)
    (hne : j ≠ D.min' hd) (r : ℕ) : gap (n+r) D j = gap n D j := by
  have hm := min'_le D _ hj
  have hl := gap_le n j (min'_mem _ hd)
  obtain ⟨p,hp,h₁⟩ := gap_eq n j hd
  obtain ⟨q,hq,h₂⟩ := gap_eq (n+r) j hd
  have hp' := mem_range.mp (hs hp)
  have h1 := gap_le (n+r) j hp
  have h2 := gap_le n j hq
  unfold step at hl h₁ h₂ h1 h2
  split_ifs at hl h₁ h₂ h1 h2 <;> omega

theorem seam_shift {P E : ℕ → Prop} (hd : (supp k P).Nonempty)
    (he : supp (k+r) E = supp k P) (b : ℕ) :
    let g := wrap k (supp k P)
    (starts (k+r) b E).card = (starts k b P).card + min (g+r) b - min g b ∧
    (starts k b P).card ≤ (starts (k+r) b E).card ∧
    (b ≤ g → (starts (k+r) b E).card = (starts k b P).card) := by
  let D := supp k P
  have hs : D ⊆ range k := filter_subset _ _
  have hs' : D ⊆ range (k+r) := hs.trans (range_mono (by omega))
  have hg : gap (k+r) D (D.min' hd) = wrap k D + r := by
    have H := wrap_eq hs' hd
    rw [wrap,dite_eq_left hd] at H
    rw [H,wrap_eq hs hd]
    have := mem_range.mp (hs (max'_mem _ hd))
    unfold D at *; omega
  have h1 : gap k D (D.min' hd) = wrap k D := by rw [wrap,dite_eq_left hd]
  have h2 : ∑ j ∈ D.erase (D.min' hd), min (gap (k+r) D j) b =
      ∑ j ∈ D.erase (D.min' hd), min (gap k D j) b := by
    refine sum_congr rfl fun j hj => ?_
    rw [gap_internal hs hd (mem_erase.mp hj).2 (mem_erase.mp hj).1]
  dsimp only
  rw [spacing, spacing, he,← add_sum_erase _ (fun j => min (gap (k+r) D j) b) (min'_mem _ hd),
    ← add_sum_erase _ (fun j => min (gap k D j) b) (min'_mem _ hd),hg,h1,h2]
  unfold D at *
  omega

theorem same_suffix {u v : Fin k → A} (p : Fin r → A) :
    supp (k+r) (neqAt (cat u p) (cat v p)) = supp k (neqAt u v) := by
  ext j
  simp only [supp,mem_filter,mem_range]
  constructor
  · rintro ⟨_,⟨hj,hd⟩⟩
    by_cases h : j < k
    · exact ⟨h,⟨h,by simpa [cat,h] using hd⟩⟩
    · simp [cat,h] at hd
  · exact fun h => ⟨by omega,preserve _ h.1 h.2⟩

def interior (f : (Fin k → A) → Y) (b t : ℕ) (u v : Fin k → A) :=
  conflict f b (2*t) u v ∧ b ≤ wrap k (supp k (neqAt u v))

theorem seam_dist {u v : Fin k → A} (huv : u ≠ v) (p : Fin r → A) (hb : 1 ≤ b) :
    dist b (cat u p) (cat v p) ≤ dist b u v + (b-1) ∧
    (b ≤ wrap k (supp k (neqAt u v)) → dist b (cat u p) (cat v p) = dist b u v) := by
  obtain ⟨j,hj,h⟩ := distinct_support huv
  have hs : (supp k (neqAt u v)).Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,h⟩⟩
  have hg : 1 ≤ wrap k (supp k (neqAt u v)) := by
    rw [wrap,dite_eq_left hs]
    exact (gap_bounds (filter_subset _ _) (min'_mem _ hs)).1
  have H := seam_shift hs (same_suffix p) b
  refine ⟨?_,H.2.2⟩
  unfold dist
  rw [H.1]; omega

theorem converse [Fintype A] (f : (Fin k → A) → Y) (hb : 1 ≤ b) (hk : b ≤ k) (ht : b ≤ 2*t) :
    chi f b t ≤ Fintype.card A ^ (red f b t + b - 1) ∧
    max (chrom (conflict f b (2*t+1-b))) (chrom (interior f b t)) ≤
      Fintype.card A ^ red f b t := by
  obtain ⟨p,hp⟩ := red_attain hb f t
  refine ⟨repaired_chi f hb hk _,?_⟩
  rw [← Fintype.card_fin (red f b t),← Fintype.card_fun]
  refine max_le (chrom_le p ?_) (chrom_le p ?_)
  · rintro u v ⟨hf,hd⟩ e
    have H := hp u v hf
    rw [e] at H
    have := (seam_dist (show u ≠ v from fun h => hf (congrArg f h)) (p v) hb).1
    omega
  · rintro u v ⟨⟨hf,hd⟩,hg⟩ e
    have H := hp u v hf
    rw [e,(seam_dist (show u ≠ v from fun h => hf (congrArg f h)) (p v) hb).2 hg] at H
    omega

end Boundary

section Sharp

variable {k r t b m l : ℕ} {A Y : Type}

theorem chi_card [Fintype A] (f : (Fin k → A) → Y) (b t : ℕ) :
    chi f b t ≤ Fintype.card A ^ k := by
  simpa [chi,Fintype.card_fun] using chrom_le (R := conflict f b (2*t))
    id (fun _ _ he e => he.1 (congrArg f e))

theorem chrom_clique {V C : Type} [Fintype V] [Fintype C] {R : V → V → Prop}
    (hr : ∀ v, ¬ R v v) (u : C → V) (h : ∀ x y, x ≠ y → R (u x) (u y)) :
    Fintype.card C ≤ chrom R := by
  obtain ⟨c,hc⟩ := chrom_attain hr
  have hinj : Function.Injective (c ∘ u) := fun {x y} e =>
    by_contra fun hxy => hc _ _ (h x y hxy) e
  simpa using Fintype.card_le_of_injective _ hinj

theorem id_full_chi [Fintype A] (hk : k ≤ 2*t) (b : ℕ) :
    chi (id : (Fin k → A) → _) b t = Fintype.card A ^ k := by
  refine le_antisymm (chi_card ..) ?_
  have h := chrom_clique (R := conflict (id : (Fin k → A) → _) b (2*t))
    (fun _ h => h.1 rfl) id (fun x y e => ⟨e,(dist_le b x y).trans hk⟩)
  simpa [chi,Fintype.card_fun] using h

theorem missing_unique {i j a : ℕ} {u v : Fin (k+1) → A}
    (hi : i < k+1) (hn : i ∉ starts (k+1) k (neqAt u v))
    (hj : neqAt u v j) (ha : neqAt u v a) : j = a := by
  have H : ∀ x, neqAt u v x → ¬ ((i ≤ x ∧ x < i+k) ∨ k+1+x < i+k) :=
    fun _ h hw => hn (mem_starts.mpr ⟨hi,_,h.choose,h,hw⟩)
  have := H _ hj
  have := H _ ha
  have := hj.choose
  have := ha.choose
  omega

theorem sum_check_code [AddCommGroup A] (t : ℕ) :
    Code (id : (Fin (2*t) → A) → _) (2*t) t (fun u (_ : Fin 1) => ∑ j, u j) := by
  intro u v hf
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show u ≠ v from hf)
  refine le_trans (card_range (2*t+1)).symm.le (card_le_card ?_)
  intro i hi
  by_contra hn
  have hu {a : ℕ} := missing_unique (a := a) (mem_range.mp hi) hn (preserve j.val j.isLt ⟨j.isLt,hj⟩)
  have hs : ∑ x, u x = ∑ x, v x := by
    by_contra he
    have h := hu (a := 2*t) ⟨by omega,by simpa [cat] using he⟩
    omega
  have h' : ∑ x ∈ univ.erase j, u x = ∑ x ∈ univ.erase j, v x := by
    refine sum_congr rfl fun x hx => ?_
    by_contra he
    exact (mem_erase.mp hx).1 (Fin.ext (hu (preserve x.val x.isLt ⟨x.isLt,he⟩)).symm)
  rw [← add_sum_erase _ u (mem_univ j),← add_sum_erase _ v (mem_univ j),h'] at hs
  exact hj (add_right_cancel hs)

theorem sharp_offset [Fintype A] [AddCommGroup A] [Nontrivial A] (ht : 1 ≤ t) :
    let f := (id : (Fin (2*t) → A) → (Fin (2*t) → A))
    red f (2*t) t = 1 ∧ chi f (2*t) t = Fintype.card A ^ (red f (2*t) t + 2*t-1) ∧
      Fintype.card A ^ red f (2*t) t < chi f (2*t) t := by
  intro f
  have he : red f (2*t) t = 1 := by
    refine le_antisymm (red_le (sum_check_code t)) ?_
    obtain ⟨p,hp⟩ := red_attain (by omega : 1 ≤ 2*t) f t
    obtain ⟨x,y,hxy⟩ := exists_pair_ne A
    have hf : f (fun _ => x) ≠ f (fun _ => y) := fun h => hxy (congrFun h ⟨0,by omega⟩)
    have H := (hp _ _ hf).trans (dist_le ..)
    omega
  rw [he,id_full_chi le_rfl,show 1+2*t-1 = 2*t by omega]
  exact ⟨rfl,rfl,Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)⟩

theorem X_clique [Fintype A] {C : Type} [Fintype C] (u : C → Fin k → A)
    (hi : Function.Injective u) (hd : ∀ x y, dist b (u x) (u y) ≤ 2*t) :
    min l (Fintype.card C) ≤ X A k b t l := by
  let m := min l (Fintype.card C)
  by_cases hm : m = 0
  · exact hm.le.trans (Nat.zero_le _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card C by simp [m])
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  let f := Function.invFun (u ∘ e)
  have hf := Function.leftInverse_invFun (hi.comp e.injective)
  refine le_trans ?_ (chi_le_X (local_of_card f b t (l := l) (by simp [m])))
  have h := chrom_clique (R := conflict f b (2*t)) (fun _ h => h.1 rfl) (u ∘ e)
    (fun x y hxy => ⟨fun e => hxy ((hf x).symm.trans (e.trans (hf y))),hd _ _⟩)
  simpa [chi,m] using h

theorem small_X [Fintype A] [Nonempty A] (hk : k ≤ 2*t) (b : ℕ) :
    X A k b t l = min l (Fintype.card A ^ k) := by
  refine le_antisymm (X_le fun _ f h => le_min (small_chi h hk) (chi_card f b t)) ?_
  simpa [Fintype.card_fun] using X_clique (b := b) (id : (Fin k → A) → _)
    Function.injective_id (fun x y => (dist_le b x y).trans hk)

theorem X_lower [Fintype A] [Nonempty A] (hk : 2*t < k) (hb : 1 ≤ b) (ht : b ≤ 2*t) (l : ℕ) :
    min l (Fintype.card A ^ (2*t+1-b)) ≤ X A k b t l := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let s := 2*t+1-b
  let u (x : Fin s → A) (i : Fin k) := if h : i.val < s then x ⟨i.val,h⟩ else a
  have hi : Function.Injective u := by
    intro x y he
    funext i
    have hi := i.isLt
    have h := congrFun he ⟨i.val,by unfold s at hi; omega⟩
    simpa [u,hi] using h
  rw [← Fintype.card_fin (2*t+1-b),← Fintype.card_fun]
  refine X_clique u hi ?_
  intro x y
  have h : starts k b (neqAt (u x) (u y)) ⊆ range s ∪ Ico (k+1-b) k := by
    intro i hi
    obtain ⟨hi,j,hj,⟨_,hd⟩,hw⟩ := mem_starts.mp hi
    have hj' : j < s := by
      by_contra hn
      simp [u,hn] at hd
    rw [mem_union,mem_range,mem_Ico]
    omega
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [card_range,Nat.card_Ico]
  unfold s; omega

end Sharp

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
