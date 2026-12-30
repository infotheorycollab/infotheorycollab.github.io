module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Growth
public import Mathlib.Data.Nat.Dist

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

variable {k r t b m l : ℕ} {A Y : Type}



variable {d L : ℕ}
abbrev Grid (d L : ℕ) := Fin d → Fin (L+1)
abbrev Slots (d L : ℕ) := Fin d × Fin L

def taxicab (x y : Grid d L) := ∑ j, Nat.dist (x j).val (y j).val

def dilate (t : ℕ) (x : Grid d L) : Grid d (t*L) :=
  fun j => ⟨t*(x j).val,Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (x j).isLt))⟩

theorem dilate_dist (t : ℕ) (x y : Grid d L) :
    taxicab (dilate t x) (dilate t y) = t*taxicab x y := by
  simp [taxicab,dilate,Nat.dist_mul_left,mul_sum]

def initial (x : Grid d L) : Finset (Slots d L) :=
  univ.filter fun p => p.2.val < (x p.1).val

theorem strip_card (n : Fin (L+1)) :
    (univ.filter fun i : Fin L => i.val < n.val).card = n.val := by
  have he : (univ.filter fun i : Fin L => i.val < n.val).image Fin.val = range n.val := by
    ext i; rw [mem_image,mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩; exact (mem_filter.mp ha).2
    · intro h; exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,he,card_range]

theorem diff_nested {I : Type} {S T : Finset I} (h : S ⊆ T) :
    (diffSet S T).card = T.card-S.card ∧ (diffSet T S).card = T.card-S.card := by
  unfold diffSet
  rw [sdiff_eq_empty_iff_subset.mpr h,empty_union,union_empty,card_sdiff_of_subset h]
  exact ⟨rfl,rfl⟩

theorem strip_difference (x y : Fin (L+1)) :
    (diffSet (univ.filter fun i : Fin L => i.val < x.val)
      (univ.filter fun i : Fin L => i.val < y.val)).card = Nat.dist x.val y.val := by
  rcases le_total x.val y.val with h|h
  · have hs : (univ.filter fun i : Fin L => i.val < x.val) ⊆
        (univ.filter fun i => i.val < y.val) :=
      fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le h⟩
    rw [(diff_nested hs).1,strip_card,
      strip_card,Nat.dist_eq_sub_of_le h]
  · have hs : (univ.filter fun i : Fin L => i.val < y.val) ⊆
        (univ.filter fun i => i.val < x.val) :=
      fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le h⟩
    rw [(diff_nested hs).2,strip_card,
      strip_card,Nat.dist_eq_sub_of_le_right h]

theorem initial_difference (x y : Grid d L) :
    (diffSet (initial x) (initial y)).card = taxicab x y := by
  have eq (T : Finset (Slots d L)) : T = univ.filter (· ∈ T) := by ext; simp
  rw [eq (diffSet _ _)]
  rw [card_filter,Fintype.sum_prod_type,taxicab]
  refine sum_congr rfl fun j _ => ?_
  rw [← strip_difference,← card_filter]
  congr 1
  ext i
  simp [mem_diffSet,initial]

def zoneWeight {I : Type} (b t : ℕ) (e : I → ℕ) (x y : Fin k → A) (p : I) :=
  (zone t e p ∩ starts k b (neqAt x y)).card

theorem zone_bound {I : Type} (b t : ℕ) (e : I → ℕ) (x y : Fin k → A) (p : I) :
    zoneWeight b t e x y p ≤ t := by
  refine (card_le_card inter_subset_left).trans ?_
  simp [zone]

theorem zone_triangle {I : Type} (b t : ℕ) (e : I → ℕ) (x y z : Fin k → A) (p : I) :
    zoneWeight b t e x z p ≤ zoneWeight b t e x y p + zoneWeight b t e y z p := by
  unfold zoneWeight
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨hp,hi⟩ := mem_inter.mp hi
  obtain ⟨hi,j,hj,⟨_,he⟩,hw⟩ := mem_starts.mp hi
  by_cases h : x ⟨j,hj⟩ = y ⟨j,hj⟩
  · exact mem_union_right _ (mem_inter.mpr ⟨hp,mem_starts.mpr ⟨hi,j,hj,⟨hj,h ▸ he⟩,hw⟩⟩)
  · exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_starts.mpr ⟨hi,j,hj,⟨hj,h⟩,hw⟩⟩)

theorem zone_sum {I : Type} [Fintype I] {e : I → ℕ} (H : Layout k b t e univ)
    (x y : Fin k → A) : (∑ p, zoneWeight b t e x y p) ≤ dist b x y := by
  let f (p : I) := zone t e p ∩ starts k b (neqAt x y)
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint f := by
    intro p hp q hq h
    exact (H.disjoint hp hq h).mono inter_subset_left inter_subset_left
  change (∑ p, (f p).card) ≤ dist b x y
  rw [dist,← card_biUnion hd]
  apply card_le_card
  intro i hi
  obtain ⟨_,_,hi⟩ := mem_biUnion.mp hi
  exact (mem_inter.mp hi).2


variable {e : Slots d L → ℕ} {a z : A}

def readSums (b t : ℕ) (e : Slots d L → ℕ) (z : A) (x : Fin k → A) : Grid d (t*L) :=
  fun j => ⟨∑ i : Fin L, zoneWeight b t e x (fun _ => z) (j,i),Nat.lt_succ_of_le (by
    refine (sum_le_sum (fun i _ => zone_bound b t e x (fun _ => z) (j,i))).trans ?_
    simp [Nat.mul_comm])⟩

def gridWord (k b t : ℕ) (e : Slots d L → ℕ) (a z : A) (x : Grid d L) :=
  zonesWord k b t e a z (initial x)

theorem place_distance (H : Layout k b t e univ) (haz : a ≠ z) (x y : Grid d L) :
    dist b (gridWord k b t e a z x) (gridWord k b t e a z y) = t*taxicab x y := by
  unfold gridWord
  rw [H.zone_dist (subset_univ _) (subset_univ _) haz,initial_difference,Nat.mul_comm]

theorem place_spacing (H : Layout k b t e univ) (haz : a ≠ z) (x y : Grid d L)
    (h : gridWord k b t e a z x ≠ gridWord k b t e a z y) :
    2*b-1 ≤ wrap k (supp k (neqAt (gridWord k b t e a z x) (gridWord k b t e a z y))) :=
  H.zone_wrap (subset_univ _) (subset_univ _) haz h

theorem placed_zone (H : Layout k b t e univ) (haz : a ≠ z) (x : Grid d L) (p : Slots d L) :
    zoneWeight b t e (gridWord k b t e a z x) (fun _ => z) p = if p ∈ initial x then t else 0 := by
  have e0 : (fun _ : Fin k => z) = zonesWord k b t e a z ∅ := by
    funext; simp [zonesWord]
  rw [zoneWeight,gridWord,e0,H.zone_starts (subset_univ _) (subset_univ _) haz]
  have ed : diffSet (initial x) ∅ = initial x := by ext; simp [mem_diffSet]
  rw [ed]
  by_cases h : p ∈ initial x
  · have hs : zone t e p ⊆ (initial x).biUnion (zone t e) :=
      fun _ hi => mem_biUnion.mpr ⟨p,h,hi⟩
    rw [inter_eq_left.mpr hs,ite_eq_left h]
    simp [zone]
  · have hd : Disjoint (zone t e p) ((initial x).biUnion (zone t e)) := by
      apply disjoint_left.mpr
      intro i hi hi'
      obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hi'
      have hne : p ≠ q := by rintro rfl; exact h hq
      exact disjoint_left.mp (H.disjoint (mem_univ p) (mem_univ q) hne) hi hq'
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty,ite_eq_right h]

theorem read_place (H : Layout k b t e univ) (haz : a ≠ z) (x : Grid d L) :
    readSums b t e z (gridWord k b t e a z x) = dilate t x := by
  funext j
  apply Fin.ext
  change ∑ i : Fin L, zoneWeight b t e (gridWord k b t e a z x) (fun _ => z) (j,i) = t*(x j).val
  simp_rw [placed_zone H haz]
  simp only [initial,mem_filter,mem_univ,true_and]
  rw [← sum_filter,sum_const,strip_card,smul_eq_mul,Nat.mul_comm]

theorem read_lipschitz (H : Layout k b t e univ) (z : A) (x y : Fin k → A) :
    taxicab (readSums b t e z x) (readSums b t e z y) ≤ dist b x y := by
  refine le_trans ?_ (zone_sum H x y)
  rw [taxicab,Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => ?_
  let w := fun _ : Fin k => z
  have h1 := sum_le_sum (s := univ) (fun i _ => zone_triangle b t e x y w (j,i))
  have h2 := sum_le_sum (s := univ) (fun i _ => zone_triangle b t e y x w (j,i))
  have eq : neqAt y x = neqAt x y := by
    ext i; exact ⟨fun ⟨h,e⟩ => ⟨h,e.symm⟩,fun ⟨h,e⟩ => ⟨h,e.symm⟩⟩
  have ee (p : Slots d L) : zoneWeight b t e y x p = zoneWeight b t e x y p := by
    unfold zoneWeight; rw [eq]
  simp_rw [ee] at h2
  rw [sum_add_distrib] at h1 h2
  simp only [readSums,Nat.dist]
  unfold w at h1 h2
  omega


def gridLocal (g : Grid d L → Y) (t l : ℕ) :=
  ∀ x, ((univ.filter fun y => taxicab x y ≤ 2*t).image g).card ≤ l

def gridConflict (d L t : ℕ) (g : Grid d (t*L) → Y) (x y : Grid d L) :=
  g (dilate t x) ≠ g (dilate t y) ∧ taxicab (dilate t x) (dilate t y) ≤ 2*t

variable [Fintype A] [Nontrivial A]

omit [Nontrivial A] in
theorem read_local (H : Layout k b t e univ) {g : Grid d (t*L) → Y}
    (hg : gridLocal g t l) (z : A) : Local (g ∘ readSums (k := k) b t e z) b t l := by
  intro u
  refine le_trans (card_le_card ?_) (hg (readSums b t e z u))
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,
    (read_lipschitz H z u v).trans (mem_filter.mp hv).2⟩,rfl⟩

theorem transfer (H : Layout k b t e univ) (haz : a ≠ z) (hk : b ≤ k)
    {g : Grid d (t*L) → Y} (hg : gridLocal g t l) :
    chrom (gridConflict d L t g) ≤ X A k b t l ∧
    chrom (gridConflict d L t g) ≤ Fintype.card A^R A k b t l := by
  let f := g ∘ readSums (k := k) b t e z
  let w := gridWord k b t e a z
  have hf : Local f b t l := read_local H hg z
  have h (x y) (he : gridConflict d L t g x y) : interior f b t (w x) (w y) := by
    have h1 : f (w x) ≠ f (w y) := by simpa [f,w,read_place H haz] using he.1
    have h2 := place_spacing H haz x y (fun e => h1 (congrArg f e))
    have hb := H.hb
    refine ⟨⟨h1,?_⟩,le_trans (by omega) h2⟩
    rw [show dist b (w x) (w y) = _ from place_distance H haz x y,← dilate_dist]
    exact he.2
  have h1 : chrom (gridConflict d L t g) ≤ chrom (interior f b t) := by
    obtain ⟨c,hc⟩ := chrom_attain (R := interior f b t) (fun _ h => h.1.1 rfl)
    exact (chrom_le (c ∘ w) (fun _ _ he => hc _ _ (h _ _ he))).trans (Fintype.card_fin _).le
  obtain ⟨c,hc⟩ := chi_attain f b t
  have h2 : chrom (gridConflict d L t g) ≤ chi f b t := by
    refine (chrom_le (c ∘ w) ?_).trans (Fintype.card_fin _).le
    intro x y he
    exact hc _ _ (h x y he).1.1 (h x y he).1.2
  have ht := H.ht
  have h3 := h1.trans ((le_max_right _ _).trans (converse f H.hb hk (by omega : b ≤ 2*t)).2)
  exact ⟨h2.trans (chi_le_X hf),h3.trans
    (Nat.pow_le_pow_right Fintype.card_pos (red_le_R H.hb hf))⟩

theorem grid_retraction (hb : 1 ≤ b) (ht : b ≤ t) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hk : t*d*L+(b-1) ≤ k) :
    ∃ (Φ : (Fin k → A) → Grid d (t*L)) (Ψ : Grid d L → Fin k → A),
      (∀ u v, taxicab (Φ u) (Φ v) ≤ dist b u v) ∧
      (∀ x, Φ (Ψ x) = dilate t x) ∧
      (∀ x y, dist b (Ψ x) (Ψ y) = t*taxicab x y) ∧
      (∀ x y, Ψ x ≠ Ψ y → 2*b-1 ≤ wrap k (supp k (neqAt (Ψ x) (Ψ y)))) ∧
      (∀ (g : Grid d (t*L) → Y), gridLocal g t l →
        Local (g ∘ Φ) b t l ∧ chrom (gridConflict d L t g) ≤ X A k b t l ∧
        chrom (gridConflict d L t g) ≤ Fintype.card A^R A k b t l) := by
  obtain ⟨e,H⟩ := layout_exists hb ht (univ : Finset (Slots d L))
    (k := k) (by simpa [Slots,Nat.mul_assoc] using hk)
  obtain ⟨a,z,haz⟩ := exists_pair_ne A
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul (hb.trans ht) hd) hL
  refine ⟨readSums b t e z,gridWord k b t e a z,read_lipschitz H z,read_place H haz,
    place_distance H haz,place_spacing H haz,?_⟩
  intro g hg
  exact ⟨read_local H hg z,transfer H haz (by omega) hg⟩

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
