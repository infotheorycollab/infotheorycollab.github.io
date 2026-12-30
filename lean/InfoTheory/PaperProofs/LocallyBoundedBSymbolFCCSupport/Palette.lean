module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Shift
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Growth
public import Mathlib.Data.Nat.Choose.Central

/-! Local colorings via covering arrays and antichains. Explicit alphabet thresholds. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Palette

variable {k r t b m l : ℕ} {A Y : Type}

variable {K C M s : ℕ} {V : Type}

/-- A family of binary rows that realizes every partial assignment on ≤ s columns. -/
def Realizes (K s : ℕ) (B : Type) (d : B → Fin K → Bool) :=
  ∀ (u : Fin K → Bool) (S : Finset (Fin K)), S.card ≤ s → ∃ j, ∀ i ∈ S, d j i = u i

def bitIndex (x y : Fin K → Bool) (h : x ≠ y) :=
  (univ.filter fun i => x i ≠ y i).min' (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)

theorem bit_disagrees {x y : Fin K → Bool} (h : x ≠ y) :
    x (bitIndex x y h) ≠ y (bitIndex x y h) :=
  (mem_filter.mp (min'_mem (univ.filter fun i => x i ≠ y i) (by obtain ⟨i,hi⟩ := Function.ne_iff.mp h; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))).2

theorem bit_swap {x y : Fin K → Bool} (h : x ≠ y) :
    bitIndex x y h = bitIndex y x h.symm := by
  unfold bitIndex
  have H : (univ.filter fun i => x i ≠ y i) = (univ.filter fun i => y i ≠ x i) := by
    ext; simp [ne_comm]
  congr 1

/-- Each vertex needs to match its own bit on one coordinate per distinct neighbor label.
The edge endpoints choose the same coordinate, where their bits differ. -/
theorem palette {B : Type} [Fintype B] {G : V → V → Prop} (c : V → Fin K → Bool)
    (N : V → Finset (Fin K → Bool)) (hn : ∀ x, (N x).card ≤ s)
    (he : ∀ x y, G x y → c x ≠ c y ∧ c y ∈ N x ∧ c x ∈ N y)
    {d : B → Fin K → Bool} (hd : Realizes K s B d) : chrom G ≤ Fintype.card B := by
  let S (x : V) := ((N x).filter (c x ≠ ·)).attach.image fun y =>
    bitIndex (c x) y.val (mem_filter.mp y.property).2
  have hs (x : V) : (S x).card ≤ s := by
    refine card_image_le.trans ?_
    rw [card_attach]
    exact (card_filter_le _ _).trans (hn x)
  have hm (x : V) (y : Fin K → Bool) (h : c x ≠ y) (hy : y ∈ N x) :
      bitIndex (c x) y h ∈ S x :=
    mem_image.mpr ⟨⟨y,mem_filter.mpr ⟨hy,h⟩⟩,mem_attach _ _,rfl⟩
  choose p hp using fun x => hd (c x) (S x) (hs x)
  apply chrom_le p
  intro x y h e
  obtain ⟨hne,h1,h2⟩ := he x y h
  have ha := hp x _ (hm x _ hne h1)
  have hb := hp y _ (hm y _ hne.symm h2)
  rw [e,bit_swap hne] at ha
  exact bit_disagrees hne.symm (hb.symm.trans ha)

theorem palette_graph {B : Type} [Fintype B] {G : V → V → Prop} (c : V → Fin M)
    (N : V → Finset (Fin M)) (hn : ∀ x, (N x).card ≤ s)
    (he : ∀ x y, G x y → c x ≠ c y ∧ c y ∈ N x ∧ c x ∈ N y)
    (hm : M ≤ 2^K) {d : B → Fin K → Bool} (hd : Realizes K s B d) :
    chrom G ≤ Fintype.card B := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin M) ≤ Fintype.card (Fin K → Bool) by simpa [Fintype.card_fun])
  refine palette (e ∘ c) (fun x => (N x).image e)
    (fun x => card_image_le.trans (hn x)) ?_ hd
  intro x y h
  obtain ⟨hne,h1,h2⟩ := he x y h
  exact ⟨e.injective.ne hne,mem_image_of_mem _ h1,mem_image_of_mem _ h2⟩

theorem palette_X [Fintype A] {B : Type} [Fintype B] (b t : ℕ) (hq : Fintype.card A ^ k ≤ 2^K)
    {d : B → Fin K → Bool} (hd : Realizes K (l-1) B d) : X A k b t l ≤ Fintype.card B := by
  refine X_le fun Y f hf => ?_
  let T := univ.image f
  let g (y : Y) (_ : y ∈ T) : Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T) ⟨y,by assumption⟩
  let c (x : Fin k → A) := g (f x) (mem_image_of_mem _ (mem_univ x))
  let N (x : Fin k → A) := ((ball x b (2*t)).image c).erase (c x)
  have hi {x y} : c x = c y ↔ f x = f y := by simp [c,g]
  have hn (x) : (N x).card ≤ l-1 := by
    have h1 : c x ∈ (ball x b (2*t)).image c :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,by simp [refl_dist]⟩)
    unfold N; rw [card_erase_of_mem h1]
    refine Nat.sub_le_sub_right (le_trans ?_ (hf x)) _
    let φ (a : Fin T.card) := ((Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm a).val
    refine card_le_card_of_injOn φ ?_ (Subtype.val_injective.comp
      (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm.injective).injOn
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    simpa [φ,c,g] using mem_image_of_mem f hu
  have hm : T.card ≤ 2^K := by
    refine card_image_le.trans ?_
    simpa [Fintype.card_fun] using hq
  refine palette_graph (G := conflict f b (2*t)) c N hn ?_ hm hd
  rintro x y ⟨hxy,hd⟩
  have hne : c x ≠ c y := mt hi.mp hxy
  exact ⟨hne,mem_erase.mpr ⟨hne.symm,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hd⟩)⟩,
    mem_erase.mpr ⟨hne,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(dist_symm _ _ _).trans_le hd⟩)⟩⟩

theorem antichain_family (h : K ≤ C.choose (C/2)) :
    ∃ d, Realizes K 2 (Bool ⊕ Fin C) d := by
  let T := powersetCard (C/2) (univ : Finset (Fin C))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin K) ≤ Fintype.card ↥T by simpa [T])
  let d : Bool ⊕ Fin C → Fin K → Bool := Sum.elim (fun b _ => b)
    (fun j i => decide (j ∈ (e i).val))
  have h1 (x y : Fin K) (hne : x ≠ y) : ∃ j, d (Sum.inr j) x = true ∧ d (Sum.inr j) y = false := by
    have hs : ¬ (e x).val ⊆ (e y).val := by
      intro hs
      apply hne
      apply e.injective
      exact Subtype.ext (eq_of_subset_of_card_le hs
        ((mem_powersetCard.mp (e y).property).2.le.trans (mem_powersetCard.mp (e x).property).2.ge))
    obtain ⟨j,hj,hj'⟩ := not_subset.mp hs
    exact ⟨j,by simp [d,hj,hj']⟩
  refine ⟨d,?_⟩
  intro u S hs
  by_cases h0 : ∀ i ∈ S, u i = false
  · exact ⟨Sum.inl false,fun i hi => (h0 i hi).symm⟩
  by_cases h2 : ∀ i ∈ S, u i = true
  · exact ⟨Sum.inl true,fun i hi => (h2 i hi).symm⟩
  push Not at h0 h2
  obtain ⟨x,hx,hx'⟩ := h0
  obtain ⟨y,hy,hy'⟩ := h2
  have he : x ≠ y := by intro e; subst y; cases u x <;> simp_all
  obtain ⟨j,hj,hj'⟩ := h1 x y he
  have hS : ({x,y} : Finset _) = S := eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by simpa [he] using hs)
  refine ⟨Sum.inr j,?_⟩
  rw [← hS]
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · simpa [hx'] using hj
  · rw [mem_singleton.mp hi]; simpa [hy'] using hj'

end Palette

section Cover

variable {k r t b m l : ℕ} {A Y : Type}

variable {K C M s : ℕ}

abbrev Row (K : ℕ) := Fin K → Bool
abbrev Request (K : ℕ) := Finset (Fin K × Bool)

def recipe (u : Row K) (S : Finset (Fin K)) : Request K := S.image fun i => (i,u i)

def requests (K s : ℕ) :=
  univ.filter (fun p : Request K => ∃ (u : Row K) (S : Finset (Fin K)),
      S.Nonempty ∧ S.card ≤ s ∧ recipe u S = p)

theorem cover_request {α : Type} [DecidableEq α] (S : Finset α) (hs : S.Nonempty) (he : S.card ≤ s) :
    ∃ w : Fin s → α, univ.image w = S := by
  have : Nonempty ↥S := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin s) by simpa)
  refine ⟨fun j => (Function.invFun e j).val,?_⟩
  ext x
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (Function.invFun e i).property
  · intro h
    refine mem_image.mpr ⟨e ⟨x,h⟩,mem_univ _,?_⟩
    simp [Function.leftInverse_invFun e.injective _]

theorem count_requests (K s : ℕ) : (requests K s).card ≤ (2*K)^s := by
  let T := (univ : Finset (Fin s → Fin K × Bool)).image fun w => univ.image w
  have h : requests K s ⊆ T := by
    intro p hp
    obtain ⟨u,S,hS,hs,rfl⟩ := (mem_filter.mp hp).2
    obtain ⟨w,hw⟩ := cover_request (recipe u S) (image_nonempty.mpr hS)
      (card_image_le.trans hs)
    exact mem_image.mpr ⟨w,mem_univ _,hw⟩
  refine (card_le_card h).trans (card_image_le.trans ?_)
  simp [Nat.mul_comm]

def Match (p : Request K) (v : Row K) := ∀ z ∈ p, v z.1 = z.2

def failures (p : Request K) := univ.filter fun v : Row K => ¬Match p v

def missed (C : ℕ) (p : Request K) :=
  univ.filter fun F : Fin C → Row K => ∀ i, F i ∈ failures p

theorem missed_count (p : Request K) (C : ℕ) : (missed C p).card ≤ (failures p).card ^ C := by
  let f (F : ↥(missed C p)) (i : Fin C) : ↥(failures p) :=
    ⟨F.val i,(mem_filter.mp F.property).2 i⟩
  have h : Function.Injective f := by
    intro a b he
    apply Subtype.ext; funext i
    exact congrArg Subtype.val (congrFun he i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ h

theorem failures_count {p : Request K} (hp : p ∈ requests K s) :
    2^K ≤ (2^K-(failures p).card)*2^s ∧ (failures p).card ≤ 2^K := by
  obtain ⟨u,S,_,hs,rfl⟩ := (mem_filter.mp hp).2
  let G := univ.filter (Match (recipe u S))
  let override (v : Row K) (i : Fin K) := if i ∈ S then u i else v i
  have hover (v : Row K) : override v ∈ G := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    simp [override,hi]
  let g (v : Row K) := ((⟨override v,hover v⟩ : ↥G),fun i : ↥S => v i.val)
  have h : Function.Injective g := by
    intro v w e
    funext i
    by_cases hi : i ∈ S
    · exact congrFun (Prod.mk.inj e).2 ⟨i,hi⟩
    · simpa [override,hi] using congrFun (congrArg Subtype.val (Prod.mk.inj e).1) i
  have eq : G.card + (failures (recipe u S)).card = 2^K := by
    unfold G failures
    rw [card_filter_add_card_filter_not,card_univ]
    simp [Row]
  have h1 : 2^K ≤ G.card * 2^S.card := by
    simpa [Row,Fintype.card_fun] using Fintype.card_le_of_injective _ h
  rw [show 2^K-(failures (recipe u S)).card = G.card by omega]
  exact ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)),by omega⟩

open Real

def sampleSize (s K : ℕ) := ⌈(2:ℝ)^s * s * log (2*K)⌉₊

theorem sample_pos (hs : 1 ≤ s) (hk : 1 ≤ K) : 0 < sampleSize s K := by
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have : 0 < log (2*K) := log_pos (by linarith)
  exact Nat.ceil_pos.mpr (by positivity)

theorem rare (hs : 1 ≤ s) (hk : 1 ≤ K) {m : ℕ}
    (hm : 2^K ≤ (2^K-m)*2^s) (h' : m ≤ 2^K) :
    (2*K)^s * m ^ sampleSize s K < (2^K) ^ sampleSize s K := by
  let a := (2:ℝ)^K
  let d := (2:ℝ)^s
  let C := sampleSize s K
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have ha' : a ≤ (a - m)*d := by
    unfold a d
    exact_mod_cast (show ((2:ℕ)^K:ℝ) ≤ ((↑(2^K-m:ℕ):ℝ) * 2^s) by exact_mod_cast hm)
  have h1 : (m:ℝ) / a < exp (-(1/d)) := by
    refine lt_of_le_of_lt ?_ (add_one_lt_exp (show -(1/d) ≠ 0 by exact neg_ne_zero.mpr (by positivity)))
    rw [div_le_iff₀ ha]
    have h2 := (div_le_iff₀ hd).mpr ha'
    rw [add_mul,neg_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith
  have h2 := pow_lt_pow_left₀ h1 (by positivity) (show C ≠ 0 from (sample_pos hs hk).ne')
  have hk' : (0:ℝ) < 2*K := by positivity
  have h3 : (s:ℝ)*log (2*K) + C * (-(1/d)) ≤ 0 := by
    have hn : d * s * log (2*K) ≤ C := Nat.le_ceil _
    rw [mul_neg, mul_one_div,← sub_eq_add_neg,sub_nonpos,le_div_iff₀ hd]
    linarith
  have H : (2*(K:ℝ))^s * ((m:ℝ)/a)^C < 1 := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left h2 (pow_pos hk' _)) ?_
    rw [← exp_nat_mul,← exp_log (pow_pos hk' s),log_pow,← exp_add]
    exact exp_le_one_iff.mpr h3
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos ha C),one_mul] at H
  unfold a C at H
  exact_mod_cast H

theorem sample_exists (hs : 1 ≤ s) (hk : 1 ≤ K) :
    ∃ d, Realizes K s (Fin (sampleSize s K)) d := by
  let C := sampleSize s K
  let U := requests K s
  let T := (univ : Finset (Fin C → Row K))
  have hT : T.card = (2^K)^C := by simp [T,Row]
  have H : (U.biUnion (missed C)).card < T.card := by
    by_cases hu : U.Nonempty
    · obtain ⟨p,hp,hmax⟩ := exists_max_image U (fun p => (missed C p).card) hu
      obtain ⟨h1,h2⟩ := failures_count hp
      refine lt_of_le_of_lt card_biUnion_le ?_
      refine lt_of_le_of_lt (sum_le_sum hmax) ?_
      rw [sum_const,smul_eq_mul,hT]
      exact lt_of_le_of_lt (Nat.mul_le_mul (count_requests K s) (missed_count p C))
        (rare hs hk h1 h2)
    · rw [not_nonempty_iff_eq_empty.mp hu,hT]; simp
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card H
  refine ⟨d,?_⟩
  intro u S hS
  by_cases h : S.Nonempty
  · by_contra hn
    apply hd
    refine mem_biUnion.mpr ⟨recipe u S,mem_filter.mpr ⟨mem_univ _,u,S,h,hS,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro j
    refine mem_filter.mpr ⟨mem_univ _,fun hm => hn ⟨j,?_⟩⟩
    intro i hi
    exact hm (i,u i) (mem_image_of_mem _ hi)
  · exact ⟨⟨0,sample_pos hs hk⟩,fun i hi => (h ⟨i,hi⟩).elim⟩

end Cover

section ColorUpper

variable {k r t b m l : ℕ} {A Y : Type}

open Real Filter
variable {K C M q : ℕ}

def digits (q k : ℕ) := ⌈(k:ℝ) * L2 q⌉₊

theorem digits_bound (hq : 2 ≤ q) (k : ℕ) : q^k ≤ 2^digits q k := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h : logb 2 ((q:ℝ)^k) ≤ digits q k := by
    rw [logb_pow]; exact Nat.le_ceil _
  rw [logb_le_iff_le_rpow (by norm_num) (by positivity),rpow_natCast] at h
  exact_mod_cast h

theorem digit_pos (hq : 2 ≤ q) (hk : 1 ≤ k) : 1 ≤ digits q k := by
  have h := digits_bound hq k
  by_contra hn
  rw [show digits q k = 0 by omega,pow_zero] at h
  exact (Nat.one_lt_pow (by omega : k ≠ 0) hq).not_ge h

theorem digits_one (M : ℕ) : digits M 1 = ⌈L2 M⌉₊ := by simp [digits]

theorem graph_upper {V : Type} {G : V → V → Prop} (c : V → Fin M)
    (N : V → Finset (Fin M)) (hn : ∀ x, (N x).card ≤ l-1)
    (he : ∀ x y, G x y → c x ≠ c y ∧ c y ∈ N x ∧ c x ∈ N y)
    (hM : 2 ≤ M) (hl : 3 ≤ l) :
    chrom G ≤ sampleSize (l-1) ⌈L2 M⌉₊ := by
  rw [← digits_one]
  obtain ⟨d,hd⟩ := sample_exists (by omega : 1 ≤ l-1) (digit_pos hM le_rfl)
  exact (palette_graph c N hn he (by simpa using digits_bound hM 1) hd).trans_eq (Fintype.card_fin _)

theorem graph_upper_three {V : Type} {G : V → V → Prop} (c : V → Fin M)
    (N : V → Finset (Fin M)) (hn : ∀ x, (N x).card ≤ 2)
    (he : ∀ x y, G x y → c x ≠ c y ∧ c y ∈ N x ∧ c x ∈ N y)
    (hM : 2 ≤ M) (h : ⌈L2 M⌉₊ ≤ C.choose (C/2)) :
    chrom G ≤ 2+C := by
  obtain ⟨d,hd⟩ := antichain_family h
  have hh := palette_graph c N hn he (by simpa [digits_one] using digits_bound hM 1) hd
  simpa using hh

variable [Fintype A] [Nontrivial A]

theorem all_X_upper (hk : 1 ≤ k) (hl : 3 ≤ l) (b t : ℕ) :
    X A k b t l ≤ sampleSize (l-1) (digits (Fintype.card A) k) := by
  have hq : 2 ≤ Fintype.card A := Fintype.one_lt_card
  obtain ⟨d,hd⟩ := sample_exists (by omega : 1 ≤ l-1) (digit_pos hq hk)
  exact (palette_X b t (digits_bound hq k) hd).trans_eq (Fintype.card_fin _)

theorem all_X_three (h : digits (Fintype.card A) k ≤ C.choose (C/2)) (b t : ℕ) :
    X A k b t 3 ≤ 2+C := by
  obtain ⟨d,hd⟩ := antichain_family h
  simpa using palette_X (l := 3) b t (digits_bound Fintype.one_lt_card k) hd

def LargeAlphabet (l q k : ℕ) :=
  2 + sampleSize (l-1) (digits q k) ≤ q ∨
    (l = 3 ∧ 3 ≤ q ∧ digits q k ≤ (q-2).choose ((q-2)/2))

theorem large_exact (hb : 1 ≤ b) (hk : b ≤ k) (ht : b ≤ 2*t) (hl : 3 ≤ l)
    (h : LargeAlphabet l (Fintype.card A) k) :
    R A k b t l = 2*t+1-b ∧
    (b < 2*t → b+1 ≤ k → R A k b t l = R A k (b+1) t l + 1) := by
  have H (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ k) (hmt : m ≤ 2*t) :
      R A k m t l = 2*t+1-m := by
    refine exact_of_chi hm hmt hm' (by omega) ?_
    rcases h with h|⟨rfl,hq,h⟩
    · exact (all_X_upper (hb.trans hk) hl m t).trans (by omega)
    · exact (all_X_three h m t).trans (by omega)
  exact ⟨H _ hb hk ht,fun h1 h2 => by rw [H _ hb hk ht,H _ (by omega) h2 h1]; omega⟩

theorem three_criterion (hq : 3 ≤ q) :
    digits q k ≤ (q-2).choose ((q-2)/2) ↔
      k ≤ ⌊(((q-2).choose ((q-2)/2)):ℝ) / L2 q⌋₊ := by
  have h : 0 < L2 q := logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < q))
  rw [digits,Nat.ceil_le,Nat.le_floor_iff (by positivity),le_div_iff₀ h]

theorem digits_le (hq : 2 ≤ q) (k : ℕ) : digits q k ≤ k*q := by
  have h1 : L2 q ≤ q := L2_le (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le)
  rw [digits,Nat.ceil_le,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

theorem exponential_regime (hl : 3 ≤ l) :
    ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ exp (c*q) →
      LargeAlphabet l q k := by
  let a := (2:ℝ)^(l-1) * (l-1:ℕ)
  have hl' : 0 < l-1 := by omega
  have ha : 0 < a := by unfold a; positivity
  refine ⟨1/(2*a),by positivity,max 8 ⌈128*a^2⌉₊,?_⟩
  intro q hq k hk h
  obtain ⟨hq1,hq2⟩ := max_le_iff.mp hq
  have hq' : 8 ≤ (q:ℝ) := by exact_mod_cast hq1
  have hq'' : 128*a^2 ≤ (q:ℝ) := Nat.ceil_le.mp hq2
  have h1 : 0 < (2:ℝ)*q := by positivity
  have h2 : 2*a*√(2*q) ≤ (q:ℝ)/4 := by
    have H : (2*a*√(2*q))^2 ≤ ((q:ℝ)/4)^2 := by
      rw [mul_pow,Real.sq_sqrt h1.le]
      nlinarith [mul_le_mul_of_nonneg_right hq'' (Nat.cast_nonneg q)]
    exact le_of_sq_le_sq H (by positivity)
  have h3 : log (2*q:ℝ) ≤ 2*√(2*q) := by
    have H := log_le_sub_one_of_pos (sqrt_pos.mpr h1)
    rw [log_sqrt h1.le] at H
    linarith
  have h4 : (2:ℝ)*digits q k ≤ k*(2*q) := by
    have H : (digits q k:ℝ) ≤ (k:ℝ)*q := by exact_mod_cast digits_le (by omega : 2 ≤ q) k
    linarith
  have hd := digit_pos (by omega : 2 ≤ q) hk
  have h5 := log_le_log (by positivity) h4
  rw [log_mul (x := (k:ℝ)) (by positivity) (by positivity)] at h5
  have h6 := log_le_log (by positivity) h
  rw [log_exp] at h6
  have h7 : a * (1 / (2 * a) * q) = (q:ℝ)/2 := by field_simp
  left
  rw [add_comm,← Nat.le_sub_iff_add_le (by omega : 2 ≤ q),sampleSize,Nat.ceil_le,
    Nat.cast_sub (by omega : 2 ≤ q),Nat.cast_ofNat]
  change a * log (2*digits q k) ≤ (q:ℝ)-2
  linarith [mul_le_mul_of_nonneg_left h5 ha.le,mul_le_mul_of_nonneg_left h6 ha.le,
    mul_le_mul_of_nonneg_left h3 ha.le]

end ColorUpper

section Central

variable {k r t b m l : ℕ} {A Y : Type}

open Filter Real

theorem central_lower (n : ℕ) (hn : 1 ≤ n) :
    16^n ≤ 4*n*n.centralBinom^2 := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n _ h =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    calc
      _ ≤ (n+1) * (4*n*n.centralBinom^2 * 16) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ ≤ 4*(2*(2*n+1)*n.centralBinom)^2 := by
        ring_nf
        omega
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ]; simp only [Nat.succ_eq_add_one]; ring

theorem log_control {x : ℝ} (hx : 0 < x) : L2 x ≤ 2*x := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  rw [L2,logb,div_le_iff₀ (log_pos (by norm_num))]
  nlinarith [log_le_sub_one_of_pos hx]

theorem central_enough {q n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hu : (n:ℝ) ≤ 2*L2 k)
    (hl : L2 k + L2 (L2 k)/2 + L2 q + 4 ≤ 2*n) :
    digits q k ≤ (2*n).choose ((2*n)/2) := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have h1 := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hn' hu
  have hl' : 0 < L2 k := by linarith
  rw [logb_mul (by norm_num) hl'.ne', logb_self_eq_one (by norm_num)] at h1
  have h2 : 4*(n:ℝ)*(k*q:ℝ)^2 ≤ 16^n := by
    rw [← logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity), logb_mul (by positivity) hn'.ne',
      logb_pow,logb_mul hk'.ne' hq'.ne',logb_pow,
      show (4:ℝ) = 2^(2:ℕ) by norm_num,show (16:ℝ) = 2^(4:ℕ) by norm_num,
      logb_pow, logb_pow,logb_self_eq_one (by norm_num)]
    unfold L2 at *
    norm_num
    linarith
  have h3 := (show 4*n*(k*q)^2 ≤ 16^n by exact_mod_cast h2).trans (central_lower n hn)
  have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine (digits_le hq k).trans ?_
  by_contra! h
  exact (pow_lt_pow_left₀ h (Nat.zero_le _) (by decide : 2 ≠ 0)).not_ge h4

theorem sharp_three [Fintype A] [Nontrivial A] (b t : ℕ) :
    ∀ᶠ k : ℕ in atTop, (X A k b t 3:ℝ) ≤
      L2 k + L2 (L2 k)/2 + (L2 (Fintype.card A)+8) := by
  let q := Fintype.card A
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq' : 0 < L2 q := logb_pos (by norm_num) (by exact_mod_cast hq)
  have tend : Tendsto (fun k : ℕ => L2 k) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,tend.eventually (eventually_ge_atTop (L2 q + 6))] with k hk H
  change L2 q + 6 ≤ L2 k at H
  have hk' : 1 < L2 k := by linarith
  have hl : 0 < L2 (L2 k) := logb_pos (by norm_num) hk'
  let x := (L2 k + L2 (L2 k)/2 + L2 q + 4)/2
  have hx : 0 < x := by unfold x; linarith
  let n := ⌈x⌉₊
  have hn : 1 ≤ n := Nat.ceil_pos.mpr hx
  have h1 : (n:ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
  have h2 : x ≤ (n:ℝ) := Nat.le_ceil _
  have h3 := log_control (show 0 < L2 k by linarith)
  unfold x at h1 h2
  have h4 := central_enough hq hk hn (by linarith) (by linarith)
  have h5 : (X A k b t 3:ℝ) ≤ 2+2*(n:ℝ) := by exact_mod_cast all_X_three (A := A) h4 b t
  unfold q at *
  linarith

end Central

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
