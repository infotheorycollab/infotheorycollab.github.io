module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Boundary
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FinCases
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Hamming

/-! Disjoint read zones, shift graphs and the common-triple argument. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Zones

variable {k r t b m l : ℕ} {A Y : Type}

variable {I : Type} {S T : Finset I} {a z : A} {N₀ : ℕ}

theorem dist_symm (b : ℕ) (x y : Fin k → A) : dist b x y = dist b y x := by
  have h : neqAt x y = neqAt y x := by
    funext i
    exact propext ⟨fun ⟨h,e⟩ => ⟨h,e.symm⟩,fun ⟨h,e⟩ => ⟨h,e.symm⟩⟩
  unfold dist; rw [h]

theorem dist_triangle (b : ℕ) (x y z : Fin k → A) : dist b x z ≤ dist b x y + dist b y z := by
  refine le_trans (card_le_card ?_) (card_union_le (starts k b (neqAt x y)) (starts k b (neqAt y z)))
  intro i hi
  obtain ⟨hi,j,hj,⟨_,he⟩,hw⟩ := mem_starts.mp hi
  rw [mem_union,mem_starts,mem_starts]
  by_cases h : x ⟨j,hj⟩ = y ⟨j,hj⟩
  · exact Or.inr ⟨hi,j,hj,⟨hj,h ▸ he⟩,hw⟩
  · exact Or.inl ⟨hi,j,hj,⟨hj,h⟩,hw⟩

def zone (t : ℕ) (e : I → ℕ) (p : I) := Ico (e p * t) (e p * t+t)

def active (b t : ℕ) (e : I → ℕ) (p : I) (i : ℕ) :=
  e p * t + (b-1) ≤ i ∧ i < e p * t+t

def zonesWord (k b t : ℕ) (e : I → ℕ) (a z : A) (S : Finset I) (i : Fin k) :=
  if ∃ p ∈ S, active b t e p i.val then a else z

structure Layout (k b t : ℕ) (e : I → ℕ) (V : Finset I) : Prop where
  hb : 1 ≤ b
  ht : b ≤ t
  room : ∀ p ∈ V, e p * t + t + (b-1) ≤ k
  inj : Set.InjOn e V

variable {e : I → ℕ} {V : Finset I}

theorem Layout.disjoint (L : Layout k b t e V) :
    (V : Set I).PairwiseDisjoint (zone t e) := by
  intro p hp q hq hne
  have h : e p ≠ e q := fun he => hne (L.inj hp hq he)
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
  obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne h with h|h
  · have := Nat.mul_le_mul_right t h
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right t h
    rw [Nat.succ_mul] at this
    omega

theorem Layout.at_active (L : Layout k b t e V) (hS : S ⊆ V) (p : I) (hp : p ∈ V)
    (i : Fin k) (hi : active b t e p i.val) :
    zonesWord k b t e a z S i = if p ∈ S then a else z := by
  have H : (∃ q ∈ S, active b t e q i.val) ↔ p ∈ S := by
    refine ⟨?_,fun h => ⟨p,h,hi⟩⟩
    rintro ⟨q,hq,h⟩
    have he : p = q := by
      by_contra hn
      unfold active at hi h
      exact disjoint_left.mp (L.disjoint hp (hS hq) hn)
        (mem_Ico.mpr (show e p*t ≤ i.val ∧ i.val < e p*t+t by omega)) (mem_Ico.mpr (by omega))
    rwa [he]
  simp [zonesWord,H]

def diffSet (S T : Finset I) := (S \ T) ∪ (T \ S)

theorem mem_diffSet {p : I} :
    p ∈ diffSet S T ↔ (p ∈ S ∧ p ∉ T) ∨ (p ∈ T ∧ p ∉ S) := by
  simp [diffSet]

theorem Layout.disagree (L : Layout k b t e V) (hS : S ⊆ V) (hT : T ⊆ V)
    (haz : a ≠ z) (i : Fin k) :
    zonesWord k b t e a z S i ≠ zonesWord k b t e a z T i ↔
      ∃ p ∈ diffSet S T, active b t e p i.val := by
  constructor
  · unfold zonesWord
    split
    · rename_i hs
      obtain ⟨p,hp,h⟩ := hs
      split
      · exact fun e => (e rfl).elim
      · rename_i ht
        exact fun _ => ⟨p,mem_diffSet.mpr (Or.inl ⟨hp,fun hh => ht ⟨p,hh,h⟩⟩),h⟩
    · rename_i hs
      split
      · rename_i ht
        obtain ⟨p,hp,h⟩ := ht
        exact fun _ => ⟨p,mem_diffSet.mpr (Or.inr ⟨hp,fun hh => hs ⟨p,hh,h⟩⟩),h⟩
      · exact fun e => (e rfl).elim
  · rintro ⟨p,hp,h⟩
    have hh : p ∈ V := (mem_diffSet.mp hp).elim (fun h => hS h.1) (fun h => hT h.1)
    rw [L.at_active hS p hh i h,L.at_active hT p hh i h]
    rcases mem_diffSet.mp hp with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2,haz,Ne.symm haz]

theorem Layout.zone_starts (L : Layout k b t e V) (hS : S ⊆ V) (hT : T ⊆ V)
    (haz : a ≠ z) :
    starts k b (neqAt (zonesWord k b t e a z S) (zonesWord k b t e a z T)) =
      (diffSet S T).biUnion (zone t e) := by
  have hd : diffSet S T ⊆ V := fun p hp =>
    (mem_diffSet.mp hp).elim (fun h => hS h.1) (fun h => hT h.1)
  have hb := L.hb
  have ht := L.ht
  ext i
  rw [mem_starts,mem_biUnion]
  constructor
  · rintro ⟨hi,j,hj,⟨_,he⟩,hw⟩
    obtain ⟨p,hp,h⟩ := (L.disagree hS hT haz ⟨j,hj⟩).mp he
    unfold active at h; dsimp only at h
    exact ⟨p,hp,mem_Ico.mpr (by omega)⟩
  · rintro ⟨p,hp,hi⟩
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have := L.room p (hd hp)
    let j := max i (e p*t + (b-1))
    have hj : j < k := by unfold j; omega
    refine ⟨by omega,j,hj,⟨hj,(L.disagree hS hT haz ⟨j,hj⟩).mpr ⟨p,hp,?_⟩⟩,Or.inl ?_⟩
    · unfold active; dsimp only; unfold j; omega
    · unfold j; omega

theorem Layout.zone_dist (L : Layout k b t e V) (hS : S ⊆ V) (hT : T ⊆ V)
    (haz : a ≠ z) :
    dist b (zonesWord k b t e a z S) (zonesWord k b t e a z T) = (diffSet S T).card*t := by
  have hd : diffSet S T ⊆ V := fun p hp =>
    (mem_diffSet.mp hp).elim (fun h => hS h.1) (fun h => hT h.1)
  have H := L.zone_starts hS hT haz
  unfold dist
  rw [H,card_biUnion (fun _ hp _ hq he => L.disjoint (hd hp) (hd hq) he)]
  simp [zone]

theorem Layout.zone_wrap (L : Layout k b t e V) (hS : S ⊆ V) (hT : T ⊆ V)
    (haz : a ≠ z) (hne : zonesWord k b t e a z S ≠ zonesWord k b t e a z T) :
    2*b-1 ≤ wrap k (supp k (neqAt (zonesWord k b t e a z S) (zonesWord k b t e a z T))) := by
  let D := supp k (neqAt (zonesWord k b t e a z S) (zonesWord k b t e a z T))
  have h : ∀ i ∈ D, b-1 ≤ i ∧ i + b ≤ k := by
    intro i hi
    obtain ⟨_,⟨hi,he⟩⟩ := mem_filter.mp hi
    obtain ⟨p,hp,h⟩ := (L.disagree hS hT haz ⟨i,hi⟩).mp he
    have hp' : p ∈ V := (mem_diffSet.mp hp).elim (fun h => hS h.1) (fun h => hT h.1)
    have := L.room p hp'
    unfold active at h; dsimp only at h
    omega
  obtain ⟨i,hi,he⟩ := distinct_support hne
  have hd : D.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he⟩⟩
  change 2*b-1 ≤ wrap k D
  rw [wrap_eq (show D ⊆ range k from filter_subset _ _) hd]
  have := h _ (min'_mem D hd)
  have := h _ (max'_mem D hd)
  omega

end Zones

section Shift

variable {k r t b m l : ℕ} {A Y : Type}

variable {M : ℕ}

abbrev Tup (r M : ℕ) := {x : Fin r → Fin M // StrictMono x}

/-- Orient an edge towards its right shift. Proper coloring is unchanged. -/
def Shift (x y : Tup r M) :=
  (∀ i, x.val i < y.val i) ∧ ∀ i j, i.val = j.val + 1 → x.val i = y.val j

def shiftChi (r M : ℕ) := chrom (@Shift r M)

theorem shift_irrefl (hr : 0 < r) (x : Tup r M) : ¬ Shift x x :=
  fun h => lt_irrefl _ (h.1 ⟨0,hr⟩)

def tailT (x : Tup (r+1) M) : Tup r M :=
  ⟨fun i => x.val i.succ,fun _ _ h => x.property (Fin.succ_lt_succ_iff.mpr h)⟩

theorem shift_step (r M : ℕ) (hr : 0 < r) : shiftChi r M ≤ 2 ^ shiftChi (r+1) M := by
  obtain ⟨c,hc⟩ := chrom_attain (R := @Shift (r+1) M) (shift_irrefl (by omega))
  let g (x : Tup r M) := univ.filter (fun i => ∃ z, tailT z = x ∧ c z = i)
  have h : ∀ x y, Shift x y → g x ≠ g y := by
    intro x y hxy he
    let a : Fin r := ⟨0,hr⟩
    let z : Tup (r+1) M := ⟨Fin.cons (x.val a) y.val,Fin.strictMono_cons.mpr
      ⟨fun j => (hxy.1 a).trans_le (y.property.monotone (show a ≤ j from Nat.zero_le _)),y.property⟩⟩
    have hz : tailT z = y := by
      apply Subtype.ext; funext i; simp [tailT,z]
    have hip (i : Fin r) : z.val i.castSucc = x.val i := by
      by_cases hi : i.val = 0
      · have : i = a := Fin.ext hi
        subst i
        have h0 : a.castSucc = 0 := Fin.ext rfl
        simp [h0,z]
      · let j : Fin r := ⟨i.val-1,by omega⟩
        have h1 : i.castSucc = j.succ := Fin.ext (by simp [j]; omega)
        rw [h1,hxy.2 i j (by simp [j]; omega)]
        simp [z]
    have hm : c z ∈ g y := mem_filter.mpr ⟨mem_univ _,z,hz,rfl⟩
    rw [← he] at hm
    obtain ⟨w,hw,hw'⟩ := (mem_filter.mp hm).2
    apply hc w z _ hw'
    have hrel (j : Fin r) : w.val j.succ = z.val j.castSucc := by
      rw [hip,← hw]; rfl
    constructor
    · intro i
      by_cases hi : i.val < r
      · let j : Fin r := ⟨i.val,hi⟩
        have : i = j.castSucc := Fin.ext rfl
        rw [this,← hrel]
        exact w.property (Nat.lt_succ_self j.val)
      · let j : Fin r := ⟨r-1,by omega⟩
        have : i = j.succ := Fin.ext (by simp [j]; omega)
        rw [this,hrel]
        exact z.property (Nat.lt_succ_self j.val)
    · intro i j hij
      let a : Fin r := ⟨j.val,by omega⟩
      rw [show i = a.succ by ext; simp [a]; omega,show j = a.castSucc by rfl]
      exact hrel a
  simpa [shiftChi,Fintype.card_finset] using chrom_le g h

theorem shift_one (M : ℕ) : M ≤ shiftChi 1 M := by
  obtain ⟨c,hc⟩ := chrom_attain (R := @Shift 1 M) (shift_irrefl (by decide))
  let x (i : Fin M) : Tup 1 M := ⟨fun _ => i,fun _ _ h => by omega⟩
  have h (i j : Fin M) (h : i < j) : c (x i) ≠ c (x j) :=
    hc _ _ ⟨fun _ => h,fun _ _ h => by omega⟩
  have hi : Function.Injective (c ∘ x) := by
    intro i j he
    rcases lt_trichotomy i j with h'|h'|h'
    · exact (h i j h' he).elim
    · exact h'
    · exact (h j i h' he.symm).elim
  simpa [shiftChi] using Fintype.card_le_of_injective _ hi

theorem shift_five (M : ℕ) : M ≤ 2 ^ (2 ^ (2 ^ (2 ^ shiftChi 5 M))) := by
  have h : Monotone fun x : ℕ => 2^x := fun _ _ e => Nat.pow_le_pow_right (by decide) e
  exact (shift_one M).trans ((shift_step 1 M (by decide)).trans
    (h ((shift_step 2 M (by decide)).trans
    (h ((shift_step 3 M (by decide)).trans (h (shift_step 4 M (by decide))))))))

abbrev Triple (M : ℕ) := Finset (Fin M)

def triples (x : Tup 5 M) : Finset (Triple M) :=
  {{x.val 0,x.val 1,x.val 2}, {x.val 1,x.val 2,x.val 3}, {x.val 2,x.val 3,x.val 4}}

theorem triple_data (x : Tup 5 M) : (triples x).card = 3 ∧
    triples x ⊆ powersetCard 3 univ := by
  have h01 := x.property (by decide : (0:Fin 5) < 1)
  have h12 := x.property (by decide : (1:Fin 5) < 2)
  have h23 := x.property (by decide : (2:Fin 5) < 3)
  have h34 := x.property (by decide : (3:Fin 5) < 4)
  constructor
  · refine card_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩
    · intro h
      have h' := h ▸ (show x.val 0 ∈ ({x.val 0,x.val 1,x.val 2}:Triple M) by simp)
      simp at h'; omega
    · intro h
      have h' := h ▸ (show x.val 0 ∈ ({x.val 0,x.val 1,x.val 2}:Triple M) by simp)
      simp at h'; omega
    · intro h
      have h' := h ▸ (show x.val 1 ∈ ({x.val 1,x.val 2,x.val 3}:Triple M) by simp)
      simp at h'; omega
  · intro p hp
    rw [mem_powersetCard]
    refine ⟨subset_univ _,?_⟩
    simp [triples] at hp
    rcases hp with rfl|rfl|rfl <;> apply card_eq_three.mpr <;>
      refine ⟨_,_,_,?_,?_,?_,rfl⟩ <;> omega

theorem middle_mem (x : Tup 5 M) (p : Triple M) (hp : p ∈ triples x) : x.val 2 ∈ p := by
  simp [triples] at hp
  rcases hp with rfl|rfl|rfl <;> simp

theorem shared_upper (x y : Tup 5 M) (h : ¬ Disjoint (triples x) (triples y))
    (hle : x.val 2 ≤ y.val 2) : y.val 2 ∈ ({x.val 2,x.val 3,x.val 4} : Finset _) := by
  obtain ⟨p,hx,hy⟩ := not_disjoint_iff.mp h
  have hm := middle_mem y p hy
  have h01 := x.property (by decide : (0:Fin 5) < 1)
  have h12 := x.property (by decide : (1:Fin 5) < 2)
  simp [triples] at hx
  rcases hx with rfl|rfl|rfl <;> simp at hm ⊢ <;> grind

theorem shift_diff {x y : Tup 5 M} (h : Shift x y) :
    (diffSet (triples x) (triples y)).card ≤ 2 := by
  have H : diffSet (triples x) (triples y) ⊆
      {{x.val 0,x.val 1,x.val 2},{y.val 2,y.val 3,y.val 4}} := by
    intro p hp
    rw [mem_diffSet] at hp
    simp only [triples,h.2 1 0 rfl,h.2 2 1 rfl,h.2 3 2 rfl,h.2 4 3 rfl,
      mem_insert,mem_singleton] at hp ⊢
    grind
  exact (card_le_card H).trans ((card_insert_le _ _).trans (by simp))

end Shift

section Embedding

variable {k r t b m l : ℕ} {A Y : Type}

variable {M : ℕ}

theorem layout_exists (hb : 1 ≤ b) (ht : b ≤ t) (V : Finset A)
    (hk : t*V.card+(b-1) ≤ k) : ∃ e, Layout k b t e V := by
  let e (p : A) := if h : p ∈ V then (Fintype.equivFin ↥V ⟨p,h⟩).val else 0
  refine ⟨e,hb,ht,?_,?_⟩
  · intro p hp
    have h : e p < V.card := by
      simpa [e,hp] using (Fintype.equivFin ↥V ⟨p,hp⟩).isLt
    have h' := Nat.mul_le_mul_right t h
    rw [Nat.succ_mul,Nat.mul_comm V.card] at h'
    omega
  · intro x hx y hy he
    have hx' : x ∈ V := hx
    have hy' : y ∈ V := hy
    simp only [e,dite_eq_left hx',dite_eq_left hy'] at he
    exact congrArg Subtype.val ((Fintype.equivFin ↥V).injective (Fin.ext he))

theorem middle_le_of_eq (x y : Tup 5 M) (he : triples x = triples y) : x.val 2 ≤ y.val 2 := by
  have hm := middle_mem x {y.val 0,y.val 1,y.val 2} (by rw [he]; simp [triples])
  have h01 := y.property (by decide : (0:Fin 5) < 1)
  have h12 := y.property (by decide : (1:Fin 5) < 2)
  simp at hm; omega

def middleColor (w : Tup 5 M → A) (u : A) : Option (Fin M) :=
  if h : ∃ x, w x = u then some (h.choose.val 2) else none

theorem middle_label {w : Tup 5 M → A} (hw : ∀ x y, w x = w y → triples x = triples y)
    (x : Tup 5 M) : middleColor w (w x) = some (x.val 2) := by
  unfold middleColor
  split
  · rename_i h
    have e := hw h.choose x h.choose_spec
    rw [le_antisymm (middle_le_of_eq _ _ e) (middle_le_of_eq _ _ e.symm)]
  · rename_i h
    exact (h ⟨x,rfl⟩).elim

theorem middle_local [Fintype A] {w : Tup 5 M → Fin k → A}
    (hw : ∀ x y, dist b (w x) (w y) ≤ 4*t → ¬ Disjoint (triples x) (triples y))
    (hl : 4 ≤ l) : Local (middleColor w) b t l := by
  intro u
  let : DecidableEq (Option (Fin M)) := Classical.typeDecidableEq _
  let S := univ.filter fun x : Tup 5 M => dist b u (w x) ≤ 2*t
  have h (v : Fin k → A) (hv : v ∈ ball u b (2*t)) :
      middleColor w v = none ∨ ∃ x ∈ S, middleColor w v = some (x.val 2) := by
    unfold middleColor
    split
    · rename_i hx
      exact Or.inr ⟨hx.choose,mem_filter.mpr ⟨mem_univ _,by
        rw [hx.choose_spec]; exact (mem_filter.mp hv).2⟩,rfl⟩
    · exact Or.inl rfl
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image S (fun y => y.val 2) hs
    let V : Finset (Option (Fin M)) := {none,some (x.val 2),some (x.val 3),some (x.val 4)}
    have H : (ball u b (2*t)).image (middleColor w) ⊆ V := by
      intro c hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      rcases h v hv with he|⟨y,hy,he⟩
      · simp [V,he]
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      have h3 := dist_triangle b (w x) u (w y)
      rw [dist_symm b (w x) u] at h3
      have h4 := shared_upper x y (hw x y (by omega)) (hmin y hy)
      simpa [V,he] using h4
    exact (card_le_card H).trans ((card_insert_le _ _).trans
      ((Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))).trans hl))
  · have H : (ball u b (2*t)).image (middleColor w) ⊆ {none} := by
      intro c hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      rcases h v hv with he|⟨y,hy,_⟩
      · exact mem_singleton.mpr he
      · exact (hs ⟨y,hy⟩).elim
    exact (card_le_card H).trans (by rw [card_singleton]; omega)

theorem shift_lift [Fintype A] [Nonempty A] {f : (Fin k → A) → Y} (hf : Local f b t l)
    (hb : 1 ≤ b) (hk : b ≤ k) (ht : b ≤ 2*t)
    (w : Tup 5 M → Fin k → A) (hw : ∀ x y, Shift x y → interior f b t (w x) (w y)) :
    shiftChi 5 M ≤ X A k b t l ∧ shiftChi 5 M ≤ Fintype.card A ^ R A k b t l := by
  have H : shiftChi 5 M ≤ chrom (interior f b t) := by
    obtain ⟨c,hc⟩ := chrom_attain (R := interior f b t) (fun _ h => h.1.1 rfl)
    exact (chrom_le (c ∘ w) (fun _ _ he => hc _ _ (hw _ _ he))).trans (Fintype.card_fin _).le
  obtain ⟨c,hc⟩ := chi_attain f b t
  have h1 : shiftChi 5 M ≤ chi f b t := by
    refine (chrom_le (c ∘ w) ?_).trans (Fintype.card_fin _).le
    intro x y h
    exact hc _ _ (hw x y h).1.1 (hw x y h).1.2
  have h2 := H.trans ((le_max_right _ _).trans (converse f hb hk ht).2)
  exact ⟨h1.trans (chi_le_X hf),h2.trans
    (Nat.pow_le_pow_right Fintype.card_pos (red_le_R hb hf))⟩

theorem diff_disjoint {S T : Finset A} (h : Disjoint S T) :
    (diffSet S T).card = S.card + T.card := by
  rw [diffSet,sdiff_eq_self_of_disjoint h,sdiff_eq_self_of_disjoint h.symm,card_union_of_disjoint h]

theorem narrow_finite [Fintype A] [Nontrivial A] (hb : 1 ≤ b) (ht : b ≤ t)
    (hM : 5 ≤ M) (hk : t*M.choose 3+(b-1) ≤ k) (hl : 4 ≤ l) :
    shiftChi 5 M ≤ X A k b t l ∧ shiftChi 5 M ≤ Fintype.card A ^ R A k b t l := by
  let V := powersetCard 3 (univ : Finset (Fin M))
  have hc : V.card = M.choose 3 := by simp [V]
  obtain ⟨e,L⟩ := layout_exists hb ht V (k := k) (by rwa [hc])
  obtain ⟨a,z,haz⟩ := exists_pair_ne A
  let w (x : Tup 5 M) := zonesWord k b t e a z (triples x)
  have hd (x y : Tup 5 M) : dist b (w x) (w y) = (diffSet (triples x) (triples y)).card*t :=
    L.zone_dist (triple_data x).2 (triple_data y).2 haz
  have he (x y : Tup 5 M) (h : w x = w y) : triples x = triples y := by
    have H := hd x y
    rw [h,refl_dist] at H
    have hz : diffSet (triples x) (triples y) = ∅ := card_eq_zero.mp
      ((Nat.mul_eq_zero.mp H.symm).resolve_right (by omega))
    ext p
    have h0 : p ∉ diffSet (triples x) (triples y) := by simp [hz]
    rw [mem_diffSet] at h0; tauto
  have hlocal : Local (middleColor w) b t l := by
    apply middle_local _ hl
    intro x y hd' dis
    rw [hd,diff_disjoint dis,(triple_data x).1,(triple_data y).1] at hd'
    omega
  have hpos : 0 < M.choose 3 := Nat.choose_pos (by omega)
  have hk' := Nat.mul_le_mul_left t hpos
  refine shift_lift hlocal hb (by omega) (by omega) w ?_
  intro x y h
  have hf : middleColor w (w x) ≠ middleColor w (w y) := by
    rw [middle_label he,middle_label he]
    exact fun e => (h.1 2).ne (Option.some.inj e)
  exact ⟨⟨hf,(hd x y).trans_le (Nat.mul_le_mul_right _ (shift_diff h))⟩,
    le_trans (by omega : b ≤ 2*b-1) (L.zone_wrap (triple_data x).2 (triple_data y).2 haz
      (fun e => hf (congrArg (middleColor w) e)))⟩

end Embedding

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
