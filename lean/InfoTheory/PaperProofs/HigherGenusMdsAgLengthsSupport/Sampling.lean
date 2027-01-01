module
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling
open Finset Function
open scoped Classical
noncomputable section
variable {V X J : Type*} [Fintype V] [Fintype X] [Fintype J] [AddCommGroup J]
  {q C : ℕ}

def hits {A : Type*} [Fintype A] (p : A → Prop) := (univ.filter p).card

lemma hits_sum {A : Type*} [Fintype A] (p : A → Prop) :
    hits p = ∑ a, if p a then 1 else 0 := by simp [hits]

lemma sum_product {A B : Type*} [Fintype A] [Fintype B] (p : A × B → Prop) :
    hits p = ∑ a, hits (fun b => p (a,b)) := by
  simp only [hits_sum,Fintype.sum_prod_type]

lemma first_coord {A B : Type*} [Fintype A] [Fintype B] (p : A → Prop) :
    hits (fun z : A × B => p z.1) = Fintype.card B * hits p := by
  rw [sum_product,hits_sum p,mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases h : p a <;> simp [hits,h]

/-- At most one label at index i, conditional on the others. Swapping
the i-th label with an independent point preserves counting measure. -/
lemma one_label (p : (V → X) → Prop) (i : V)
    (hp : ∀ f a b, p (update f i a) → p (update f i b) → a = b) :
    Fintype.card X * hits p ≤ Fintype.card (V → X) := by
  let s : (V → X) × X → (V → X) × X := fun z => (update z.1 i z.2,z.1 i)
  have hi : Involutive s := by rintro ⟨f,x⟩; simp [s, update_idem]
  let e : (V → X) × X ≃ (V → X) × X := ⟨s,s,hi,hi⟩
  have he : hits (fun z : (V → X) × X => p (update z.1 i z.2)) =
      hits (fun z : (V → X) × X => p z.1) := by
    rw [hits_sum,hits_sum]
    exact Equiv.sum_comp e (fun z => if p z.1 then (1:ℕ) else 0)
  rw [first_coord p, sum_product] at he
  rw [← he]
  have h1 (f : V → X) : hits (fun x => p (update f i x)) ≤ 1 :=
    card_le_one.mpr fun a ha b hb => hp f a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  simpa using sum_le_sum (s := univ) (fun f _ => h1 f)

def total (x : X → J) (S : Finset V) (f : V → X) := ∑ i ∈ S, x (f i)

omit [Fintype J] in
lemma collision (x : X ↪ J) (S T : Finset V) (i : V) (hi : i ∈ S) (ht : i ∉ T) :
    Fintype.card X * hits (fun f => total x S f = total x T f) ≤ Fintype.card (V → X) := by
  apply one_label _ i
  intro f a b ha hb
  have h (a : X) : total x S (update f i a) = x a + total x (S.erase i) f := by
    unfold total
    rw [← add_sum_erase _ _ hi, update_self]
    congr 1
    exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  have h' (a : X) : total x T (update f i a) = total x T f :=
    sum_congr rfl fun j hj => by rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  rw [h, h'] at ha hb
  exact x.injective (add_right_cancel (ha.trans hb.symm))

def bad (theta : Finset J) (x : X → J) (S : Finset V) (z : (V → X) × J) :=
  z.2 - total x S z.1 ∈ theta

structure Sparse (theta : Finset J) (q C : ℕ) : Prop where
  density : q * theta.card ≤ C * Fintype.card J
  transverse : ∀ δ : J, δ ≠ 0 →
    q^2*(theta.filter fun a => a+δ ∈ theta).card ≤ C*Fintype.card J

lemma translated (theta : Finset J) (a : J) :
    hits (fun b => b-a ∈ theta) = theta.card := by
  have h := Equiv.sum_comp (Equiv.subRight a) (fun b => if b ∈ theta then (1:ℕ) else 0)
  simp at h
  unfold hits
  convert h using 1
  congr! 6

lemma single {theta : Finset J} (h : Sparse theta q C) (x : X → J) (S : Finset V) :
    q * hits (bad theta x S) ≤ C*Fintype.card ((V → X) × J) := by
  simp only [sum_product,bad,translated,sum_const,card_univ,smul_eq_mul,Fintype.card_prod]
  calc
    _ = Fintype.card (V → X)*(q*theta.card) := by ring
    _ ≤ Fintype.card (V → X)*(C*Fintype.card J) := Nat.mul_le_mul_left _ h.density
    _ = _ := by ring

lemma pair_shift {theta : Finset J} (h : Sparse theta q C) (a b : J) :
    q^2 * hits (fun j => j-a ∈ theta ∧ j-b ∈ theta) ≤
      C*Fintype.card J + (if a=b then q*C*Fintype.card J else 0) := by
  by_cases he : a = b
  · subst b
    simp only [and_self,translated,ite_true,sq,mul_assoc]
    exact (Nat.mul_le_mul_left q h.density).trans (Nat.le_add_left _ _)
  rw [ite_eq_right he,add_zero]
  have hu : hits (fun j => j-a ∈ theta ∧ j-b ∈ theta) =
      (theta.filter fun t => t+(a-b) ∈ theta).card := by
    rw [← translated _ a]
    congr 1
    funext j
    simp [show j-a+(a-b) = j-b by abel]
  rw [hu]
  exact h.transverse _ (sub_ne_zero.mpr he)

lemma pair {theta : Finset J} (h : Sparse theta q C) (x : X ↪ J)
    (hq : q ≤ 2*Fintype.card X) (S T : Finset V) (i : V) (hi : i ∈ S) (ht : i ∉ T) :
    q^2 * hits (fun z => bad theta x S z ∧ bad theta x T z) ≤
      3*C*Fintype.card ((V → X) × J) := by
  rw [sum_product,mul_sum]
  refine (sum_le_sum (fun f _ => pair_shift h (total x S f) (total x T f))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul,
    Fintype.card_prod]
  let A := hits (fun f => total x S f = total x T f)
  change Fintype.card (V → X)*(C*_) + A*(q*C*Fintype.card J) ≤ _
  have ha : q*A ≤ 2*Fintype.card (V → X) :=
    (Nat.mul_le_mul_right A hq).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (collision x S T i hi ht))
  nlinarith [Nat.mul_le_mul_right (C*Fintype.card J) ha]

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling
open Finset Function
open scoped Classical
noncomputable section
variable {V X J : Type*} [Fintype V] [Fintype X] [Fintype J] [AddCommGroup J]
  {m h q C : ℕ}

def pairs (V : Type*) [Fintype V] (h : ℕ) : Finset (Finset V × Finset V) :=
  let E := powersetCard (h+1) (univ : Finset V)
  (E ×ˢ E).filter fun z => z.1 ≠ z.2 ∧ 2 ≤ (z.1 ∩ z.2).card

def mult (h : ℕ) := 2^(2*h)*2^(2*h)

lemma pair_count (hm : 2*h ≤ Fintype.card V) :
    (pairs V h).card ≤ Fintype.card V^(2*h)*mult h := by
  let A := powersetCard (2*h) (univ : Finset V)
  have hs : pairs V h ⊆ A.biUnion (fun T => T.powerset ×ˢ T.powerset) := by
    rintro ⟨S,T⟩ hu
    obtain ⟨he,_,hi⟩ := mem_filter.mp hu
    obtain ⟨hs,ht⟩ := mem_product.mp he
    have h1 : S.card = h+1 := (mem_powersetCard.mp hs).2
    have h2 : T.card = h+1 := (mem_powersetCard.mp ht).2
    change 2 ≤ (S ∩ T).card at hi
    have h3 := card_union_add_card_inter S T
    obtain ⟨U,hu,hu',hU⟩ := exists_subsuperset_card_eq (subset_univ (S ∪ T))
      (show (S ∪ T).card ≤ 2*h by omega) (by simpa using hm)
    exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨hu',hU⟩,mem_product.mpr
      ⟨mem_powerset.mpr (subset_union_left.trans hu),mem_powerset.mpr (subset_union_right.trans hu)⟩⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  calc
    _ = ∑ _ ∈ A, mult h := sum_congr rfl fun T hT => by
      rw [card_product,card_powerset,(mem_powersetCard.mp hT).2]; rfl
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      unfold A
      rw [card_powersetCard,card_univ]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

lemma count_events {I W : Type*} [Fintype W] (A : Finset I) (p : I → W → Prop)
    (a b : ℕ) (hp : ∀ i ∈ A, a * hits (p i) ≤ b) :
    a * ∑ w, (A.filter fun i => p i w).card ≤ A.card*b := by
  have he (w : W) : (A.filter fun i => p i w).card =
      ∑ i ∈ A, if p i w then 1 else 0 := by simp
  simp_rw [he]
  rw [sum_comm,mul_sum]
  simp_rw [← hits_sum]
  simpa using sum_le_sum hp

def conflicts (h : ℕ) (theta : Finset J) (x : X ↪ J) (z : (V → X) × J) :=
  (pairs V h).filter fun u => bad theta x u.1 z ∧ bad theta x u.2 z

def edges (h : ℕ) (theta : Finset J) (x : X ↪ J) (z : (V → X) × J) :=
  (powersetCard (h+1) (univ : Finset V)).filter fun S => bad theta x S z

def repeats (z : (V → X) × J) :=
  (univ.filter fun u : V × V => u.1 ≠ u.2).filter fun u => z.1 u.1 = z.1 u.2

lemma count_conflicts {theta : Finset J} (s : Sparse theta q C) (x : X ↪ J)
    (hq : q ≤ 2*Fintype.card X) (hm : 2*h ≤ Fintype.card V) :
    q^2 * ∑ z : (V → X) × J, (conflicts h theta x z).card ≤
      Fintype.card V^(2*h)*mult h * (3*C*Fintype.card ((V → X) × J)) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (pair_count hm))
  unfold conflicts
  convert count_events (pairs V h) (fun u z => bad theta x u.1 z ∧ bad theta x u.2 z) (q^2) (3*C*Fintype.card ((V → X) × J)) ?_ using 1
  · congr! 6
  rintro ⟨S,T⟩ hu
  obtain ⟨he,hne,_⟩ := mem_filter.mp hu
  obtain ⟨hs,ht⟩ := mem_product.mp he
  have hn : ¬ S ⊆ T := fun hh => hne (eq_of_subset_of_card_le hh
    ((mem_powersetCard.mp ht).2.trans (mem_powersetCard.mp hs).2.symm).le)
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn
  exact pair s x hq S T i hi hi'

lemma count_edges {theta : Finset J} (s : Sparse theta q C) (x : X ↪ J) :
    q * ∑ z : (V → X) × J, (edges h theta x z).card ≤
      Fintype.card V^(h+1)*(C*Fintype.card ((V → X) × J)) := by
  have he : (powersetCard (h+1) (univ : Finset V)).card ≤ Fintype.card V^(h+1) := by
    rw [card_powersetCard,card_univ]; exact Nat.choose_le_pow _ _
  refine le_trans ?_ (Nat.mul_le_mul_right _ he)
  unfold edges
  exact count_events _ (fun S => bad theta x S) _ _ (fun S _ => single s x S)

omit [AddCommGroup J] in
lemma count_repeats (hq : q ≤ 2*Fintype.card X) :
    q * ∑ z : (V → X) × J, (repeats z).card ≤
      Fintype.card V^2*(2*Fintype.card ((V → X) × J)) := by
  have he : (univ.filter fun u : V × V => u.1 ≠ u.2).card ≤ Fintype.card V^2 := by
    simpa [sq] using card_filter_le (univ : Finset (V × V)) (fun u => u.1 ≠ u.2)
  refine le_trans ?_ (Nat.mul_le_mul_right _ he)
  unfold repeats
  apply count_events
  rintro ⟨i,j⟩ hu
  have hn : j ≠ i := Ne.symm (mem_filter.mp hu).2
  have h := one_label (X := X) (fun f : V → X => f i = f j) i (by
    intro f a b ha hb
    simp [update_of_ne hn] at ha hb
    exact ha.trans hb.symm)
  rw [first_coord (fun f : V → X => f i = f j),Fintype.card_prod]
  calc
    _ ≤ 2*Fintype.card X * (Fintype.card J*hits (fun f : V → X => f i = f j)) :=
      Nat.mul_le_mul_right _ hq
    _ = 2*(Fintype.card X*hits (fun f : V → X => f i = f j)*Fintype.card J) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

/-- Conditions ensuring the expected number of repeat and overlap deletions
is at most one quarter the number of indices. -/
structure Scale (h m q C : ℕ) : Prop where
  positive : 1 ≤ m
  big : 2*h ≤ m
  enough : 16*m ≤ q
  spare : 24*C*mult h*m^(2*h) ≤ m*q^2
  coeff : 1 ≤ C

lemma weighted {N D P E : ℕ} (s : Scale h m q C)
    (hd : q * D ≤ m^2*(2*N)) (hp : q^2 * P ≤ m^(2*h)*mult h * (3*C*N))
    (he : q * E ≤ m^(h+1)*(C*N)) :
    4*C*m^h*(D+P) + q*E ≤ N*(2*C*m^(h+1)) := by
  have hq : 0 < q := by have := s.positive; have := s.enough; omega
  have hd' : 8*D ≤ m*N := by
    apply Nat.le_of_mul_le_mul_left _ hq
    nlinarith [Nat.mul_le_mul_right (m*N) s.enough]
  have hp' : 8*P ≤ m*N := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hq 2)
    nlinarith [Nat.mul_le_mul_right N s.spare]
  have hd'' : 4*(D+P) ≤ m*N := by omega
  rw [pow_succ] at he ⊢
  nlinarith [Nat.mul_le_mul_right (C*m^h) hd'']

lemma select [Nonempty X] {theta : Finset J} (s : Sparse theta q C) (x : X ↪ J)
    (hq : q ≤ 2*Fintype.card X) (sc : Scale h (Fintype.card V) q C) :
    ∃ z : (V → X) × J, 2*((repeats z).card+(conflicts h theta x z).card) ≤ Fintype.card V ∧
      q*(edges h theta x z).card ≤ 2*C*Fintype.card V^(h+1) := by
  let W := (V → X) × J
  let m := Fintype.card V
  let cost (z : W) := 4*C*m^h*((repeats z).card+(conflicts h theta x z).card) +
    q*(edges h theta x z).card
  have he : ∑ z, cost z ≤ ∑ _z : W, 2*C*m^(h+1) := by
    unfold cost
    rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
    exact weighted sc (count_repeats hq) (count_conflicts s x hq sc.big) (count_edges s x)
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty he
  unfold cost at hz
  refine ⟨z,?_,(Nat.le_add_left _ _).trans hz⟩
  have hm : 0 < m := sc.positive
  have hc : 0 < C := sc.coeff
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*C*m^h by positivity)
  rw [pow_succ] at hz
  nlinarith

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling
open Finset Function
open scoped Classical
noncomputable section
variable {V X J : Type*} [Fintype V] [Nonempty V] [Fintype X] [Fintype J] [AddCommGroup J]
  {m h q C : ℕ}

structure Linear (A : Finset V) (E : Finset (Finset V)) (h : ℕ) : Prop where
  uniform : ∀ S ∈ E, S ⊆ A ∧ S.card = h+1
  linear : ∀ S ∈ E, ∀ T ∈ E, S ≠ T → (S ∩ T).card ≤ 1

def Free (A : Finset V) (E : Finset (Finset V)) (B : Finset V) :=
  B ⊆ A ∧ ∀ S ∈ E, ¬ S ⊆ B

def removeFrom (S : Finset V) : V :=
  if h : S.Nonempty then h.choose else Classical.arbitrary V

omit [Fintype V] in
lemma remove_mem (S : Finset V) (hs : S.Nonempty) : removeFrom S ∈ S := by
  rw [removeFrom,dite_eq_left hs]
  exact hs.choose_spec

omit [Fintype X] [Fintype J] in
/-- Delete an index for each collision and one index from the first
edge in each offending pair. -/
theorem delete {theta : Finset J} {x : X ↪ J} (z : (V → X) × J)
    (hd : 2*((repeats z).card+(conflicts h theta x z).card) ≤ Fintype.card V) :
    ∃ A E, Fintype.card V ≤ 2*A.card ∧ E ⊆ edges h theta x z ∧
      Linear A E h ∧ Set.InjOn z.1 A ∧
      (∀ S ⊆ A, S.card = h+1 → bad theta x S z → S ∈ E) := by
  let U := (repeats z).image Prod.fst ∪ (conflicts h theta x z).image (fun u => removeFrom u.1)
  let A := univ \ U
  let E := (edges h theta x z).filter fun S => S ⊆ A
  have hu : U.card ≤ (repeats z).card+(conflicts h theta x z).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have ha : Fintype.card V ≤ 2*A.card := by
    unfold A; rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega
  have hs (S : Finset V) (he : S ∈ E) :
      S ⊆ A ∧ S.card = h+1 ∧ bad theta x S z := by
    obtain ⟨hh,hA⟩ := mem_filter.mp he
    obtain ⟨hc,hb⟩ := mem_filter.mp hh
    exact ⟨hA,(mem_powersetCard.mp hc).2,hb⟩
  refine ⟨A,E,ha,filter_subset _ _,⟨fun S he => ⟨(hs S he).1,(hs S he).2.1⟩,?_⟩,?_,?_⟩
  · intro S hS T hT hne
    by_contra! hi
    obtain ⟨ha',hc,hb⟩ := hs S hS
    obtain ⟨_,hc',hb'⟩ := hs T hT
    have hbad : (S,T) ∈ conflicts h theta x z := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,mem_powersetCard.mpr ⟨subset_univ _,hc'⟩⟩,
        hne,hi⟩,hb,hb'⟩
    have hp := ha' (remove_mem S (card_pos.mp (by omega)))
    exact (mem_sdiff.mp hp).2 (mem_union_right _ (mem_image_of_mem _ hbad))
  · intro i hi j _ he
    by_contra hne
    have hr : (i,j) ∈ repeats z := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hne⟩,he⟩
    exact (mem_sdiff.mp hi).2 (mem_union_left _ (mem_image_of_mem _ hr))
  intro S hS hc hb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hb⟩,hS⟩

/-- A uniform bound at small average degree. Choose a coloring, delete
one point per monochromatic edge and take the largest color class. -/
lemma colors {A : Finset V} {E : Finset (Finset V)} (D : Linear A E h)
    (hh : 1 ≤ h) {r : ℕ} (hr : 1 ≤ r) (he : 2*E.card ≤ r*A.card) :
    ∃ B, Free A E B ∧ A.card ≤ 2*r*B.card := by
  let : NeZero r := ⟨by omega⟩
  let W := V → Fin r
  let mono (S : Finset V) (f : W) := ∀ i ∈ S, ∀ j ∈ S, f i = f j
  let L (f : W) := E.filter fun S => mono S f
  have h1 : r * ∑ f, (L f).card ≤ E.card*Fintype.card W := by
    unfold L
    convert count_events E mono r (Fintype.card W) ?_ using 1
    · congr! 6
    intro S hs
    have hc := (D.uniform S hs).2
    obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (show 1 < S.card by omega)
    conv_lhs => lhs; rw [← Fintype.card_fin r]
    apply one_label _ i
    intro f a b ha hb
    have h2 := ha i hi j hj
    have h3 := hb i hi j hj
    simp only [update_self,update_of_ne hne.symm] at h2 h3
    exact h2.trans h3.symm
  have h2 : ∑ f, 2*(L f).card ≤ ∑ _f : W, A.card := by
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul]
    apply Nat.le_of_mul_le_mul_left _ hr
    nlinarith [Nat.mul_le_mul_right (Fintype.card W) he]
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty h2
  let U := A \ (L f).image removeFrom
  have h3 : A.card ≤ 2*U.card := by
    have hi := card_image_le (f := removeFrom) (s := L f)
    have hu : A.card ≤ U.card + ((L f).image removeFrom).card :=
      (card_le_card (show A ⊆ U ∪ (L f).image removeFrom by
        intro i hi'; by_cases h : i ∈ (L f).image removeFrom
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_sdiff.mpr ⟨hi',h⟩))).trans (card_union_le _ _)
    omega
  let B (i : Fin r) := U.filter fun j => f j = i
  have h4 : ∑ _i : Fin r, U.card ≤ ∑ i : Fin r, r*(B i).card := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
    exact le_of_eq (congrArg (r*·) (card_eq_sum_card_fiberwise
      (f := f) (s := U) (t := univ) (fun i _ => mem_univ _)))
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty h4
  refine ⟨B i,⟨fun j hj => (mem_sdiff.mp (mem_filter.mp hj).1).1,?_⟩,by
    rw [mul_assoc]; exact h3.trans (Nat.mul_le_mul_left _ hi)⟩
  intro S hs hb
  have hm : S ∈ L f := mem_filter.mpr ⟨hs,fun j hj k hk =>
    (mem_filter.mp (hb hj)).2.trans (mem_filter.mp (hb hk)).2.symm⟩
  have hc := (D.uniform S hs).2
  have hx := hb (remove_mem S (card_pos.mp (by omega)))
  exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_image_of_mem _ hm)

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Sampling
