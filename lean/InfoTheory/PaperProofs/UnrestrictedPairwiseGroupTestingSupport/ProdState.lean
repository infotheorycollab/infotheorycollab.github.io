import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma1

/-!
# Block-product states

A state of the schedules of Section IV: fresh items, independent positive pairs and at most one
positive triple (plus known zeros and forced ones). We describe it intrinsically through full
fibres: a fresh coordinate can be flipped freely, a pair has all three positive patterns, and a
triple is a set with three fresh coordinates conditioned on their OR.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

/-- Every word of `S` may flip coordinate `i`. -/
def FreshIn (S : Finset (Word n)) (i : Fin n) : Prop := ∀ x ∈ S, fullS S i x

/-- A positive pair with full fibres. -/
def PairIn (S : Finset (Word n)) (c d : Fin n) : Prop :=
  c ≠ d ∧ (∀ x ∈ S, x c = true ∨ x d = true) ∧ ∀ x ∈ S, fullP S c d x

/-- A positive triple: three fresh coordinates of a closed set, conditioned on their OR. -/
def TripleIn (S : Finset (Word n)) (Tr : Finset (Fin n)) : Prop :=
  Tr.card = 3 ∧ ∃ S', Closed S' ∧ (∀ i ∈ Tr, FreshIn S' i) ∧ S = posS S' Tr

/-- Members of the pair blocks. -/
def mem2 (Pr : Finset (Fin n × Fin n)) : Finset (Fin n) := Pr.biUnion fun e => {e.1, e.2}

lemma mem_mem2 {Pr : Finset (Fin n × Fin n)} {i : Fin n} :
    i ∈ mem2 Pr ↔ ∃ e ∈ Pr, i = e.1 ∨ i = e.2 := by
  simp [mem2]

lemma mem2_insert (e : Fin n × Fin n) (Pr : Finset (Fin n × Fin n)) :
    mem2 (insert e Pr) = {e.1, e.2} ∪ mem2 Pr := by
  simp [mem2, biUnion_insert]

lemma mem2_mono {Pr Pr' : Finset (Fin n × Fin n)} (h : Pr' ⊆ Pr) : mem2 Pr' ⊆ mem2 Pr :=
  biUnion_subset_biUnion_of_subset_left _ h

lemma left_mem2 {Pr : Finset (Fin n × Fin n)} {e : Fin n × Fin n} (he : e ∈ Pr) : e.1 ∈ mem2 Pr :=
  mem_mem2.2 ⟨e, he, Or.inl rfl⟩

lemma right_mem2 {Pr : Finset (Fin n × Fin n)} {e : Fin n × Fin n} (he : e ∈ Pr) : e.2 ∈ mem2 Pr :=
  mem_mem2.2 ⟨e, he, Or.inr rfl⟩

/-- A block-product state with fresh set `Fr`, pairs `Pr` and triple `Tr` (empty or of size 3). -/
structure IsPS (S : Finset (Word n)) (Fr : Finset (Fin n)) (Pr : Finset (Fin n × Fin n))
    (Tr : Finset (Fin n)) : Prop where
  closed : Closed S
  fresh : ∀ i ∈ Fr, FreshIn S i
  pairs : ∀ e ∈ Pr, PairIn S e.1 e.2
  triple : Tr = ∅ ∨ TripleIn S Tr
  disjP : (Pr : Set (Fin n × Fin n)).PairwiseDisjoint fun e => ({e.1, e.2} : Finset (Fin n))
  disjFP : Disjoint Fr (mem2 Pr)
  disjFT : Disjoint Fr Tr
  disjPT : Disjoint (mem2 Pr) Tr
  cover : ∀ i ∈ act S, i ∈ Fr ∨ i ∈ mem2 Pr ∨ i ∈ Tr ∨ ∀ x ∈ S, x i = true

/-! ### Independence of pool events -/

lemma indep_neg {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) :
    IndepOf (fun x : Word n => ∀ l ∈ T, x l = false) i := by
  intro x b
  have hoff : ∀ l ∈ T, Function.update x i b l = x l := fun l hl =>
    Function.update_of_ne (fun e : l = i => hi (e ▸ hl)) _ _
  constructor
  · intro h l hl; rw [← hoff l hl]; exact h l hl
  · intro h l hl; rw [hoff l hl]; exact h l hl

lemma indep_pos {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) :
    IndepOf (fun x : Word n => ∃ l ∈ T, x l = true) i := by
  intro x b
  have hoff : ∀ l ∈ T, Function.update x i b l = x l := fun l hl =>
    Function.update_of_ne (fun e : l = i => hi (e ▸ hl)) _ _
  constructor
  · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [← hoff l hl]; exact h⟩
  · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [hoff l hl]; exact h⟩

lemma FreshIn.filter {S : Finset (Word n)} {i : Fin n} (h : FreshIn S i) (P : Word n → Prop)
    [DecidablePred P] (hP : IndepOf P i) : FreshIn (S.filter P) i := by
  intro x hx
  obtain ⟨hxS, hPx⟩ := mem_filter.1 hx
  obtain ⟨h0, h1⟩ := h x hxS
  exact ⟨mem_filter.2 ⟨h0, (hP x false).2 hPx⟩, mem_filter.2 ⟨h1, (hP x true).2 hPx⟩⟩

lemma indep_upd2 {P : Word n → Prop} {c d : Fin n} (hc : IndepOf P c) (hd : IndepOf P d)
    (x : Word n) (a b : Bool) : P (upd2 x c d a b) ↔ P x := by
  unfold upd2; rw [hd, hc]

lemma PairIn.filter {S : Finset (Word n)} {c d : Fin n} (h : PairIn S c d) (P : Word n → Prop)
    [DecidablePred P] (hc : IndepOf P c) (hd : IndepOf P d) : PairIn (S.filter P) c d := by
  obtain ⟨hcd, hor, hfull⟩ := h
  refine ⟨hcd, fun x hx => hor x (mem_filter.1 hx).1, fun x hx => ?_⟩
  obtain ⟨hxS, hPx⟩ := mem_filter.1 hx
  obtain ⟨h1, h2, h3⟩ := hfull x hxS
  exact ⟨mem_filter.2 ⟨h1, (indep_upd2 hc hd x _ _).2 hPx⟩,
    mem_filter.2 ⟨h2, (indep_upd2 hc hd x _ _).2 hPx⟩,
    mem_filter.2 ⟨h3, (indep_upd2 hc hd x _ _).2 hPx⟩⟩

lemma PairIn.symm {S : Finset (Word n)} {c d : Fin n} (h : PairIn S c d) : PairIn S d c := by
  obtain ⟨hcd, hor, hfull⟩ := h
  refine ⟨hcd.symm, fun x hx => (hor x hx).symm, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hfull x hx
  refine ⟨?_, ?_, ?_⟩
  · rw [← upd2_swap hcd]; exact h2
  · rw [← upd2_swap hcd]; exact h1
  · rw [← upd2_swap hcd]; exact h3

lemma negS_eq_filter (S : Finset (Word n)) (T : Finset (Fin n)) :
    negS S T = S.filter fun x => ∀ l ∈ T, x l = false := rfl

lemma posS_eq_filter (S : Finset (Word n)) (T : Finset (Fin n)) :
    posS S T = S.filter fun x => ∃ l ∈ T, x l = true := rfl

lemma TripleIn.neg {S : Finset (Word n)} {Tr T : Finset (Fin n)} (h : TripleIn S Tr)
    (hT : Disjoint T Tr) : TripleIn (negS S T) Tr := by
  obtain ⟨hc, S', hS', hf, rfl⟩ := h
  refine ⟨hc, negS S' T, closed_negS hS' T, fun i hi =>
    (hf i hi).filter _ (indep_neg (Finset.disjoint_right.1 hT hi)), ?_⟩
  ext x; simp only [mem_negS, mem_posS]; tauto

lemma TripleIn.pos {S : Finset (Word n)} {Tr T : Finset (Fin n)} (h : TripleIn S Tr)
    (hT : Disjoint T Tr) : TripleIn (posS S T) Tr := by
  obtain ⟨hc, S', hS', hf, rfl⟩ := h
  refine ⟨hc, posS S' T, closed_posS hS' T, fun i hi =>
    (hf i hi).filter _ (indep_pos (Finset.disjoint_right.1 hT hi)), ?_⟩
  ext x; simp only [mem_posS]; tauto

/-! ### Exact masses -/

section masses
variable {p : ℝ}

lemma eS_eq_zero_of_fresh {S : Finset (Word n)} {i : Fin n} (h : FreshIn S i) : eS p S i = 0 := by
  unfold eS
  rw [filter_false_of_mem (fun x hx => not_not.2 (h x hx))]
  exact W_empty p

lemma eP_eq_zero_of_pair {S : Finset (Word n)} {c d : Fin n} (h : PairIn S c d) :
    eP p S c d = 0 := by
  unfold eP
  rw [filter_false_of_mem (fun x hx => not_not.2 (h.2.2 x hx))]
  exact W_empty p

lemma negS_negS (S : Finset (Word n)) (A B : Finset (Fin n)) :
    negS (negS S A) B = negS S (A ∪ B) := by
  ext x; simp only [mem_negS, mem_union]
  constructor
  · rintro ⟨⟨hx, h1⟩, h2⟩; exact ⟨hx, fun l hl => hl.elim (h1 l) (h2 l)⟩
  · rintro ⟨hx, h⟩; exact ⟨⟨hx, fun l hl => h l (Or.inl hl)⟩, fun l hl => h l (Or.inr hl)⟩

variable (hp0 : 0 < p) (hp1 : p < 1)
include hp0 hp1

lemma fresh_single_mass {S : Finset (Word n)} (hS : Closed S) {i : Fin n} (h : FreshIn S i) :
    W p (negS S {i}) = (1 - p) * W p S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [negS, W]
  have hi : i ∈ act S := mem_act.2 ⟨_, (h x hx).2, by simp⟩
  rw [single_masses hp0 hp1 hS hi, eS_eq_zero_of_fresh h, sub_zero]

lemma fresh_pool_mass {S : Finset (Word n)} (hS : Closed S) :
    ∀ A : Finset (Fin n), (∀ i ∈ A, FreshIn S i) → W p (negS S A) = (1 - p) ^ A.card * W p S := by
  intro A
  induction A using Finset.induction_on with
  | empty => intro _; simp [negS, W]
  | insert a A ha ih =>
    intro hf
    have hA := ih fun i hi => hf i (mem_insert_of_mem hi)
    have e : negS S (insert a A) = negS (negS S A) {a} := by
      rw [negS_negS, insert_eq, union_comm]
    have hfa : FreshIn (negS S A) a := (hf a (mem_insert_self a A)).filter _ (indep_neg ha)
    rw [e, fresh_single_mass hp0 hp1 (closed_negS hS A) hfa, hA, card_insert_of_notMem ha, pow_succ]
    ring

lemma pair_mass {S : Finset (Word n)} (hS : Closed S) {c d : Fin n} (h : PairIn S c d) :
    W p (negS S {c}) = uu p * W p S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [negS, W]
  obtain ⟨hcd, hor, hfull⟩ := h
  have hc : c ∈ act S := mem_act.2 ⟨_, (hfull x hx).2.1, upd2_i hcd x true false⟩
  have hd : d ∈ act S := mem_act.2 ⟨_, (hfull x hx).1, upd2_j x c d false true⟩
  obtain ⟨F, α, β, γ, hF, hα, hβ, hγ, hW, hW0, he, -⟩ :=
    pair_member_masses hp0 hp1 hS hcd hc hd hor
  have h0 : eP p S c d = 0 := eP_eq_zero_of_pair ⟨hcd, hor, hfull⟩
  rw [h0] at he
  have : α = 0 := by linarith
  have : β = 0 := by linarith
  have : γ = 0 := by linarith
  subst_vars
  rw [hW0, hW]; ring

/-- Masses inside a positive triple, in units of the unconditioned mass. -/
lemma triple_mass {S : Finset (Word n)} {Tr : Finset (Fin n)} (h : TripleIn S Tr) :
    ∃ W' : ℝ, 0 ≤ W' ∧ ∀ A ⊆ Tr, W p (negS S A) = ((1 - p) ^ A.card - (1 - p) ^ 3) * W' := by
  obtain ⟨hc, S', hS', hf, rfl⟩ := h
  refine ⟨W p S', W_nonneg hp0.le hp1.le S', fun A hA => ?_⟩
  have e : negS (posS S' Tr) A = posS (negS S' A) Tr := by
    ext x; simp only [mem_negS, mem_posS]; tauto
  rw [e]
  have hsplit := W_split p (negS S' A) Tr
  rw [negS_negS, union_eq_right.2 hA] at hsplit
  have h1 := fresh_pool_mass hp0 hp1 hS' A fun i hi => hf i (hA hi)
  have h2 := fresh_pool_mass hp0 hp1 hS' Tr hf
  rw [hc] at h2
  linarith

end masses

/-! ### Structural facts -/

lemma IsPS.not_mem2_erase {S : Finset (Word n)} {Fr Pr Tr} (h : IsPS S Fr Pr Tr)
    {e : Fin n × Fin n} (he : e ∈ Pr) {i : Fin n} (hi : i = e.1 ∨ i = e.2) :
    i ∉ mem2 (Pr.erase e) := by
  intro him
  obtain ⟨e', he', hi'⟩ := mem_mem2.1 him
  obtain ⟨hne, he'P⟩ := mem_erase.1 he'
  have hd := h.disjP he'P he hne
  have h1 : i ∈ ({e'.1, e'.2} : Finset (Fin n)) := by rcases hi' with rfl | rfl <;> simp
  have h2 : i ∈ ({e.1, e.2} : Finset (Fin n)) := by rcases hi with rfl | rfl <;> simp
  exact Finset.disjoint_left.1 hd h1 h2

lemma disjP_erase {Pr : Finset (Fin n × Fin n)}
    (h : (Pr : Set (Fin n × Fin n)).PairwiseDisjoint fun e => ({e.1, e.2} : Finset (Fin n)))
    (e : Fin n × Fin n) :
    ((Pr.erase e : Finset _) : Set (Fin n × Fin n)).PairwiseDisjoint
      fun e => ({e.1, e.2} : Finset (Fin n)) :=
  h.subset (by simp)

lemma disjP_insert {Pr : Finset (Fin n × Fin n)}
    (h : (Pr : Set (Fin n × Fin n)).PairwiseDisjoint fun e => ({e.1, e.2} : Finset (Fin n)))
    {e : Fin n × Fin n} (he : Disjoint ({e.1, e.2} : Finset (Fin n)) (mem2 Pr)) :
    ((insert e Pr : Finset _) : Set (Fin n × Fin n)).PairwiseDisjoint
      fun e => ({e.1, e.2} : Finset (Fin n)) := by
  rw [coe_insert]
  refine h.insert fun e' he' _ => Finset.disjoint_of_subset_right ?_ he
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact left_mem2 he'
  · exact right_mem2 he'

lemma act_mem_of_true {S : Finset (Word n)} {i : Fin n} (h : i ∈ act S) : ∃ x ∈ S, x i = true :=
  mem_act.1 h

section transitions
variable {S : Finset (Word n)} {Fr : Finset (Fin n)} {Pr : Finset (Fin n × Fin n)}
  {Tr : Finset (Fin n)} (h : IsPS S Fr Pr Tr)
include h

lemma IsPS.triple_negS {T : Finset (Fin n)} (hT : Disjoint T Tr) :
    Tr = ∅ ∨ TripleIn (negS S T) Tr :=
  h.triple.imp id fun ht => ht.neg hT

lemma IsPS.triple_posS {T : Finset (Fin n)} (hT : Disjoint T Tr) :
    Tr = ∅ ∨ TripleIn (posS S T) Tr :=
  h.triple.imp id fun ht => ht.pos hT

lemma IsPS.pairs_filter (P : Word n → Prop) [DecidablePred P] {Pr' : Finset (Fin n × Fin n)}
    (hPr' : Pr' ⊆ Pr) (hP : ∀ i ∈ mem2 Pr', IndepOf P i) : ∀ e ∈ Pr', PairIn (S.filter P) e.1 e.2 :=
  fun e he => (h.pairs e (hPr' he)).filter P (hP _ (left_mem2 he)) (hP _ (right_mem2 he))

lemma IsPS.fresh_filter (P : Word n → Prop) [DecidablePred P] {Fr' : Finset (Fin n)}
    (hFr' : Fr' ⊆ Fr) (hP : ∀ i ∈ Fr', IndepOf P i) : ∀ i ∈ Fr', FreshIn (S.filter P) i :=
  fun i hi => (h.fresh i (hFr' hi)).filter P (hP i hi)

/-- Negative answer on fresh items. -/
lemma IsPS.neg_fresh {A : Finset (Fin n)} (hA : A ⊆ Fr) : IsPS (negS S A) (Fr \ A) Pr Tr := by
  have hAP : Disjoint A (mem2 Pr) := Finset.disjoint_of_subset_left hA h.disjFP
  have hAT : Disjoint A Tr := Finset.disjoint_of_subset_left hA h.disjFT
  refine ⟨closed_negS h.closed A, h.fresh_filter _ sdiff_subset fun i hi =>
      indep_neg (mem_sdiff.1 hi).2,
    h.pairs_filter _ subset_rfl fun i hi => indep_neg (Finset.disjoint_right.1 hAP hi),
    h.triple_negS hAT, h.disjP, Finset.disjoint_of_subset_left sdiff_subset h.disjFP,
    Finset.disjoint_of_subset_left sdiff_subset h.disjFT, h.disjPT, fun i hi => ?_⟩
  obtain ⟨x, hx, hxi⟩ := mem_act.1 hi
  have hiA : i ∉ A := fun hiA => by simp [(mem_negS.1 hx).2 i hiA] at hxi
  rcases h.cover i (act_mono (negS_subset S A) hi) with h1 | h1 | h1 | h1
  · exact Or.inl (mem_sdiff.2 ⟨h1, hiA⟩)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr fun y hy => h1 y (negS_subset S A hy)))

/-- Positive answer on a single fresh item: it becomes a forced one. -/
lemma IsPS.pos_fresh1 {f : Fin n} (hf : f ∈ Fr) : IsPS (posS S {f}) (Fr.erase f) Pr Tr := by
  have hfP : f ∉ mem2 Pr := Finset.disjoint_left.1 h.disjFP hf
  have hfT : f ∉ Tr := Finset.disjoint_left.1 h.disjFT hf
  refine ⟨closed_posS h.closed _, h.fresh_filter _ (erase_subset f Fr) fun i hi =>
      indep_pos (by simpa using (mem_erase.1 hi).1),
    h.pairs_filter _ subset_rfl fun i hi => indep_pos (by
      simp only [mem_singleton]; rintro rfl; exact hfP hi),
    h.triple_posS (by simpa using hfT), h.disjP,
    Finset.disjoint_of_subset_left (erase_subset f Fr) h.disjFP,
    Finset.disjoint_of_subset_left (erase_subset f Fr) h.disjFT, h.disjPT, fun i hi => ?_⟩
  rcases h.cover i (act_mono (posS_subset S _) hi) with h1 | h1 | h1 | h1
  · by_cases hif : i = f
    · subst hif
      refine Or.inr (Or.inr (Or.inr fun y hy => ?_))
      obtain ⟨_, l, hl, hyl⟩ := mem_posS.1 hy
      rw [mem_singleton] at hl; subst hl; exact hyl
    · exact Or.inl (mem_erase.2 ⟨hif, h1⟩)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr fun y hy => h1 y (posS_subset S _ hy)))

/-- Positive answer on two fresh items: a new positive pair. -/
lemma IsPS.pos_fresh2 {a b : Fin n} (hab : a ≠ b) (ha : a ∈ Fr) (hb : b ∈ Fr) :
    IsPS (posS S {a, b}) (Fr \ {a, b}) (insert (a, b) Pr) Tr := by
  have hsub : ({a, b} : Finset (Fin n)) ⊆ Fr := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption
  have hABP : Disjoint ({a, b} : Finset (Fin n)) (mem2 Pr) :=
    Finset.disjoint_of_subset_left hsub h.disjFP
  have hABT : Disjoint ({a, b} : Finset (Fin n)) Tr := Finset.disjoint_of_subset_left hsub h.disjFT
  refine ⟨closed_posS h.closed _, h.fresh_filter _ sdiff_subset fun i hi =>
      indep_pos (mem_sdiff.1 hi).2, ?_, h.triple_posS hABT, disjP_insert h.disjP hABP, ?_,
    Finset.disjoint_of_subset_left sdiff_subset h.disjFT, ?_, fun i hi => ?_⟩
  · intro e he
    rcases mem_insert.1 he with rfl | he
    · refine ⟨hab, fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨_, l, hl, hxl⟩ := mem_posS.1 hx
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Or.inl hxl
        · exact Or.inr hxl
      · have hxS := posS_subset S _ hx
        have key : ∀ c d : Bool, (c = true ∨ d = true) → upd2 x a b c d ∈ posS S {a, b} := by
          intro c d hcd
          have h1 : Function.update x a c ∈ S := by
            cases c
            · exact (h.fresh a ha x hxS).1
            · exact (h.fresh a ha x hxS).2
          have h2 : upd2 x a b c d ∈ S := by
            unfold upd2
            cases d
            · exact (h.fresh b hb _ h1).1
            · exact (h.fresh b hb _ h1).2
          refine mem_posS.2 ⟨h2, ?_⟩
          rcases hcd with hc | hd
          · exact ⟨a, by simp, by rw [upd2_i hab]; exact hc⟩
          · exact ⟨b, by simp, by rw [upd2_j]; exact hd⟩
        exact ⟨key false true (Or.inr rfl), key true false (Or.inl rfl), key true true (Or.inl rfl)⟩
    · exact (h.pairs e he).filter _ (indep_pos (Finset.disjoint_right.1 hABP (left_mem2 he)))
        (indep_pos (Finset.disjoint_right.1 hABP (right_mem2 he)))
  · rw [mem2_insert]
    refine Finset.disjoint_union_right.2 ⟨disjoint_sdiff_self_left,
      Finset.disjoint_of_subset_left sdiff_subset h.disjFP⟩
  · rw [mem2_insert]; exact Finset.disjoint_union_left.2 ⟨hABT, h.disjPT⟩
  · rw [mem2_insert]
    rcases h.cover i (act_mono (posS_subset S _) hi) with h1 | h1 | h1 | h1
    · by_cases hiab : i ∈ ({a, b} : Finset (Fin n))
      · exact Or.inr (Or.inl (mem_union_left _ hiab))
      · exact Or.inl (mem_sdiff.2 ⟨h1, hiab⟩)
    · exact Or.inr (Or.inl (mem_union_right _ h1))
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr fun y hy => h1 y (posS_subset S _ hy)))

/-- Positive answer on three fresh items: a new positive triple. -/
lemma IsPS.pos_fresh3 (hTr : Tr = ∅) {A : Finset (Fin n)} (hA : A ⊆ Fr) (hcard : A.card = 3) :
    IsPS (posS S A) (Fr \ A) Pr A := by
  subst hTr
  have hAP : Disjoint A (mem2 Pr) := Finset.disjoint_of_subset_left hA h.disjFP
  refine ⟨closed_posS h.closed _, h.fresh_filter _ sdiff_subset fun i hi =>
      indep_pos (mem_sdiff.1 hi).2,
    h.pairs_filter _ subset_rfl fun i hi => indep_pos (Finset.disjoint_right.1 hAP hi),
    Or.inr ⟨hcard, S, h.closed, fun i hi => h.fresh i (hA hi), rfl⟩, h.disjP,
    Finset.disjoint_of_subset_left sdiff_subset h.disjFP, disjoint_sdiff_self_left, hAP.symm,
    fun i hi => ?_⟩
  rcases h.cover i (act_mono (posS_subset S _) hi) with h1 | h1 | h1 | h1
  · by_cases hiA : i ∈ A
    · exact Or.inr (Or.inr (Or.inl hiA))
    · exact Or.inl (mem_sdiff.2 ⟨h1, hiA⟩)
  · exact Or.inr (Or.inl h1)
  · simp at h1
  · exact Or.inr (Or.inr (Or.inr fun y hy => h1 y (posS_subset S _ hy)))

/-- Negative answer on a pair member `c` (partner `d`): the partner is a forced one. -/
lemma IsPS.neg_pair {e : Fin n × Fin n} (he : e ∈ Pr) {c d : Fin n}
    (hcd : (c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1)) :
    IsPS (negS S {c}) Fr (Pr.erase e) Tr := by
  have hpair : PairIn S c d := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.pairs e he
    · exact (h.pairs e he).symm
  have hc : c ∈ mem2 Pr := by rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [left_mem2 he, right_mem2 he]
  have hcF : c ∉ Fr := fun hF => Finset.disjoint_left.1 h.disjFP hF hc
  have hcT : c ∉ Tr := Finset.disjoint_left.1 h.disjPT hc
  have hcE : c ∉ mem2 (Pr.erase e) := h.not_mem2_erase he (by
    rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [Or.inl rfl, Or.inr rfl])
  have hdE : d ∉ mem2 (Pr.erase e) := h.not_mem2_erase he (by
    rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [Or.inr rfl, Or.inl rfl])
  refine ⟨closed_negS h.closed _, h.fresh_filter _ subset_rfl fun i hi =>
      indep_neg (by simp only [mem_singleton]; rintro rfl; exact hcF hi),
    h.pairs_filter _ (erase_subset e Pr) fun i hi =>
      indep_neg (by simp only [mem_singleton]; rintro rfl; exact hcE hi),
    h.triple_negS (by simpa using hcT), disjP_erase h.disjP e,
    Finset.disjoint_of_subset_right (mem2_mono (erase_subset e Pr)) h.disjFP, h.disjFT,
    Finset.disjoint_of_subset_left (mem2_mono (erase_subset e Pr)) h.disjPT, fun i hi => ?_⟩
  obtain ⟨x, hx, hxi⟩ := mem_act.1 hi
  have hic : i ≠ c := by rintro rfl; simp [(mem_negS.1 hx).2 i (mem_singleton_self i)] at hxi
  rcases h.cover i (act_mono (negS_subset S _) hi) with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · by_cases hid : i = d
    · subst hid
      refine Or.inr (Or.inr (Or.inr fun y hy => ?_))
      obtain ⟨hyS, hy0⟩ := mem_negS.1 hy
      rcases hpair.2.1 y hyS with h2 | h2
      · simp [hy0 c (mem_singleton_self c)] at h2
      · exact h2
    · obtain ⟨e', he', hie'⟩ := mem_mem2.1 h1
      have he'e : e' ≠ e := by
        rintro rfl
        rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hie' with rfl | rfl <;>
          first | exact hic rfl | exact hid rfl
      exact Or.inr (Or.inl (mem_mem2.2 ⟨e', mem_erase.2 ⟨he'e, he'⟩, hie'⟩))
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr fun y hy => h1 y (negS_subset S _ hy)))

/-- Positive answer on a pair member `c`: the partner `d` becomes fresh. -/
lemma IsPS.pos_pair {e : Fin n × Fin n} (he : e ∈ Pr) {c d : Fin n}
    (hcd : (c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1)) :
    IsPS (posS S {c}) (insert d Fr) (Pr.erase e) Tr := by
  have hpair : PairIn S c d := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.pairs e he
    · exact (h.pairs e he).symm
  have hc : c ∈ mem2 Pr := by rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [left_mem2 he, right_mem2 he]
  have hd : d ∈ mem2 Pr := by rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [right_mem2 he, left_mem2 he]
  have hcF : c ∉ Fr := fun hF => Finset.disjoint_left.1 h.disjFP hF hc
  have hcT : c ∉ Tr := Finset.disjoint_left.1 h.disjPT hc
  have hdT : d ∉ Tr := Finset.disjoint_left.1 h.disjPT hd
  have hcE : c ∉ mem2 (Pr.erase e) := h.not_mem2_erase he (by
    rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [Or.inl rfl, Or.inr rfl])
  have hdE : d ∉ mem2 (Pr.erase e) := h.not_mem2_erase he (by
    rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [Or.inr rfl, Or.inl rfl])
  have hcd' : c ≠ d := hpair.1
  refine ⟨closed_posS h.closed _, ?_,
    h.pairs_filter _ (erase_subset e Pr) fun i hi =>
      indep_pos (by simp only [mem_singleton]; rintro rfl; exact hcE hi),
    h.triple_posS (by simpa using hcT), disjP_erase h.disjP e, ?_, ?_,
    Finset.disjoint_of_subset_left (mem2_mono (erase_subset e Pr)) h.disjPT, fun i hi => ?_⟩
  · intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · intro x hx
      obtain ⟨hxS, l, hl, hxl⟩ := mem_posS.1 hx
      rw [mem_singleton] at hl; subst hl
      obtain ⟨-, h2, h3⟩ := hpair.2.2 x hxS
      have e1 : ∀ b, Function.update x i b = upd2 x l i true b := by
        intro b; rw [update_j_eq_upd2 (i := l), hxl]
      refine ⟨mem_posS.2 ⟨by rw [e1]; exact h2, l, mem_singleton_self l, ?_⟩,
        mem_posS.2 ⟨by rw [e1]; exact h3, l, mem_singleton_self l, ?_⟩⟩ <;>
        rwa [Function.update_of_ne hcd']
    · exact (h.fresh i hi).filter _ (indep_pos (by
        simp only [mem_singleton]; rintro rfl; exact hcF hi))
  · refine Finset.disjoint_insert_left.2 ⟨hdE, ?_⟩
    exact Finset.disjoint_of_subset_right (mem2_mono (erase_subset e Pr)) h.disjFP
  · exact Finset.disjoint_insert_left.2 ⟨hdT, h.disjFT⟩
  · rcases h.cover i (act_mono (posS_subset S _) hi) with h1 | h1 | h1 | h1
    · exact Or.inl (mem_insert_of_mem h1)
    · by_cases hic : i = c
      · subst hic
        refine Or.inr (Or.inr (Or.inr fun y hy => ?_))
        obtain ⟨_, l, hl, hyl⟩ := mem_posS.1 hy
        rw [mem_singleton] at hl; subst hl; exact hyl
      by_cases hid : i = d
      · exact Or.inl (hid ▸ mem_insert_self d Fr)
      obtain ⟨e', he', hie'⟩ := mem_mem2.1 h1
      have he'e : e' ≠ e := by
        rintro rfl
        rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hie' with rfl | rfl <;>
          first | exact hic rfl | exact hid rfl
      exact Or.inr (Or.inl (mem_mem2.2 ⟨e', mem_erase.2 ⟨he'e, he'⟩, hie'⟩))
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr fun y hy => h1 y (posS_subset S _ hy)))

/-- Negative answer on a triple member `a`: the other two members form a positive pair. -/
lemma IsPS.neg_triple (ht : TripleIn S Tr) {a b c : Fin n} (hTr : Tr = {a, b, c}) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : IsPS (negS S {a}) Fr (insert (b, c) Pr) ∅ := by
  obtain ⟨-, S', hS', hf, hSS'⟩ := ht
  have haT : a ∈ Tr := by rw [hTr]; simp
  have hbT : b ∈ Tr := by rw [hTr]; simp
  have hcT : c ∈ Tr := by rw [hTr]; simp
  have hbcT : Disjoint ({b, c} : Finset (Fin n)) (mem2 Pr) := by
    rw [Finset.disjoint_left]; intro i hi hiP
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.disjoint_left.1 h.disjPT hiP hbT
    · exact Finset.disjoint_left.1 h.disjPT hiP hcT
  have haP : a ∉ mem2 Pr := fun hP => Finset.disjoint_left.1 h.disjPT hP haT
  have haF : a ∉ Fr := fun hF => Finset.disjoint_left.1 h.disjFT hF haT
  refine ⟨closed_negS h.closed _, h.fresh_filter _ subset_rfl fun i hi =>
      indep_neg (by simp only [mem_singleton]; rintro rfl; exact haF hi), ?_, Or.inl rfl,
    disjP_insert h.disjP hbcT, ?_, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
    fun i hi => ?_⟩
  · intro e he
    rcases mem_insert.1 he with rfl | he
    · refine ⟨hbc, fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨hxS, hx0⟩ := mem_negS.1 hx
        rw [hSS'] at hxS
        obtain ⟨_, l, hl, hxl⟩ := mem_posS.1 hxS
        rw [hTr] at hl
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · simp [hx0 l (mem_singleton_self l)] at hxl
        · exact Or.inl hxl
        · exact Or.inr hxl
      · obtain ⟨hxS, hx0⟩ := mem_negS.1 hx
        have hxa : x a = false := hx0 a (mem_singleton_self a)
        rw [hSS'] at hxS
        have hxS' := posS_subset S' Tr hxS
        have key : ∀ u v : Bool, (u = true ∨ v = true) → upd2 x b c u v ∈ negS S {a} := by
          intro u v huv
          have h1 : Function.update x b u ∈ S' := by
            cases u
            · exact (hf b hbT x hxS').1
            · exact (hf b hbT x hxS').2
          have h2 : upd2 x b c u v ∈ S' := by
            unfold upd2
            cases v
            · exact (hf c hcT _ h1).1
            · exact (hf c hcT _ h1).2
          refine mem_negS.2 ⟨?_, fun l hl => ?_⟩
          · rw [hSS']
            refine mem_posS.2 ⟨h2, ?_⟩
            rcases huv with hu | hv
            · exact ⟨b, hbT, by rw [upd2_i hbc]; exact hu⟩
            · exact ⟨c, hcT, by rw [upd2_j]; exact hv⟩
          · rw [mem_singleton] at hl; subst hl
            rw [upd2_other hab hac]; exact hxa
        exact ⟨key false true (Or.inr rfl), key true false (Or.inl rfl), key true true (Or.inl rfl)⟩
    · exact (h.pairs e he).filter _
        (indep_neg (by simp only [mem_singleton]; rintro rfl; exact haP (left_mem2 he)))
        (indep_neg (by simp only [mem_singleton]; rintro rfl; exact haP (right_mem2 he)))
  · rw [mem2_insert]
    refine Finset.disjoint_union_right.2 ⟨?_, h.disjFP⟩
    rw [Finset.disjoint_right]; intro i hi hiF
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.disjoint_left.1 h.disjFT hiF hbT
    · exact Finset.disjoint_left.1 h.disjFT hiF hcT
  · rw [mem2_insert]
    obtain ⟨x, hx, hxi⟩ := mem_act.1 hi
    have hia : i ≠ a := by rintro rfl; simp [(mem_negS.1 hx).2 i (mem_singleton_self i)] at hxi
    rcases h.cover i (act_mono (negS_subset S _) hi) with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (mem_union_right _ h1))
    · rw [hTr] at h1
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact absurd rfl hia
      · exact Or.inr (Or.inl (mem_union_left _ (by simp)))
      · exact Or.inr (Or.inl (mem_union_left _ (by simp)))
    · exact Or.inr (Or.inr (Or.inr fun y hy => h1 y (negS_subset S _ hy)))

end transitions

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
