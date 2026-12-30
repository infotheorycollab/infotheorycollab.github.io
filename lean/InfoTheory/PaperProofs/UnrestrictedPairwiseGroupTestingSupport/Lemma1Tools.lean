import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma1Scalar

/-!
# Combinatorial tools for the local inequality of Lemma 1

* separated unions of mark collections;
* the zero-probability bound `v` for a member of a positive-value pair;
* the exceptional-complement retention bound for pools of size at least `11`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

/-- Two collections with pairwise disjoint supports. -/
def Sep (A B : Finset (Mark n)) : Prop := ∀ a ∈ A, ∀ b ∈ B, Disjoint a.supp b.supp

lemma Mark.supp_nonempty (m : Mark n) : m.supp.Nonempty := by
  cases m <;> simp [Mark.supp]

lemma Sep.disjoint {A B : Finset (Mark n)} (h : Sep A B) : Disjoint A B := by
  rw [Finset.disjoint_left]; intro m hA hB
  have := h m hA m hB
  rw [disjoint_self, Finset.bot_eq_empty] at this
  exact m.supp_nonempty.ne_empty this

lemma Valid.union {S : Finset (Word n)} {A B : Finset (Mark n)} (hA : Valid S A) (hB : Valid S B)
    (hAB : Sep A B) : Valid S (A ∪ B) := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rcases mem_union.1 hm with h | h
    · exact hA.1 m h
    · exact hB.1 m h
  · rw [coe_union]
    exact hA.2.union hB.2 fun i hi j hj _ => hAB i hi j hj

lemma Val_union (w : Wts) (p : ℝ) (S : Finset (Word n)) {A B : Finset (Mark n)} (hAB : Sep A B) :
    Val w p S (A ∪ B) = Val w p S A + Val w p S B := by
  unfold Val; exact Finset.sum_union hAB.disjoint

/-- New marks living on the pool and the touched marks are separated from the missed marks. -/
lemma sep_of_subset {C C' : Finset (Mark n)} (hC : (C : Set (Mark n)).PairwiseDisjoint Mark.supp)
    (T : Finset (Fin n))
    (h : ∀ m' ∈ C', m'.supp ⊆ T ∪ (C.filter fun m => ¬ Disjoint m.supp T).biUnion Mark.supp) :
    Sep C' (C.filter fun m => Disjoint m.supp T) := by
  intro m' hm' m hm
  obtain ⟨hmC, hmT⟩ := mem_filter.1 hm
  refine Finset.disjoint_of_subset_left (h m' hm') ?_
  rw [Finset.disjoint_union_left]
  refine ⟨hmT.symm, ?_⟩
  rw [Finset.disjoint_biUnion_left]
  intro m2 hm2
  obtain ⟨hm2C, hm2T⟩ := mem_filter.1 hm2
  have hne : m2 ≠ m := fun e => hm2T (e ▸ hmT)
  exact hC hm2C hmC hne

/-- If a pool contains both members of a known-positive pair, it is not informative. -/
lemma not_both_in_pool {S : Finset (Word n)} {T : Finset (Fin n)} (hT : Informative S T)
    {i j : Fin n} (hpos : ∀ x ∈ S, x i = true ∨ x j = true) (hi : i ∈ T) (hj : j ∈ T) : False := by
  obtain ⟨x, hx⟩ := hT.1
  obtain ⟨hxS, h0⟩ := mem_negS.1 hx
  rcases hpos x hxS with h | h
  · simp [h0 i hi] at h
  · simp [h0 j hj] at h

section
variable {p t M N ρ z : ℝ} (h : L1Hyp p t M N ρ z)
include h

/-- Zero mass of a member of a positive-value pair: `P(x_i = 0) ≤ v = u + (q-u) D/N`. -/
lemma pair_zero_mass_le {S : Finset (Word n)} (hS : Closed S) {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ act S) (hj : j ∈ act S) (hpos : ∀ x ∈ S, x i = true ∨ x j = true)
    (hN : N * eP p S i j < Dc p t * W p S) :
    W p (S.filter fun x => x i = false) ≤ vc p t N * W p S := by
  obtain ⟨F, α, β, γ, hF, hα, hβ, hγ, hW, hW0, he, -⟩ :=
    pair_member_masses h.p_pos h.p_lt hS hij hi hj hpos
  rw [← negS_singleton, hW0]
  rw [he] at hN
  have hu := h.u_pos
  have huq := h.u_lt_q
  have hNp := h.N_pos
  -- `(q-u) β ≤ (q-u) (D/N) W`
  have hβ' : β ≤ Dc p t * W p S / N := by
    rw [le_div_iff₀ hNp]; nlinarith
  unfold vc
  have : ((1 - p) - uu p) * β ≤ ((1 - p) - uu p) * (Dc p t * W p S / N) :=
    mul_le_mul_of_nonneg_left hβ' (by linarith)
  have e : ((1 - p) - uu p) * (Dc p t * W p S / N) = ((1 - p) - uu p) * Dc p t / N * W p S := by
    field_simp
  rw [hW] at e this ⊢
  nlinarith [mul_nonneg hu.le hα, mul_nonneg hu.le hγ]

end

/-- The negative mass of a pool through a distinguished coordinate. -/
lemma pool_mass_through {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S : Finset (Word n)} (hS : Closed S)
    {T : Finset (Fin n)} (hTA : T ⊆ act S) {c : Fin n} (hc : c ∈ T) :
    W p (negS S T) ≤ (1 - p) ^ (T.card - 1) * W p (S.filter fun x => x c = false) := by
  have hsub : T.erase c ⊆ act S := fun i hi => hTA (mem_of_mem_erase hi)
  have hind : ∀ i ∈ T.erase c, IndepOf (fun x : Word n => x c = false) i := by
    intro i hi x b
    have hic : c ≠ i := fun e => (ne_of_mem_erase hi) e.symm
    simp [Function.update_of_ne hic]
  have := pool_zero_mass_le hp0 hp1 hS (fun x => x c = false) (T.erase c) hsub hind
  rw [card_erase_of_mem hc] at this
  have e : negS S T = S.filter fun x => x c = false ∧ ∀ i ∈ T.erase c, x i = false := by
    ext x
    simp only [mem_negS, mem_filter]
    constructor
    · rintro ⟨hx, h0⟩; exact ⟨hx, h0 c hc, fun i hi => h0 i (mem_of_mem_erase hi)⟩
    · rintro ⟨hx, h0, h1⟩
      refine ⟨hx, fun i hi => ?_⟩
      by_cases hic : i = c
      · rw [hic]; exact h0
      · exact h1 i (mem_erase.2 ⟨hic, hi⟩)
  rw [e]; exact this

lemma pool_mass_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S : Finset (Word n)} (hS : Closed S)
    {T : Finset (Fin n)} (hTA : T ⊆ act S) :
    W p (negS S T) ≤ (1 - p) ^ T.card * W p S := by
  have := pool_zero_mass_le hp0 hp1 hS (fun _ => True) T hTA (fun i _ x b => Iff.rfl)
  simp only [true_and, filter_true_of_mem (fun _ _ => trivial)] at this
  exact this

/-! ### Retention for large pools -/

/-- A touched singleton retained on the positive branch loses at most the exceptional mass. -/
lemma eS_retain {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S : Finset (Word n)} (hS : Closed S)
    {T : Finset (Fin n)} (hTA : T ⊆ act S) {i : Fin n} (hi : i ∈ T) :
    eS p (posS S T) i ≤ eS p S i + (1 - p) ^ (T.card - 1) * W p S := by
  have hex := pool_zero_mass_le hp0 hp1 hS (fun _ => True) (T.erase i)
    (fun l hl => hTA (mem_of_mem_erase hl)) (fun _ _ _ _ => Iff.rfl)
  simp only [true_and, filter_true_of_mem (fun _ _ => trivial), card_erase_of_mem hi] at hex
  unfold eS
  set E := S.filter fun x => ∀ l ∈ T.erase i, x l = false
  have hsub : (posS S T).filter (fun x => ¬ fullS (posS S T) i x)
      ⊆ (S.filter fun x => ¬ fullS S i x) ∪ E := by
    intro x hx
    obtain ⟨hx1, hf⟩ := mem_filter.1 hx
    obtain ⟨hxS, _⟩ := mem_posS.1 hx1
    rw [mem_union]
    by_cases hl : ∃ l ∈ T.erase i, x l = true
    · left
      obtain ⟨l, hl, hxl⟩ := hl
      have hli : l ≠ i := ne_of_mem_erase hl
      refine mem_filter.2 ⟨hxS, fun hfS => hf ⟨mem_posS.2 ⟨hfS.1, l, mem_of_mem_erase hl, ?_⟩,
        mem_posS.2 ⟨hfS.2, l, mem_of_mem_erase hl, ?_⟩⟩⟩ <;>
        rwa [Function.update_of_ne hli]
    · right
      push_neg at hl
      exact mem_filter.2 ⟨hxS, fun l hl' => by simpa using hl l hl'⟩
  calc W p ((posS S T).filter fun x => ¬ fullS (posS S T) i x)
      ≤ W p ((S.filter fun x => ¬ fullS S i x) ∪ E) := W_mono hp0 hp1 hsub
    _ ≤ W p (S.filter fun x => ¬ fullS S i x) + W p E := by
        have h := Finset.sum_union_inter (s₁ := S.filter fun x => ¬ fullS S i x) (s₂ := E)
          (f := wt p)
        have h' := W_nonneg hp0 hp1 ((S.filter fun x => ¬ fullS S i x) ∩ E)
        unfold W at h' ⊢; linarith
    _ ≤ _ := by linarith

/-- Same for a touched pair (exactly one member is pooled). -/
lemma eP_retain {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S : Finset (Word n)} (hS : Closed S)
    {T : Finset (Fin n)} (hTA : T ⊆ act S) {i j : Fin n} (hi : i ∈ T) (hj : j ∉ T) :
    eP p (posS S T) i j ≤ eP p S i j + (1 - p) ^ (T.card - 1) * W p S := by
  have hex := pool_zero_mass_le hp0 hp1 hS (fun _ => True) (T.erase i)
    (fun l hl => hTA (mem_of_mem_erase hl)) (fun _ _ _ _ => Iff.rfl)
  simp only [true_and, filter_true_of_mem (fun _ _ => trivial), card_erase_of_mem hi] at hex
  unfold eP
  set E := S.filter fun x => ∀ l ∈ T.erase i, x l = false
  have hsub : (posS S T).filter (fun x => ¬ fullP (posS S T) i j x)
      ⊆ (S.filter fun x => ¬ fullP S i j x) ∪ E := by
    intro x hx
    obtain ⟨hx1, hf⟩ := mem_filter.1 hx
    obtain ⟨hxS, _⟩ := mem_posS.1 hx1
    rw [mem_union]
    by_cases hl : ∃ l ∈ T.erase i, x l = true
    · left
      obtain ⟨l, hl, hxl⟩ := hl
      have hli : l ≠ i := ne_of_mem_erase hl
      have hlj : l ≠ j := fun e => hj (e ▸ mem_of_mem_erase hl)
      refine mem_filter.2 ⟨hxS, fun hfS => hf ⟨mem_posS.2 ⟨hfS.1, l, mem_of_mem_erase hl, ?_⟩,
        mem_posS.2 ⟨hfS.2.1, l, mem_of_mem_erase hl, ?_⟩,
        mem_posS.2 ⟨hfS.2.2, l, mem_of_mem_erase hl, ?_⟩⟩⟩ <;>
        rwa [upd2_other hli hlj]
    · right
      push_neg at hl
      exact mem_filter.2 ⟨hxS, fun l hl' => by simpa using hl l hl'⟩
  calc W p ((posS S T).filter fun x => ¬ fullP (posS S T) i j x)
      ≤ W p ((S.filter fun x => ¬ fullP S i j x) ∪ E) := W_mono hp0 hp1 hsub
    _ ≤ W p (S.filter fun x => ¬ fullP S i j x) + W p E := by
        have h := Finset.sum_union_inter (s₁ := S.filter fun x => ¬ fullP S i j x) (s₂ := E)
          (f := wt p)
        have h' := W_nonneg hp0 hp1 ((S.filter fun x => ¬ fullP S i j x) ∩ E)
        unfold W at h' ⊢; linarith
    _ ≤ _ := by linarith

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
