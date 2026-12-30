import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma1Tools

/-!
# The cases of the local inequality of Lemma 1

`CaseOK h S T C` says that the value of the marks touched by the pool `T` is paid for by the
one-test surplus plus new marks in the two children (supported on the pool and the touched marks).
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

/-- Marks meeting the pool. -/
def touched (C : Finset (Mark n)) (T : Finset (Fin n)) : Finset (Mark n) :=
  C.filter fun m => ¬ Disjoint m.supp T

/-- Marks missed by the pool. -/
def missed (C : Finset (Mark n)) (T : Finset (Fin n)) : Finset (Mark n) :=
  C.filter fun m => Disjoint m.supp T

/-- The conclusion of every case. -/
def CaseOK (w : Wts) (p t : ℝ) (S : Finset (Word n)) (T : Finset (Fin n)) (C : Finset (Mark n)) :
    Prop :=
  ∃ C0 C1 : Finset (Mark n), Valid (negS S T) C0 ∧ Valid (posS S T) C1 ∧
    (∀ m' ∈ C0, m'.supp ⊆ T ∪ (touched C T).biUnion Mark.supp) ∧
    (∀ m' ∈ C1, m'.supp ⊆ T ∪ (touched C T).biUnion Mark.supp) ∧
    Val w p S (touched C T) ≤ W p S * Lk T.card t (W p (negS S T) / W p S)
      + Val w p (negS S T) C0 + Val w p (posS S T) C1

lemma caseOK_of_drop {w : Wts} {p t : ℝ} {S : Finset (Word n)} {T : Finset (Fin n)}
    {C : Finset (Mark n)}
    (hle : Val w p S (touched C T) ≤ W p S * Lk T.card t (W p (negS S T) / W p S)) :
    CaseOK w p t S T C :=
  ⟨∅, ∅, valid_empty _, valid_empty _, by simp, by simp, by simpa [Val] using hle⟩

lemma mem_touched {C : Finset (Mark n)} {T : Finset (Fin n)} {m : Mark n} :
    m ∈ touched C T ↔ m ∈ C ∧ ¬ Disjoint m.supp T := mem_filter

lemma touched_subset (C : Finset (Mark n)) (T : Finset (Fin n)) : touched C T ⊆ C := filter_subset _ _

lemma supp_subset_touched {C : Finset (Mark n)} {T : Finset (Fin n)} {m : Mark n}
    (hm : m ∈ touched C T) : m.supp ⊆ T ∪ (touched C T).biUnion Mark.supp :=
  fun i hi => mem_union_right _ (mem_biUnion.2 ⟨m, hm, hi⟩)

section
variable {p t M N ρ z : ℝ} (h : L1Hyp p t M N ρ z)
include h

/-- The touched value is at most `k · D · W`. -/
lemma Val_touched_le_D {S : Finset (Word n)} {T : Finset (Fin n)} {C : Finset (Mark n)}
    (hC : Valid S C) :
    Val (wts p t M N) p S (touched C T) ≤ T.card * Dc p t * W p S := by
  have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
  have hcard := card_touched_le hC.2 T
  have hD := h.D_pos
  have hW := W_nonneg hp0 hp1 S
  calc Val (wts p t M N) p S (touched C T) ≤ ∑ _m ∈ touched C T, Dc p t * W p S :=
        Finset.sum_le_sum fun m _ => val_le_base h.good hp0 hp1 S m
    _ = (touched C T).card * (Dc p t * W p S) := by simp
    _ ≤ T.card * (Dc p t * W p S) := by
        gcongr; exact hcard
    _ = _ := by ring

/-- With only singleton marks touched, the touched value is at most `k · B · W`. -/
lemma Val_touched_le_B {S : Finset (Word n)} {T : Finset (Fin n)} {C : Finset (Mark n)}
    (hC : Valid S C) (hsingle : ∀ m ∈ touched C T, ∃ i, m = .single i) :
    Val (wts p t M N) p S (touched C T) ≤ T.card * Bc p t * W p S := by
  have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
  have hcard := card_touched_le hC.2 T
  have hB := h.B_pos
  have hW := W_nonneg hp0 hp1 S
  calc Val (wts p t M N) p S (touched C T) ≤ ∑ _m ∈ touched C T, Bc p t * W p S := by
        refine Finset.sum_le_sum fun m hm => ?_
        obtain ⟨i, rfl⟩ := hsingle m hm
        exact val_single_le h.good hp0 hp1 S i
    _ = (touched C T).card * (Bc p t * W p S) := by simp
    _ ≤ T.card * (Bc p t * W p S) := by
        gcongr; exact hcard
    _ = _ := by ring

lemma W_pos_of_informative {S : Finset (Word n)} {T : Finset (Fin n)} (hT : Informative S T) :
    0 < W p S := by
  obtain ⟨x, hx⟩ := hT.1
  exact W_pos h.p_pos h.p_lt ⟨x, negS_subset S T hx⟩

lemma vc_pos : 0 < vc p t N := by
  unfold vc
  have := h.u_pos; have := h.u_lt_q; have := h.D_pos; have := h.N_pos
  have : 0 ≤ ((1 - p) - uu p) * Dc p t / N := by positivity
  linarith

lemma vc_lt_q : vc p t N < 1 - p := by
  unfold vc
  have := h.u_lt_q; have := h.N_D; have := h.D_pos; have hN := h.N_pos
  have : ((1 - p) - uu p) * Dc p t / N < (1 - p) - uu p := by
    rw [div_lt_iff₀ hN]; nlinarith
  linarith

/-! ### Case: a pool of size one hitting a singleton mark -/

lemma case_single {S : Finset (Word n)} (hS : Closed S) {a : Fin n} (ha : a ∈ act S)
    {C : Finset (Mark n)} (hCt : touched C {a} = {.single a})
    (hW : 0 < W p S) : CaseOK (wts p t M N) p t S {a} C := by
  refine caseOK_of_drop ?_
  rw [hCt]
  have hm := single_masses h.p_pos h.p_lt hS ha
  have := scal_single h hW hm (eS_nonneg h.p_pos.le h.p_lt.le S a) (eS_le h.p_pos.le h.p_lt.le S a)
  simp only [Val, sum_singleton, val, wts, card_singleton]
  linarith

/-! ### Case: a pool of size one hitting a pair mark -/

lemma case_pair_member {S : Finset (Word n)} (hS : Closed S) {a b : Fin n} (hab : a ≠ b)
    (ha : a ∈ act S) (hb : b ∈ act S) (hpos : ∀ x ∈ S, x a = true ∨ x b = true)
    {C : Finset (Mark n)} {m : Mark n} (hCt : touched C {a} = {m})
    (hm : m = .pair a b ∨ m = .pair b a) (hW : 0 < W p S) :
    CaseOK (wts p t M N) p t S {a} C := by
  obtain ⟨F, α, β, γ, hF, hα, hβ, hγ, hWs, hW0, he, he'⟩ :=
    pair_member_masses h.p_pos h.p_lt hS hab ha hb hpos
  have hval : val (wts p t M N) p S m = Dc p t * W p S - N * eP p S a b := by
    rcases hm with rfl | rfl
    · rfl
    · simp only [val, wts]; rw [eP_swap hab.symm]
  refine ⟨∅, {.single b}, valid_empty _, ⟨by simp [Mark.Ok], by simp⟩, by simp, ?_, ?_⟩
  · intro m' hm'
    rw [mem_singleton] at hm'
    subst hm'
    have hmt : m ∈ touched C {a} := by rw [hCt]; exact mem_singleton_self m
    refine subset_trans ?_ (supp_subset_touched hmt)
    rcases hm with rfl | rfl <;> simp [Mark.supp]
  · rw [hCt]
    have := scal_pair h hW hWs hW0 hF hα hβ hγ
    have hsplit := W_split p S {a}
    simp only [Val, sum_singleton, sum_empty, card_singleton]
    rw [hval, he]
    simp only [val, wts, he']
    have e1 : W p (posS S {a}) = W p S - W p (negS S {a}) := by linarith
    rw [e1]
    push_cast at this ⊢
    linarith

/-! ### Case: two coordinates, singleton marks only -/

lemma case_two_both {S : Finset (Word n)} (hS : Closed S) {a b : Fin n} (hab : a ≠ b)
    (ha : a ∈ act S) (hb : b ∈ act S) {C : Finset (Mark n)}
    (hCt : touched C {a, b} = {.single a, .single b}) (hW : 0 < W p S) :
    CaseOK (wts p t M N) p t S {a, b} C := by
  obtain ⟨F, σ, η, hF, hσ, hη, hWs, hW0, heP, he⟩ := two_masses h.p_pos h.p_lt hS hab ha hb
  refine ⟨∅, {.pair a b}, valid_empty _, ⟨?_, by simp⟩, by simp, ?_, ?_⟩
  · intro m hm; rw [mem_singleton] at hm; subst hm
    refine ⟨hab, fun x hx => ?_⟩
    obtain ⟨_, i, hi, hxi⟩ := mem_posS.1 hx
    rcases mem_insert.1 hi with rfl | hi
    · exact Or.inl hxi
    · rw [mem_singleton] at hi; subst hi; exact Or.inr hxi
  · intro m' hm'; rw [mem_singleton] at hm'; subst hm'
    intro i hi; exact mem_union_left _ (by simpa [Mark.supp] using hi)
  · rw [hCt]
    have hne : Mark.single a ≠ Mark.single b := fun e => hab (Mark.single.inj e)
    have := scal_two2 h h.p_lt hW hWs hW0 hF hσ hη he
    have hsplit := W_split p S {a, b}
    have hcard : ({a, b} : Finset (Fin n)).card = 2 := card_pair hab
    rw [Val, sum_insert (s := ({Mark.single b} : Finset (Mark n))) (a := Mark.single a)
      (by rw [mem_singleton]; exact hne)]
    simp only [Val, sum_singleton, sum_empty, val, wts, hcard, heP]
    have e1 : W p (posS S {a, b}) = W p S - W p (negS S {a, b}) := by linarith
    rw [e1]
    push_cast at this ⊢
    linarith

lemma case_two_one {S : Finset (Word n)} (hS : Closed S) {a b : Fin n} (hab : a ≠ b)
    (ha : a ∈ act S) (hb : b ∈ act S) {C : Finset (Mark n)}
    (hCt : touched C {a, b} = {.single a}) (hW : 0 < W p S) :
    CaseOK (wts p t M N) p t S {a, b} C := by
  obtain ⟨F, σ, η, hF, hσ, hη, hWs, hW0, heP, -⟩ := two_masses h.p_pos h.p_lt hS hab ha hb
  have key := scal_two1 h hW hWs hW0 hF hσ hη
  have hsplit := W_split p S {a, b}
  have hcard : ({a, b} : Finset (Fin n)).card = 2 := card_pair hab
  have hval : Val (wts p t M N) p S (touched C {a, b}) ≤ Bc p t * W p S := by
    rw [hCt]; simp only [Val, sum_singleton]
    exact val_single_le h.good h.p_pos.le h.p_lt.le S a
  have hvalid : Valid (posS S {a, b}) {.pair a b} := by
    refine ⟨fun m hm => ?_, by simp⟩
    rw [mem_singleton] at hm; subst hm
    refine ⟨hab, fun x hx => ?_⟩
    obtain ⟨_, i, hi, hxi⟩ := mem_posS.1 hx
    rcases mem_insert.1 hi with rfl | hi
    · exact Or.inl hxi
    · rw [mem_singleton] at hi; subst hi; exact Or.inr hxi
  have hsupp : ∀ m' ∈ ({.pair a b} : Finset (Mark n)),
      m'.supp ⊆ {a, b} ∪ (touched C {a, b}).biUnion Mark.supp := by
    intro m' hm'; rw [mem_singleton] at hm'; subst hm'
    intro i hi; exact mem_union_left _ (by simpa [Mark.supp] using hi)
  have hnew : Val (wts p t M N) p (posS S {a, b}) {.pair a b}
      = Dc p t * (W p S - W p (negS S {a, b})) - N * η := by
    simp only [Val, sum_singleton, val, wts, heP]
    rw [show W p (posS S {a, b}) = W p S - W p (negS S {a, b}) by linarith]
  have hz : Val (wts p t M N) p (negS S {a, b}) ∅ = 0 := by simp [Val]
  by_cases hsign : 0 ≤ Dc p t * (W p S - W p (negS S {a, b})) - N * η
  · refine ⟨∅, {.pair a b}, valid_empty _, hvalid, by simp, hsupp, ?_⟩
    rw [max_eq_right hsign] at key
    rw [hnew, hz, hcard]; push_cast at key ⊢; linarith
  · push_neg at hsign
    refine caseOK_of_drop ?_
    rw [max_eq_left hsign.le] at key
    rw [hcard]; push_cast at key ⊢; linarith

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
