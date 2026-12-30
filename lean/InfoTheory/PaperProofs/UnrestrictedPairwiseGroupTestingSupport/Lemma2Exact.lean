import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma2Cases

/-!
# Exact transitions and the large-pool cases of Lemma 2
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

lemma Fst_empty (p t : ℝ) (s r : ℕ) : Fst p t (∅ : Finset (Fin n)) s r = F0 p s r := if_pos rfl

lemma Fst_ne (p t : ℝ) {Tr : Finset (Fin n)} (hTr : Tr ≠ ∅) (s r : ℕ) :
    Fst p t Tr s r = F1 p t s r := if_neg hTr

section
variable {p t M N ρ z : ℝ} (h : L2Hyp p t M N ρ z)
include h

variable {S : Finset (Word n)} {Fr : Finset (Fin n)} {Pr : Finset (Fin n × Fin n)}
  {Tr : Finset (Fin n)} {c0 c1 : ℝ}

/-- Resolving a positive pair: exact. -/
lemma case_pair (hPS : IsPS S Fr Pr Tr) {c d : Fin n} {e : Fin n × Fin n} (he : e ∈ Pr)
    (hcd : (c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1)) (hT : Informative S {c})
    (hTA : {c} ⊆ act S)
    (ih0 : ∀ Fr' Pr' Tr', IsPS (negS S {c}) Fr' Pr' Tr' →
      Phi p t (negS S {c}) + Bd p t (negS S {c}) Fr' Pr' Tr' ≤ c0)
    (ih1 : ∀ Fr' Pr' Tr', IsPS (posS S {c}) Fr' Pr' Tr' →
      Phi p t (posS S {c}) + Bd p t (posS S {c}) Fr' Pr' Tr' ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr ≤ W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hd : d ∈ mem2 Pr := by
    rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [right_mem2 he, left_mem2 he]
  have hdF : d ∉ Fr := fun hF => Finset.disjoint_left.1 hPS.disjFP hF hd
  refine combine h hPS.closed hT hTA (ih0 _ _ _ (hPS.neg_pair he hcd))
    (ih1 _ _ _ (hPS.pos_pair he hcd)) (le_of_eq ?_)
  have hy := y_pair h hPS he hcd
  have hsplit := W_split p S {c}
  have hr := card_erase_add_one he
  have hs : (insert d Fr).card = Fr.card + 1 := card_insert_of_notMem hdF
  have hF := h.F_pairres Tr Fr.card (Pr.erase e).card
  have hW1 : W p (posS S {c}) = (1 - uu p) * W p S := by linarith
  unfold Bd
  rw [hs, ← hr, card_singleton, hW1, hy, show uu p * W p S / W p S = uu p by field_simp]
  have hD : Dc p t = Lk 1 t (uu p) + (1 - uu p) * Bc p t := rfl
  push_cast
  linear_combination (W p S) * hD - (W p S) * hF

/-- Testing a member of the positive triple. -/
lemma case_triple (hPS : IsPS S Fr Pr Tr) (ht : TripleIn S Tr) {i j k : Fin n}
    (hTr : Tr = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : Informative S {i}) (hTA : {i} ⊆ act S)
    (ih0 : ∀ Fr' Pr' Tr', IsPS (negS S {i}) Fr' Pr' Tr' →
      Phi p t (negS S {i}) + Bd p t (negS S {i}) Fr' Pr' Tr' ≤ c0)
    (ih1 : ∀ Fr' Pr' Tr', IsPS (posS S {i}) Fr' Pr' Tr' →
      Phi p t (posS S {i}) + Bd p t (posS S {i}) Fr' Pr' Tr' ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr ≤ W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hjT : j ∈ Tr := by rw [hTr]; simp
  have hkT : k ∈ Tr := by rw [hTr]; simp
  have hjP : j ∉ mem2 Pr := fun hP => Finset.disjoint_left.1 hPS.disjPT hP hjT
  have hjF : j ∉ Fr := fun hF => Finset.disjoint_left.1 hPS.disjFT hF hjT
  have hkF : k ∉ Fr := fun hF => Finset.disjoint_left.1 hPS.disjFT hF hkT
  refine combine h hPS.closed hT hTA (ih0 _ _ _ (hPS.neg_triple ht hTr hij hik hjk))
    (ih1 _ _ _ (hPS.pos_triple ht hTr hij hik)) ?_
  have hy := y_triple1 h ht (i := i) (by rw [hTr]; simp)
  have hsplit := W_split p S {i}
  have hc1 : (insert (j, k) Pr).card = Pr.card + 1 :=
    card_insert_of_notMem (fun hm => hjP (left_mem2 hm))
  have hc2 : (insert j (insert k Fr)).card = Fr.card + 2 := by
    rw [card_insert_of_notMem (by simp [hjk, hjF]), card_insert_of_notMem hkF]
  have hTne : Tr ≠ ∅ := by rw [hTr]; simp
  have hFT := h.F_triple Fr.card Pr.card
  have hW1 : W p (posS S {i}) = (1 - ac p) * W p S := by linarith
  unfold Bd
  rw [Fst_ne p t hTne, Fst_empty, Fst_empty, hc1, hc2, card_singleton, hW1, hy,
    show ac p * W p S / W p S = ac p by field_simp]
  have := mul_le_mul_of_nonneg_left hFT hW.le
  push_cast at this ⊢
  linarith

/-- Creating a pair from two fresh items: exact. -/
lemma case_create (hPS : IsPS S Fr Pr Tr) {a b : Fin n} (hab : a ≠ b) (ha : a ∈ Fr) (hb : b ∈ Fr)
    (hT : Informative S {a, b}) (hTA : {a, b} ⊆ act S)
    (ih0 : ∀ Fr' Pr' Tr', IsPS (negS S {a, b}) Fr' Pr' Tr' →
      Phi p t (negS S {a, b}) + Bd p t (negS S {a, b}) Fr' Pr' Tr' ≤ c0)
    (ih1 : ∀ Fr' Pr' Tr', IsPS (posS S {a, b}) Fr' Pr' Tr' →
      Phi p t (posS S {a, b}) + Bd p t (posS S {a, b}) Fr' Pr' Tr' ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr ≤ W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hsub : ({a, b} : Finset (Fin n)) ⊆ Fr := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption
  refine combine h hPS.closed hT hTA (ih0 _ _ _ (hPS.neg_fresh hsub))
    (ih1 _ _ _ (hPS.pos_fresh2 hab ha hb)) (le_of_eq ?_)
  have hy : W p (negS S {a, b}) = (1 - p) ^ 2 * W p S := by
    rw [fresh_pool_mass h.p_pos h.p_lt hPS.closed _ (fun i hi => hPS.fresh i (hsub hi)),
      card_pair hab]
  have hsplit := W_split p S {a, b}
  have hc : (Fr \ {a, b}).card + 2 = Fr.card := by
    have := card_sdiff_add_card_eq_card hsub; rwa [card_pair hab] at this
  have hP : (insert (a, b) Pr).card = Pr.card + 1 :=
    card_insert_of_notMem (fun hm => Finset.disjoint_left.1 hPS.disjFP ha (left_mem2 hm))
  have hcr := creation t h.p_pos h.p_lt
  have hFc := F_create p t Tr (Fr \ {a, b}).card Pr.card
  have hW1 : W p (posS S {a, b}) = (1 - (1 - p) ^ 2) * W p S := by linarith
  unfold Bd
  rw [hP, ← hc, card_pair hab, hW1, hy,
    show (1 - p) ^ 2 * W p S / W p S = (1 - p) ^ 2 by field_simp]
  push_cast
  linear_combination (-(W p S)) * hcr - (W p S) * hFc

/-- Testing three fresh items when no triple is outstanding: exact by (pass). -/
lemma case_pass (hPS : IsPS S Fr Pr Tr) (hTr : Tr = ∅) {A : Finset (Fin n)} (hA : A ⊆ Fr)
    (hcard : A.card = 3) (hT : Informative S A) (hTA : A ⊆ act S)
    (ih0 : ∀ Fr' Pr' Tr', IsPS (negS S A) Fr' Pr' Tr' →
      Phi p t (negS S A) + Bd p t (negS S A) Fr' Pr' Tr' ≤ c0)
    (ih1 : ∀ Fr' Pr' Tr', IsPS (posS S A) Fr' Pr' Tr' →
      Phi p t (posS S A) + Bd p t (posS S A) Fr' Pr' Tr' ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr ≤ W p S + c0 + c1 := by
  subst hTr
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hAne : A ≠ ∅ := by rintro rfl; simp at hcard
  refine combine h hPS.closed hT hTA (ih0 _ _ _ (hPS.neg_fresh hA))
    (ih1 _ _ _ (hPS.pos_fresh3 rfl hA hcard)) (le_of_eq ?_)
  have hy : W p (negS S A) = (1 - p) ^ 3 * W p S := by
    rw [fresh_pool_mass h.p_pos h.p_lt hPS.closed _ (fun i hi => hPS.fresh i (hA hi)), hcard]
  have hsplit := W_split p S A
  have hc : (Fr \ A).card + 3 = Fr.card := by
    have := card_sdiff_add_card_eq_card hA; rwa [hcard] at this
  have hpass := h.F_pass (Fr \ A).card Pr.card
  have hSc : Sc p t = Lk 3 t ((1 - p) ^ 3) - 3 * Bc p t := rfl
  have hW1 : W p (posS S A) = (1 - (1 - p) ^ 3) * W p S := by linarith
  unfold Bd
  rw [Fst_empty, Fst_empty, Fst_ne p t hAne, ← hc, hcard, hW1, hy,
    show (1 - p) ^ 3 * W p S / W p S = (1 - p) ^ 3 by field_simp]
  push_cast
  linear_combination (-(W p S)) * hpass + (W p S) * hSc

/-- A triple member together with a fresh item (third row of Table III). -/
lemma case_row3 (hPS : IsPS S Fr Pr Tr) (ht : TripleIn S Tr) {i j k f : Fin n}
    (hTr : Tr = {i, j, k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hf : f ∈ Fr)
    (hT : Informative S {f, i}) (hTA : {f, i} ⊆ act S)
    (ih0 : ∀ Fr' Pr' Tr', IsPS (negS S {f, i}) Fr' Pr' Tr' →
      Phi p t (negS S {f, i}) + Bd p t (negS S {f, i}) Fr' Pr' Tr' ≤ c0)
    (l1 : ∀ C, Valid (posS S {f, i}) C →
      Phi p t (posS S {f, i}) + Val (wts p t M N) p (posS S {f, i}) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  have hiT : i ∈ Tr := by rw [hTr]; simp
  have hfT : f ∉ Tr := fun hT' => Finset.disjoint_left.1 hPS.disjFT hf hT'
  have hfP : f ∉ mem2 Pr := Finset.disjoint_left.1 hPS.disjFP hf
  have hiP : i ∉ mem2 Pr := fun hP => Finset.disjoint_left.1 hPS.disjPT hP hiT
  have hjP : j ∉ mem2 Pr := fun hP => Finset.disjoint_left.1 hPS.disjPT hP (by rw [hTr]; simp)
  have hTne : Tr ≠ ∅ := by rw [hTr]; simp
  have hS1 : IsPS (negS S {f}) (Fr \ {f}) Pr Tr := hPS.neg_fresh (singleton_subset_iff.2 hf)
  have ht1 : TripleIn (negS S {f}) Tr := ht.neg (by simpa using hfT)
  have heq : negS (negS S {f}) {i} = negS S {f, i} := by
    rw [negS_negS]; congr 1
  have hS0 := hS1.neg_triple ht1 hTr hij hik hjk
  rw [heq] at hS0
  set Nm := natM (Fr \ {f}) Pr
  have hNm : Valid S Nm := hPS.natM_valid sdiff_subset subset_rfl
  have hdisj : ∀ m ∈ Nm, Disjoint m.supp {f, i} := by
    intro m hm
    rcases mem_natM.1 hm with ⟨l, hl, rfl⟩ | ⟨e, he, rfl⟩
    · simp only [Mark.supp, Finset.disjoint_singleton_left, mem_insert, mem_singleton, not_or]
      refine ⟨fun e => (mem_sdiff.1 hl).2 (by simp [e]), fun e => ?_⟩
      exact Finset.disjoint_left.1 hPS.disjFT (mem_sdiff.1 hl).1 (e ▸ hiT)
    · simp only [Mark.supp]
      rw [Finset.disjoint_left]; intro l hl hlT
      simp only [mem_insert, mem_singleton] at hl hlT
      have hlP : l ∈ mem2 Pr := by
        rcases hl with rfl | rfl; exacts [left_mem2 he, right_mem2 he]
      rcases hlT with rfl | rfl
      · exact hfP hlP
      · exact hiP hlP
  have hsplitV := Val_split (wts p t M N) p S hdisj
  have hV : Val (wts p t M N) p S Nm
      = ((Fr \ {f}).card * Bc p t + Pr.card * Dc p t) * W p S :=
    hPS.Val_natM (wts p t M N) p (A := Fr \ {f}) (Q := Pr) sdiff_subset subset_rfl
  have hV0 : Val (wts p t M N) p (negS S {f, i}) Nm
      = ((Fr \ {f}).card * Bc p t + Pr.card * Dc p t) * W p (negS S {f, i}) :=
    hS0.Val_natM (wts p t M N) p (A := Fr \ {f}) (Q := Pr) subset_rfl (subset_insert _ _)
  refine combine_lt h hPS.closed hT hTA (ih0 _ _ _ hS0) (l1 Nm (hNm.mono (posS_subset S _))) ?_
  have hy1 : W p (negS S {f}) = (1 - p) * W p S := y_fresh h hPS hf
  have hy2 : W p (negS (negS S {f}) {i}) = ac p * W p (negS S {f}) := y_triple1 h ht1 hiT
  rw [heq, hy1] at hy2
  have hfi : f ≠ i := fun e => hfT (e ▸ hiT)
  have hc : (Fr \ {f}).card + 1 = Fr.card := by
    have := card_sdiff_add_card_eq_card (singleton_subset_iff.2 hf); rwa [card_singleton] at this
  have hP : (insert (j, k) Pr).card = Pr.card + 1 :=
    card_insert_of_notMem (fun hm => hjP (left_mem2 hm))
  have hK : F0 p (Fr \ {f}).card (Pr.card + 1) = KK p := by unfold F0; rw [Xc_succ_r]; ring
  have hF1 := h.F1_le_K (s := Fr.card) (r := Pr.card) (Or.inl (by omega))
  have hrow := h.row3
  have hy : W p (negS S {f, i}) / W p S = ac p * (1 - p) := by rw [hy2]; field_simp
  have hVal1 : Val (wts p t M N) p (posS S {f, i}) Nm
      = ((Fr \ {f}).card * Bc p t + Pr.card * Dc p t) * (W p S - W p (negS S {f, i})) := by
    have := hsplitV; rw [hV, hV0] at this; linarith
  rw [hVal1]
  unfold Bd
  rw [Fst_ne p t hTne, Fst_empty, hP, hK, card_pair hfi, hy]
  rw [← hc]
  rw [← hc] at hF1
  have key : Bc p t + F1 p t ((Fr \ {f}).card + 1) Pr.card
      < Lk 2 t (ac p * (1 - p)) + ac p * (1 - p) * (Dc p t + KK p) := by linarith
  have := mul_lt_mul_of_pos_left key hW
  have hW0 : W p (negS S {f, i}) = ac p * (1 - p) * W p S := by rw [hy2]; ring
  rw [hW0]
  push_cast at this ⊢
  nlinarith

/-- Pools of size at least `11`: retain the touched marks on the positive branch. -/
lemma case_tail2 (hPS : IsPS S Fr Pr Tr) {T : Finset (Fin n)} (hT : Informative S T)
    (hTA : T ⊆ act S) (hk : 11 ≤ T.card)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 := by
  have hW := W_pos_of_informative h.toL1Hyp hT
  set w := wts p t M N
  set C := natM Fr Pr
  have hC : Valid S C := hPS.natM_valid subset_rfl subset_rfl
  have hpos : ∀ m ∈ C, 0 < val w p S m := by
    intro m hm
    rcases mem_natM.1 hm with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
    · simp only [val, w, wts]; rw [eS_eq_zero_of_fresh (hPS.fresh i hi)]
      have := h.B_pos; nlinarith
    · simp only [val, w, wts]; rw [eP_eq_zero_of_pair (hPS.pairs e he)]
      have := h.D_pos; nlinarith
  set ε := g (Qc ^ 11) - (11 * (7 / 100 * Qc ^ 11 + 46 / 100 * Qc ^ 10) + Wc p) with hε
  have hε0 : 0 < ε := by have := h.tailW; rw [hε]; linarith
  obtain ⟨C0, C1, hv0, hv1, hs0, hs1, hval⟩ :=
    case_tail_slack h.toL1Hyp hPS.closed hT hTA hC hpos hk (σ := Wc p + ε) (by rw [hε]; linarith)
  have hsep0 : Sep C0 (missed C T) := sep_of_subset hC.2 T hs0
  have hsep1 : Sep C1 (missed C T) := sep_of_subset hC.2 T hs1
  have hsym : ∀ {A B : Finset (Mark n)}, Sep A B → Sep B A :=
    fun hAB b hb a ha => (hAB a ha b hb).symm
  have hmv : Valid S (missed C T) := hC.subset_left (filter_subset _ _)
  refine combine_lt h hPS.closed hT hTA
    (l0 _ ((hmv.mono (negS_subset S T)).union hv0 (hsym hsep0)))
    (l1 _ ((hmv.mono (posS_subset S T)).union hv1 (hsym hsep1))) ?_
  rw [Val_union w p _ (hsym hsep0), Val_union w p _ (hsym hsep1)]
  have hsplitC : Val w p S C = Val w p S (missed C T) + Val w p S (touched C T) := by
    unfold Val missed touched
    exact (Finset.sum_filter_add_sum_filter_not C (fun m => Disjoint m.supp T) _).symm
  have hmissed := Val_split w p S (T := T) (C := missed C T) fun m hm => (mem_filter.1 hm).2
  have hVC : Val w p S C = (Fr.card * Bc p t + Pr.card * Dc p t) * W p S :=
    hPS.Val_natM w p (A := Fr) (Q := Pr) subset_rfl subset_rfl
  have hF := mul_le_mul_of_nonneg_right (h.F_le_W Tr Fr.card Pr.card) hW.le
  have hεW := mul_pos hε0 hW
  unfold Bd
  nlinarith

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
