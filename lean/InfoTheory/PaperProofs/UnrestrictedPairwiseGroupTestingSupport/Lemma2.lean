import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma2Rows

/-!
# Lemma 2: the sharp bound in block-product states

For every block-product state (fresh items, positive pairs, at most one positive triple) and every
tree identifying it, `cost ≥ H − tZ + (sB + rD + F_j(s,r)) W` (unnormalized).
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

lemma eq_singleton_of_card_one {T : Finset (Fin n)} {c : Fin n} (hk : T.card = 1) (hc : c ∈ T) :
    T = {c} := by
  obtain ⟨a, rfl⟩ := card_eq_one.1 hk
  rw [mem_singleton] at hc; rw [hc]

lemma eq_pair_of_card_two {T : Finset (Fin n)} {c : Fin n} (hk : T.card = 2) (hc : c ∈ T) :
    ∃ x, x ≠ c ∧ T = {x, c} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hk
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact ⟨b, hab.symm, pair_comm _ _⟩
  · exact ⟨a, hab, rfl⟩

lemma IsPS.card_split {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr)
    {T : Finset (Fin n)} (hT : Informative S T) (hTA : T ⊆ act S) :
    (T ∩ Fr).card + (T ∩ mem2 Pr).card + (T ∩ Tr).card = T.card := by
  have hU : T = (T ∩ Fr) ∪ (T ∩ mem2 Pr) ∪ (T ∩ Tr) := by
    ext l; simp only [mem_union, mem_inter]
    constructor
    · intro hl
      rcases hPS.classify hT hTA hl with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨hl, h1⟩)
      · exact Or.inl (Or.inr ⟨hl, h1⟩)
      · exact Or.inr ⟨hl, h1⟩
    · rintro ((⟨hl, _⟩ | ⟨hl, _⟩) | ⟨hl, _⟩) <;> exact hl
  have d1 : Disjoint (T ∩ Fr) (T ∩ mem2 Pr) :=
    Finset.disjoint_of_subset_left inter_subset_right
      (Finset.disjoint_of_subset_right inter_subset_right hPS.disjFP)
  have d2 : Disjoint ((T ∩ Fr) ∪ (T ∩ mem2 Pr)) (T ∩ Tr) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_left inter_subset_right
      (Finset.disjoint_of_subset_right inter_subset_right hPS.disjFT),
      Finset.disjoint_of_subset_left inter_subset_right
      (Finset.disjoint_of_subset_right inter_subset_right hPS.disjPT)⟩
  conv_rhs => rw [hU]
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1]

section
variable {p t M N ρ z : ℝ} (h : L2Hyp p t M N ρ z)
include h

/-- Leaves: a supported singleton has no fresh item and no block. -/
lemma IsPS.leaf {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr) (hS : S.card ≤ 1) :
    Phi p t S + Bd p t S Fr Pr Tr ≤ 0 := by
  have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [Phi, Bd, Hu, Zu, W]
  have one := card_le_one.1 hS
  have hFr : Fr = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨h0, h1⟩ := hPS.fresh i hi x hx
    have := congrFun (one _ h0 _ h1) i
    simp at this
  have hPr : Pr = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨hne, -, hfull⟩ := hPS.pairs e he
    obtain ⟨h1, h2, -⟩ := hfull x hx
    have := congrFun (one _ h1 _ h2) e.2
    rw [upd2_j, upd2_j] at this
    exact Bool.noConfusion this
  have hTr : Tr = ∅ := by
    rcases hPS.triple with h0 | ⟨hc, S', hS', hf, rfl⟩
    · exact h0
    exfalso
    obtain ⟨hxS', l, hl, hxl⟩ := mem_posS.1 hx
    obtain ⟨l', hl', hll'⟩ : ∃ l' ∈ Tr, l' ≠ l := by
      by_contra hno; push_neg at hno
      have : Tr ⊆ {l} := fun a ha => mem_singleton.2 (hno a ha)
      have := card_le_card this; rw [hc, card_singleton] at this; omega
    have hy : Function.update x l' (!(x l')) ∈ posS S' Tr := by
      refine mem_posS.2 ⟨?_, l, hl, by rw [Function.update_of_ne hll'.symm]; exact hxl⟩
      cases hxl' : x l'
      · exact (hf l' hl' x hxS').2
      · exact (hf l' hl' x hxS').1
    have := congrFun (one _ hy _ hx) l'
    simp at this
  subst hFr hPr hTr
  have h0 : Hu p S = 0 := Hu_of_card_le_one p hS
  have hZ := mul_nonneg h.t_nonneg (Zu_nonneg hp0 hp1 S)
  simp only [Phi, Bd, Fst, F0, Xc, if_true, card_empty, CharP.cast_eq_zero, pow_zero, sub_self,
    mul_zero, zero_mul, add_zero, h0]
  linarith

/-- One step of Lemma 2: an informative query of active coordinates. -/
theorem lemma2_step {S : Finset (Word n)} {Fr Pr Tr} (hPS : IsPS S Fr Pr Tr) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {c0 c1 : ℝ}
    (ih0 : ∀ Fr' Pr' Tr', IsPS (negS S T) Fr' Pr' Tr' →
      Phi p t (negS S T) + Bd p t (negS S T) Fr' Pr' Tr' ≤ c0)
    (ih1 : ∀ Fr' Pr' Tr', IsPS (posS S T) Fr' Pr' Tr' →
      Phi p t (posS S T) + Bd p t (posS S T) Fr' Pr' Tr' ≤ c1)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1) :
    Phi p t S + Bd p t S Fr Pr Tr ≤ W p S + c0 + c1 := by
  have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
  have hq := h.q_pos
  have hsplit3 := hPS.card_split hT hTA
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hT.2; obtain ⟨_, i, hi, _⟩ := mem_posS.1 hx; exact ⟨i, hi⟩
  have hk1 : 1 ≤ T.card := card_pos.2 hTne
  rcases Nat.lt_or_ge T.card 5 with hk5 | hk5
  · by_cases hb : (T ∩ mem2 Pr).Nonempty
    · obtain ⟨c, hc⟩ := hb
      obtain ⟨hcT, hcP⟩ := mem_inter.1 hc
      obtain ⟨e, he, d, hcd⟩ := pair_of_mem2 hcP
      have hy1 := pool_mass_through hp0 hp1 hPS.closed hTA hcT
      rw [← negS_singleton, y_pair h hPS he hcd] at hy1
      obtain hk | hk | hk | hk : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
      · have hTe := eq_singleton_of_card_one hk hcT
        subst hTe
        exact case_pair h hPS he hcd hT hTA ih0 ih1
      · obtain ⟨x, hxc, hTe⟩ := eq_pair_of_card_two hk hcT
        have hxT : x ∈ T := by rw [hTe]; simp
        rcases hPS.classify hT hTA hxT with hx | hx | hx
        · exact (case_row4 h hPS hx he hcd hTe hT hTA l0 l1).le
        · obtain ⟨e2, he2, d2, hcd2⟩ := pair_of_mem2 hx
          exact (case_row5 h hPS he hcd he2 hcd2 hxc.symm hTe hT hTA l0 l1).le
        · have ht : TripleIn S Tr := hPS.triple.resolve_left (ne_empty_of_mem hx)
          exact (case_row2 h hPS ht he hcd hx hTe hT hTA l0 l1).le
      · refine le_of_lt <| case_rowD h hPS hT hTA l0 l1 (m := 3) (by omega) (β := uu p * (1 - p) ^ 2)
          (by rw [hk] at hy1; norm_num at hy1; linarith) ?_ h.row6
        have := uu_le_half h; have := h.u_pos; have := h.q_sq_le
        have : (1 - p) ^ 2 ≤ 1 := by linarith
        nlinarith
      · refine le_of_lt <| case_rowD h hPS hT hTA l0 l1 (m := 4) (by omega) (β := uu p * (1 - p) ^ 3)
          (by rw [hk] at hy1; norm_num at hy1; linarith) ?_ h.row9
        have := uu_le_half h; have := h.u_pos
        have : (1 - p) ^ 3 ≤ 1 := pow_le_one₀ hq.le h.q_lt.le
        have : 0 ≤ (1 - p) ^ 3 := by positivity
        nlinarith
    · have hb0 : (T ∩ mem2 Pr).card = 0 := card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hb)
      have hq4 : W p (negS S T) ≤ (1 - p) ^ T.card * W p S := pool_mass_le hp0 hp1 hPS.closed hTA
      by_cases hc : (T ∩ Tr).Nonempty
      · obtain ⟨i, hi⟩ := hc
        obtain ⟨hiT, hiTr⟩ := mem_inter.1 hi
        have ht : TripleIn S Tr := hPS.triple.resolve_left (ne_empty_of_mem hiTr)
        have hy1 := pool_mass_through hp0 hp1 hPS.closed hTA hiT
        rw [← negS_singleton, y_triple1 h ht hiTr] at hy1
        have hc1 : 1 ≤ (T ∩ Tr).card := card_pos.2 ⟨i, hi⟩
        obtain hk | hk | hk | hk : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
        · have hTe := eq_singleton_of_card_one hk hiT
          subst hTe
          obtain ⟨j, k, hTr, hij, hik, hjk⟩ := triple_repr ht.1 hiTr
          exact case_triple h hPS ht hTr hij hik hjk hT hTA ih0 ih1
        · obtain ⟨x, hxi, hTe⟩ := eq_pair_of_card_two hk hiT
          have hxT : x ∈ T := by rw [hTe]; simp
          rcases hPS.classify hT hTA hxT with hx | hx | hx
          · subst hTe
            obtain ⟨j, k, hTr, hij, hik, hjk⟩ := triple_repr ht.1 hiTr
            exact (case_row3 h hPS ht hTr hij hik hjk hx hT hTA ih0 l1).le
          · exact absurd ⟨x, mem_inter.2 ⟨hxT, hx⟩⟩ hb
          · exact (case_row1 h hPS ht hxi hx hiTr hTe hT hTA l0 l1).le
        · refine le_of_lt <| case_rowB h hPS hT hTA l0 l1 hb0 (m := 2) (by omega) (β := ac p * (1 - p) ^ 2)
            (by rw [hk] at hy1; norm_num at hy1; linarith) ?_ h.row7
          have := h.ac_lt_one; have := h.ac_pos; have := h.q_sq_le
          have : (1 - p) ^ 2 ≤ 1 := by linarith
          nlinarith
        · refine le_of_lt <| case_rowB h hPS hT hTA l0 l1 hb0 (m := 4) (by omega) (β := (1 - p) ^ 4)
            (by rw [hk] at hq4; exact hq4) ((q_pow_le_q2 h (by norm_num)).trans h.q_sq_le)
            h.row8
      · have hTF : T ⊆ Fr := by
          intro l hl
          rcases hPS.classify hT hTA hl with hx | hx | hx
          · exact hx
          · exact absurd ⟨l, mem_inter.2 ⟨hl, hx⟩⟩ hb
          · exact absurd ⟨l, mem_inter.2 ⟨hl, hx⟩⟩ hc
        obtain hk | hk | hk | hk : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
        · obtain ⟨f, hTe⟩ := card_eq_one.1 hk
          exact case_fresh h hPS (hTF (by rw [hTe]; simp)) hTe hT hTA l0 l1
        · obtain ⟨a, b, hab, hTe⟩ := card_eq_two.1 hk
          subst hTe
          exact case_create h hPS hab (hTF (by simp)) (hTF (by simp)) hT hTA ih0 ih1
        · by_cases hTr : Tr = ∅
          · exact case_pass h hPS hTr hTF hk hT hTA ih0 ih1
          · exact (case_three_j1 h hPS hTr hTF hk hT hTA l0 l1).le
        · refine le_of_lt <| case_rowB h hPS hT hTA l0 l1 hb0 (m := 4) (by omega) (β := (1 - p) ^ 4)
            (by rw [hk] at hq4; exact hq4) ((q_pow_le_q2 h (by norm_num)).trans h.q_sq_le)
            h.row8
  · rcases Nat.lt_or_ge T.card 11 with hk11 | hk11
    · exact le_of_lt <| case_rowD h hPS hT hTA l0 l1 (m := T.card) (by omega)
        (pool_mass_le hp0 hp1 hPS.closed hTA) (q_pow_le_half h.toL1Hyp (by omega))
        (h.largeW T.card hk5 (by omega))
    · exact (case_tail2 h hPS hT hTA hk11 l0 l1).le

/-- **Lemma 2** (block-product states). -/
theorem lemma2_val : ∀ (τ : Tree n) (S : Finset (Word n)) (Fr : Finset (Fin n))
    (Pr : Finset (Fin n × Fin n)) (Tr : Finset (Fin n)), IsPS S Fr Pr Tr → Identifies S τ →
      Phi p t S + Bd p t S Fr Pr Tr ≤ cost p S τ
  | .leaf, S, Fr, Pr, Tr, hPS, hid => by
      simp only [Identifies] at hid
      simpa [cost] using hPS.leaf h hid
  | .node T τ0 τ1, S, Fr, Pr, Tr, hPS, hid => by
      have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
      obtain ⟨hid0, hid1⟩ := hid
      simp only [cost]
      have hW := W_nonneg hp0 hp1 S
      by_cases h0 : (negS S T).Nonempty
      · by_cases h1 : (posS S T).Nonempty
        · have hT' : Informative S (T ∩ act S) := by
            rw [Informative, negS_inter_act, posS_inter_act]; exact ⟨h0, h1⟩
          rw [← negS_inter_act] at hid0
          rw [← posS_inter_act] at hid1
          rw [← negS_inter_act S T, ← posS_inter_act S T]
          exact lemma2_step h hPS hT' inter_subset_right
            (fun Fr' Pr' Tr' h' => lemma2_val τ0 _ Fr' Pr' Tr' h' hid0)
            (fun Fr' Pr' Tr' h' => lemma2_val τ1 _ Fr' Pr' Tr' h' hid1)
            (fun C hC => lemma1_val h.toL1Hyp τ0 _ (closed_negS hPS.closed _) hid0 C hC)
            (fun C hC => lemma1_val h.toL1Hyp τ1 _ (closed_posS hPS.closed _) hid1 C hC)
        · rw [not_nonempty_iff_eq_empty] at h1
          have hS0 := negS_eq_self_of_posS_empty h1
          rw [hS0] at hid0 ⊢
          have ih := lemma2_val τ0 S Fr Pr Tr hPS hid0
          have := cost_nonneg hp0 hp1 τ1 (posS S T)
          linarith
      · rw [not_nonempty_iff_eq_empty] at h0
        have hS1 := posS_eq_self_of_negS_empty h0
        rw [hS1] at hid1 ⊢
        have ih := lemma2_val τ1 S Fr Pr Tr hPS hid1
        have := cost_nonneg hp0 hp1 τ0 (negS S T)
        linarith

end

/-- The root: all items fresh. -/
lemma isPS_univ : IsPS (univ : Finset (Word n)) univ ∅ ∅ := by
  refine ⟨closed_univ, fun i _ x _ => ⟨mem_univ _, mem_univ _⟩, by simp, Or.inl rfl,
    by simp, by simp [mem2], Finset.disjoint_empty_right _, by simp [mem2],
    fun i _ => Or.inl (mem_univ i)⟩

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
