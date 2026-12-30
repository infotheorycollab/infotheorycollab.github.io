import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma2Sharp

/-!
# Lemma 2, equality cases: the step theorem
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset Real

variable {n : ℕ}

/-- The transitions that can be tight, with the children's costs equal to their bounds. -/
def Move (p t : ℝ) (S : Finset (Word n)) (Fr : Finset (Fin n)) (Pr : Finset (Fin n × Fin n))
    (Tr : Finset (Fin n)) (T : Finset (Fin n)) (c0 c1 : ℝ) : Prop :=
  (∃ a b, a ≠ b ∧ a ∈ Fr ∧ b ∈ Fr ∧ T = {a, b} ∧
      c0 = LB p t (negS S T) (Fr \ {a, b}) Pr Tr ∧
      c1 = LB p t (posS S T) (Fr \ {a, b}) (insert (a, b) Pr) Tr) ∨
  (∃ e ∈ Pr, ∃ c d, ((c = e.1 ∧ d = e.2) ∨ (c = e.2 ∧ d = e.1)) ∧ T = {c} ∧
      c0 = LB p t (negS S T) Fr (Pr.erase e) Tr ∧
      c1 = LB p t (posS S T) (insert d Fr) (Pr.erase e) Tr) ∨
  (Tr = ∅ ∧ ∃ f ∈ Fr, (p = Uc ∨ (Fr = {f} ∧ Pr = ∅)) ∧ T = {f} ∧
      c0 = LB p t (negS S T) (Fr.erase f) Pr ∅ ∧ c1 = LB p t (posS S T) (Fr.erase f) Pr ∅) ∨
  (Tr = ∅ ∧ T ⊆ Fr ∧ T.card = 3 ∧
      c0 = LB p t (negS S T) (Fr \ T) Pr ∅ ∧ c1 = LB p t (posS S T) (Fr \ T) Pr T) ∨
  (p = Rc ∧ Fr = ∅ ∧ Pr = ∅ ∧ ∃ i j k, Tr = {i, j, k} ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T = {i} ∧
      c0 = LB p t (negS S T) Fr (insert (j, k) Pr) ∅ ∧
      c1 = LB p t (posS S T) (insert j (insert k Fr)) Pr ∅)

section
variable {p t M N ρ z : ℝ} (h : L2Hyp p t M N ρ z)
include h

/-- **Lemma 2, equality step.** If one informative query attains the bound of Lemma 2 at a
block-product state, it is one of the transitions of `Move` and both children attain their
bounds. -/
theorem lemma2_sharp_step (hR : Rc ≤ p) (hU : p ≤ Uc) {S : Finset (Word n)} {Fr Pr Tr}
    (hPS : IsPS S Fr Pr Tr) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {c0 c1 : ℝ}
    (ih0 : ∀ Fr' Pr' Tr', IsPS (negS S T) Fr' Pr' Tr' → LB p t (negS S T) Fr' Pr' Tr' ≤ c0)
    (ih1 : ∀ Fr' Pr' Tr', IsPS (posS S T) Fr' Pr' Tr' → LB p t (posS S T) Fr' Pr' Tr' ≤ c1)
    (l0 : ∀ C, Valid (negS S T) C → Phi p t (negS S T) + Val (wts p t M N) p (negS S T) C ≤ c0)
    (l1 : ∀ C, Valid (posS S T) C → Phi p t (posS S T) + Val (wts p t M N) p (posS S T) C ≤ c1)
    (heq : W p S + c0 + c1 ≤ LB p t S Fr Pr Tr) :
    Move p t S Fr Pr Tr T c0 c1 := by
  have no : ∀ {P : Prop}, Phi p t S + Bd p t S Fr Pr Tr < W p S + c0 + c1 → P :=
    fun hlt => absurd heq (not_le.2 hlt)
  have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
  have hq := h.q_pos
  have hW := W_pos_of_informative h.toL1Hyp hT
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
        have hid := exact_pair h hPS he hcd hT hTA
        have h0 := ih0 _ _ _ (hPS.neg_pair he hcd)
        have h1 := ih1 _ _ _ (hPS.pos_pair he hcd)
        right; left
        exact ⟨e, he, c, d, hcd, rfl, by linarith, by linarith⟩
      · obtain ⟨x, hxc, hTe⟩ := eq_pair_of_card_two hk hcT
        have hxT : x ∈ T := by rw [hTe]; simp
        rcases hPS.classify hT hTA hxT with hx | hx | hx
        · exact no (case_row4 h hPS hx he hcd hTe hT hTA l0 l1)
        · obtain ⟨e2, he2, d2, hcd2⟩ := pair_of_mem2 hx
          exact no (case_row5 h hPS he hcd he2 hcd2 hxc.symm hTe hT hTA l0 l1)
        · have ht : TripleIn S Tr := hPS.triple.resolve_left (ne_empty_of_mem hx)
          exact no (case_row2 h hPS ht he hcd hx hTe hT hTA l0 l1)
      · refine no (case_rowD h hPS hT hTA l0 l1 (m := 3) (by omega) (β := uu p * (1 - p) ^ 2)
          (by rw [hk] at hy1; norm_num at hy1; linarith) ?_ h.row6)
        have := uu_le_half h; have := h.u_pos; have := h.q_sq_le
        have : (1 - p) ^ 2 ≤ 1 := by linarith
        nlinarith
      · refine no (case_rowD h hPS hT hTA l0 l1 (m := 4) (by omega) (β := uu p * (1 - p) ^ 3)
          (by rw [hk] at hy1; norm_num at hy1; linarith) ?_ h.row9)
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
          have hid := exact_triple h hPS ht hTr hij hik hjk hT hTA
          have h0 := ih0 _ _ _ (hPS.neg_triple ht hTr hij hik hjk)
          have h1 := ih1 _ _ _ (hPS.pos_triple ht hTr hij hik)
          have hex : W p S * triEx p Fr.card Pr.card ≤ 0 := by linarith
          have hex' : triEx p Fr.card Pr.card ≤ 0 := by
            by_contra hc; push_neg at hc; nlinarith
          have hex0 := triEx_nonneg h Fr.card Pr.card
          obtain ⟨hpR, hs, hr⟩ := triEx_zero h hR hU hex'
          right; right; right; right
          refine ⟨hpR, card_eq_zero.1 hs, card_eq_zero.1 hr, i, j, k, hTr, hij, hik, hjk, rfl,
            ?_, ?_⟩
          · nlinarith
          · nlinarith
        · obtain ⟨x, hxi, hTe⟩ := eq_pair_of_card_two hk hiT
          have hxT : x ∈ T := by rw [hTe]; simp
          rcases hPS.classify hT hTA hxT with hx | hx | hx
          · subst hTe
            obtain ⟨j, k, hTr, hij, hik, hjk⟩ := triple_repr ht.1 hiTr
            exact no (case_row3 h hPS ht hTr hij hik hjk hx hT hTA ih0 l1)
          · exact absurd ⟨x, mem_inter.2 ⟨hxT, hx⟩⟩ hb
          · exact no (case_row1 h hPS ht hxi hx hiTr hTe hT hTA l0 l1)
        · refine no (case_rowB h hPS hT hTA l0 l1 hb0 (m := 2) (by omega)
            (β := ac p * (1 - p) ^ 2) (by rw [hk] at hy1; norm_num at hy1; linarith) ?_ h.row7)
          have := h.ac_lt_one; have := h.ac_pos; have := h.q_sq_le
          have : (1 - p) ^ 2 ≤ 1 := by linarith
          nlinarith
        · exact no (case_rowB h hPS hT hTA l0 l1 hb0 (m := 4) (by omega) (β := (1 - p) ^ 4)
            (by rw [hk] at hq4; exact hq4) ((q_pow_le_q2 h (by norm_num)).trans h.q_sq_le)
            h.row8)
      · have hTF : T ⊆ Fr := by
          intro l hl
          rcases hPS.classify hT hTA hl with hx | hx | hx
          · exact hx
          · exact absurd ⟨l, mem_inter.2 ⟨hl, hx⟩⟩ hb
          · exact absurd ⟨l, mem_inter.2 ⟨hl, hx⟩⟩ hc
        obtain hk | hk | hk | hk : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
        · obtain ⟨f, hTe⟩ := card_eq_one.1 hk
          have hf : f ∈ Fr := hTF (by rw [hTe]; simp)
          by_cases hTr : Tr = ∅
          · subst hTe hTr
            have hid := exact_fresh h hPS hf hT hTA
            have hneg := hPS.neg_fresh (A := {f}) (by simpa using hf)
            rw [sdiff_singleton_eq_erase] at hneg
            have h0 := ih0 _ _ _ hneg
            have h1 := ih1 _ _ _ (hPS.pos_fresh1 hf)
            have hex : W p S * (Wc p * (1 - Xc p (Fr.erase f).card Pr.card)) ≤ 0 := by
              linarith
            have hex' : Wc p * (1 - Xc p (Fr.erase f).card Pr.card) ≤ 0 := by
              by_contra hc; push_neg at hc; nlinarith
            have hex0 : 0 ≤ Wc p * (1 - Xc p (Fr.erase f).card Pr.card) :=
              mul_nonneg h.W_nonneg (by linarith [h.X_le_one (Fr.erase f).card Pr.card])
            right; right; left
            refine ⟨rfl, f, hf, ?_, rfl, by nlinarith, by nlinarith⟩
            rcases freshEx_zero h hU hex' with hpU | ⟨hs, hr⟩
            · exact Or.inl hpU
            · refine Or.inr ⟨?_, card_eq_zero.1 hr⟩
              have := card_eq_zero.1 hs
              ext l; constructor
              · intro hl; by_contra hlf
                have : l ∈ Fr.erase f := mem_erase.2 ⟨by simpa using hlf, hl⟩
                simp_all
              · intro hl; rw [mem_singleton] at hl; rw [hl]; exact hf
          · exact no (case_fresh_j1 h hPS hTr hf hTe hT hTA l0 l1)
        · obtain ⟨a, b, hab, hTe⟩ := card_eq_two.1 hk
          subst hTe
          have ha : a ∈ Fr := hTF (by simp)
          have hb' : b ∈ Fr := hTF (by simp)
          have hsub : ({a, b} : Finset (Fin n)) ⊆ Fr := hTF
          have hid := exact_create h hPS hab ha hb' hT hTA
          have h0 := ih0 _ _ _ (hPS.neg_fresh hsub)
          have h1 := ih1 _ _ _ (hPS.pos_fresh2 hab ha hb')
          left
          exact ⟨a, b, hab, ha, hb', rfl, by linarith, by linarith⟩
        · by_cases hTr : Tr = ∅
          · subst hTr
            have hid := exact_pass h hPS hTF hk hT hTA
            have h0 := ih0 _ _ _ (hPS.neg_fresh hTF)
            have h1 := ih1 _ _ _ (hPS.pos_fresh3 rfl hTF hk)
            right; right; right; left
            exact ⟨rfl, hTF, hk, by linarith, by linarith⟩
          · exact no (case_three_j1 h hPS hTr hTF hk hT hTA l0 l1)
        · exact no (case_rowB h hPS hT hTA l0 l1 hb0 (m := 4) (by omega) (β := (1 - p) ^ 4)
            (by rw [hk] at hq4; exact hq4) ((q_pow_le_q2 h (by norm_num)).trans h.q_sq_le)
            h.row8)
  · rcases Nat.lt_or_ge T.card 11 with hk11 | hk11
    · exact no (case_rowD h hPS hT hTA l0 l1 (m := T.card) (by omega)
        (pool_mass_le hp0 hp1 hPS.closed hTA) (q_pow_le_half h.toL1Hyp (by omega))
        (h.largeW T.card hk5 (by omega)))
    · exact no (case_tail2 h hPS hT hTA hk11 l0 l1)

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
